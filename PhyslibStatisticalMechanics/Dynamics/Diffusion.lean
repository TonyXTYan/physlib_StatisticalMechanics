/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Diffusion and linear mobility on a line

A walker jumps independently at fixed time intervals, with step length a
and forward probability p. Recursion conditions on the first jump and hence
defines expectations of arbitrary functions on the finite set of reachable
positions. The first two moments follow without a Gaussian approximation.

For a constant force we prescribe the ratio of the two jump probabilities
by local detailed balance. The zero-force derivative of the exact drift
velocity gives the mobility. Thermal energy θ is Boltzmann's constant times
absolute temperature. These statements concern the lattice model itself,
without taking a continuum limit.
-/

@[expose] public section
namespace PhyslibStatisticalMechanics.Diffusion
noncomputable section
open Real

/-- Expected value of f after n steps, starting at x. -/
def walk (p a : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => f x
  | n+1, x => p * walk p a f n (x+a) + (1-p) * walk p a f n (x-a)

/-- Constant observables are preserved, in particular total probability is one. -/
theorem walk_const (p a c : ℝ) (n : ℕ) (x : ℝ) :
    walk p a (fun _ => c) n x = c := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [walk, ih, ih]; ring

/-- Non-negative observables have non-negative expectations. -/
theorem walk_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (a : ℝ) {f : ℝ → ℝ}
    (hf : ∀ x, 0 ≤ f x) (n : ℕ) (x : ℝ) :
    0 ≤ walk p a f n x := by
  induction n generalizing x with
  | zero => exact hf x
  | succ n ih =>
    rw [walk]
    exact add_nonneg (mul_nonneg hp (ih _)) (mul_nonneg (sub_nonneg.mpr hp') (ih _))

/-- Expected displacement per step. -/
def increment (p a : ℝ) := a * (2*p-1)

/-- Mean position including any initial offset. -/
theorem walk_mean (p a : ℝ) (n : ℕ) (x : ℝ) :
    walk p a id n x = x + n * increment p a := by
  induction n generalizing x with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk, ih, ih, Nat.cast_succ]
    unfold increment
    ring

/-- The second moment about any fixed reference point is a diffusive term
plus the squared displacement of the mean from that reference point. -/
theorem walk_square (p a : ℝ) (n : ℕ) (x b : ℝ) :
    walk p a (fun y => (y-b)^2) n x =
      4 * n * p * (1-p) * a^2 + (x + n * increment p a - b)^2 := by
  induction n generalizing x with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk, ih, ih, Nat.cast_succ]
    unfold increment
    ring

/-- The variance grows linearly even under bias. -/
theorem walk_variance (p a : ℝ) (n : ℕ) (x : ℝ) :
    walk p a (fun y => (y - walk p a id n x)^2) n x =
      4 * n * p * (1-p) * a^2 := by
  rw [walk_square, walk_mean, sub_self]
  ring

/-- Zero-field diffusion coefficient for a step interval dt. -/
def coefficient (a dt : ℝ) := a^2 / (2*dt)

/-- The unbiased averaging kernel obeys the discrete heat equation.
Its coefficient agrees with the one from mean square displacement. -/
theorem heat_equation {a dt : ℝ} (ha : 0 < a) (hd : 0 < dt) (f : ℝ → ℝ)
    (n : ℕ) (x : ℝ) :
    (walk (1/2) a f (n+1) x - walk (1/2) a f n x) / dt =
      coefficient a dt * ((walk (1/2) a f n (x+a) - 2 * walk (1/2) a f n x +
        walk (1/2) a f n (x-a)) / a^2) := by
  rw [walk, coefficient]
  field_simp
  ring

/-- Exact mean square displacement 2Dt at t = n dt for the unbiased walk. -/
theorem mean_square_displacement (a : ℝ) {dt : ℝ} (hd : 0 < dt) (n : ℕ) (x : ℝ) :
    walk (1/2) a (fun y => (y-x)^2) n x = 2 * coefficient a dt * (n * dt) := by
  rw [walk_square]
  unfold coefficient increment
  field_simp
  ring

/-- Forward probability for work F a on a positive jump. -/
def forward (a θ F : ℝ) := exp (F*a/θ) / (1 + exp (F*a/θ))

/-- The two transition probabilities are strictly positive for finite bias. -/
theorem forward_bounds (a θ F : ℝ) :
    0 < forward a θ F ∧ forward a θ F < 1 := by
  unfold forward
  constructor
  · positivity
  · exact (div_lt_one (by positivity)).mpr (by linarith)

/-- Local detailed balance fixes the normalised forward probability uniquely. -/
theorem balance_iff (a θ F p : ℝ) :
    p = exp (F*a/θ) * (1-p) ↔ p = forward a θ F := by
  unfold forward
  rw [eq_div_iff (by positivity : 1 + exp (F*a/θ) ≠ 0)]
  constructor <;> intro h <;> linarith

/-- With no applied force the locally balanced rule is the unbiased walk. -/
theorem forward_zero (a θ : ℝ) : forward a θ 0 = 1/2 := by
  norm_num [forward]

/-- Expected displacement divided by the time per jump. -/
def velocity (a dt θ F : ℝ) := increment (forward a θ F) a / dt

/-- At any finite bias, mean displacement equals drift velocity times elapsed time. -/
theorem drift (a θ F : ℝ) {dt : ℝ} (hd : 0 < dt) (n : ℕ) (x : ℝ) :
    walk (forward a θ F) a id n x - x = velocity a dt θ F * (n * dt) := by
  rw [walk_mean]
  unfold velocity
  field_simp
  ring

/-- Einstein's relation between zero-force mobility and the diffusion coefficient.
Use positive step interval and thermal energy. -/
theorem einstein (a : ℝ) {dt θ : ℝ} (hd : 0 < dt) (ht : 0 < θ) :
    HasDerivAt (velocity a dt θ) (coefficient a dt / θ) 0 := by
  have h := (((hasDerivAt_id' (0 : ℝ)).mul_const a).div_const θ).exp
  have hp := h.div (h.const_add 1) (by simp)
  refine ((((hp.const_mul 2).sub_const 1).const_mul a).div_const dt).congr_deriv ?_
  simp only [coefficient, zero_mul, zero_div, exp_zero]
  field_simp
  ring

end
end PhyslibStatisticalMechanics.Diffusion
