/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A first-order transition in a constrained two-phase model

There are exactly two allowed configurations at size `n`. Every spin is up, or
every spin is down. Their dimensionless energies are `-n h` and `n h` in reduced
field `h`. Domain walls are forbidden. This is an exactly solvable model of phase
selection, with no claim about a finite-coupling Ising critical temperature.

The reduced pressure is differentiable for every positive finite size. It converges
uniformly to `|h|`, whose one-sided derivatives disagree at coexistence. The
magnetisation stays zero at zero field for every size, yet any fixed positive
(negative) field selects the positive (negative) phase as the size grows.
-/

@[expose] public section

noncomputable section
namespace PhyslibStatisticalMechanics.TwoPhase

open Filter Topology Real

/-- Canonical sum of the two pure-phase weights. -/
def partition (n : ℕ) (h : ℝ) : ℝ := exp (n * h) + exp (-(n * h))

/-- Log partition sum per spin, in units of thermal energy. -/
def pressure (n : ℕ) (h : ℝ) : ℝ := log (partition n h) / n

/-- Expected signed magnetisation per spin. -/
def magnetisation (n : ℕ) (h : ℝ) : ℝ :=
  (exp (n * h) - exp (-(n * h))) / partition n h

/-- Each finite system has a well-defined mean magnetisation at every field. -/
theorem partition_pos (n : ℕ) (h : ℝ) : 0 < partition n h := by unfold partition; positivity

/-- Spin reversal at coexistence. -/
theorem zero_field (n : ℕ) : magnetisation n 0 = 0 := by simp [magnetisation]

/-- For every finite nonempty system the derivative of reduced pressure is
the expected magnetisation, even at zero field. -/
theorem pressure_response {n : ℕ} (hn : 0 < n) (h : ℝ) :
    HasDerivAt (pressure n) (magnetisation n h) h := by
  have pos : (0 : ℝ) < n := by exact_mod_cast hn
  have e : HasDerivAt (fun x : ℝ => n * x) (n : ℝ) h := by
    simpa using (hasDerivAt_id' h).const_mul (n : ℝ)
  convert (((e.exp.add e.neg.exp).log (partition_pos n h).ne').div_const (n : ℝ)) using 1
  · rfl
  simp only [magnetisation, partition, Pi.add_apply, Pi.neg_apply]
  field_simp
  ring

/-- The slope of the magnetisation at zero field equals the system size.
This susceptibility diverges even though every finite-size slope exists. -/
theorem zero_field_susceptibility (n : ℕ) : HasDerivAt (magnetisation n) (n : ℝ) 0 := by
  have e : HasDerivAt (fun x : ℝ => n * x) (n : ℝ) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (n : ℝ)
  convert (e.exp.sub e.neg.exp).div (e.exp.add e.neg.exp) (partition_pos n 0).ne' using 1
  · rfl
  simp
  ring

/-- A field-independent finite-size error bound on the thermodynamic pressure. -/
theorem pressure_bounds {n : ℕ} (hn : 0 < n) (h : ℝ) :
    |h| ≤ pressure n h ∧ pressure n h ≤ |h| + log 2 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have lower : exp (n * |h|) ≤ partition n h := by
    unfold partition
    rcases le_total 0 h with h₀ | h₀
    · rw [abs_of_nonneg h₀]
      exact le_add_of_nonneg_right (exp_pos _).le
    · rw [abs_of_nonpos h₀, mul_neg]
      exact le_add_of_nonneg_left (exp_pos _).le
  have upper : partition n h ≤ 2 * exp (n * |h|) := by
    rw [two_mul]
    unfold partition
    apply add_le_add
    · exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self _) hn'.le)
    · rw [← mul_neg]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_abs _) hn'.le)
  have lo := log_le_log (exp_pos _) lower
  have hi := log_le_log (partition_pos n h) upper
  rw [log_exp] at lo
  rw [log_mul (by norm_num) (exp_pos _).ne', log_exp] at hi
  unfold pressure
  constructor
  · rw [le_div_iff₀ hn', mul_comm]; exact lo
  · rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
    linarith

/-- The thermodynamic pressure converges uniformly over *all* fields, including zero. -/
theorem pressure_uniform : TendstoUniformly pressure abs atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (log 2)).eventually (gt_mem_nhds hε)]
    with n hn he h
  have ⟨lo, hi⟩ := pressure_bounds hn h
  rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr lo)]
  exact lt_of_le_of_lt (sub_le_iff_le_add'.mpr hi) he

/-- The pointwise pressure limit, including at coexistence. -/
theorem pressure_limit (h : ℝ) : Tendsto (fun n => pressure n h) atTop (𝓝 |h|) :=
  pressure_uniform.tendsto_at h

/-- No finite thermodynamic limit for the susceptibility at coexistence. -/
theorem susceptibility_diverges :
    Tendsto (fun n => deriv (magnetisation n) 0) atTop atTop := by
  simp_rw [(zero_field_susceptibility _).deriv]
  exact tendsto_natCast_atTop_atTop

/-- The limiting pressure, unlike every finite pressure, has no derivative at zero.
Stating this for any pointwise limit makes the identification with `|h|` explicit. -/
theorem first_order_transition {P : ℝ → ℝ}
    (hP : ∀ h, Tendsto (fun n => pressure n h) atTop (𝓝 (P h))) :
    ¬ DifferentiableAt ℝ P 0 := by
  have eq : P = abs := funext fun h => tendsto_nhds_unique (hP h) (pressure_limit h)
  rw [eq]
  exact not_differentiableAt_abs_zero

/-- A positive field selects the positive phase. -/
theorem positive_phase {h : ℝ} (hh : 0 < h) :
    Tendsto (fun n => magnetisation n h) atTop (𝓝 1) := by
  have lim : Tendsto (fun n : ℕ => exp (n * h) ^ 2 + 1) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => exp (n * h))
      (fun n => by nlinarith [sq_nonneg (exp (n * h) - 1)])
      (tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hh))
  have target := (lim.const_div_atTop 2).const_sub 1
  rw [sub_zero] at target
  refine target.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [magnetisation, partition]
  rw [exp_neg]
  have hp : 0 < exp (n * h) := exp_pos _
  field_simp
  ring

/-- A negative field selects the negative phase. -/
theorem negative_phase {h : ℝ} (hh : h < 0) :
    Tendsto (fun n => magnetisation n h) atTop (𝓝 (-1)) := by
  refine (positive_phase (neg_pos.mpr hh)).neg.congr' (Eventually.of_forall fun n => ?_)
  simp only [magnetisation, partition, mul_neg, neg_neg, ← neg_div, neg_sub, add_comm]

end PhyslibStatisticalMechanics.TwoPhase
