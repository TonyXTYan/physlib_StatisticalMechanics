/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Quantum.KMS

/-!
# Thermal propagators of one free mode

Use ℏ = k_B = 1. On the fundamental interval 0 < τ < β we take the
imaginary-time ordered coordinate correlation of a unit-mass oscillator
of frequency ω > 0, and the negative time-ordered fermion correlation
for a level with energy ξ relative to the chemical potential.

The bosonic input is the oscillator selection rule with squared matrix
elements (n+1)/(2ω) and n/(2ω) between adjacent levels. We sum the actual
geometric Gibbs weights. The fermionic result uses a two-state creation
operator. For boundary values the formulae mean limits **from inside**
the interval. The boson value is periodic and its derivative has a jump.
The fermion is extended antiperiodically and has a jump in its value.
The Green identities specify these sources against smooth test functions.
-/

namespace PhyslibStatisticalMechanics.Propagator

open QuantumModes Quantum.KMS Real Filter Topology Matrix
noncomputable section

variable {β ω : ℝ}

/-- Bosonic propagator on the principal interval, including the vacuum term. -/
def boson (β ω τ : ℝ) : ℝ :=
  ((1 + bose (β*ω)) * exp (-ω*τ) + bose (β*ω) * exp (ω*τ)) / (2*ω)

/-- Slope from the same side of the period as the value of the propagator. -/
def velocity (β ω τ : ℝ) : ℝ :=
  (bose (β*ω) * exp (ω*τ) - (1 + bose (β*ω)) * exp (-ω*τ)) / 2

/-- The fermion propagator on the principal interval. The sign convention
is G(τ) = −⟨c(τ)c†(0)⟩. The energy ξ can have either sign or vanish. -/
def fermion (β ξ τ : ℝ) : ℝ := -(1 - fermi (β*ξ)) * exp (-ξ*τ)

/-- The two adjacent-level transitions out of each oscillator eigenstate,
weighted with its Gibbs probability, sum to the thermal two-point function. -/
theorem number_sum (hβ : 0 < β) (hω : 0 < ω) (τ : ℝ) :
    HasSum (fun n : ℕ => boseLaw (β*ω) n *
      (((n:ℝ) + 1) * exp (-ω*τ) + n * exp (ω*τ)) / (2*ω)) (boson β ω τ) := by
  have h := mul_pos hβ hω
  have hn := bose_mean h
  have hp := (bose_isProb h).hasSum
  unfold boson
  refine ((((hp.add hn).mul_right (exp (-ω*τ))).add
      (hn.mul_right (exp (ω*τ)))).div_const (2*ω)).congr_fun fun n => ?_
  ring

/-- Creation on an empty level. The Pauli exclusion rule makes the second
column zero. -/
def create : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-- The Gibbs trace with the creation operator at time iτ computes the
fermion kernel. This is the stationary form of the ordered correlator. -/
theorem fermion_trace (β ξ τ : ℝ) :
    (fermion β ξ τ : ℂ) =
      -correlation (twoLevels ξ) β createᴴ create (Complex.I * τ) := by
  rw [expansion]
  simp only [Fin.sum_univ_two, ground, excited, phase_imag]
  simp [create, fermion, twoLevels, mul_comm ξ τ]
  ring

private theorem emission (hx : 0 < β * ω) :
    bose (β*ω) * exp (ω*β) = 1 + bose (β*ω) := by
  have h := (sub_pos.mpr (one_lt_exp_iff.mpr hx)).ne'
  rw [mul_comm ω β, bose]
  field_simp
  ring

private theorem absorption (hx : 0 < β * ω) :
    (1 + bose (β*ω)) * exp (-ω*β) = bose (β*ω) := by
  rw [← emission hx, mul_assoc, ← exp_add, neg_mul, add_neg_cancel, exp_zero, mul_one]

/-- Both exponentials decay on the principal branch, a form suitable for
large βω where separate growing and decaying factors can overflow. -/
theorem decaying (hβ : 0 < β) (hω : 0 < ω) (τ : ℝ) :
    boson β ω τ = (1 + bose (β*ω)) * (exp (-ω*τ) + exp (-ω*(β-τ))) / (2*ω) := by
  rw [boson, show -ω*(β-τ) = -ω*β + ω*τ by ring, exp_add, mul_add,
    ← mul_assoc, absorption (mul_pos hβ hω)]

/-- Write the oscillator slope using two decaying exponentials on the thermal interval. -/
theorem velocity_decaying (hβ : 0 < β) (hω : 0 < ω) (τ : ℝ) :
    velocity β ω τ = (1 + bose (β*ω)) * (exp (-ω*(β-τ)) - exp (-ω*τ)) / 2 := by
  rw [velocity, show -ω*(β-τ) = -ω*β + ω*τ by ring, exp_add, mul_sub,
    ← mul_assoc, absorption (mul_pos hβ hω)]

/-- Reflection about the midpoint reverses imaginary time. -/
theorem reflection (hβ : 0 < β) (hω : 0 < ω) (τ : ℝ) :
    boson β ω (β-τ) = boson β ω τ := by
  rw [decaying hβ hω, decaying hβ hω τ, sub_sub_cancel, add_comm (exp _)]

/-- The cylindrical extension is continuous across the seam. -/
theorem periodic (hβ : 0 < β) (hω : 0 < ω) : boson β ω β = boson β ω 0 := by
  simpa using reflection hβ hω 0

/-- Equal-time fluctuation of the oscillator position. -/
theorem equal_time (β ω : ℝ) : boson β ω 0 = (1 + 2 * bose (β*ω)) / (2*ω) := by
  simp [boson]
  ring

/-- The equilibrium imaginary-time correlation is positive. -/
theorem boson_pos (hβ : 0 < β) (hω : 0 < ω) (τ : ℝ) : 0 < boson β ω τ := by
  have hn : 0 < bose (β*ω) := one_div_pos.mpr
    (sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos hβ hω)))
  unfold boson
  positivity

/-- Ordinary derivative of the principal branch. At the ends this gives
the one-sided slopes of the periodically extended Green function. -/
theorem derivative (β : ℝ) (hω : 0 < ω) (τ : ℝ) :
    HasDerivAt (boson β ω) (velocity β ω τ) τ := by
  have d := hasDerivAt_id' τ
  have h := ((((d.const_mul (-ω)).exp.const_mul (1+bose (β*ω))).fun_add
      ((d.const_mul ω).exp.const_mul (bose (β*ω)))).div_const (2*ω))
  convert h using 1
  · rfl
  unfold velocity
  field_simp
  ring

/-- The homogeneous Euclidean equation holds away from the seam. -/
theorem equation (β : ℝ) (hω : 0 < ω) (τ : ℝ) :
    HasDerivAt (velocity β ω) (ω^2 * boson β ω τ) τ := by
  have d := hasDerivAt_id' τ
  have h := ((((d.const_mul ω).exp.const_mul (bose (β*ω))).fun_sub
      ((d.const_mul (-ω)).exp.const_mul (1+bose (β*ω)))).div_const 2)
  convert h using 1
  · rfl
  unfold boson
  field_simp
  ring

/-- The derivative jumps down by one on crossing the seam from β⁻ to 0⁺. -/
theorem slope_jump (hβ : 0 < β) (hω : 0 < ω) :
    velocity β ω 0 = -1 / 2 ∧ velocity β ω β = 1 / 2 := by
  have h := mul_pos hβ hω
  constructor
  · simp [velocity]
  · rw [velocity, absorption h, emission h]
    ring

/-- At fixed positive frequency the vacuum term survives as β → ∞. -/
theorem vacuum_limit (hω : 0 < ω) (τ : ℝ) :
    Tendsto (fun β => boson β ω τ) atTop (𝓝 (exp (-ω*τ) / (2*ω))) := by
  have h : Tendsto (fun β => bose (β*ω)) atTop (𝓝 0) := by
    have ht := (tendsto_id.atTop_mul_const hω)
    have hb := (tendsto_bose_dilute.comp ht).mul (tendsto_exp_neg_atTop_nhds_zero.comp ht)
    simpa [Function.comp_def, exp_ne_zero] using hb
  simpa [boson] using! (((h.const_add 1).mul_const (exp (-ω*τ))).add
    (h.mul_const (exp (ω*τ)))).div_const (2*ω)

/-- An equivalent expression with a single Fermi partition factor. -/
theorem fermion_eq (β ξ τ : ℝ) :
    fermion β ξ τ = -exp (-ξ*τ) / (1 + exp (-(β*ξ))) := by
  have h := exp_pos (β*ξ)
  rw [fermion, fermi, exp_neg (β*ξ)]
  field_simp
  ring

/-- Reflection exchanges particles and holes. -/
theorem particle_hole (β ξ τ : ℝ) : fermion β ξ (β-τ) = fermion β (-ξ) τ := by
  rw [fermion_eq, fermion_eq, mul_neg, neg_neg, neg_neg,
    show -ξ*(β-τ) = -(β*ξ) + ξ*τ by ring, exp_add, exp_neg (β*ξ)]
  have h := exp_pos (β*ξ)
  field_simp
  ring

/-- Crossing the antiperiodic seam gives the canonical fermion jump. -/
theorem fermion_jump (β ξ : ℝ) : fermion β ξ 0 + fermion β ξ β = -1 := by
  rw [fermion_eq, fermion_eq, neg_mul, mul_zero, neg_zero, exp_zero,
    neg_mul, mul_comm ξ β, ← add_div]
  field_simp
  ring

/-- A zero-energy fermionic level remains half occupied. -/
theorem fermion_zero (β τ : ℝ) : fermion β 0 τ = -1/2 := by
  norm_num [fermion, fermi]

/-- The smooth branch of the fermionic kernel satisfies the free first-order equation. -/
theorem fermion_derivative (β ξ τ : ℝ) :
    HasDerivAt (fermion β ξ) (-ξ * fermion β ξ τ) τ := by
  have h := (((hasDerivAt_id' τ).const_mul (-ξ)).exp).const_mul (-(1-fermi (β*ξ)))
  convert h using 1
  · rfl
  unfold fermion
  ring

/-- The unit point source for −∂² + ω², tested against a periodic function
with periodic first derivative. -/
theorem boson_green (hβ : 0 < β) (hω : 0 < ω)
    {f g k : ℝ → ℂ} (df : ∀ τ, HasDerivAt f (g τ) τ)
    (dg : ∀ τ, HasDerivAt g (k τ) τ) (hk : Continuous k)
    (hf : f β = f 0) (hg : g β = g 0) :
    (∫ τ in (0:ℝ)..β, ((ω^2 : ℝ) * f τ - k τ) * (boson β ω τ : ℂ)) = f 0 := by
  let H (τ : ℝ) := (velocity β ω τ : ℂ) * f τ - (boson β ω τ : ℂ) * g τ
  have d (τ : ℝ) : HasDerivAt H
      (((ω^2 : ℝ) * f τ - k τ) * (boson β ω τ : ℂ)) τ := by
    have h := (((equation β hω τ).ofReal_comp.mul (df τ)).fun_sub
      ((derivative β hω τ).ofReal_comp.mul (dg τ)))
    convert h using 1
    push_cast
    ring
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun τ => (df τ).continuousAt
  have cb : Continuous (boson β ω) :=
    continuous_iff_continuousAt.mpr fun τ => (derivative β hω τ).continuousAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => d τ)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  dsimp only [H]
  rw [hf, hg, periodic hβ hω, (slope_jump hβ hω).1, (slope_jump hβ hω).2]
  push_cast
  ring

/-- The unit point source for the first-order kernel, tested against an
antiperiodic function. This fixes the sign of the Fourier resolvent. -/
theorem fermion_green (β ξ : ℝ) {f g : ℝ → ℂ} (df : ∀ τ, HasDerivAt f (g τ) τ)
    (hg : Continuous g) (hf : f β = -f 0) :
    (∫ τ in (0:ℝ)..β, (g τ - ξ * f τ) * (fermion β ξ τ : ℂ)) = f 0 := by
  let H (τ : ℝ) := f τ * (fermion β ξ τ : ℂ)
  have d (τ : ℝ) : HasDerivAt H ((g τ - ξ * f τ) * (fermion β ξ τ : ℂ)) τ := by
    have h := (df τ).mul (fermion_derivative β ξ τ).ofReal_comp
    convert h using 1
    push_cast
    ring
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun τ => (df τ).continuousAt
  have cb : Continuous (fermion β ξ) :=
    continuous_iff_continuousAt.mpr fun τ => (fermion_derivative β ξ τ).continuousAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => d τ)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  dsimp only [H]
  rw [hf, eq_sub_of_add_eq (add_comm _ _ |>.trans (fermion_jump β ξ))]
  push_cast
  ring

end
end PhyslibStatisticalMechanics.Propagator
