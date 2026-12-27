/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Fields.Propagator
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries

/-!
# Matsubara frequencies and the free thermal resolvents

Use ℏ = k_B = 1 and β > 0. We take the Fourier transform with exp(+iντ)
on [0,β], with no prefactor. The inverse series has exp(−iντ)/β. Periodic
bosonic modes have even frequencies in units π/β. Antiperiodic fermionic
modes have odd frequencies in the same units.

The Green identities give both resolvents, including the bosonic zero
mode and levels of either sign relative to the chemical potential. We
reconstruct the kernels by convergent Fourier series. In the fermion
case we subtract the zero-energy kernel −1/2 on this interval to remove
the jump before taking the series. This distinction matters since the
unsubtracted fermion coefficients only decay as 1/|n|.
-/

namespace PhyslibStatisticalMechanics.Matsubara

open Propagator Real Complex Filter Topology
noncomputable section

variable {β ω ν τ : ℝ}

/-- Bosonic frequency, including the static mode at n = 0. -/
def bosonic (β : ℝ) (n : ℤ) : ℝ := 2 * π * n / β

/-- Fermionic frequency with integer index of either sign. -/
def fermionic (β : ℝ) (n : ℤ) : ℝ := (2 * n + 1) * π / β

/-- Mode in the forward transform. -/
def mode (ν τ : ℝ) : ℂ := Complex.exp (I * ν * τ)

/-- Every Matsubara phase starts at one. -/
theorem mode_zero (ν : ℝ) : mode ν 0 = 1 := by simp [mode]

/-- Multiplication of two phases adds their frequencies. -/
theorem mode_mul (a b τ : ℝ) : mode a τ * mode b τ = mode (a+b) τ := by
  rw [mode, mode, mode, ← Complex.exp_add, Complex.ofReal_add]
  congr 1
  ring

/-- Translation by the thermal period multiplies the mode by its boundary phase. -/
theorem mode_translate (ν τ β : ℝ) : mode ν (τ + β) = mode ν τ * mode ν β := by
  rw [mode, mode, mode, ← Complex.exp_add, Complex.ofReal_add]
  congr 1
  ring

/-- Periodic boundary conditions give precisely the bosonic Matsubara frequencies. -/
theorem periodic_iff (hβ : 0 < β) (ν : ℝ) :
    mode ν β = 1 ↔ ∃ n : ℤ, ν = bosonic β n := by
  rw [mode, Complex.exp_eq_one_iff]
  apply exists_congr
  intro n
  rw [bosonic, eq_div_iff hβ.ne']
  constructor
  · intro h
    have hi := congrArg Complex.im h
    simp [Complex.mul_im] at hi
    linarith
  · intro h
    rw [mul_assoc, ← Complex.ofReal_mul, h]
    push_cast
    ring

/-- Antiperiodic boundary conditions likewise characterise the fermionic frequencies. -/
theorem antiperiodic_iff (hβ : 0 < β) (ν : ℝ) :
    mode ν β = -1 ↔ ∃ n : ℤ, ν = fermionic β n := by
  rw [mode, ← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int]
  apply exists_congr
  intro n
  rw [fermionic, eq_div_iff hβ.ne']
  constructor
  · intro h
    have hi := congrArg Complex.im h
    simp [Complex.mul_im] at hi
    linarith
  · intro h
    rw [mul_assoc, ← Complex.ofReal_mul, h]
    push_cast
    ring

/-- An even multiple of π/β has periodic boundary conditions. -/
theorem boson_mode (hβ : 0 < β) (n : ℤ) (τ : ℝ) :
    mode (bosonic β n) (τ + β) = mode (bosonic β n) τ := by
  rw [mode_translate, (periodic_iff hβ _).mpr ⟨n, rfl⟩, mul_one]

/-- An odd multiple of π/β changes sign after one thermal period. -/
theorem fermion_mode (hβ : 0 < β) (n : ℤ) (τ : ℝ) :
    mode (fermionic β n) (τ + β) = -mode (fermionic β n) τ := by
  rw [mode_translate, (antiperiodic_iff hβ _).mpr ⟨n, rfl⟩, mul_neg_one]

/-- A fermionic mode cannot be static. -/
theorem fermionic_ne_zero (hβ : 0 < β) (n : ℤ) : fermionic β n ≠ 0 := by
  intro h
  have e := (antiperiodic_iff hβ _).mpr ⟨n, h.symm⟩
  norm_num [mode] at e

/-- An imaginary-time derivative multiplies the mode by iν. -/
theorem derivative (ν τ : ℝ) :
    HasDerivAt (mode ν) (I * ν * mode ν τ) τ := by
  convert (((hasDerivAt_id' τ).ofReal_comp.const_mul (I * (ν : ℂ))).cexp) using 1
  · rfl
  simp [mode, mul_comm]

/-- The second derivative of a mode multiplies it by −ν². -/
theorem second (ν τ : ℝ) :
    HasDerivAt (fun t => I * ν * mode ν t) (-↑(ν^2 : ℝ) * mode ν τ) τ := by
  convert (derivative ν τ).const_mul (I * (ν : ℂ)) using 1
  push_cast
  rw [← mul_assoc, ← sq, mul_pow, I_sq]
  ring

/-- The periodic oscillator propagator has Fourier coefficient 1/(ν²+ω²).
The identity includes n = 0. -/
theorem boson_transform (hβ : 0 < β) (hω : 0 < ω) (n : ℤ) :
    let ν := bosonic β n
    (∫ τ in (0:ℝ)..β, mode ν τ * (boson β ω τ : ℂ)) =
      ((ν^2 + ω^2 : ℝ) : ℂ)⁻¹ := by
  intro ν
  have h : mode ν β = mode ν 0 := by
    rw [mode_zero]
    exact (periodic_iff hβ ν).mpr ⟨n, rfl⟩
  have green := boson_green hβ hω (derivative ν) (second ν)
    (by unfold mode; fun_prop) h (by rw [h])
  rw [mode_zero] at green
  apply Eq.symm
  apply inv_eq_of_mul_eq_one_right
  rw [← intervalIntegral.integral_const_mul, ← green]
  apply intervalIntegral.integral_congr
  intro t _
  push_cast
  ring

/-- The antiperiodic propagator in the forward convention has resolvent
1/(iν−ξ), including at zero energy relative to the chemical potential. -/
theorem fermion_transform (hβ : 0 < β) (ξ : ℝ) (n : ℤ) :
    let ν := fermionic β n
    (∫ τ in (0:ℝ)..β, mode ν τ * (fermion β ξ τ : ℂ)) =
      (I * ν - ξ)⁻¹ := by
  intro ν
  have h : mode ν β = -mode ν 0 := by
    rw [mode_zero]
    exact (antiperiodic_iff hβ ν).mpr ⟨n, rfl⟩
  have green := fermion_green β ξ (derivative ν) (by unfold mode; fun_prop) h
  rw [mode_zero] at green
  apply Eq.symm
  apply inv_eq_of_mul_eq_one_right
  rw [← intervalIntegral.integral_const_mul, ← green]
  apply intervalIntegral.integral_congr
  intro t _
  ring

/-- Real and imaginary parts with the sign fixed by the forward transform. -/
theorem fermion_parts (ξ ν : ℝ) :
    ((I * ν - ξ)⁻¹).re = -ξ / (ν^2 + ξ^2) ∧
    ((I * ν - ξ)⁻¹).im = -ν / (ν^2 + ξ^2) := by
  simp [Complex.inv_re, Complex.inv_im, Complex.normSq_apply, sq, add_comm]

private theorem fourier_mode (β τ : ℝ) (n : ℤ) :
    fourier n (τ : AddCircle β) = mode (bosonic β n) τ := by
  rw [fourier_coe_apply, mode, bosonic]
  push_cast
  congr 1
  ring

/-- Fourier inversion for a continuous kernel with a possible shift of
the frequency lattice. The twist at β must agree with that shift. -/
private theorem shifted_series (hβ : 0 < β) (δ : ℝ) {f : ℝ → ℂ}
    (hc : Continuous f) (hedge : mode δ β * f β = f 0) {F : ℤ → ℂ}
    (hF : ∀ n : ℤ, (∫ t in (0:ℝ)..β, mode (bosonic β n + δ) t * f t) = F n)
    (hs : Summable F) (hτ : τ ∈ Set.Icc (0:ℝ) β) :
    HasSum (fun n => (β:ℂ)⁻¹ * F n * mode (-(bosonic β n + δ)) τ) (f τ) := by
  let : Fact (0 < β) := ⟨hβ⟩
  let g (t : ℝ) := mode δ t * f t
  have g0 : g 0 = g β := by simp [g, mode_zero, hedge]
  let u : C(AddCircle β, ℂ) :=
    ⟨AddCircle.liftIco β 0 g, AddCircle.liftIco_zero_continuous g0 (by unfold g mode; fun_prop)⟩
  have hg (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) β) : u (t : AddCircle β) = g t := by
    change AddCircle.liftIco β 0 g (t : AddCircle β) = g t
    rcases lt_or_eq_of_le ht.2 with h | h
    · exact AddCircle.liftIco_zero_coe_apply ⟨ht.1, h⟩
    · rw [h, AddCircle.coe_period, ← AddCircle.coe_zero β, ← g0]
      exact AddCircle.liftIco_zero_coe_apply ⟨le_rfl, hβ⟩
  have coeff (n : ℤ) : fourierCoeff u n = (β:ℂ)⁻¹ * F (-n) := by
    rw [fourierCoeff_eq_intervalIntegral u n 0, zero_add, Complex.real_smul, one_div,
      Complex.ofReal_inv, ← hF (-n)]
    refine congrArg (fun x : ℂ => (β:ℂ)⁻¹ * x) ?_
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hβ.le] at ht
    dsimp only
    rw [smul_eq_mul, fourier_mode, hg t ht]
    unfold g
    rw [← mul_assoc, mode_mul]
  have hs' : Summable (fourierCoeff u) := by
    rw [funext coeff]
    exact ((Equiv.neg ℤ).summable_iff.mpr hs).mul_left _
  have hu := has_pointwise_sum_fourier_series_of_summable hs' (τ : AddCircle β)
  rw [hg τ hτ] at hu
  have hh := ((Equiv.neg ℤ).hasSum_iff.mpr hu).mul_right (mode (-δ) τ)
  rw [show g τ * mode (-δ) τ = f τ by
    unfold g
    rw [mul_right_comm, mode_mul, add_neg_cancel]
    simp [mode]] at hh
  refine hh.congr_fun fun n => ?_
  simp only [Function.comp_apply, Equiv.neg_apply, coeff, neg_neg, smul_eq_mul, fourier_mode]
  rw [mul_assoc, mul_assoc, mode_mul]
  simp [bosonic, neg_div, mul_assoc, add_comm]

private theorem boson_summable (hβ : 0 < β) (hω : 0 < ω) :
    Summable (fun n : ℤ => ((bosonic β n ^ 2 + ω^2 : ℝ) : ℂ)⁻¹) := by
  have h := Real.summable_one_div_int_pow.mpr (by norm_num : 1 < (2:ℕ))
  apply Summable.of_norm_bounded_eventually (h.mul_left ((β/(2*π))^2))
  filter_upwards [eventually_cofinite_ne (0:ℤ)] with n hn
  have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have hv : 0 < bosonic β n ^ 2 := sq_pos_of_ne_zero (by unfold bosonic; positivity)
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [← one_div]
  refine (one_div_le_one_div_of_le hv (le_add_of_nonneg_right (sq_nonneg ω))).trans_eq ?_
  unfold bosonic
  rw [div_pow, div_div_eq_mul_div]
  ring

/-- **Bosonic Matsubara reconstruction.** Absolute convergence permits
evaluation anywhere on the closed thermal interval, including at the seam. -/
theorem boson_series (hβ : 0 < β) (hω : 0 < ω) (hτ : τ ∈ Set.Icc (0:ℝ) β) :
    HasSum (fun n : ℤ => (β:ℂ)⁻¹ * ((bosonic β n ^ 2 + ω^2 : ℝ) : ℂ)⁻¹ *
      mode (-bosonic β n) τ) (boson β ω τ : ℂ) := by
  have h := shifted_series hβ 0 (f := fun t => (boson β ω t : ℂ))
    (by unfold boson; fun_prop) (by simp [mode, periodic hβ hω])
    (fun n => by rw [add_zero]; exact boson_transform hβ hω n) (boson_summable hβ hω) hτ
  simpa only [add_zero] using h

/-- The equal-time sum over the frequency lattice gives both thermal and
zero-point fluctuations, without inserting a cutoff. -/
theorem boson_sum (hβ : 0 < β) (hω : 0 < ω) :
    HasSum (fun n : ℤ => 1 / (β * (bosonic β n ^ 2 + ω^2)))
      ((1 + 2 * QuantumModes.bose (β*ω)) / (2*ω)) := by
  apply Complex.hasSum_ofReal.mp
  rw [← equal_time]
  refine (boson_series hβ hω ⟨le_rfl, hβ.le⟩).congr_fun fun n => ?_
  rw [mode_zero, mul_one, one_div, mul_inv]
  push_cast
  ring

/-- Resolvent with the 1/(iν) tail removed. The unsubtracted resolvent
is the quantity in `fermion_transform`. -/
def residual (ξ ν : ℝ) : ℂ := (I * ν - ξ)⁻¹ - (I * ν)⁻¹

private theorem residual_bound (ξ : ℝ) (hν : ν ≠ 0) :
    ‖residual ξ ν‖ ≤ |ξ| / ν^2 := by
  have h (x : ℝ) : |ν| ≤ ‖I * ν - x‖ := by
    simpa using (Complex.abs_im_le_norm (I * ν - x))
  have hv : 0 < |ν| := abs_pos.mpr hν
  have h1 := (lt_of_lt_of_le hv (h ξ)).ne'
  have h2 : |ν| ≤ ‖I * ν‖ := by simp
  have a := norm_ne_zero_iff.mp h1
  have b := norm_ne_zero_iff.mp (lt_of_lt_of_le hv h2).ne'
  have e : residual ξ ν = (ξ : ℂ) / ((I * ν - ξ) * (I * ν)) := by
    rw [residual, inv_sub_inv a b, sub_sub_cancel]
  rw [e, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_ne_zero hν)
  simpa [← sq] using mul_le_mul (h ξ) h2 hv.le (norm_nonneg _)

private theorem residual_summable (hβ : 0 < β) (ξ : ℝ) :
    Summable (fun n : ℤ => residual ξ (fermionic β n)) := by
  have h := Real.summable_one_div_int_pow.mpr (by norm_num : 1 < (2:ℕ))
  apply Summable.of_norm_bounded_eventually (h.mul_left (|ξ| * (β/π)^2))
  filter_upwards [eventually_cofinite_ne (0:ℤ)] with n hn
  have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have hn2 : (n:ℝ)^2 ≤ (2 * (n:ℝ) + 1)^2 := by
    rcases lt_or_gt_of_ne hn with h | h
    · have t : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      nlinarith
    · have t : (0:ℝ) < n := by exact_mod_cast h
      nlinarith
  have hsq : ((n:ℝ)*π/β)^2 ≤ fermionic β n ^ 2 := by
    rw [fermionic, div_pow, div_pow, mul_pow, mul_pow]
    gcongr
  refine (residual_bound ξ (fermionic_ne_zero hβ n)).trans ?_
  refine (div_le_div_of_nonneg_left (abs_nonneg ξ) (by positivity) hsq).trans_eq ?_
  rw [div_pow, div_div_eq_mul_div]
  ring

/-- **Fermionic Matsubara reconstruction.** Subtraction removes the common
jump with the zero-energy kernel. The series is absolutely convergent
and recovers the difference even at both endpoints. -/
theorem fermion_series (hβ : 0 < β) (ξ : ℝ) (hτ : τ ∈ Set.Icc (0:ℝ) β) :
    HasSum (fun n : ℤ => (β:ℂ)⁻¹ * residual ξ (fermionic β n) *
      mode (-fermionic β n) τ) ((fermion β ξ τ + 1/2 : ℝ) : ℂ) := by
  let f (t : ℝ) := (fermion β ξ t : ℂ) - (fermion β 0 t : ℂ)
  have shift (n : ℤ) : bosonic β n + π / β = fermionic β n := by
    unfold bosonic fermionic
    ring
  have hc : Continuous f := by unfold f fermion; fun_prop
  have hedge : mode (π / β) β * f β = f 0 := by
    rw [(antiperiodic_iff hβ _).mpr ⟨0, by simp [fermionic]⟩]
    unfold f
    rw [fermion_zero, fermion_zero, eq_sub_of_add_eq (fermion_jump β ξ)]
    push_cast
    ring
  have hF (n : ℤ) : (∫ t in (0:ℝ)..β, mode (bosonic β n + π/β) t * f t) =
      residual ξ (fermionic β n) := by
    rw [shift]
    simp only [f, mul_sub]
    have h (x : ℝ) : Continuous (fun t => mode (fermionic β n) t * (fermion β x t : ℂ)) := by
      unfold mode fermion
      fun_prop
    rw [intervalIntegral.integral_sub ((h ξ).intervalIntegrable _ _)
      ((h 0).intervalIntegrable _ _), fermion_transform hβ ξ n, fermion_transform hβ 0 n,
      residual, ofReal_zero, sub_zero]
  have series := shifted_series hβ (π / β) hc hedge hF (residual_summable hβ ξ) hτ
  simp only [shift, f, fermion_zero, ofReal_div, ofReal_neg, ofReal_one, ofReal_ofNat,
    neg_div, sub_neg_eq_add] at series
  push_cast
  exact series

/-- The real equal-time sum on the odd lattice measures the deviation
from half filling. At zero energy every summand vanishes. -/
theorem fermion_sum (hβ : 0 < β) (ξ : ℝ) :
    HasSum (fun n : ℤ => ξ / (β * (fermionic β n ^ 2 + ξ^2)))
      (1/2 - QuantumModes.fermi (β*ξ)) := by
  have h := (Complex.reCLM.hasSum (fermion_series hβ ξ ⟨le_rfl, hβ.le⟩)).neg
  rw [show 1/2 - QuantumModes.fermi (β*ξ) =
      -Complex.reCLM ↑(fermion β ξ 0 + 1/2 : ℝ) by simp [fermion]; ring]
  refine h.congr_fun fun n => ?_
  rw [mode_zero, mul_one, Complex.reCLM_apply, residual,
    ← Complex.ofReal_inv, Complex.mul_re, Complex.sub_re, (fermion_parts ξ _).1]
  rw [div_eq_mul_inv, mul_inv]
  simp [Complex.inv_re]
  ring

end
end PhyslibStatisticalMechanics.Matsubara
