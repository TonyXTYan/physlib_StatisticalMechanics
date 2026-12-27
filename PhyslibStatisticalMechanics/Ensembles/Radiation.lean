/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Ensembles.QuantumModes
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Blackbody radiation

The continuum mode count and the isotropic angular distribution are physical inputs.
The Bose mode mean gives the spectrum in `Photon.planck_spectrum`. Here we integrate
its frequency form. The Stefan–Boltzmann coefficient comes from the fourth zeta value.
We use ordinary frequency, Planck's h and the two photon polarisations.
-/

namespace PhyslibStatisticalMechanics.Radiation

open MeasureTheory Real Filter Set
open scoped Topology

noncomputable section

private theorem gamma_moment (k : ℕ) {r : ℝ} (hr : 0 < r) :
    (∫ x in Ioi (0 : ℝ), x ^ k * exp (-(r*x))) = k.factorial / r ^ (k+1) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (show 0 < (k : ℝ) + 1 by positivity) hr
  rw [Gamma_nat_eq_factorial, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by simp,
    rpow_natCast] at h
  simpa [div_eq_inv_mul, mul_comm, rpow_natCast] using h

/-- Integrate a non-negative exponential series in the dimensionless energy.
The coefficient of term n+1 is (n+1)^m. Both the photon spectrum (m=0)
and the Debye capacity (m=1) reduce to ζ(4). -/
theorem integral_series (m : ℕ) (f : ℝ → ℝ)
    (hf : ∀ x : ℝ, 0 < x → HasSum
      (fun n : ℕ => (n+1 : ℝ)^m * exp (-((n+1)*x))) (f x)) :
    (∫ x in Ioi (0 : ℝ), x ^ (m+3) * f x) = (m+3).factorial * (π^4/90) := by
  let F (n : ℕ) (x : ℝ) := (n+1 : ℝ)^m * (x^(m+3) * exp (-((n+1)*x)))
  have hi (n : ℕ) : (∫ x in Ioi (0 : ℝ), F n x) =
      (m+3).factorial * (1 / (n+1 : ℝ)^4) := by
    simp only [F, integral_const_mul, gamma_moment _ (show 0 < (n : ℝ) + 1 by positivity)]
    rw [show m + 3 + 1 = m + 4 by omega, pow_add]
    field_simp
  have hint (n : ℕ) : IntegrableOn (F n) (Ioi 0) := by
    by_contra h
    have hn := hi n
    rw [integral_undef h] at hn
    exact (show 0 < ((m+3).factorial : ℝ) * (1 / (n+1 : ℝ)^4) by positivity).ne hn
  have hz := ((hasSum_nat_add_iff' 1).mpr hasSum_zeta_four).mul_left ((m+3).factorial : ℝ)
  have hs : HasSum (fun n => ∫ x in Ioi (0 : ℝ), F n x) ((m+3).factorial * (π^4/90)) := by
    simp only [hi]
    simpa using hz
  have hn (n : ℕ) : (∫ x in Ioi (0 : ℝ), ‖F n x‖) = ∫ x in Ioi (0 : ℝ), F n x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    change 0 < x at hx
    rw [Real.norm_eq_abs, abs_of_pos]
    unfold F
    positivity
  rw [hs.unique (hasSum_integral_of_summable_integral_norm hint
    (by simp only [hn]; exact hs.summable))]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' := (hf x hx).mul_left (x^(m+3))
  refine HasSum.tsum_eq ?_ |>.symm
  convert hx' using 1
  funext n
  unfold F
  ring

/-- The dimensionless Planck integral, including convergence since its value is positive. -/
theorem planck_integral :
    (∫ x in Ioi (0 : ℝ), x ^ 3 * QuantumModes.bose x) = π^4/15 := by
  have h : ∀ x : ℝ, 0 < x → HasSum
      (fun n : ℕ => (n+1 : ℝ)^0 * exp (-((n+1)*x))) (QuantumModes.bose x) := by
    intro x hx
    have r : ‖exp (-x)‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_lt_one_iff]; exact neg_lt_zero.mpr hx
    convert (hasSum_geometric_of_norm_lt_one r).mul_left (exp (-x)) using 1
    · funext n
      simp only [pow_zero, one_mul, ← exp_nat_mul, ← exp_add]
      congr 1
      ring
    · have he : 0 < exp x - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hx)
      rw [QuantumModes.bose, exp_neg, show 1 - (exp x)⁻¹ = (exp x - 1) / exp x by field_simp]
      field_simp
  rw [integral_series 0 _ h]
  norm_num [Nat.factorial]
  ring


/-- Energy density per Hz for the two photon polarisations, excluding vacuum energy.
k, h, c and T are positive, with k the Boltzmann constant. -/
def spectrum (k h c T ν : ℝ) :=
  (8 * π * h * ν^3 / c^3) / (exp (h * ν / (k*T)) - 1)

/-- Link the continuum spectrum to the canonical mean of the discrete mode. -/
theorem spectrum_eq (kB : BoltzmannConstant) {T : Temperature} (hT : 0 < T.val)
    {h ν c : ℝ} (hh : 0 < h) (hν : 0 < ν) (hc : 0 < c) :
    spectrum kB h c T ν =
      (8 * π * ν ^ 2 / c ^ 3) * (Photon.mode 0 (h * ν)).meanEnergy kB T :=
  (Photon.planck_spectrum kB hT hh hν hc).symm

/-- The coefficient in the equilibrium energy density a T⁴. -/
def coefficient (k h c : ℝ) := 8 * π^5 * k^4 / (15*h^3*c^3)

variable {k h c T : ℝ}

/-- Integrating the Planck spectrum over positive frequencies gives a T⁴. -/
theorem energy_density (hk : 0 < k) (hh : 0 < h) (hc : 0 < c) (hT : 0 < T) :
    (∫ ν in Ioi 0, spectrum k h c T ν) = coefficient k h c * T^4 := by
  let b := h / (k*T)
  have hb : 0 < b := by unfold b; positivity
  have e : spectrum k h c T = fun ν => (8 * π * h / (c^3*b^3)) *
      ((b*ν)^3 * QuantumModes.bose (b*ν)) := by
    funext ν
    rw [spectrum, QuantumModes.bose, show h*ν/(k*T) = b*ν by unfold b; ring]
    simp only [div_eq_mul_inv, mul_pow, mul_inv_rev]
    field_simp
  rw [e, integral_const_mul,
    integral_comp_mul_left_Ioi (fun x => x^3 * QuantumModes.bose x) 0 hb,
    mul_zero, planck_integral, smul_eq_mul, coefficient]
  unfold b
  field_simp

/-- Stefan–Boltzmann law. The angular factor for outgoing normal flux in
an isotropic photon gas is the average of c μ over μ = cos θ in (0,1),
using density 1/2 on the full interval from −1 to 1. -/
theorem stefan_boltzmann (hk : 0 < k) (hh : 0 < h) (hc : 0 < c) (hT : 0 < T) :
    (∫ μ : ℝ in (0 : ℝ)..1, c * μ / 2) * (∫ ν in Ioi 0, spectrum k h c T ν)
      = 2 * π^5 * k^4 / (15*h^3*c^2) * T^4 := by
  rw [energy_density hk hh hc hT, coefficient, intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul, integral_id]
  norm_num
  field_simp
  ring

/-- Normal momentum flux of an isotropic radiation field. For each direction
the momentum projection and normal speed together give μ² times the energy. -/
theorem pressure (u : ℝ) : (∫ μ : ℝ in (-1 : ℝ)..1, μ^2 / 2) * u = u / 3 := by
  rw [intervalIntegral.integral_div, integral_pow]
  norm_num
  ring

/-- Photon number is unconstrained. With zero chemical potential, the Euler
relation T s = u + p fixes entropy density, here in physical units per volume. -/
theorem entropy_density {a s : ℝ} (hT : 0 < T)
    (euler : T*s = a*T^4 + a*T^4/3) : s = 4*a*T^3/3 := by
  apply mul_left_cancel₀ hT.ne'
  rw [euler]
  ring


/-- Dimensionless Planck shape x^(n+1)/(exp x−1). For ordinary frequency
use n=2 and x=hν/(kT). For wavelength use n=4 and x=hc/(λkT). -/
def shape (n : ℕ) (x : ℝ) := x^(n+1) / (exp x - 1)

private def signFactor (n : ℕ) (x : ℝ) := (n+1-x) * exp x - (n+1)

private theorem shape_deriv (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (shape n) (x^n * signFactor n x / (exp x - 1)^2) x := by
  have he := sub_pos.mpr (one_lt_exp_iff.mpr hx)
  refine (((hasDerivAt_id' x).pow (n+1)).div ((hasDerivAt_exp x).sub_const 1)
    he.ne').congr_deriv ?_
  simp only [Pi.pow_apply, signFactor, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

/-- The dimensionless spectral maximum exists and is strict. Its position w
lies between n and n+1 and satisfies (n+1−w) exp w = n+1. The zero at x=0
of this same equation is excluded by positivity. -/
theorem wien_peak {n : ℕ} (hn : 0 < n) :
    ∃ w ∈ Ioo (n : ℝ) (n+1), (n+1-w) * exp w = n+1 ∧
      ∀ x, 0 < x → x ≠ w → shape n x < shape n w := by
  have np : (0 : ℝ) < n := by exact_mod_cast hn
  have hd (x : ℝ) : HasDerivAt (signFactor n) (((n : ℝ)-x) * exp x) x := by
    refine ((((hasDerivAt_const x ((n : ℝ)+1)).sub (hasDerivAt_id' x)).mul
      (hasDerivAt_exp x)).sub_const _).congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  have cont : Continuous (signFactor n) := continuous_iff_continuousAt.mpr fun x =>
    (hd x).continuousAt
  have inc : StrictMonoOn (signFactor n) (Icc 0 n) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) cont.continuousOn ?_
    rw [interior_Icc]
    intro x hx
    rw [(hd x).deriv]
    exact mul_pos (sub_pos.mpr hx.2) (exp_pos _)
  have dec : StrictAntiOn (signFactor n) (Ici n) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici _) cont.continuousOn ?_
    rw [interior_Ici]
    intro x hx
    rw [(hd x).deriv]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hx) (exp_pos _)
  have hp {x : ℝ} (hx : 0 < x) (hu : x ≤ n) : 0 < signFactor n x := by
    have hi := inc (left_mem_Icc.mpr np.le) ⟨hx.le, hu⟩ hx
    simpa [signFactor] using hi
  have hm : signFactor n (n+1) < 0 := by simp [signFactor]; linarith
  obtain ⟨w, hw, h⟩ := intermediate_value_Ioo' (show (n : ℝ) ≤ n+1 by linarith)
    cont.continuousOn (show (0 : ℝ) ∈ Ioo _ _ from ⟨hm, hp np le_rfl⟩)
  have wp := np.trans hw.1
  refine ⟨w, hw, sub_eq_zero.mp h, ?_⟩
  intro x hx hne
  rcases hne.lt_or_gt with hlt|hgt
  · have rise : StrictMonoOn (shape n) (Ioc 0 w) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioc _ _)
        (fun t ht => (shape_deriv n ht.1).continuousAt.continuousWithinAt) ?_
      rw [interior_Ioc]
      intro t ht
      have ht' : 0 < signFactor n t := by
        rcases le_total t (n : ℝ) with hi|hi
        · exact hp ht.1 hi
        · rw [← h]
          exact dec hi hw.1.le ht.2
      rw [(shape_deriv n ht.1).deriv]
      exact div_pos (mul_pos (pow_pos ht.1 n) ht')
        (pow_pos (sub_pos.mpr (one_lt_exp_iff.mpr ht.1)) _)
    exact rise ⟨hx, hlt.le⟩ ⟨wp, le_rfl⟩ hlt
  · have fall : StrictAntiOn (shape n) (Ici w) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici _)
        (fun t ht => (shape_deriv n (wp.trans_le ht)).continuousAt.continuousWithinAt) ?_
      rw [interior_Ici]
      intro t ht
      have tp : 0 < t := wp.trans ht
      have ht' : signFactor n t < 0 := by
        rw [← h]
        exact dec hw.1.le (hw.1.trans ht).le ht
      rw [(shape_deriv n tp).deriv]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pow_pos tp _) ht')
        (pow_pos (sub_pos.mpr (one_lt_exp_iff.mpr tp)) _)
    exact fall (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgt.le) hgt

/-- Wien's displacement law for radiance per unit wavelength. The maximising
product λT = hc/(kw) is independent of temperature. -/
theorem wien_displacement (hk : 0 < k) (hh : 0 < h) (hc : 0 < c) :
    ∃ b : ℝ, 0 < b ∧ ∀ T : ℝ, 0 < T →
      ∀ l : ℝ, 0 < l → l ≠ b/T →
        2*h*c^2/l^5 / (exp (h*c/(l*k*T))-1) <
        2*h*c^2/(b/T)^5 / (exp (h*c/((b/T)*k*T))-1) := by
  obtain ⟨w, hw, _, peak⟩ := wien_peak (n := 4) (by decide)
  have hw' : 0 < w := lt_trans (by norm_num) hw.1
  let b := h*c/(k*w)
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b, hb, fun T ht l hl hne => ?_⟩
  have e (y : ℝ) (hy : 0 < y) : 2*h*c^2/y^5 / (exp (h*c/(y*k*T))-1) =
      (2*h*c^2*(k*T/(h*c))^5) * shape 4 (h*c/(y*k*T)) := by
    rw [shape, div_eq_mul_inv, div_eq_mul_inv _ (exp _ - 1), ← mul_assoc]
    congr 1
    norm_num
    field_simp
  rw [e l hl, e (b/T) (by positivity), show h*c/(b/T*k*T) = w by unfold b; field_simp]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  refine peak _ (by positivity) ?_
  intro he
  apply hne
  unfold b
  field_simp at he ⊢
  linarith

end
end PhyslibStatisticalMechanics.Radiation
