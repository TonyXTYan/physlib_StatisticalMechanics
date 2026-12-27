/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Ensembles.Radiation

/-!
# Collisionless transfer of radiation

The input is conservation of specific intensity divided by the cube of
ordinary frequency along one ray. The positive frequency ratio g is received
over emitted and is assumed frequency independent. No absorption, scattering
or fresh emission occurs along the ray. The bolometric result is per unit
solid angle. A source's observed flux also depends on its apparent extent.

These statements apply whenever the transfer law holds. The ray geometry
and frequency ratio are external physical inputs.
-/

namespace PhyslibStatisticalMechanics.RadiativeTransfer

open Real MeasureTheory Set

noncomputable section

variable {I J : ℝ → ℝ} {g k h c T T' ν l : ℝ}

/-- Invariance of Iν/ν³, evaluated at corresponding positive frequencies. -/
def AlongRay (g : ℝ) (I J : ℝ → ℝ) : Prop :=
  ∀ ν : ℝ, 0 < ν → J (g*ν) / (g*ν)^3 = I ν / ν^3

/-- Ratio g of observed to emitted frequency gives ratio g³
of specific intensities per Hz at the corresponding frequencies. -/
theorem specific (hg : 0 < g) (ray : AlongRay g I J) (hν : 0 < ν) :
    J (g*ν) = g^3 * I ν := by
  have e := ray ν hν
  field_simp at e
  simpa [mul_comm] using e

/-- The ordinary frequency change of variables contributes a further
factor g to an integrated spectrum. Integrability is preserved. -/
theorem integrate_dilation (hg : 0 < g) {a : ℝ} (hi : IntegrableOn I (Ioi 0))
    (shift : ∀ x, 0 < x → J (g*x) = a * I x) :
    IntegrableOn J (Ioi 0) ∧
      (∫ y in Ioi 0, J y) = (g*a) * ∫ x in Ioi 0, I x := by
  have eq : EqOn (fun x => J (g*x)) (fun x => a * I x) (Ioi 0) := fun x hx => shift x hx
  constructor
  · have hs := integrableOn_Ioi_comp_mul_left_iff J 0 hg
    rw [mul_zero] at hs
    exact hs.mp (IntegrableOn.congr_fun (Integrable.const_mul hi a) eq.symm measurableSet_Ioi)
  · have hs := integral_comp_mul_left_Ioi' J 0 hg
    rw [mul_zero, smul_eq_mul, setIntegral_congr_fun measurableSet_Ioi eq, integral_const_mul] at hs
    exact hs.symm.trans (mul_assoc _ _ _).symm

/-- Bolometric intensity along a ray scales as g⁴, including convergence
of the received integral whenever the emitted spectrum is integrable. -/
theorem bolometric (hg : 0 < g) (ray : AlongRay g I J) (hi : IntegrableOn I (Ioi 0)) :
    IntegrableOn J (Ioi 0) ∧
      (∫ ν in Ioi 0, J ν) = g^4 * ∫ ν in Ioi 0, I ν := by
  rw [show g^4 = g*g^3 by ring]
  exact integrate_dilation hg hi fun _ hν => specific hg ray hν

/-- Specific intensity per Hz of an isotropic Planck field, obtained by
multiplying the energy density per Hz by c/(4π). -/
def planck (k h c T ν : ℝ) : ℝ := c/(4*π) * Radiation.spectrum k h c T ν

/-- Planck radiance in ordinary frequency with the two photon polarisations. -/
theorem planck_eq (hc : 0 < c) (k h T ν : ℝ) :
    planck k h c T ν = 2*h*ν^3/c^2 / (exp (h*ν/(k*T)) - 1) := by
  rw [planck, Radiation.spectrum]
  field_simp
  ring

/-- Integrating over all positive frequencies gives the Stefan–Boltzmann
flux divided by π. The result is strictly positive, so the integral converges. -/
theorem planck_integral (hk : 0 < k) (hh : 0 < h) (hc : 0 < c) (hT : 0 < T) :
    (∫ ν in Ioi 0, planck k h c T ν) = 2*π^4*k^4/(15*h^3*c^2) * T^4 := by
  unfold planck
  rw [integral_const_mul, Radiation.energy_density hk hh hc hT, Radiation.coefficient]
  field_simp
  ring

/-- The Planck radiance is integrable for positive parameters. -/
theorem integrable_planck (hk : 0 < k) (hh : 0 < h) (hc : 0 < c) (hT : 0 < T) :
    IntegrableOn (planck k h c T) (Ioi 0) := by
  by_contra hni
  have eq := planck_integral hk hh hc hT
  rw [integral_undef hni] at eq
  exact (show 0 < 2*π^4*k^4/(15*h^3*c^2)*T^4 by positivity).ne eq

/-- The received Planck spectrum has the shape of a blackbody at g T. -/
theorem planck_transfer (hg : 0 < g) (ray : AlongRay g (planck k h c T) J)
    (hν : 0 < ν) : J ν = planck k h c (g*T) ν := by
  have eq := specific hg ray (div_pos hν hg)
  rw [mul_div_cancel₀ _ hg.ne'] at eq
  rw [eq, planck, planck, Radiation.spectrum, Radiation.spectrum,
    show h*(ν/g)/(k*T) = h*ν/(k*(g*T)) by ring]
  simp only [div_eq_mul_inv]
  field_simp

/-- Transfer between two positive-temperature blackbodies holds exactly
when T' = g T. For static observers g = A/B, this is Tolman's relation. -/
theorem planck_iff (hk : 0 < k) (hh : 0 < h) (hc : 0 < c) (hT : 0 < T)
    (hT' : 0 < T') (hg : 0 < g) :
    AlongRay g (planck k h c T) (planck k h c T') ↔ T' = g*T := by
  constructor
  · intro ray
    have he := (bolometric hg ray (integrable_planck hk hh hc hT)).2
    rw [planck_integral hk hh hc hT, planck_integral hk hh hc hT', mul_left_comm,
      ← mul_pow] at he
    exact (pow_left_inj₀ hT'.le (mul_pos hg hT).le (by decide : 4 ≠ 0)).mp
      (mul_left_cancel₀ (by positivity) he)
  · rintro rfl ν hν
    rw [planck_eq hc, planck_eq hc,
      show h*(g*ν)/(k*(g*T)) = h*ν/(k*T) by field_simp]
    simp only [div_eq_mul_inv]
    field_simp

/-- Convert intensity per Hz to intensity per unit wavelength. Here the
wavelength and the length in c use the same unit. -/
def perWavelength (c : ℝ) (I : ℝ → ℝ) (l : ℝ) : ℝ := (c/l^2) * I (c/l)

/-- The Jacobian in the wavelength conversion preserves the integral over
the positive domain. The substitution uses ν = c/λ. -/
theorem integral_wavelength (hc : 0 < c) (I : ℝ → ℝ) :
    (∫ l in Ioi 0, perWavelength c I l) = ∫ ν in Ioi 0, I ν := by
  have h₁ := integral_comp_mul_left_Ioi' I 0 hc
  rw [mul_zero, smul_eq_mul,
    ← integral_comp_rpow_Ioi (fun x => I (c*x)) (by norm_num : (-1:ℝ) ≠ 0),
    ← integral_const_mul] at h₁
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi ?_) h₁
  intro l hl
  dsimp only
  rw [perWavelength, show (-1:ℝ)-1 = -2 by norm_num, rpow_neg (le_of_lt hl), rpow_two,
    rpow_neg_one, abs_neg, abs_one, smul_eq_mul]
  simp only [div_eq_mul_inv]
  ring

/-- Planck intensity per unit wavelength includes λ⁻⁵. -/
theorem planck_wavelength (hc : 0 < c) (hl : 0 < l) (k h T : ℝ) :
    perWavelength c (planck k h c T) l = 2*h*c^2/l^5 / (exp (h*c/(l*k*T))-1) := by
  rw [perWavelength, planck_eq hc, show h*(c/l)/(k*T) = h*c/(l*k*T) by ring]
  simp only [div_eq_mul_inv]
  field_simp

/-- At corresponding wavelengths the factor is g⁵, since the wavelength
interval itself shrinks by g. -/
theorem wavelength_transfer (hc : 0 < c) (hg : 0 < g) (ray : AlongRay g I J)
    (hl : 0 < l) :
    perWavelength c J (l/g) = g^5 * perWavelength c I l := by
  rw [perWavelength, perWavelength, show c/(l/g) = g*(c/l) by field_simp,
    specific hg ray (div_pos hc hl)]
  field_simp

/-- Wavelength conversion preserves integrability, so the integral identity
for a finite incident spectrum is an equality of convergent integrals. -/
theorem integrable_wavelength (hc : 0 < c) (hi : IntegrableOn I (Ioi 0)) :
    IntegrableOn (perWavelength c I) (Ioi 0) := by
  have hi' := (integrableOn_Ioi_comp_mul_left_iff I 0 hc).mpr (by simpa)
  have hs := (integrableOn_Ioi_comp_rpow_iff (fun x => I (c*x))
    (by norm_num : (-1:ℝ) ≠ 0)).mpr hi'
  refine IntegrableOn.congr_fun (Integrable.const_mul hs c) ?_ measurableSet_Ioi
  intro l hl
  dsimp only
  rw [perWavelength, show (-1:ℝ)-1 = -2 by norm_num, rpow_neg (le_of_lt hl), rpow_two,
    rpow_neg_one, abs_neg, abs_one, smul_eq_mul]
  simp only [div_eq_mul_inv]
  ring

/-- With c in metres per second and λ in micrometres, multiplying the
per-metre density by 10⁻⁶ gives the same total intensity on integration. -/
theorem integral_per_micrometre (hc : 0 < c) (I : ℝ → ℝ) :
    (∫ l in Ioi 0, (1/10^6 : ℝ) * perWavelength c I (1/10^6 * l)) =
      ∫ ν in Ioi 0, I ν := by
  rw [integral_const_mul, ← integral_wavelength hc I]
  simpa only [mul_zero, smul_eq_mul] using integral_comp_mul_left_Ioi'
    (perWavelength c I) 0 (by norm_num : (0:ℝ) < 1/10^6)

end
end PhyslibStatisticalMechanics.RadiativeTransfer
