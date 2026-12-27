/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Ensembles.FermiGas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hydrostatic equilibrium in general relativity

Use geometrised units G = c = 1, areal radius r and time normalised at infinity.
Assume a static spherical perfect fluid with isotropic pressure. The
Tolman–Oppenheimer–Volkoff (TOV) equations are the field equations used here.
We verify the Schwarzschild interior solution with uniform energy density,
0 < C = 2M/R < 8/9 and x = r/R between the centre and the surface. The
compactness threshold proved here applies to this explicit solution.

Separately, a cold, non-interacting Fermi gas with positive rest mass and an
isotropic filled momentum sphere gives a varying-density equation of state.
Its degeneracy pressure and chemical potential obey a differential identity
that relates hydrostatic balance to the constancy of redshifted chemical
potential. Neither model provides a dynamical stability criterion.
-/

namespace PhyslibStatisticalMechanics.Stellar

open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

/-- Covariant radial component of the four-acceleration of a supported observer,
equal to the derivative of the log lapse. Use for r > 2m and r > 0. -/
def gravity (r m P : ℝ) := (m + 4*π*r^3*P) / (r * (r - 2*m))

/-- The mass and pressure equations for a static perfect fluid at one radius.
The regular centre is handled separately to avoid division by zero. -/
def TOVAt (m P : ℝ → ℝ) (e r : ℝ) : Prop :=
  0 < r ∧ 2*m r < r ∧
  HasDerivAt m (4*π*r^2*e) r ∧ HasDerivAt P (-(e + P r) * gravity r (m r) (P r)) r

section UniformDensity

variable {C x R r : ℝ}

/-- Enclosed mass as a fraction of the total mass. -/
def massFraction (x : ℝ) := x^3

/-- The positive square root of the inverse radial metric coefficient. -/
def radial (C x : ℝ) := √(1 - C*x^2)

/-- The surface lapse, matching the exterior Schwarzschild solution. -/
def surface (C : ℝ) := √(1-C)

/-- Proper time per unit time at infinity. -/
def clockRate (C x : ℝ) := (3 * surface C - radial C x) / 2

/-- Pressure divided by uniform energy density. -/
def pressure (C x : ℝ) := (radial C x - surface C) / (3 * surface C - radial C x)

/-- Central pressure divided by energy density. -/
def central (C : ℝ) := (1 - surface C) / (3 * surface C - 1)

/-- Gradient of the pressure ratio with respect to x = r/R. -/
def gradient (C x : ℝ) :=
  -(2 * surface C * C * x) / (radial C x * (3 * surface C - radial C x)^2)

/-- The central lapse is positive precisely below the limiting compactness. -/
theorem central_clock_pos_iff (C : ℝ) : 0 < clockRate C 0 ↔ C < 8/9 := by
  simp only [clockRate, surface, radial, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, sub_zero, sqrt_one]
  have h := Real.lt_sqrt (x := 1/3) (y := 1-C) (by norm_num)
  constructor
  · intro hp
    linarith [h.mp (by linarith)]
  · intro hp
    linarith [h.mpr (by linarith)]

/-- The surface lapse is above one third throughout the regular range. -/
theorem surface_bound (hC : C < 8/9) : 1/3 < surface C :=
  (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1/3)).mpr (by linarith)

private theorem surface_pos (hC : C ∈ Ioo 0 (8/9)) : 0 < surface C :=
  lt_trans (by norm_num) (surface_bound hC.2)

private theorem radial_bounds (hC : C ∈ Ioo 0 (8/9)) (hx : x ∈ Icc 0 1) :
    surface C ≤ radial C x ∧ radial C x ≤ 1 := by
  have hsq : x^2 ≤ 1 := by nlinarith [hx.1, hx.2]
  constructor
  · exact sqrt_le_sqrt (by linarith [mul_le_mul_of_nonneg_left hsq hC.1.le])
  · exact sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith [mul_nonneg hC.1.le (sq_nonneg x)]⟩

private theorem radial_pos (hC : C ∈ Ioo 0 (8/9)) (hx : x ∈ Icc 0 1) : 0 < radial C x :=
  (surface_pos hC).trans_le (radial_bounds hC hx).1

private theorem denominator_pos (hC : C ∈ Ioo 0 (8/9)) (hx : x ∈ Icc 0 1) :
    0 < 3 * surface C - radial C x := by
  linarith [(radial_bounds hC hx).2, surface_bound hC.2]

/-- The clock runs forwards all the way to the centre. -/
theorem clockRate_pos (hC : C ∈ Ioo 0 (8/9)) (hx : x ∈ Icc 0 1) : 0 < clockRate C x :=
  half_pos (denominator_pos hC hx)

/-- The pressure is strictly positive inside the surface. -/
theorem pressure_pos (hC : C ∈ Ioo 0 (8/9)) (hx : x ∈ Ico 0 1) : 0 < pressure C x := by
  have hs : x^2 < 1 := by nlinarith [hx.1, hx.2]
  apply div_pos _ (denominator_pos hC ⟨hx.1, hx.2.le⟩)
  apply sub_pos.mpr
  exact sqrt_lt_sqrt (by linarith [hC.2]) (by linarith [mul_lt_mul_of_pos_left hs hC.1])

/-- At the surface all the mass is enclosed, the pressure vanishes and the
clock matches the exterior value. -/
theorem surface_values (C : ℝ) :
    massFraction 1 = 1 ∧ pressure C 1 = 0 ∧ clockRate C 1 = surface C := by
  simp [massFraction, pressure, radial, surface, clockRate]
  ring

/-- Among physical radii the zero of the pressure uniquely identifies the surface. -/
theorem pressure_zero_iff (hC : C ∈ Ioo 0 (8/9)) (hx : x ∈ Icc 0 1) :
    pressure C x = 0 ↔ x = 1 := by
  constructor
  · intro he
    exact hx.2.eq_or_lt.resolve_right fun hl => (pressure_pos hC ⟨hx.1, hl⟩).ne' he
  · rintro rfl
    exact (surface_values C).2.1

/-- The enthalpy density in units of the energy density, multiplied by
the lapse, is spatially constant. -/
theorem redshifted_enthalpy (hC : C ∈ Ioo 0 (8/9)) (hx : x ∈ Icc 0 1) :
    (1 + pressure C x) * clockRate C x = surface C := by
  have hd := denominator_pos hC hx
  rw [pressure, clockRate, ← mul_div_assoc, add_mul, one_mul, div_mul_cancel₀ _ hd.ne']
  ring

/-- Regular central values, including the vanishing pressure gradient. -/
theorem centre_values (C : ℝ) :
    massFraction 0 = 0 ∧ pressure C 0 = central C ∧ gradient C 0 = 0 := by
  simp [massFraction, pressure, central, radial, gradient]

/-- Central pressure blows up as the regular constant-density family approaches
its limiting compactness from below. -/
theorem central_limit : Tendsto central (𝓝[<] (8/9)) atTop := by
  have hs : Tendsto surface (𝓝[<] (8/9)) (𝓝 (1/3)) := by
    have hc : Continuous surface := (continuous_const.sub continuous_id').sqrt
    have hv : surface (8/9) = 1/3 := by
      rw [surface, show (1:ℝ) - 8/9 = (1/3)^2 by norm_num, sqrt_sq (by norm_num)]
    rw [← hv]
    exact hc.continuousWithinAt
  have hd : Tendsto (fun C => 3 * surface C - 1) (𝓝[<] (8/9)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (hs.const_mul 3).sub_const 1
    · filter_upwards [self_mem_nhdsWithin] with C hC
      exact show (0:ℝ) < 3 * surface C - 1 by linarith [surface_bound (show C < 8/9 from hC)]
  simpa only [central, div_eq_mul_inv, Function.comp_def] using!
    (hs.const_sub 1).pos_mul_atTop (by norm_num) (tendsto_inv_nhdsGT_zero.comp hd)

/-- The pressure profile reduces to the Newtonian uniform-density profile at
small positive compactness. -/
theorem weak_field (hx : x ∈ Icc 0 1) :
    Tendsto (fun C => pressure C x / C) (𝓝[>] 0) (𝓝 ((1-x^2)/4)) := by
  have hs : Tendsto surface (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous surface := (continuous_const.sub continuous_id').sqrt
    simpa [surface] using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hr : Tendsto (fun C => radial C x) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun C => radial C x) := by unfold radial; fun_prop
    simpa [radial] using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hl := (tendsto_const_nhds (x := 1-x^2)).div
    ((hr.add hs).mul ((hs.const_mul 3).sub hr)) (by norm_num)
  rw [show ((1:ℝ)+1)*(3*1-1) = 4 by norm_num] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 8 / 9))] with C hC hC'
  have h : C ∈ Ioo 0 (8/9) := ⟨hC, hC'⟩
  have h1 := surface_pos h
  have h2 := radial_pos h hx
  have h3 := denominator_pos h hx
  have h4 : 0 < C := hC
  have h5 := sq_sqrt (show 0 ≤ 1-C by linarith [h.2])
  have h6 := sq_sqrt (show 0 ≤ 1-C*x^2 by
    nlinarith [h.2, mul_le_mul_of_nonneg_left (show x^2 ≤ 1 by nlinarith [hx.1, hx.2]) h.1.le])
  change surface C ^ 2 = _ at h5
  change radial C x ^ 2 = _ at h6
  simp only [Pi.div_apply]
  rw [pressure]
  field_simp
  congr 1
  nlinarith only [h5, h6]


/-- The metric factor is real and nonzero throughout the star. -/
theorem radial_square (hC : C ∈ Ioo 0 (8/9)) (hx : x ∈ Icc 0 1) :
    radial C x ^ 2 = 1 - C*x^2 := by
  have h : 0 < 1 - C*x^2 := sqrt_pos.mp (radial_pos hC hx)
  exact sq_sqrt h.le

private theorem radial_deriv (hC : C ∈ Ioo 0 (8/9)) (hx : x ∈ Icc 0 1) :
    HasDerivAt (radial C) (-(C*x) / radial C x) x := by
  have h : 0 < 1-C*x^2 := sqrt_pos.mp (radial_pos hC hx)
  have hd := ((((hasDerivAt_id' x).pow 2).const_mul C).const_sub 1).sqrt h.ne'
  convert hd using 1
  · rfl
  · simp [radial]
    ring

/-- The analytic gradient is the derivative at every physical position,
including the centre. -/
theorem pressure_deriv (hC : C ∈ Ioo 0 (8/9)) (hx : x ∈ Icc 0 1) :
    HasDerivAt (pressure C) (gradient C x) x := by
  have hd := radial_deriv hC hx
  have hd' := denominator_pos hC hx
  have hp := radial_pos hC hx
  convert (hd.sub_const (surface C)).div (hd.const_sub (3*surface C)) hd'.ne' using 1
  · rfl
  · simp only [gradient]
    field_simp
    ring

/-- Pressure decreases strictly away from the centre. -/
theorem gradient_neg (hC : C ∈ Ioo 0 (8/9)) (hx : x ∈ Ioc 0 1) :
    gradient C x < 0 := by
  have hs := surface_pos hC
  have hr := radial_pos hC ⟨hx.1.le, hx.2⟩
  have hd := denominator_pos hC ⟨hx.1.le, hx.2⟩
  have hp := hC.1
  have hq := hx.1
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)

/-- Dimensionless TOV pressure equation with the regular central value. -/
theorem gradient_tov (hC : C ∈ Ioo 0 (8/9)) (hx : x ∈ Icc 0 1) :
    gradient C x = -(1 + pressure C x) * (C*x*(1 + 3*pressure C x) / (2*(1-C*x^2))) := by
  have hd := denominator_pos hC hx
  have hr := radial_pos hC hx
  have h1 : 1 + pressure C x = 2*surface C / (3*surface C - radial C x) := by
    rw [pressure, one_add_div hd.ne']
    ring
  have h3 : 1 + 3 * pressure C x = 2 * radial C x / (3*surface C - radial C x) := by
    rw [pressure, ← mul_div_assoc, one_add_div hd.ne']
    ring
  rw [gradient, h1, h3, ← radial_square hC hx]
  field_simp

/-- Uniform energy density determined by R and C = 2M/R. -/
def density (C R : ℝ) := 3*C / (8*π*R^2)

/-- Enclosed mass in geometric units. -/
def enclosed (C R r : ℝ) := (C*R/2) * massFraction (r/R)

/-- Physical pressure at areal radius r. -/
def physicalPressure (C R r : ℝ) := density C R * pressure C (r/R)

/-- The mass equation holds even at the origin. -/
theorem mass_deriv (C r : ℝ) (hR : 0 < R) :
    HasDerivAt (enclosed C R) (4*π*r^2*density C R) r := by
  convert (((hasDerivAt_id' r).div_const R).pow 3).const_mul (C*R/2) using 1
  · rfl
  · simp [density]
    field_simp
    ring

/-- The centre is regular in areal coordinates. -/
theorem regular_centre (hC : C ∈ Ioo 0 (8/9)) (hR : 0 < R) :
    enclosed C R 0 = 0 ∧ 0 < physicalPressure C R 0 ∧ HasDerivAt (physicalPressure C R) 0 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [enclosed, massFraction]
  · rw [physicalPressure, zero_div]
    exact mul_pos (by have := hC.1; unfold density; positivity) (pressure_pos hC (by simp))
  · have h := (pressure_deriv hC (x := 0) (by simp)).comp_of_eq 0
      ((hasDerivAt_id' (0:ℝ)).div_const R) (by simp)
    simpa [Function.comp_def, physicalPressure, gradient] using! h.const_mul (density C R)

private theorem mass_gap (C : ℝ) (hR : 0 < R) (x : ℝ) :
    R*x - 2*enclosed C R (R*x) = R*x*(1-C*x^2) := by
  rw [enclosed, mul_div_cancel_left₀ _ hR.ne', massFraction]
  ring

private theorem gravity_eq (C : ℝ) (hR : 0 < R) (hx : 0 < x) :
    gravity (R*x) (enclosed C R (R*x)) (physicalPressure C R (R*x)) =
      C*x*(1 + 3*pressure C x) / (2*(1-C*x^2)) / R := by
  rw [gravity, mass_gap C hR, enclosed, physicalPressure, mul_div_cancel_left₀ _ hR.ne',
    massFraction, density]
  field_simp
  ring

/-- Verification of both TOV equations at every noncentral radius, including
the surface. The uniform-density solution has r > 2m(r) there. -/
theorem interior_tov (hC : C ∈ Ioo 0 (8/9)) (hR : 0 < R) (hx : x ∈ Ioc 0 1) :
    TOVAt (enclosed C R) (physicalPressure C R) (density C R) (R*x) := by
  have hx' : x ∈ Icc 0 1 := ⟨hx.1.le, hx.2⟩
  have hr : 0 < R*x := mul_pos hR hx.1
  have hg : 0 < 1-C*x^2 := sqrt_pos.mp (radial_pos hC hx')
  refine ⟨hr, sub_pos.mp ?_, mass_deriv _ _ hR, ?_⟩
  · rw [mass_gap C hR]
    exact mul_pos hr hg
  · have h := ((pressure_deriv hC hx').comp_of_eq (R*x) ((hasDerivAt_id' (R*x)).div_const R)
      (mul_div_cancel_left₀ x hR.ne').symm).const_mul (density C R)
    convert h using 1
    · rfl
    · rw [gravity_eq _ hR hx.1, physicalPressure, mul_div_cancel_left₀ _ hR.ne',
        gradient_tov hC hx']
      ring

/-- The interior lapse satisfies the static field equation N' = N g, where
g is the same gravity factor that appears in the pressure equation. -/
theorem interior_clock_deriv (hC : C ∈ Ioo 0 (8/9)) (hR : 0 < R) (hx : x ∈ Ioc 0 1) :
    HasDerivAt (fun r => clockRate C (r/R))
      (clockRate C x * gravity (R*x) (enclosed C R (R*x)) (physicalPressure C R (R*x))) (R*x) := by
  have hx' : x ∈ Icc 0 1 := ⟨hx.1.le, hx.2⟩
  have hd := denominator_pos hC hx'
  have hr := radial_pos hC hx'
  have h3 : 1 + 3 * pressure C x = 2 * radial C x / (3*surface C - radial C x) := by
    rw [pressure, ← mul_div_assoc, one_add_div hd.ne']
    ring
  have h := (((radial_deriv hC hx').const_sub (3*surface C)).div_const 2).comp_of_eq
    (R*x) ((hasDerivAt_id' (R*x)).div_const R) (mul_div_cancel_left₀ x hR.ne').symm
  convert h using 1
  · rfl
  · rw [gravity_eq _ hR hx.1, h3, ← radial_square hC hx', clockRate]
    field_simp

/-- At r = R, m = M and the pressure drops to zero. -/
theorem surface_mass (C : ℝ) (hR : 0 < R) :
    enclosed C R R = C*R/2 ∧ physicalPressure C R R = 0 := by
  simp [enclosed, physicalPressure, div_self hR.ne', (surface_values C).1, (surface_values C).2.1]

end UniformDensity


/-! ## A separate cold Fermi equation of state -/

namespace ColdFermi

variable {A m p : ℝ}

/-- Number density for a filled momentum sphere with Fermi momentum p. The
angular and spin factor A is 4πg/h³ for spin multiplicity g and Planck constant h. -/
def number (A p : ℝ) := A*p^3/3

/-- Local chemical potential including rest mass, in units with c = 1. -/
def chemical (m p : ℝ) := √(m^2+p^2)

/-- Ground-state energy density, including rest energy. -/
def energy (A m p : ℝ) := ∫ q in 0..p, A*q^2*chemical m q

/-- Isotropic pressure from the radial integral of q v/3. -/
def pressure (A m p : ℝ) := ∫ q in 0..p, A*q^4/(3*chemical m q)

/-- The same momentum count as the nonrelativistic Fermi gas, using the
nonrelativistic energy only to label the cutoff in that count. -/
theorem count_eq (hm : 0 < m) (hp : 0 ≤ p) (g h : ℝ) :
    number (4*π*g/h^3) p =
      FermiGas.count (FermiGas.coefficient g m h) (p^2/(2*m)) := by
  rw [FermiGas.count_eq_momentum_integral hm (by positivity),
    mul_div_cancel₀ _ (by positivity : 2*m ≠ 0), sqrt_sq hp,
    intervalIntegral.integral_const_mul, integral_pow]
  norm_num [number]
  ring

/-- The chemical potential is strictly positive for positive rest mass. -/
theorem chemical_pos (hm : 0 < m) (p : ℝ) : 0 < chemical m p := by
  unfold chemical
  positivity

/-- Derivative of the local Fermi energy with respect to the momentum cutoff. -/
theorem chemical_deriv (hm : 0 < m) (p : ℝ) :
    HasDerivAt (chemical m) (p / chemical m p) p := by
  have h := (((hasDerivAt_id' p).pow 2).const_add (m^2)).sqrt (by dsimp; positivity)
  convert h using 1
  · rfl
  · simp [chemical]
    ring

private theorem energy_cont (A m : ℝ) : Continuous (fun q => A*q^2*chemical m q) := by
  unfold chemical
  fun_prop

private theorem pressure_cont (A : ℝ) (hm : 0 < m) :
    Continuous (fun q => A*q^4/(3*chemical m q)) := by
  have hc : Continuous (chemical m) := by unfold chemical; fun_prop
  exact (continuous_const.mul (continuous_id'.pow 4)).div (continuous_const.mul hc) fun q =>
    (mul_pos (by norm_num : (0:ℝ) < 3) (chemical_pos hm q)).ne'

/-- Adding a momentum shell increases the energy by μ times its particle count. -/
theorem energy_deriv (A m p : ℝ) :
    HasDerivAt (energy A m) (A*p^2*chemical m p) p :=
  intervalIntegral.integral_hasDerivAt_right ((energy_cont A m).intervalIntegrable 0 p)
    ((energy_cont A m).stronglyMeasurableAtFilter _ _) (energy_cont A m).continuousAt

/-- Pressure derivative from the momentum integral. -/
theorem pressure_deriv (A p : ℝ) (hm : 0 < m) :
    HasDerivAt (pressure A m) (A*p^4/(3*chemical m p)) p :=
  intervalIntegral.integral_hasDerivAt_right ((pressure_cont A hm).intervalIntegrable 0 p)
    ((pressure_cont A hm).stronglyMeasurableAtFilter _ _) (pressure_cont A hm).continuousAt

/-- Zero-temperature enthalpy identity e + P = nμ, proved by integrating
the derivative of the boundary product nμ. -/
theorem enthalpy (A p : ℝ) (hm : 0 < m) :
    energy A m p + pressure A m p = number A p * chemical m p := by
  have hd (q : ℝ) (_ : q ∈ uIcc 0 p) :
      HasDerivAt (fun q => number A q * chemical m q)
        (A*q^2*chemical m q + A*q^4/(3*chemical m q)) q := by
    convert ((((hasDerivAt_id' q).pow 3).const_mul A).div_const 3).mul (chemical_deriv hm q) using 1
    · rfl
    · simp
      ring
  rw [energy, pressure, ← intervalIntegral.integral_add
    ((energy_cont A m).intervalIntegrable 0 p) ((pressure_cont A hm).intervalIntegrable 0 p),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((energy_cont A m).add (pressure_cont A hm)).intervalIntegrable 0 p)]
  simp [number]

/-- The cold ideal Fermi pressure is nonnegative and no larger than a third
of the total energy density. -/
theorem pressure_bounds (hA : 0 < A) (hm : 0 < m) (hp : 0 ≤ p) :
    0 ≤ pressure A m p ∧ pressure A m p ≤ energy A m p / 3 := by
  constructor
  · exact intervalIntegral.integral_nonneg_of_forall hp fun q =>
      div_nonneg (by positivity) (mul_nonneg (by norm_num) (chemical_pos hm q).le)
  · rw [pressure, energy, ← intervalIntegral.integral_div]
    apply intervalIntegral.integral_mono_on hp ((pressure_cont A hm).intervalIntegrable 0 p)
      (((energy_cont A m).div_const 3).intervalIntegrable 0 p)
    intro q _
    have hq := chemical_pos hm q
    have hs : chemical m q ^ 2 = m^2 + q^2 := sq_sqrt (by positivity)
    field_simp
    nlinarith [mul_nonneg (sq_nonneg q) (sq_nonneg m)]

/-- The squared sound speed dP/de of the one-component cold gas, parameterised
by Fermi momentum, is subluminal. -/
theorem sound_speed (hA : 0 < A) (hm : 0 < m) (hp : 0 < p) :
    deriv (pressure A m) p / deriv (energy A m) p = p^2 / (3*(m^2+p^2)) ∧
      p^2 / (3*(m^2+p^2)) < 1/3 := by
  constructor
  · have hq := chemical_pos hm p
    have hs : chemical m p ^ 2 = m^2 + p^2 := sq_sqrt (by positivity)
    rw [(pressure_deriv A p hm).deriv, (energy_deriv A m p).deriv]
    field_simp
    nlinarith
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_pos_of_pos hm]


/-- Cold hydrostatic equilibrium is equivalent to a vanishing derivative
of the redshifted chemical potential. Here M, N and p are the enclosed mass,
lapse and Fermi momentum as functions of areal radius. Assume the mass and
lapse equations, differentiability of the momentum profile and nonzero matter
density at the radius in question. No uniform-density assumption is made. -/
theorem hydrostatic_iff {M N p : ℝ → ℝ} {r p' : ℝ} (hA : 0 < A) (hm : 0 < m)
    (hr : 0 < r) (hgap : 2 * M r < r) (hp : 0 < p r) (hN : 0 < N r)
    (hM' : HasDerivAt M (4*π*r^2*energy A m (p r)) r)
    (hp' : HasDerivAt p p' r)
    (hN' : HasDerivAt N (N r * gravity r (M r) (pressure A m (p r))) r) :
    TOVAt M (fun t => pressure A m (p t)) (energy A m (p r)) r ↔
      HasDerivAt (fun t => N t * chemical m (p t)) 0 r := by
  let g := gravity r (M r) (pressure A m (p r))
  let μ' := p r / chemical m (p r) * p'
  have hn : 0 < number A (p r) := by unfold number; positivity
  have dP : HasDerivAt (fun t => pressure A m (p t)) (number A (p r) * μ') r := by
    apply ((pressure_deriv A (p r) hm).comp r hp').congr_deriv
    unfold μ' number
    ring
  have dμ : HasDerivAt (fun t => N t * chemical m (p t))
      (N r * (μ' + chemical m (p r) * g)) r := by
    apply (hN'.mul ((chemical_deriv hm (p r)).comp r hp')).congr_deriv
    simp only [Function.comp_apply, μ', g]
    ring
  constructor
  · intro h
    have he := dP.unique h.2.2.2
    rw [enthalpy A (p r) hm] at he
    apply dμ.congr_deriv
    have hs : μ' + chemical m (p r) * g = 0 := by
      apply mul_left_cancel₀ hn.ne'
      rw [mul_add, he, mul_zero]
      unfold g
      ring
    rw [hs, mul_zero]
  · intro h
    have hs := (mul_eq_zero.mp (dμ.unique h)).resolve_left hN.ne'
    refine ⟨hr, hgap, hM', dP.congr_deriv ?_⟩
    rw [enthalpy A (p r) hm, eq_neg_of_add_eq_zero_left hs]
    unfold g
    ring

end ColdFermi

end

end PhyslibStatisticalMechanics.Stellar
