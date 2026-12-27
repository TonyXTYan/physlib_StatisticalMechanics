/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Maxwell–Jüttner gas in its rest frame

Assume an isotropic classical ideal gas of massive particles at positive temperature.
Write u = |p|/(mc), z = mc²/(k_B T) and γ = √(1+u²). We use the rest-frame momentum
volume d³p, suppressing the constant factor 4π(mc)³. In particular there is no extra
1/γ in the radial probability law. Subtracting the rest energy in the exponential
multiplies every unnormalised integral by exp z and leaves expectations unchanged.

We prove convergence, identify the normaliser using the hyperbolic integral for K₂,
derive the ideal-gas pressure from momentum flux and relate the energy fluctuations
to the temperature derivative. The moment recurrence gives the ultra-relativistic
and nonrelativistic limits. All integrals here are continuum integrals.
-/

namespace PhyslibStatisticalMechanics.Juttner

noncomputable section

open Real Filter MeasureTheory Set
open scoped Topology

/-- Lorentz factor as a function of the magnitude of momentum in units of mc. -/
def lorentz (u : ℝ) := √(1 + u^2)

/-- Kinetic energy divided by the rest energy. -/
def kinetic (u : ℝ) := lorentz u - 1

/-- The Boltzmann factor with the rest energy subtracted. -/
def weight (z u : ℝ) := exp (-z * kinetic u)

/-- Radial weight for the rest-frame measure d³p. -/
def density (z u : ℝ) := u^2 * weight z u

/-- Unnormalised nth moment of the kinetic energy in units of mc². -/
def moment (n : ℕ) (z : ℝ) := ∫ u in Ioi 0, kinetic u ^ n * density z u

/-- Radial partition integral with the constant rest energy removed. -/
def scaledZ (z : ℝ) := ∫ u in Ioi 0, density z u

/-- Normalised expectation of a radial observable, provided it is integrable. -/
def mean (z : ℝ) (f : ℝ → ℝ) := (∫ u in Ioi 0, f u * density z u) / scaledZ z

variable {u z : ℝ}

/-- Mass shell with positive rest mass. -/
theorem lorentz_sq (u : ℝ) : lorentz u ^ 2 = 1 + u ^ 2 :=
  sq_sqrt (by positivity)

/-- The Lorentz factor is at least one. -/
theorem one_le_lorentz (u : ℝ) : 1 ≤ lorentz u := by
  exact (Real.le_sqrt zero_le_one (by positivity)).mpr (by nlinarith [sq_nonneg u])

/-- Positive rest mass excludes a zero Lorentz factor. -/
theorem lorentz_pos (u : ℝ) : 0 < lorentz u := lt_of_lt_of_le zero_lt_one (one_le_lorentz u)

/-- Massive particles have speed strictly below c. -/
theorem lt_lorentz (u : ℝ) : u < lorentz u := by
  nlinarith [lorentz_sq u, lorentz_pos u]

/-- The relativistic kinetic energy lies between zero and pc. -/
theorem kinetic_bounds (hu : 0 ≤ u) : 0 ≤ kinetic u ∧ kinetic u ≤ u := by
  refine ⟨sub_nonneg.mpr (one_le_lorentz u), sub_le_iff_le_add.mpr ?_⟩
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩

/-- Differentiating the dispersion gives the particle speed in units of c. -/
theorem lorentz_deriv (u : ℝ) : HasDerivAt lorentz (u / lorentz u) u := by
  have h := (((hasDerivAt_id' u).pow 2).const_add 1).sqrt (by dsimp; positivity)
  convert h using 1
  · rfl
  · simp [lorentz]
    ring

private theorem weight_deriv (z u : ℝ) :
    HasDerivAt (weight z) (-z * (u / lorentz u) * weight z u) u := by
  simpa only [weight, kinetic, mul_comm] using!
    (((lorentz_deriv u).sub_const 1).const_mul (-z)).exp

private theorem weight_bound (hz : 0 < z) (u : ℝ) :
    weight z u ≤ exp z * exp (-z * u) := by
  rw [weight, ← exp_add, exp_le_exp, kinetic]
  nlinarith [lt_lorentz u]

private theorem weight_cont (z : ℝ) : Continuous (weight z) :=
  continuous_iff_continuousAt.mpr fun u => (weight_deriv z u).continuousAt

private theorem kinetic_cont : Continuous kinetic :=
  (continuous_iff_continuousAt.mpr fun u => (lorentz_deriv u).continuousAt).sub continuous_const

private theorem tail_integrable (n : ℕ) (hz : 0 < z) :
    IntegrableOn (fun u => u ^ n * weight z u) (Ioi 0) := by
  have hi : IntegrableOn (fun u => u ^ n * exp (-z * u)) (Ioi 0) := by
    simpa only [rpow_one, Real.rpow_natCast_mul, Real.rpow_natCast] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (by linarith [(Nat.cast_nonneg (α := ℝ) n)])
        (p := 1) zero_lt_one hz
  apply Integrable.mono' (hi.const_mul (exp z))
    (((continuous_id'.pow n).mul (weight_cont z)).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu' : 0 < u := hu
  change ‖u ^ n * weight z u‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ u ^ n * weight z u by unfold weight; positivity)]
  exact (mul_le_mul_of_nonneg_left (weight_bound hz u) (by positivity : 0 ≤ u ^ n)).trans_eq
    (by ring)

/-- Exponential decay dominates every power of momentum, including all boundary
terms used in the momentum integrations by parts. -/
theorem tail_limit (n : ℕ) (hz : 0 < z) :
    Tendsto (fun u => u ^ n * weight z u) atTop (𝓝 0) := by
  have ht : Tendsto (fun u => exp z * (u ^ n * exp (-z * u))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n z hz).const_mul (exp z)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    dsimp [weight]
    positivity
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    exact (mul_le_mul_of_nonneg_left (weight_bound hz u) (by positivity : 0 ≤ u ^ n)).trans_eq
      (by ring)

/-- Every nonnegative integer energy moment exists at positive inverse temperature. -/
theorem moment_integrable (n : ℕ) (hz : 0 < z) :
    IntegrableOn (fun u => kinetic u ^ n * density z u) (Ioi 0) := by
  apply Integrable.mono' (tail_integrable (n+2) hz)
    (((kinetic_cont.pow n).mul ((continuous_id'.pow 2).mul (weight_cont z))).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu' : 0 < u := hu
  obtain ⟨hk, hk'⟩ := kinetic_bounds hu'.le
  dsimp [density]
  rw [abs_of_nonneg (show 0 ≤ kinetic u ^ n * (u^2 * weight z u) by unfold weight; positivity),
    pow_add, mul_assoc]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk hk' n) (by unfold weight; positivity)

private theorem integral_pos_on_Ioi {f : ℝ → ℝ} (hi : IntegrableOn f (Ioi 0))
    (hp : ∀ u : ℝ, 0 < u → 0 < f u) : 0 < ∫ u in Ioi 0, f u := by
  apply (integral_pos_iff_support_of_nonneg_ae _ hi).2
  · rw [Measure.restrict_apply' measurableSet_Ioi]
    exact lt_of_lt_of_le (isOpen_Ioi.measure_pos volume (nonempty_Ioi (a := (0 : ℝ)))) (measure_mono fun u hu => ⟨(hp u hu).ne', hu⟩)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using (hp u hu).le

/-- The partition integral is strictly positive. -/
theorem scaledZ_pos (hz : 0 < z) : 0 < scaledZ z := by
  apply integral_pos_on_Ioi (tail_integrable 2 hz)
  intro u hu
  unfold weight
  positivity

/-- The zeroth moment is the partition integral with the rest energy removed. -/
@[simp] theorem moment_zero (z : ℝ) : moment 0 z = scaledZ z := by
  simp [moment, scaledZ]

/-- The scaled density gives a probability measure after normalisation. -/
theorem mean_one (hz : 0 < z) : mean z (fun _ => 1) = 1 := by
  simpa [mean, scaledZ] using div_self (scaledZ_pos hz).ne'


private theorem lorentz_cont : Continuous lorentz :=
  continuous_iff_continuousAt.mpr fun u => (lorentz_deriv u).continuousAt

private theorem density_cont (z : ℝ) : Continuous (density z) :=
  (continuous_id'.pow 2).mul (weight_cont z)

/-- Pressure divided by the number density and k_B T. The momentum flux
along any axis is a third of p⋅v on angular averaging. -/
def pressure (z : ℝ) := z / 3 * mean z (fun u => u^2 / lorentz u)

private theorem flux_integrable (hz : 0 < z) :
    IntegrableOn (fun u => u^2 / lorentz u * density z u) (Ioi 0) := by
  have hc : Continuous (fun u => u^2 / lorentz u * density z u) :=
    ((continuous_id'.pow 2).div lorentz_cont fun u => (lorentz_pos u).ne').mul (density_cont z)
  apply Integrable.mono' (tail_integrable 4 hz) hc.aestronglyMeasurable
  filter_upwards with u
  have hd : 0 ≤ density z u := by unfold density weight; positivity
  rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (sq_nonneg u) (lorentz_pos u).le) hd)]
  refine (mul_le_mul_of_nonneg_right (div_le_self (sq_nonneg u) (one_le_lorentz u)) hd).trans_eq ?_
  unfold density
  ring

/-- Integrating the derivative of u³ exp(−z(γ−1)) yields the ideal gas law.
The boundary term at infinity vanishes for every z > 0. -/
theorem pressure_eq_one (hz : 0 < z) : pressure z = 1 := by
  have hd (u : ℝ) (_ : u ∈ Ici 0) :
      HasDerivAt (fun v => v ^ 3 * weight z v)
        (3 * density z u - z * (u^2 / lorentz u * density z u)) u := by
    convert ((hasDerivAt_id' u).pow 3).mul (weight_deriv z u) using 1
    simp [density]
    ring
  have hi : IntegrableOn (density z) (Ioi 0) := tail_integrable 2 hz
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd
    ((hi.const_mul 3).sub ((flux_integrable hz).const_mul z)) (tail_limit 3 hz)
  rw [integral_sub (hi.const_mul 3) ((flux_integrable hz).const_mul z),
    integral_const_mul, integral_const_mul] at h
  change 3 * scaledZ z - z * _ = _ at h
  simp only [zero_pow (by decide : 3 ≠ 0), zero_mul, sub_zero] at h
  unfold pressure mean
  have hZ := scaledZ_pos hz
  rw [div_mul_div_comm, div_eq_iff (mul_pos (by norm_num) hZ).ne']
  rw [one_mul]
  linarith

/-- Speed in units of c. -/
def speed (u : ℝ) := u / lorentz u

private theorem speed_integrable (hz : 0 < z) :
    IntegrableOn (fun u => speed u * density z u) (Ioi 0) := by
  have hc : Continuous (fun u => speed u * density z u) :=
    (continuous_id'.div lorentz_cont fun u => (lorentz_pos u).ne').mul (density_cont z)
  apply Integrable.mono' (tail_integrable 2 hz) hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu' : 0 < u := hu
  have hd : 0 ≤ density z u := by unfold density weight; positivity
  rw [speed, Real.norm_of_nonneg (mul_nonneg (div_nonneg hu'.le (lorentz_pos u).le) hd)]
  exact mul_le_of_le_one_left hd ((div_le_one (lorentz_pos u)).mpr (lt_lorentz u).le)

/-- At finite positive temperature massive particles travel at positive mean speed below c. -/
theorem mean_speed_bounds (hz : 0 < z) : 0 < mean z speed ∧ mean z speed < 1 := by
  have hi : IntegrableOn (density z) (Ioi 0) := tail_integrable 2 hz
  have hs := speed_integrable hz
  have hd (u : ℝ) (hu : 0 < u) : 0 < density z u := by unfold density weight; positivity
  constructor
  · exact div_pos (integral_pos_on_Ioi hs fun u hu =>
      mul_pos (div_pos hu (lorentz_pos u)) (hd u hu)) (scaledZ_pos hz)
  · rw [mean, div_lt_one (scaledZ_pos hz), ← sub_pos, scaledZ, ← integral_sub hi hs]
    apply integral_pos_on_Ioi (hi.sub hs)
    intro u hu
    exact sub_pos.mpr (mul_lt_of_lt_one_left (hd u hu)
      ((div_lt_one (lorentz_pos u)).mpr (lt_lorentz u)))


/-- The mean speed follows from a second momentum integral. This expression uses
the scaled normaliser so all exponentials have nonpositive arguments. -/
theorem mean_speed (hz : 0 < z) : mean z speed = 2 * (z + 1) / (z^3 * scaledZ z) := by
  let f (u : ℝ) := (z^2 * u^2 + 2*z * lorentz u + 2) * weight z u
  have hd (u : ℝ) (_ : u ∈ Ici 0) :
      HasDerivAt f (-(z^3) * (speed u * density z u)) u := by
    have dh := ((((hasDerivAt_id' u).pow 2).const_mul (z^2)).add
      ((lorentz_deriv u).const_mul (2*z))).add_const 2
    convert dh.mul (weight_deriv z u) using 1
    simp [speed, density]
    have hl := lorentz_pos u
    field_simp
    ring
  have h0 : Tendsto (weight z) atTop (𝓝 0) := by simpa using tail_limit 0 hz
  have hγ : Tendsto (fun u => lorentz u * weight z u) atTop (𝓝 0) := by
    have ht := (tail_limit 1 hz).add h0
    rw [zero_add] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · exact Eventually.of_forall fun u => mul_nonneg (lorentz_pos u).le (exp_pos _).le
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
      exact (mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mp (kinetic_bounds hu).2)
        (show 0 ≤ weight z u from (exp_pos _).le)).trans_eq (by ring)
  have ht : Tendsto f atTop (𝓝 0) := by
    have h := (((tail_limit 2 hz).const_mul (z^2)).add
      (hγ.const_mul (2*z))).add (h0.const_mul 2)
    simp only [mul_zero, add_zero] at h
    exact h.congr fun u => by unfold f; ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd
    ((speed_integrable hz).const_mul (-(z^3))) ht
  rw [integral_const_mul, show f 0 = 2*z + 2 by simp [f, weight, kinetic, lorentz]] at h
  rw [mean, div_eq_div_iff (scaledZ_pos hz).ne' (mul_pos (pow_pos hz 3) (scaledZ_pos hz)).ne']
  linear_combination -scaledZ z * h

/-- Modified Bessel function K₂ on positive arguments, defined by its
hyperbolic integral representation. -/
def besselK2 (z : ℝ) := ∫ t in Ioi 0, cosh (2*t) * exp (-z * cosh t)

private def kernel (z u : ℝ) := (1 + 2*u^2) / lorentz u * weight z u

private theorem kernel_integrable (hz : 0 < z) : IntegrableOn (kernel z) (Ioi 0) := by
  have hc : Continuous (kernel z) :=
    ((continuous_const.add (continuous_const.mul (continuous_id'.pow 2))).div
      lorentz_cont fun u => (lorentz_pos u).ne').mul (weight_cont z)
  apply Integrable.mono' ((tail_integrable 0 hz).add ((tail_integrable 2 hz).const_mul 2))
    hc.aestronglyMeasurable
  filter_upwards with u
  have hn : 0 ≤ 1 + 2*u^2 := by positivity
  have hw : 0 ≤ weight z u := (Real.exp_pos _).le
  rw [kernel, Real.norm_of_nonneg (mul_nonneg (div_nonneg hn (lorentz_pos u).le) hw)]
  exact (mul_le_mul_of_nonneg_right (div_le_self hn (one_le_lorentz u)) hw).trans_eq (by simp only [Pi.add_apply]; ring)

private theorem kernel_integral (z : ℝ) :
    (∫ u in Ioi 0, kernel z u) = exp z * besselK2 z := by
  have him : sinh '' Ioi 0 = Ioi (0 : ℝ) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact sinh_pos_iff.mpr hx
    · exact fun hy => ⟨arsinh y, arsinh_pos_iff.mpr hy, sinh_arsinh y⟩
  have hc := integral_image_eq_integral_abs_deriv_smul (s := Ioi 0) measurableSet_Ioi
    (fun x _ => (hasDerivAt_sinh x).hasDerivWithinAt) sinh_injective.injOn (kernel z)
  rw [him] at hc
  rw [hc, besselK2, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  have hl : lorentz (sinh t) = cosh t := by
    rw [lorentz, add_comm, ← cosh_sq, sqrt_sq (cosh_pos t).le]
  dsimp only
  rw [abs_of_pos (cosh_pos t), smul_eq_mul, kernel, weight, kinetic, hl,
    show -z * (cosh t - 1) = z + -z * cosh t by ring, exp_add,
    cosh_two_mul, cosh_sq]
  have h := cosh_pos t
  field_simp
  ring

private theorem boundary_limit (hz : 0 < z) :
    Tendsto (fun u => u * lorentz u * weight z u) atTop (𝓝 0) := by
  have ht := (tail_limit 2 hz).add (tail_limit 1 hz)
  rw [zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    exact mul_nonneg (mul_nonneg hu (lorentz_pos u).le) (exp_pos _).le
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    have hl := sub_le_iff_le_add.mp (kinetic_bounds hu).2
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hu)
      (show 0 ≤ weight z u from (exp_pos _).le)).trans_eq (by ring)

/-- The rest-frame radial normaliser. Substitute u = sinh t in K₂ and
integrate the derivative of u γ exp(−z(γ−1)). -/
theorem scaledZ_eq_bessel (hz : 0 < z) : scaledZ z = exp z * besselK2 z / z := by
  have hd (u : ℝ) (_ : u ∈ Ici 0) :
      HasDerivAt (fun v => v * lorentz v * weight z v)
        (kernel z u - z * density z u) u := by
    convert ((hasDerivAt_id' u).mul (lorentz_deriv u)).mul (weight_deriv z u) using 1
    simp [kernel, density]
    have hp := lorentz_pos u
    field_simp
    linear_combination -weight z u * lorentz_sq u
  have hi : IntegrableOn (density z) (Ioi 0) := tail_integrable 2 hz
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd
    ((kernel_integrable hz).sub (hi.const_mul z)) (boundary_limit hz)
  rw [integral_sub (kernel_integrable hz) (hi.const_mul z), kernel_integral, integral_const_mul,
    zero_mul, zero_mul, sub_zero] at h
  rw [eq_div_iff hz.ne', mul_comm]
  exact (sub_eq_zero.mp h).symm

/-- With the rest energy retained, the momentum integral is K₂(z)/z. -/
theorem unscaled_integral (hz : 0 < z) :
    (∫ u in Ioi 0, u^2 * exp (-z * lorentz u)) = besselK2 z / z := by
  have he (u : ℝ) : density z u = exp z * (u^2 * exp (-z * lorentz u)) := by
    rw [density, weight, kinetic, show -z * (lorentz u - 1) = z + -z * lorentz u by ring, exp_add]
    ring
  have h := scaledZ_eq_bessel hz
  unfold scaledZ at h
  simp_rw [he] at h
  rw [integral_const_mul, mul_div_assoc] at h
  exact mul_left_cancel₀ (exp_pos z).ne' h


/-- Differentiation under the integral is justified on z' > z/2 by the
integrable next energy moment evaluated at z/2. -/
theorem moment_deriv (n : ℕ) (hz : 0 < z) :
    HasDerivAt (moment n) (-moment (n+1) z) z := by
  let f (y u : ℝ) := kinetic u ^ n * density y u
  let g (y u : ℝ) := -(kinetic u ^ (n+1) * density y u)
  have hf (y : ℝ) : Continuous (f y) := (kinetic_cont.pow n).mul (density_cont y)
  have hg (y : ℝ) : Continuous (g y) := ((kinetic_cont.pow (n+1)).mul (density_cont y)).neg
  have hdiff (u y : ℝ) : HasDerivAt (fun w => f w u) (g y u) y := by
    have he := (((hasDerivAt_id' y).neg.mul_const (kinetic u)).exp.const_mul (u^2)).const_mul
      (kinetic u ^ n)
    convert he using 1
    · rfl
    · simp only [g, density, weight, Pi.neg_apply]
      ring
  have hdom : ∀ᵐ u ∂volume.restrict (Ioi 0), ∀ y ∈ Ioi (z/2),
      ‖g y u‖ ≤ kinetic u ^ (n+1) * density (z/2) u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hk := (kinetic_bounds (le_of_lt (show 0 < u from hu))).1
    intro y hy
    have hy' : z / 2 < y := hy
    have hpos : 0 ≤ kinetic u ^ (n+1) * density y u := by unfold density weight; positivity
    unfold g
    rw [norm_neg, Real.norm_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hy'.le) hk)) (sq_nonneg u))
      (by positivity)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := g)
    (Ioi_mem_nhds (half_lt_self hz)) (Eventually.of_forall fun y => (hf y).aestronglyMeasurable)
    (moment_integrable n hz) (hg z).aestronglyMeasurable hdom
    (moment_integrable (n+1) (half_pos hz))
    (Eventually.of_forall fun u y _ => hdiff u y)).2
  simpa only [f, g, moment, integral_neg] using! h

/-- Mean kinetic energy in units of mc². -/
def energy (z : ℝ) := moment 1 z / scaledZ z

/-- Heat capacity per particle in units of k_B, written as the variance of
X = z(γ−1). -/
def capacity (z : ℝ) := z^2 * (moment 2 z / scaledZ z - energy z ^ 2)

/-- The first moment measures the mean kinetic energy in units of k_B T. -/
theorem mean_scaled (z : ℝ) : mean z (fun u => z * kinetic u) = z * energy z := by
  unfold mean energy moment
  simp_rw [pow_one, mul_assoc]
  rw [integral_const_mul, mul_div_assoc]

/-- The derivative of a log partition sum gives minus the mean kinetic energy
in rest-energy units because the rest energy was subtracted. -/
theorem log_scaledZ_deriv (hz : 0 < z) :
    HasDerivAt (fun y => log (scaledZ y)) (-energy z) z := by
  have hd : HasDerivAt scaledZ (-moment 1 z) z := by
    simpa only [show moment 0 = scaledZ from funext moment_zero] using moment_deriv 0 hz
  simpa [energy, neg_div] using hd.log (scaledZ_pos hz).ne'

/-- Temperature response. At t = k_B T/(mc²) the derivative of the mean
kinetic energy in rest-energy units equals the dimensionless heat capacity. -/
theorem capacity_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y => energy (1/y)) (capacity (1/t)) t := by
  have hz := one_div_pos.mpr ht
  have hd : HasDerivAt scaledZ (-moment 1 (1/t)) (1/t) := by
    simpa only [show moment 0 = scaledZ from funext moment_zero] using moment_deriv 0 hz
  have h := ((moment_deriv 1 hz).div hd (scaledZ_pos hz).ne').comp t
    ((hasDerivAt_const t (1:ℝ)).div (hasDerivAt_id' t) ht.ne')
  convert h using 1
  · rfl
  · have hZ := scaledZ_pos hz
    simp only [capacity, energy, Nat.reduceAdd]
    field_simp
    ring

/-- The same capacity is the mean squared deviation of the dimensionless
kinetic energy. The result includes the full rest-frame integration measure. -/
theorem capacity_eq_fluctuation (hz : 0 < z) :
    capacity z = mean z (fun u => (z * kinetic u - z * energy z)^2) := by
  have h0 : IntegrableOn (density z) (Ioi 0) := tail_integrable 2 hz
  have h1 := (moment_integrable 1 hz).const_mul (2 * energy z)
  have h2 := moment_integrable 2 hz
  have he (u : ℝ) :
      (z * kinetic u - z * energy z)^2 * density z u =
        z^2 * (kinetic u ^ 2 * density z u - 2 * energy z * (kinetic u ^ 1 * density z u)
          + energy z ^ 2 * density z u) := by ring
  unfold mean
  simp_rw [he]
  rw [integral_const_mul, integral_add (h2.sub' h1) (h0.const_mul (energy z ^ 2)), integral_sub h2 h1,
    integral_const_mul, integral_const_mul]
  change capacity z = z ^ 2 * (moment 2 z - 2 * energy z * moment 1 z + energy z ^ 2 * scaledZ z)
    / scaledZ z
  have hZ := scaledZ_pos hz
  unfold capacity energy
  field_simp
  ring

/-- Fluctuations give nonnegative heat capacity for this non-interacting gas. -/
theorem capacity_nonneg (hz : 0 < z) : 0 ≤ capacity z := by
  rw [capacity_eq_fluctuation hz, mean]
  exact div_nonneg (integral_nonneg fun u => by unfold density weight; positivity)
    (scaledZ_pos hz).le


/-! ## Moment recurrence and limiting temperatures -/

/-- The nth moment of X = z(γ−1), the kinetic energy in units of k_B T. -/
def scaledMoment (n : ℕ) (z : ℝ) := z^n * moment n z / scaledZ z

/-- The nth moment of X with an additional factor 1/γ in the integrand.
The denominator is still the rest-frame normaliser. -/
def reducedMoment (n : ℕ) (z : ℝ) :=
  z^n * (∫ u in Ioi 0, kinetic u ^ n * density z u / lorentz u) / scaledZ z

private theorem reduced_integrable (n : ℕ) (hz : 0 < z) :
    IntegrableOn (fun u => kinetic u ^ n * density z u / lorentz u) (Ioi 0) := by
  have hc : Continuous (fun u => kinetic u ^ n * density z u / lorentz u) :=
    ((kinetic_cont.pow n).mul (density_cont z)).div lorentz_cont fun u => (lorentz_pos u).ne'
  apply Integrable.mono' (moment_integrable n hz) hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hk := (kinetic_bounds (le_of_lt (show 0 < u from hu))).1
  have h : 0 ≤ kinetic u ^ n * density z u := by unfold density weight; positivity
  rw [Real.norm_of_nonneg (div_nonneg h (lorentz_pos u).le)]
  exact div_le_self h (one_le_lorentz u)

/-- The reduced moments are bounded by their rest-frame counterparts. -/
theorem reduced_bounds (n : ℕ) (hz : 0 < z) :
    0 ≤ reducedMoment n z ∧ reducedMoment n z ≤ scaledMoment n z := by
  have hp (u : ℝ) : 0 ≤ kinetic u ^ n * density z u := by
    have hk : 0 ≤ kinetic u := sub_nonneg.mpr (one_le_lorentz u)
    unfold density weight
    positivity
  constructor
  · exact div_nonneg (mul_nonneg (pow_nonneg hz.le n)
      (integral_nonneg fun u => div_nonneg (hp u) (lorentz_pos u).le)) (scaledZ_pos hz).le
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (integral_mono (reduced_integrable n hz) (moment_integrable n hz)
        fun u => div_le_self (hp u) (one_le_lorentz u)) (pow_nonneg hz.le n)) (scaledZ_pos hz).le

/-- Removing one power of X from a reduced moment. -/
theorem reduced_succ (n : ℕ) (hz : 0 < z) :
    reducedMoment (n+1) z = z * (scaledMoment n z - reducedMoment n z) := by
  have he (u : ℝ) : kinetic u ^ (n+1) * density z u / lorentz u =
      kinetic u ^ n * density z u - kinetic u ^ n * density z u / lorentz u := by
    have hl := lorentz_pos u
    rw [pow_succ, kinetic]
    field_simp
  unfold reducedMoment scaledMoment moment
  simp_rw [he]
  rw [integral_sub (moment_integrable n hz) (reduced_integrable n hz), pow_succ]
  ring

private theorem boundary_moment (n : ℕ) (hz : 0 < z) :
    Tendsto (fun u => u^3 * kinetic u ^ n * weight z u) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tail_limit (3+n) hz) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    have hk := (kinetic_bounds hu).1
    exact mul_nonneg (mul_nonneg (pow_nonneg hu _) (pow_nonneg hk _)) (exp_pos _).le
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    obtain ⟨hk, hk'⟩ := kinetic_bounds hu
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hk hk' n) (pow_nonneg hu _)) (exp_pos _).le

private theorem recurrence_deriv (n : ℕ) (z u : ℝ) :
    HasDerivAt (fun v => v^3 * kinetic v ^ n * weight z v)
      ((3 + n : ℝ) * (kinetic u ^ n * density z u)
        + (n : ℝ) * (kinetic u ^ n * density z u / lorentz u)
        - z * (kinetic u ^ (n+1) * density z u + kinetic u ^ (n+1) * density z u / lorentz u)) u := by
  have hk : HasDerivAt kinetic (u / lorentz u) u := (lorentz_deriv u).sub_const 1
  convert (((hasDerivAt_id' u).pow 3).mul (hk.pow n)).mul (weight_deriv z u) using 1
  have hl := lorentz_pos u
  have he : u ^ 2 = kinetic u * (lorentz u + 1) := by
    unfold kinetic
    nlinarith [lorentz_sq u]
  cases n with
  | zero =>
    norm_num [density]
    field_simp
    linear_combination z * u^2 * weight z u * he
  | succ k =>
    simp only [density, Pi.mul_apply, Pi.pow_apply, Nat.cast_succ, Nat.add_sub_cancel]
    field_simp
    linear_combination (z * kinetic u ^ (k+1) - (k + 1 : ℝ) * kinetic u ^ k) *
      u^2 * weight z u * he

/-- Integration by parts with u³(γ−1)ⁿ exp(−z(γ−1)). This relation holds for all
integer moments and controls both temperature limits without interchanging a
limit and an improper integral. -/
theorem recurrence (n : ℕ) (hz : 0 < z) :
    scaledMoment (n+1) z + reducedMoment (n+1) z =
      (3 + n : ℝ) * scaledMoment n z + (n : ℝ) * reducedMoment n z := by
  have ha := (moment_integrable n hz).const_mul (3 + n : ℝ)
  have hb := (reduced_integrable n hz).const_mul (n : ℝ)
  have hc := moment_integrable (n+1) hz
  have hd := reduced_integrable (n+1) hz
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => recurrence_deriv n z u)
    ((ha.fun_add hb).sub' ((hc.fun_add hd).const_mul z)) (boundary_moment n hz)
  rw [integral_sub (ha.fun_add hb) ((hc.fun_add hd).const_mul z), integral_add ha hb,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_add hc hd] at h
  simp only [zero_pow (by decide : 3 ≠ 0), zero_mul, sub_zero] at h
  unfold scaledMoment reducedMoment moment
  rw [pow_succ]
  linear_combination -z^n / scaledZ z * h


/-- Moments of the unit-scale gamma law with shape parameter a. -/
def gammaMoment (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => (a + n) * gammaMoment a n

/-- The normalised zeroth moment equals one. -/
theorem scaledMoment_zero (hz : 0 < z) : scaledMoment 0 z = 1 := by
  simp [scaledMoment, (scaledZ_pos hz).ne']

/-- The first scaled moment is the kinetic energy in units of k_B T. -/
theorem scaledMoment_one (z : ℝ) : scaledMoment 1 z = z * energy z := by
  simp [scaledMoment, energy, mul_div_assoc]

/-- Heat capacity in terms of the first two scaled moments. -/
theorem capacity_eq_moments (z : ℝ) :
    capacity z = scaledMoment 2 z - scaledMoment 1 z ^ 2 := by
  rw [scaledMoment_one, scaledMoment, capacity]
  ring

/-- Uniform upper bound obtained from the positive terms in the recurrence. -/
theorem scaledMoment_bound (n : ℕ) (hz : 0 < z) :
    scaledMoment n z ≤ 2^n * gammaMoment (3/2) n := by
  induction n with
  | zero => simp [scaledMoment_zero hz, gammaMoment]
  | succ n ih =>
    have h := recurrence n hz
    have ha := (reduced_bounds n hz).2
    have hb := (reduced_bounds (n+1) hz).1
    rw [pow_succ, gammaMoment]
    linarith only [h, hb, mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 3 + 2 * (n : ℝ))]

private theorem hot_reduced (n : ℕ) :
    Tendsto (reducedMoment (n+1)) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun z : ℝ => z * (2^n * gammaMoment (3/2) n)) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ht.mul_const (2^n * gammaMoment (3/2) n)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz using (reduced_bounds _ hz).1
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : 0 < z := hz
    rw [reduced_succ n hz']
    exact mul_le_mul_of_nonneg_left ((sub_le_self _ (reduced_bounds _ hz').1).trans
      (scaledMoment_bound n hz')) hz'.le

private theorem cold_difference (n : ℕ) :
    Tendsto (fun z => scaledMoment n z - reducedMoment n z) atTop (𝓝 0) := by
  have h : Tendsto (fun z => 2^(n+1) * gammaMoment (3/2) (n+1) / z) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz using
      sub_nonneg.mpr (reduced_bounds _ hz).2
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
    rw [le_div_iff₀ hz, mul_comm, ← reduced_succ n hz]
    exact (reduced_bounds _ hz).2.trans (scaledMoment_bound _ hz)

/-- Ultra-relativistic limit. Every scaled kinetic moment tends to the
corresponding shape-3 gamma moment as z decreases to zero. -/
theorem hot_moment (n : ℕ) :
    Tendsto (scaledMoment n) (𝓝[>] 0) (𝓝 (gammaMoment 3 n)) := by
  induction n with
  | zero =>
    exact tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with z hz using (scaledMoment_zero hz).symm)
  | succ n ih =>
    have h : Tendsto (fun z => (n : ℝ) * reducedMoment n z) (𝓝[>] 0) (𝓝 0) := by
      cases n with
      | zero => simp
      | succ k => simpa using (hot_reduced k).const_mul ((k+1 : ℕ) : ℝ)
    have ht := ((ih.const_mul (3 + (n : ℝ))).add h).sub (hot_reduced n)
    rw [add_zero, sub_zero] at ht
    rw [gammaMoment]
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact sub_eq_of_eq_add (recurrence n hz).symm

/-- Nonrelativistic limit. The scaled kinetic moments tend to those of the
three-dimensional Maxwell gas as z increases without bound. -/
theorem cold_moment (n : ℕ) :
    Tendsto (scaledMoment n) atTop (𝓝 (gammaMoment (3/2) n)) := by
  induction n with
  | zero =>
    exact tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz using (scaledMoment_zero hz).symm)
  | succ n ih =>
    have ht := ((((ih.const_mul (3 + 2 * (n:ℝ))).sub
      ((cold_difference n).const_mul (n : ℝ))).add (cold_difference (n+1))).div_const 2)
    rw [show ((3 + 2 * (n:ℝ)) * gammaMoment (3/2) n - n * 0 + 0) / 2 =
      gammaMoment (3/2) (n+1) by rw [gammaMoment]; ring] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
    linarith only [recurrence n hz]

/-- Heat capacity tends to 3 k_B per particle at high temperature. -/
theorem hot_capacity : Tendsto capacity (𝓝[>] 0) (𝓝 3) := by
  have h := (hot_moment 2).sub ((hot_moment 1).pow 2)
  rw [show gammaMoment 3 2 - gammaMoment 3 1 ^ 2 = 3 by norm_num [gammaMoment]] at h
  exact h.congr (fun z => (capacity_eq_moments z).symm)

/-- Heat capacity tends to 3 k_B/2 per particle in the cold classical limit. -/
theorem cold_capacity : Tendsto capacity atTop (𝓝 (3/2)) := by
  have h := (cold_moment 2).sub ((cold_moment 1).pow 2)
  rw [show gammaMoment (3/2) 2 - gammaMoment (3/2) 1 ^ 2 = 3/2 by norm_num [gammaMoment]] at h
  exact h.congr (fun z => (capacity_eq_moments z).symm)

end

end PhyslibStatisticalMechanics.Juttner
