/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Relativistic.RadiativeTransfer
import Physlib.Cosmology.FLRW.Distances

/-!
# Expansion of a collisionless blackbody

Assume that the ordinary frequency measured by comoving observers varies
inversely with the scale factor and that occupation is transported unchanged
along each ray. We use the FLRW redshift convention in Physlib. The geodesic
frequency law, free streaming and two-polarisation continuum mode count are
physical inputs. No entropy production, injection or rethermalisation occurs.

We derive the temperature from the transported distribution. We integrate
the Bose occupation and the discrete mode entropy to obtain number and
entropy per physical volume. The photon energy integral already proved for
the Planck spectrum then gives all three expansion laws.
-/

namespace PhyslibStatisticalMechanics.CosmicRadiation

open MeasureTheory Real Set QuantumModes

noncomputable section

/-- Apéry's constant, ζ(3), in the number density of a blackbody. -/
def apery : ℝ := ∑' n : ℕ, 1 / ((n:ℝ)+1)^3

private theorem cubes :
    Summable (fun n : ℕ => 1 / ((n:ℝ)+1)^3) := by
  have h := (summable_nat_add_iff 1).mpr (summable_one_div_nat_pow.mpr (by decide : 1 < 3))
  simpa using h

/-- The ζ(3) factor is strictly positive. -/
theorem apery_pos : 0 < apery :=
  cubes.tsum_pos (fun _ => by positivity) 0 (by positivity)

private theorem quadratic_moment {a : ℝ} (ha : 0 < a) :
    (∫ x in Ioi 0, x^2 * exp (-(a*x))) = 2/a^3 := by
  have hi := integral_rpow_mul_exp_neg_mul_Ioi (show 0 < (↑(2:ℕ) : ℝ) + 1 by norm_num) ha
  rw [Gamma_nat_eq_factorial, add_sub_cancel_right] at hi
  simp only [
    show (↑(2:ℕ) : ℝ)+1 = ↑(3:ℕ) by norm_num, rpow_natCast] at hi
  rw [hi, div_pow]
  norm_num [Nat.factorial]
  ring

/-- Termwise integration with photon mode weight x². Occupation uses
coefficients 1 and the log partition sum uses coefficients 1/(n+1). -/
private theorem integrate_series {a : ℕ → ℝ} {L : ℝ} (ha : ∀ n, 0 < a n)
    (hs : HasSum (fun n => a n / ((n:ℝ)+1)^3) L)
    (f : ℝ → ℝ) (hf : ∀ x : ℝ, 0 < x → HasSum
      (fun n : ℕ => a n * exp (-(((n:ℝ)+1)*x))) (f x)) :
    (∫ x in Ioi (0:ℝ), x^2 * f x) = 2*L := by
  let F (n : ℕ) (x : ℝ) := a n * (x^2 * exp (-(((n:ℝ)+1)*x)))
  have hi (n : ℕ) : (∫ x in Ioi (0:ℝ), F n x) = 2 * (a n / ((n:ℝ)+1)^3) := by
    unfold F
    rw [integral_const_mul, quadratic_moment (by positivity)]
    ring
  have hsum : HasSum (fun n => ∫ x in Ioi (0:ℝ), F n x) (2*L) := by
    simpa only [hi] using hs.mul_left 2
  have hint (n : ℕ) : IntegrableOn (F n) (Ioi 0) := by
    by_contra h
    have eq := hi n
    rw [integral_undef h] at eq
    have := ha n
    exact (show 0 < 2 * (a n / ((n:ℝ)+1)^3) by positivity).ne eq
  have hn (n : ℕ) : (∫ x in Ioi (0:ℝ), ‖F n x‖) = ∫ x in Ioi (0:ℝ), F n x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg]
    unfold F
    have := ha n
    positivity
  rw [hsum.unique (hasSum_integral_of_summable_integral_norm hint
    (by simp only [hn]; exact hsum.summable))]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  refine HasSum.tsum_eq ?_ |>.symm
  convert (hf x hx).mul_left (x^2) using 1
  funext n
  unfold F
  ring

/-- The occupation integral is 2ζ(3), with convergence since ζ(3) > 0. -/
theorem number_integral : (∫ x in Ioi (0:ℝ), x^2 * bose x) = 2*apery := by
  refine integrate_series (a := fun _ => 1) (fun _ => zero_lt_one) cubes.hasSum _ ?_
  intro x hx
  have hr : ‖exp (-x)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_lt_one_iff]
    exact neg_lt_zero.mpr hx
  convert (hasSum_geometric_of_norm_lt_one hr).mul_left (exp (-x)) using 1
  · funext n
    rw [one_mul, ← exp_nat_mul, ← exp_add]
    congr 1
    ring
  · have he : 0 < exp x - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hx)
    rw [bose, exp_neg, show 1 - (exp x)⁻¹ = (exp x - 1) / exp x by field_simp]
    field_simp

/-- Entropy of a photon oscillator in nats, from the entropy of its
normalised geometric distribution over all occupations. -/
theorem mode_entropy {x : ℝ} (hx : 0 < x) :
    entropy (boseLaw x) = x * bose x - log (1 - exp (-x)) := by
  have hm : HasSum (fun n : ℕ => boseLaw x n * (n * x)) (x * bose x) := by
    convert (bose_mean hx).mul_left x using 1
    funext n
    ring
  have hp : partitionSum (fun n : ℕ => n*x) = (1-exp (-x))⁻¹ := by
    simp only [partitionSum, ← mul_neg, exp_nat_mul]
    exact (hasSum_geometric_of_lt_one (exp_pos _).le
      (exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))).tsum_eq
  rw [boseLaw, entropy_gibbs ((bose_summable_iff x).mpr hx) hm.summable,
    hp, log_inv, sub_eq_add_neg, ← hm.tsum_eq]
  rfl

private theorem log_integral :
    (∫ x in Ioi (0:ℝ), x^2 * (-log (1-exp (-x)))) = 2*(π^4/90) := by
  have hz := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_four
  have hs : HasSum (fun n : ℕ => (1/((n:ℝ)+1))/((n:ℝ)+1)^3) (π^4/90) := by
    simp only [← div_mul_eq_div_div]
    simpa [show ∀ n : ℕ, (n+1:ℝ)*(n+1:ℝ)^3 = (n+1:ℝ)^4 by intro n; ring] using hz
  refine integrate_series (a := fun n => 1/((n:ℝ)+1)) (fun _ => by positivity) hs
    (fun x => -log (1-exp (-x))) ?_
  intro x hx
  have hl : |exp (-x)| < 1 := by
    rw [abs_of_pos (exp_pos _), exp_lt_one_iff]
    exact neg_lt_zero.mpr hx
  convert hasSum_pow_div_log_of_abs_lt_one hl using 1
  funext n
  rw [← exp_nat_mul, Nat.cast_add, Nat.cast_one, mul_neg]
  ring

/-- Integrating the discrete entropies with the mode density gives
4π⁴/45. In particular no Euler relation is needed for this calculation. -/
theorem entropy_integral :
    (∫ x in Ioi (0:ℝ), x^2 * entropy (boseLaw x)) = 4*π^4/45 := by
  have hE : IntegrableOn (fun x : ℝ => x^3 * bose x) (Ioi 0) := by
    by_contra h
    have eq := Radiation.planck_integral
    rw [integral_undef h] at eq
    exact (show 0 < π^4/15 by positivity).ne eq
  have hZ : IntegrableOn (fun x : ℝ => x^2 * (-log (1-exp (-x)))) (Ioi 0) := by
    by_contra h
    have eq := log_integral
    rw [integral_undef h] at eq
    exact (show 0 < 2*(π^4/90) by positivity).ne eq
  calc
    _ = ∫ x in Ioi (0:ℝ), x^3 * bose x + x^2 * (-log (1-exp (-x))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [mode_entropy hx]
      ring
    _ = _ := by rw [integral_add hE hZ, Radiation.planck_integral, log_integral]; ring

variable {k h c T : ℝ}

/-- Mean photon number per mode at positive frequency ν. -/
def occupation (k h T ν : ℝ) : ℝ := bose (h*ν/(k*T))

/-- Photon number per physical volume, with two polarisations. -/
def number (k h c T : ℝ) : ℝ :=
  ∫ ν in Ioi (0:ℝ), (8*π*ν^2/c^3) * occupation k h T ν

/-- Energy per physical volume, excluding the vacuum term. -/
def energy (k h c T : ℝ) : ℝ := ∫ ν in Ioi (0:ℝ), Radiation.spectrum k h c T ν

/-- Entropy per physical volume. Independent photon modes contribute
their Gibbs entropies times Boltzmann's constant k. -/
def entropyDensity (k h c T : ℝ) : ℝ :=
  k * ∫ ν in Ioi (0:ℝ), (8*π*ν^2/c^3) * entropy (boseLaw (h*ν/(k*T)))

private theorem thermal_moment (hk : 0 < k) (hh : 0 < h) (hc : 0 < c) (hT : 0 < T)
    (f : ℝ → ℝ) :
    (∫ ν in Ioi (0:ℝ), (8*π*ν^2/c^3) * f (h*ν/(k*T))) =
      8*π*k^3*T^3/(h^3*c^3) * ∫ x in Ioi (0:ℝ), x^2 * f x := by
  let b := h/(k*T)
  have hb : 0 < b := by unfold b; positivity
  have e : (fun ν => (8*π*ν^2/c^3) * f (h*ν/(k*T))) =
      fun ν => (8*π/(c^3*b^2)) * ((b*ν)^2 * f (b*ν)) := by
    funext ν
    rw [show h*ν/(k*T) = b*ν by unfold b; ring]
    field_simp
  rw [e, integral_const_mul, integral_comp_mul_left_Ioi (fun x => x^2*f x) 0 hb,
    mul_zero, smul_eq_mul]
  unfold b
  field_simp

/-- Blackbody photon number per volume, n = 16πζ(3)(kT/(hc))³. -/
theorem number_eq (hk : 0 < k) (hh : 0 < h) (hc : 0 < c) (hT : 0 < T) :
    number k h c T = 16*π*apery*(k*T/(h*c))^3 := by
  unfold number occupation
  rw [thermal_moment hk hh hc hT bose, number_integral]
  field_simp
  ring

/-- Blackbody entropy per volume from the mode integral, s = (4/3) a T³
for radiation constant a. The integrated entropy is finite and positive. -/
theorem entropy_eq (hk : 0 < k) (hh : 0 < h) (hc : 0 < c) (hT : 0 < T) :
    entropyDensity k h c T = 4*Radiation.coefficient k h c*T^3/3 := by
  unfold entropyDensity
  rw [thermal_moment hk hh hc hT (fun x => entropy (boseLaw x)), entropy_integral,
    Radiation.coefficient]
  field_simp
  ring

/-- The photon Euler relation, with pressure from the isotropic momentum
flux and entropy from mode counting. -/
theorem euler (hk : 0 < k) (hh : 0 < h) (hc : 0 < c) (hT : 0 < T) :
    T * entropyDensity k h c T = energy k h c T +
      (∫ μ : ℝ in (-1 : ℝ)..1, μ^2 / 2) * energy k h c T := by
  rw [Radiation.pressure, entropy_eq hk hh hc hT, energy, Radiation.energy_density hk hh hc hT]
  ring

variable {a ν T' : ℝ}

/-- When frequency changes from ν to ν/a, conservation of the occupation
of even one positive-frequency Planck mode determines the new blackbody
temperature uniquely. With this temperature all occupations agree. -/
theorem temperature_iff (hk : 0 < k) (hh : 0 < h) (hT : 0 < T)
    (hT' : 0 < T') (ha : 0 < a) (hν : 0 < ν) :
    occupation k h T' (ν/a) = occupation k h T ν ↔ T' = T/a := by
  rw [occupation, occupation, bose, bose, one_div, one_div, inv_inj,
    sub_left_inj, Real.exp_injective.eq_iff]
  field_simp
  exact eq_comm

/-- If the whole distribution free streams, any initially Planckian
occupation remains Planckian. The factor a is final over initial scale. -/
theorem free_stream {f : ℝ → ℝ} (ha : 0 < a)
    (hf : ∀ ν : ℝ, 0 < ν → f (ν/a) = occupation k h T ν) :
    EqOn f (occupation k h (T/a)) (Ioi 0) := by
  intro ν hν
  have e := hf (ν*a) (mul_pos hν ha)
  rw [mul_div_cancel_right₀ ν ha.ne'] at e
  rw [e, occupation, occupation, show h*(ν*a)/(k*T) = h*ν/(k*(T/a)) by field_simp]

/-- Inverse-cube dilution of photon number, inverse fourth power of
energy and constant entropy per comoving volume for a blackbody. -/
theorem expansion (hk : 0 < k) (hh : 0 < h) (hc : 0 < c) (hT : 0 < T) (ha : 0 < a) :
    number k h c (T/a) = number k h c T / a^3 ∧
    energy k h c (T/a) = energy k h c T / a^4 ∧
    a^3 * entropyDensity k h c (T/a) = entropyDensity k h c T := by
  have hT' := div_pos hT ha
  rw [number_eq hk hh hc hT', number_eq hk hh hc hT, energy, energy,
    Radiation.energy_density hk hh hc hT', Radiation.energy_density hk hh hc hT,
    entropy_eq hk hh hc hT', entropy_eq hk hh hc hT]
  exact ⟨by field_simp, by field_simp, by field_simp⟩

/-- Physlib's FLRW redshift compares observation time t₀ with emission
time t. The inverse scale-factor frequency law is assumed. Conservation
of occupation is then equivalent to constancy of a T along this ray. -/
theorem flrw_iff (U : Cosmology.FLRW) {t t₀ : Time} (ht : t ∈ U.I) (ht₀ : t₀ ∈ U.I)
    (hk : 0 < k) (hh : 0 < h) (hT : 0 < T) (hT' : 0 < T') (hν : 0 < ν) :
    occupation k h T' (ν / (1 + U.redshift t₀ t)) = occupation k h T ν ↔
      U.a t₀ * T' = U.a t * T := by
  have hi := U.a_pos t ht
  have ho := U.a_pos t₀ ht₀
  rw [U.one_add_redshift, temperature_iff hk hh hT hT' (div_pos ho hi) hν]
  field_simp

end
end PhyslibStatisticalMechanics.CosmicRadiation
