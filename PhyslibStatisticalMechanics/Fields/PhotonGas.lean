/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Relativistic.QuantumGas
import PhyslibStatisticalMechanics.Ensembles.SolidHeat
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The free photon gas in angular frequency

Use ℏ = c = k_B = 1 and zero chemical potential. Assume two transverse
polarisations, one continuum state per (2π)³ of momentum-space volume
per polarisation and unit spatial volume, and independent thermal modes
with no vacuum energy. The volume of the momentum ball gives the density
of states. The integrated energy, photon number, entropy and fluctuations
follow from the Bose law. Isotropy determines pressure and the outward
flux through an aperture.

Here ω is angular frequency and also the photon energy. Ordinary frequency
ν uses h = 2π in these units. The density per unit ω differs from the
density per unit ν. At zero frequency the spectra use their limits, even
though no normalised zero-gap Bose mode exists.
-/

namespace PhyslibStatisticalMechanics.PhotonGas

open MeasureTheory Real Filter Set QuantumModes
open scoped Topology

noncomputable section

/-- Continuum number of modes up to ω per physical volume. -/
def modeCount (ω : ℝ) :=
  2 * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) ω)).toReal / (2*π)^3

/-- Mode density per unit angular frequency and volume. -/
def density (ω : ℝ) := ω^2 / π^2

/-- Number spectrum of the two photon polarisations. -/
def numberSpectrum (T ω : ℝ) := density ω * bose (ω/T)

/-- Thermal energy spectrum. -/
def spectrum (T ω : ℝ) := ω * numberSpectrum T ω

/-- Photon number per volume. -/
def number (T : ℝ) := ∫ ω in Ioi 0, numberSpectrum T ω

/-- Energy per volume. -/
def energy (T : ℝ) := ∫ ω in Ioi 0, spectrum T ω

/-- Entropy per volume, from the individual mode entropies. -/
def entropyDensity (T : ℝ) :=
  ∫ ω in Ioi 0, density ω * entropy (boseLaw (ω/T))

/-- Heat capacity per volume, from the individual mode capacities at
fixed volume and fixed mode frequencies. -/
def capacity (T : ℝ) := ∫ ω in Ioi 0, density ω * SolidHeat.modeCapacity (ω/T)

/-- Energy variance per volume, summing independent mode variances. -/
def energyVariance (T : ℝ) :=
  ∫ ω in Ioi 0, density ω * (ω^2 * QuantumGas.variance .boson (ω/T))

variable {ω T : ℝ}

/-- Two copies of the three-dimensional momentum ball. -/
theorem count_eq (hω : 0 ≤ ω) : modeCount ω = ω^3 / (3*π^2) := by
  rw [modeCount, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hω, ENNReal.toReal_ofReal (by positivity)]
  field_simp
  ring

/-- Differentiating the continuum count recovers the density of states. -/
theorem density_derivative (hω : 0 < ω) : HasDerivAt modeCount (density ω) ω := by
  have h : HasDerivAt (fun r : ℝ => r^3 / (3*π^2)) (density ω) ω := by
    refine (((hasDerivAt_id' ω).fun_pow 3).div_const (3*π^2)).congr_deriv ?_
    simp [density]
    field_simp
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hω] with r hr
  exact count_eq hr.le

/-- The angular-frequency spectrum is the ordinary one divided by
dω/dν = 2π, at ν = ω/(2π). -/
theorem per_angular_frequency (T ω : ℝ) :
    spectrum T ω = Radiation.spectrum 1 (2*π) 1 T (ω/(2*π)) / (2*π) := by
  rw [spectrum, numberSpectrum, density, bose, Radiation.spectrum,
    mul_div_cancel₀ _ (by positivity : (2:ℝ)*π ≠ 0), one_mul]
  field_simp
  ring

/-- The distributions agree with the massless single-species gas at
positive momentum. The factor two counts the polarisations. -/
theorem two_polarisations (T : ℝ) (hω : 0 < ω) :
    numberSpectrum T ω = 2 * QuantumGas.number .boson T⁻¹ 0 0 ω ∧
    spectrum T ω = 2 * QuantumGas.energyDensity .boson T⁻¹ 0 0 ω ∧
    spectrum T ω / 3 = 2 * QuantumGas.pressure .boson T⁻¹ 0 0 ω := by
  have he : MassShell.energy (0^2) ω = ω := by
    simp [MassShell.energy, sqrt_sq hω.le]
  simp only [spectrum, numberSpectrum, density, QuantumGas.energyDensity,
    QuantumGas.pressure, QuantumGas.number, QuantumGas.cost, he,
    QuantumGas.occupation_boson, sub_zero, inv_mul_eq_div]
  constructor
  · ring
  constructor
  · ring
  · field_simp

/-- Entropy agrees for the massless gas one positive-frequency mode at
a time, without imposing μ < m at the excluded zero mode. -/
theorem two_entropies (hT : 0 < T) (hω : 0 < ω) :
    density ω * entropy (boseLaw (ω/T)) =
      2 * QuantumGas.entropyDensity .boson T⁻¹ 0 0 ω := by
  have he : MassShell.energy (0^2) ω = ω := by
    simp [MassShell.energy, sqrt_sq hω.le]
  rw [density, QuantumGas.entropyDensity, QuantumGas.cost, he, sub_zero,
    inv_mul_eq_div, QuantumGas.bose_entropy (div_pos hω hT)]
  ring

/-- The photon number and energy spectra both have a removable zero
at the origin. The mean number of photons in a single mode diverges. -/
theorem infrared (hT : 0 < T) :
    Tendsto (numberSpectrum T) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (spectrum T) (𝓝[>] 0) (𝓝 0) := by
  have hi : Tendsto (fun ω : ℝ => ω) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hs : Tendsto (fun ω : ℝ => ω/T) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using hi.div_const T, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_pos hr hT
  have hn : Tendsto (numberSpectrum T) (𝓝[>] 0) (𝓝 0) := by
    have h := ((hi.mul_const (T/π^2)).mul (tendsto_rayleighJeans.comp hs))
    rw [zero_mul, zero_mul] at h
    refine h.congr fun r => ?_
    simp only [numberSpectrum, density, Function.comp_apply]
    field_simp
  exact ⟨hn, by unfold spectrum; simpa using hi.mul hn⟩

/-- Dilation of an angular-frequency integral by the thermal energy. -/
private theorem scale (hT : 0 < T) (n : ℕ) (f : ℝ → ℝ) :
    (∫ ω in Ioi 0, ω^n / π^2 * f (ω/T)) =
      T^(n+1) / π^2 * ∫ x in Ioi 0, x^n * f x := by
  have e : (fun ω => ω^n / π^2 * f (ω/T)) =
      fun ω => T^n / π^2 * ((ω * T⁻¹)^n * f (ω * T⁻¹)) := by
    funext ω
    rw [div_eq_mul_inv ω T, mul_pow, inv_pow]
    field_simp
  rw [e, integral_const_mul, integral_comp_mul_right_Ioi
    (fun x => x^n * f x) 0 (inv_pos.mpr hT), zero_mul, inv_inv, smul_eq_mul, pow_succ]
  ring

/-- Integrated photon count, proportional to ζ(3) T³. -/
theorem number_eq (hT : 0 < T) :
    number T = 2 * CosmicRadiation.apery * T^3 / π^2 := by
  unfold number numberSpectrum density
  rw [scale hT 2 bose, CosmicRadiation.number_integral]
  ring

/-- Stefan–Boltzmann energy density with two polarisations. -/
theorem energy_eq (hT : 0 < T) : energy T = π^2 * T^4 / 15 := by
  have e : spectrum T = fun ω => ω^3 / π^2 * bose (ω/T) := by
    funext ω
    rw [spectrum, numberSpectrum, density]
    ring
  rw [energy, e, scale hT 3 bose, Radiation.planck_integral]
  field_simp

/-- Mean energy per photon, from the independently integrated
energy and number spectra. -/
theorem mean_energy (hT : 0 < T) :
    energy T / number T = π^4 * T / (30 * CosmicRadiation.apery) := by
  have := CosmicRadiation.apery_pos
  rw [energy_eq hT, number_eq hT]
  field_simp
  ring

/-- Angular integration gives the normal stress of the isotropic photon gas. -/
theorem pressure (T : ℝ) :
    (∫ μ : ℝ in (-1 : ℝ)..1, μ^2 / 2) * energy T = energy T / 3 :=
  Radiation.pressure (energy T)

/-- Outward flux across an aperture, integrating the positive normal
component of the photon velocity over the outward hemisphere. -/
theorem flux (hT : 0 < T) :
    (∫ μ : ℝ in (0:ℝ)..1, μ / 2) * energy T = π^2 * T^4 / 60 := by
  rw [intervalIntegral.integral_div, integral_id, energy_eq hT]
  ring

/-- Entropy computed directly from the geometric distribution gives
the Euler relation Ts = u + P. -/
theorem entropy_eq (hT : 0 < T) : entropyDensity T = 4 * energy T / (3*T) := by
  unfold entropyDensity density
  rw [scale hT 2 (fun x => entropy (boseLaw x)), CosmicRadiation.entropy_integral,
    energy_eq hT]
  field_simp
  ring

/-- The single-mode capacities integrate to the radiation heat capacity. -/
theorem capacity_eq (hT : 0 < T) : capacity T = 4 * energy T / T := by
  unfold capacity density
  rw [scale hT 2 SolidHeat.modeCapacity, ← show SolidHeat.density =
    (fun x => x^2 * SolidHeat.modeCapacity x) from rfl, SolidHeat.debye_integral,
    energy_eq hT]
  field_simp

/-- Differentiating the total energy agrees with the mode calculation.
No exchange of differentiation and integration is assumed. -/
theorem energy_derivative (hT : 0 < T) : HasDerivAt energy (capacity T) T := by
  have h : HasDerivAt (fun t : ℝ => π^2 * t^4 / 15) (capacity T) T := by
    refine ((((hasDerivAt_id' T).fun_pow 4).const_mul (π^2)).div_const 15).congr_deriv ?_
    rw [capacity_eq hT, energy_eq hT]
    norm_num
    field_simp
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hT] with t ht
  exact energy_eq ht

/-- Summing mode fluctuations gives the canonical variance density T²cᵥ. -/
theorem fluctuation (hT : 0 < T) : energyVariance T = T^2 * capacity T := by
  rw [energyVariance, capacity, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun ω hω => ?_
  have hv : (ω/T)^2 * QuantumGas.variance .boson (ω/T) = SolidHeat.modeCapacity (ω/T) := by
    have h := (QuantumGas.bose_fluctuation (div_pos hω hT)).mul_right ((ω/T)^2)
    rw [mul_comm]
    simp only [QuantumGas.occupation_boson] at h
    exact h.unique (SolidHeat.capacity_fluctuation (div_pos hω hT))
  rw [← hv]
  field_simp

end

end PhyslibStatisticalMechanics.PhotonGas
