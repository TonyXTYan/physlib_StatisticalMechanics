/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibAlpha.QuantumMechanics.Blackbody.RayleighJeans
import PhyslibStatisticalMechanics.Thermodynamics.FreeEnergy

/-!
# A single radiation mode in the discrete Gibbs ensemble

Physlib models one mode of ordinary frequency ν by a quantised oscillator.
Its states are occupation numbers n = 0, 1, …, counted once each. The energy
is measured from the vacuum, with spacing hν = ℏω for angular frequency ω = 2πν.

We use Physlib's two convergent series to discharge the summability conditions
in the free energy principle. The relation to spectral radiance uses Physlib's
existing blackbody formula. No density of modes or continuum limit is derived here.
-/

namespace PhyslibStatisticalMechanics.PhotonMode

open BlackBody Constants Real

/-- Energy of one photon at ordinary frequency ν. -/
noncomputable def gap (ν : Frequency) : ℝ := (h : ℝ) * (ν.val : ℝ)

/-- Change from ordinary to angular frequency. -/
theorem gap_eq_hbar_mul (ν : Frequency) :
    gap ν = (ℏ : ℝ) * (2 * π * (ν.val : ℝ)) := by
  rw [gap, h_eq_two_pi_hbar]
  ring

/-- Each occupation number has unit weight, with zero vacuum energy. -/
theorem discrete (ν : Frequency) : IsDiscrete (quantizedOscillator (gap ν)) :=
  ⟨rfl, rfl⟩

variable (kB : BoltzmannConstant) {ν : Frequency} {T : Temperature}

private theorem exponent_pos (hν : 0 < ν.val) (hT : 0 < T.val) :
    0 < (T.β kB : ℝ) * gap ν :=
  mul_pos (Temperature.beta_pos kB T hT) (mul_pos h_pos (NNReal.coe_pos.mpr hν))

/-- At positive frequency and temperature the partition sum converges to
1/(1 − exp(−βhν)). -/
theorem hasSum_weights (hν : 0 < ν.val) (hT : 0 < T.val) :
    HasSum (fun n => exp (-boltzmannExponent kB (quantizedOscillator (gap ν)) T n))
      (1 - exp (-(T.β kB * gap ν)))⁻¹ := by
  simpa only [boltzmannExponent, quantizedOscillator, neg_mul] using
    hasSum_exp_neg_levels (exponent_pos kB hν hT)

/-- Physlib's mode partition function is the geometric sum. -/
theorem partitionFunction_eq (hν : 0 < ν.val) (hT : 0 < T.val) :
    (quantizedOscillator (gap ν)).partitionFunction kB T =
      (1 - exp (-(T.β kB * gap ν)))⁻¹ := by
  rw [(discrete ν).partitionFunction_eq]
  exact (hasSum_weights kB hν hT).tsum_eq

/-- The Gibbs weights are normalised and have finite mean energy. In particular
the class of competitors in the free energy theorem is inhabited. -/
theorem admissible (hν : 0 < ν.val) (hT : 0 < T.val) :
    let C := quantizedOscillator (gap ν)
    IsProb (C.probability kB T) ∧ Summable fun n => C.probability kB T n * C.energy n := by
  dsimp only
  refine ⟨(discrete ν).isProb_probability (hasSum_weights kB hν hT).summable, ?_⟩
  rw [(discrete ν).probability_eq_gibbs]
  let Z := partitionSum (boltzmannExponent kB (quantizedOscillator (gap ν)) T)
  refine ((hasSum_energy_levels (exponent_pos kB hν hT)).summable.div_const Z).congr ?_
  intro n
  unfold gibbs
  rw [div_mul_eq_mul_div, mul_comm (_ * gap ν), neg_mul]
  rfl

/-- The mode's Gibbs law minimises free energy at positive ν and T, uniquely
among distributions on occupation numbers with finite mean energy. -/
theorem minimum (hν : 0 < ν.val) (hT : 0 < T.val) {q : ℕ → ℝ} (hq : IsProb q)
    (hE : Summable fun n => q n * (quantizedOscillator (gap ν)).energy n) :
    let C := quantizedOscillator (gap ν)
    let F := freeEnergy kB T C.energy
    F (C.probability kB T) ≤ F q ∧ (F q = F (C.probability kB T) ↔ q = C.probability kB T) := by
  dsimp only
  have hZ := (hasSum_weights kB hν hT).summable
  have heq := (discrete ν).freeEnergy_probability hT hZ (admissible kB hν hT).2
  refine ⟨heq.le.trans ((discrete ν).helmholtzFreeEnergy_le hT hZ hq hE), ?_⟩
  exact ⟨fun e => (discrete ν).eq_probability_of_freeEnergy_le hT hZ hq hE (e.trans heq).le,
    fun e => by rw [e]⟩

/-- Physlib's Planck radiance equals 2ν²/c² times the mean energy of the
free energy minimiser, written as a sum over occupation numbers. -/
theorem spectralRadiance_eq_sum (B : BlackBody) (c : SpeedOfLight)
    (hν : 0 < ν.val) (hT : 0 < B.T.val) :
    let C := quantizedOscillator (gap ν)
    B.spectralRadiance c kB ν = 2 * (ν.val : ℝ) ^ 2 / (c : ℝ) ^ 2 *
      ∑' n, C.probability kB B.T n * C.energy n := by
  dsimp only
  rw [← (discrete ν).meanEnergy_eq]
  exact B.spectralRadiance_eq_meanEnergy c kB hν (NNReal.coe_pos.mpr hT)

end PhyslibStatisticalMechanics.PhotonMode
