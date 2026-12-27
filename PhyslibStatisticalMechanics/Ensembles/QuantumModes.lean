/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Ensembles.GrandCanonical
import PhyslibStatisticalMechanics.Ensembles.Photon

/-!
# One orbital in a particle reservoir

For a non-degenerate orbital of energy `ε`, the cost of one particle is
`x = β(ε - μ)` in thermal units. The physical inputs are additive energies and
the allowed occupations, all natural numbers for bosons and zero or one for
fermions. The grand canonical postulate gives the two distributions. For
positive temperature the Bose sum converges exactly when `μ < ε`. There is
no such restriction on fermions. The variance sums below are centred on
the proved means and include all allowed occupations.
-/

namespace PhyslibStatisticalMechanics.QuantumModes

open Real Filter
open scoped Topology

noncomputable section

/-- Grand canonical weights for additive energies depend only on the
occupation and reduced one-particle cost. -/
theorem grand_eq {S : Type*} (N : S → ℕ) (β ε μ : ℝ) :
    GrandCanonical.probability (fun s => N s * ε) N β μ =
      gibbs (fun s => N s * (β * (ε - μ))) := by
  unfold GrandCanonical.probability
  congr 1
  funext s
  unfold GrandCanonical.exponent
  ring

/-- Gibbs weights of an unrestricted mode, physically meaningful for `x > 0`. -/
def boseLaw (x : ℝ) : ℕ → ℝ := gibbs (fun n => n * x)

/-- Gibbs weights of a Pauli-limited mode. The occupied state is `true`. -/
def fermiLaw (x : ℝ) : Bool → ℝ := gibbs (fun b => b.toNat * x)

/-- Bose–Einstein mean occupation for `x > 0`. -/
def bose (x : ℝ) : ℝ := 1 / (exp x - 1)

/-- Fermi–Dirac mean occupation. -/
def fermi (x : ℝ) : ℝ := 1 / (exp x + 1)

variable {x : ℝ}

private theorem bose_weight (x : ℝ) (n : ℕ) : exp (-(n * x)) = exp (-x) ^ n := by
  rw [← exp_nat_mul, mul_neg]

/-- The unrestricted partition sum converges exactly at positive cost. -/
theorem bose_summable_iff (x : ℝ) :
    (Summable fun n : ℕ => exp (-(n * x))) ↔ 0 < x := by
  simp only [bose_weight, summable_geometric_iff_norm_lt_one, Real.norm_eq_abs,
    abs_of_pos (exp_pos _), exp_lt_one_iff, neg_neg_iff_pos]

/-- With positive inverse temperature, the chemical potential must lie
strictly below the orbital energy for the Bose sum to converge. -/
theorem bose_grand_summable_iff {β : ℝ} (hβ : 0 < β) (ε μ : ℝ) :
    (Summable fun n : ℕ => exp (-GrandCanonical.exponent
      (fun j : ℕ => j * ε) id β μ n)) ↔ μ < ε := by
  have e (n : ℕ) : GrandCanonical.exponent (fun j : ℕ => j * ε) id β μ n =
      n * (β * (ε - μ)) := by
    simp only [GrandCanonical.exponent, id_eq]
    ring
  simp only [e, bose_summable_iff, mul_pos_iff_of_pos_left hβ, sub_pos]

private theorem norm_lt (hx : 0 < x) : ‖exp (-x)‖ < 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_lt_one_iff]
  exact neg_neg_of_pos hx

/-- The geometric law is normalised. -/
theorem bose_isProb (hx : 0 < x) : IsProb (boseLaw x) :=
  isProb_gibbs ((bose_summable_iff x).mpr hx)

/-- The probability of precisely `n` bosons in one orbital. -/
theorem bose_probability (hx : 0 < x) (n : ℕ) :
    boseLaw x n = (1 - exp (-x)) * exp (-x) ^ n := by
  simp only [boseLaw, gibbs, partitionSum, bose_weight]
  rw [(hasSum_geometric_of_norm_lt_one (norm_lt hx)).tsum_eq, div_inv_eq_mul, mul_comm]

private theorem bose_ratio (hx : 0 < x) : bose x = exp (-x) / (1 - exp (-x)) := by
  have h : 0 < exp x - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hx)
  have hd : 0 < 1 - (exp x)⁻¹ := by
    rw [← exp_neg]
    exact sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hx))
  rw [bose, exp_neg]
  field_simp

/-- The grand canonical Bose mean, including convergence of the first moment. -/
theorem bose_mean (hx : 0 < x) :
    HasSum (fun n : ℕ => boseLaw x n * n) (bose x) := by
  have h : 0 < 1 - exp (-x) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hx))
  convert (hasSum_coe_mul_geometric_of_norm_lt_one (norm_lt hx)).mul_left
    (1 - exp (-x)) using 1
  · funext n
    rw [bose_probability hx]
    ring
  · rw [bose_ratio hx]
    field_simp

/-- Bose fluctuations exceed the Poisson variance by the square of the mean. -/
theorem bose_variance (hx : 0 < x) :
    HasSum (fun n : ℕ => boseLaw x n * (n - bose x) ^ 2) (bose x * (1 + bose x)) := by
  have h : 0 < 1 - exp (-x) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hx))
  have h₂ := (hasSum_sq_mul_geometric_of_norm_lt_one (norm_lt hx)).mul_left (1 - exp (-x))
  convert (h₂.sub ((bose_mean hx).mul_left (2 * bose x))).add
    ((bose_isProb hx).hasSum.mul_left (bose x ^ 2)) using 1
  · funext n
    rw [bose_probability hx]
    ring
  · rw [bose_ratio hx]
    field_simp
    ring

/-- The two allowed Fermi occupations exhaust the probability. -/
theorem fermi_isProb (x : ℝ) : IsProb (fermiLaw x) :=
  isProb_gibbs (hasSum_fintype _).summable

/-- The probability of finding a fermion is the Fermi–Dirac function. -/
theorem fermi_probability (x : ℝ) : fermiLaw x true = fermi x := by
  simp [fermiLaw, gibbs, partitionSum, tsum_fintype, fermi, exp_neg]
  field_simp
  ring

/-- The Fermi mean is the probability of the occupied state. -/
theorem fermi_mean (x : ℝ) :
    HasSum (fun b : Bool => fermiLaw x b * b.toNat) (fermi x) := by
  simpa [Fintype.sum_bool, fermi_probability] using
    (hasSum_fintype (fun b : Bool => fermiLaw x b * b.toNat))

/-- Fermi fluctuations fall short of the Poisson variance by the square of the mean. -/
theorem fermi_variance (x : ℝ) :
    HasSum (fun b : Bool => fermiLaw x b * (b.toNat - fermi x) ^ 2)
      (fermi x * (1 - fermi x)) := by
  have h := (fermi_isProb x).hasSum.tsum_eq
  rw [tsum_fintype, Fintype.sum_bool, fermi_probability] at h
  have h₀ : fermiLaw x false = 1 - fermi x := by linarith
  convert hasSum_fintype (fun b : Bool => fermiLaw x b * (b.toNat - fermi x) ^ 2) using 1
  simp [fermi_probability, h₀]
  ring

/-- Classical dilute limit of the Bose mean relative to the Boltzmann weight. -/
theorem tendsto_bose_dilute :
    Tendsto (fun x => bose x / exp (-x)) atTop (𝓝 1) := by
  have h : Tendsto (fun x => 1 - exp (-x)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_exp_neg_atTop_nhds_zero
  apply (show Tendsto (fun x => (1 - exp (-x))⁻¹) atTop (𝓝 1) by
    simpa using h.inv₀ one_ne_zero).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [bose_ratio hx, div_right_comm, div_self (exp_pos _).ne', one_div]

/-- Classical dilute limit of the Fermi mean relative to the Boltzmann weight. -/
theorem tendsto_fermi_dilute :
    Tendsto (fun x => fermi x / exp (-x)) atTop (𝓝 1) := by
  have h : Tendsto (fun x => 1 + exp (-x)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_exp_neg_atTop_nhds_zero
  apply (show Tendsto (fun x => (1 + exp (-x))⁻¹) atTop (𝓝 1) by
    simpa using h.inv₀ one_ne_zero).congr
  intro x
  rw [fermi, exp_neg]
  field_simp

/-- Photons have zero chemical potential. With vacuum energy removed,
the mean energy of a mode is its photon energy times the Bose mean. -/
theorem photon_energy (kB : BoltzmannConstant) {T : Temperature} (hT : 0 < T.val)
    {h ν : ℝ} (hh : 0 < h) (hν : 0 < ν) :
    (Photon.mode 0 (h * ν)).meanEnergy kB T =
      h * ν * bose (h * ν / (kB * (T : ℝ))) := by
  rw [Photon.planck kB hT hh hν, bose, ← mul_div_assoc, mul_one]

/-- Rayleigh–Jeans limit. The thermal energy per photon mode, expressed
in units of `k_B T`, tends to one as `h ν / (k_B T)` falls to zero. -/
theorem tendsto_rayleighJeans :
    Tendsto (fun x => x * bose x) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (slope exp 0) (𝓝[>] 0) (𝓝 1) := by
    simpa using (hasDerivAt_iff_tendsto_slope_left_right.mp (hasDerivAt_exp 0)).2
  simpa [slope_def_field, bose, div_eq_mul_inv, mul_comm] using h.inv₀ one_ne_zero

end

end PhyslibStatisticalMechanics.QuantumModes
