/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Quantum.Entropy

/-!
# Quantum Gibbs states and the free energy minimum

The Hamiltonian H is an arbitrary finite complex Hermitian matrix on a
nonempty index type. Write θ = k_B T in the same energy units as H.
At positive θ the normalised exponential exp(−H/θ)/Z is the unique
minimiser of Tr(ρH) − θ Sᵥₙ(ρ) over **all** mixed states. No commutation
of the trial state and H is assumed. The algebraic parameter value θ = 0
uses total division in Lean and has no zero-temperature interpretation.

The minimum follows by dephasing and the classical Gibbs inequality.
Independently, taking the matrix logarithm gives the exact gap as θ
times Physlib's quantum relative entropy. The reference has full rank
so this relative entropy is finite even for a rank-deficient trial state.
-/

namespace PhyslibStatisticalMechanics.Quantum

open HermitianMat
open scoped RealInnerProductSpace
noncomputable section

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

/-- Dimensionless costs, one per energy eigenvector including multiplicities. -/
def costs (H : HermitianMat d ℂ) (θ : ℝ) (i : d) := H.H.eigenvalues i / θ

/-- Quantum partition function at thermal energy θ = k_B T. -/
def partition (H : HermitianMat d ℂ) (θ : ℝ) := partitionSum (costs H θ)

/-- The finite spectrum is nonempty, so the normalising factor is positive. -/
theorem partition_pos (H : HermitianMat d ℂ) (θ : ℝ) : 0 < partition H θ :=
  partitionSum_pos (hasSum_fintype _).summable

/-- Quantum thermal state, with Gibbs probabilities in an energy eigenbasis. -/
def gibbsState (H : HermitianMat d ℂ) (θ : ℝ) : MState d :=
  mixture H.H.eigenvectorUnitary (gibbs (costs H θ)) (isProb_gibbs (hasSum_fintype _).summable)

/-- An energy measurement in the spectral basis returns the classical Gibbs weights. -/
theorem populations_gibbs (H : HermitianMat d ℂ) (θ : ℝ) :
    populations H.H.eigenvectorUnitary (gibbsState H θ) = gibbs (costs H θ) :=
  populations_mixture _ _

/-- Functional calculus in H recovers the density matrix without choosing
vectors within degenerate eigenspaces. -/
theorem gibbsState_cfc (H : HermitianMat d ℂ) (θ : ℝ) :
    (gibbsState H θ).M = H.cfc (fun x => Real.exp (-(x / θ)) / partition H θ) := by
  conv_rhs => arg 1; rw [H.eq_conj_diagonal]
  rw [cfc_conj_unitary, cfc_diagonal]
  have h : gibbs (costs H θ) =
      fun i => Real.exp (-(H.H.eigenvalues i / θ)) / partition H θ := by
    funext i
    rfl
  simp only [gibbsState, mixture, Function.comp_def, h]

omit [Nonempty d] in
private theorem exponential_cfc (H : HermitianMat d ℂ) (θ : ℝ) :
    ((-θ⁻¹) • H).exp = H.cfc (fun x => Real.exp (-(x / θ))) := by
  rw [HermitianMat.exp, ← H.cfc_const_mul_id, ← cfc_comp_apply]
  simp only [div_eq_mul_inv, neg_mul, mul_comm θ⁻¹]

omit [Nonempty d] in
/-- The partition function is Tr exp(−H/θ). -/
theorem partition_eq_trace (H : HermitianMat d ℂ) (θ : ℝ) :
    partition H θ = ((-θ⁻¹) • H).exp.trace := by
  rw [exponential_cfc, trace_cfc_eq, partition, partitionSum, tsum_fintype]
  rfl

omit [Nonempty d] in
/-- A supplied diagonalisation computes Z without sorting eigenvalues. -/
theorem partition_basis (U : 𝐔[d]) (E : d → ℝ) (θ : ℝ) :
    partition ((diagonal ℂ E).conj U.val) θ = partitionSum (fun i => E i / θ) := by
  rw [partition_eq_trace, exponential_cfc, cfc_conj_unitary, trace_conj_unitary,
    cfc_diagonal, trace_diagonal, partitionSum, tsum_fintype]
  rfl

/-- Any orthonormal energy eigenbasis gives the same Gibbs state. -/
theorem gibbsState_basis (U : 𝐔[d]) (E : d → ℝ) (θ : ℝ) :
    gibbsState ((diagonal ℂ E).conj U.val) θ =
      mixture U (gibbs (fun i => E i / θ)) (isProb_gibbs (hasSum_fintype _).summable) := by
  apply MState.ext
  rw [gibbsState_cfc, partition_basis, cfc_conj_unitary, cfc_diagonal]
  have h : gibbs (fun i => E i / θ) =
      fun i => Real.exp (-(E i / θ)) / partitionSum (fun j => E j / θ) := by
    funext i
    rfl
  simp only [mixture, Function.comp_def, h]

/-- The state is exp(−H/θ)/Z, with the exponential defined by spectral calculus. -/
theorem gibbsState_eq_exp (H : HermitianMat d ℂ) (θ : ℝ) :
    (gibbsState H θ).M = (partition H θ)⁻¹ • ((-θ⁻¹) • H).exp := by
  rw [gibbsState_cfc, exponential_cfc, ← H.cfc_const_mul]
  simp only [div_eq_mul_inv, mul_comm (partition H θ)⁻¹]

/-- All occupations are positive. In particular the density operator has full rank. -/
theorem gibbsState_full_rank (H : HermitianMat d ℂ) (θ : ℝ) :
    (gibbsState H θ).M.NonSingular := by
  rw [gibbsState_cfc]
  exact cfc_nonSingular _ _ fun _ => (div_pos (Real.exp_pos _) (partition_pos H θ)).ne'

/-- The density matrix logarithm is an affine function of the Hamiltonian. -/
theorem log_gibbsState (H : HermitianMat d ℂ) (θ : ℝ) :
    (gibbsState H θ).M.log = (-θ⁻¹) • H - Real.log (partition H θ) • 1 := by
  rw [HermitianMat.log, gibbsState_cfc, ← cfc_comp_apply, ← H.cfc_const_mul_id,
    ← H.cfc_const (Real.log _), ← cfc_sub_apply]
  simp only [Real.log_div (Real.exp_pos _).ne' (partition_pos H θ).ne', Real.log_exp]
  simp only [div_eq_mul_inv, neg_mul, mul_comm θ⁻¹]

/-- Free energy of a trial state in energy units, at bath thermal energy θ. -/
def freeEnergy (H : HermitianMat d ℂ) (θ : ℝ) (ρ : MState d) :=
  ⟪ρ.M, H⟫ - θ * Sᵥₙ ρ

/-- The relative entropy to a thermal state cannot diverge. -/
theorem relative_gibbs_finite (H : HermitianMat d ℂ) (θ : ℝ) (ρ : MState d) :
    qRelativeEnt ρ (gibbsState H θ) ≠ ⊤ := by
  have := gibbsState_full_rank H θ
  exact qRelativeEnt_ne_top

/-- Free energy decomposes into the equilibrium value and the cost of
departing from the Gibbs state, measured by Umegaki relative entropy. -/
theorem freeEnergy_eq_relative (H : HermitianMat d ℂ) {θ : ℝ} (hθ : 0 < θ)
    (ρ : MState d) : freeEnergy H θ ρ =
      -θ * Real.log (partition H θ) + θ * (qRelativeEnt ρ (gibbsState H θ)).toReal := by
  have := gibbsState_full_rank H θ
  have e := congrArg EReal.toReal (qRelativeEnt_rank (ρ := ρ) (σ := gibbsState H θ))
  rw [EReal.toReal_coe_ennreal, EReal.toReal_coe, inner_sub_right, log_gibbsState,
    inner_sub_right, real_inner_smul_right, real_inner_smul_right, inner_one,
    ρ.tr, real_inner_comm ρ.M.log] at e
  rw [freeEnergy, Sᵥₙ_eq_neg_trace_log, e]
  field_simp
  ring

/-- The equilibrium free energy is −k_B T log Z. -/
theorem freeEnergy_gibbs (H : HermitianMat d ℂ) {θ : ℝ} (hθ : 0 < θ) :
    freeEnergy H θ (gibbsState H θ) = -θ * Real.log (partition H θ) := by
  rw [freeEnergy_eq_relative H hθ, qRelEntropy_self]
  simp

omit [Nonempty d] in
private theorem mean_costs (H : HermitianMat d ℂ) (θ : ℝ) (ρ : MState d) :
    ∑' i, populations H.H.eigenvectorUnitary ρ i * costs H θ i = ⟪ρ.M, H⟫ / θ := by
  conv_rhs => arg 1; rhs; rw [H.eq_conj_diagonal]
  rw [mean_eq_population_sum, tsum_fintype, Finset.sum_div]
  simp only [costs, mul_div_assoc]

private theorem entropy_bounds (H : HermitianMat d ℂ) (θ : ℝ) (ρ : MState d) :
    Sᵥₙ ρ ≤ entropy (populations H.H.eigenvectorUnitary ρ) ∧
    entropy (populations H.H.eigenvectorUnitary ρ) ≤
      ⟪ρ.M, H⟫ / θ + Real.log (partition H θ) := by
  constructor
  · have h := entropy_le_dephase H.H.eigenvectorUnitary ρ
    rwa [dephase, entropy_mixture] at h
  · rw [← mean_costs]
    exact entropy_le_mean_add_log (hasSum_fintype _).summable
      (populations_isProb _ _) (hasSum_fintype _).summable

/-- **Quantum variational principle.** Any state, with or without
coherence between energy levels, has at least the Gibbs free energy. -/
theorem freeEnergy_minimum (H : HermitianMat d ℂ) {θ : ℝ} (hθ : 0 < θ) (ρ : MState d) :
    freeEnergy H θ (gibbsState H θ) ≤ freeEnergy H θ ρ := by
  obtain ⟨ha, hb⟩ := entropy_bounds H θ ρ
  have h := mul_le_mul_of_nonneg_left (ha.trans hb) hθ.le
  rw [mul_add, mul_div_cancel₀ _ hθ.ne'] at h
  rw [freeEnergy_gibbs H hθ, freeEnergy]
  linarith

/-- With an upper bound on mean energy fixed at the equilibrium value,
the Gibbs state maximises entropy over arbitrary trial states. -/
theorem entropy_maximum (H : HermitianMat d ℂ) {θ : ℝ} (hθ : 0 < θ) (ρ : MState d)
    (hE : ⟪ρ.M, H⟫ ≤ ⟪(gibbsState H θ).M, H⟫) :
    Sᵥₙ ρ ≤ Sᵥₙ (gibbsState H θ) := by
  have h := freeEnergy_minimum H hθ ρ
  unfold freeEnergy at h
  exact (mul_le_mul_iff_right₀ hθ).mp (by linarith)

/-- The minimiser is unique even for degenerate Hamiltonians. -/
theorem freeEnergy_eq_iff (H : HermitianMat d ℂ) {θ : ℝ} (hθ : 0 < θ) (ρ : MState d) :
    freeEnergy H θ ρ = freeEnergy H θ (gibbsState H θ) ↔ ρ = gibbsState H θ := by
  refine ⟨fun h => ?_, congrArg _⟩
  rw [freeEnergy_gibbs H hθ, freeEnergy] at h
  obtain ⟨ha, hb⟩ := entropy_bounds H θ ρ
  have h' : ⟪ρ.M, H⟫ / θ + Real.log (partition H θ) = Sᵥₙ ρ := by
    field_simp
    linarith
  have he := le_antisymm ha (hb.trans_eq h')
  have hm : ρ = dephase H.H.eigenvectorUnitary ρ := by
    apply (entropy_dephase_eq_iff _ _).mp
    rwa [dephase, entropy_mixture]
  have hp : populations H.H.eigenvectorUnitary ρ = gibbs (costs H θ) := by
    refine eq_gibbs_of_mean_add_log_le (hasSum_fintype _).summable (populations_isProb _ _)
      (hasSum_fintype _).summable ?_
    rw [mean_costs]
    exact h'.trans_le ha
  refine hm.trans ?_
  apply MState.ext
  simp only [dephase, gibbsState, mixture, hp]

omit [Nonempty d] in
/-- Moving the zero of energy shifts the free energy by the same constant. -/
theorem freeEnergy_shift (H : HermitianMat d ℂ) (θ c : ℝ) (ρ : MState d) :
    freeEnergy (H + c • 1) θ ρ = freeEnergy H θ ρ + c := by
  rw [freeEnergy, freeEnergy, inner_add_right, real_inner_smul_right, inner_one, ρ.tr]
  ring

/-- Changing the energy origin does not change the density operator. -/
theorem gibbs_shift (H : HermitianMat d ℂ) {θ : ℝ} (hθ : 0 < θ) (c : ℝ) :
    gibbsState (H + c • 1) θ = gibbsState H θ := by
  apply (freeEnergy_eq_iff H hθ _).mp
  apply le_antisymm _ (freeEnergy_minimum H hθ _)
  have h := freeEnergy_minimum (H + c • 1) hθ (gibbsState H θ)
  rwa [freeEnergy_shift, freeEnergy_shift, add_le_add_iff_right] at h

end
end PhyslibStatisticalMechanics.Quantum
