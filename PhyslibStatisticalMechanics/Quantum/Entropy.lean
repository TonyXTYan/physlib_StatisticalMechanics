/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Ensembles.MaximumEntropy
import QuantumInfo.Entropy.Relative

/-!
# Von Neumann entropy and removal of coherences

We use Physlib's finite-dimensional complex density matrices `MState` and
its von Neumann entropy `Sᵥₙ` in units of k_B with natural logarithms.
A measurement here resolves a complete orthonormal basis, even within
a degenerate eigenspace. Forgetting the outcome removes coherences in
that basis. The mean of any observable diagonal in the basis is preserved.

Squared overlaps of the measurement basis and an eigenbasis form a
doubly stochastic matrix. Strict concavity determines exactly when
dephasing preserves entropy, including zero or repeated eigenvalues.
-/

namespace PhyslibStatisticalMechanics.Quantum

open HermitianMat Real
open scoped ComplexOrder RealInnerProductSpace
noncomputable section

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- A unitary change of state preserves von Neumann entropy. -/
theorem entropy_uConj (ρ : MState d) (U : 𝐔[d]) : Sᵥₙ (ρ.uConj U) = Sᵥₙ ρ := by
  rw [Sᵥₙ, MState.uConj_spectrum_eq, Sᵥₙ]

/-- Probabilities of the basis vectors given by the columns of U. -/
def populations (U : 𝐔[d]) (ρ : MState d) (i : d) : ℝ :=
  ((ρ.uConj (star U)).m i i).re

/-- Positivity and the trace-one condition give normalised probabilities. -/
theorem populations_isProb (U : 𝐔[d]) (ρ : MState d) : IsProb (populations U ρ) where
  nonneg i := (Complex.le_def.mp ((ρ.uConj (star U)).psd.diag_nonneg (i := i))).1
  hasSum := by
    have h : ∑ i, populations U ρ i = 1 := by
      simpa only [populations, Matrix.trace, Matrix.diag_apply, Complex.re_sum, Complex.one_re]
        using congrArg Complex.re (ρ.uConj (star U)).tr'
    exact h ▸ hasSum_fintype (populations U ρ)

/-- A density matrix with the given probabilities in the columns of U. -/
def mixture (U : 𝐔[d]) (p : d → ℝ) (hp : IsProb p) : MState d where
  M := (diagonal ℂ p).conj U.val
  nonneg := conj_nonneg _ (diagonal_nonneg.mpr hp.nonneg)
  tr := by
    have h := hp.hasSum.tsum_eq
    rw [tsum_fintype] at h
    rw [trace_conj_unitary, trace_diagonal, h]

/-- Entropy of an orthogonal mixture is the Shannon entropy of its weights. -/
theorem entropy_mixture (U : 𝐔[d]) {p : d → ℝ} (hp : IsProb p) :
    Sᵥₙ (mixture U p hp) = entropy p := by
  rw [Sᵥₙ_eq_trace_cfc_negMulLog, mixture, cfc_conj_unitary, trace_conj_unitary,
    cfc_diagonal, trace_diagonal, entropy, tsum_fintype]
  rfl

/-- Measuring in the original basis of a mixture recovers its weights. -/
theorem populations_mixture (U : 𝐔[d]) {p : d → ℝ} (hp : IsProb p) :
    populations U (mixture U p hp) = p := by
  funext i
  change ((((diagonal ℂ p).conj U.val).conj (star U.val)).mat i i).re = p i
  rw [conj_conj, Unitary.coe_star_mul_self, conj_one, diagonal_mat]
  simp

/-- Dephasing in a chosen orthonormal basis, with the measurement result discarded. -/
def dephase (U : 𝐔[d]) (ρ : MState d) : MState d :=
  mixture U (populations U ρ) (populations_isProb U ρ)

/-- An immediate repetition of the measurement has the same statistics. -/
theorem populations_dephase (U : 𝐔[d]) (ρ : MState d) :
    populations U (dephase U ρ) = populations U ρ :=
  populations_mixture U _

/-- Expectation of an observable diagonal in the measurement basis. -/
theorem mean_eq_population_sum (U : 𝐔[d]) (ρ : MState d) (E : d → ℝ) :
    ⟪ρ.M, (diagonal ℂ E).conj U.val⟫ = ∑ i, populations U ρ i * E i := by
  rw [← inner_conj_unitary _ _ (star U), conj_conj]
  simp only [Unitary.coe_star, Unitary.coe_star_mul_self, conj_one]
  simp [inner_eq_re_trace, Matrix.trace, populations, MState.m, MState.uConj,
    -MState.mat_M, diagonal_mat]
  rfl

/-- Purity is the sum of squared probabilities in an orthogonal mixture. -/
theorem purity_mixture (U : 𝐔[d]) {p : d → ℝ} (hp : IsProb p) :
    ((mixture U p hp).purity : ℝ) = ∑ i, p i ^ 2 := by
  change ⟪(mixture U p hp).M, (diagonal ℂ p).conj U.val⟫ = _
  rw [mean_eq_population_sum, populations_mixture]
  simp only [sq]

/-- Relative entropy to an orthogonal mixture with strictly positive weights
depends on the full input entropy and the populations in the reference basis.
Coherences contribute to the former. -/
theorem relative_mixture (U : 𝐔[d]) (ρ : MState d) {p : d → ℝ}
    (hp : IsProb p) (hpos : ∀ i, 0 < p i) :
    qRelativeEnt ρ (mixture U p hp) ≠ ⊤ ∧
    (qRelativeEnt ρ (mixture U p hp)).toReal =
      -Sᵥₙ ρ - ∑ i, populations U ρ i * Real.log (p i) := by
  have full : (mixture U p hp).M.NonSingular := by
    apply (nonSingular_iff_conj (Unitary.isUnit_coe (U := U))).2
    constructor
    rw [diagonal_mat, Matrix.isUnit_diagonal, Pi.isUnit_iff]
    exact fun i => isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (hpos i).ne')
  refine ⟨qRelativeEnt_ne_top, ?_⟩
  have e := congrArg EReal.toReal (qRelativeEnt_rank (ρ := ρ) (σ := mixture U p hp))
  rw [EReal.toReal_coe_ennreal, EReal.toReal_coe, inner_sub_right,
    real_inner_comm ρ.M.log] at e
  rw [e, Sᵥₙ_eq_neg_trace_log, neg_neg]
  change _ - ⟪ρ.M, ((diagonal ℂ p).conj U.val).cfc Real.log⟫ = _
  rw [cfc_conj_unitary, cfc_diagonal, mean_eq_population_sum]
  rfl

/-- Dephasing preserves the mean energy in an energy eigenbasis. -/
theorem mean_dephase (H : HermitianMat d ℂ) (ρ : MState d) :
    ⟪(dephase H.H.eigenvectorUnitary ρ).M, H⟫ = ⟪ρ.M, H⟫ := by
  conv_lhs => rhs; rw [H.eq_conj_diagonal]
  conv_rhs => rhs; rw [H.eq_conj_diagonal]
  rw [mean_eq_population_sum, mean_eq_population_sum, populations_dephase]

private theorem overlap_formula (A : HermitianMat d ℂ) (i : d) :
    (A.mat i i).re = ∑ j, ‖A.H.eigenvectorUnitary.val i j‖ ^ 2 * A.H.eigenvalues j := by
  conv_lhs => rw [A.eq_conj_diagonal]
  rw [conj_apply_mat, diagonal_mat, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  change (( _ * (_ : ℂ)) * star (_ : ℂ)).re = _
  rw [mul_right_comm]
  simp [Complex.mul_conj, ← Complex.normSq_eq_norm_sq]

private theorem jensen (ρ : MState d) :
    Sᵥₙ ρ ≤ entropy (fun i => (ρ.m i i).re) ∧
    (Sᵥₙ ρ = entropy (fun i => (ρ.m i i).re) →
      ρ.M = diagonal ℂ (fun i => (ρ.m i i).re)) := by
  let V := ρ.M.H.eigenvectorUnitary
  let p := ρ.M.H.eigenvalues
  let w (i j : d) := ‖V.val i j‖ ^ 2
  let q (i : d) := (ρ.m i i).re
  have hw (i : d) : ∀ j ∈ Finset.univ, 0 ≤ w i j := fun j _ => sq_nonneg _
  have hr (i : d) : ∑ j, w i j = 1 := Matrix.unitary_row_sum_norm_sq _ V.2.2 i
  have hc (j : d) : ∑ i, w i j = 1 := Matrix.unitary_col_sum_norm_sq _ V.2.1 j
  have hp : ∀ j ∈ Finset.univ, p j ∈ Set.Ici 0 := fun j _ => ρ.eigenvalue_nonneg j
  have hq (i : d) : q i = ∑ j, w i j • p j := overlap_formula ρ.M i
  have bound (i : d) (_ : i ∈ Finset.univ) :
      ∑ j, w i j • negMulLog (p j) ≤ negMulLog (q i) := by
    rw [hq]
    exact concaveOn_negMulLog.le_map_sum (hw i) (hr i) hp
  have hS : Sᵥₙ ρ = ∑ i, ∑ j, w i j • negMulLog (p j) := by
    rw [Sᵥₙ_eq_trace_cfc_negMulLog, trace_cfc_eq, Finset.sum_comm]
    simp only [← Finset.sum_smul, hc, one_smul, p]
  rw [hS, entropy, tsum_fintype]
  refine ⟨Finset.sum_le_sum bound, fun h => ?_⟩
  have hi := (Finset.sum_eq_sum_iff_of_le bound).mp h
  have constant (i j : d) (hn : w i j ≠ 0) : p j = q i := by
    have e := (hi i (Finset.mem_univ i)).symm
    rw [hq] at e ⊢
    exact (strictConcaveOn_negMulLog.map_sum_eq_iff' (hw i) (hr i) hp).mp e j
      (Finset.mem_univ j) hn
  have intertwine : V.val * (diagonal ℂ p).mat = (diagonal ℂ q).mat * V.val := by
    ext i j
    rw [diagonal_mat, diagonal_mat, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hz : V.val i j = 0
    · simp [hz]
    rw [constant i j (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)), mul_comm]
  rw [ρ.M.eq_conj_diagonal]
  apply HermitianMat.ext
  rw [conj_apply_mat, intertwine, Matrix.mul_assoc]
  change (diagonal ℂ q).mat * (V.val * star V.val) = (diagonal ℂ q).mat
  rw [V.2.2, Matrix.mul_one]

/-- Dephasing cannot lower entropy, for any input state and any basis. -/
theorem entropy_le_dephase (U : 𝐔[d]) (ρ : MState d) : Sᵥₙ ρ ≤ Sᵥₙ (dephase U ρ) := by
  rw [dephase, entropy_mixture, ← entropy_uConj ρ (star U)]
  exact (jensen (ρ.uConj (star U))).1

/-- Equality holds precisely when the state already has no coherences
in the chosen basis. -/
theorem entropy_dephase_eq_iff (U : 𝐔[d]) (ρ : MState d) :
    Sᵥₙ ρ = Sᵥₙ (dephase U ρ) ↔ ρ = dephase U ρ := by
  refine ⟨fun h => ?_, congrArg Sᵥₙ⟩
  rw [dephase, entropy_mixture, ← entropy_uConj ρ (star U)] at h
  have e := (jensen (ρ.uConj (star U))).2 h
  apply MState.ext
  change ρ.M = (diagonal ℂ _).conj U.val
  change _ = diagonal ℂ (populations U ρ) at e
  rw [← e]
  simp [MState.uConj, conj_conj]

end
end PhyslibStatisticalMechanics.Quantum
