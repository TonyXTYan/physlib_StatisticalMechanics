/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Quantum.Purification

/-!
# Work from a pair of quantum systems at gravitational equilibrium

Take finite systems held at fixed clock rates A and B relative to a common
reference time. Local thermal energies a and b are in units of energy
(k_B times the local temperature), so the Tolman condition is A a = B b.
The energies measured at the reference clock are additive at the beginning
and end of a cyclic drive. Interactions can act during the drive.

With initial Gibbs marginals, the work delivered by any joint unitary is
bounded by the redshifted thermal energy times the decrease in mutual
information. For an initial product state no positive work is possible.
An entangled state with the very same two marginals can have a different
work bound. We make no assertion that every unitary can be realised.
-/

namespace PhyslibStatisticalMechanics.QuantumBath

open Quantum
open scoped RealInnerProductSpace
noncomputable section

variable {d e : Type*} [Fintype d] [Fintype e] [DecidableEq d] [DecidableEq e]

/-- Expected energy at the reference clock, with no interaction energy. -/
def energy (A B : ℝ) (H : HermitianMat d ℂ) (K : HermitianMat e ℂ)
    (ρ : MState (d × e)) : ℝ :=
  A * ⟪ρ.traceRight.M, H⟫ + B * ⟪ρ.traceLeft.M, K⟫

/-- Correlations contribute a separate term to the composite free energy. -/
theorem decomposition (H : HermitianMat d ℂ) (K : HermitianMat e ℂ)
    (ρ : MState (d × e)) {A B a b θ : ℝ} (ha : A*a = θ) (hb : B*b = θ) :
    energy A B H K ρ - θ * Sᵥₙ ρ =
    A * freeEnergy H a ρ.traceRight + B * freeEnergy K b ρ.traceLeft + θ * qMutualInfo ρ := by
  simp only [energy, freeEnergy, qMutualInfo]
  linear_combination Sᵥₙ ρ.traceRight * ha + Sᵥₙ ρ.traceLeft * hb

private theorem info_nonneg (ρ : MState (d × e)) : 0 ≤ qMutualInfo ρ := by
  have h := congrArg EReal.toReal (qMutualInfo_as_qRelativeEnt ρ)
  rw [EReal.toReal_coe, EReal.toReal_coe_ennreal] at h
  exact h ▸ ENNReal.toReal_nonneg

private theorem info_product (ρ : MState d) (σ : MState e) :
    qMutualInfo (ρ ⊗ᴹ σ) = 0 := by
  have h := qMutualInfo_as_qRelativeEnt (ρ ⊗ᴹ σ)
  rw [MState.traceRight_prod_eq, MState.traceLeft_prod_eq, qRelEntropy_self] at h
  simpa using h

variable [Nonempty d] [Nonempty e]

omit [Fintype e] [DecidableEq e] [Nonempty e] in
/-- Redshifting both the Hamiltonian and thermal energy leaves the state invariant. -/
theorem gibbs_redshift (H : HermitianMat d ℂ) (a : ℝ) {A : ℝ} (hA : 0 < A) :
    gibbsState (A • H) (A*a) = gibbsState H a := by
  apply MState.ext
  rw [gibbsState_eq_exp, gibbsState_eq_exp, partition_eq_trace, partition_eq_trace,
      smul_smul, show -(A*a)⁻¹*A = -a⁻¹ by
        rw [mul_inv, neg_mul, mul_right_comm, inv_mul_cancel₀ hA.ne', one_mul]]

/-- A cyclic unitary drive with initially thermal marginals. Positive work
requires a strict decrease of mutual information, measured in nats. -/
theorem work_le_information (H : HermitianMat d ℂ) (K : HermitianMat e ℂ)
    {A B a b θ : ℝ} (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 0 < b)
    (h1 : A*a = θ) (h2 : B*b = θ) (ρ : MState (d × e)) (U : 𝐔[d × e])
    (l : ρ.traceRight = gibbsState H a) (r : ρ.traceLeft = gibbsState K b) :
    energy A B H K ρ - energy A B H K (ρ.uConj U) ≤
      θ * (qMutualInfo ρ - qMutualInfo (ρ.uConj U)) := by
  have x := decomposition H K ρ h1 h2
  have y := decomposition H K (ρ.uConj U) h1 h2
  rw [entropy_uConj] at y
  rw [l, r] at x
  have bound := add_le_add
    (mul_le_mul_of_nonneg_left (freeEnergy_minimum H ha (ρ.uConj U).traceRight) hA.le)
    (mul_le_mul_of_nonneg_left (freeEnergy_minimum K hb (ρ.uConj U).traceLeft) hB.le)
  linarith only [bound,x,y]

/-- A product of local Gibbs states at a common redshifted temperature is
passive even under joint operations on both systems. -/
theorem passive (H : HermitianMat d ℂ) (K : HermitianMat e ℂ)
    {A B a b : ℝ} (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 0 < b)
    (ht : A*a = B*b) (U : 𝐔[d × e]) :
    let ρ := gibbsState H a ⊗ᴹ gibbsState K b
    energy A B H K ρ ≤ energy A B H K (ρ.uConj U) := by
  let ρ := gibbsState H a ⊗ᴹ gibbsState K b
  have hw := work_le_information H K hA hB ha hb ht rfl ρ U
    (MState.traceRight_prod_eq _ _) (MState.traceLeft_prod_eq _ _)
  have h : qMutualInfo ρ = 0 := info_product _ _
  rw [h, zero_sub] at hw
  exact sub_nonpos.mp (hw.trans
    (mul_nonpos_of_nonneg_of_nonpos (mul_pos hB hb).le (neg_nonpos.mpr (info_nonneg _))))

end
end PhyslibStatisticalMechanics.QuantumBath
