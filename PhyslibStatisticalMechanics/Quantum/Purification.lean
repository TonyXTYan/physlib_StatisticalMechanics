/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Quantum.Gibbs

/-!
# Pure pairs with two thermal marginals

For two copies of a finite system choose the same energy basis on
each side. The thermofield double is a coherent sum of pairs of
matching eigenvectors, weighted by square roots of the Gibbs probabilities.
Both partial traces give the original density operator, although the joint
state has zero entropy. The construction allows independent unitary choices
on each side before specialising to two identical Hamiltonians.

More generally, arbitrary finite pure pairs give two Gram matrices with
matching nonzero spectra. Their purities and von Neumann entropies agree
even when the two factors have different dimensions.

The thermal interpretation assumes θ = k_B T > 0. Lean's total division
at zero gives a formal value at θ = 0, unrelated to the cold limit. These
results concern finite systems only and assume no gravitational interpretation.
-/

namespace PhyslibStatisticalMechanics.Quantum

open scoped Matrix
noncomputable section

variable {d : Type*} [Fintype d] [DecidableEq d]

section Marginals

variable {e : Type*} [Fintype e] [DecidableEq e]

/-- Coefficient matrix of any normalised bipartite pure state. The first
subsystem indexes rows and the second indexes columns. -/
def coefficients (ψ : Ket (d × e)) : Matrix d e ℂ := Matrix.of fun i j => ψ (i,j)

/-- The two reduced density matrices are Gram products. Transposing the
second product keeps the ket index on the row for complex coefficients. -/
theorem marginal_products (ψ : Ket (d × e)) :
    (MState.pure ψ).traceRight.m = coefficients ψ * (coefficients ψ)ᴴ ∧
    (MState.pure ψ).traceLeft.m = ((coefficients ψ)ᴴ * coefficients ψ)ᵀ := by
  constructor
  · ext i j
    change (MState.pure ψ).m.traceRight i j = _
    simp only [Matrix.traceRight, Matrix.of_apply, MState.pure_apply, coefficients,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
  · ext i j
    change (MState.pure ψ).m.traceLeft i j = _
    simp only [Matrix.traceLeft, Matrix.of_apply, MState.pure_apply, coefficients,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply, Complex.star_def]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- Padding each marginal by zeros for the other subsystem gives identical
characteristic polynomials, including multiplicities. -/
theorem marginal_charpoly (ψ : Ket (d × e)) :
    Polynomial.X ^ Fintype.card e * (MState.pure ψ).traceRight.m.charpoly =
      Polynomial.X ^ Fintype.card d * (MState.pure ψ).traceLeft.m.charpoly := by
  rw [(marginal_products ψ).1, (marginal_products ψ).2, Matrix.charpoly_transpose]
  exact Matrix.charpoly_mul_comm' _ _

/-- When the subsystems have the same index type, their sorted eigenvalues
agree pointwise, including any zero eigenvalues. -/
theorem marginal_eigenvalues (ψ : Ket (d × d)) :
    (MState.pure ψ).traceRight.Hermitian.eigenvalues =
      (MState.pure ψ).traceLeft.Hermitian.eigenvalues := by
  rw [Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff]
  rw [(marginal_products ψ).1, (marginal_products ψ).2, Matrix.charpoly_transpose]
  exact Matrix.charpoly_mul_comm _ _

/-- A bipartite pure state gives the same local purity and entropy on both
sides. This also covers rectangular coefficient matrices. -/
theorem marginal_invariants (ψ : Ket (d × e)) :
    (MState.pure ψ).traceRight.purity = (MState.pure ψ).traceLeft.purity ∧
    Sᵥₙ (MState.pure ψ).traceRight = Sᵥₙ (MState.pure ψ).traceLeft := by
  refine ⟨?_, (Sᵥₙ_of_partial_eq ψ).symm⟩
  apply Subtype.ext
  rw [MState.purity, MState.purity]
  change inner ℝ (MState.pure ψ).traceRight.M (MState.pure ψ).traceRight.M =
    inner ℝ (MState.pure ψ).traceLeft.M (MState.pure ψ).traceLeft.M
  rw [HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
  change Complex.re ((MState.pure ψ).traceRight.m * (MState.pure ψ).traceRight.m).trace =
    Complex.re ((MState.pure ψ).traceLeft.m * (MState.pure ψ).traceLeft.m).trace
  rw [(marginal_products ψ).1, (marginal_products ψ).2, ← Matrix.transpose_mul,
    Matrix.trace_transpose]
  have he := Matrix.trace_mul_comm (coefficients ψ)
    ((coefficients ψ)ᴴ * coefficients ψ * (coefficients ψ)ᴴ)
  simpa only [Matrix.mul_assoc] using congrArg Complex.re he

end Marginals

/-- Coefficients of the pure pair ∑ᵢ √pᵢ Uᵢ ⊗ Vᵢ, with Uᵢ and Vᵢ the
columns of the two basis matrices. The last factor is transposed because
both columns enter as kets. -/
def amplitudes (U V : 𝐔[d]) (p : d → ℝ) : Matrix d d ℂ :=
  U.val * Matrix.diagonal (fun i => (Real.sqrt (p i) : ℂ)) * V.valᵀ

private theorem transpose_amplitudes (U V : 𝐔[d]) (p : d → ℝ) :
    (amplitudes U V p)ᵀ = amplitudes V U p := by
  simp [amplitudes, Matrix.transpose_mul, Matrix.mul_assoc]

private theorem amplitudes_product (U V : 𝐔[d]) {p : d → ℝ} (hp : IsProb p) :
    amplitudes U V p * (amplitudes U V p)ᴴ = (mixture U p hp).m := by
  let D := Matrix.diagonal (fun i => (Real.sqrt (p i) : ℂ))
  have unit : V.valᵀ * V.valᵀᴴ = 1 := by
    rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, ← Matrix.transpose_mul]
    change (star V.val * V.val)ᵀ = 1
    rw [V.2.1, Matrix.transpose_one]
  have sq : D * Dᴴ = (HermitianMat.diagonal ℂ p).mat := by
    rw [HermitianMat.diagonal_mat]
    simp only [D, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hp.nonneg i)]
  change U.val * D * V.valᵀ * (U.val * D * V.valᵀ)ᴴ =
    U.val * (HermitianMat.diagonal ℂ p).mat * U.valᴴ
  rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ V.valᵀ, unit,
    Matrix.mul_one, Matrix.conjTranspose_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ D, sq]

/-- Normalised bipartite vector with the prescribed Schmidt probabilities. -/
def pair (U V : 𝐔[d]) (p : d → ℝ) (hp : IsProb p) : Ket (d × d) where
  vec x := amplitudes U V p x.1 x.2
  normalized' := by
    have h := congrArg (fun M => (Matrix.trace M).re) (amplitudes_product U V hp)
    simp only [MState.tr', Complex.one_re] at h
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.re_sum, Complex.star_def, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq] at h
    rw [Fintype.sum_prod_type]
    exact h

/-- Discard the second system to obtain the specified mixture on the first. -/
theorem pair_traceRight (U V : 𝐔[d]) {p : d → ℝ} (hp : IsProb p) :
    (MState.pure (pair U V p hp)).traceRight = mixture U p hp := by
  apply MState.ext_m
  rw [(marginal_products _).1, ← amplitudes_product U V hp]
  rfl

/-- Discard the first system to obtain the specified mixture on the second. -/
theorem pair_traceLeft (U V : 𝐔[d]) {p : d → ℝ} (hp : IsProb p) :
    (MState.pure (pair U V p hp)).traceLeft = mixture V p hp := by
  apply MState.ext_m
  rw [(marginal_products _).2, ← amplitudes_product V U hp, ← transpose_amplitudes,
    Matrix.transpose_mul, Matrix.conjTranspose_transpose_eq_transpose_conjTranspose]
  rfl

variable [Nonempty d]

/-- A pure state of two copies at common thermal energy θ = k_B T.
Its choice of vector depends on the choice of energy eigenbasis. -/
def thermofield (H : HermitianMat d ℂ) (θ : ℝ) : Ket (d × d) :=
  pair H.H.eigenvectorUnitary H.H.eigenvectorUnitary (gibbs (costs H θ))
    (isProb_gibbs (hasSum_fintype _).summable)

/-- Both partial traces of the thermofield double equal the Gibbs state.
The equality holds for the entire density operator. -/
theorem thermal_marginals (H : HermitianMat d ℂ) (θ : ℝ) :
    (MState.pure (thermofield H θ)).traceRight = gibbsState H θ ∧
    (MState.pure (thermofield H θ)).traceLeft = gibbsState H θ :=
  ⟨pair_traceRight _ _ _, pair_traceLeft _ _ _⟩

/-- Every nontrivial finite system has an entangled thermofield double
at finite positive thermal energy. Full rank rules out a pure marginal. -/
theorem thermofield_entangled [Nontrivial d] (H : HermitianMat d ℂ) (θ : ℝ) :
    (thermofield H θ).IsEntangled := by
  rintro ⟨ψ, φ, h⟩
  have e := (thermal_marginals H θ).1
  rw [h, MState.pure_prod_pure, MState.traceRight_prod_eq] at e
  have hr := (MState.pure_iff_rank_eq_one _).mp ⟨ψ, e.symm⟩
  have hfull : IsUnit (gibbsState H θ).m := (gibbsState_full_rank H θ).isUnit
  rw [Matrix.rank_of_isUnit _ hfull] at hr
  exact (Fintype.one_lt_card (α := d)).ne hr.symm

/-- A pure joint state with thermal marginals has mutual information
equal to twice the thermodynamic entropy in units of k_B. -/
theorem thermofield_information (H : HermitianMat d ℂ) (θ : ℝ) :
    qMutualInfo (MState.pure (thermofield H θ)) = 2 * Sᵥₙ (gibbsState H θ) := by
  obtain ⟨h, h'⟩ := thermal_marginals H θ
  rw [qMutualInfo, h, h', Sᵥₙ_of_pure_zero]
  ring

end
end PhyslibStatisticalMechanics.Quantum
