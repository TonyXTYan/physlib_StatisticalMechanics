/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Quantum.Gibbs
import PhyslibStatisticalMechanics.Ensembles.QuantumModes

/-!
# The finite Kubo–Martin–Schwinger condition

Take ℏ = 1, β = 1/(k_B T) and a complete energy eigenbasis. Repeated
energies are allowed. For arbitrary complex matrices A and B the Gibbs
correlation F(z) = ⟨A τ_z(B)⟩ is entire. On the closed strip 0 ≤ Im z ≤ β
it is bounded, and its upper edge gives the reversed product ⟨τ_t(B) A⟩.
Here τ_t(B) = exp(iHt) B exp(−iHt).

Conversely even the boundary identity at t = 0 for **all** matrices
determines the trace-one state. The proof works inside the full finite
matrix algebra. It makes no assumption about the thermodynamic limit.
The algebraic identities also apply to β = 0 (the tracial state) and
negative β. The closed strip statement uses β ≥ 0.
-/

namespace PhyslibStatisticalMechanics.Quantum.KMS

open Matrix Complex
noncomputable section

variable {d : Type*}

/-- Phase of a transition of energy ω at complex time z. -/
def phase (ω : ℝ) (z : ℂ) : ℂ := exp (I * z * ω)

/-- The transition phase is multiplicative under addition of complex times. -/
theorem phase_add (ω : ℝ) (z w : ℂ) : phase ω (z + w) = phase ω z * phase ω w := by
  rw [phase, phase, phase, ← exp_add]
  congr 1
  ring

/-- Moving vertically in complex time changes the modulus by a Boltzmann factor. -/
theorem phase_imag (ω β : ℝ) : phase ω (I * β) = (Real.exp (-β * ω) : ℂ) := by
  rw [phase, ofReal_exp, ← mul_assoc, I_mul_I, ofReal_mul, ofReal_neg, neg_one_mul]

/-- The size of a transition phase depends only on the imaginary time shift. -/
theorem norm_phase (ω : ℝ) (z : ℂ) : ‖phase ω z‖ = Real.exp (-z.im * ω) := by
  simp [phase, norm_exp, mul_re, mul_im]

/-- Oscillatory and decaying factors, separated for direct evaluation. -/
theorem phase_parts (ω t τ : ℝ) :
    phase ω (t + I * τ) =
      (Real.exp (-τ * ω) : ℂ) * (Real.cos (ω*t) + Real.sin (ω*t) * I) := by
  rw [phase_add, phase_imag, mul_comm, phase]
  rw [show I * (t : ℂ) * ω = ((ω*t : ℝ) : ℂ) * I by push_cast; ring, exp_ofReal_mul_I]

/-- Heisenberg evolution in the energy eigenbasis. -/
def evolve (E : d → ℝ) (z : ℂ) (B : Matrix d d ℂ) : Matrix d d ℂ :=
  Matrix.of fun i j => phase (E i - E j) z * B i j

/-- At time zero the observable is unchanged. -/
theorem evolve_zero (E : d → ℝ) (B : Matrix d d ℂ) : evolve E 0 B = B := by
  ext i j
  simp [evolve, phase]

/-- Successive complex-time evolutions add their time arguments. -/
theorem evolve_add (E : d → ℝ) (z w : ℂ) (B : Matrix d d ℂ) :
    evolve E (z+w) B = evolve E z (evolve E w B) := by
  ext i j
  simp [evolve, phase_add, mul_assoc]

/-- At real times, Heisenberg evolution respects adjoints. -/
theorem evolve_adjoint (E : d → ℝ) (t : ℝ) (B : Matrix d d ℂ) :
    evolve E t Bᴴ = (evolve E t B)ᴴ := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.conjTranspose_apply, evolve, Matrix.of_apply, star_mul',
    phase, Complex.star_def, ← exp_conj, map_mul, conj_I, conj_ofReal]
  congr 2
  push_cast
  ring

variable [Fintype d]

/-- Complex time translation respects products, including for non-commuting operators. -/
theorem evolve_mul (E : d → ℝ) (z : ℂ) (A B : Matrix d d ℂ) :
    evolve E z (A * B) = evolve E z A * evolve E z B := by
  apply Matrix.ext
  intro i k
  simp only [evolve, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h : phase (E i - E k) z = phase (E i - E j) z * phase (E j - E k) z := by
    rw [phase, phase, phase, ← exp_add]
    congr 1
    push_cast
    ring
  rw [h]
  ring

/-- Probability of eigenvector i, with multiplicities counted separately. -/
def weight (E : d → ℝ) (β : ℝ) : d → ℝ := gibbs (fun i => β * E i)

omit [Fintype d] in
/-- Exact balance between any pair, valid also within a degenerate level. -/
theorem weight_shift (E : d → ℝ) (β : ℝ) (i j : d) :
    weight E β i * Real.exp (-β * (E j - E i)) = weight E β j := by
  unfold weight gibbs
  rw [div_mul_eq_mul_div, ← Real.exp_add]
  congr 2
  ring

/-- Each level in the finite basis has positive Gibbs weight. -/
theorem weight_pos (E : d → ℝ) (β : ℝ) (i : d) : 0 < weight E β i := by
  let : Nonempty d := ⟨i⟩
  exact gibbs_pos (hasSum_fintype _).summable i

/-- The Gibbs weights on a nonempty energy basis sum to one. -/
theorem sum_weight [Nonempty d] (E : d → ℝ) (β : ℝ) : ∑ i, weight E β i = 1 := by
  exact (hasSum_fintype _).unique (isProb_gibbs (hasSum_fintype _).summable).hasSum

variable [DecidableEq d]

/-- Gibbs density operator written in this basis. -/
def density (E : d → ℝ) (β : ℝ) : Matrix d d ℂ :=
  Matrix.diagonal fun i => (weight E β i : ℂ)

/-- Conjugating the spectral density by any unitary basis change gives the
normalised operator exponential used in the free energy theorem at β > 0.
At β = 0 both expressions reduce algebraically to the uniform mixture. -/
theorem gibbs_basis [Nonempty d] (E : d → ℝ) (β : ℝ) (U : 𝐔[d]) :
    (gibbsState ((HermitianMat.diagonal ℂ E).conj U.val) β⁻¹).M.mat =
      U.val * density E β * U.valᴴ := by
  rw [gibbsState_basis]
  have e : (fun i => E i / β⁻¹) = (fun i => β * E i) := by
    funext i
    rw [div_inv_eq_mul, mul_comm]
  simp only [mixture, e, density, weight]
  rfl

/-- For each pair of levels the evolution solves the Heisenberg equation
dB/dt = i[H,B]. The derivative also exists at every complex time. -/
theorem heisenberg (E : d → ℝ) (B : Matrix d d ℂ) (z : ℂ) (i j : d) :
    let H := Matrix.diagonal fun k => (E k : ℂ)
    let X := evolve E z B
    HasDerivAt (fun w => evolve E w B i j) (I * (H * X - X * H) i j) z := by
  dsimp only
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal]
  have h := (((((hasDerivAt_id' z).const_mul I).mul_const ((E i - E j : ℝ) : ℂ)).cexp).mul_const
    (B i j))
  simp only [evolve, Matrix.of_apply, phase]
  convert h using 1
  push_cast
  ring

/-- Imaginary translation interchanges the side on which the density acts. -/
theorem twist (E : d → ℝ) (β : ℝ) (B : Matrix d d ℂ) (z : ℂ) :
    evolve E (z + I * β) B * density E β = density E β * evolve E z B := by
  apply Matrix.ext
  intro i j
  rw [density, mul_diagonal, diagonal_mul]
  simp only [evolve, Matrix.of_apply, phase_add, phase_imag]
  have w := congrArg Complex.ofReal (weight_shift E β j i)
  rw [ofReal_mul] at w
  rw [← w]
  ring

/-- The unsymmetrised two-point function, with A held at time zero. -/
def correlation (E : d → ℝ) (β : ℝ) (A B : Matrix d d ℂ) (z : ℂ) : ℂ :=
  (density E β * (A * evolve E z B)).trace

/-- The finite spectral expansion keeps both signs of each energy difference. -/
theorem expansion (E : d → ℝ) (β : ℝ) (A B : Matrix d d ℂ) (z : ℂ) :
    correlation E β A B z =
      ∑ i, ∑ j, ((weight E β i : ℂ) * phase (E j - E i) z) * (A i j * B j i) := by
  simp only [correlation, density, Matrix.trace, diag_apply, diagonal_mul]
  simp only [Matrix.mul_apply, evolve, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The continuation exists on the whole complex plane for finite systems. -/
theorem entire (E : d → ℝ) (β : ℝ) (A B : Matrix d d ℂ) (z : ℂ) :
    AnalyticAt ℂ (correlation E β A B) z := by
  apply Differentiable.analyticAt
  simp_rw [funext (expansion E β A B), phase]
  fun_prop

omit [DecidableEq d] in
private theorem weight_bound (E : d → ℝ) (β : ℝ) (i j : d) (z : ℂ)
    (hz : z.im ∈ Set.Icc (0 : ℝ) β) :
    ‖(weight E β i : ℂ) * phase (E j - E i) z‖ ≤ 1 := by
  let : Nonempty d := ⟨i⟩
  have w : ∀ k, weight E β k ≤ 1 := (isProb_gibbs (hasSum_fintype _).summable).le_one
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (weight_pos E β i), norm_phase]
  rcases le_total (E i) (E j) with h | h
  · exact (mul_le_of_le_one_right (weight_pos E β i).le
      (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.1) (sub_nonneg.mpr h)))).trans (w i)
  · calc
      _ ≤ weight E β i * Real.exp (-β * (E j - E i)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_right (neg_le_neg hz.2) (sub_nonpos.mpr h)))
          (weight_pos E β i).le
      _ = _ := weight_shift E β i j
      _ ≤ _ := w j

/-- A bound independent of real time on the entire closed strip. -/
theorem strip_bound (E : d → ℝ) (β : ℝ) (A B : Matrix d d ℂ) (z : ℂ)
    (hz : z.im ∈ Set.Icc (0 : ℝ) β) :
    ‖correlation E β A B z‖ ≤ ∑ i, ∑ j, ‖A i j‖ * ‖B j i‖ := by
  rw [expansion]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [norm_mul, ← norm_mul (A i j)]
  exact mul_le_of_le_one_left (norm_nonneg _) (weight_bound E β i j z hz)

/-- **KMS boundary condition.** The identity holds for complex z. Taking
real z gives the boundary values on the two edges of the strip. -/
theorem boundary (E : d → ℝ) (β : ℝ) (A B : Matrix d d ℂ) (z : ℂ) :
    correlation E β A B (z + I * β) = (density E β * (evolve E z B * A)).trace := by
  rw [correlation, Matrix.trace_mul_cycle', ← Matrix.mul_assoc, twist, Matrix.mul_assoc]

/-- The t = 0 boundary identity, tested against every pair of matrices. -/
def IsKMS (E : d → ℝ) (β : ℝ) (ρ : Matrix d d ℂ) : Prop :=
  ∀ A B, (ρ * (A * evolve E (I * β) B)).trace = (ρ * (B * A)).trace

/-- The finite Gibbs matrix satisfies the boundary identity for all operator pairs. -/
theorem isKMS_density (E : d → ℝ) (β : ℝ) : IsKMS E β (density E β) := by
  intro A B
  simpa only [correlation, zero_add, evolve_zero] using boundary E β A B 0

private theorem entries {E : d → ℝ} {β : ℝ} {ρ : Matrix d d ℂ}
    (h : IsKMS E β ρ) (i j k : d) :
    (Real.exp (-β * (E i - E j)) : ℂ) * ρ j k = if j = k then ρ i i else 0 := by
  let B : Matrix d d ℂ := Matrix.single i j 1
  have hm : evolve E (I * β) B * ρ = ρ * B := by
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro A
    specialize h A B
    rwa [Matrix.trace_mul_cycle', ← Matrix.mul_assoc, ← Matrix.mul_assoc] at h
  have e := congrArg (fun X => X i k) hm
  simpa [evolve, B, Matrix.mul_apply, Matrix.single_apply, phase_imag, ite_and] using e

/-- **Uniqueness of the finite thermal state.** Together with trace one,
the boundary identity fixes every entry and forces positivity. -/
theorem isKMS_iff [Nonempty d] (E : d → ℝ) (β : ℝ) {ρ : Matrix d d ℂ} (tr : ρ.trace = 1) :
    IsKMS E β ρ ↔ ρ = density E β := by
  refine ⟨fun h => ?_, by rintro rfl; exact isKMS_density E β⟩
  apply Matrix.ext
  intro i k
  rw [density, Matrix.diagonal_apply]
  split
  next hki =>
    subst k
    have prop (j : d) : ρ i i * (weight E β j : ℂ) = ρ j j * (weight E β i : ℂ) := by
      have e := entries h j i i
      simp only [ite_true] at e
      rw [← e, ← weight_shift E β i j, ofReal_mul]
      ring
    have e := congrArg (fun f : d → ℂ => ∑ j, f j) (funext prop)
    simp only [← Finset.mul_sum, ← Finset.sum_mul, ← ofReal_sum, sum_weight, ofReal_one,
      mul_one] at e
    change ρ i i = ρ.trace * _ at e
    rwa [tr, one_mul] at e
  next hki =>
    simpa [hki] using entries h i i k

/-- A two-level system, with energy zero assigned to its ground state. -/
def twoLevels (ω : ℝ) : Fin 2 → ℝ := ![0, ω]

/-- The Gibbs probability for the excited level is the same logistic function
as the occupation probability of a single fermion orbital. -/
theorem excited (ω β : ℝ) : weight (twoLevels ω) β 1 = QuantumModes.fermi (β * ω) := by
  simp only [weight, gibbs, partitionSum, tsum_fintype, Fin.sum_univ_two, QuantumModes.fermi]
  simp [twoLevels, Real.exp_neg]
  have h := Real.exp_pos (β * ω)
  field_simp

/-- For levels 0 and ω the first probability is the complement of the Fermi factor. -/
theorem ground (ω β : ℝ) : weight (twoLevels ω) β 0 = 1 - QuantumModes.fermi (β * ω) := by
  have e := sum_weight (twoLevels ω) β
  rw [Fin.sum_univ_two, excited] at e
  exact eq_sub_of_add_eq e

/-- The Pauli X operator changes the energy eigenstate on either side of the gap. -/
def flip : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Both lines of the qubit two-point function, also at a vanishing gap. -/
theorem qubit (ω β : ℝ) (z : ℂ) :
    correlation (twoLevels ω) β flip flip z =
      ((1 - QuantumModes.fermi (β * ω) : ℝ) : ℂ) * phase ω z +
      (QuantumModes.fermi (β * ω) : ℂ) * phase (-ω) z := by
  rw [expansion]
  simp only [Fin.sum_univ_two, ground, excited]
  simp [twoLevels, flip]

end
end PhyslibStatisticalMechanics.Quantum.KMS
