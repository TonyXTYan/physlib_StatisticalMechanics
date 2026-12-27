/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Dynamics.Fluctuation
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Work from two projective energy measurements

Take a closed finite system and a unitary drive expressed between the initial
and final energy bases. Labels index individual eigenvectors, allowing repeated
energies. The initial Gibbs state is diagonal in the first basis. By the Born
rule an initial outcome i is followed by j with probability |Uⱼᵢ|². Unitarity
makes the transition doubly stochastic. The same transition describes the
diagonal of an evolved density matrix that was initially diagonal.

For two levels, a single probability parametrises every such transition.
A real unitary realises each probability in [0,1]. At a zero gap we resolve
a chosen orthonormal basis of the degenerate level. Work statistics sum
paths of equal work, so no basis resolution is required to report the work.

Use dimensionless energies X = βE₀, Y = βE₁ at the same positive inverse
temperature. Work is positive **on** the system. For the reversed experiment
start in the final Gibbs state and use the adjoint drive in the reversed bases.
The likelihood ratio is only taken on supported paths. The weighted identities
hold even for zero-probability transitions and give the work distribution,
Jarzynski equality and mean work bound. Whether a physical reversing protocol
implements these adjoint transition probabilities is a separate assumption.
-/

namespace PhyslibStatisticalMechanics.Quantum.TPM

open Matrix Real
open scoped ComplexConjugate

noncomputable section

variable {S : Type*} [Fintype S] [DecidableEq S] (U : unitaryGroup S ℂ)

/-- The Born weights in one input column of a unitary drive sum to one. -/
theorem column_sum (i : S) : ∑ j, Complex.normSq (U j i) = 1 := by
  have h : ((star U.val * U.val) i i) = 1 := by rw [U.property.1, one_apply_eq]
  rw [← Complex.ofReal_inj, Complex.ofReal_sum, Complex.ofReal_one]
  simpa only [Matrix.mul_apply, Matrix.star_apply, Complex.star_def,
    mul_comm (conj _), Complex.mul_conj] using h

/-- Conditional probabilities for the two measurements. The input is the
first argument of the transition, corresponding to a column of U. -/
def transition : Transition S where
  prob i j := Complex.normSq (U j i)
  row i := ⟨fun j => Complex.normSq_nonneg _, by
    simpa only [column_sum U i] using hasSum_fintype (fun j => Complex.normSq (U j i))⟩

/-- The adjoint drive transposes the conditional probabilities. -/
theorem adjoint (i j : S) :
    (transition (star U)).prob j i = (transition U).prob i j := by
  change Complex.normSq (star U.val i j) = _
  rw [Matrix.star_apply, Complex.star_def, Complex.normSq_conj]
  rfl

/-- Each row of U also has unit sum of squared moduli, including in the
presence of degeneracies and forbidden paths. -/
theorem incoming (j : S) : ∑ i, (transition U).prob i j = 1 := by
  simp_rw [← adjoint U]
  exact ((transition (star U)).row j).sum_eq_one

/-- Evolving a diagonal state and reading its diagonal gives exactly the
transition step. Coherences of the output need not vanish. -/
theorem diagonal_after (p : S → ℝ) (j : S) :
    (U.val * diagonal (fun i => (p i : ℂ)) * star U.val) j j =
      ((transition U).step p j : ℂ) := by
  rw [Matrix.mul_apply, Transition.step, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_diagonal, Matrix.star_apply, Complex.star_def, Complex.ofReal_mul]
  change U.val j i * (p i : ℂ) * conj (U.val j i) =
    (p i : ℂ) * (Complex.normSq (U.val j i) : ℂ)
  rw [← Complex.mul_conj]
  ring

variable (X Y : S → ℝ)

/-- Joint forward law, indexed by the input and output eigenvectors. -/
def forward : S × S → ℝ := (transition U).jumpLaw (gibbs X)

/-- Joint reverse law in forward-path order. Input to the reverse drive
is the second index, drawn from the Gibbs state of the final levels. -/
def backward : S × S → ℝ := (transition (star U)).reverseLaw (gibbs Y)

/-- Reduced work βW on the forward trajectory. Reverse work is its negative. -/
def work (ij : S × S) : ℝ := Y ij.2 - X ij.1

/-- Reduced Helmholtz free energy difference β(F₁ − F₀). -/
def deltaF : ℝ := log (partitionSum X) - log (partitionSum Y)

variable [Nonempty S]

/-- Gibbs preparation and the first measurement give a normalised path law. -/
theorem forward_prob : IsProb (forward U X) :=
  (transition U).isProb_jumpLaw (isProb_gibbs Summable.of_finite)

/-- Reverse trajectories also have total probability one. -/
theorem backward_prob : IsProb (backward U Y) :=
  (transition (star U)).isProb_reverseLaw (isProb_gibbs Summable.of_finite)

/-- Both experiments have exactly the same support under reversal. -/
theorem support (ij : S × S) : forward U X ij = 0 ↔ backward U Y ij = 0 := by
  simp only [forward, backward, Transition.reverseLaw, Transition.jumpLaw,
    Function.comp_apply, Prod.fst_swap, Prod.snd_swap, adjoint, mul_eq_zero,
    (gibbs_pos (X := X) Summable.of_finite ij.1).ne',
    (gibbs_pos (X := Y) Summable.of_finite ij.2).ne', false_or]

/-- Crooks' path identity. Logarithms are taken only for supported paths. -/
theorem log_ratio (ij : S × S) (h : forward U X ij ≠ 0) :
    production (forward U X) (backward U Y) ij = work X Y ij - deltaF X Y := by
  have hprob : (transition U).prob ij.1 ij.2 ≠ 0 := right_ne_zero_of_mul h
  simp only [production, forward, backward, Transition.reverseLaw, Transition.jumpLaw,
    Function.comp_apply, Prod.fst_swap, Prod.snd_swap, adjoint, work, deltaF]
  rw [mul_div_mul_right _ _ hprob, log_div
    (gibbs_pos (X := X) Summable.of_finite ij.1).ne'
    (gibbs_pos (X := Y) Summable.of_finite ij.2).ne',
    log_gibbs Summable.of_finite, log_gibbs Summable.of_finite]
  ring

/-- Exponential weighting also handles pairs of forbidden trajectories. -/
theorem reweight (ij : S × S) :
    forward U X ij * exp (-(work X Y ij - deltaF X Y)) = backward U Y ij := by
  by_cases h : forward U X ij = 0
  · rw [h, zero_mul, (support U X Y ij).mp h]
  rw [← log_ratio U X Y ij h]
  exact weight_exp_neg_production (forward_prob U X) (backward_prob U Y) (support U X Y) ij

/-- Crooks' theorem for the work distribution. The sum on the right collects
all reverse paths with reduced reverse work −w, including degenerate levels. -/
theorem crooks (w : ℝ) :
    (∑ ij, if work X Y ij = w then forward U X ij else 0) =
      exp (w - deltaF X Y) * ∑ ij, if work X Y ij = w then backward U Y ij else 0 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij _
  split
  · rename_i h
    rw [← reweight U X Y ij, h, exp_neg]
    field_simp
  · rw [mul_zero]

/-- Jarzynski's equality for a unitary drive, with no assumption that initial
and final Hamiltonians commute. -/
theorem jarzynski :
    ∑ ij, forward U X ij * exp (-work X Y ij) = partitionSum Y / partitionSum X := by
  have r := (backward_prob U Y).sum_eq_one
  simp_rw [← reweight U X Y, neg_sub, exp_sub, div_eq_mul_inv, ← exp_neg] at r
  have f : exp (deltaF X Y) = partitionSum X / partitionSum Y := by
    rw [deltaF, exp_sub,
      exp_log (partitionSum_pos (X := X) Summable.of_finite),
      exp_log (partitionSum_pos (X := Y) Summable.of_finite)]
  simp_rw [f, ← mul_assoc, mul_comm _ (partitionSum X / partitionSum Y),
    mul_assoc (partitionSum X / partitionSum Y), ← Finset.mul_sum] at r
  have hx := (partitionSum_pos (X := X) Summable.of_finite).ne'
  have hy := (partitionSum_pos (X := Y) Summable.of_finite).ne'
  field_simp at r ⊢
  exact r

/-- Mean dissipation is the relative entropy of the two path laws even
when both assign zero probability to some paths. -/
theorem dissipation :
    meanProduction (forward U X) (backward U Y) =
      (∑ ij, forward U X ij * work X Y ij) - deltaF X Y := by
  have path (ij : S × S) :
      forward U X ij * production (forward U X) (backward U Y) ij =
        forward U X ij * (work X Y ij - deltaF X Y) := by
    by_cases h : forward U X ij = 0
    · simp [h]
    · rw [log_ratio U X Y ij h]
  unfold meanProduction
  simp_rw [path, mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, (forward_prob U X).sum_eq_one, one_mul]

/-- Non-negative mean dissipation. -/
theorem work_bound :
    deltaF X Y ≤ ∑ ij, forward U X ij * work X Y ij := by
  rw [← sub_nonneg, ← dissipation]
  exact meanProduction_nonneg (forward_prob U X) (backward_prob U Y) (support U X Y)

/-- Reversible mean work requires indistinguishable path laws. -/
theorem work_eq_iff :
    (∑ ij, forward U X ij * work X Y ij) = deltaF X Y ↔
      forward U X = backward U Y := by
  rw [← sub_eq_zero, ← dissipation]
  exact meanProduction_eq_zero_iff (forward_prob U X) (backward_prob U Y) (support U X Y)

omit [Nonempty S] in
/-- The final marginal of the forward experiment. -/
theorem forward_marginal (j : S) :
    ∑ i, forward U X (i,j) = (transition U).step (gibbs X) j := rfl

omit [Nonempty S] in
/-- The reverse experiment starts in equilibrium at the final levels. -/
theorem backward_marginal (j : S) :
    ∑ i, backward U Y (i,j) = gibbs Y j := by
  simp only [backward, Transition.reverseLaw, Transition.jumpLaw,
    Function.comp_apply, Prod.swap_prod_mk, ← Finset.mul_sum,
    ((transition (star U)).row j).sum_eq_one, mul_one]

omit [Nonempty S] in
/-- The work average uses the output diagonal, not the final reference state.
This also applies to auxiliary energy labels used for entropy bounds. -/
theorem expected_work :
    ∑ ij, forward U X ij * work X Y ij =
      (∑ j, (transition U).step (gibbs X) j * Y j) - ∑ i, gibbs X i * X i := by
  rw [Fintype.sum_prod_type]
  simp only [work, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, forward_marginal]
  · simp only [forward, Transition.jumpLaw, ← Finset.sum_mul, ← Finset.mul_sum,
      fun i => ((transition U).row i).sum_eq_one, mul_one]

omit [Nonempty S] in
/-- A fully degenerate initial spectrum gives the uniform law on final
eigenvectors for every drive. Summing any function of work, including an
indicator of a work value, removes all dependence on the resolved basis. -/
theorem degenerate_initial (a : ℝ) (φ : ℝ → ℝ) :
    ∑ ij, forward U (fun _ => a) ij * φ (work (fun _ => a) Y ij) =
      ∑ j, (1 / (Fintype.card S : ℝ)) * φ (Y j - a) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [forward, Transition.jumpLaw, work, gibbs, partitionSum, tsum_fintype,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum,
    incoming U j, mul_one]
  rw [mul_comm (Fintype.card S : ℝ), ← div_div, div_self (exp_pos _).ne']

omit [Nonempty S] in
/-- When all final levels have the same energy, only the initial Gibbs
probabilities enter the work distribution, for any drive. -/
theorem degenerate_final (b : ℝ) (φ : ℝ → ℝ) :
    ∑ ij, forward U X ij * φ (work X (fun _ => b) ij) =
      ∑ i, gibbs X i * φ (b - X i) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [forward, Transition.jumpLaw, work, ← Finset.sum_mul, ← Finset.mul_sum,
    ((transition U).row i).sum_eq_one, mul_one]

section Qubit

/-- A real unitary drive with tunable transition probability f. It reduces
to the Hadamard matrix at f = 1/2 and exchanges both levels at f = 1. -/
def flipDrive (f : ℝ) (hf : f ∈ Set.Icc (0 : ℝ) 1) : unitaryGroup (Fin 2) ℂ := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![√(1-f), √f; √f, -√(1-f)]
  have root {x : ℝ} (hx : 0 ≤ x) : (√x : ℂ) ^ 2 = x := by
    rw [← Complex.ofReal_pow, sq_sqrt hx]
  refine ⟨A, mem_unitaryGroup_iff.mpr ?_⟩
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;>
    simp [A] <;> ring_nf <;>
    simp [root hf.1, root (sub_nonneg.mpr hf.2)]

/-- The Born probability of changing levels is f throughout the closed
interval, including the two deterministic endpoints. -/
theorem flip_realised (f : ℝ) (hf : f ∈ Set.Icc (0 : ℝ) 1) :
    (transition (flipDrive f hf)).prob 0 1 = f := by
  change Complex.normSq (√f : ℂ) = f
  rw [Complex.normSq_ofReal, mul_self_sqrt hf.1]

variable (V : unitaryGroup (Fin 2) ℂ)

/-- Every two-level unitary, including one with complex phases, has a single
flip probability. The conditional law is symmetric by double stochasticity. -/
theorem two_level_transition :
    let K := transition V
    let f := K.prob 0 1
    f ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ i j, K.prob i j = if i = j then 1 - f else f := by
  let K := transition V
  have h₀ := (K.row 0).sum_eq_one
  have h₁ := (K.row 1).sum_eq_one
  have h₂ : ∑ i, K.prob i 0 = 1 := incoming V 0
  rw [Fin.sum_univ_two] at h₀ h₁ h₂
  refine ⟨⟨(K.row 0).nonneg 1, (K.row 0).le_one 1⟩, ?_⟩
  intro i j
  change K.prob i j = if i = j then 1 - K.prob 0 1 else K.prob 0 1
  fin_cases i <;> fin_cases j <;> norm_num <;> linarith

/-- The four forward probabilities in initial-major order for reduced levels
0 and x. At zero gap the labels resolve a chosen basis in the degenerate
eigenspace. A measurement of the energy alone sums over equal-energy labels. -/
theorem two_level_paths (x : ℝ) :
    let p := forward V ![0, x]
    let f := (transition V).prob 0 1
    let r := exp (-x)
    p (0,0) = (1-f)/(1+r) ∧ p (0,1) = f/(1+r) ∧
    p (1,0) = r*f/(1+r) ∧ p (1,1) = r*(1-f)/(1+r) := by
  have h := (two_level_transition V).2
  simp [forward, Transition.jumpLaw, gibbs, partitionSum, tsum_fintype,
    Fin.sum_univ_two, h 0 0, h 1 0, h 1 1, div_mul_eq_mul_div]
  exact ⟨(div_eq_inv_mul _ _).symm, (div_eq_inv_mul _ _).symm⟩

/-- In forward-path order the two reverse weights for changing level are
interchanged. The Gibbs preparation now uses the final gap y. -/
theorem two_level_reverse (y : ℝ) :
    let p := backward V ![0, y]
    let f := (transition V).prob 0 1
    let r := exp (-y)
    p (0,0) = (1-f)/(1+r) ∧ p (0,1) = r*f/(1+r) ∧
    p (1,0) = f/(1+r) ∧ p (1,1) = r*(1-f)/(1+r) := by
  have h := two_level_paths (star V) y
  have same : (transition (star V)).prob 0 1 = (transition V).prob 0 1 := by
    rw [adjoint]
    simpa using (two_level_transition V).2 1 0
  dsimp only at h
  rw [same] at h
  exact ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩

/-- The mean reduced work follows by weighting the four possible level
changes. Degenerate levels and forbidden transitions require no division
by a path probability. -/
theorem two_level_mean (x y : ℝ) :
    let X : Fin 2 → ℝ := ![0, x]
    let Y : Fin 2 → ℝ := ![0, y]
    let f := (transition V).prob 0 1
    let r := exp (-x)
    ∑ ij, forward V X ij * work X Y ij =
      (f*y - r*f*x + r*(1-f)*(y-x))/(1+r) := by
  obtain ⟨a,b,c,d⟩ := two_level_paths V x
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, work, a, b, c, d]
  ring

end Qubit

end

end PhyslibStatisticalMechanics.Quantum.TPM
