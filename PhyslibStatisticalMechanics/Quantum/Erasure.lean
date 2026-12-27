/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Quantum.Work
import PhyslibStatisticalMechanics.Quantum.Entropy
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Landauer's bound for a driven bit and a finite thermal bath

A diagonal memory with degenerate states starts uncorrelated with
a finite bath at positive temperature. The bath's energy eigenstates have
reduced energies X = E/(k_B T). A drive acts by any joint unitary U. The bath
Hamiltonian is unchanged at the endpoints and heat **to** the bath is its
increase of mean energy. The model has no side information or extra heat sink.

Use product-basis populations only. They determine the bath energy and the
memory readout probabilities even when the final state is coherent or
entangled. For an initially unbiased bit we also identify the excess heat by
introducing an auxiliary final spectrum which adds
−log r to the energy for a bit outcome of probability r. The two-measurement
work bound then incurs exactly the binary entropy correction. These auxiliary
energies do not represent a physical change of the bit Hamiltonian.

When the initial memory has full rank, every final readout has positive
probability. A complete reset is then only a limit. Any change away from
a uniform bit costs strictly more than the limiting bound.
-/

namespace PhyslibStatisticalMechanics.Quantum.Erasure

open Matrix Real

/-! ### Arbitrary initial bias, including a pure memory

Dephasing in the product basis after the unitary cannot decrease entropy.
Given the final memory marginal, apply the Gibbs inequality conditionally to
the bath. The atomwise form below also works on rows of zero probability.
-/

noncomputable section

/-- The product-basis readout of a unitarily driven diagonal state has at
least the initial entropy. -/
theorem entropy_after {S : Type*} [Fintype S] [DecidableEq S]
    (V : unitaryGroup S ℂ) {p : S → ℝ} (hp : IsProb p) :
    entropy p ≤ entropy ((TPM.transition V).step p) := by
  have eq : populations 1 (mixture V p hp) = (TPM.transition V).step p := by
    funext i
    simp [populations, mixture, MState.m, MState.uConj, -MState.mat_M]
    change ((V.val * diagonal (fun i => (p i : ℂ)) * star V.val) i i).re = _
    rw [TPM.diagonal_after, Complex.ofReal_re]
  have h := entropy_le_dephase 1 (mixture V p hp)
  rwa [dephase, entropy_mixture, entropy_mixture, eq] at h

/-- A full-support diagonal state has positive readout probabilities in
every rotated basis, since a unitary preserves the uniform distribution. -/
theorem positive_after {S : Type*} [Fintype S] [DecidableEq S]
    (U : unitaryGroup S ℂ) {p : S → ℝ} (hp : IsProb p) (full : ∀ i, 0 < p i) (j : S) :
    0 < (TPM.transition U).step p j := by
  have steady : (TPM.transition U).step (fun _ => 1) = fun _ => 1 := by
    funext k
    simp only [Transition.step, one_mul, TPM.incoming]
  exact (TPM.transition U).step_pos_of_stationary (fun _ => zero_lt_one) steady hp full j

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Memory marginal of an arbitrary distribution in the product basis. -/
def marginal (r : A × B → ℝ) (b : A) : ℝ := ∑ i, r (b,i)

/-- Total probability is preserved on summing out the bath. -/
theorem marginal_prob {r : A × B → ℝ} (hr : IsProb r) : IsProb (marginal r) where
  nonneg b := Finset.sum_nonneg fun i _ => hr.nonneg _
  hasSum := by
    have h : ∑ b, marginal r b = 1 := by
      simpa only [Fintype.sum_prod_type, marginal] using hr.sum_eq_one
    simpa only [h] using hasSum_fintype (marginal r)

/-- The Shannon entropy of a bit depends only on the chance of reading true. -/
theorem entropy_bit {m : Bool → ℝ} (h : IsProb m) :
    entropy m = binEntropy (m true) := by
  have e := h.sum_eq_one
  rw [Fintype.sum_bool] at e
  rw [entropy, tsum_fintype, Fintype.sum_bool, binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    show 1 - m true = m false by linarith]

/-- A diagonal memory with arbitrary prior law, independent of a Gibbs bath. -/
def productLaw (X : B → ℝ) (m : A → ℝ) (x : A × B) : ℝ :=
  m x.1 * gibbs X x.2

variable [Nonempty B] (X : B → ℝ)

/-- An initially uncorrelated memory and thermal bath form a probability law. -/
theorem product_prob {m : A → ℝ} (hm : IsProb m) : IsProb (productLaw X m) where
  nonneg x := mul_nonneg (hm.nonneg _) (gibbs_pos Summable.of_finite _).le
  hasSum := by
    have h : ∑ x, productLaw X m x = 1 := by
      simp only [Fintype.sum_prod_type, productLaw, ← Finset.mul_sum,
        (isProb_gibbs (X := X) Summable.of_finite).sum_eq_one, mul_one, hm.sum_eq_one]
    simpa only [h] using hasSum_fintype (productLaw X m)

private theorem entropy_product {m : A → ℝ} (hm : IsProb m) :
    entropy (productLaw X m) = entropy m +
      (∑ x, productLaw X m x * X x.2) + log (partitionSum X) := by
  have hg := isProb_gibbs (X := X) Summable.of_finite
  have he := entropy_gibbs (X := X) Summable.of_finite Summable.of_finite
  simp only [entropy, tsum_fintype, Fintype.sum_prod_type, productLaw, negMulLog_mul,
    Finset.sum_add_distrib, mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum,
    hm.sum_eq_one, hg.sum_eq_one, one_mul] at he ⊢
  linarith

private theorem atom_upper (i : B) (m y : ℝ) (hy : 0 ≤ y) (hmy : y ≤ m) :
    negMulLog y ≤ -(y*log m) + y*X i + y*log (partitionSum X) + (m*gibbs X i - y) := by
  rcases (hy.trans hmy).eq_or_lt with hz | hm
  · have h0 : y = 0 := by linarith
    simp [h0, ← hz]
  · let v := y/m
    have v0 : 0 ≤ v := div_nonneg hy hm.le
    have e : y = m*v := by unfold v; field_simp
    have h := mul_le_mul_of_nonneg_left
      (negMulLog_le (X := X) Summable.of_finite v0 i) hm.le
    rw [e, negMulLog_mul]
    simp only [negMulLog] at h ⊢
    linarith

private theorem entropy_upper {r : A × B → ℝ} (hr : IsProb r) :
    entropy r ≤ entropy (marginal r) +
      (∑ x, r x * X x.2) + log (partitionSum X) := by
  have hm := marginal_prob hr
  have hrow (x : A × B) : r x ≤ marginal r x.1 := by
    exact Finset.single_le_sum (f := fun i => r (x.1,i))
      (fun i _ => hr.nonneg _) (Finset.mem_univ x.2)
  have e : ∑ x, -(r x * log (marginal r x.1)) = entropy (marginal r) := by
    rw [entropy, tsum_fintype, Fintype.sum_prod_type]
    simp only [Finset.sum_neg_distrib, ← Finset.sum_mul, negMulLog, neg_mul, marginal]
  have prod : ∑ x : A × B, marginal r x.1 * gibbs X x.2 = 1 := (product_prob X hm).sum_eq_one
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    atom_upper X x.2 (marginal r x.1) (r x) (hr.nonneg x) (hrow x)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, e, prod,
    hr.sum_eq_one, ← Finset.sum_mul, one_mul, sub_self, add_zero] at h
  simpa only [entropy, tsum_fintype] using h

/-- The signed loss of Shannon entropy of a finite memory is a lower bound
on heat delivered to the bath in units of k_B T. The memory starts diagonal,
independent of the Gibbs bath. The final entropy is for a readout in the
memory basis, even if the drive has generated coherences. -/
theorem landauer_entropy [DecidableEq A] [DecidableEq B] (U : unitaryGroup (A × B) ℂ)
    {m : A → ℝ} (hm : IsProb m) :
    let start := productLaw X m
    let finish := (TPM.transition U).step start
    entropy m - entropy (marginal finish) ≤
      (∑ x, finish x * X x.2) - ∑ x, start x * X x.2 := by
  have h := (entropy_after U (product_prob X hm)).trans
    (entropy_upper X ((TPM.transition U).isProb_step (product_prob X hm)))
  rw [entropy_product X hm] at h
  dsimp only
  linarith

/-- Every memory outcome remains possible for a full-support prior and
finite, positive-temperature Gibbs bath. -/
theorem marginal_pos [DecidableEq A] [DecidableEq B] (U : unitaryGroup (A × B) ℂ)
    {m : A → ℝ} (hm : IsProb m) (full : ∀ a, 0 < m a) (a : A) :
    0 < marginal ((TPM.transition U).step (productLaw X m)) a := by
  have hp := positive_after U
    (product_prob X hm) (fun x => mul_pos (full x.1) (gibbs_pos Summable.of_finite x.2))
  exact Finset.sum_pos (fun i _ => hp (a,i)) Finset.univ_nonempty

/-- The change in binary entropy bounds heat to the bath, also at prior
probabilities zero and one. The error probability is that of reading true
for a reset towards false. -/
theorem landauer_biased [DecidableEq B] (U : unitaryGroup (Bool × B) ℂ)
    {m : Bool → ℝ} (hm : IsProb m) :
    let start := productLaw X m
    let finish := (TPM.transition U).step start
    binEntropy (m true) - binEntropy (marginal finish true) ≤
      (∑ x, finish x * X x.2) - ∑ x, start x * X x.2 := by
  have h := landauer_entropy X U hm
  dsimp only at h ⊢
  rwa [entropy_bit hm,
    entropy_bit (marginal_prob ((TPM.transition U).isProb_step (product_prob X hm)))] at h

/-- Landauer's bound in the energy unit of the fixed bath levels E.
The scale θ = k_B T is positive. An increase in bit entropy permits
negative heat into the bath. -/
theorem landauer_heat [DecidableEq B] (U : unitaryGroup (Bool × B) ℂ)
    (E : B → ℝ) {θ : ℝ} (hθ : 0 < θ) {m : Bool → ℝ} (hm : IsProb m) :
    let start := productLaw (fun i => E i / θ) m
    let finish := (TPM.transition U).step start
    θ * (binEntropy (m true) - binEntropy (marginal finish true)) ≤
      (∑ x, finish x * E x.2) - ∑ x, start x * E x.2 := by
  have h := mul_le_mul_of_nonneg_left (landauer_biased (fun i => E i / θ) U hm) hθ.le
  have scale (r : Bool × B → ℝ) :
      θ * (∑ x, r x * (E x.2 / θ)) = ∑ x, r x * E x.2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    field_simp
  dsimp only at h ⊢
  rwa [mul_sub θ (∑ _, _), scale, scale] at h

end

/-! ### Strict excess for an initially unbiased bit -/

noncomputable section

variable {B : Type*} [Fintype B]

/-- Joint reduced energies of a degenerate bit and a bath. -/
def levels (X : B → ℝ) (x : Bool × B) : ℝ := X x.2

/-- The memory contributes a factor of two to the partition sum. -/
theorem partition (X : B → ℝ) : partitionSum (levels X) = 2 * partitionSum X := by
  simp only [partitionSum, tsum_fintype, Fintype.sum_prod_type, levels, Fintype.sum_bool]
  ring

/-- The input is a uniform bit independent of the Gibbs bath. -/
theorem initial (X : B → ℝ) (b : Bool) (i : B) :
    gibbs (levels X) (b,i) = (1/2) * gibbs X i := by
  rw [gibbs, partition, levels, gibbs]
  ring

variable [DecidableEq B] (U : unitaryGroup (Bool × B) ℂ) (X : B → ℝ)

/-- Readout distribution of the bit and the bath in the product basis. -/
def output : Bool × B → ℝ := (TPM.transition U).step (gibbs (levels X))

/-- The readout probabilities are diagonal entries of the evolved density matrix. -/
theorem output_diagonal (j : Bool × B) :
    (U.val * diagonal (fun i => (gibbs (levels X) i : ℂ)) * star U.val) j j =
      (output U X j : ℂ) :=
  TPM.diagonal_after U _ j

/-- Memory readout probabilities. For a reset towards false the error is
the probability of true. -/
def bit (b : Bool) : ℝ := ∑ i, output U X (b,i)

/-- Heat into the bath in units of k_B T. -/
def heat : ℝ :=
  (∑ x, output U X x * X x.2) - ∑ x, gibbs (levels X) x * X x.2

variable [Nonempty B]

/-- The joint readout has total probability one. -/
theorem output_prob : IsProb (output U X) :=
  (TPM.transition U).isProb_step (isProb_gibbs Summable.of_finite)

/-- The bit marginal is a probability distribution. -/
theorem bit_prob : IsProb (bit U X) :=
  marginal_prob (output_prob U X)

/-- Every joint readout remains possible, since the transition preserves
uniform weights and the initial Gibbs weights are positive. -/
theorem output_pos (j : Bool × B) : 0 < output U X j :=
  positive_after U (isProb_gibbs Summable.of_finite) (gibbs_pos Summable.of_finite) j

/-- No unitary can reset a maximally mixed memory exactly with a finite
positive-temperature Gibbs bath. -/
theorem bit_pos (b : Bool) : 0 < bit U X b :=
  Finset.sum_pos (fun i _ => output_pos U X (b,i)) Finset.univ_nonempty

/-- Auxiliary output energies encoding the measured distribution of the bit. -/
def trial (b : Bool × B) : ℝ := X b.2 - log (bit U X b.1)

private theorem trial_weight (b : Bool) (i : B) :
    exp (-trial U X (b,i)) = bit U X b * exp (-X i) := by
  rw [trial, neg_sub, sub_eq_add_neg, exp_add, exp_log (bit_pos U X b)]

private theorem trial_partition : partitionSum (trial U X) = partitionSum X := by
  rw [partitionSum, tsum_fintype, Fintype.sum_prod_type]
  simp_rw [trial_weight, ← Finset.mul_sum]
  rw [← Finset.sum_mul, (bit_prob U X).sum_eq_one, one_mul, partitionSum, tsum_fintype]

private theorem trial_gap : TPM.deltaF (levels X) (trial U X) = log 2 := by
  rw [TPM.deltaF, trial_partition, partition, log_mul (by norm_num)
    (partitionSum_pos (X := X) Summable.of_finite).ne', add_sub_cancel_right]

private theorem trial_mean :
    ∑ ij, TPM.forward U (levels X) ij * TPM.work (levels X) (trial U X) ij =
      heat U X + binEntropy (bit U X true) := by
  have norm := (bit_prob U X).sum_eq_one
  rw [Fintype.sum_bool] at norm
  have aux : ∑ j, output U X j * log (bit U X j.1) = -binEntropy (bit U X true) := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.sum_mul]
    change ∑ b, bit U X b * log (bit U X b) = _
    rw [Fintype.sum_bool, binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      show 1 - bit U X true = bit U X false by linarith, negMulLog, negMulLog]
    ring
  rw [TPM.expected_work]
  change (∑ j, output U X j * trial U X j) - (∑ i, gibbs (levels X) i * X i.2) = _
  simp only [trial, mul_sub, Finset.sum_sub_distrib, aux, heat]
  ring

/-- The heat above the imperfect-reset bound equals a path relative entropy
for the auxiliary energy levels. -/
theorem excess_heat :
    heat U X - (log 2 - binEntropy (bit U X true)) =
      meanProduction (TPM.forward U (levels X)) (TPM.backward U (trial U X)) := by
  rw [TPM.dissipation, trial_mean, trial_gap]
  ring

/-- Landauer's bound with the binary entropy of the reset error. -/
theorem landauer :
    log 2 - binEntropy (bit U X true) ≤ heat U X := by
  rw [← sub_nonneg, excess_heat]
  exact meanProduction_nonneg (TPM.forward_prob U _) (TPM.backward_prob U _)
    (TPM.support U _ _)

private theorem no_heat_of_eq (h : heat U X = log 2 - binEntropy (bit U X true)) :
    heat U X = 0 := by
  have d := (excess_heat U X).symm.trans (sub_eq_zero.mpr h)
  have paths := (meanProduction_eq_zero_iff (TPM.forward_prob U (levels X))
    (TPM.backward_prob U (trial U X)) (TPM.support U _ _)).mp d
  have reset (b : Bool) (i : B) : output U X (b,i) = bit U X b * gibbs X i := by
    unfold output
    rw [← TPM.forward_marginal, paths, TPM.backward_marginal, gibbs, trial_partition,
      trial_weight, gibbs, mul_div_assoc]
  unfold heat
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [reset, initial, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul,
    (bit_prob U X).sum_eq_one, Fintype.sum_bool]
  ring

/-- Strict finite-bath excess whenever the readout differs from an unbiased bit.
Equality would restore the original Gibbs bath populations, costing no heat. -/
theorem landauer_strict (changed : bit U X true ≠ 1/2) :
    log 2 - binEntropy (bit U X true) < heat U X := by
  refine (landauer U X).lt_of_ne fun h => ?_
  have gap : 0 < log 2 - binEntropy (bit U X true) :=
    sub_pos.mpr (binEntropy_lt_log_two.mpr (by simpa using changed))
  exact gap.ne ((h.trans (no_heat_of_eq U X h.symm)).symm)

/-! ### A finite eraser: swap the bit with a thermal qubit -/

/-- The joint SWAP exchanges the logical and thermal bits. -/
def swap : unitaryGroup (Bool × Bool) ℂ := by
  let A : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
    Matrix.of fun x y => if x.swap = y then 1 else 0
  refine ⟨A, Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  apply Matrix.ext
  intro i j
  simp [A, Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply]

/-- Exact readout and heat for a SWAP with a thermal qubit. The bath
acquires the initial bit populations, even when the memory is pure. -/
theorem swap_transfer (E : Bool → ℝ) {m : Bool → ℝ} (hm : IsProb m) :
    let start := productLaw E m
    let finish := (TPM.transition swap).step start
    marginal finish = gibbs E ∧
    (∑ x, finish x * E x.2) - (∑ x, start x * E x.2) =
      ∑ i, (m i - gibbs E i) * E i := by
  intro start finish
  have pair (b i : Bool) : finish (b,i) = m i * gibbs E b := by
    unfold finish Transition.step
    simp [swap, TPM.transition, apply_ite Complex.normSq, start, productLaw]
  constructor
  · funext b
    simp only [marginal, pair, ← Finset.sum_mul, hm.sum_eq_one, one_mul]
  · have he := (isProb_gibbs (X := E) Summable.of_finite).sum_eq_one
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [pair, start, productLaw, sub_mul, Finset.sum_sub_distrib, mul_assoc,
      ← Finset.mul_sum, ← Finset.sum_mul, hm.sum_eq_one, he, one_mul]

/-- A one-qubit bath gives the reset error directly from its initial Gibbs
excitation probability. -/
theorem swap_readout (E : Bool → ℝ) (b : Bool) :
    bit swap E b = gibbs E b := by
  have pair (i : Bool) : output swap E (b,i) = (1/2) * gibbs E b := by
    unfold output Transition.step
    simp [swap, TPM.transition, apply_ite Complex.normSq, initial]
  simp_rw [bit, pair]
  rw [Fintype.sum_bool]
  ring

end

end PhyslibStatisticalMechanics.Quantum.Erasure
