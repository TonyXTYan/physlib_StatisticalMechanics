/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Dynamics.Markov

/-!
# Entropy production and fluctuation relations on finite spaces

## Overview

Label trajectories by a finite set `S`. Let `p i` be the forward probability of trajectory
`i`, and `q i` the probability of its reverse in the backward experiment. On their common
support, the log likelihood ratio `σ = log (p / q)` is dimensionless entropy production.
The identification with heat and physical entropy requires a model of the reverse process.

The exponential average of `-σ` is one. Its mean production is non-negative and vanishes
exactly when both probability laws agree. With an involution pairing trajectories within
the same experiment, probabilities of opposite values of `σ` obey the detailed fluctuation
relation. We require identical supports, excluding both missing reverse partners and
reverse-only paths. Common null events are allowed.

For one jump of a Markov chain this gives a strict test of irreversibility in a
steady state. With reversible dynamics, the loss of relative entropy to equilibrium
is the mean production in the forward and reverse experiments. For an instantaneous
change of energies in a canonical system, the work obeys Jarzynski's equality and
exceeds the free energy change on average unless every state shifts by the same amount.
-/

namespace PhyslibStatisticalMechanics

open Real

variable {S : Type*} {p q : S → ℝ}

/-- Entropy production in units of Boltzmann's constant, a log likelihood ratio.
Only its values on the common support have physical significance. -/
noncomputable def production (p q : S → ℝ) (i : S) : ℝ := log (p i / q i)

/-- Exponential tilting by minus the entropy production recovers the reverse weight. -/
theorem weight_exp_neg_production (hp : IsProb p) (hq : IsProb q)
    (support : ∀ i, p i = 0 ↔ q i = 0) (i : S) :
    p i * exp (-production p q i) = q i := by
  rcases (hp.nonneg i).eq_or_lt with h | h
  · rw [← h, (support i).mp h.symm, zero_mul]
  have k : 0 < q i := (hq.nonneg i).lt_of_ne fun e => h.ne' ((support i).mpr e.symm)
  rw [production, exp_neg, exp_log (div_pos h k), inv_div]
  field_simp

variable [Fintype S]

/-- The integral fluctuation theorem for forward and reverse path probabilities
with the same support. -/
theorem integral_fluctuation (hp : IsProb p) (hq : IsProb q)
    (support : ∀ i, p i = 0 ↔ q i = 0) :
    ∑ i, p i * exp (-production p q i) = 1 := by
  simp_rw [weight_exp_neg_production hp hq support]
  exact hq.sum_eq_one

/-- The detailed fluctuation theorem. For an involution `rev` and `q i = p (rev i)`,
the probability of `σ = s` is `exp s` times the probability of `σ = -s`. -/
theorem detailed_fluctuation (hp : IsProb p) (rev : S ≃ S) (hrev : Function.Involutive rev)
    (support : ∀ i, p i = 0 ↔ p (rev i) = 0) (s : ℝ) :
    (∑ i, if production p (p ∘ rev) i = s then p i else 0) =
      exp s * ∑ i, if production p (p ∘ rev) i = -s then p i else 0 := by
  have hq : IsProb (p ∘ rev) := by
    constructor
    · exact fun i => hp.nonneg _
    · have h : ∑ i, (p ∘ rev) i = 1 := (rev.sum_comp p).trans hp.sum_eq_one
      simpa only [h] using hasSum_fintype (p ∘ rev)
  rw [← rev.sum_comp (fun i => if production p (p ∘ rev) i = -s then p i else 0),
      Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have neg : production p (p ∘ rev) (rev i) = -production p (p ∘ rev) i := by
    simp only [production, Function.comp_apply, hrev i, ← log_inv, inv_div]
  simp only [neg, neg_inj]
  split
  · rename_i h
    have w := weight_exp_neg_production hp hq support i
    rw [h, Function.comp_apply, exp_neg] at w
    rw [← w]
    have hs := (exp_pos s).ne'
    field_simp
  · rw [mul_zero]

/-- Mean dimensionless entropy production, the relative entropy of the forward
law with respect to the reversed law when their supports agree. -/
noncomputable def meanProduction (p q : S → ℝ) : ℝ := ∑ i, p i * production p q i

private theorem meanProduction_eq (hp : IsProb p) (hq : IsProb q) :
    meanProduction p q = ∑ i, (p i * production p q i + (q i - p i)) := by
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one,
    sub_self, add_zero]
  rfl

omit [Fintype S] in
private theorem production_bound (hp : IsProb p) (hq : IsProb q)
    (support : ∀ i, p i = 0 ↔ q i = 0) (i : S) :
    0 ≤ p i * production p q i + (q i - p i) := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-production p q i)) (hp.nonneg i)
  rw [weight_exp_neg_production hp hq support] at h
  linarith

/-- The second-law inequality for a pair of finite path laws with common support. -/
theorem meanProduction_nonneg (hp : IsProb p) (hq : IsProb q)
    (support : ∀ i, p i = 0 ↔ q i = 0) : 0 ≤ meanProduction p q := by
  rw [meanProduction_eq hp hq]
  exact Finset.sum_nonneg fun i _ => production_bound hp hq support i

/-- The entropy production vanishes on average exactly when the forward path law
is indistinguishable from the reversed law. -/
theorem meanProduction_eq_zero_iff (hp : IsProb p) (hq : IsProb q)
    (support : ∀ i, p i = 0 ↔ q i = 0) : meanProduction p q = 0 ↔ p = q := by
  constructor
  · intro h
    rw [meanProduction_eq hp hq,
      Finset.sum_eq_zero_iff_of_nonneg (fun i _ => production_bound hp hq support i)] at h
    funext i
    rcases (hp.nonneg i).eq_or_lt with hi | hi
    · exact hi.symm.trans ((support i).mp hi.symm).symm
    have w := weight_exp_neg_production hp hq support i
    by_cases hz : production p q i = 0
    · simpa [hz] using w
    have hlt := mul_lt_mul_of_pos_left (add_one_lt_exp (neg_ne_zero.mpr hz)) hi
    rw [w] at hlt
    linarith [h i (Finset.mem_univ _)]
  · rintro rfl
    unfold meanProduction
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : p i = 0
    · exact mul_eq_zero_of_left h _
    · rw [production, div_self h, log_one, mul_zero]

namespace Transition

variable (K : Transition S) {r : S → ℝ}

/-- Joint probability of the initial and final states during one step. -/
noncomputable def jumpLaw (p : S → ℝ) (ij : S × S) : ℝ :=
  p ij.1 * K.prob ij.1 ij.2

/-- Probability assigned to the reversed jump by the same dynamics started in `q`.
For a forward law starting in `p`, take `q = K.step p`. -/
noncomputable def reverseLaw (q : S → ℝ) : S × S → ℝ := K.jumpLaw q ∘ Prod.swap

/-- A normalised initial law gives a probability law on ordered jumps. -/
theorem isProb_jumpLaw (hp : IsProb p) : IsProb (K.jumpLaw p) where
  nonneg ij := mul_nonneg (hp.nonneg _) ((K.row _).nonneg _)
  hasSum := by
    have h : ∑ ij, K.jumpLaw p ij = 1 := by
      rw [Fintype.sum_prod_type]
      simp only [jumpLaw, ← Finset.mul_sum, fun i => (K.row i).sum_eq_one, mul_one]
      exact hp.sum_eq_one
    simpa only [h] using hasSum_fintype (K.jumpLaw p)

/-- Reversing the order of the jump preserves normalisation. -/
theorem isProb_reverseLaw (hq : IsProb q) : IsProb (K.reverseLaw q) where
  nonneg ij := (K.isProb_jumpLaw hq).nonneg (Prod.swap ij)
  hasSum := by
    have h : ∑ ij, K.reverseLaw q ij = 1 :=
      ((Equiv.prodComm S S).sum_comp _).trans (K.isProb_jumpLaw hq).sum_eq_one
    simpa only [h] using hasSum_fintype (K.reverseLaw q)

/-- At a steady state, mean production per step is strictly positive precisely
when detailed balance fails. The forward and reverse jumps must have common support.
Each ordered pair is counted once. -/
theorem production_pos_iff_not_detailedBalance (hp : IsProb p) (steady : K.step p = p)
    (support : ∀ ij, K.jumpLaw p ij = 0 ↔ K.reverseLaw p ij = 0) :
    0 < meanProduction (K.jumpLaw p) (K.reverseLaw (K.step p)) ↔ ¬ K.DetailedBalance p := by
  rw [steady]
  have h := K.isProb_jumpLaw hp
  have k := K.isProb_reverseLaw hp
  rw [lt_iff_le_and_ne, and_iff_right (meanProduction_nonneg h k support), ne_comm,
    Ne, meanProduction_eq_zero_iff h k support]
  exact not_congr ⟨fun he i j => congrFun he (i,j), fun hb => funext fun ij => hb _ _⟩

omit [Fintype S] in
/-- For a reversible reference law `r`, the production along a jump is the decrease
of log density relative to `r`. The weighted identity also holds on absent edges. -/
private theorem jump_production (hr : ∀ i, 0 < r i) (balance : K.DetailedBalance r)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (i j : S) :
    K.jumpLaw p (i,j) * production (K.jumpLaw p) (K.reverseLaw q) (i,j) =
      p i * K.prob i j * (production p r i - production q r j) := by
  simp only [production, jumpLaw, reverseLaw, Function.comp_apply, Prod.swap_prod_mk]
  by_cases h : K.prob i j = 0
  · simp [h]
  have k : K.prob j i ≠ 0 := by
    intro hh
    have eq := balance i j
    rw [hh, mul_zero] at eq
    exact mul_ne_zero (hr i).ne' h eq
  rw [← log_div (div_ne_zero (hp i).ne' (hr i).ne') (div_ne_zero (hq j).ne' (hr j).ne')]
  congr 2
  have hi := (hr i).ne'
  have hj := (hr j).ne'
  have hqj := (hq j).ne'
  field_simp
  simpa only [mul_assoc, mul_comm, mul_left_comm] using congrArg (fun a => p i * a) (balance i j)

/-- The loss of relative entropy in a reversible chain equals the mean production
in the one-step experiment, with the reverse initialised in the forward final law.
This identity holds for positive weights. With normalised `p` and `r`, the left side
is the drop in `D(p ∥ r)`. Rescaling `r` changes both relative entropies by the same
additive constant. -/
theorem relativeEntropy_drop (hr : ∀ i, 0 < r i) (balance : K.DetailedBalance r)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < K.step p i) :
    meanProduction p r - meanProduction (K.step p) r =
      meanProduction (K.jumpLaw p) (K.reverseLaw (K.step p)) := by
  unfold meanProduction
  rw [Fintype.sum_prod_type]
  simp_rw [K.jump_production hr balance hp hq, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul, ← Finset.mul_sum, (K.row i).sum_eq_one, mul_one]
  · rw [Finset.sum_comm (f := fun i j => p i * K.prob i j * production (K.step p) r j)]
    simp_rw [step, Finset.sum_mul]

/-- A positive stationary law ensures that every state has an incoming transition,
so a step preserves strict positivity of any initial probability distribution. -/
theorem step_pos_of_stationary (hr : ∀ i, 0 < r i) (fixed : K.step r = r)
    (hp : IsProb p) (hp' : ∀ i, 0 < p i) (j : S) : 0 < K.step p j := by
  apply ((K.isProb_step hp).nonneg j).lt_of_ne
  intro h
  have hz : ∑ i, p i * K.prob i j = 0 := h.symm
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (hp.nonneg i) ((K.row i).nonneg j))] at hz
  apply (hr j).ne'
  rw [← congrFun fixed j]
  exact Finset.sum_eq_zero fun i hi => mul_eq_zero_of_right _
    ((mul_eq_zero.mp (hz i hi)).resolve_left (hp' i).ne')

/-- A finite H-theorem. Relative entropy to positive reversible weights
does not increase after a step from a strictly positive initial law.
Edges may vanish, since detailed balance gives the same support in both directions.
The weights need not be normalised, since their overall scale cancels. -/
theorem relativeEntropy_step_le (hr' : ∀ i, 0 < r i) (balance : K.DetailedBalance r)
    (hp : IsProb p) (hp' : ∀ i, 0 < p i) :
    meanProduction (K.step p) r ≤ meanProduction p r := by
  have hq := K.step_pos_of_stationary hr' (K.stationary_of_detailedBalance balance) hp hp'
  apply sub_nonneg.mp
  rw [K.relativeEntropy_drop hr' balance hp' hq]
  apply meanProduction_nonneg (K.isProb_jumpLaw hp) (K.isProb_reverseLaw (K.isProb_step hp))
  rintro ⟨i,j⟩
  have h : r i * K.prob i j = 0 ↔ r j * K.prob j i = 0 := by rw [balance i j]
  simpa only [jumpLaw, reverseLaw, Function.comp_apply, Prod.swap_prod_mk, mul_eq_zero,
    (hp' i).ne', (hq j).ne', (hr' i).ne', (hr' j).ne', false_or] using h

end Transition

/-! ## A sudden change of energy levels

Use the same finite states before and after the change, at a fixed positive
inverse bath temperature `β`. Let `X = β E₀`, `Y = β E₁`. During the instantaneous
switch the state does not change, so `Y i - X i` is `β` times work done **on** the
system. The initial state is sampled from the canonical law for `X`.
-/

variable [Nonempty S]

/-- Jarzynski's equality for the sudden switch. The expectation of `exp (-β W)`
is the ratio of final to initial partition sums, i.e. `exp (-β ΔF)`. -/
theorem jarzynski_quench (X Y : S → ℝ) :
    ∑ i, gibbs X i * exp (-(Y i - X i)) = partitionSum Y / partitionSum X := by
  have h (i : S) : -X i + -(Y i - X i) = -Y i := by ring
  simp_rw [gibbs, div_mul_eq_mul_div, ← exp_add, h]
  apply (eq_div_iff (partitionSum_pos (X := X) (hasSum_fintype _).summable).ne').mpr
  rw [Finset.sum_mul]
  simp_rw [div_mul_cancel₀ _ (partitionSum_pos (X := X) (hasSum_fintype _).summable).ne']
  rw [partitionSum, tsum_fintype]

/-- The mean log likelihood ratio comparing the forward and reverse switches is
`β (⟨W⟩ - ΔF)`. The reverse experiment starts in equilibrium for the final levels.
The switch alone leaves the system's Shannon entropy unchanged. A thermodynamic
interpretation as total entropy production requires further physics, for example
complete relaxation to the bath after the switch. -/
theorem meanProduction_quench (X Y : S → ℝ) :
    meanProduction (gibbs X) (gibbs Y) =
      (∑ i, gibbs X i * (Y i - X i)) - (log (partitionSum X) - log (partitionSum Y)) := by
  have hx := (hasSum_fintype (fun i => exp (-X i))).summable
  have hy := (hasSum_fintype (fun i => exp (-Y i))).summable
  have h (i : S) : production (gibbs X) (gibbs Y) i =
      Y i - X i - (log (partitionSum X) - log (partitionSum Y)) := by
    rw [production, log_div (gibbs_pos hx i).ne' (gibbs_pos hy i).ne',
      log_gibbs hx, log_gibbs hy]
    ring
  unfold meanProduction
  simp_rw [h, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, ← Finset.sum_mul, (isProb_gibbs hx).sum_eq_one, one_mul, one_mul]

private theorem quench_support (X Y : S → ℝ) (i : S) : gibbs X i = 0 ↔ gibbs Y i = 0 := by
  simp only [(gibbs_pos (X := X) (hasSum_fintype _).summable i).ne',
    (gibbs_pos (X := Y) (hasSum_fintype _).summable i).ne']

/-- In units of `k_B T` the mean work put in is at least the change in
Helmholtz free energy. -/
theorem quench_work_ge (X Y : S → ℝ) :
    log (partitionSum X) - log (partitionSum Y) ≤ ∑ i, gibbs X i * (Y i - X i) := by
  rw [← sub_nonneg, ← meanProduction_quench]
  exact meanProduction_nonneg (isProb_gibbs (hasSum_fintype _).summable)
    (isProb_gibbs (hasSum_fintype _).summable) (quench_support X Y)

/-- Any two levels undergoing different energy shifts give strictly positive
dissipated work in the sudden switch. -/
theorem quench_work_gt (X Y : S → ℝ) (different : ∃ i j, Y i - X i ≠ Y j - X j) :
    log (partitionSum X) - log (partitionSum Y) < ∑ i, gibbs X i * (Y i - X i) := by
  have hx := (hasSum_fintype (fun i => exp (-X i))).summable
  have hy := (hasSum_fintype (fun i => exp (-Y i))).summable
  refine (quench_work_ge X Y).lt_of_ne fun h => ?_
  have h0 : meanProduction (gibbs X) (gibbs Y) = 0 := by
    rw [meanProduction_quench, h, sub_self]
  have eq := (meanProduction_eq_zero_iff (isProb_gibbs hx) (isProb_gibbs hy)
    (quench_support X Y)).mp h0
  have same (i : S) : Y i - X i = log (partitionSum X) - log (partitionSum Y) := by
    have hh := congrArg log (congrFun eq i)
    rw [log_gibbs hx, log_gibbs hy] at hh
    linarith
  obtain ⟨i,j,hij⟩ := different
  exact hij ((same i).trans (same j).symm)

end PhyslibStatisticalMechanics
