/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Gibbs weights have the largest entropy

## Overview

A system has finitely or infinitely many states `s`, and a quantity `X s`. Among all probability
distributions `q` with the same mean of `X`, the weights `e^{-X s}/Z` have the largest entropy
`-∑ q log q`, and no other distribution reaches it. With `X = (E - μN)/kT` these are the grand
canonical weights, and `X` has the same mean whenever `E` and `N` do.

Without a condition on the mean, `-∑ q log q ≤ ⟨X⟩_q + log Z` for every `q`. This is Gibbs' inequality,
and the maximum follows from it.

The set of states may be infinite. No assumption is made that the entropy of `q` is finite: this is
part of the result.

That a system is described by the distribution of largest entropy is a principle, and is not proved.

## Key results

* `gibbs`, `isProb_gibbs` : the weights `e^{-X}/Z`.
* `entropy_gibbs` : their entropy is `⟨X⟩ + log Z`.
* `summable_entropy` : any `q` with a finite mean of `X` has a finite entropy.
* `entropy_le_mean_add_log`, `eq_gibbs_of_mean_add_log_le` : it is at most `⟨X⟩_q + log Z`, with equality
  only for the Gibbs weights.
* `entropy_le_gibbs`, `eq_gibbs_of_entropy_ge` : if also `⟨X⟩_q ≤ ⟨X⟩`, it is at most that of the Gibbs
  weights, with equality only for them.
-/

namespace PhyslibStatisticalMechanics

open Real

variable {S : Type*}

/-- A probability distribution on the states `S`. -/
structure IsProb (q : S → ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ q s
  hasSum : HasSum q 1

theorem IsProb.le_one {q : S → ℝ} (h : IsProb q) (s : S) : q s ≤ 1 :=
  le_hasSum h.hasSum s fun t _ => h.nonneg t

/-- Entropy `-∑ q log q`, in units of `k_B`. -/
noncomputable def entropy (q : S → ℝ) : ℝ := ∑' s, negMulLog (q s)

/-- `Z = ∑ e^{-X}`. -/
noncomputable def partitionSum (X : S → ℝ) : ℝ := ∑' s, exp (-X s)

/-- The weights `e^{-X}/Z`. -/
noncomputable def gibbs (X : S → ℝ) (s : S) : ℝ := exp (-X s) / partitionSum X

variable {X : S → ℝ}

theorem partitionSum_pos [Nonempty S] (hZ : Summable fun s => exp (-X s)) : 0 < partitionSum X :=
  hZ.tsum_pos (fun _ => (exp_pos _).le) (Classical.arbitrary S) (exp_pos _)

theorem gibbs_pos [Nonempty S] (hZ : Summable fun s => exp (-X s)) (s : S) : 0 < gibbs X s :=
  div_pos (exp_pos _) (partitionSum_pos hZ)

theorem isProb_gibbs [Nonempty S] (hZ : Summable fun s => exp (-X s)) : IsProb (gibbs X) where
  nonneg s := (gibbs_pos hZ s).le
  hasSum := by
    have h := hZ.hasSum.div_const (partitionSum X)
    rwa [show ∑' s, exp (-X s) = partitionSum X from rfl, div_self (partitionSum_pos hZ).ne'] at h

theorem log_gibbs [Nonempty S] (hZ : Summable fun s => exp (-X s)) (s : S) :
    log (gibbs X s) = -X s - log (partitionSum X) := by
  rw [gibbs, log_div (exp_pos _).ne' (partitionSum_pos hZ).ne', log_exp]

/-- **Entropy of the Gibbs weights**: `⟨X⟩ + log Z`. -/
theorem hasSum_entropy_gibbs [Nonempty S] (hZ : Summable fun s => exp (-X s))
    (hX : Summable fun s => gibbs X s * X s) :
    HasSum (fun s => negMulLog (gibbs X s)) (∑' s, gibbs X s * X s + log (partitionSum X)) := by
  have h := hX.hasSum.add ((isProb_gibbs hZ).hasSum.mul_right (log (partitionSum X)))
  rw [one_mul] at h
  have e : (fun s => negMulLog (gibbs X s)) =
      fun s => gibbs X s * X s + gibbs X s * log (partitionSum X) := funext fun s => by
    rw [negMulLog, log_gibbs hZ]; ring
  rw [e]
  exact h

theorem entropy_gibbs [Nonempty S] (hZ : Summable fun s => exp (-X s))
    (hX : Summable fun s => gibbs X s * X s) :
    entropy (gibbs X) = ∑' s, gibbs X s * X s + log (partitionSum X) :=
  (hasSum_entropy_gibbs hZ hX).tsum_eq

/-- The step behind the maximum: `-q log q ≤ q (X + log Z) + (p - q)`, with `p` the Gibbs weight. -/
theorem negMulLog_le [Nonempty S] (hZ : Summable fun s => exp (-X s)) {q : ℝ} (hq : 0 ≤ q) (s : S) :
    negMulLog q ≤ q * X s + q * log (partitionSum X) + (gibbs X s - q) := by
  have hp := gibbs_pos hZ s
  rcases hq.eq_or_lt with rfl | hq
  · simp [hp.le]
  · have h := log_le_sub_one_of_pos (div_pos hp hq)
    rw [log_div hp.ne' hq.ne', log_gibbs hZ] at h
    have h1 := mul_le_mul_of_nonneg_left h hq.le
    have h2 : q * (gibbs X s / q - 1) = gibbs X s - q := by field_simp
    rw [negMulLog]
    linarith

/-- Equality in the last step only if `q = p`. -/
theorem eq_of_negMulLog_eq [Nonempty S] (hZ : Summable fun s => exp (-X s)) {q : ℝ} (hq : 0 ≤ q)
    (s : S) (h : negMulLog q = q * X s + q * log (partitionSum X) + (gibbs X s - q)) :
    q = gibbs X s := by
  have hp := gibbs_pos hZ s
  rcases hq.eq_or_lt with rfl | hq
  · simp only [negMulLog_zero, zero_mul, zero_add, sub_zero] at h
    exact h
  · by_contra hne
    have h1 := log_lt_sub_one_of_pos (div_pos hp hq) fun h2 =>
      hne ((div_eq_one_iff_eq hq.ne').1 h2).symm
    rw [log_div hp.ne' hq.ne', log_gibbs hZ] at h1
    have h2 := mul_lt_mul_of_pos_left h1 hq
    have h3 : q * (gibbs X s / q - 1) = gibbs X s - q := by field_simp
    rw [negMulLog] at h
    linarith

private theorem hasSum_bound [Nonempty S] (hZ : Summable fun s => exp (-X s)) {q : S → ℝ}
    (hq : IsProb q) (hqX : Summable fun s => q s * X s) :
    HasSum (fun s => q s * X s + q s * log (partitionSum X) + (gibbs X s - q s))
      (∑' s, q s * X s + log (partitionSum X)) := by
  have h := (hqX.hasSum.add (hq.hasSum.mul_right (log (partitionSum X)))).add
    ((isProb_gibbs hZ).hasSum.sub hq.hasSum)
  rwa [one_mul, sub_self, add_zero] at h

/-- A distribution with a finite mean of `X` has a finite entropy. -/
theorem summable_entropy [Nonempty S] (hZ : Summable fun s => exp (-X s)) {q : S → ℝ}
    (hq : IsProb q) (hqX : Summable fun s => q s * X s) :
    Summable fun s => negMulLog (q s) :=
  Summable.of_nonneg_of_le (fun s => negMulLog_nonneg (hq.nonneg s) (hq.le_one s))
    (fun s => negMulLog_le hZ (hq.nonneg s) s) (hasSum_bound hZ hq hqX).summable

/-- **Gibbs' inequality.** The entropy of any distribution is at most its mean of `X` plus `log Z`. -/
theorem entropy_le_mean_add_log [Nonempty S] (hZ : Summable fun s => exp (-X s)) {q : S → ℝ}
    (hq : IsProb q) (hqX : Summable fun s => q s * X s) :
    entropy q ≤ ∑' s, q s * X s + log (partitionSum X) :=
  hasSum_le (fun s => negMulLog_le hZ (hq.nonneg s) s)
    (summable_entropy hZ hq hqX).hasSum (hasSum_bound hZ hq hqX)

/-- **Equality in Gibbs' inequality** only for the Gibbs weights. -/
theorem eq_gibbs_of_mean_add_log_le [Nonempty S] (hZ : Summable fun s => exp (-X s)) {q : S → ℝ}
    (hq : IsProb q) (hqX : Summable fun s => q s * X s)
    (hS : ∑' s, q s * X s + log (partitionSum X) ≤ entropy q) : q = gibbs X := by
  have h1 := (hasSum_bound hZ hq hqX).sub (summable_entropy hZ hq hqX).hasSum
  have h2 : ∀ s, 0 ≤ (q s * X s + q s * log (partitionSum X) + (gibbs X s - q s)) -
      negMulLog (q s) := fun s => sub_nonneg.2 (negMulLog_le hZ (hq.nonneg s) s)
  have h3 : (∑' s, q s * X s + log (partitionSum X)) - ∑' s, negMulLog (q s) = 0 :=
    le_antisymm (sub_nonpos.2 hS) (h1.nonneg h2)
  rw [h3] at h1
  have h4 := (hasSum_zero_iff_of_nonneg h2).1 h1
  funext s
  refine eq_of_negMulLog_eq hZ (hq.nonneg s) s ?_
  have h5 := congrFun h4 s
  simp only [Pi.zero_apply] at h5
  linarith

/-- **Maximum entropy.** Any distribution whose mean of `X` is not larger than that of the Gibbs
weights has at most their entropy. -/
theorem entropy_le_gibbs [Nonempty S] (hZ : Summable fun s => exp (-X s))
    (hX : Summable fun s => gibbs X s * X s) {q : S → ℝ} (hq : IsProb q)
    (hqX : Summable fun s => q s * X s) (hm : ∑' s, q s * X s ≤ ∑' s, gibbs X s * X s) :
    entropy q ≤ entropy (gibbs X) := by
  rw [entropy_gibbs hZ hX]
  exact (entropy_le_mean_add_log hZ hq hqX).trans (by linarith)

/-- **The Gibbs weights are the only maximum.** -/
theorem eq_gibbs_of_entropy_ge [Nonempty S] (hZ : Summable fun s => exp (-X s))
    (hX : Summable fun s => gibbs X s * X s) {q : S → ℝ} (hq : IsProb q)
    (hqX : Summable fun s => q s * X s) (hm : ∑' s, q s * X s ≤ ∑' s, gibbs X s * X s)
    (hS : entropy (gibbs X) ≤ entropy q) : q = gibbs X := by
  refine eq_gibbs_of_mean_add_log_le hZ hq hqX (le_trans ?_ hS)
  rw [entropy_gibbs hZ hX]
  linarith

end PhyslibStatisticalMechanics
