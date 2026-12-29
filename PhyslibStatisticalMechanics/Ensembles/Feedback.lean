/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Ensembles.Response

/-!
# How much work can a record buy?

## Overview

A finite system starts with Gibbs weights for the reduced energies `X = β E`.
A measurement leaves the state alone. Conditional on the complete record `r`,
the initial law is `q r` and the controller permutes the states. Even several
successive permutations amount to one permutation on each complete branch.

Work is positive out, in units of k_B T. The record's information in nats
bounds the mean work. The difference is the average excess free energy of
the final conditional laws. Copying a reading adds no information, even if
the controller waits for that copy before extracting work.

## Key results

* `work_le_information` applies Gibbs' inequality to each final conditional law.
* `information_chain` splits a two-part record into first and conditional gains.
* `no_gain` handles a reading that leaves the posterior unchanged.

No heat bath acts during the protocol. Erasing the record and the energy cost
of a physical measurement are outside the model.
-/

namespace PhyslibStatisticalMechanics.Feedback

open FiniteGibbs Real
noncomputable section

variable {S R T : Type*} [Fintype S] [Fintype R] [Fintype T]

/-- Entropy lost on learning a record with probabilities `w` and posteriors `q`. -/
def information (p : S → ℝ) (w : R → ℝ) (q : R → S → ℝ) : ℝ :=
  entropy p - mean w (fun r => entropy (q r))

/-- A redundant observation, including a copy conditional on the original, adds zero. -/
theorem no_gain (p : S → ℝ) {w : R → ℝ} (hw : IsProb w) :
    information p w (fun _ => p) = 0 := by
  have h : ∑ r, w r = 1 := by simpa [tsum_fintype] using hw.hasSum.tsum_eq
  rw [information, mean, ← Finset.sum_mul, h, one_mul, sub_self]

/-- Chain rule. The first posterior entropy cancels between the two gains.
The weights of the second observation are conditional on the first. -/
theorem information_chain (p : S → ℝ) (w : R → ℝ) (q : R → S → ℝ)
    (v : R → T → ℝ) (u : R → T → S → ℝ) :
    information p (fun a : R × T => w a.1 * v a.1 a.2) (fun a => u a.1 a.2) =
      information p w q + mean w (fun r => information (q r) (v r) (u r)) := by
  unfold information mean
  rw [Fintype.sum_prod_type]
  simp_rw [mul_sub, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_sub_distrib]
  ring

/-- Excess over Gibbs free energy in thermal units. -/
def excess (X p : S → ℝ) : ℝ := mean p X + log (partitionSum X) - entropy p

/-- `σ` maps a final state back to its initial state. -/
theorem entropy_perm (p : S → ℝ) (σ : Equiv.Perm S) :
    entropy (p ∘ σ) = entropy p := by
  simp only [entropy, tsum_fintype]
  exact σ.sum_comp (fun s => negMulLog (p s))

/-- Average final energy subtracted from average starting energy. -/
def work (X : S → ℝ) (w : R → ℝ) (q : R → S → ℝ) (σ : R → Equiv.Perm S) : ℝ :=
  mean (gibbs X) X - mean w (fun r => mean (q r ∘ σ r) X)

variable [Nonempty S]

/-- Exact work balance, written with the excess on each branch.
Its algebra needs only normalised record weights. -/
theorem balance (X : S → ℝ) {w : R → ℝ} (hw : IsProb w)
    (q : R → S → ℝ) (σ : R → Equiv.Perm S) :
    work X w q σ + mean w (fun r => excess X (q r ∘ σ r)) =
      information (gibbs X) w q := by
  have h : ∑ r, w r = 1 := by simpa [tsum_fintype] using hw.hasSum.tsum_eq
  have hZ : Summable fun s => exp (-X s) := (hasSum_fintype _).summable
  rw [work, information, entropy_gibbs hZ (hasSum_fintype _).summable, tsum_fintype]
  unfold excess mean
  simp_rw [entropy_perm, mul_sub, mul_add]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, h]
  ring

/-- For a nondisturbing measurement the mixture of posteriors recovers the starting law.
It is enough to supply a single complete record, with any correlations between readings. -/
theorem work_le_information (X : S → ℝ) {w : R → ℝ} (hw : IsProb w)
    {q : R → S → ℝ} (hq : ∀ r, IsProb (q r))
    (hprior : ∀ s, ∑ r, w r * q r s = gibbs X s) (σ : R → Equiv.Perm S) :
    mean w (fun r => mean (q r) X - mean (q r ∘ σ r) X) ≤
      information (gibbs X) w q := by
  have hmean : mean w (fun r => mean (q r) X) = mean (gibbs X) X := by
    unfold mean
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hprior]
  rw [← balance X hw q σ, work, ← hmean]
  change (∑ r, w r * (mean (q r) X - mean (q r ∘ σ r) X)) ≤ _
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun r _ => mul_nonneg (hw.nonneg r) ?_)
  have hp : IsProb (q r ∘ σ r) := by
    refine ⟨fun s => (hq r).nonneg _, ?_⟩
    have hs : ∑ s, q r s = 1 := by simpa [tsum_fintype] using (hq r).hasSum.tsum_eq
    have e : ∑ s, (q r ∘ σ r) s = 1 := ((σ r).sum_comp (q r)).trans hs
    exact e ▸ hasSum_fintype (q r ∘ σ r)
  have hZ : Summable fun s => exp (-X s) := (hasSum_fintype _).summable
  apply sub_nonneg.mpr
  simpa only [tsum_fintype, mean] using
    entropy_le_mean_add_log hZ hp (hasSum_fintype _).summable

end
end PhyslibStatisticalMechanics.Feedback
