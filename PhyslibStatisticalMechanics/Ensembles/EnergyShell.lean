/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Ensembles.Response

/-!
# Fluctuations at fixed energy and at fixed temperature

## Overview

For a finite system use reduced energies `X = β E`. Conditional on an exact
energy shell the Boltzmann weight cancels. For example, in a finite ideal
Bose gas at fixed particle number, count each occupation vector once.
Choose the ground level occupation as observable to compare fluctuations.

A canonical variance contains fluctuations within shells and fluctuations
of the shell means. The former enter as a weighted average. An individual
shell need not have smaller variance than the full system.

## Key results

* `conditional_mean` gives the uniform counting rule on a nonempty shell.
* `variance_mixture` separates the two contributions for any finite mixture.
-/

namespace PhyslibStatisticalMechanics.EnergyShell

open FiniteGibbs Real

variable {S R : Type*} [Fintype S] [Fintype R]

/-- Any nonempty set of states of equal reduced energy carries the uniform
conditional law. The observable can itself be a square or an indicator. -/
theorem conditional_mean (X A : S → ℝ) (shell : Finset S) (hne : shell.Nonempty)
    (x : ℝ) (hx : ∀ s ∈ shell, X s = x) :
    (∑ s ∈ shell, gibbs X s * A s) / (∑ s ∈ shell, gibbs X s) =
      (∑ s ∈ shell, A s) / (shell.card : ℝ) := by
  obtain ⟨s₀, hs₀⟩ := hne
  let _ : Nonempty S := ⟨s₀⟩
  have hc : 0 < (shell.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨s₀, hs₀⟩
  have hp : 0 < gibbs X s₀ := gibbs_pos (hasSum_fintype _).summable s₀
  have he (s) (hs : s ∈ shell) : gibbs X s = gibbs X s₀ := by
    rw [gibbs, gibbs, hx s hs, hx s₀ hs₀]
  have hn : (∑ s ∈ shell, gibbs X s * A s) = gibbs X s₀ * ∑ s ∈ shell, A s := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s hs => by rw [he s hs]
  have hd : (∑ s ∈ shell, gibbs X s) = (shell.card : ℝ) * gibbs X s₀ := by
    calc
      _ = ∑ _s ∈ shell, gibbs X s₀ := Finset.sum_congr rfl he
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hn, hd]
  field_simp

/-- Average the conditional means with the probabilities of their shells. -/
theorem mean_mixture {p : S → ℝ} {w : R → ℝ} {q : R → S → ℝ}
    (hmix : ∀ s, ∑ r, w r * q r s = p s) (A : S → ℝ) :
    mean p A = mean w (fun r => mean (q r) A) := by
  unfold mean
  simp_rw [Finset.mul_sum, ← mul_assoc]
  symm
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hmix]

/-- Law of total variance. The identity is algebraic. For a probability
mixture, `w` gives the shell probabilities and each `q r` the law on that shell. -/
theorem variance_mixture {p : S → ℝ} {w : R → ℝ} {q : R → S → ℝ}
    (hmix : ∀ s, ∑ r, w r * q r s = p s) (A : S → ℝ) :
    variance p A = mean w (fun r => variance (q r) A) +
      variance w (fun r => mean (q r) A) := by
  unfold variance covariance
  rw [mean_mixture hmix (fun s => A s * A s), mean_mixture hmix A]
  unfold mean
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  ring

/-- Only the average within-shell variance is guaranteed to be no larger. -/
theorem within_le_total {p : S → ℝ} {w : R → ℝ} {q : R → S → ℝ}
    (hw : IsProb w) (hmix : ∀ s, ∑ r, w r * q r s = p s) (A : S → ℝ) :
    mean w (fun r => variance (q r) A) ≤ variance p A := by
  rw [variance_mixture hmix]
  exact le_add_of_nonneg_right (variance_nonneg hw _)

end PhyslibStatisticalMechanics.EnergyShell
