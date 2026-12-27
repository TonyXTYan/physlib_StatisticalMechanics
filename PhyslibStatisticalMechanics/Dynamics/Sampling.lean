/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Ensembles.Response

/-!
# Fluctuations of a sample mean

A state here is a whole finite trajectory. The observable X i reads the measurement at
time i. Assuming second moments are stationary over the observed window, each lag k
occurs n−k times in each direction off the diagonal. This gives an exact finite-sample
variance, with no CLT or independence assumption. The covariances are population
quantities. Estimating them from one run is a separate statistical problem.
-/

namespace PhyslibStatisticalMechanics.Sampling
noncomputable section
open Finset FiniteGibbs

variable {S : Type*} [Fintype S]

/-- Arithmetic mean of the first n observations along a trajectory. -/
def average (X : ℕ → S → ℝ) (n : ℕ) (s : S) : ℝ :=
  (∑ i ∈ range n, X i s) / n

private theorem cov_sum (q : S → ℝ) (X : ℕ → S → ℝ) (n : ℕ) (Y : S → ℝ) :
    covariance q (fun s => ∑ i ∈ range n, X i s) Y =
      ∑ i ∈ range n, covariance q (X i) Y := by
  unfold covariance mean
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ, add_mul, mul_add, sum_add_distrib]
    rw [← ih]
    ring

private theorem variance_add (q A B : S → ℝ) :
    variance q (fun s => A s + B s) =
      variance q A + variance q B + 2 * covariance q A B := by
  unfold variance covariance mean
  simp only [add_mul, mul_add, sum_add_distrib, mul_comm (B _) (A _)]
  ring

private theorem variance_sum (q : S → ℝ) (X : ℕ → S → ℝ) (C : ℕ → ℝ) (n : ℕ)
    (h : ∀ i j, i ≤ j → j < n → covariance q (X i) (X j) = C (j-i)) :
    variance q (fun s => ∑ i ∈ range n, X i s) =
      n * C 0 + 2 * ∑ k ∈ range n, ((n : ℝ) - 1 - k) * C (k+1) := by
  induction n with
  | zero => simp [variance, covariance, mean]
  | succ n ih =>
    have cross : (∑ i ∈ range n, covariance q (X i) (X n)) =
        ∑ k ∈ range n, C (k+1) := by
      rw [← sum_range_reflect (fun k => C (k+1))]
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      rw [h i n hi'.le (by omega), show n-i = n-1-i+1 by omega]
    have diag : variance q (X n) = C 0 := by
      simpa [variance] using h n n le_rfl (by omega)
    simp_rw [sum_range_succ]
    rw [variance_add, cov_sum, cross, diag, ih (fun i j hij hj => h i j hij (by omega))]
    push_cast
    have inc (k : ℕ) : ((n : ℝ) + 1 - 1 - k) * C (k+1) =
        (n - 1 - (k : ℝ)) * C (k+1) + C (k+1) := by ring
    simp_rw [inc, sum_add_distrib]
    ring

/-- Exact sampling variance under a probability law with lag-dependent covariances.
The last term in the sum has zero weight. No mixing rate is required. -/
theorem variance_average {q : S → ℝ} (_hq : IsProb q) (X : ℕ → S → ℝ) (C : ℕ → ℝ)
    {n : ℕ} (_hn : 0 < n)
    (h : ∀ i j, i ≤ j → j < n → covariance q (X i) (X j) = C (j-i)) :
    variance q (average X n) =
      (n * C 0 + 2 * ∑ k ∈ range n, ((n : ℝ) - 1 - k) * C (k+1)) / (n : ℝ)^2 := by
  rw [← variance_sum q X C n h]
  let A := fun s => ∑ i ∈ range n, X i s
  have scale : average X n = fun s => (n : ℝ)⁻¹ * A s := by
    ext s
    simp [average, A, div_eq_inv_mul]
  rw [scale, variance, covariance_mul, covariance_comm, covariance_mul, ← variance,
    ← mul_assoc, ← pow_two, inv_pow, ← div_eq_inv_mul]

/-- With zero off-diagonal covariances and common variance v, the variance
of the average falls as 1/n. Pairwise uncorrelatedness suffices. -/
theorem uncorrelated {q : S → ℝ} (hq : IsProb q) (X : ℕ → S → ℝ) (v : ℝ)
    {n : ℕ} (hn : 0 < n)
    (h : ∀ i j, i ≤ j → j < n → covariance q (X i) (X j) = if j = i then v else 0) :
    variance q (average X n) = v / n := by
  rw [variance_average hq X (fun k => if k = 0 then v else 0) hn (by
    intro i j hij hj
    simp only [h i j hij hj, show j - i = 0 ↔ j = i by omega])]
  simp
  field_simp

/-- Repeating the same observation n times gives no variance reduction.
This also supplies a stationary example with nonzero lag covariances. -/
theorem repeated (q A : S → ℝ) {n : ℕ} (hn : 0 < n) :
    variance q (average (fun _ => A) n) = variance q A := by
  have he : average (fun _ => A) n = A := by
    funext s
    simp only [average, sum_const, card_range, nsmul_eq_mul]
    field_simp
  rw [he]

end
end PhyslibStatisticalMechanics.Sampling
