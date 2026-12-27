# Fluctuations of a sample mean

Module `PhyslibStatisticalMechanics.Dynamics.Sampling`, source [`PhyslibStatisticalMechanics/Dynamics/Sampling.lean`](../../../PhyslibStatisticalMechanics/Dynamics/Sampling.lean).

A state here is a whole finite trajectory. The observable X i reads the measurement at
time i. Assuming second moments are stationary over the observed window, each lag k
occurs n−k times in each direction off the diagonal. This gives an exact finite-sample
variance, with no CLT or independence assumption. The covariances are population
quantities. Estimating them from one run is a separate statistical problem.

### `PhyslibStatisticalMechanics.Sampling.average`

Arithmetic mean of the first n observations along a trajectory.

```lean
def PhyslibStatisticalMechanics.Sampling.average.{u_1} {S : Type u_1} (X : ℕ → S → ℝ) (n : ℕ) (s : S) :
  ℝ
```

Definition:

```lean
def average (X : ℕ → S → ℝ) (n : ℕ) (s : S) : ℝ :=
  (∑ i ∈ range n, X i s) / n
```

### `PhyslibStatisticalMechanics.Sampling.variance_average`

Exact sampling variance under a probability law with lag-dependent covariances.
The last term in the sum has zero weight. No mixing rate is required.

```lean
theorem PhyslibStatisticalMechanics.Sampling.variance_average.{u_1} {S : Type u_1} [Fintype S] {q : S → ℝ}
  (_hq : PhyslibStatisticalMechanics.IsProb q) (X : ℕ → S → ℝ) (C : ℕ → ℝ) {n : ℕ} (_hn : 0 < n)
  (h :
    ∀ (i j : ℕ),
      i ≤ j →
        j < n → PhyslibStatisticalMechanics.FiniteGibbs.covariance q (X i) (X j) = C (j - i)) :
  PhyslibStatisticalMechanics.FiniteGibbs.variance q
      (PhyslibStatisticalMechanics.Sampling.average X n) =
    (↑n * C 0 + 2 * ∑ k ∈ Finset.range n, (↑n - 1 - ↑k) * C (k + 1)) / ↑n ^ 2
```

Hypotheses:

- `_hq : PhyslibStatisticalMechanics.IsProb q`
- `_hn : 0 < n`
- `h : ∀ (i j : ℕ), i ≤ j → j < n → PhyslibStatisticalMechanics.FiniteGibbs.covariance q (X i) (X j) = C (j - i)`

### `PhyslibStatisticalMechanics.Sampling.uncorrelated`

With zero off-diagonal covariances and common variance v, the variance
of the average falls as 1/n. Pairwise uncorrelatedness suffices.

```lean
theorem PhyslibStatisticalMechanics.Sampling.uncorrelated.{u_1} {S : Type u_1} [Fintype S] {q : S → ℝ}
  (hq : PhyslibStatisticalMechanics.IsProb q) (X : ℕ → S → ℝ) (v : ℝ) {n : ℕ} (hn : 0 < n)
  (h :
    ∀ (i j : ℕ),
      i ≤ j →
        j < n →
          PhyslibStatisticalMechanics.FiniteGibbs.covariance q (X i) (X j) =
            if j = i then v else 0) :
  PhyslibStatisticalMechanics.FiniteGibbs.variance q
      (PhyslibStatisticalMechanics.Sampling.average X n) =
    v / ↑n
```

Hypotheses:

- `hq : PhyslibStatisticalMechanics.IsProb q`
- `hn : 0 < n`
- `h : ∀ (i j : ℕ), i ≤ j → j < n → PhyslibStatisticalMechanics.FiniteGibbs.covariance q (X i) (X j) = if j = i then v else 0`

### `PhyslibStatisticalMechanics.Sampling.repeated`

Repeating the same observation n times gives no variance reduction.
This also supplies a stationary example with nonzero lag covariances.

```lean
theorem PhyslibStatisticalMechanics.Sampling.repeated.{u_1} {S : Type u_1} [Fintype S] (q A : S → ℝ) {n : ℕ}
  (hn : 0 < n) :
  PhyslibStatisticalMechanics.FiniteGibbs.variance q
      (PhyslibStatisticalMechanics.Sampling.average (fun x => A) n) =
    PhyslibStatisticalMechanics.FiniteGibbs.variance q A
```

Hypotheses:

- `hn : 0 < n`
