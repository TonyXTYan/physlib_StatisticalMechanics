# Finite Markov chains and relaxation to Gibbs equilibrium

Module `PhyslibStatisticalMechanics.Dynamics.Markov`, source [`PhyslibStatisticalMechanics/Dynamics/Markov.lean`](../../../PhyslibStatisticalMechanics/Dynamics/Markov.lean).

## Overview

A row of a transition matrix gives the probabilities of the next state. Detailed balance
makes a distribution stationary. To prove convergence from arbitrary initial conditions,
we also require a common part in all the rows (Doeblin's condition). Removing this part
bounds the distance between evolved laws by a geometric sequence.

For Metropolis sampling we construct the transition matrix, including the probability
of staying after a rejection. A symmetric proposal gives detailed balance. An explicit
positive lower bound on every proposal probability suffices for convergence. This last
assumption excludes many local proposals, which need a separate multi-step argument.

The probabilities here are the real weights of `IsProb`. The convergence results concern the
limit of the law under exact transition probabilities as the number of steps grows.

### `PhyslibStatisticalMechanics.IsProb.sum_eq_one`

The sum of the masses of a finite probability distribution is one.

```lean
theorem PhyslibStatisticalMechanics.IsProb.sum_eq_one.{u_1} {S : Type u_1} [Fintype S] {p : S → ℝ}
  (hp : PhyslibStatisticalMechanics.IsProb p) : ∑ i, p i = 1
```

Hypotheses:

- `hp : PhyslibStatisticalMechanics.IsProb p`

### `PhyslibStatisticalMechanics.Transition`

A time-homogeneous transition matrix. Each row is a probability law.

```lean
structure PhyslibStatisticalMechanics.Transition.{u_2} (S : Type u_2) : Type u_2
```

Definition:

```lean
structure Transition (S : Type*) where
  prob : S → S → ℝ
  row : ∀ i, IsProb (prob i)
```

### `PhyslibStatisticalMechanics.Transition.step`

The distribution after one step, with the initial distribution a row vector.

```lean
def PhyslibStatisticalMechanics.Transition.step.{u_1} {S : Type u_1} [Fintype S]
  (K : PhyslibStatisticalMechanics.Transition S) (p : S → ℝ) (j : S) : ℝ
```

Definition:

```lean
noncomputable def step (p : S → ℝ) (j : S) : ℝ := ∑ i, p i * K.prob i j
```

### `PhyslibStatisticalMechanics.Transition.isProb_step`

A step preserves non-negativity and normalisation.

```lean
theorem PhyslibStatisticalMechanics.Transition.isProb_step.{u_1} {S : Type u_1} [Fintype S]
  (K : PhyslibStatisticalMechanics.Transition S) {p : S → ℝ}
  (hp : PhyslibStatisticalMechanics.IsProb p) : PhyslibStatisticalMechanics.IsProb (K.step p)
```

Hypotheses:

- `hp : PhyslibStatisticalMechanics.IsProb p`

### `PhyslibStatisticalMechanics.Transition.DetailedBalance`

Equal probability flows along each ordered pair and its reverse.

```lean
def PhyslibStatisticalMechanics.Transition.DetailedBalance.{u_1} {S : Type u_1}
  (K : PhyslibStatisticalMechanics.Transition S) (p : S → ℝ) : Prop
```

Definition:

```lean
def DetailedBalance (p : S → ℝ) : Prop :=
  ∀ i j, p i * K.prob i j = p j * K.prob j i
```

### `PhyslibStatisticalMechanics.Transition.stationary_of_detailedBalance`

Summing the balanced currents into a state recovers its original probability.

```lean
theorem PhyslibStatisticalMechanics.Transition.stationary_of_detailedBalance.{u_1} {S : Type u_1}
  [Fintype S] (K : PhyslibStatisticalMechanics.Transition S) {p : S → ℝ} (h : K.DetailedBalance p) :
  K.step p = p
```

Hypotheses:

- `h : K.DetailedBalance p`

### `PhyslibStatisticalMechanics.Transition.distance`

The L¹ distance between two distributions, twice their total variation distance.

```lean
def PhyslibStatisticalMechanics.Transition.distance.{u_1} {S : Type u_1} [Fintype S] (p q : S → ℝ) : ℝ
```

Definition:

```lean
noncomputable def distance (p q : S → ℝ) : ℝ := ∑ i, |p i - q i|
```

### `PhyslibStatisticalMechanics.Transition.distance_step_le`

A common lower bound `ε r` gives a factor of `1 - ε` in the L¹ bound.
For `ε > 0` this is a contraction. The shared mass cancels because both initial
laws have equal total mass.

```lean
theorem PhyslibStatisticalMechanics.Transition.distance_step_le.{u_1} {S : Type u_1} [Fintype S]
  (K : PhyslibStatisticalMechanics.Transition S) {p q r : S → ℝ} {ε : ℝ}
  (hp : PhyslibStatisticalMechanics.IsProb p) (hq : PhyslibStatisticalMechanics.IsProb q)
  (hr : PhyslibStatisticalMechanics.IsProb r) (common : ∀ (i j : S), ε * r j ≤ K.prob i j) :
  PhyslibStatisticalMechanics.Transition.distance (K.step p) (K.step q) ≤
    (1 - ε) * PhyslibStatisticalMechanics.Transition.distance p q
```

Hypotheses:

- `hp : PhyslibStatisticalMechanics.IsProb p`
- `hq : PhyslibStatisticalMechanics.IsProb q`
- `hr : PhyslibStatisticalMechanics.IsProb r`
- `common : ∀ (i j : S), ε * r j ≤ K.prob i j`

### `PhyslibStatisticalMechanics.Transition.distance_iterate_le`

Distance bound after `n` steps. It gives geometric relaxation to a stationary
law `q` when the shared proportion `ε` is strictly positive.

```lean
theorem PhyslibStatisticalMechanics.Transition.distance_iterate_le.{u_1} {S : Type u_1} [Fintype S]
  (K : PhyslibStatisticalMechanics.Transition S) {p q r : S → ℝ} {ε : ℝ}
  (hp : PhyslibStatisticalMechanics.IsProb p) (hq : PhyslibStatisticalMechanics.IsProb q)
  (fixed : K.step q = q) (hr : PhyslibStatisticalMechanics.IsProb r) (hε : ε ≤ 1)
  (common : ∀ (i j : S), ε * r j ≤ K.prob i j) (n : ℕ) :
  PhyslibStatisticalMechanics.Transition.distance (K.step^[n] p) q ≤
    (1 - ε) ^ n * PhyslibStatisticalMechanics.Transition.distance p q
```

Hypotheses:

- `hp : PhyslibStatisticalMechanics.IsProb p`
- `hq : PhyslibStatisticalMechanics.IsProb q`
- `fixed : K.step q = q`
- `hr : PhyslibStatisticalMechanics.IsProb r`
- `hε : ε ≤ 1`
- `common : ∀ (i j : S), ε * r j ≤ K.prob i j`

### `PhyslibStatisticalMechanics.Transition.tendsto_stationary`

Doeblin's condition with `ε > 0` gives convergence of the whole probability
vector to the stationary law, from any initial law.

```lean
theorem PhyslibStatisticalMechanics.Transition.tendsto_stationary.{u_1} {S : Type u_1} [Fintype S]
  (K : PhyslibStatisticalMechanics.Transition S) {p q r : S → ℝ} {ε : ℝ}
  (hp : PhyslibStatisticalMechanics.IsProb p) (hq : PhyslibStatisticalMechanics.IsProb q)
  (fixed : K.step q = q) (hr : PhyslibStatisticalMechanics.IsProb r) (hε : ε ∈ Set.Ioc 0 1)
  (common : ∀ (i j : S), ε * r j ≤ K.prob i j) :
  Filter.Tendsto (fun n => K.step^[n] p) Filter.atTop (nhds q)
```

Hypotheses:

- `hp : PhyslibStatisticalMechanics.IsProb p`
- `hq : PhyslibStatisticalMechanics.IsProb q`
- `fixed : K.step q = q`
- `hr : PhyslibStatisticalMechanics.IsProb r`
- `hε : ε ∈ Set.Ioc 0 1`
- `common : ∀ (i j : S), ε * r j ≤ K.prob i j`

### `PhyslibStatisticalMechanics.Transition.stationary_unique`

Two stationary distributions agree if all rows share a positive common part.

```lean
theorem PhyslibStatisticalMechanics.Transition.stationary_unique.{u_1} {S : Type u_1} [Fintype S]
  (K : PhyslibStatisticalMechanics.Transition S) {p q r : S → ℝ} {ε : ℝ}
  (hp : PhyslibStatisticalMechanics.IsProb p) (hq : PhyslibStatisticalMechanics.IsProb q)
  (hp' : K.step p = p) (hq' : K.step q = q) (hr : PhyslibStatisticalMechanics.IsProb r)
  (hε : ε ∈ Set.Ioc 0 1) (common : ∀ (i j : S), ε * r j ≤ K.prob i j) : p = q
```

Hypotheses:

- `hp : PhyslibStatisticalMechanics.IsProb p`
- `hq : PhyslibStatisticalMechanics.IsProb q`
- `hp' : K.step p = p`
- `hq' : K.step q = q`
- `hr : PhyslibStatisticalMechanics.IsProb r`
- `hε : ε ∈ Set.Ioc 0 1`
- `common : ∀ (i j : S), ε * r j ≤ K.prob i j`

## Metropolis sampling

### `PhyslibStatisticalMechanics.Transition.accepted`

For a proposal matrix `K` and positive target weights `p`, the joint probability of
proposing and accepting a move from `i` to `j`. The acceptance probability is
`min (p i) (p j) / p i`, equivalently `min 1 (p j / p i)`.

```lean
def PhyslibStatisticalMechanics.Transition.accepted.{u_1} {S : Type u_1}
  (K : PhyslibStatisticalMechanics.Transition S) (p : S → ℝ) (i j : S) : ℝ
```

Definition:

```lean
noncomputable def accepted (p : S → ℝ) (i j : S) : ℝ :=
  K.prob i j * (min (p i) (p j) / p i)
```

### `PhyslibStatisticalMechanics.Transition.metropolis`

Add the rejection probability to the diagonal. For the usual Metropolis algorithm
the proposal `K` is symmetric, as assumed in `metropolis_detailedBalance`.

```lean
def PhyslibStatisticalMechanics.Transition.metropolis.{u_1} {S : Type u_1} [Fintype S]
  (K : PhyslibStatisticalMechanics.Transition S) [DecidableEq S] (p : S → ℝ)
  (hp : ∀ (i : S), 0 < p i) : PhyslibStatisticalMechanics.Transition S
```

Definition:

```lean
noncomputable def metropolis (p : S → ℝ) (hp : ∀ i, 0 < p i) : Transition S where
  prob i j := K.accepted p i j + if i = j then 1 - ∑ k, K.accepted p i k else 0
  row i := by
    constructor
    · intro j
      apply add_nonneg
      · exact mul_nonneg ((K.row i).nonneg j)
          (div_nonneg (le_min (hp i).le (hp j).le) (hp i).le)
      · exact ite_nonneg (K.rejection_nonneg hp i) le_rfl
    · convert hasSum_fintype _ using 1
      rw [Finset.sum_add_distrib, Fintype.sum_ite_eq]
      ring
```

### `PhyslibStatisticalMechanics.Transition.metropolis_detailedBalance`

Symmetric proposals give detailed balance even when the target is unnormalised.

```lean
theorem PhyslibStatisticalMechanics.Transition.metropolis_detailedBalance.{u_1} {S : Type u_1} [Fintype S]
  (K : PhyslibStatisticalMechanics.Transition S) {p : S → ℝ} [DecidableEq S]
  (hp : ∀ (i : S), 0 < p i) (symm : ∀ (i j : S), K.prob i j = K.prob j i) :
  (K.metropolis p hp).DetailedBalance p
```

Hypotheses:

- `hp : ∀ (i : S), 0 < p i`
- `symm : ∀ (i j : S), K.prob i j = K.prob j i`

### `PhyslibStatisticalMechanics.Transition.metropolis_common`

A lower bound `ε` on all proposal probabilities gives a common part `ε p` in
the accepted transition probabilities for normalised positive weights.

```lean
theorem PhyslibStatisticalMechanics.Transition.metropolis_common.{u_1} {S : Type u_1} [Fintype S]
  (K : PhyslibStatisticalMechanics.Transition S) {p : S → ℝ} {ε : ℝ} [DecidableEq S]
  (hp : ∀ (i : S), 0 < p i) (mass : PhyslibStatisticalMechanics.IsProb p)
  (bound : ∀ (i j : S), ε ≤ K.prob i j) (i j : S) : ε * p j ≤ (K.metropolis p hp).prob i j
```

Hypotheses:

- `hp : ∀ (i : S), 0 < p i`
- `mass : PhyslibStatisticalMechanics.IsProb p`
- `bound : ∀ (i j : S), ε ≤ K.prob i j`

### `PhyslibStatisticalMechanics.Transition.tendsto_metropolis_gibbs`

With symmetric, everywhere positive proposals the Metropolis chain converges
to the Gibbs law from every initial distribution. Here `X` is the dimensionless
cost, e.g. the energy divided by `k_B T`.

```lean
theorem PhyslibStatisticalMechanics.Transition.tendsto_metropolis_gibbs.{u_1} {S : Type u_1} [Fintype S]
  (K : PhyslibStatisticalMechanics.Transition S) {q : S → ℝ} [DecidableEq S] [Nonempty S]
  (X : S → ℝ) (hq : PhyslibStatisticalMechanics.IsProb q)
  (symm : ∀ (i j : S), K.prob i j = K.prob j i) (pos : ∀ (i j : S), 0 < K.prob i j) :
  Filter.Tendsto (fun n => (K.metropolis (PhyslibStatisticalMechanics.gibbs X) ⋯).step^[n] q)
    Filter.atTop (nhds (PhyslibStatisticalMechanics.gibbs X))
```

Hypotheses:

- `[Nonempty S]`
- `hq : PhyslibStatisticalMechanics.IsProb q`
- `symm : ∀ (i j : S), K.prob i j = K.prob j i`
- `pos : ∀ (i j : S), 0 < K.prob i j`

### `PhyslibStatisticalMechanics.Transition.uniform`

Propose a new state uniformly, independently of the current state. A constant
zero cost gives equal probabilities on every finite nonempty state space.

```lean
def PhyslibStatisticalMechanics.Transition.uniform.{u_1} {S : Type u_1} [Fintype S] [Nonempty S] :
  PhyslibStatisticalMechanics.Transition S
```

Definition:

```lean
noncomputable def uniform [Nonempty S] : Transition S where
  prob _ := gibbs (fun _ => 0)
  row _ := isProb_gibbs (hasSum_fintype _).summable
```

### `PhyslibStatisticalMechanics.Transition.tendsto_uniform_metropolis`

Uniform proposals realise the hypotheses of `tendsto_metropolis_gibbs`
for any finite nonempty state space and any real costs.

```lean
theorem PhyslibStatisticalMechanics.Transition.tendsto_uniform_metropolis.{u_1} {S : Type u_1} [Fintype S]
  {q : S → ℝ} [DecidableEq S] [Nonempty S] (X : S → ℝ) (hq : PhyslibStatisticalMechanics.IsProb q) :
  Filter.Tendsto
    (fun n =>
      (PhyslibStatisticalMechanics.Transition.uniform.metropolis
              (PhyslibStatisticalMechanics.gibbs X) ⋯).step^[n]
        q)
    Filter.atTop (nhds (PhyslibStatisticalMechanics.gibbs X))
```

Hypotheses:

- `[Nonempty S]`
- `hq : PhyslibStatisticalMechanics.IsProb q`
