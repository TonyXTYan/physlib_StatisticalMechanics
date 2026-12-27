# From a Markov contraction to finite Monte Carlo error

Module `PhyslibStatisticalMechanics.Dynamics.MonteCarlo`, source [`PhyslibStatisticalMechanics/Dynamics/MonteCarlo.lean`](../../../PhyslibStatisticalMechanics/Dynamics/MonteCarlo.lean).

Work with a finite Markov chain and a stationary probability p. A lower
bound δ p on each row with 0 < δ ≤ 1 gives an L² contraction on centred observations.
For a reversible chain this bounds the absolute spectral gap from below.
No reversibility is required for the contraction argument itself.

For observations in equilibrium, the covariance at lag k is the stationary
inner product of the centred observable with its k-step forecast. The
finite-window results assume this population covariance model. They do
not estimate a gap from a trace. The separate mixing bias bound applies
to a single reading after a transient start.

### `PhyslibStatisticalMechanics.MonteCarlo.forecast`

Expected next reading, conditional on the current state.

```lean
def PhyslibStatisticalMechanics.MonteCarlo.forecast.{u_1} {S : Type u_1} [Fintype S]
  (K : PhyslibStatisticalMechanics.Transition S) (f : S → ℝ) (i : S) : ℝ
```

Definition:

```lean
def forecast (K : Transition S) (f : S → ℝ) (i : S) : ℝ :=
  ∑ j, K.prob i j * f j
```

### `PhyslibStatisticalMechanics.MonteCarlo.moment`

Second moment, equal to the variance for a centred observable.

```lean
def PhyslibStatisticalMechanics.MonteCarlo.moment.{u_1} {S : Type u_1} [Fintype S] (p f : S → ℝ) : ℝ
```

Definition:

```lean
def moment (p f : S → ℝ) : ℝ := ∑ i, p i * (f i)^2
```

### `PhyslibStatisticalMechanics.MonteCarlo.HasGap`

One-step L² contraction with factor at most 1−δ on centred observables.

```lean
def PhyslibStatisticalMechanics.MonteCarlo.HasGap.{u_1} {S : Type u_1} [Fintype S]
  (K : PhyslibStatisticalMechanics.Transition S) (p : S → ℝ) (δ : ℝ) : Prop
```

Definition:

```lean
def HasGap (K : Transition S) (p : S → ℝ) (δ : ℝ) : Prop :=
  0 < δ ∧ δ ≤ 1 ∧ ∀ f : S → ℝ, mean p f = 0 →
    moment p (forecast K f) ≤ (1-δ)^2 * moment p f
```

### `PhyslibStatisticalMechanics.MonteCarlo.lag`

Lag covariance for a centred scalar observable in stationarity.

```lean
def PhyslibStatisticalMechanics.MonteCarlo.lag.{u_1} {S : Type u_1} [Fintype S]
  (K : PhyslibStatisticalMechanics.Transition S) (p f : S → ℝ) (k : ℕ) : ℝ
```

Definition:

```lean
def lag (K : Transition S) (p f : S → ℝ) (k : ℕ) : ℝ :=
  ∑ i, p i * f i * (forecast K)^[k] f i
```

### `PhyslibStatisticalMechanics.MonteCarlo.gap_of_common`

A common refresh component supplies a quantitative gap. The bound applies
also to a block of steps when only its product kernel has this property.

```lean
theorem PhyslibStatisticalMechanics.MonteCarlo.gap_of_common.{u_1} {S : Type u_1} [Fintype S]
  {K : PhyslibStatisticalMechanics.Transition S} {p : S → ℝ} {δ : ℝ}
  (hp : PhyslibStatisticalMechanics.IsProb p) (hs : K.step p = p) (hδ : 0 < δ) (hd : δ ≤ 1)
  (common : ∀ (i j : S), δ * p j ≤ K.prob i j) : PhyslibStatisticalMechanics.MonteCarlo.HasGap K p δ
```

Hypotheses:

- `hp : PhyslibStatisticalMechanics.IsProb p`
- `hs : K.step p = p`
- `hδ : 0 < δ`
- `hd : δ ≤ 1`
- `common : ∀ (i j : S), δ * p j ≤ K.prob i j`

### `PhyslibStatisticalMechanics.MonteCarlo.metropolis_gap`

For symmetric proposals bounded below by δ > 0, Metropolis with a
positive normalised target has an absolute L² gap at least δ.

```lean
theorem PhyslibStatisticalMechanics.MonteCarlo.metropolis_gap.{u_1} {S : Type u_1} [Fintype S]
  {K : PhyslibStatisticalMechanics.Transition S} {p : S → ℝ} {δ : ℝ} [DecidableEq S]
  (hp : PhyslibStatisticalMechanics.IsProb p) (pos : ∀ (i : S), 0 < p i)
  (symm : ∀ (i j : S), K.prob i j = K.prob j i) (hδ : 0 < δ) (hd : δ ≤ 1)
  (lower : ∀ (i j : S), δ ≤ K.prob i j) :
  PhyslibStatisticalMechanics.MonteCarlo.HasGap (K.metropolis p pos) p δ
```

Hypotheses:

- `hp : PhyslibStatisticalMechanics.IsProb p`
- `pos : ∀ (i : S), 0 < p i`
- `symm : ∀ (i j : S), K.prob i j = K.prob j i`
- `hδ : 0 < δ`
- `hd : δ ≤ 1`
- `lower : ∀ (i j : S), δ ≤ K.prob i j`

### `PhyslibStatisticalMechanics.MonteCarlo.block_gap`

For local chains the one-step minorisation can fail. If m steps
allow every pair, the smallest m-step entry supplies a gap for observations
spaced m steps apart. It can be very small.

```lean
theorem PhyslibStatisticalMechanics.MonteCarlo.block_gap.{u_1} {S : Type u_1} [Fintype S]
  {K : PhyslibStatisticalMechanics.Transition S} {p : S → ℝ} [Nonempty S]
  (hp : PhyslibStatisticalMechanics.IsProb p) (hs : K.step p = p) {m : ℕ}
  (pos : ∀ (i j : S), 0 < (K.block m).prob i j) :
  ∃ δ, PhyslibStatisticalMechanics.MonteCarlo.HasGap (K.block m) p δ
```

Hypotheses:

- `[Nonempty S]`
- `hp : PhyslibStatisticalMechanics.IsProb p`
- `hs : K.step p = p`
- `pos : ∀ (i j : S), 0 < (K.block m).prob i j`

### `PhyslibStatisticalMechanics.MonteCarlo.eigenvalue_bound`

Any real eigenmode with zero mean and positive variance has eigenvalue
of absolute value at most 1−δ. This controls alternating modes as well.

```lean
theorem PhyslibStatisticalMechanics.MonteCarlo.eigenvalue_bound.{u_1} {S : Type u_1} [Fintype S]
  {K : PhyslibStatisticalMechanics.Transition S} {p f : S → ℝ} {δ : ℝ}
  (gap : PhyslibStatisticalMechanics.MonteCarlo.HasGap K p δ)
  (hf : PhyslibStatisticalMechanics.FiniteGibbs.mean p f = 0)
  (hv : 0 < PhyslibStatisticalMechanics.MonteCarlo.moment p f) {r : ℝ}
  (he : ∀ (i : S), PhyslibStatisticalMechanics.MonteCarlo.forecast K f i = r * f i) : |r| ≤ 1 - δ
```

Hypotheses:

- `gap : PhyslibStatisticalMechanics.MonteCarlo.HasGap K p δ`
- `hf : PhyslibStatisticalMechanics.FiniteGibbs.mean p f = 0`
- `hv : 0 < PhyslibStatisticalMechanics.MonteCarlo.moment p f`
- `he : ∀ (i : S), PhyslibStatisticalMechanics.MonteCarlo.forecast K f i = r * f i`

### `PhyslibStatisticalMechanics.MonteCarlo.lag_bound`

Geometric autocovariance bound for the exact stationary kernel.

```lean
theorem PhyslibStatisticalMechanics.MonteCarlo.lag_bound.{u_1} {S : Type u_1} [Fintype S]
  {K : PhyslibStatisticalMechanics.Transition S} {p f : S → ℝ} {δ : ℝ}
  (hp : PhyslibStatisticalMechanics.IsProb p) (hs : K.step p = p)
  (gap : PhyslibStatisticalMechanics.MonteCarlo.HasGap K p δ)
  (hf : PhyslibStatisticalMechanics.FiniteGibbs.mean p f = 0) (k : ℕ) :
  |PhyslibStatisticalMechanics.MonteCarlo.lag K p f k| ≤
    (1 - δ) ^ k * PhyslibStatisticalMechanics.MonteCarlo.moment p f
```

Hypotheses:

- `hp : PhyslibStatisticalMechanics.IsProb p`
- `hs : K.step p = p`
- `gap : PhyslibStatisticalMechanics.MonteCarlo.HasGap K p δ`
- `hf : PhyslibStatisticalMechanics.FiniteGibbs.mean p f = 0`

### `PhyslibStatisticalMechanics.MonteCarlo.lag_eigen`

For a single eigenmode the lag dependence is exactly geometric.
A negative eigenvalue causes alternating correlations.

```lean
theorem PhyslibStatisticalMechanics.MonteCarlo.lag_eigen.{u_1} {S : Type u_1} [Fintype S]
  {K : PhyslibStatisticalMechanics.Transition S} {p f : S → ℝ} {r : ℝ}
  (he : ∀ (i : S), PhyslibStatisticalMechanics.MonteCarlo.forecast K f i = r * f i) (k : ℕ) :
  PhyslibStatisticalMechanics.MonteCarlo.lag K p f k =
    r ^ k * PhyslibStatisticalMechanics.MonteCarlo.moment p f
```

Hypotheses:

- `he : ∀ (i : S), PhyslibStatisticalMechanics.MonteCarlo.forecast K f i = r * f i`

### `PhyslibStatisticalMechanics.MonteCarlo.variance_bound`

A finite-n upper bound for the sample mean variance. For an independent
refresh (δ = 1) it gives the usual variance divided by n. It suffices to
specify the lag covariances of the observed window, without any asymptotics.

```lean
theorem PhyslibStatisticalMechanics.MonteCarlo.variance_bound.{u_1, u_2} {S : Type u_1} [Fintype S]
  {K : PhyslibStatisticalMechanics.Transition S} {p f : S → ℝ} {δ : ℝ} {Ω : Type u_2} [Fintype Ω]
  {q : Ω → ℝ} {n : ℕ} (hp : PhyslibStatisticalMechanics.IsProb p) (hs : K.step p = p)
  (gap : PhyslibStatisticalMechanics.MonteCarlo.HasGap K p δ)
  (hf : PhyslibStatisticalMechanics.FiniteGibbs.mean p f = 0)
  (hq : PhyslibStatisticalMechanics.IsProb q) (X : ℕ → Ω → ℝ) (hn : 0 < n)
  (hc :
    ∀ (i j : ℕ),
      i ≤ j →
        j < n →
          PhyslibStatisticalMechanics.FiniteGibbs.covariance q (X i) (X j) =
            PhyslibStatisticalMechanics.MonteCarlo.lag K p f (j - i)) :
  PhyslibStatisticalMechanics.FiniteGibbs.variance q
      (PhyslibStatisticalMechanics.Sampling.average X n) ≤
    (2 - δ) / δ * PhyslibStatisticalMechanics.MonteCarlo.moment p f / ↑n
```

Hypotheses:

- `hp : PhyslibStatisticalMechanics.IsProb p`
- `hs : K.step p = p`
- `gap : PhyslibStatisticalMechanics.MonteCarlo.HasGap K p δ`
- `hf : PhyslibStatisticalMechanics.FiniteGibbs.mean p f = 0`
- `hq : PhyslibStatisticalMechanics.IsProb q`
- `hn : 0 < n`
- `hc : ∀ (i j : ℕ), i ≤ j → j < n → PhyslibStatisticalMechanics.FiniteGibbs.covariance q (X i) (X j) = PhyslibStatisticalMechanics.MonteCarlo.lag K p f (j - i)`

### `PhyslibStatisticalMechanics.MonteCarlo.tail`

Probability of an absolute deviation at least e from the population
mean, under the given probability law on trajectories.

```lean
def PhyslibStatisticalMechanics.MonteCarlo.tail.{u_2} {Ω : Type u_2} [Fintype Ω] (q A : Ω → ℝ) (e : ℝ) :
  ℝ
```

Definition:

```lean
def tail (q A : Ω → ℝ) (e : ℝ) : ℝ :=
  ∑ s, if e ≤ |A s - mean q A| then q s else 0
```

### `PhyslibStatisticalMechanics.MonteCarlo.tail_le`

Chebyshev bound for an observable of the entire trajectory.

```lean
theorem PhyslibStatisticalMechanics.MonteCarlo.tail_le.{u_2} {Ω : Type u_2} [Fintype Ω] {q : Ω → ℝ}
  (hq : PhyslibStatisticalMechanics.IsProb q) (A : Ω → ℝ) {e : ℝ} (he : 0 < e) :
  PhyslibStatisticalMechanics.MonteCarlo.tail q A e ≤
    PhyslibStatisticalMechanics.FiniteGibbs.variance q A / e ^ 2
```

Hypotheses:

- `hq : PhyslibStatisticalMechanics.IsProb q`
- `he : 0 < e`

### `PhyslibStatisticalMechanics.MonteCarlo.error_bound`

Non-asymptotic probability bound. The reference is the expectation
under the window law. This equals the equilibrium mean for a stationary run.
No Gaussian approximation or assumption of independent readings is used.

```lean
theorem PhyslibStatisticalMechanics.MonteCarlo.error_bound.{u_1, u_2} {S : Type u_1} [Fintype S]
  {K : PhyslibStatisticalMechanics.Transition S} {p f : S → ℝ} {δ : ℝ} {Ω : Type u_2} [Fintype Ω]
  {q : Ω → ℝ} {n : ℕ} (hp : PhyslibStatisticalMechanics.IsProb p) (hs : K.step p = p)
  (gap : PhyslibStatisticalMechanics.MonteCarlo.HasGap K p δ)
  (hf : PhyslibStatisticalMechanics.FiniteGibbs.mean p f = 0)
  (hq : PhyslibStatisticalMechanics.IsProb q) (X : ℕ → Ω → ℝ) (hn : 0 < n)
  (hc :
    ∀ (i j : ℕ),
      i ≤ j →
        j < n →
          PhyslibStatisticalMechanics.FiniteGibbs.covariance q (X i) (X j) =
            PhyslibStatisticalMechanics.MonteCarlo.lag K p f (j - i))
  {e : ℝ} (he : 0 < e) :
  PhyslibStatisticalMechanics.MonteCarlo.tail q (PhyslibStatisticalMechanics.Sampling.average X n)
      e ≤
    (2 - δ) / δ * PhyslibStatisticalMechanics.MonteCarlo.moment p f / ↑n / e ^ 2
```

Hypotheses:

- `hp : PhyslibStatisticalMechanics.IsProb p`
- `hs : K.step p = p`
- `gap : PhyslibStatisticalMechanics.MonteCarlo.HasGap K p δ`
- `hf : PhyslibStatisticalMechanics.FiniteGibbs.mean p f = 0`
- `hq : PhyslibStatisticalMechanics.IsProb q`
- `hn : 0 < n`
- `hc : ∀ (i j : ℕ), i ≤ j → j < n → PhyslibStatisticalMechanics.FiniteGibbs.covariance q (X i) (X j) = PhyslibStatisticalMechanics.MonteCarlo.lag K p f (j - i)`
- `he : 0 < e`

### `PhyslibStatisticalMechanics.MonteCarlo.mixing_bias`

For a bounded observable, the bias of one reading after m steps
is bounded from any initial distribution r. The bound decays geometrically
when 0 < δ ≤ 1. The distance here is twice total variation.

```lean
theorem PhyslibStatisticalMechanics.MonteCarlo.mixing_bias.{u_1} {S : Type u_1} [Fintype S]
  {K : PhyslibStatisticalMechanics.Transition S} {p f : S → ℝ} {δ : ℝ}
  (hp : PhyslibStatisticalMechanics.IsProb p) (hs : K.step p = p) (hd : δ ≤ 1)
  (common : ∀ (i j : S), δ * p j ≤ K.prob i j) {r : S → ℝ}
  (hr : PhyslibStatisticalMechanics.IsProb r) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ (i : S), |f i| ≤ B)
  (m : ℕ) :
  |PhyslibStatisticalMechanics.FiniteGibbs.mean (K.step^[m] r) f -
        PhyslibStatisticalMechanics.FiniteGibbs.mean p f| ≤
    B * ((1 - δ) ^ m * PhyslibStatisticalMechanics.Transition.distance r p)
```

Hypotheses:

- `hp : PhyslibStatisticalMechanics.IsProb p`
- `hs : K.step p = p`
- `hd : δ ≤ 1`
- `common : ∀ (i j : S), δ * p j ≤ K.prob i j`
- `hr : PhyslibStatisticalMechanics.IsProb r`
- `hB : 0 ≤ B`
- `hb : ∀ (i : S), |f i| ≤ B`

### `PhyslibStatisticalMechanics.MonteCarlo.forecast_block`

Conditional expectations iterated k times give the same result as
one expectation under the k-step transition law.

```lean
theorem PhyslibStatisticalMechanics.MonteCarlo.forecast_block.{u_1} {S : Type u_1} [Fintype S]
  (K : PhyslibStatisticalMechanics.Transition S) (f : S → ℝ) (k : ℕ) :
  PhyslibStatisticalMechanics.MonteCarlo.forecast (K.block k) f =
    (PhyslibStatisticalMechanics.MonteCarlo.forecast K)^[k] f
```

### `PhyslibStatisticalMechanics.MonteCarlo.StationaryPairs`

Two-time marginals of a stationary Markov run Y, specified through
expectations against every pair function. No conditions outside the window.

```lean
def PhyslibStatisticalMechanics.MonteCarlo.StationaryPairs.{u_1, u_2} {S : Type u_1} [Fintype S]
  {Ω : Type u_2} [Fintype Ω] (K : PhyslibStatisticalMechanics.Transition S) (p : S → ℝ) (q : Ω → ℝ)
  (Y : ℕ → Ω → S) (n : ℕ) : Prop
```

Definition:

```lean
def StationaryPairs (K : Transition S) (p : S → ℝ) (q : Ω → ℝ)
    (Y : ℕ → Ω → S) (n : ℕ) : Prop :=
  ∀ i j, i ≤ j → j < n → ∀ g : S → S → ℝ,
    mean q (fun ω => g (Y i ω) (Y j ω)) =
      ∑ s, p s * forecast (K.block (j-i)) (g s) s
```

### `PhyslibStatisticalMechanics.MonteCarlo.StationaryPairs.marginal`

Every observation has the equilibrium mean.

```lean
theorem PhyslibStatisticalMechanics.MonteCarlo.StationaryPairs.marginal.{u_1, u_2} {S : Type u_1}
  [Fintype S] {K : PhyslibStatisticalMechanics.Transition S} {p : S → ℝ} {Ω : Type u_2} [Fintype Ω]
  {q : Ω → ℝ} {n : ℕ} {Y : ℕ → Ω → S}
  (law : PhyslibStatisticalMechanics.MonteCarlo.StationaryPairs K p q Y n) (f : S → ℝ) {i : ℕ}
  (hi : i < n) :
  PhyslibStatisticalMechanics.FiniteGibbs.mean q (f ∘ Y i) =
    PhyslibStatisticalMechanics.FiniteGibbs.mean p f
```

Hypotheses:

- `law : PhyslibStatisticalMechanics.MonteCarlo.StationaryPairs K p q Y n`
- `hi : i < n`

### `PhyslibStatisticalMechanics.MonteCarlo.StationaryPairs.cov`

The covariance model used for the sample error follows from stationary
pair laws, by applying them to the product of two centred readings.

```lean
theorem PhyslibStatisticalMechanics.MonteCarlo.StationaryPairs.cov.{u_1, u_2} {S : Type u_1} [Fintype S]
  {K : PhyslibStatisticalMechanics.Transition S} {p f : S → ℝ} {Ω : Type u_2} [Fintype Ω]
  {q : Ω → ℝ} {n : ℕ} {Y : ℕ → Ω → S}
  (law : PhyslibStatisticalMechanics.MonteCarlo.StationaryPairs K p q Y n)
  (hf : PhyslibStatisticalMechanics.FiniteGibbs.mean p f = 0) (i j : ℕ) (hij : i ≤ j) (hj : j < n) :
  PhyslibStatisticalMechanics.FiniteGibbs.covariance q (f ∘ Y i) (f ∘ Y j) =
    PhyslibStatisticalMechanics.MonteCarlo.lag K p f (j - i)
```

Hypotheses:

- `law : PhyslibStatisticalMechanics.MonteCarlo.StationaryPairs K p q Y n`
- `hf : PhyslibStatisticalMechanics.FiniteGibbs.mean p f = 0`
- `hij : i ≤ j`
- `hj : j < n`

### `PhyslibStatisticalMechanics.MonteCarlo.stationary_error`

End-to-end finite error bound for stationary pairs under a common refresh
component. The probability concerns deviation from the equilibrium mean of
the centred observable, which is zero.

```lean
theorem PhyslibStatisticalMechanics.MonteCarlo.stationary_error.{u_1, u_2} {S : Type u_1} [Fintype S]
  {K : PhyslibStatisticalMechanics.Transition S} {p f : S → ℝ} {δ : ℝ} {Ω : Type u_2} [Fintype Ω]
  {q : Ω → ℝ} {n : ℕ} {Y : ℕ → Ω → S} (hp : PhyslibStatisticalMechanics.IsProb p)
  (hs : K.step p = p) (hδ : 0 < δ) (hd : δ ≤ 1) (common : ∀ (i j : S), δ * p j ≤ K.prob i j)
  (hf : PhyslibStatisticalMechanics.FiniteGibbs.mean p f = 0)
  (hq : PhyslibStatisticalMechanics.IsProb q) (hn : 0 < n)
  (law : PhyslibStatisticalMechanics.MonteCarlo.StationaryPairs K p q Y n) {e : ℝ} (he : 0 < e) :
  (∑ ω,
      if e ≤ |PhyslibStatisticalMechanics.Sampling.average (fun i => f ∘ Y i) n ω| then q ω
      else 0) ≤
    (2 - δ) / δ * PhyslibStatisticalMechanics.MonteCarlo.moment p f / ↑n / e ^ 2
```

Hypotheses:

- `hp : PhyslibStatisticalMechanics.IsProb p`
- `hs : K.step p = p`
- `hδ : 0 < δ`
- `hd : δ ≤ 1`
- `common : ∀ (i j : S), δ * p j ≤ K.prob i j`
- `hf : PhyslibStatisticalMechanics.FiniteGibbs.mean p f = 0`
- `hq : PhyslibStatisticalMechanics.IsProb q`
- `hn : 0 < n`
- `law : PhyslibStatisticalMechanics.MonteCarlo.StationaryPairs K p q Y n`
- `he : 0 < e`
