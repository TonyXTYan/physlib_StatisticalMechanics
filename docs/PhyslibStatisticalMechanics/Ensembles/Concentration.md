# Concentration of the binary canonical ensemble

Module `PhyslibStatisticalMechanics.Ensembles.Concentration`, source [`PhyslibStatisticalMechanics/Ensembles/Concentration.lean`](../../../PhyslibStatisticalMechanics/Ensembles/Concentration.lean).

For independent two-level sites, a change of Bernoulli parameter gives an exponential
bound on the mass of an entire tail of excitation shells. The exponent is the binary
relative entropy. The proof works directly with finite shell counts. We also bound
the contribution of atypical shells to a prescribed local observation and prove
the exact exponential rate at every fixed rational density in the open unit interval.

The Bernoulli model allows any interior parameter `p`. For canonical sites with
unit energy gap and positive inverse temperature `β`, one has
`p = exp (-β) / (1 + exp (-β)) < 1/2`.

### `PhyslibStatisticalMechanics.BinarySites.shellMass`

Canonical probability of the shell with `k` occupied sites, for single-site
occupation probability `p`. Every configuration on that shell has the same weight.

```lean
def PhyslibStatisticalMechanics.BinarySites.shellMass (p : ℝ) (n k : ℕ) : ℝ
```

Definition:

```lean
def shellMass (p : ℝ) (n k : ℕ) : ℝ :=
  (shell n k).card * (p ^ k * (1-p) ^ (n-k))
```

### `PhyslibStatisticalMechanics.BinarySites.sum_shellMass`

The shell masses sum to one by the binomial theorem.

```lean
theorem PhyslibStatisticalMechanics.BinarySites.sum_shellMass (p : ℝ) (n : ℕ) :
  ∑ k ∈ Finset.range (n + 1), PhyslibStatisticalMechanics.BinarySites.shellMass p n k = 1
```

### `PhyslibStatisticalMechanics.BinarySites.binaryRate`

Relative entropy of Bernoulli parameter `q` with respect to `p`, written
as the negative mean log likelihood ratio. Both parameters will be interior.

```lean
def PhyslibStatisticalMechanics.BinarySites.binaryRate (q p : ℝ) : ℝ
```

Definition:

```lean
def binaryRate (q p : ℝ) : ℝ :=
  -(q * log (p/q) + (1-q) * log ((1-p)/(1-q)))
```

### `PhyslibStatisticalMechanics.BinarySites.binaryRate_pos`

A deviation to a distinct interior density has strictly positive cost.

```lean
theorem PhyslibStatisticalMechanics.BinarySites.binaryRate_pos {p q : ℝ} (hp : p ∈ Set.Ioo 0 1)
  (hq : q ∈ Set.Ioo 0 1) (hne : p ≠ q) : 0 < PhyslibStatisticalMechanics.BinarySites.binaryRate q p
```

Hypotheses:

- `hp : p ∈ Set.Ioo 0 1`
- `hq : q ∈ Set.Ioo 0 1`
- `hne : p ≠ q`

### `PhyslibStatisticalMechanics.BinarySites.shell_tail_le`

Chernoff bound for either tail, or any collection of shells beyond `q` on
the side away from `p`. For `q > p` the condition is `k ≥ n q`, and for `q < p`
it is `k ≤ n q`.

```lean
theorem PhyslibStatisticalMechanics.BinarySites.shell_tail_le {p q : ℝ} (hp : p ∈ Set.Ioo 0 1)
  (hq : q ∈ Set.Ioo 0 1) {n : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range (n + 1))
  (side : ∀ k ∈ s, 0 ≤ (q - p) * (↑k - ↑n * q)) :
  ∑ k ∈ s, PhyslibStatisticalMechanics.BinarySites.shellMass p n k ≤
    Real.exp (-↑n * PhyslibStatisticalMechanics.BinarySites.binaryRate q p)
```

Hypotheses:

- `hp : p ∈ Set.Ioo 0 1`
- `hq : q ∈ Set.Ioo 0 1`
- `hs : s ⊆ Finset.range (n + 1)`
- `side : ∀ k ∈ s, 0 ≤ (q - p) * (↑k - ↑n * q)`

### `PhyslibStatisticalMechanics.BinarySites.atypical`

Shells outside an open interval of densities. Count inequalities avoid
division by zero for the empty system.

```lean
def PhyslibStatisticalMechanics.BinarySites.atypical (l u : ℝ) (n : ℕ) : Finset ℕ
```

Definition:

```lean
def atypical (l u : ℝ) (n : ℕ) : Finset ℕ :=
  (Finset.range (n+1)).filter fun k => (k : ℝ) ≤ n*l ∨ n*u ≤ (k : ℝ)
```

### `PhyslibStatisticalMechanics.BinarySites.atypical_le`

Exponential concentration between two fixed interior cutoffs straddling `p`.

```lean
theorem PhyslibStatisticalMechanics.BinarySites.atypical_le {p l u : ℝ} (hl : 0 < l) (hlp : l < p)
  (hpu : p < u) (hu : u < 1) (n : ℕ) :
  ∑ k ∈ PhyslibStatisticalMechanics.BinarySites.atypical l u n,
      PhyslibStatisticalMechanics.BinarySites.shellMass p n k ≤
    Real.exp (-↑n * PhyslibStatisticalMechanics.BinarySites.binaryRate l p) +
      Real.exp (-↑n * PhyslibStatisticalMechanics.BinarySites.binaryRate u p)
```

Hypotheses:

- `hl : 0 < l`
- `hlp : l < p`
- `hpu : p < u`
- `hu : u < 1`

### `PhyslibStatisticalMechanics.BinarySites.tendsto_atypical`

The canonical probability of being outside any such density interval vanishes.

```lean
theorem PhyslibStatisticalMechanics.BinarySites.tendsto_atypical {p l u : ℝ} (hl : 0 < l) (hlp : l < p)
  (hpu : p < u) (hu : u < 1) :
  Filter.Tendsto
    (fun n =>
      ∑ k ∈ PhyslibStatisticalMechanics.BinarySites.atypical l u n,
        PhyslibStatisticalMechanics.BinarySites.shellMass p n k)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `hl : 0 < l`
- `hlp : l < p`
- `hpu : p < u`
- `hu : u < 1`

### `PhyslibStatisticalMechanics.BinarySites.sum_shellMass_wordProbability`

Conditioning on the count, then mixing over all shells, gives the independent
site probability exactly at finite size for every specified word that fits.

```lean
theorem PhyslibStatisticalMechanics.BinarySites.sum_shellMass_wordProbability (p : ℝ) {n a b : ℕ}
  (fit : a + b ≤ n) :
  ∑ k ∈ Finset.range (n + 1),
      PhyslibStatisticalMechanics.BinarySites.shellMass p n k *
        PhyslibStatisticalMechanics.BinarySites.wordProbability n k a b =
    p ^ a * (1 - p) ^ b
```

Hypotheses:

- `fit : a + b ≤ n`

### `PhyslibStatisticalMechanics.BinarySites.typicalWord`

Contribution to the probability of a prescribed word from shells with
density strictly between the cutoffs. This is a joint probability, before
renormalisation by the mass inside the window.

```lean
def PhyslibStatisticalMechanics.BinarySites.typicalWord (l u p : ℝ) (n a b : ℕ) : ℝ
```

Definition:

```lean
def typicalWord (l u p : ℝ) (n a b : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n+1) \ atypical l u n, shellMass p n k * wordProbability n k a b
```

### `PhyslibStatisticalMechanics.BinarySites.typicalWord_error`

Discarding atypical shells changes a local probability by at most the sum
of the two exponential tail bounds, uniformly over all words that fit.

```lean
theorem PhyslibStatisticalMechanics.BinarySites.typicalWord_error {p l u : ℝ} (hl : 0 < l) (hlp : l < p)
  (hpu : p < u) (hu : u < 1) {n a b : ℕ} (fit : a + b ≤ n) :
  |p ^ a * (1 - p) ^ b - PhyslibStatisticalMechanics.BinarySites.typicalWord l u p n a b| ≤
    Real.exp (-↑n * PhyslibStatisticalMechanics.BinarySites.binaryRate l p) +
      Real.exp (-↑n * PhyslibStatisticalMechanics.BinarySites.binaryRate u p)
```

Hypotheses:

- `hl : 0 < l`
- `hlp : l < p`
- `hpu : p < u`
- `hu : u < 1`
- `fit : a + b ≤ n`

### `PhyslibStatisticalMechanics.BinarySites.tendsto_typicalWord`

Mixing just the typical shells recovers every fixed word probability in
the limit. This complements `local_equivalence` for a single shell sequence.

```lean
theorem PhyslibStatisticalMechanics.BinarySites.tendsto_typicalWord {p l u : ℝ} (hl : 0 < l) (hlp : l < p)
  (hpu : p < u) (hu : u < 1) (a b : ℕ) :
  Filter.Tendsto (fun n => PhyslibStatisticalMechanics.BinarySites.typicalWord l u p n a b)
    Filter.atTop (nhds (p ^ a * (1 - p) ^ b))
```

Hypotheses:

- `hl : 0 < l`
- `hlp : l < p`
- `hpu : p < u`
- `hu : u < 1`

### `PhyslibStatisticalMechanics.BinarySites.half_filling_typicalWord`

At half filling, the interval from one quarter to three quarters already
recovers the probability of every fixed word in the large-system limit.

```lean
theorem PhyslibStatisticalMechanics.BinarySites.half_filling_typicalWord (a b : ℕ) :
  Filter.Tendsto
    (fun n => PhyslibStatisticalMechanics.BinarySites.typicalWord (1 / 4) (3 / 4) (1 / 2) n a b)
    Filter.atTop (nhds ((1 / 2) ^ (a + b)))
```

### `PhyslibStatisticalMechanics.BinarySites.log_shellMass_limit`

Exact large-deviation rate for the shell with `k L` occupied and `m L`
empty sites, with both counts growing in a fixed ratio. This matches the exponent
in `shell_tail_le` at that density. The binomial count is also the multiplicity
in `Einstein.entropy_limit`, which supplies the Stirling asymptotics.

```lean
theorem PhyslibStatisticalMechanics.BinarySites.log_shellMass_limit {p : ℝ} {k m : ℕ} (hk : 0 < k)
  (hm : 0 < m) (hp : p ∈ Set.Ioo 0 1) :
  Filter.Tendsto
    (fun L =>
      Real.log (PhyslibStatisticalMechanics.BinarySites.shellMass p ((k + m) * L) (k * L)) /
        ↑((k + m) * L))
    Filter.atTop (nhds (-PhyslibStatisticalMechanics.BinarySites.binaryRate (↑k / (↑k + ↑m)) p))
```

Hypotheses:

- `hk : 0 < k`
- `hm : 0 < m`
- `hp : p ∈ Set.Ioo 0 1`
