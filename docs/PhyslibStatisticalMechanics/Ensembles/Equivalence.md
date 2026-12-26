# Local equivalence of ensembles for two-level sites

Module `PhyslibStatisticalMechanics.Ensembles.Equivalence`, source [`PhyslibStatisticalMechanics/Ensembles/Equivalence.lean`](../../../PhyslibStatisticalMechanics/Ensembles/Equivalence.lean).

With one unit of excitation energy per occupied site, the microcanonical ensemble
is uniform on the `k`-subsets of the `n` labelled sites. Observe a prescribed binary
word on a fixed block. Its probability is the number of completions divided by
the shell size. For any sequence of shells with limiting density `p`, the word
probability tends to its value for independent Bernoulli sites of parameter `p`.

For a finite dimensionless field `x`, the choice `p = exp x / (1 + exp x)` gives
canonical weights at `x = -β`, or grand canonical weights at `x = β(μ - 1)`.
With this unit energy gap the positive-temperature canonical case has `0 < p < 1/2`.
The general density limit concerns the probabilities of fixed words.
This is local convergence. A measurement of the entire system can still distinguish
an exact count from a fluctuating count.

### `PhyslibStatisticalMechanics.BinarySites.shell`

Labelled configurations of `n` sites with exactly `k` excitations.

```lean
def PhyslibStatisticalMechanics.BinarySites.shell (n k : ℕ) : Finset (Finset (Fin n))
```

Definition:

```lean
def shell (n k : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard k
```

### `PhyslibStatisticalMechanics.BinarySites.shell_card`

Counting the allowed microstates.

```lean
theorem PhyslibStatisticalMechanics.BinarySites.shell_card (n k : ℕ) :
  (PhyslibStatisticalMechanics.BinarySites.shell n k).card = n.choose k
```

### `PhyslibStatisticalMechanics.BinarySites.wordProbability`

Probability of a *specified* word with `a` ones and `b` zeros in the uniform
shell. The numerator counts assignments on the remaining labelled sites.
An impossible word or shell is assigned zero.

```lean
def PhyslibStatisticalMechanics.BinarySites.wordProbability (n k a b : ℕ) : ℝ
```

Definition:

```lean
def wordProbability (n k a b : ℕ) : ℝ :=
  if a ≤ k ∧ b ≤ n - k then
    ((shell (n - (a + b)) (k - a)).card : ℝ) / (shell n k).card
  else 0
```

### `PhyslibStatisticalMechanics.BinarySites.wordProbability_event`

The counting ratio is the uniform probability of the cylinder event.
The prescribed occupied sites A and empty sites B may be anywhere in the
system. Removing A gives a bijection with configurations on the free sites.

```lean
theorem PhyslibStatisticalMechanics.BinarySites.wordProbability_event {n k : ℕ} (hk : k ≤ n)
  (A B : Finset (Fin n)) (hab : Disjoint A B) :
  PhyslibStatisticalMechanics.BinarySites.wordProbability n k A.card B.card =
    ↑{s ∈ PhyslibStatisticalMechanics.BinarySites.shell n k | A ⊆ s ∧ Disjoint s B}.card /
      ↑(PhyslibStatisticalMechanics.BinarySites.shell n k).card
```

Hypotheses:

- `hk : k ≤ n`
- `hab : Disjoint A B`

### `PhyslibStatisticalMechanics.BinarySites.wordProbability_eq`

The exact sampling-without-replacement formula, including impossible words.

```lean
theorem PhyslibStatisticalMechanics.BinarySites.wordProbability_eq {n k a b : ℕ} (hk : k ≤ n)
  (hsize : a + b ≤ n) :
  PhyslibStatisticalMechanics.BinarySites.wordProbability n k a b =
    ↑(k.descFactorial a) * ↑((n - k).descFactorial b) / ↑(n.descFactorial (a + b))
```

Hypotheses:

- `hk : k ≤ n`
- `hsize : a + b ≤ n`

### `PhyslibStatisticalMechanics.BinarySites.local_equivalence`

At fixed block size, every pattern has the independent-site probability in the
limit. This includes the endpoint densities 0 and 1.

```lean
theorem PhyslibStatisticalMechanics.BinarySites.local_equivalence {k : ℕ → ℕ} {p : ℝ} (h0 : 0 ≤ p)
  (h1 : p ≤ 1) (hle : ∀ (n : ℕ), k n ≤ n)
  (hk : Filter.Tendsto (fun n => ↑(k n) / ↑n) Filter.atTop (nhds p)) (a b : ℕ) :
  Filter.Tendsto (fun n => PhyslibStatisticalMechanics.BinarySites.wordProbability n (k n) a b)
    Filter.atTop (nhds (p ^ a * (1 - p) ^ b))
```

Hypotheses:

- `h0 : 0 ≤ p`
- `h1 : p ≤ 1`
- `hle : ∀ (n : ℕ), k n ≤ n`
- `hk : Filter.Tendsto (fun n => ↑(k n) / ↑n) Filter.atTop (nhds p)`

### `PhyslibStatisticalMechanics.BinarySites.canonical_limit`

An explicit sequence of shells realising the canonical local limit for any
finite field. The exponent counts occupied sites in a particular word.

```lean
theorem PhyslibStatisticalMechanics.BinarySites.canonical_limit (x : ℝ) (a b : ℕ) :
  have p := Real.exp x / (1 + Real.exp x);
  Filter.Tendsto (fun n => PhyslibStatisticalMechanics.BinarySites.wordProbability n ⌊p * ↑n⌋₊ a b)
    Filter.atTop (nhds (Real.exp (↑a * x) / (1 + Real.exp x) ^ (a + b)))
```
