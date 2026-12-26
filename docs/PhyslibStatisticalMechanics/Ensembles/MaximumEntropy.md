# Gibbs weights have the largest entropy

Module `PhyslibStatisticalMechanics.Ensembles.MaximumEntropy`, source [`PhyslibStatisticalMechanics/Ensembles/MaximumEntropy.lean`](../../../PhyslibStatisticalMechanics/Ensembles/MaximumEntropy.lean).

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

### `PhyslibStatisticalMechanics.IsProb`

A probability distribution on the states `S`.

```lean
structure PhyslibStatisticalMechanics.IsProb.{u_1} {S : Type u_1} (q : S → ℝ) : Prop
```

Definition:

```lean
structure IsProb (q : S → ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ q s
  hasSum : HasSum q 1
```

### `PhyslibStatisticalMechanics.IsProb.le_one`

```lean
theorem PhyslibStatisticalMechanics.IsProb.le_one.{u_1} {S : Type u_1} {q : S → ℝ}
  (h : PhyslibStatisticalMechanics.IsProb q) (s : S) : q s ≤ 1
```

Hypotheses:

- `h : PhyslibStatisticalMechanics.IsProb q`

### `PhyslibStatisticalMechanics.entropy`

Entropy `-∑ q log q`, in units of `k_B`.

```lean
def PhyslibStatisticalMechanics.entropy.{u_1} {S : Type u_1} (q : S → ℝ) : ℝ
```

Definition:

```lean
noncomputable def entropy (q : S → ℝ) : ℝ := ∑' s, negMulLog (q s)
```

### `PhyslibStatisticalMechanics.partitionSum`

`Z = ∑ e^{-X}`.

```lean
def PhyslibStatisticalMechanics.partitionSum.{u_1} {S : Type u_1} (X : S → ℝ) : ℝ
```

Definition:

```lean
noncomputable def partitionSum (X : S → ℝ) : ℝ := ∑' s, exp (-X s)
```

### `PhyslibStatisticalMechanics.gibbs`

The weights `e^{-X}/Z`.

```lean
def PhyslibStatisticalMechanics.gibbs.{u_1} {S : Type u_1} (X : S → ℝ) (s : S) : ℝ
```

Definition:

```lean
noncomputable def gibbs (X : S → ℝ) (s : S) : ℝ := exp (-X s) / partitionSum X
```

### `PhyslibStatisticalMechanics.partitionSum_pos`

```lean
theorem PhyslibStatisticalMechanics.partitionSum_pos.{u_1} {S : Type u_1} {X : S → ℝ} [Nonempty S]
  (hZ : Summable fun s => Real.exp (-X s)) : 0 < PhyslibStatisticalMechanics.partitionSum X
```

Hypotheses:

- `[Nonempty S]`
- `hZ : Summable fun s => Real.exp (-X s)`

### `PhyslibStatisticalMechanics.gibbs_pos`

```lean
theorem PhyslibStatisticalMechanics.gibbs_pos.{u_1} {S : Type u_1} {X : S → ℝ} [Nonempty S]
  (hZ : Summable fun s => Real.exp (-X s)) (s : S) : 0 < PhyslibStatisticalMechanics.gibbs X s
```

Hypotheses:

- `[Nonempty S]`
- `hZ : Summable fun s => Real.exp (-X s)`

### `PhyslibStatisticalMechanics.isProb_gibbs`

```lean
theorem PhyslibStatisticalMechanics.isProb_gibbs.{u_1} {S : Type u_1} {X : S → ℝ} [Nonempty S]
  (hZ : Summable fun s => Real.exp (-X s)) :
  PhyslibStatisticalMechanics.IsProb (PhyslibStatisticalMechanics.gibbs X)
```

Hypotheses:

- `[Nonempty S]`
- `hZ : Summable fun s => Real.exp (-X s)`

### `PhyslibStatisticalMechanics.log_gibbs`

```lean
theorem PhyslibStatisticalMechanics.log_gibbs.{u_1} {S : Type u_1} {X : S → ℝ} [Nonempty S]
  (hZ : Summable fun s => Real.exp (-X s)) (s : S) :
  Real.log (PhyslibStatisticalMechanics.gibbs X s) =
    -X s - Real.log (PhyslibStatisticalMechanics.partitionSum X)
```

Hypotheses:

- `[Nonempty S]`
- `hZ : Summable fun s => Real.exp (-X s)`

### `PhyslibStatisticalMechanics.hasSum_entropy_gibbs`

**Entropy of the Gibbs weights**: `⟨X⟩ + log Z`.

```lean
theorem PhyslibStatisticalMechanics.hasSum_entropy_gibbs.{u_1} {S : Type u_1} {X : S → ℝ} [Nonempty S]
  (hZ : Summable fun s => Real.exp (-X s))
  (hX : Summable fun s => PhyslibStatisticalMechanics.gibbs X s * X s) :
  HasSum (fun s => (PhyslibStatisticalMechanics.gibbs X s).negMulLog)
    (∑' (s : S), PhyslibStatisticalMechanics.gibbs X s * X s +
      Real.log (PhyslibStatisticalMechanics.partitionSum X))
```

Hypotheses:

- `[Nonempty S]`
- `hZ : Summable fun s => Real.exp (-X s)`
- `hX : Summable fun s => PhyslibStatisticalMechanics.gibbs X s * X s`

### `PhyslibStatisticalMechanics.entropy_gibbs`

```lean
theorem PhyslibStatisticalMechanics.entropy_gibbs.{u_1} {S : Type u_1} {X : S → ℝ} [Nonempty S]
  (hZ : Summable fun s => Real.exp (-X s))
  (hX : Summable fun s => PhyslibStatisticalMechanics.gibbs X s * X s) :
  PhyslibStatisticalMechanics.entropy (PhyslibStatisticalMechanics.gibbs X) =
    ∑' (s : S), PhyslibStatisticalMechanics.gibbs X s * X s +
      Real.log (PhyslibStatisticalMechanics.partitionSum X)
```

Hypotheses:

- `[Nonempty S]`
- `hZ : Summable fun s => Real.exp (-X s)`
- `hX : Summable fun s => PhyslibStatisticalMechanics.gibbs X s * X s`

### `PhyslibStatisticalMechanics.negMulLog_le`

The step behind the maximum: `-q log q ≤ q (X + log Z) + (p - q)`, with `p` the Gibbs weight.

```lean
theorem PhyslibStatisticalMechanics.negMulLog_le.{u_1} {S : Type u_1} {X : S → ℝ} [Nonempty S]
  (hZ : Summable fun s => Real.exp (-X s)) {q : ℝ} (hq : 0 ≤ q) (s : S) :
  q.negMulLog ≤
    q * X s + q * Real.log (PhyslibStatisticalMechanics.partitionSum X) +
      (PhyslibStatisticalMechanics.gibbs X s - q)
```

Hypotheses:

- `[Nonempty S]`
- `hZ : Summable fun s => Real.exp (-X s)`
- `hq : 0 ≤ q`

### `PhyslibStatisticalMechanics.eq_of_negMulLog_eq`

Equality in the last step only if `q = p`.

```lean
theorem PhyslibStatisticalMechanics.eq_of_negMulLog_eq.{u_1} {S : Type u_1} {X : S → ℝ} [Nonempty S]
  (hZ : Summable fun s => Real.exp (-X s)) {q : ℝ} (hq : 0 ≤ q) (s : S)
  (h :
    q.negMulLog =
      q * X s + q * Real.log (PhyslibStatisticalMechanics.partitionSum X) +
        (PhyslibStatisticalMechanics.gibbs X s - q)) :
  q = PhyslibStatisticalMechanics.gibbs X s
```

Hypotheses:

- `[Nonempty S]`
- `hZ : Summable fun s => Real.exp (-X s)`
- `hq : 0 ≤ q`
- `h : q.negMulLog = q * X s + q * Real.log (PhyslibStatisticalMechanics.partitionSum X) + (PhyslibStatisticalMechanics.gibbs X s - q)`

### `PhyslibStatisticalMechanics.summable_entropy`

A distribution with a finite mean of `X` has a finite entropy.

```lean
theorem PhyslibStatisticalMechanics.summable_entropy.{u_1} {S : Type u_1} {X : S → ℝ} [Nonempty S]
  (hZ : Summable fun s => Real.exp (-X s)) {q : S → ℝ} (hq : PhyslibStatisticalMechanics.IsProb q)
  (hqX : Summable fun s => q s * X s) : Summable fun s => (q s).negMulLog
```

Hypotheses:

- `[Nonempty S]`
- `hZ : Summable fun s => Real.exp (-X s)`
- `hq : PhyslibStatisticalMechanics.IsProb q`
- `hqX : Summable fun s => q s * X s`

### `PhyslibStatisticalMechanics.entropy_le_mean_add_log`

**Gibbs' inequality.** The entropy of any distribution is at most its mean of `X` plus `log Z`.

```lean
theorem PhyslibStatisticalMechanics.entropy_le_mean_add_log.{u_1} {S : Type u_1} {X : S → ℝ} [Nonempty S]
  (hZ : Summable fun s => Real.exp (-X s)) {q : S → ℝ} (hq : PhyslibStatisticalMechanics.IsProb q)
  (hqX : Summable fun s => q s * X s) :
  PhyslibStatisticalMechanics.entropy q ≤
    ∑' (s : S), q s * X s + Real.log (PhyslibStatisticalMechanics.partitionSum X)
```

Hypotheses:

- `[Nonempty S]`
- `hZ : Summable fun s => Real.exp (-X s)`
- `hq : PhyslibStatisticalMechanics.IsProb q`
- `hqX : Summable fun s => q s * X s`

### `PhyslibStatisticalMechanics.eq_gibbs_of_mean_add_log_le`

**Equality in Gibbs' inequality** only for the Gibbs weights.

```lean
theorem PhyslibStatisticalMechanics.eq_gibbs_of_mean_add_log_le.{u_1} {S : Type u_1} {X : S → ℝ}
  [Nonempty S] (hZ : Summable fun s => Real.exp (-X s)) {q : S → ℝ}
  (hq : PhyslibStatisticalMechanics.IsProb q) (hqX : Summable fun s => q s * X s)
  (hS :
    ∑' (s : S), q s * X s + Real.log (PhyslibStatisticalMechanics.partitionSum X) ≤
      PhyslibStatisticalMechanics.entropy q) :
  q = PhyslibStatisticalMechanics.gibbs X
```

Hypotheses:

- `[Nonempty S]`
- `hZ : Summable fun s => Real.exp (-X s)`
- `hq : PhyslibStatisticalMechanics.IsProb q`
- `hqX : Summable fun s => q s * X s`
- `hS : ∑' (s : S), q s * X s + Real.log (PhyslibStatisticalMechanics.partitionSum X) ≤ PhyslibStatisticalMechanics.entropy q`

### `PhyslibStatisticalMechanics.entropy_le_gibbs`

**Maximum entropy.** Any distribution whose mean of `X` is not larger than that of the Gibbs
weights has at most their entropy.

```lean
theorem PhyslibStatisticalMechanics.entropy_le_gibbs.{u_1} {S : Type u_1} {X : S → ℝ} [Nonempty S]
  (hZ : Summable fun s => Real.exp (-X s))
  (hX : Summable fun s => PhyslibStatisticalMechanics.gibbs X s * X s) {q : S → ℝ}
  (hq : PhyslibStatisticalMechanics.IsProb q) (hqX : Summable fun s => q s * X s)
  (hm : ∑' (s : S), q s * X s ≤ ∑' (s : S), PhyslibStatisticalMechanics.gibbs X s * X s) :
  PhyslibStatisticalMechanics.entropy q ≤
    PhyslibStatisticalMechanics.entropy (PhyslibStatisticalMechanics.gibbs X)
```

Hypotheses:

- `[Nonempty S]`
- `hZ : Summable fun s => Real.exp (-X s)`
- `hX : Summable fun s => PhyslibStatisticalMechanics.gibbs X s * X s`
- `hq : PhyslibStatisticalMechanics.IsProb q`
- `hqX : Summable fun s => q s * X s`
- `hm : ∑' (s : S), q s * X s ≤ ∑' (s : S), PhyslibStatisticalMechanics.gibbs X s * X s`

### `PhyslibStatisticalMechanics.eq_gibbs_of_entropy_ge`

**The Gibbs weights are the only maximum.**

```lean
theorem PhyslibStatisticalMechanics.eq_gibbs_of_entropy_ge.{u_1} {S : Type u_1} {X : S → ℝ} [Nonempty S]
  (hZ : Summable fun s => Real.exp (-X s))
  (hX : Summable fun s => PhyslibStatisticalMechanics.gibbs X s * X s) {q : S → ℝ}
  (hq : PhyslibStatisticalMechanics.IsProb q) (hqX : Summable fun s => q s * X s)
  (hm : ∑' (s : S), q s * X s ≤ ∑' (s : S), PhyslibStatisticalMechanics.gibbs X s * X s)
  (hS :
    PhyslibStatisticalMechanics.entropy (PhyslibStatisticalMechanics.gibbs X) ≤
      PhyslibStatisticalMechanics.entropy q) :
  q = PhyslibStatisticalMechanics.gibbs X
```

Hypotheses:

- `[Nonempty S]`
- `hZ : Summable fun s => Real.exp (-X s)`
- `hX : Summable fun s => PhyslibStatisticalMechanics.gibbs X s * X s`
- `hq : PhyslibStatisticalMechanics.IsProb q`
- `hqX : Summable fun s => q s * X s`
- `hm : ∑' (s : S), q s * X s ≤ ∑' (s : S), PhyslibStatisticalMechanics.gibbs X s * X s`
- `hS : PhyslibStatisticalMechanics.entropy (PhyslibStatisticalMechanics.gibbs X) ≤ PhyslibStatisticalMechanics.entropy q`
