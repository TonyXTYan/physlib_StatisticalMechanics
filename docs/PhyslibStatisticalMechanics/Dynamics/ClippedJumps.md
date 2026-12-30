# Clipping jump probabilities in a two-state sampler

Module `PhyslibStatisticalMechanics.Dynamics.ClippedJumps`, source [`PhyslibStatisticalMechanics/Dynamics/ClippedJumps.lean`](../../../PhyslibStatisticalMechanics/Dynamics/ClippedJumps.lean).

A trial can support at most the probability of proposing the move and passing
any preliminary acceptance test. Take this capacity as given in each direction.
The realised jump probability is the smaller of the requested probability and
the capacity. The remaining probability stays on the diagonal.

All probabilities refer to one step. Positive current goes from `false` to
`true`. If the intended chain satisfies detailed balance with nonzero flow,
the clipped chain preserves that law exactly when the two directions retain
the same fraction of their requested probabilities.

### `PhyslibStatisticalMechanics.ClippedJumps.chain`

Two rows with forward probability `u` and reverse probability `v`.

```lean
def PhyslibStatisticalMechanics.ClippedJumps.chain (u v : ℝ) (hu : u ∈ Set.Icc 0 1)
  (hv : v ∈ Set.Icc 0 1) : PhyslibStatisticalMechanics.Transition Bool
```

Definition:

```lean
def chain (u v : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    Transition Bool where
  prob i j := if i = j then 1 - (if i then v else u) else (if i then v else u)
  row i := by
    constructor
    · intro j
      cases i <;> cases j
      · exact sub_nonneg.mpr hu.2
      · exact hu.1
      · exact hv.1
      · exact sub_nonneg.mpr hv.2
    · convert hasSum_fintype _ using 1
      rw [Fintype.sum_bool]
      cases i <;> simp <;> ring
```

### `PhyslibStatisticalMechanics.ClippedJumps.clip`

Cap the forward and reverse jumps separately and put all rejections back
on the diagonal. A capacity above one has no effect.

```lean
def PhyslibStatisticalMechanics.ClippedJumps.clip (K : PhyslibStatisticalMechanics.Transition Bool)
  (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : PhyslibStatisticalMechanics.Transition Bool
```

Definition:

```lean
def clip (K : Transition Bool) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : Transition Bool :=
  chain (min (K.prob false true) x) (min (K.prob true false) y)
    ⟨le_min ((K.row false).nonneg true) hx, (min_le_left _ _).trans ((K.row false).le_one true)⟩
    ⟨le_min ((K.row true).nonneg false) hy, (min_le_left _ _).trans ((K.row true).le_one false)⟩
```

### `PhyslibStatisticalMechanics.ClippedJumps.current`

Probability flowing into `true` minus probability flowing out, per step.

```lean
def PhyslibStatisticalMechanics.ClippedJumps.current (K : PhyslibStatisticalMechanics.Transition Bool)
  (p : Bool → ℝ) : ℝ
```

Definition:

```lean
def current (K : Transition Bool) (p : Bool → ℝ) : ℝ :=
  p false * K.prob false true - p true * K.prob true false
```

### `PhyslibStatisticalMechanics.ClippedJumps.change_eq_current`

The current is the one-step change in the mass of the second state.

```lean
theorem PhyslibStatisticalMechanics.ClippedJumps.change_eq_current
  (K : PhyslibStatisticalMechanics.Transition Bool) (p : Bool → ℝ) :
  K.step p true - p true = PhyslibStatisticalMechanics.ClippedJumps.current K p
```

### `PhyslibStatisticalMechanics.ClippedJumps.balance_iff`

With two states there is just one independent detailed balance equation.

```lean
theorem PhyslibStatisticalMechanics.ClippedJumps.balance_iff
  (K : PhyslibStatisticalMechanics.Transition Bool) (p : Bool → ℝ) :
  K.DetailedBalance p ↔ PhyslibStatisticalMechanics.ClippedJumps.current K p = 0
```

### `PhyslibStatisticalMechanics.ClippedJumps.stationary_iff`

For two states, stationarity and zero current are equivalent.

```lean
theorem PhyslibStatisticalMechanics.ClippedJumps.stationary_iff
  (K : PhyslibStatisticalMechanics.Transition Bool) (p : Bool → ℝ) :
  K.step p = p ↔ PhyslibStatisticalMechanics.ClippedJumps.current K p = 0
```

### `PhyslibStatisticalMechanics.ClippedJumps.stationary_mass_iff`

When at least one jump is possible the stationary mass of `true` is
the forward probability divided by the sum of the two jump probabilities.

```lean
theorem PhyslibStatisticalMechanics.ClippedJumps.stationary_mass_iff
  (K : PhyslibStatisticalMechanics.Transition Bool) (p : Bool → ℝ)
  (hp : PhyslibStatisticalMechanics.IsProb p) (h : 0 < K.prob false true + K.prob true false) :
  K.step p = p ↔ p true = K.prob false true / (K.prob false true + K.prob true false)
```

Hypotheses:

- `hp : PhyslibStatisticalMechanics.IsProb p`
- `h : 0 < K.prob false true + K.prob true false`

### `PhyslibStatisticalMechanics.ClippedJumps.clipped_current`

The capped current at any initial weights.

```lean
theorem PhyslibStatisticalMechanics.ClippedJumps.clipped_current
  (K : PhyslibStatisticalMechanics.Transition Bool) (p : Bool → ℝ) {x y : ℝ} (hx : 0 ≤ x)
  (hy : 0 ≤ y) :
  PhyslibStatisticalMechanics.ClippedJumps.current
      (PhyslibStatisticalMechanics.ClippedJumps.clip K x y hx hy) p =
    p false * min (K.prob false true) x - p true * min (K.prob true false) y
```

Hypotheses:

- `hx : 0 ≤ x`
- `hy : 0 ≤ y`

### `PhyslibStatisticalMechanics.ClippedJumps.preserves_iff`

For initially balanced jumps, equal retained fractions preserve balance
even if both jumps are clipped. When the common flow vanishes, any fractions work.

```lean
theorem PhyslibStatisticalMechanics.ClippedJumps.preserves_iff
  (K : PhyslibStatisticalMechanics.Transition Bool) (p : Bool → ℝ) {x y : ℝ} (hx : 0 ≤ x)
  (hy : 0 ≤ y) (balanced : K.DetailedBalance p) {s t : ℝ}
  (forward : min (K.prob false true) x = s * K.prob false true)
  (reverse : min (K.prob true false) y = t * K.prob true false) :
  (PhyslibStatisticalMechanics.ClippedJumps.clip K x y hx hy).DetailedBalance p ↔
    s = t ∨ p false * K.prob false true = 0
```

Hypotheses:

- `hx : 0 ≤ x`
- `hy : 0 ≤ y`
- `balanced : K.DetailedBalance p`
- `forward : min (K.prob false true) x = s * K.prob false true`
- `reverse : min (K.prob true false) y = t * K.prob true false`

### `PhyslibStatisticalMechanics.ClippedJumps.common_cap_counterexample`

A common cap changes the law. The initial jumps are 1/5 and 2/5, balanced
at (2/3, 1/3). Capping both at 3/10 creates a forward current of 1/30 at
that law. The new stationary distribution is (3/5, 2/5).

```lean
theorem PhyslibStatisticalMechanics.ClippedJumps.common_cap_counterexample :
  have K := PhyslibStatisticalMechanics.ClippedJumps.chain (1 / 5) (2 / 5) ⋯ ⋯;
  have L := PhyslibStatisticalMechanics.ClippedJumps.clip K (3 / 10) (3 / 10) ⋯ ⋯;
  have p := fun i => if i = true then 1 / 3 else 2 / 3;
  have q := fun i => if i = true then 2 / 5 else 3 / 5;
  PhyslibStatisticalMechanics.IsProb p ∧
    K.DetailedBalance p ∧
      PhyslibStatisticalMechanics.ClippedJumps.current L p = 1 / 30 ∧
        L.step p ≠ p ∧ PhyslibStatisticalMechanics.IsProb q ∧ L.step q = q
```
