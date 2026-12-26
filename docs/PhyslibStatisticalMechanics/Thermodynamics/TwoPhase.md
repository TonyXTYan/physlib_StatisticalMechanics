# A first-order transition in a constrained two-phase model

Module `PhyslibStatisticalMechanics.Thermodynamics.TwoPhase`, source [`PhyslibStatisticalMechanics/Thermodynamics/TwoPhase.lean`](../../../PhyslibStatisticalMechanics/Thermodynamics/TwoPhase.lean).

There are exactly two allowed configurations at size `n`. Every spin is up, or
every spin is down. Their dimensionless energies are `-n h` and `n h` in reduced
field `h`. Domain walls are forbidden. This is an exactly solvable model of phase
selection, with no claim about a finite-coupling Ising critical temperature.

The reduced pressure is differentiable for every positive finite size. It converges
uniformly to `|h|`, whose one-sided derivatives disagree at coexistence. The
magnetisation stays zero at zero field for every size, yet any fixed positive
(negative) field selects the positive (negative) phase as the size grows.

### `PhyslibStatisticalMechanics.TwoPhase.partition`

Canonical sum of the two pure-phase weights.

```lean
def PhyslibStatisticalMechanics.TwoPhase.partition (n : ℕ) (h : ℝ) : ℝ
```

Definition:

```lean
def partition (n : ℕ) (h : ℝ) : ℝ := exp (n * h) + exp (-(n * h))
```

### `PhyslibStatisticalMechanics.TwoPhase.pressure`

Log partition sum per spin, in units of thermal energy.

```lean
def PhyslibStatisticalMechanics.TwoPhase.pressure (n : ℕ) (h : ℝ) : ℝ
```

Definition:

```lean
def pressure (n : ℕ) (h : ℝ) : ℝ := log (partition n h) / n
```

### `PhyslibStatisticalMechanics.TwoPhase.magnetisation`

Expected signed magnetisation per spin.

```lean
def PhyslibStatisticalMechanics.TwoPhase.magnetisation (n : ℕ) (h : ℝ) : ℝ
```

Definition:

```lean
def magnetisation (n : ℕ) (h : ℝ) : ℝ :=
  (exp (n * h) - exp (-(n * h))) / partition n h
```

### `PhyslibStatisticalMechanics.TwoPhase.partition_pos`

Each finite system has a well-defined mean magnetisation at every field.

```lean
theorem PhyslibStatisticalMechanics.TwoPhase.partition_pos (n : ℕ) (h : ℝ) :
  0 < PhyslibStatisticalMechanics.TwoPhase.partition n h
```

### `PhyslibStatisticalMechanics.TwoPhase.zero_field`

Spin reversal at coexistence.

```lean
theorem PhyslibStatisticalMechanics.TwoPhase.zero_field (n : ℕ) :
  PhyslibStatisticalMechanics.TwoPhase.magnetisation n 0 = 0
```

### `PhyslibStatisticalMechanics.TwoPhase.pressure_response`

For every finite nonempty system the derivative of reduced pressure is
the expected magnetisation, even at zero field.

```lean
theorem PhyslibStatisticalMechanics.TwoPhase.pressure_response {n : ℕ} (hn : 0 < n) (h : ℝ) :
  HasDerivAt (PhyslibStatisticalMechanics.TwoPhase.pressure n)
    (PhyslibStatisticalMechanics.TwoPhase.magnetisation n h) h
```

Hypotheses:

- `hn : 0 < n`

### `PhyslibStatisticalMechanics.TwoPhase.zero_field_susceptibility`

The slope of the magnetisation at zero field equals the system size.
This susceptibility diverges even though every finite-size slope exists.

```lean
theorem PhyslibStatisticalMechanics.TwoPhase.zero_field_susceptibility (n : ℕ) :
  HasDerivAt (PhyslibStatisticalMechanics.TwoPhase.magnetisation n) (↑n) 0
```

### `PhyslibStatisticalMechanics.TwoPhase.pressure_bounds`

A field-independent finite-size error bound on the thermodynamic pressure.

```lean
theorem PhyslibStatisticalMechanics.TwoPhase.pressure_bounds {n : ℕ} (hn : 0 < n) (h : ℝ) :
  |h| ≤ PhyslibStatisticalMechanics.TwoPhase.pressure n h ∧
    PhyslibStatisticalMechanics.TwoPhase.pressure n h ≤ |h| + Real.log 2 / ↑n
```

Hypotheses:

- `hn : 0 < n`

### `PhyslibStatisticalMechanics.TwoPhase.pressure_uniform`

The thermodynamic pressure converges uniformly over *all* fields, including zero.

```lean
theorem PhyslibStatisticalMechanics.TwoPhase.pressure_uniform :
  TendstoUniformly PhyslibStatisticalMechanics.TwoPhase.pressure abs Filter.atTop
```

### `PhyslibStatisticalMechanics.TwoPhase.pressure_limit`

The pointwise pressure limit, including at coexistence.

```lean
theorem PhyslibStatisticalMechanics.TwoPhase.pressure_limit (h : ℝ) :
  Filter.Tendsto (fun n => PhyslibStatisticalMechanics.TwoPhase.pressure n h) Filter.atTop
    (nhds |h|)
```

### `PhyslibStatisticalMechanics.TwoPhase.susceptibility_diverges`

No finite thermodynamic limit for the susceptibility at coexistence.

```lean
theorem PhyslibStatisticalMechanics.TwoPhase.susceptibility_diverges :
  Filter.Tendsto (fun n => deriv (PhyslibStatisticalMechanics.TwoPhase.magnetisation n) 0)
    Filter.atTop Filter.atTop
```

### `PhyslibStatisticalMechanics.TwoPhase.first_order_transition`

The limiting pressure, unlike every finite pressure, has no derivative at zero.
Stating this for any pointwise limit makes the identification with `|h|` explicit.

```lean
theorem PhyslibStatisticalMechanics.TwoPhase.first_order_transition {P : ℝ → ℝ}
  (hP :
    ∀ (h : ℝ),
      Filter.Tendsto (fun n => PhyslibStatisticalMechanics.TwoPhase.pressure n h) Filter.atTop
        (nhds (P h))) :
  ¬DifferentiableAt ℝ P 0
```

Hypotheses:

- `hP : ∀ (h : ℝ), Filter.Tendsto (fun n => PhyslibStatisticalMechanics.TwoPhase.pressure n h) Filter.atTop (nhds (P h))`

### `PhyslibStatisticalMechanics.TwoPhase.positive_phase`

A positive field selects the positive phase.

```lean
theorem PhyslibStatisticalMechanics.TwoPhase.positive_phase {h : ℝ} (hh : 0 < h) :
  Filter.Tendsto (fun n => PhyslibStatisticalMechanics.TwoPhase.magnetisation n h) Filter.atTop
    (nhds 1)
```

Hypotheses:

- `hh : 0 < h`

### `PhyslibStatisticalMechanics.TwoPhase.negative_phase`

A negative field selects the negative phase.

```lean
theorem PhyslibStatisticalMechanics.TwoPhase.negative_phase {h : ℝ} (hh : h < 0) :
  Filter.Tendsto (fun n => PhyslibStatisticalMechanics.TwoPhase.magnetisation n h) Filter.atTop
    (nhds (-1))
```

Hypotheses:

- `hh : h < 0`
