# Maxwell speeds and translational equipartition

Module `PhyslibStatisticalMechanics.Ensembles.Maxwell`, source [`PhyslibStatisticalMechanics/Ensembles/Maxwell.lean`](../../../PhyslibStatisticalMechanics/Ensembles/Maxwell.lean).

## Overview

Assume the classical canonical velocity weight `exp (-a ‖v‖²)` against a translation-invariant
volume, where `a = m / (2 k_B T)`. Radial integration gives the speed distribution. We evaluate
its normalisation and second moment by gamma integrals, without assuming a value of the variance.
The model describes nonrelativistic free motion in the rest frame of the gas.

## Key results

* `speed_average` converts the canonical average of any integrable speed observable to one dimension.
* `mean_square_speed` gives `d / (2a)` in every positive dimension.
* `equipartition` gives mean kinetic energy `d k_B T / 2` with Physlib's temperature and units.

### `PhyslibStatisticalMechanics.Maxwell.radialZ`

Radial partition integral for a velocity space of dimension `d`.

```lean
def PhyslibStatisticalMechanics.Maxwell.radialZ (d : ℕ) (a : ℝ) : ℝ
```

Definition:

```lean
def radialZ (d : ℕ) (a : ℝ) : ℝ :=
  ∫ v in Ioi (0 : ℝ), v ^ (d - 1) * exp (-a * v ^ 2)
```

### `PhyslibStatisticalMechanics.Maxwell.speedDensity`

Maxwell speed density with respect to `dv` on the positive half-line.

```lean
def PhyslibStatisticalMechanics.Maxwell.speedDensity (d : ℕ) (a v : ℝ) : ℝ
```

Definition:

```lean
def speedDensity (d : ℕ) (a v : ℝ) : ℝ :=
  (v ^ (d - 1) * exp (-a * v ^ 2)) / radialZ d a
```

### `PhyslibStatisticalMechanics.Maxwell.radialZ_eq`

The radial Jacobian contributes the power `d - 1`.

```lean
theorem PhyslibStatisticalMechanics.Maxwell.radialZ_eq {d : ℕ} {a : ℝ} (hd : 0 < d) (ha : 0 < a) :
  PhyslibStatisticalMechanics.Maxwell.radialZ d a = a ^ (-↑d / 2) * (1 / 2) * Real.Gamma (↑d / 2)
```

Hypotheses:

- `hd : 0 < d`
- `ha : 0 < a`

### `PhyslibStatisticalMechanics.Maxwell.radialZ_pos`

The partition integral is finite and strictly positive. A failed integral in Lean
would be zero.

```lean
theorem PhyslibStatisticalMechanics.Maxwell.radialZ_pos {d : ℕ} {a : ℝ} (hd : 0 < d) (ha : 0 < a) :
  0 < PhyslibStatisticalMechanics.Maxwell.radialZ d a
```

Hypotheses:

- `hd : 0 < d`
- `ha : 0 < a`

### `PhyslibStatisticalMechanics.Maxwell.speedDensity_nonneg`

Non-negative weights on the support of the speed law.

```lean
theorem PhyslibStatisticalMechanics.Maxwell.speedDensity_nonneg {d : ℕ} {a : ℝ} (hd : 0 < d) (ha : 0 < a)
  {v : ℝ} (hv : 0 ≤ v) : 0 ≤ PhyslibStatisticalMechanics.Maxwell.speedDensity d a v
```

Hypotheses:

- `hd : 0 < d`
- `ha : 0 < a`
- `hv : 0 ≤ v`

### `PhyslibStatisticalMechanics.Maxwell.speedDensity_integral`

The total probability of a positive speed is one.

```lean
theorem PhyslibStatisticalMechanics.Maxwell.speedDensity_integral {d : ℕ} {a : ℝ} (hd : 0 < d)
  (ha : 0 < a) : ∫ (v : ℝ) in Set.Ioi 0, PhyslibStatisticalMechanics.Maxwell.speedDensity d a v = 1
```

Hypotheses:

- `hd : 0 < d`
- `ha : 0 < a`

### `PhyslibStatisticalMechanics.Maxwell.velocity_partition_pos`

The canonical velocity weight has a finite positive integral.

```lean
theorem PhyslibStatisticalMechanics.Maxwell.velocity_partition_pos.{u_1} {a : ℝ} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  [MeasurableSpace E] [BorelSpace E] (μ : MeasureTheory.Measure E) [μ.IsAddHaarMeasure]
  (ha : 0 < a) : 0 < ∫ (v : E), Real.exp (-a * ‖v‖ ^ 2) ∂μ
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[Nontrivial E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `ha : 0 < a`

### `PhyslibStatisticalMechanics.Maxwell.speed_average`

Radial reduction from the unnormalised canonical weight. For positive `a` and an integrable
observable this is an equality of averages. In general it holds for the totalised Bochner
integrals, which take the value zero in the nonintegrable case.

```lean
theorem PhyslibStatisticalMechanics.Maxwell.speed_average.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : MeasureTheory.Measure E) [μ.IsAddHaarMeasure] (a : ℝ) (f : ℝ → ℝ) :
  (∫ (v : E), f ‖v‖ * Real.exp (-a * ‖v‖ ^ 2) ∂μ) / ∫ (v : E), Real.exp (-a * ‖v‖ ^ 2) ∂μ =
    ∫ (r : ℝ) in Set.Ioi 0,
      f r * PhyslibStatisticalMechanics.Maxwell.speedDensity (Module.finrank ℝ E) a r
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[Nontrivial E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`

### `PhyslibStatisticalMechanics.Maxwell.mean_square_speed`

The square of the speed has mean `d / (2a)`.

```lean
theorem PhyslibStatisticalMechanics.Maxwell.mean_square_speed {d : ℕ} {a : ℝ} (hd : 0 < d) (ha : 0 < a) :
  ∫ (v : ℝ) in Set.Ioi 0, v ^ 2 * PhyslibStatisticalMechanics.Maxwell.speedDensity d a v =
    ↑d / (2 * a)
```

Hypotheses:

- `hd : 0 < d`
- `ha : 0 < a`

### `PhyslibStatisticalMechanics.Maxwell.equipartition`

At positive mass and absolute temperature the mean total kinetic energy is
`d k_B T / 2`. In Euclidean space this corresponds to `k_B T / 2` per Cartesian
component by symmetry. The integral here is for the total energy.

```lean
theorem PhyslibStatisticalMechanics.Maxwell.equipartition {d : ℕ} (hd : 0 < d) (kB : BoltzmannConstant)
  (T : Temperature) (hT : 0 < T.val) {m : ℝ} (hm : 0 < m) :
  ∫ (v : ℝ) in Set.Ioi 0,
      m / 2 * v ^ 2 *
        PhyslibStatisticalMechanics.Maxwell.speedDensity d (m / (2 * kB.val * ↑T.val)) v =
    ↑d * kB.val * ↑T.val / 2
```

Hypotheses:

- `hd : 0 < d`
- `hT : 0 < T.val`
- `hm : 0 < m`

### `PhyslibStatisticalMechanics.Maxwell.velocity_equipartition`

Equipartition expressed directly as a ratio of integrals over velocity space.
The kinetic energy is quadratic in the norm and the reference volume is Haar measure.

```lean
theorem PhyslibStatisticalMechanics.Maxwell.velocity_equipartition.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  [MeasurableSpace E] [BorelSpace E] (μ : MeasureTheory.Measure E) [μ.IsAddHaarMeasure]
  (kB : BoltzmannConstant) (T : Temperature) (hT : 0 < T.val) {m : ℝ} (hm : 0 < m) :
  have a := m / (2 * kB.val * ↑T.val);
  (∫ (v : E), m / 2 * ‖v‖ ^ 2 * Real.exp (-a * ‖v‖ ^ 2) ∂μ) /
      ∫ (v : E), Real.exp (-a * ‖v‖ ^ 2) ∂μ =
    ↑(Module.finrank ℝ E) * kB.val * ↑T.val / 2
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[Nontrivial E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hT : 0 < T.val`
- `hm : 0 < m`
