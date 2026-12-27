# Euclidean regularity and the Schwarzschild equilibrium temperature

Module `PhyslibStatisticalMechanics.Relativistic.Hawking`, source [`PhyslibStatisticalMechanics/Relativistic/Hawking.lean`](../../../PhyslibStatisticalMechanics/Relativistic/Hawking.lean).

Use G = c = ℏ = k_B = 1. Take the Schwarzschild metric for M > 0, with
static Killing time normalised at infinity, areal radius r and f = 1 − 2M/r.
In the Euclidean radial plane the metric is f dt² + dr²/f. Identify the
imaginary time period with inverse temperature and impose the smooth-origin
condition that circumference divided by proper radius tends to 2π.
We calculate that limit **using the radial metric integral**, and prove
that the condition selects exactly T = 1/(8πM).

The local temperature uses a regular equilibrium bath and the Tolman law.
The proper acceleration divided by 2π is a different calculation. It gives
the flat-space acceleration scale and approaches the local temperature
near the horizon. These statements do not derive particle creation in a
collapsing spacetime or an escaping flux at infinity.

### `PhyslibStatisticalMechanics.Hawking.metric`

The Schwarzschild metric function outside the horizon.

```lean
def PhyslibStatisticalMechanics.Hawking.metric (M r : ℝ) : ℝ
```

Definition:

```lean
def metric (M r : ℝ) := 1 - 2*M/r
```

### `PhyslibStatisticalMechanics.Hawking.surfaceGravity`

Surface gravity with Killing time normalised at infinity.

```lean
def PhyslibStatisticalMechanics.Hawking.surfaceGravity (M : ℝ) : ℝ
```

Definition:

```lean
def surfaceGravity (M : ℝ) := 1/(4*M)
```

### `PhyslibStatisticalMechanics.Hawking.temperature`

Equilibrium temperature in that same time coordinate.

```lean
def PhyslibStatisticalMechanics.Hawking.temperature (M : ℝ) : ℝ
```

Definition:

```lean
def temperature (M : ℝ) := 1/(8*π*M)
```

### `PhyslibStatisticalMechanics.Hawking.positive`

A Schwarzschild hole of positive mass has positive equilibrium temperature.

```lean
theorem PhyslibStatisticalMechanics.Hawking.positive {M : ℝ} (hm : 0 < M) :
  0 < PhyslibStatisticalMechanics.Hawking.temperature M
```

Hypotheses:

- `hm : 0 < M`

### `PhyslibStatisticalMechanics.Hawking.horizon`

The horizon is a simple zero and its outward derivative is twice
the surface gravity.

```lean
theorem PhyslibStatisticalMechanics.Hawking.horizon {M : ℝ} (hm : 0 < M) :
  PhyslibStatisticalMechanics.Hawking.metric M (2 * M) = 0 ∧
    HasDerivAt (PhyslibStatisticalMechanics.Hawking.metric M)
        (2 * PhyslibStatisticalMechanics.Hawking.surfaceGravity M) (2 * M) ∧
      0 < PhyslibStatisticalMechanics.Hawking.surfaceGravity M
```

Hypotheses:

- `hm : 0 < M`

### `PhyslibStatisticalMechanics.Hawking.radius`

The radial change of coordinates that removes the coordinate singularity
from the radial metric coefficient. The true proper radius differs from ρ.

```lean
def PhyslibStatisticalMechanics.Hawking.radius (M ρ : ℝ) : ℝ
```

Definition:

```lean
def radius (M ρ : ℝ) : ℝ := 2*M + ρ^2/(8*M)
```

### `PhyslibStatisticalMechanics.Hawking.stretch`

Proper distance per unit ρ on a ray of constant Euclidean time.

```lean
def PhyslibStatisticalMechanics.Hawking.stretch (M ρ : ℝ) : ℝ
```

Definition:

```lean
def stretch (M ρ : ℝ) : ℝ := √(1 + (ρ/(4*M))^2)
```

### `PhyslibStatisticalMechanics.Hawking.radial_clock`

A point with positive ρ lies outside the horizon and has this exact lapse.

```lean
theorem PhyslibStatisticalMechanics.Hawking.radial_clock {M ρ : ℝ} (hm : 0 < M) (hρ : 0 < ρ) :
  2 * M < PhyslibStatisticalMechanics.Hawking.radius M ρ ∧
    PhyslibStatisticalMechanics.Tolman.clockRate M
        (PhyslibStatisticalMechanics.Hawking.radius M ρ) =
      ρ * PhyslibStatisticalMechanics.Hawking.surfaceGravity M /
        PhyslibStatisticalMechanics.Hawking.stretch M ρ
```

Hypotheses:

- `hm : 0 < M`
- `hρ : 0 < ρ`

### `PhyslibStatisticalMechanics.Hawking.radial_metric`

Pulling back dr²/f gives the square of the regular radial coefficient.

```lean
theorem PhyslibStatisticalMechanics.Hawking.radial_metric {M ρ : ℝ} (hm : 0 < M) (hρ : 0 < ρ) :
  deriv (PhyslibStatisticalMechanics.Hawking.radius M) ρ ^ 2 /
      PhyslibStatisticalMechanics.Hawking.metric M
        (PhyslibStatisticalMechanics.Hawking.radius M ρ) =
    PhyslibStatisticalMechanics.Hawking.stretch M ρ ^ 2
```

Hypotheses:

- `hm : 0 < M`
- `hρ : 0 < ρ`

### `PhyslibStatisticalMechanics.Hawking.distance`

Proper radius integrated from the tip of the Euclidean section.

```lean
def PhyslibStatisticalMechanics.Hawking.distance (M ρ : ℝ) : ℝ
```

Definition:

```lean
def distance (M ρ : ℝ) := ∫ x in (0 : ℝ)..ρ, stretch M x
```

### `PhyslibStatisticalMechanics.Hawking.distance_limit`

The chosen radial coordinate agrees with proper distance to first order.

```lean
theorem PhyslibStatisticalMechanics.Hawking.distance_limit (M : ℝ) :
  Filter.Tendsto (fun ρ => PhyslibStatisticalMechanics.Hawking.distance M ρ / ρ)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)
```

### `PhyslibStatisticalMechanics.Hawking.cone_limit`

The limiting circumference-to-radius ratio is period times surface gravity.

```lean
theorem PhyslibStatisticalMechanics.Hawking.cone_limit {M : ℝ} (hm : 0 < M) (P : ℝ) :
  Filter.Tendsto
    (fun ρ =>
      P *
          PhyslibStatisticalMechanics.Tolman.clockRate M
            (PhyslibStatisticalMechanics.Hawking.radius M ρ) /
        PhyslibStatisticalMechanics.Hawking.distance M ρ)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds (P * PhyslibStatisticalMechanics.Hawking.surfaceGravity M))
```

Hypotheses:

- `hm : 0 < M`

### `PhyslibStatisticalMechanics.Hawking.regular_iff`

Euclidean regularity with period 1/T fixes a unique positive
temperature. Both the geometric condition and the temperature are explicit.

```lean
theorem PhyslibStatisticalMechanics.Hawking.regular_iff {M T : ℝ} (hm : 0 < M) (ht : 0 < T) :
  Filter.Tendsto
      (fun ρ =>
        1 / T *
            PhyslibStatisticalMechanics.Tolman.clockRate M
              (PhyslibStatisticalMechanics.Hawking.radius M ρ) /
          PhyslibStatisticalMechanics.Hawking.distance M ρ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * Real.pi)) ↔
    T = PhyslibStatisticalMechanics.Hawking.temperature M
```

Hypotheses:

- `hm : 0 < M`
- `ht : 0 < T`

### `PhyslibStatisticalMechanics.Hawking.reference`

The same temperature is the Rindler reference value at the surface
gravity of the horizon.

```lean
theorem PhyslibStatisticalMechanics.Hawking.reference (M : ℝ) :
  PhyslibStatisticalMechanics.Hawking.temperature M =
    PhyslibStatisticalMechanics.Rindler.reference
      (PhyslibStatisticalMechanics.Hawking.surfaceGravity M)
```

### `PhyslibStatisticalMechanics.Hawking.localTemperature`

Tolman temperature of a static equilibrium bath outside the horizon.

```lean
def PhyslibStatisticalMechanics.Hawking.localTemperature (M r : ℝ) : ℝ
```

Definition:

```lean
def localTemperature (M r : ℝ) : ℝ := temperature M / clockRate M r
```

### `PhyslibStatisticalMechanics.Hawking.acceleration`

Proper acceleration of a supported observer at areal radius r.

```lean
def PhyslibStatisticalMechanics.Hawking.acceleration (M r : ℝ) : ℝ
```

Definition:

```lean
def acceleration (M r : ℝ) : ℝ := M / (r^2 * clockRate M r)
```

### `PhyslibStatisticalMechanics.Hawking.clock_deriv`

The proper radial derivative of log N equals dN/dr because dℓ = dr/N.
Both expressions give the same acceleration.

```lean
theorem PhyslibStatisticalMechanics.Hawking.clock_deriv {M r : ℝ} (hm : 0 < M) (hr : 2 * M < r) :
  HasDerivAt (PhyslibStatisticalMechanics.Tolman.clockRate M)
      (PhyslibStatisticalMechanics.Hawking.acceleration M r) r ∧
    PhyslibStatisticalMechanics.Tolman.clockRate M r *
        deriv (fun s => Real.log (PhyslibStatisticalMechanics.Tolman.clockRate M s)) r =
      PhyslibStatisticalMechanics.Hawking.acceleration M r
```

Hypotheses:

- `hm : 0 < M`
- `hr : 2 * M < r`

### `PhyslibStatisticalMechanics.Hawking.occupation`

Both the supported clock and the mode energy are redshifted by N.
The same mode has the same Bose occupation in the local and Killing
descriptions. We assume zero chemical potential and no greybody filtering.

```lean
theorem PhyslibStatisticalMechanics.Hawking.occupation {M r : ℝ} (hm : 0 < M) (hr : 2 * M < r) {E : ℝ}
  (he : 0 < E) :
  PhyslibStatisticalMechanics.Tolman.clockRate M r *
        PhyslibStatisticalMechanics.Hawking.localTemperature M r =
      PhyslibStatisticalMechanics.Hawking.temperature M ∧
    PhyslibStatisticalMechanics.QuantumModes.bose
          (E / PhyslibStatisticalMechanics.Tolman.clockRate M r /
            PhyslibStatisticalMechanics.Hawking.localTemperature M r) =
        PhyslibStatisticalMechanics.QuantumModes.bose
          (E / PhyslibStatisticalMechanics.Hawking.temperature M) ∧
      0 <
        PhyslibStatisticalMechanics.QuantumModes.bose
          (E / PhyslibStatisticalMechanics.Hawking.temperature M)
```

Hypotheses:

- `hm : 0 < M`
- `hr : 2 * M < r`
- `he : 0 < E`

### `PhyslibStatisticalMechanics.Hawking.acceleration_ratio`

At finite exterior radius the flat-space acceleration scale is strictly
below the local Tolman temperature. Their ratio is (2M/r)².

```lean
theorem PhyslibStatisticalMechanics.Hawking.acceleration_ratio {M r : ℝ} (hm : 0 < M) (hr : 2 * M < r) :
  PhyslibStatisticalMechanics.Rindler.temperature
          (PhyslibStatisticalMechanics.Hawking.acceleration M r) /
        PhyslibStatisticalMechanics.Hawking.localTemperature M r =
      (2 * M / r) ^ 2 ∧
    PhyslibStatisticalMechanics.Rindler.temperature
        (PhyslibStatisticalMechanics.Hawking.acceleration M r) <
      PhyslibStatisticalMechanics.Hawking.localTemperature M r
```

Hypotheses:

- `hm : 0 < M`
- `hr : 2 * M < r`

### `PhyslibStatisticalMechanics.Hawking.near_horizon`

Approaching the horizon, the acceleration scale becomes asymptotically
equal to the local temperature. Both quantities individually diverge.

```lean
theorem PhyslibStatisticalMechanics.Hawking.near_horizon {M : ℝ} (hm : 0 < M) :
  Filter.Tendsto
    (fun r =>
      PhyslibStatisticalMechanics.Rindler.temperature
          (PhyslibStatisticalMechanics.Hawking.acceleration M r) /
        PhyslibStatisticalMechanics.Hawking.localTemperature M r)
    (nhdsWithin (2 * M) (Set.Ioi (2 * M))) (nhds 1)
```

Hypotheses:

- `hm : 0 < M`

### `PhyslibStatisticalMechanics.Hawking.diverges`

The divergence of the local temperature occurs only as a limit of
supported clocks. There is no static observer on the horizon.

```lean
theorem PhyslibStatisticalMechanics.Hawking.diverges {M : ℝ} (hm : 0 < M) :
  Filter.Tendsto (PhyslibStatisticalMechanics.Hawking.localTemperature M)
    (nhdsWithin (2 * M) (Set.Ioi (2 * M))) Filter.atTop
```

Hypotheses:

- `hm : 0 < M`

### `PhyslibStatisticalMechanics.Hawking.difference_limit`

Even the absolute difference of the two divergent temperatures tends
to zero at the horizon.

```lean
theorem PhyslibStatisticalMechanics.Hawking.difference_limit {M : ℝ} (hm : 0 < M) :
  Filter.Tendsto
    (fun r =>
      PhyslibStatisticalMechanics.Hawking.localTemperature M r -
        PhyslibStatisticalMechanics.Rindler.temperature
          (PhyslibStatisticalMechanics.Hawking.acceleration M r))
    (nhdsWithin (2 * M) (Set.Ioi (2 * M))) (nhds 0)
```

Hypotheses:

- `hm : 0 < M`

### `PhyslibStatisticalMechanics.Hawking.surface_limit`

The redshifted acceleration of a supported observer tends to the
surface gravity as the radius decreases to 2M.

```lean
theorem PhyslibStatisticalMechanics.Hawking.surface_limit {M : ℝ} (hm : 0 < M) :
  Filter.Tendsto
    (fun r =>
      PhyslibStatisticalMechanics.Tolman.clockRate M r *
        PhyslibStatisticalMechanics.Hawking.acceleration M r)
    (nhdsWithin (2 * M) (Set.Ioi (2 * M)))
    (nhds (PhyslibStatisticalMechanics.Hawking.surfaceGravity M))
```

Hypotheses:

- `hm : 0 < M`
