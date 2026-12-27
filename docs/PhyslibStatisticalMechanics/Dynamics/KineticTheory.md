# Kinetic pressure and mean free paths

Module `PhyslibStatisticalMechanics.Dynamics.KineticTheory`, source [`PhyslibStatisticalMechanics/Dynamics/KineticTheory.lean`](../../../PhyslibStatisticalMechanics/Dynamics/KineticTheory.lean).

A particle in a box moves freely between elastic wall impacts. For a
wall of area A a distance L from its opposite, the impulse magnitude is
2m|u| and the return frequency is |u|/(2L) for normal velocity u.
We average the directional pressures to obtain the scalar pressure.
For the thermal calculation we use the Maxwell speed law in the rest frame.

Collision rates use the dilute-gas swept-volume approximation, with
number density n and velocity-independent cross section σ. The fixed
target model takes independent trials to the constant hazard limit. For
moving identical particles we specify the relative speed density, using
the Maxwell parameter for reduced mass. The resulting mean distance per
collision is a ratio of ensemble rates. There is no assumption that
flight times conditional on every speed have the same mean.

### `PhyslibStatisticalMechanics.KineticTheory.wall`

Time-averaged pressure on one wall due to one particle.

```lean
def PhyslibStatisticalMechanics.KineticTheory.wall (m L A u : ℝ) : ℝ
```

Definition:

```lean
def wall (m L A u : ℝ) := (2*m*|u|) * (|u|/(2*L)) / A
```

### `PhyslibStatisticalMechanics.KineticTheory.wall_momentum`

Pressure times volume equals twice the normal kinetic energy.
A parallel trajectory gives zero pressure.

```lean
theorem PhyslibStatisticalMechanics.KineticTheory.wall_momentum (m u : ℝ) {L A : ℝ} (hl : 0 < L)
  (ha : 0 < A) : PhyslibStatisticalMechanics.KineticTheory.wall m L A u * (L * A) = m * u ^ 2
```

Hypotheses:

- `hl : 0 < L`
- `ha : 0 < A`

### `PhyslibStatisticalMechanics.KineticTheory.average_wall`

A box of volume V may have unequal edge lengths. Mean pressure
over the axes times V equals twice the kinetic energy divided by d.

```lean
theorem PhyslibStatisticalMechanics.KineticTheory.average_wall {d : ℕ} (_hd : 0 < d) (m : ℝ)
  (L A u : Fin d → ℝ) (V : ℝ) (hl : ∀ (i : Fin d), 0 < L i) (ha : ∀ (i : Fin d), 0 < A i)
  (hV : ∀ (i : Fin d), L i * A i = V) :
  (∑ i, PhyslibStatisticalMechanics.KineticTheory.wall m (L i) (A i) (u i)) / ↑d * V =
    m / ↑d * ∑ i, u i ^ 2
```

Hypotheses:

- `_hd : 0 < d`
- `hl : ∀ (i : Fin d), 0 < L i`
- `ha : ∀ (i : Fin d), 0 < A i`
- `hV : ∀ (i : Fin d), L i * A i = V`

### `PhyslibStatisticalMechanics.KineticTheory.thermalPressure`

Number density times average momentum flux in d dimensions for a
Maxwell speed distribution with Gaussian parameter a.

```lean
def PhyslibStatisticalMechanics.KineticTheory.thermalPressure (d : ℕ) (n m a : ℝ) : ℝ
```

Definition:

```lean
def thermalPressure (d : ℕ) (n m a : ℝ) :=
  n * (m / d) * ∫ v in Ioi (0 : ℝ), v^2 * Maxwell.speedDensity d a v
```

### `PhyslibStatisticalMechanics.KineticTheory.maxwell_pressure`

The Maxwell average of the scalar pressure gives the ideal equation of
state in every positive dimension. n is the number of particles per volume.

```lean
theorem PhyslibStatisticalMechanics.KineticTheory.maxwell_pressure {d : ℕ} (hd : 0 < d) (n : ℝ) {m : ℝ}
  (hm : 0 < m) (kB : BoltzmannConstant) {T : Temperature} (ht : 0 < T.val) :
  PhyslibStatisticalMechanics.KineticTheory.thermalPressure d n m (m / (2 * kB.val * ↑T.val)) =
    n * kB.val * ↑T.val
```

Hypotheses:

- `hd : 0 < d`
- `hm : 0 < m`
- `ht : 0 < T.val`

### `PhyslibStatisticalMechanics.KineticTheory.rate`

Encounters per unit time in the swept-volume model. u is the relative
speed or its mean for a constant cross section.

```lean
def PhyslibStatisticalMechanics.KineticTheory.rate (n σ u : ℝ) : ℝ
```

Definition:

```lean
def rate (n σ u : ℝ) := n*σ*u
```

### `PhyslibStatisticalMechanics.KineticTheory.swept_volume`

The swept-volume model takes the expected encounter count to be
density times swept volume. Its derivative is the encounter rate.

```lean
theorem PhyslibStatisticalMechanics.KineticTheory.swept_volume (n σ u t : ℝ) :
  HasDerivAt (fun s => n * (σ * (u * s))) (PhyslibStatisticalMechanics.KineticTheory.rate n σ u) t
```

### `PhyslibStatisticalMechanics.KineticTheory.survival_limit`

For fixed targets divide the interval t into k independent trials.
Each trial has hit probability equal to number density times the small
swept volume, valid for sufficiently large k and non-negative inputs.
The limiting survival law is exponential.

```lean
theorem PhyslibStatisticalMechanics.KineticTheory.survival_limit (n σ u t : ℝ) :
  Filter.Tendsto (fun k => (1 - n * (σ * (u * t)) / ↑k) ^ k) Filter.atTop
    (nhds (Real.exp (-PhyslibStatisticalMechanics.KineticTheory.rate n σ u * t)))
```

### `PhyslibStatisticalMechanics.KineticTheory.exponential_wait`

The integral of the no-collision probability over positive times is
the mean waiting time for an exponential clock.

```lean
theorem PhyslibStatisticalMechanics.KineticTheory.exponential_wait {ν : ℝ} (h : 0 < ν) :
  ∫ (t : ℝ) in Set.Ioi 0, Real.exp (-ν * t) = 1 / ν
```

Hypotheses:

- `h : 0 < ν`

### `PhyslibStatisticalMechanics.KineticTheory.fixed_path`

Against fixed scatterers, assume a Poisson clock with the swept-volume
rate. Speed times mean waiting time is independent of the incident speed.

```lean
theorem PhyslibStatisticalMechanics.KineticTheory.fixed_path {n σ u : ℝ} (hn : 0 < n) (hs : 0 < σ)
  (hu : 0 < u) :
  u * ∫ (t : ℝ) in Set.Ioi 0, Real.exp (-PhyslibStatisticalMechanics.KineticTheory.rate n σ u * t) =
    1 / (n * σ)
```

Hypotheses:

- `hn : 0 < n`
- `hs : 0 < σ`
- `hu : 0 < u`

### `PhyslibStatisticalMechanics.KineticTheory.meanSpeed`

Maxwell mean speed for Gaussian parameter a.

```lean
def PhyslibStatisticalMechanics.KineticTheory.meanSpeed (d : ℕ) (a : ℝ) : ℝ
```

Definition:

```lean
def meanSpeed (d : ℕ) (a : ℝ) := ∫ v in Ioi (0 : ℝ), v * Maxwell.speedDensity d a v
```

### `PhyslibStatisticalMechanics.KineticTheory.mean_speed_eq`

The mean speed is a ratio of radial partition integrals. Only positive
a gives a probability density and hence a physical mean speed.

```lean
theorem PhyslibStatisticalMechanics.KineticTheory.mean_speed_eq {d : ℕ} (hd : 0 < d) (a : ℝ) :
  PhyslibStatisticalMechanics.KineticTheory.meanSpeed d a =
    PhyslibStatisticalMechanics.Maxwell.radialZ (d + 1) a /
      PhyslibStatisticalMechanics.Maxwell.radialZ d a
```

Hypotheses:

- `hd : 0 < d`

### `PhyslibStatisticalMechanics.KineticTheory.relative_speed`

Halving the Maxwell parameter, as for the relative speed of two
identical particles, multiplies the mean speed by √2.

```lean
theorem PhyslibStatisticalMechanics.KineticTheory.relative_speed {d : ℕ} (hd : 0 < d) {a : ℝ} (ha : 0 < a) :
  PhyslibStatisticalMechanics.KineticTheory.meanSpeed d (a / 2) =
    √2 * PhyslibStatisticalMechanics.KineticTheory.meanSpeed d a
```

Hypotheses:

- `hd : 0 < d`
- `ha : 0 < a`

### `PhyslibStatisticalMechanics.KineticTheory.moving_path`

For a dilute gas with single-particle Maxwell parameter a and relative
speed parameter a/2, distance travelled per unit time divided by collision
frequency yields the standard mean free path for identical particles.

```lean
theorem PhyslibStatisticalMechanics.KineticTheory.moving_path {d : ℕ} (hd : 0 < d) {a n σ : ℝ} (ha : 0 < a)
  (hn : 0 < n) (hs : 0 < σ) :
  PhyslibStatisticalMechanics.KineticTheory.meanSpeed d a /
      PhyslibStatisticalMechanics.KineticTheory.rate n σ
        (PhyslibStatisticalMechanics.KineticTheory.meanSpeed d (a / 2)) =
    1 / (√2 * n * σ)
```

Hypotheses:

- `hd : 0 < d`
- `ha : 0 < a`
- `hn : 0 < n`
- `hs : 0 < σ`
