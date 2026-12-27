# Einstein and Debye heat capacities

Module `PhyslibStatisticalMechanics.Ensembles.SolidHeat`, source [`PhyslibStatisticalMechanics/Ensembles/SolidHeat.lean`](../../../PhyslibStatisticalMechanics/Ensembles/SolidHeat.lean).

At fixed volume we treat the vibrational modes as independent oscillators of
temperature-independent frequency. Divide the heat capacity per atom by k_B.
An oscillator has energy gap k_B θ, so its dimensionless gap x is θ/T.

In the Einstein model all three modes per atom have the same θ. The Debye
continuum instead takes the reduced density 9u² du for frequencies u in (0,1)
in units of the cut-off. Both give three modes per atom. We sum single-mode
heat capacities as the model definition. No interchange of a derivative with
an integral or lattice derivation of the density of states is assumed.

### `PhyslibStatisticalMechanics.SolidHeat.modeCapacity`

Single oscillator heat capacity in units of k_B at dimensionless gap x > 0.

```lean
def PhyslibStatisticalMechanics.SolidHeat.modeCapacity (x : ℝ) : ℝ
```

Definition:

```lean
def modeCapacity (x : ℝ) := x^2 * (exp x / (exp x - 1)^2)
```

### `PhyslibStatisticalMechanics.SolidHeat.capacity_fluctuation`

This same capacity is obtained from the Bose occupation variance.

```lean
theorem PhyslibStatisticalMechanics.SolidHeat.capacity_fluctuation {x : ℝ} (hx : 0 < x) :
  HasSum
    (fun n =>
      PhyslibStatisticalMechanics.QuantumModes.boseLaw x n *
          (↑n - PhyslibStatisticalMechanics.QuantumModes.bose x) ^ 2 *
        x ^ 2)
    (PhyslibStatisticalMechanics.SolidHeat.modeCapacity x)
```

Hypotheses:

- `hx : 0 < x`

### `PhyslibStatisticalMechanics.SolidHeat.capacity_derivative`

Differentiate the oscillator mean energy divided by k_B, omitting any
constant ground energy. The gap and the temperature are positive.

```lean
theorem PhyslibStatisticalMechanics.SolidHeat.capacity_derivative {θ T : ℝ} (hθ : 0 < θ) (hT : 0 < T) :
  HasDerivAt (fun t => θ * PhyslibStatisticalMechanics.QuantumModes.bose (θ / t))
    (PhyslibStatisticalMechanics.SolidHeat.modeCapacity (θ / T)) T
```

Hypotheses:

- `hθ : 0 < θ`
- `hT : 0 < T`

### `PhyslibStatisticalMechanics.SolidHeat.mode_classical`

The classical limit gives one unit of heat capacity per mode.

```lean
theorem PhyslibStatisticalMechanics.SolidHeat.mode_classical :
  Filter.Tendsto PhyslibStatisticalMechanics.SolidHeat.modeCapacity (nhdsWithin 0 (Set.Ioi 0))
    (nhds 1)
```

### `PhyslibStatisticalMechanics.SolidHeat.mode_frozen_ratio`

Leading low-temperature asymptotic for the Einstein mode.

```lean
theorem PhyslibStatisticalMechanics.SolidHeat.mode_frozen_ratio :
  Filter.Tendsto
    (fun x => PhyslibStatisticalMechanics.SolidHeat.modeCapacity x / (x ^ 2 * Real.exp (-x)))
    Filter.atTop (nhds 1)
```

### `PhyslibStatisticalMechanics.SolidHeat.einstein`

The Einstein heat capacity per atom divided by k_B.

```lean
def PhyslibStatisticalMechanics.SolidHeat.einstein (θ T : ℝ) : ℝ
```

Definition:

```lean
def einstein (θ T : ℝ) := 3 * modeCapacity (θ/T)
```

### `PhyslibStatisticalMechanics.SolidHeat.einstein_classical`

Dulong–Petit limit at high temperature in the Einstein model.

```lean
theorem PhyslibStatisticalMechanics.SolidHeat.einstein_classical {θ : ℝ} (hθ : 0 < θ) :
  Filter.Tendsto (PhyslibStatisticalMechanics.SolidHeat.einstein θ) Filter.atTop (nhds 3)
```

Hypotheses:

- `hθ : 0 < θ`

### `PhyslibStatisticalMechanics.SolidHeat.einstein_low`

Einstein heat capacity vanishes at zero temperature.

```lean
theorem PhyslibStatisticalMechanics.SolidHeat.einstein_low {θ : ℝ} (hθ : 0 < θ) :
  Filter.Tendsto (PhyslibStatisticalMechanics.SolidHeat.einstein θ) (nhdsWithin 0 (Set.Ioi 0))
    (nhds 0)
```

Hypotheses:

- `hθ : 0 < θ`

### `PhyslibStatisticalMechanics.SolidHeat.density`

Weight for the Debye integral after rescaling the frequency by k_B T/h.

```lean
def PhyslibStatisticalMechanics.SolidHeat.density (x : ℝ) : ℝ
```

Definition:

```lean
def density (x : ℝ) := x^2 * modeCapacity x
```

### `PhyslibStatisticalMechanics.SolidHeat.debye_integral`

The complete Debye integral is 4π⁴/15, evaluated by positive terms.

```lean
theorem PhyslibStatisticalMechanics.SolidHeat.debye_integral :
  ∫ (x : ℝ) in Set.Ioi 0, PhyslibStatisticalMechanics.SolidHeat.density x = 4 * Real.pi ^ 4 / 15
```

### `PhyslibStatisticalMechanics.SolidHeat.debye`

Per atom in units of k_B. Here θ is the Debye temperature and the
upper limit θ/T is the maximum mode energy divided by k_B T.

```lean
def PhyslibStatisticalMechanics.SolidHeat.debye (θ T : ℝ) : ℝ
```

Definition:

```lean
def debye (θ T : ℝ) := 9 * (T/θ)^3 * ∫ x in (0 : ℝ)..θ/T, density x
```

### `PhyslibStatisticalMechanics.SolidHeat.mode_count`

The assumed quadratic density of states counts three modes per atom.

```lean
theorem PhyslibStatisticalMechanics.SolidHeat.mode_count : ∫ (u : ℝ) in 0..1, 9 * u ^ 2 = 3
```

### `PhyslibStatisticalMechanics.SolidHeat.debye_modes`

Integrating the oscillator capacities over fractional frequency u gives
the Debye expression with the dimensionless cut-off θ/T.

```lean
theorem PhyslibStatisticalMechanics.SolidHeat.debye_modes {θ T : ℝ} (hθ : 0 < θ) (hT : 0 < T) :
  ∫ (u : ℝ) in 0..1, 9 * u ^ 2 * PhyslibStatisticalMechanics.SolidHeat.modeCapacity (θ * u / T) =
    PhyslibStatisticalMechanics.SolidHeat.debye θ T
```

Hypotheses:

- `hθ : 0 < θ`
- `hT : 0 < T`

### `PhyslibStatisticalMechanics.SolidHeat.debye_low`

Exact cubic low-temperature law in the Debye model.

```lean
theorem PhyslibStatisticalMechanics.SolidHeat.debye_low {θ : ℝ} (hθ : 0 < θ) :
  Filter.Tendsto (fun t => PhyslibStatisticalMechanics.SolidHeat.debye θ t / (t / θ) ^ 3)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds (12 * Real.pi ^ 4 / 5))
```

Hypotheses:

- `hθ : 0 < θ`

### `PhyslibStatisticalMechanics.SolidHeat.debye_classical`

Dulong–Petit limit at high temperature in the Debye continuum.

```lean
theorem PhyslibStatisticalMechanics.SolidHeat.debye_classical {θ : ℝ} (hθ : 0 < θ) :
  Filter.Tendsto (PhyslibStatisticalMechanics.SolidHeat.debye θ) Filter.atTop (nhds 3)
```

Hypotheses:

- `hθ : 0 < θ`
