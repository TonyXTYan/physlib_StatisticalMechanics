# The three-dimensional ideal Fermi gas

Module `PhyslibStatisticalMechanics.Ensembles.FermiGas`, source [`PhyslibStatisticalMechanics/Ensembles/FermiGas.lean`](../../../PhyslibStatisticalMechanics/Ensembles/FermiGas.lean).

Assume non-interacting fermions with dispersion E = p²/(2m), degeneracy g
and a continuum of momentum states with g/h³ states per unit spatial and
momentum volume. Here h is Planck's constant. The angular integral in
three dimensions contributes 4π. Surface and finite-size corrections to
this continuum approximation are outside the model.

We derive the density of states, the Fermi energy at number density n and
the pressure from the volume derivative of the ground-state energy. For
the low-temperature limit we keep the chemical potential fixed and let
β = 1/(k_B T) tend to infinity. The limit holds inside the number and
energy integrals, even on their unbounded energy domain.

### `PhyslibStatisticalMechanics.FermiGas.coefficient`

Coefficient A in the number of states per unit volume below E, A E^(3/2).
The degeneracy g includes spin and h denotes Planck's constant.

```lean
def PhyslibStatisticalMechanics.FermiGas.coefficient (g m h : ℝ) : ℝ
```

Definition:

```lean
def coefficient (g m h : ℝ) : ℝ := 4 * π * g / (3 * h^3) * (2*m) ^ (3/2 : ℝ)
```

### `PhyslibStatisticalMechanics.FermiGas.count`

Integrated density of states up to energy E, per unit volume.

```lean
def PhyslibStatisticalMechanics.FermiGas.count (A E : ℝ) : ℝ
```

Definition:

```lean
def count (A E : ℝ) : ℝ := A * E ^ (3/2 : ℝ)
```

### `PhyslibStatisticalMechanics.FermiGas.density`

States per unit volume per unit energy.

```lean
def PhyslibStatisticalMechanics.FermiGas.density (A E : ℝ) : ℝ
```

Definition:

```lean
def density (A E : ℝ) : ℝ := (3/2) * A * √E
```

### `PhyslibStatisticalMechanics.FermiGas.fermiEnergy`

Fermi energy at number density n in the continuum model.

```lean
def PhyslibStatisticalMechanics.FermiGas.fermiEnergy (A n : ℝ) : ℝ
```

Definition:

```lean
def fermiEnergy (A n : ℝ) : ℝ := (n / A) ^ (2/3 : ℝ)
```

### `PhyslibStatisticalMechanics.FermiGas.coefficient_pos`

The density-of-states coefficient is positive for positive degeneracy, mass and Planck constant.

```lean
theorem PhyslibStatisticalMechanics.FermiGas.coefficient_pos {g m h : ℝ} (hg : 0 < g) (hm : 0 < m)
  (hh : 0 < h) : 0 < PhyslibStatisticalMechanics.FermiGas.coefficient g m h
```

Hypotheses:

- `hg : 0 < g`
- `hm : 0 < m`
- `hh : 0 < h`

### `PhyslibStatisticalMechanics.FermiGas.count_eq_momentum_integral`

Integrating the spherical momentum shells gives the cumulative count.
The momentum cut-off √(2mE) corresponds to nonrelativistic dispersion.

```lean
theorem PhyslibStatisticalMechanics.FermiGas.count_eq_momentum_integral {m E : ℝ} (hm : 0 < m) (hE : 0 ≤ E)
  (g h : ℝ) :
  PhyslibStatisticalMechanics.FermiGas.count
      (PhyslibStatisticalMechanics.FermiGas.coefficient g m h) E =
    ∫ (p : ℝ) in 0..√(2 * m * E), 4 * Real.pi * g / h ^ 3 * p ^ 2
```

Hypotheses:

- `hm : 0 < m`
- `hE : 0 ≤ E`

### `PhyslibStatisticalMechanics.FermiGas.count_deriv`

The square-root law follows by differentiating the count. This includes
the band edge, using the indicated real-power extension there.

```lean
theorem PhyslibStatisticalMechanics.FermiGas.count_deriv {E : ℝ} (A : ℝ) (_hE : 0 ≤ E) :
  HasDerivAt (PhyslibStatisticalMechanics.FermiGas.count A)
    (PhyslibStatisticalMechanics.FermiGas.density A E) E
```

Hypotheses:

- `_hE : 0 ≤ E`

### `PhyslibStatisticalMechanics.FermiGas.count_fermiEnergy`

Filling the states through the Fermi energy gives exactly n particles
per volume, including the empty case.

```lean
theorem PhyslibStatisticalMechanics.FermiGas.count_fermiEnergy {A n : ℝ} (hA : 0 < A) (hn : 0 ≤ n) :
  PhyslibStatisticalMechanics.FermiGas.count A
      (PhyslibStatisticalMechanics.FermiGas.fermiEnergy A n) =
    n
```

Hypotheses:

- `hA : 0 < A`
- `hn : 0 ≤ n`

### `PhyslibStatisticalMechanics.FermiGas.fermiEnergy_count`

At non-negative energies the density fixes the Fermi energy uniquely.

```lean
theorem PhyslibStatisticalMechanics.FermiGas.fermiEnergy_count {A E : ℝ} (hA : 0 < A) (hE : 0 ≤ E) :
  PhyslibStatisticalMechanics.FermiGas.fermiEnergy A
      (PhyslibStatisticalMechanics.FermiGas.count A E) =
    E
```

Hypotheses:

- `hA : 0 < A`
- `hE : 0 ≤ E`

### `PhyslibStatisticalMechanics.FermiGas.energy_density`

The ground-state energy per volume is three fifths of the Fermi
energy times the number density.

```lean
theorem PhyslibStatisticalMechanics.FermiGas.energy_density {A n : ℝ} (hA : 0 < A) (hn : 0 ≤ n) :
  ∫ (E : ℝ) in 0..PhyslibStatisticalMechanics.FermiGas.fermiEnergy A n,
      E * PhyslibStatisticalMechanics.FermiGas.density A E =
    3 / 5 * n * PhyslibStatisticalMechanics.FermiGas.fermiEnergy A n
```

Hypotheses:

- `hA : 0 < A`
- `hn : 0 ≤ n`

### `PhyslibStatisticalMechanics.FermiGas.degeneracy_pressure`

Degeneracy pressure from −∂U/∂V at fixed particle number N, with
U = 3N E_F/5. In particular P = 2U/(3V) even at zero temperature.

```lean
theorem PhyslibStatisticalMechanics.FermiGas.degeneracy_pressure {A N V : ℝ} (hA : 0 < A) (hN : 0 < N)
  (hV : 0 < V) :
  -deriv (fun v => 3 / 5 * N * PhyslibStatisticalMechanics.FermiGas.fermiEnergy A (N / v)) V =
    2 / 5 * (N / V) * PhyslibStatisticalMechanics.FermiGas.fermiEnergy A (N / V)
```

Hypotheses:

- `hA : 0 < A`
- `hN : 0 < N`
- `hV : 0 < V`

### `PhyslibStatisticalMechanics.FermiGas.occupation_limit`

Low-temperature limit of a single orbital. An orbital at the fixed
chemical potential remains half occupied.

```lean
theorem PhyslibStatisticalMechanics.FermiGas.occupation_limit (μ E : ℝ) :
  Filter.Tendsto (fun β => PhyslibStatisticalMechanics.QuantumModes.fermi (β * (E - μ)))
    Filter.atTop (nhds (if E < μ then 1 else if E = μ then 1 / 2 else 0))
```

### `PhyslibStatisticalMechanics.FermiGas.weight`

The energy moment integrand, without the density-of-states coefficient.

```lean
def PhyslibStatisticalMechanics.FermiGas.weight (s μ β x : ℝ) : ℝ
```

Definition:

```lean
def weight (s μ β x : ℝ) : ℝ := x ^ s * fermi (β * (x-μ))
```

### `PhyslibStatisticalMechanics.FermiGas.weight_integrable`

Every indicated moment converges at positive temperature, even if μ
is positive and a Boltzmann approximation would fail near the band edge.

```lean
theorem PhyslibStatisticalMechanics.FermiGas.weight_integrable {s β : ℝ} (hs : -1 < s) (μ : ℝ)
  (hβ : 0 < β) :
  MeasureTheory.IntegrableOn (PhyslibStatisticalMechanics.FermiGas.weight s μ β) (Set.Ioi 0)
    MeasureTheory.volume
```

Hypotheses:

- `hs : -1 < s`
- `hβ : 0 < β`

### `PhyslibStatisticalMechanics.FermiGas.moment_limit`

The continuum Fermi integral becomes a sharp cut-off at positive
chemical potential in the zero-temperature limit.

```lean
theorem PhyslibStatisticalMechanics.FermiGas.moment_limit {μ s : ℝ} (hs : -1 < s) (hμ : 0 < μ) :
  Filter.Tendsto
    (fun β => ∫ (x : ℝ) in Set.Ioi 0, PhyslibStatisticalMechanics.FermiGas.weight s μ β x)
    Filter.atTop (nhds (μ ^ (s + 1) / (s + 1)))
```

Hypotheses:

- `hs : -1 < s`
- `hμ : 0 < μ`

### `PhyslibStatisticalMechanics.FermiGas.number_limit`

The low-temperature particle density at fixed chemical potential is
the integrated density of states at μ.

```lean
theorem PhyslibStatisticalMechanics.FermiGas.number_limit {μ : ℝ} (A : ℝ) (hμ : 0 < μ) :
  Filter.Tendsto
    (fun β =>
      ∫ (E : ℝ) in Set.Ioi 0,
        PhyslibStatisticalMechanics.FermiGas.density A E *
          PhyslibStatisticalMechanics.QuantumModes.fermi (β * (E - μ)))
    Filter.atTop (nhds (PhyslibStatisticalMechanics.FermiGas.count A μ))
```

Hypotheses:

- `hμ : 0 < μ`

### `PhyslibStatisticalMechanics.FermiGas.energy_limit`

The energy density converges to that of the filled Fermi sphere at μ.

```lean
theorem PhyslibStatisticalMechanics.FermiGas.energy_limit {μ : ℝ} (A : ℝ) (hμ : 0 < μ) :
  Filter.Tendsto
    (fun β =>
      ∫ (E : ℝ) in Set.Ioi 0,
        E * PhyslibStatisticalMechanics.FermiGas.density A E *
          PhyslibStatisticalMechanics.QuantumModes.fermi (β * (E - μ)))
    Filter.atTop (nhds (3 / 5 * PhyslibStatisticalMechanics.FermiGas.count A μ * μ))
```

Hypotheses:

- `hμ : 0 < μ`
