# The free photon gas in angular frequency

Module `PhyslibStatisticalMechanics.Fields.PhotonGas`, source [`PhyslibStatisticalMechanics/Fields/PhotonGas.lean`](../../../PhyslibStatisticalMechanics/Fields/PhotonGas.lean).

Use ℏ = c = k_B = 1 and zero chemical potential. Assume two transverse
polarisations, one continuum state per (2π)³ of momentum-space volume
per polarisation and unit spatial volume, and independent thermal modes
with no vacuum energy. The volume of the momentum ball gives the density
of states. The integrated energy, photon number, entropy and fluctuations
follow from the Bose law. Isotropy determines pressure and the outward
flux through an aperture.

Here ω is angular frequency and also the photon energy. Ordinary frequency
ν uses h = 2π in these units. The density per unit ω differs from the
density per unit ν. At zero frequency the spectra use their limits, even
though no normalised zero-gap Bose mode exists.

### `PhyslibStatisticalMechanics.PhotonGas.modeCount`

Continuum number of modes up to ω per physical volume.

```lean
def PhyslibStatisticalMechanics.PhotonGas.modeCount (ω : ℝ) : ℝ
```

Definition:

```lean
def modeCount (ω : ℝ) :=
  2 * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) ω)).toReal / (2*π)^3
```

### `PhyslibStatisticalMechanics.PhotonGas.density`

Mode density per unit angular frequency and volume.

```lean
def PhyslibStatisticalMechanics.PhotonGas.density (ω : ℝ) : ℝ
```

Definition:

```lean
def density (ω : ℝ) := ω^2 / π^2
```

### `PhyslibStatisticalMechanics.PhotonGas.numberSpectrum`

Number spectrum of the two photon polarisations.

```lean
def PhyslibStatisticalMechanics.PhotonGas.numberSpectrum (T ω : ℝ) : ℝ
```

Definition:

```lean
def numberSpectrum (T ω : ℝ) := density ω * bose (ω/T)
```

### `PhyslibStatisticalMechanics.PhotonGas.spectrum`

Thermal energy spectrum.

```lean
def PhyslibStatisticalMechanics.PhotonGas.spectrum (T ω : ℝ) : ℝ
```

Definition:

```lean
def spectrum (T ω : ℝ) := ω * numberSpectrum T ω
```

### `PhyslibStatisticalMechanics.PhotonGas.number`

Photon number per volume.

```lean
def PhyslibStatisticalMechanics.PhotonGas.number (T : ℝ) : ℝ
```

Definition:

```lean
def number (T : ℝ) := ∫ ω in Ioi 0, numberSpectrum T ω
```

### `PhyslibStatisticalMechanics.PhotonGas.energy`

Energy per volume.

```lean
def PhyslibStatisticalMechanics.PhotonGas.energy (T : ℝ) : ℝ
```

Definition:

```lean
def energy (T : ℝ) := ∫ ω in Ioi 0, spectrum T ω
```

### `PhyslibStatisticalMechanics.PhotonGas.entropyDensity`

Entropy per volume, from the individual mode entropies.

```lean
def PhyslibStatisticalMechanics.PhotonGas.entropyDensity (T : ℝ) : ℝ
```

Definition:

```lean
def entropyDensity (T : ℝ) :=
  ∫ ω in Ioi 0, density ω * entropy (boseLaw (ω/T))
```

### `PhyslibStatisticalMechanics.PhotonGas.capacity`

Heat capacity per volume, from the individual mode capacities at
fixed volume and fixed mode frequencies.

```lean
def PhyslibStatisticalMechanics.PhotonGas.capacity (T : ℝ) : ℝ
```

Definition:

```lean
def capacity (T : ℝ) := ∫ ω in Ioi 0, density ω * SolidHeat.modeCapacity (ω/T)
```

### `PhyslibStatisticalMechanics.PhotonGas.energyVariance`

Energy variance per volume, summing independent mode variances.

```lean
def PhyslibStatisticalMechanics.PhotonGas.energyVariance (T : ℝ) : ℝ
```

Definition:

```lean
def energyVariance (T : ℝ) :=
  ∫ ω in Ioi 0, density ω * (ω^2 * QuantumGas.variance .boson (ω/T))
```

### `PhyslibStatisticalMechanics.PhotonGas.count_eq`

Two copies of the three-dimensional momentum ball.

```lean
theorem PhyslibStatisticalMechanics.PhotonGas.count_eq {ω : ℝ} (hω : 0 ≤ ω) :
  PhyslibStatisticalMechanics.PhotonGas.modeCount ω = ω ^ 3 / (3 * Real.pi ^ 2)
```

Hypotheses:

- `hω : 0 ≤ ω`

### `PhyslibStatisticalMechanics.PhotonGas.density_derivative`

Differentiating the continuum count recovers the density of states.

```lean
theorem PhyslibStatisticalMechanics.PhotonGas.density_derivative {ω : ℝ} (hω : 0 < ω) :
  HasDerivAt PhyslibStatisticalMechanics.PhotonGas.modeCount
    (PhyslibStatisticalMechanics.PhotonGas.density ω) ω
```

Hypotheses:

- `hω : 0 < ω`

### `PhyslibStatisticalMechanics.PhotonGas.per_angular_frequency`

The angular-frequency spectrum is the ordinary one divided by
dω/dν = 2π, at ν = ω/(2π).

```lean
theorem PhyslibStatisticalMechanics.PhotonGas.per_angular_frequency (T ω : ℝ) :
  PhyslibStatisticalMechanics.PhotonGas.spectrum T ω =
    PhyslibStatisticalMechanics.Radiation.spectrum 1 (2 * Real.pi) 1 T (ω / (2 * Real.pi)) /
      (2 * Real.pi)
```

### `PhyslibStatisticalMechanics.PhotonGas.two_polarisations`

The distributions agree with the massless single-species gas at
positive momentum. The factor two counts the polarisations.

```lean
theorem PhyslibStatisticalMechanics.PhotonGas.two_polarisations {ω : ℝ} (T : ℝ) (hω : 0 < ω) :
  PhyslibStatisticalMechanics.PhotonGas.numberSpectrum T ω =
      2 *
        PhyslibStatisticalMechanics.QuantumGas.number
          PhyslibStatisticalMechanics.QuantumGas.Species.boson T⁻¹ 0 0 ω ∧
    PhyslibStatisticalMechanics.PhotonGas.spectrum T ω =
        2 *
          PhyslibStatisticalMechanics.QuantumGas.energyDensity
            PhyslibStatisticalMechanics.QuantumGas.Species.boson T⁻¹ 0 0 ω ∧
      PhyslibStatisticalMechanics.PhotonGas.spectrum T ω / 3 =
        2 *
          PhyslibStatisticalMechanics.QuantumGas.pressure
            PhyslibStatisticalMechanics.QuantumGas.Species.boson T⁻¹ 0 0 ω
```

Hypotheses:

- `hω : 0 < ω`

### `PhyslibStatisticalMechanics.PhotonGas.two_entropies`

Entropy agrees for the massless gas one positive-frequency mode at
a time, without imposing μ < m at the excluded zero mode.

```lean
theorem PhyslibStatisticalMechanics.PhotonGas.two_entropies {ω T : ℝ} (hT : 0 < T) (hω : 0 < ω) :
  PhyslibStatisticalMechanics.PhotonGas.density ω *
      PhyslibStatisticalMechanics.entropy
        (PhyslibStatisticalMechanics.QuantumModes.boseLaw (ω / T)) =
    2 *
      PhyslibStatisticalMechanics.QuantumGas.entropyDensity
        PhyslibStatisticalMechanics.QuantumGas.Species.boson T⁻¹ 0 0 ω
```

Hypotheses:

- `hT : 0 < T`
- `hω : 0 < ω`

### `PhyslibStatisticalMechanics.PhotonGas.infrared`

The photon number and energy spectra both have a removable zero
at the origin. The mean number of photons in a single mode diverges.

```lean
theorem PhyslibStatisticalMechanics.PhotonGas.infrared {T : ℝ} (hT : 0 < T) :
  Filter.Tendsto (PhyslibStatisticalMechanics.PhotonGas.numberSpectrum T) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) ∧
    Filter.Tendsto (PhyslibStatisticalMechanics.PhotonGas.spectrum T) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0)
```

Hypotheses:

- `hT : 0 < T`

### `PhyslibStatisticalMechanics.PhotonGas.number_eq`

Integrated photon count, proportional to ζ(3) T³.

```lean
theorem PhyslibStatisticalMechanics.PhotonGas.number_eq {T : ℝ} (hT : 0 < T) :
  PhyslibStatisticalMechanics.PhotonGas.number T =
    2 * PhyslibStatisticalMechanics.CosmicRadiation.apery * T ^ 3 / Real.pi ^ 2
```

Hypotheses:

- `hT : 0 < T`

### `PhyslibStatisticalMechanics.PhotonGas.energy_eq`

Stefan–Boltzmann energy density with two polarisations.

```lean
theorem PhyslibStatisticalMechanics.PhotonGas.energy_eq {T : ℝ} (hT : 0 < T) :
  PhyslibStatisticalMechanics.PhotonGas.energy T = Real.pi ^ 2 * T ^ 4 / 15
```

Hypotheses:

- `hT : 0 < T`

### `PhyslibStatisticalMechanics.PhotonGas.mean_energy`

Mean energy per photon, from the independently integrated
energy and number spectra.

```lean
theorem PhyslibStatisticalMechanics.PhotonGas.mean_energy {T : ℝ} (hT : 0 < T) :
  PhyslibStatisticalMechanics.PhotonGas.energy T / PhyslibStatisticalMechanics.PhotonGas.number T =
    Real.pi ^ 4 * T / (30 * PhyslibStatisticalMechanics.CosmicRadiation.apery)
```

Hypotheses:

- `hT : 0 < T`

### `PhyslibStatisticalMechanics.PhotonGas.pressure`

Angular integration gives the normal stress of the isotropic photon gas.

```lean
theorem PhyslibStatisticalMechanics.PhotonGas.pressure (T : ℝ) :
  (∫ (μ : ℝ) in -1..1, μ ^ 2 / 2) * PhyslibStatisticalMechanics.PhotonGas.energy T =
    PhyslibStatisticalMechanics.PhotonGas.energy T / 3
```

### `PhyslibStatisticalMechanics.PhotonGas.flux`

Outward flux across an aperture, integrating the positive normal
component of the photon velocity over the outward hemisphere.

```lean
theorem PhyslibStatisticalMechanics.PhotonGas.flux {T : ℝ} (hT : 0 < T) :
  (∫ (μ : ℝ) in 0..1, μ / 2) * PhyslibStatisticalMechanics.PhotonGas.energy T =
    Real.pi ^ 2 * T ^ 4 / 60
```

Hypotheses:

- `hT : 0 < T`

### `PhyslibStatisticalMechanics.PhotonGas.entropy_eq`

Entropy computed directly from the geometric distribution gives
the Euler relation Ts = u + P.

```lean
theorem PhyslibStatisticalMechanics.PhotonGas.entropy_eq {T : ℝ} (hT : 0 < T) :
  PhyslibStatisticalMechanics.PhotonGas.entropyDensity T =
    4 * PhyslibStatisticalMechanics.PhotonGas.energy T / (3 * T)
```

Hypotheses:

- `hT : 0 < T`

### `PhyslibStatisticalMechanics.PhotonGas.capacity_eq`

The single-mode capacities integrate to the radiation heat capacity.

```lean
theorem PhyslibStatisticalMechanics.PhotonGas.capacity_eq {T : ℝ} (hT : 0 < T) :
  PhyslibStatisticalMechanics.PhotonGas.capacity T =
    4 * PhyslibStatisticalMechanics.PhotonGas.energy T / T
```

Hypotheses:

- `hT : 0 < T`

### `PhyslibStatisticalMechanics.PhotonGas.energy_derivative`

Differentiating the total energy agrees with the mode calculation.
No exchange of differentiation and integration is assumed.

```lean
theorem PhyslibStatisticalMechanics.PhotonGas.energy_derivative {T : ℝ} (hT : 0 < T) :
  HasDerivAt PhyslibStatisticalMechanics.PhotonGas.energy
    (PhyslibStatisticalMechanics.PhotonGas.capacity T) T
```

Hypotheses:

- `hT : 0 < T`

### `PhyslibStatisticalMechanics.PhotonGas.fluctuation`

Summing mode fluctuations gives the canonical variance density T²cᵥ.

```lean
theorem PhyslibStatisticalMechanics.PhotonGas.fluctuation {T : ℝ} (hT : 0 < T) :
  PhyslibStatisticalMechanics.PhotonGas.energyVariance T =
    T ^ 2 * PhyslibStatisticalMechanics.PhotonGas.capacity T
```

Hypotheses:

- `hT : 0 < T`
