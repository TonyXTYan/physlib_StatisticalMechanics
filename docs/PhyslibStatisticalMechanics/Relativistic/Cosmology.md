# Expansion of a collisionless blackbody

Module `PhyslibStatisticalMechanics.Relativistic.Cosmology`, source [`PhyslibStatisticalMechanics/Relativistic/Cosmology.lean`](../../../PhyslibStatisticalMechanics/Relativistic/Cosmology.lean).

Assume that the ordinary frequency measured by comoving observers varies
inversely with the scale factor and that occupation is transported unchanged
along each ray. We use the FLRW redshift convention in Physlib. The geodesic
frequency law, free streaming and two-polarisation continuum mode count are
physical inputs. No entropy production, injection or rethermalisation occurs.

We derive the temperature from the transported distribution. We integrate
the Bose occupation and the discrete mode entropy to obtain number and
entropy per physical volume. The photon energy integral already proved for
the Planck spectrum then gives all three expansion laws.

### `PhyslibStatisticalMechanics.CosmicRadiation.apery`

Apéry's constant, ζ(3), in the number density of a blackbody.

```lean
def PhyslibStatisticalMechanics.CosmicRadiation.apery : ℝ
```

Definition:

```lean
def apery : ℝ := ∑' n : ℕ, 1 / ((n:ℝ)+1)^3
```

### `PhyslibStatisticalMechanics.CosmicRadiation.apery_pos`

The ζ(3) factor is strictly positive.

```lean
theorem PhyslibStatisticalMechanics.CosmicRadiation.apery_pos :
  0 < PhyslibStatisticalMechanics.CosmicRadiation.apery
```

### `PhyslibStatisticalMechanics.CosmicRadiation.number_integral`

The occupation integral is 2ζ(3), with convergence since ζ(3) > 0.

```lean
theorem PhyslibStatisticalMechanics.CosmicRadiation.number_integral :
  ∫ (x : ℝ) in Set.Ioi 0, x ^ 2 * PhyslibStatisticalMechanics.QuantumModes.bose x =
    2 * PhyslibStatisticalMechanics.CosmicRadiation.apery
```

### `PhyslibStatisticalMechanics.CosmicRadiation.mode_entropy`

Entropy of a photon oscillator in nats, from the entropy of its
normalised geometric distribution over all occupations.

```lean
theorem PhyslibStatisticalMechanics.CosmicRadiation.mode_entropy {x : ℝ} (hx : 0 < x) :
  PhyslibStatisticalMechanics.entropy (PhyslibStatisticalMechanics.QuantumModes.boseLaw x) =
    x * PhyslibStatisticalMechanics.QuantumModes.bose x - Real.log (1 - Real.exp (-x))
```

Hypotheses:

- `hx : 0 < x`

### `PhyslibStatisticalMechanics.CosmicRadiation.entropy_integral`

Integrating the discrete entropies with the mode density gives
4π⁴/45. In particular no Euler relation is needed for this calculation.

```lean
theorem PhyslibStatisticalMechanics.CosmicRadiation.entropy_integral :
  ∫ (x : ℝ) in Set.Ioi 0,
      x ^ 2 *
        PhyslibStatisticalMechanics.entropy (PhyslibStatisticalMechanics.QuantumModes.boseLaw x) =
    4 * Real.pi ^ 4 / 45
```

### `PhyslibStatisticalMechanics.CosmicRadiation.occupation`

Mean photon number per mode at positive frequency ν.

```lean
def PhyslibStatisticalMechanics.CosmicRadiation.occupation (k h T ν : ℝ) : ℝ
```

Definition:

```lean
def occupation (k h T ν : ℝ) : ℝ := bose (h*ν/(k*T))
```

### `PhyslibStatisticalMechanics.CosmicRadiation.number`

Photon number per physical volume, with two polarisations.

```lean
def PhyslibStatisticalMechanics.CosmicRadiation.number (k h c T : ℝ) : ℝ
```

Definition:

```lean
def number (k h c T : ℝ) : ℝ :=
  ∫ ν in Ioi (0:ℝ), (8*π*ν^2/c^3) * occupation k h T ν
```

### `PhyslibStatisticalMechanics.CosmicRadiation.energy`

Energy per physical volume, excluding the vacuum term.

```lean
def PhyslibStatisticalMechanics.CosmicRadiation.energy (k h c T : ℝ) : ℝ
```

Definition:

```lean
def energy (k h c T : ℝ) : ℝ := ∫ ν in Ioi (0:ℝ), Radiation.spectrum k h c T ν
```

### `PhyslibStatisticalMechanics.CosmicRadiation.entropyDensity`

Entropy per physical volume. Independent photon modes contribute
their Gibbs entropies times Boltzmann's constant k.

```lean
def PhyslibStatisticalMechanics.CosmicRadiation.entropyDensity (k h c T : ℝ) : ℝ
```

Definition:

```lean
def entropyDensity (k h c T : ℝ) : ℝ :=
  k * ∫ ν in Ioi (0:ℝ), (8*π*ν^2/c^3) * entropy (boseLaw (h*ν/(k*T)))
```

### `PhyslibStatisticalMechanics.CosmicRadiation.number_eq`

Blackbody photon number per volume, n = 16πζ(3)(kT/(hc))³.

```lean
theorem PhyslibStatisticalMechanics.CosmicRadiation.number_eq {k h c T : ℝ} (hk : 0 < k) (hh : 0 < h)
  (hc : 0 < c) (hT : 0 < T) :
  PhyslibStatisticalMechanics.CosmicRadiation.number k h c T =
    16 * Real.pi * PhyslibStatisticalMechanics.CosmicRadiation.apery * (k * T / (h * c)) ^ 3
```

Hypotheses:

- `hk : 0 < k`
- `hh : 0 < h`
- `hc : 0 < c`
- `hT : 0 < T`

### `PhyslibStatisticalMechanics.CosmicRadiation.entropy_eq`

Blackbody entropy per volume from the mode integral, s = (4/3) a T³
for radiation constant a. The integrated entropy is finite and positive.

```lean
theorem PhyslibStatisticalMechanics.CosmicRadiation.entropy_eq {k h c T : ℝ} (hk : 0 < k) (hh : 0 < h)
  (hc : 0 < c) (hT : 0 < T) :
  PhyslibStatisticalMechanics.CosmicRadiation.entropyDensity k h c T =
    4 * PhyslibStatisticalMechanics.Radiation.coefficient k h c * T ^ 3 / 3
```

Hypotheses:

- `hk : 0 < k`
- `hh : 0 < h`
- `hc : 0 < c`
- `hT : 0 < T`

### `PhyslibStatisticalMechanics.CosmicRadiation.euler`

The photon Euler relation, with pressure from the isotropic momentum
flux and entropy from mode counting.

```lean
theorem PhyslibStatisticalMechanics.CosmicRadiation.euler {k h c T : ℝ} (hk : 0 < k) (hh : 0 < h)
  (hc : 0 < c) (hT : 0 < T) :
  T * PhyslibStatisticalMechanics.CosmicRadiation.entropyDensity k h c T =
    PhyslibStatisticalMechanics.CosmicRadiation.energy k h c T +
      (∫ (μ : ℝ) in -1..1, μ ^ 2 / 2) * PhyslibStatisticalMechanics.CosmicRadiation.energy k h c T
```

Hypotheses:

- `hk : 0 < k`
- `hh : 0 < h`
- `hc : 0 < c`
- `hT : 0 < T`

### `PhyslibStatisticalMechanics.CosmicRadiation.temperature_iff`

When frequency changes from ν to ν/a, conservation of the occupation
of even one positive-frequency Planck mode determines the new blackbody
temperature uniquely. With this temperature all occupations agree.

```lean
theorem PhyslibStatisticalMechanics.CosmicRadiation.temperature_iff {k h T a ν T' : ℝ} (hk : 0 < k)
  (hh : 0 < h) (hT : 0 < T) (hT' : 0 < T') (ha : 0 < a) (hν : 0 < ν) :
  PhyslibStatisticalMechanics.CosmicRadiation.occupation k h T' (ν / a) =
      PhyslibStatisticalMechanics.CosmicRadiation.occupation k h T ν ↔
    T' = T / a
```

Hypotheses:

- `hk : 0 < k`
- `hh : 0 < h`
- `hT : 0 < T`
- `hT' : 0 < T'`
- `ha : 0 < a`
- `hν : 0 < ν`

### `PhyslibStatisticalMechanics.CosmicRadiation.free_stream`

If the whole distribution free streams, any initially Planckian
occupation remains Planckian. The factor a is final over initial scale.

```lean
theorem PhyslibStatisticalMechanics.CosmicRadiation.free_stream {k h T a : ℝ} {f : ℝ → ℝ} (ha : 0 < a)
  (hf :
    ∀ (ν : ℝ), 0 < ν → f (ν / a) = PhyslibStatisticalMechanics.CosmicRadiation.occupation k h T ν) :
  Set.EqOn f (PhyslibStatisticalMechanics.CosmicRadiation.occupation k h (T / a)) (Set.Ioi 0)
```

Hypotheses:

- `ha : 0 < a`
- `hf : ∀ (ν : ℝ), 0 < ν → f (ν / a) = PhyslibStatisticalMechanics.CosmicRadiation.occupation k h T ν`

### `PhyslibStatisticalMechanics.CosmicRadiation.expansion`

Inverse-cube dilution of photon number, inverse fourth power of
energy and constant entropy per comoving volume for a blackbody.

```lean
theorem PhyslibStatisticalMechanics.CosmicRadiation.expansion {k h c T a : ℝ} (hk : 0 < k) (hh : 0 < h)
  (hc : 0 < c) (hT : 0 < T) (ha : 0 < a) :
  PhyslibStatisticalMechanics.CosmicRadiation.number k h c (T / a) =
      PhyslibStatisticalMechanics.CosmicRadiation.number k h c T / a ^ 3 ∧
    PhyslibStatisticalMechanics.CosmicRadiation.energy k h c (T / a) =
        PhyslibStatisticalMechanics.CosmicRadiation.energy k h c T / a ^ 4 ∧
      a ^ 3 * PhyslibStatisticalMechanics.CosmicRadiation.entropyDensity k h c (T / a) =
        PhyslibStatisticalMechanics.CosmicRadiation.entropyDensity k h c T
```

Hypotheses:

- `hk : 0 < k`
- `hh : 0 < h`
- `hc : 0 < c`
- `hT : 0 < T`
- `ha : 0 < a`

### `PhyslibStatisticalMechanics.CosmicRadiation.flrw_iff`

Physlib's FLRW redshift compares observation time t₀ with emission
time t. The inverse scale-factor frequency law is assumed. Conservation
of occupation is then equivalent to constancy of a T along this ray.

```lean
theorem PhyslibStatisticalMechanics.CosmicRadiation.flrw_iff {k h T ν T' : ℝ} (U : Cosmology.FLRW)
  {t t₀ : Time} (ht : t ∈ U.I) (ht₀ : t₀ ∈ U.I) (hk : 0 < k) (hh : 0 < h) (hT : 0 < T)
  (hT' : 0 < T') (hν : 0 < ν) :
  PhyslibStatisticalMechanics.CosmicRadiation.occupation k h T' (ν / (1 + U.redshift t₀ t)) =
      PhyslibStatisticalMechanics.CosmicRadiation.occupation k h T ν ↔
    U.a t₀ * T' = U.a t * T
```

Hypotheses:

- `ht : t ∈ U.I`
- `ht₀ : t₀ ∈ U.I`
- `hk : 0 < k`
- `hh : 0 < h`
- `hT : 0 < T`
- `hT' : 0 < T'`
- `hν : 0 < ν`
