# Collisionless transfer of radiation

Module `PhyslibStatisticalMechanics.Relativistic.RadiativeTransfer`, source [`PhyslibStatisticalMechanics/Relativistic/RadiativeTransfer.lean`](../../../PhyslibStatisticalMechanics/Relativistic/RadiativeTransfer.lean).

The input is conservation of specific intensity divided by the cube of
ordinary frequency along one ray. The positive frequency ratio g is received
over emitted and is assumed frequency independent. No absorption, scattering
or fresh emission occurs along the ray. The bolometric result is per unit
solid angle. A source's observed flux also depends on its apparent extent.

These statements apply whenever the transfer law holds. The ray geometry
and frequency ratio are external physical inputs.

### `PhyslibStatisticalMechanics.RadiativeTransfer.AlongRay`

Invariance of Iν/ν³, evaluated at corresponding positive frequencies.

```lean
def PhyslibStatisticalMechanics.RadiativeTransfer.AlongRay (g : ℝ) (I J : ℝ → ℝ) : Prop
```

Definition:

```lean
def AlongRay (g : ℝ) (I J : ℝ → ℝ) : Prop :=
  ∀ ν : ℝ, 0 < ν → J (g*ν) / (g*ν)^3 = I ν / ν^3
```

### `PhyslibStatisticalMechanics.RadiativeTransfer.specific`

Ratio g of observed to emitted frequency gives ratio g³
of specific intensities per Hz at the corresponding frequencies.

```lean
theorem PhyslibStatisticalMechanics.RadiativeTransfer.specific {I J : ℝ → ℝ} {g ν : ℝ} (hg : 0 < g)
  (ray : PhyslibStatisticalMechanics.RadiativeTransfer.AlongRay g I J) (hν : 0 < ν) :
  J (g * ν) = g ^ 3 * I ν
```

Hypotheses:

- `hg : 0 < g`
- `ray : PhyslibStatisticalMechanics.RadiativeTransfer.AlongRay g I J`
- `hν : 0 < ν`

### `PhyslibStatisticalMechanics.RadiativeTransfer.integrate_dilation`

The ordinary frequency change of variables contributes a further
factor g to an integrated spectrum. Integrability is preserved.

```lean
theorem PhyslibStatisticalMechanics.RadiativeTransfer.integrate_dilation {I J : ℝ → ℝ} {g : ℝ} (hg : 0 < g)
  {a : ℝ} (hi : MeasureTheory.IntegrableOn I (Set.Ioi 0) MeasureTheory.volume)
  (shift : ∀ (x : ℝ), 0 < x → J (g * x) = a * I x) :
  MeasureTheory.IntegrableOn J (Set.Ioi 0) MeasureTheory.volume ∧
    ∫ (y : ℝ) in Set.Ioi 0, J y = g * a * ∫ (x : ℝ) in Set.Ioi 0, I x
```

Hypotheses:

- `hg : 0 < g`
- `hi : MeasureTheory.IntegrableOn I (Set.Ioi 0) MeasureTheory.volume`
- `shift : ∀ (x : ℝ), 0 < x → J (g * x) = a * I x`

### `PhyslibStatisticalMechanics.RadiativeTransfer.bolometric`

Bolometric intensity along a ray scales as g⁴, including convergence
of the received integral whenever the emitted spectrum is integrable.

```lean
theorem PhyslibStatisticalMechanics.RadiativeTransfer.bolometric {I J : ℝ → ℝ} {g : ℝ} (hg : 0 < g)
  (ray : PhyslibStatisticalMechanics.RadiativeTransfer.AlongRay g I J)
  (hi : MeasureTheory.IntegrableOn I (Set.Ioi 0) MeasureTheory.volume) :
  MeasureTheory.IntegrableOn J (Set.Ioi 0) MeasureTheory.volume ∧
    ∫ (ν : ℝ) in Set.Ioi 0, J ν = g ^ 4 * ∫ (ν : ℝ) in Set.Ioi 0, I ν
```

Hypotheses:

- `hg : 0 < g`
- `ray : PhyslibStatisticalMechanics.RadiativeTransfer.AlongRay g I J`
- `hi : MeasureTheory.IntegrableOn I (Set.Ioi 0) MeasureTheory.volume`

### `PhyslibStatisticalMechanics.RadiativeTransfer.planck`

Specific intensity per Hz of an isotropic Planck field, obtained by
multiplying the energy density per Hz by c/(4π).

```lean
def PhyslibStatisticalMechanics.RadiativeTransfer.planck (k h c T ν : ℝ) : ℝ
```

Definition:

```lean
def planck (k h c T ν : ℝ) : ℝ := c/(4*π) * Radiation.spectrum k h c T ν
```

### `PhyslibStatisticalMechanics.RadiativeTransfer.planck_eq`

Planck radiance in ordinary frequency with the two photon polarisations.

```lean
theorem PhyslibStatisticalMechanics.RadiativeTransfer.planck_eq {c : ℝ} (hc : 0 < c) (k h T ν : ℝ) :
  PhyslibStatisticalMechanics.RadiativeTransfer.planck k h c T ν =
    2 * h * ν ^ 3 / c ^ 2 / (Real.exp (h * ν / (k * T)) - 1)
```

Hypotheses:

- `hc : 0 < c`

### `PhyslibStatisticalMechanics.RadiativeTransfer.planck_integral`

Integrating over all positive frequencies gives the Stefan–Boltzmann
flux divided by π. The result is strictly positive, so the integral converges.

```lean
theorem PhyslibStatisticalMechanics.RadiativeTransfer.planck_integral {k h c T : ℝ} (hk : 0 < k)
  (hh : 0 < h) (hc : 0 < c) (hT : 0 < T) :
  ∫ (ν : ℝ) in Set.Ioi 0, PhyslibStatisticalMechanics.RadiativeTransfer.planck k h c T ν =
    2 * Real.pi ^ 4 * k ^ 4 / (15 * h ^ 3 * c ^ 2) * T ^ 4
```

Hypotheses:

- `hk : 0 < k`
- `hh : 0 < h`
- `hc : 0 < c`
- `hT : 0 < T`

### `PhyslibStatisticalMechanics.RadiativeTransfer.integrable_planck`

The Planck radiance is integrable for positive parameters.

```lean
theorem PhyslibStatisticalMechanics.RadiativeTransfer.integrable_planck {k h c T : ℝ} (hk : 0 < k)
  (hh : 0 < h) (hc : 0 < c) (hT : 0 < T) :
  MeasureTheory.IntegrableOn (PhyslibStatisticalMechanics.RadiativeTransfer.planck k h c T)
    (Set.Ioi 0) MeasureTheory.volume
```

Hypotheses:

- `hk : 0 < k`
- `hh : 0 < h`
- `hc : 0 < c`
- `hT : 0 < T`

### `PhyslibStatisticalMechanics.RadiativeTransfer.planck_transfer`

The received Planck spectrum has the shape of a blackbody at g T.

```lean
theorem PhyslibStatisticalMechanics.RadiativeTransfer.planck_transfer {J : ℝ → ℝ} {g k h c T ν : ℝ}
  (hg : 0 < g)
  (ray :
    PhyslibStatisticalMechanics.RadiativeTransfer.AlongRay g
      (PhyslibStatisticalMechanics.RadiativeTransfer.planck k h c T) J)
  (hν : 0 < ν) : J ν = PhyslibStatisticalMechanics.RadiativeTransfer.planck k h c (g * T) ν
```

Hypotheses:

- `hg : 0 < g`
- `ray : PhyslibStatisticalMechanics.RadiativeTransfer.AlongRay g (PhyslibStatisticalMechanics.RadiativeTransfer.planck k h c T) J`
- `hν : 0 < ν`

### `PhyslibStatisticalMechanics.RadiativeTransfer.planck_iff`

Transfer between two positive-temperature blackbodies holds exactly
when T' = g T. For static observers g = A/B, this is Tolman's relation.

```lean
theorem PhyslibStatisticalMechanics.RadiativeTransfer.planck_iff {g k h c T T' : ℝ} (hk : 0 < k)
  (hh : 0 < h) (hc : 0 < c) (hT : 0 < T) (hT' : 0 < T') (hg : 0 < g) :
  PhyslibStatisticalMechanics.RadiativeTransfer.AlongRay g
      (PhyslibStatisticalMechanics.RadiativeTransfer.planck k h c T)
      (PhyslibStatisticalMechanics.RadiativeTransfer.planck k h c T') ↔
    T' = g * T
```

Hypotheses:

- `hk : 0 < k`
- `hh : 0 < h`
- `hc : 0 < c`
- `hT : 0 < T`
- `hT' : 0 < T'`
- `hg : 0 < g`

### `PhyslibStatisticalMechanics.RadiativeTransfer.perWavelength`

Convert intensity per Hz to intensity per unit wavelength. Here the
wavelength and the length in c use the same unit.

```lean
def PhyslibStatisticalMechanics.RadiativeTransfer.perWavelength (c : ℝ) (I : ℝ → ℝ) (l : ℝ) : ℝ
```

Definition:

```lean
def perWavelength (c : ℝ) (I : ℝ → ℝ) (l : ℝ) : ℝ := (c/l^2) * I (c/l)
```

### `PhyslibStatisticalMechanics.RadiativeTransfer.integral_wavelength`

The Jacobian in the wavelength conversion preserves the integral over
the positive domain. The substitution uses ν = c/λ.

```lean
theorem PhyslibStatisticalMechanics.RadiativeTransfer.integral_wavelength {c : ℝ} (hc : 0 < c) (I : ℝ → ℝ) :
  ∫ (l : ℝ) in Set.Ioi 0, PhyslibStatisticalMechanics.RadiativeTransfer.perWavelength c I l =
    ∫ (ν : ℝ) in Set.Ioi 0, I ν
```

Hypotheses:

- `hc : 0 < c`

### `PhyslibStatisticalMechanics.RadiativeTransfer.planck_wavelength`

Planck intensity per unit wavelength includes λ⁻⁵.

```lean
theorem PhyslibStatisticalMechanics.RadiativeTransfer.planck_wavelength {c l : ℝ} (hc : 0 < c) (hl : 0 < l)
  (k h T : ℝ) :
  PhyslibStatisticalMechanics.RadiativeTransfer.perWavelength c
      (PhyslibStatisticalMechanics.RadiativeTransfer.planck k h c T) l =
    2 * h * c ^ 2 / l ^ 5 / (Real.exp (h * c / (l * k * T)) - 1)
```

Hypotheses:

- `hc : 0 < c`
- `hl : 0 < l`

### `PhyslibStatisticalMechanics.RadiativeTransfer.wavelength_transfer`

At corresponding wavelengths the factor is g⁵, since the wavelength
interval itself shrinks by g.

```lean
theorem PhyslibStatisticalMechanics.RadiativeTransfer.wavelength_transfer {I J : ℝ → ℝ} {g c l : ℝ}
  (hc : 0 < c) (hg : 0 < g) (ray : PhyslibStatisticalMechanics.RadiativeTransfer.AlongRay g I J)
  (hl : 0 < l) :
  PhyslibStatisticalMechanics.RadiativeTransfer.perWavelength c J (l / g) =
    g ^ 5 * PhyslibStatisticalMechanics.RadiativeTransfer.perWavelength c I l
```

Hypotheses:

- `hc : 0 < c`
- `hg : 0 < g`
- `ray : PhyslibStatisticalMechanics.RadiativeTransfer.AlongRay g I J`
- `hl : 0 < l`

### `PhyslibStatisticalMechanics.RadiativeTransfer.integrable_wavelength`

Wavelength conversion preserves integrability, so the integral identity
for a finite incident spectrum is an equality of convergent integrals.

```lean
theorem PhyslibStatisticalMechanics.RadiativeTransfer.integrable_wavelength {I : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
  (hi : MeasureTheory.IntegrableOn I (Set.Ioi 0) MeasureTheory.volume) :
  MeasureTheory.IntegrableOn (PhyslibStatisticalMechanics.RadiativeTransfer.perWavelength c I)
    (Set.Ioi 0) MeasureTheory.volume
```

Hypotheses:

- `hc : 0 < c`
- `hi : MeasureTheory.IntegrableOn I (Set.Ioi 0) MeasureTheory.volume`

### `PhyslibStatisticalMechanics.RadiativeTransfer.integral_per_micrometre`

With c in metres per second and λ in micrometres, multiplying the
per-metre density by 10⁻⁶ gives the same total intensity on integration.

```lean
theorem PhyslibStatisticalMechanics.RadiativeTransfer.integral_per_micrometre {c : ℝ} (hc : 0 < c)
  (I : ℝ → ℝ) :
  ∫ (l : ℝ) in Set.Ioi 0,
      1 / 10 ^ 6 *
        PhyslibStatisticalMechanics.RadiativeTransfer.perWavelength c I (1 / 10 ^ 6 * l) =
    ∫ (ν : ℝ) in Set.Ioi 0, I ν
```

Hypotheses:

- `hc : 0 < c`
