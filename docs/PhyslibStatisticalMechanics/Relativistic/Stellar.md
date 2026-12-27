# Hydrostatic equilibrium in general relativity

Module `PhyslibStatisticalMechanics.Relativistic.Stellar`, source [`PhyslibStatisticalMechanics/Relativistic/Stellar.lean`](../../../PhyslibStatisticalMechanics/Relativistic/Stellar.lean).

Use geometrised units G = c = 1, areal radius r and time normalised at infinity.
Assume a static spherical perfect fluid with isotropic pressure. The
Tolman–Oppenheimer–Volkoff (TOV) equations are the field equations used here.
We verify the Schwarzschild interior solution with uniform energy density,
0 < C = 2M/R < 8/9 and x = r/R between the centre and the surface. The
compactness threshold proved here applies to this explicit solution.

Separately, a cold, non-interacting Fermi gas with positive rest mass and an
isotropic filled momentum sphere gives a varying-density equation of state.
Its degeneracy pressure and chemical potential obey a differential identity
that relates hydrostatic balance to the constancy of redshifted chemical
potential. Neither model provides a dynamical stability criterion.

### `PhyslibStatisticalMechanics.Stellar.gravity`

Covariant radial component of the four-acceleration of a supported observer,
equal to the derivative of the log lapse. Use for r > 2m and r > 0.

```lean
def PhyslibStatisticalMechanics.Stellar.gravity (r m P : ℝ) : ℝ
```

Definition:

```lean
def gravity (r m P : ℝ) := (m + 4*π*r^3*P) / (r * (r - 2*m))
```

### `PhyslibStatisticalMechanics.Stellar.TOVAt`

The mass and pressure equations for a static perfect fluid at one radius.
The regular centre is handled separately to avoid division by zero.

```lean
def PhyslibStatisticalMechanics.Stellar.TOVAt (m P : ℝ → ℝ) (e r : ℝ) : Prop
```

Definition:

```lean
def TOVAt (m P : ℝ → ℝ) (e r : ℝ) : Prop :=
  0 < r ∧ 2*m r < r ∧
  HasDerivAt m (4*π*r^2*e) r ∧ HasDerivAt P (-(e + P r) * gravity r (m r) (P r)) r
```

### `PhyslibStatisticalMechanics.Stellar.massFraction`

Enclosed mass as a fraction of the total mass.

```lean
def PhyslibStatisticalMechanics.Stellar.massFraction (x : ℝ) : ℝ
```

Definition:

```lean
def massFraction (x : ℝ) := x^3
```

### `PhyslibStatisticalMechanics.Stellar.radial`

The positive square root of the inverse radial metric coefficient.

```lean
def PhyslibStatisticalMechanics.Stellar.radial (C x : ℝ) : ℝ
```

Definition:

```lean
def radial (C x : ℝ) := √(1 - C*x^2)
```

### `PhyslibStatisticalMechanics.Stellar.surface`

The surface lapse, matching the exterior Schwarzschild solution.

```lean
def PhyslibStatisticalMechanics.Stellar.surface (C : ℝ) : ℝ
```

Definition:

```lean
def surface (C : ℝ) := √(1-C)
```

### `PhyslibStatisticalMechanics.Stellar.clockRate`

Proper time per unit time at infinity.

```lean
def PhyslibStatisticalMechanics.Stellar.clockRate (C x : ℝ) : ℝ
```

Definition:

```lean
def clockRate (C x : ℝ) := (3 * surface C - radial C x) / 2
```

### `PhyslibStatisticalMechanics.Stellar.pressure`

Pressure divided by uniform energy density.

```lean
def PhyslibStatisticalMechanics.Stellar.pressure (C x : ℝ) : ℝ
```

Definition:

```lean
def pressure (C x : ℝ) := (radial C x - surface C) / (3 * surface C - radial C x)
```

### `PhyslibStatisticalMechanics.Stellar.central`

Central pressure divided by energy density.

```lean
def PhyslibStatisticalMechanics.Stellar.central (C : ℝ) : ℝ
```

Definition:

```lean
def central (C : ℝ) := (1 - surface C) / (3 * surface C - 1)
```

### `PhyslibStatisticalMechanics.Stellar.gradient`

Gradient of the pressure ratio with respect to x = r/R.

```lean
def PhyslibStatisticalMechanics.Stellar.gradient (C x : ℝ) : ℝ
```

Definition:

```lean
def gradient (C x : ℝ) :=
  -(2 * surface C * C * x) / (radial C x * (3 * surface C - radial C x)^2)
```

### `PhyslibStatisticalMechanics.Stellar.central_clock_pos_iff`

The central lapse is positive precisely below the limiting compactness.

```lean
theorem PhyslibStatisticalMechanics.Stellar.central_clock_pos_iff (C : ℝ) :
  0 < PhyslibStatisticalMechanics.Stellar.clockRate C 0 ↔ C < 8 / 9
```

### `PhyslibStatisticalMechanics.Stellar.surface_bound`

The surface lapse is above one third throughout the regular range.

```lean
theorem PhyslibStatisticalMechanics.Stellar.surface_bound {C : ℝ} (hC : C < 8 / 9) :
  1 / 3 < PhyslibStatisticalMechanics.Stellar.surface C
```

Hypotheses:

- `hC : C < 8 / 9`

### `PhyslibStatisticalMechanics.Stellar.clockRate_pos`

The clock runs forwards all the way to the centre.

```lean
theorem PhyslibStatisticalMechanics.Stellar.clockRate_pos {C x : ℝ} (hC : C ∈ Set.Ioo 0 (8 / 9))
  (hx : x ∈ Set.Icc 0 1) : 0 < PhyslibStatisticalMechanics.Stellar.clockRate C x
```

Hypotheses:

- `hC : C ∈ Set.Ioo 0 (8 / 9)`
- `hx : x ∈ Set.Icc 0 1`

### `PhyslibStatisticalMechanics.Stellar.pressure_pos`

The pressure is strictly positive inside the surface.

```lean
theorem PhyslibStatisticalMechanics.Stellar.pressure_pos {C x : ℝ} (hC : C ∈ Set.Ioo 0 (8 / 9))
  (hx : x ∈ Set.Ico 0 1) : 0 < PhyslibStatisticalMechanics.Stellar.pressure C x
```

Hypotheses:

- `hC : C ∈ Set.Ioo 0 (8 / 9)`
- `hx : x ∈ Set.Ico 0 1`

### `PhyslibStatisticalMechanics.Stellar.surface_values`

At the surface all the mass is enclosed, the pressure vanishes and the
clock matches the exterior value.

```lean
theorem PhyslibStatisticalMechanics.Stellar.surface_values (C : ℝ) :
  PhyslibStatisticalMechanics.Stellar.massFraction 1 = 1 ∧
    PhyslibStatisticalMechanics.Stellar.pressure C 1 = 0 ∧
      PhyslibStatisticalMechanics.Stellar.clockRate C 1 =
        PhyslibStatisticalMechanics.Stellar.surface C
```

### `PhyslibStatisticalMechanics.Stellar.pressure_zero_iff`

Among physical radii the zero of the pressure uniquely identifies the surface.

```lean
theorem PhyslibStatisticalMechanics.Stellar.pressure_zero_iff {C x : ℝ} (hC : C ∈ Set.Ioo 0 (8 / 9))
  (hx : x ∈ Set.Icc 0 1) : PhyslibStatisticalMechanics.Stellar.pressure C x = 0 ↔ x = 1
```

Hypotheses:

- `hC : C ∈ Set.Ioo 0 (8 / 9)`
- `hx : x ∈ Set.Icc 0 1`

### `PhyslibStatisticalMechanics.Stellar.redshifted_enthalpy`

The enthalpy density in units of the energy density, multiplied by
the lapse, is spatially constant.

```lean
theorem PhyslibStatisticalMechanics.Stellar.redshifted_enthalpy {C x : ℝ} (hC : C ∈ Set.Ioo 0 (8 / 9))
  (hx : x ∈ Set.Icc 0 1) :
  (1 + PhyslibStatisticalMechanics.Stellar.pressure C x) *
      PhyslibStatisticalMechanics.Stellar.clockRate C x =
    PhyslibStatisticalMechanics.Stellar.surface C
```

Hypotheses:

- `hC : C ∈ Set.Ioo 0 (8 / 9)`
- `hx : x ∈ Set.Icc 0 1`

### `PhyslibStatisticalMechanics.Stellar.centre_values`

Regular central values, including the vanishing pressure gradient.

```lean
theorem PhyslibStatisticalMechanics.Stellar.centre_values (C : ℝ) :
  PhyslibStatisticalMechanics.Stellar.massFraction 0 = 0 ∧
    PhyslibStatisticalMechanics.Stellar.pressure C 0 =
        PhyslibStatisticalMechanics.Stellar.central C ∧
      PhyslibStatisticalMechanics.Stellar.gradient C 0 = 0
```

### `PhyslibStatisticalMechanics.Stellar.central_limit`

Central pressure blows up as the regular constant-density family approaches
its limiting compactness from below.

```lean
theorem PhyslibStatisticalMechanics.Stellar.central_limit :
  Filter.Tendsto PhyslibStatisticalMechanics.Stellar.central (nhdsWithin (8 / 9) (Set.Iio (8 / 9)))
    Filter.atTop
```

### `PhyslibStatisticalMechanics.Stellar.weak_field`

The pressure profile reduces to the Newtonian uniform-density profile at
small positive compactness.

```lean
theorem PhyslibStatisticalMechanics.Stellar.weak_field {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
  Filter.Tendsto (fun C => PhyslibStatisticalMechanics.Stellar.pressure C x / C)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 - x ^ 2) / 4))
```

Hypotheses:

- `hx : x ∈ Set.Icc 0 1`

### `PhyslibStatisticalMechanics.Stellar.radial_square`

The metric factor is real and nonzero throughout the star.

```lean
theorem PhyslibStatisticalMechanics.Stellar.radial_square {C x : ℝ} (hC : C ∈ Set.Ioo 0 (8 / 9))
  (hx : x ∈ Set.Icc 0 1) : PhyslibStatisticalMechanics.Stellar.radial C x ^ 2 = 1 - C * x ^ 2
```

Hypotheses:

- `hC : C ∈ Set.Ioo 0 (8 / 9)`
- `hx : x ∈ Set.Icc 0 1`

### `PhyslibStatisticalMechanics.Stellar.pressure_deriv`

The analytic gradient is the derivative at every physical position,
including the centre.

```lean
theorem PhyslibStatisticalMechanics.Stellar.pressure_deriv {C x : ℝ} (hC : C ∈ Set.Ioo 0 (8 / 9))
  (hx : x ∈ Set.Icc 0 1) :
  HasDerivAt (PhyslibStatisticalMechanics.Stellar.pressure C)
    (PhyslibStatisticalMechanics.Stellar.gradient C x) x
```

Hypotheses:

- `hC : C ∈ Set.Ioo 0 (8 / 9)`
- `hx : x ∈ Set.Icc 0 1`

### `PhyslibStatisticalMechanics.Stellar.gradient_neg`

Pressure decreases strictly away from the centre.

```lean
theorem PhyslibStatisticalMechanics.Stellar.gradient_neg {C x : ℝ} (hC : C ∈ Set.Ioo 0 (8 / 9))
  (hx : x ∈ Set.Ioc 0 1) : PhyslibStatisticalMechanics.Stellar.gradient C x < 0
```

Hypotheses:

- `hC : C ∈ Set.Ioo 0 (8 / 9)`
- `hx : x ∈ Set.Ioc 0 1`

### `PhyslibStatisticalMechanics.Stellar.gradient_tov`

Dimensionless TOV pressure equation with the regular central value.

```lean
theorem PhyslibStatisticalMechanics.Stellar.gradient_tov {C x : ℝ} (hC : C ∈ Set.Ioo 0 (8 / 9))
  (hx : x ∈ Set.Icc 0 1) :
  PhyslibStatisticalMechanics.Stellar.gradient C x =
    -(1 + PhyslibStatisticalMechanics.Stellar.pressure C x) *
      (C * x * (1 + 3 * PhyslibStatisticalMechanics.Stellar.pressure C x) / (2 * (1 - C * x ^ 2)))
```

Hypotheses:

- `hC : C ∈ Set.Ioo 0 (8 / 9)`
- `hx : x ∈ Set.Icc 0 1`

### `PhyslibStatisticalMechanics.Stellar.density`

Uniform energy density determined by R and C = 2M/R.

```lean
def PhyslibStatisticalMechanics.Stellar.density (C R : ℝ) : ℝ
```

Definition:

```lean
def density (C R : ℝ) := 3*C / (8*π*R^2)
```

### `PhyslibStatisticalMechanics.Stellar.enclosed`

Enclosed mass in geometric units.

```lean
def PhyslibStatisticalMechanics.Stellar.enclosed (C R r : ℝ) : ℝ
```

Definition:

```lean
def enclosed (C R r : ℝ) := (C*R/2) * massFraction (r/R)
```

### `PhyslibStatisticalMechanics.Stellar.physicalPressure`

Physical pressure at areal radius r.

```lean
def PhyslibStatisticalMechanics.Stellar.physicalPressure (C R r : ℝ) : ℝ
```

Definition:

```lean
def physicalPressure (C R r : ℝ) := density C R * pressure C (r/R)
```

### `PhyslibStatisticalMechanics.Stellar.mass_deriv`

The mass equation holds even at the origin.

```lean
theorem PhyslibStatisticalMechanics.Stellar.mass_deriv {R : ℝ} (C r : ℝ) (hR : 0 < R) :
  HasDerivAt (PhyslibStatisticalMechanics.Stellar.enclosed C R)
    (4 * Real.pi * r ^ 2 * PhyslibStatisticalMechanics.Stellar.density C R) r
```

Hypotheses:

- `hR : 0 < R`

### `PhyslibStatisticalMechanics.Stellar.regular_centre`

The centre is regular in areal coordinates.

```lean
theorem PhyslibStatisticalMechanics.Stellar.regular_centre {C R : ℝ} (hC : C ∈ Set.Ioo 0 (8 / 9))
  (hR : 0 < R) :
  PhyslibStatisticalMechanics.Stellar.enclosed C R 0 = 0 ∧
    0 < PhyslibStatisticalMechanics.Stellar.physicalPressure C R 0 ∧
      HasDerivAt (PhyslibStatisticalMechanics.Stellar.physicalPressure C R) 0 0
```

Hypotheses:

- `hC : C ∈ Set.Ioo 0 (8 / 9)`
- `hR : 0 < R`

### `PhyslibStatisticalMechanics.Stellar.interior_tov`

Verification of both TOV equations at every noncentral radius, including
the surface. The uniform-density solution has r > 2m(r) there.

```lean
theorem PhyslibStatisticalMechanics.Stellar.interior_tov {C x R : ℝ} (hC : C ∈ Set.Ioo 0 (8 / 9))
  (hR : 0 < R) (hx : x ∈ Set.Ioc 0 1) :
  PhyslibStatisticalMechanics.Stellar.TOVAt (PhyslibStatisticalMechanics.Stellar.enclosed C R)
    (PhyslibStatisticalMechanics.Stellar.physicalPressure C R)
    (PhyslibStatisticalMechanics.Stellar.density C R) (R * x)
```

Hypotheses:

- `hC : C ∈ Set.Ioo 0 (8 / 9)`
- `hR : 0 < R`
- `hx : x ∈ Set.Ioc 0 1`

### `PhyslibStatisticalMechanics.Stellar.interior_clock_deriv`

The interior lapse satisfies the static field equation N' = N g, where
g is the same gravity factor that appears in the pressure equation.

```lean
theorem PhyslibStatisticalMechanics.Stellar.interior_clock_deriv {C x R : ℝ} (hC : C ∈ Set.Ioo 0 (8 / 9))
  (hR : 0 < R) (hx : x ∈ Set.Ioc 0 1) :
  HasDerivAt (fun r => PhyslibStatisticalMechanics.Stellar.clockRate C (r / R))
    (PhyslibStatisticalMechanics.Stellar.clockRate C x *
      PhyslibStatisticalMechanics.Stellar.gravity (R * x)
        (PhyslibStatisticalMechanics.Stellar.enclosed C R (R * x))
        (PhyslibStatisticalMechanics.Stellar.physicalPressure C R (R * x)))
    (R * x)
```

Hypotheses:

- `hC : C ∈ Set.Ioo 0 (8 / 9)`
- `hR : 0 < R`
- `hx : x ∈ Set.Ioc 0 1`

### `PhyslibStatisticalMechanics.Stellar.surface_mass`

At r = R, m = M and the pressure drops to zero.

```lean
theorem PhyslibStatisticalMechanics.Stellar.surface_mass {R : ℝ} (C : ℝ) (hR : 0 < R) :
  PhyslibStatisticalMechanics.Stellar.enclosed C R R = C * R / 2 ∧
    PhyslibStatisticalMechanics.Stellar.physicalPressure C R R = 0
```

Hypotheses:

- `hR : 0 < R`

## A separate cold Fermi equation of state

### `PhyslibStatisticalMechanics.Stellar.ColdFermi.number`

Number density for a filled momentum sphere with Fermi momentum p. The
angular and spin factor A is 4πg/h³ for spin multiplicity g and Planck constant h.

```lean
def PhyslibStatisticalMechanics.Stellar.ColdFermi.number (A p : ℝ) : ℝ
```

Definition:

```lean
def number (A p : ℝ) := A*p^3/3
```

### `PhyslibStatisticalMechanics.Stellar.ColdFermi.chemical`

Local chemical potential including rest mass, in units with c = 1.

```lean
def PhyslibStatisticalMechanics.Stellar.ColdFermi.chemical (m p : ℝ) : ℝ
```

Definition:

```lean
def chemical (m p : ℝ) := √(m^2+p^2)
```

### `PhyslibStatisticalMechanics.Stellar.ColdFermi.energy`

Ground-state energy density, including rest energy.

```lean
def PhyslibStatisticalMechanics.Stellar.ColdFermi.energy (A m p : ℝ) : ℝ
```

Definition:

```lean
def energy (A m p : ℝ) := ∫ q in 0..p, A*q^2*chemical m q
```

### `PhyslibStatisticalMechanics.Stellar.ColdFermi.pressure`

Isotropic pressure from the radial integral of q v/3.

```lean
def PhyslibStatisticalMechanics.Stellar.ColdFermi.pressure (A m p : ℝ) : ℝ
```

Definition:

```lean
def pressure (A m p : ℝ) := ∫ q in 0..p, A*q^4/(3*chemical m q)
```

### `PhyslibStatisticalMechanics.Stellar.ColdFermi.count_eq`

The same momentum count as the nonrelativistic Fermi gas, using the
nonrelativistic energy only to label the cutoff in that count.

```lean
theorem PhyslibStatisticalMechanics.Stellar.ColdFermi.count_eq {m p : ℝ} (hm : 0 < m) (hp : 0 ≤ p)
  (g h : ℝ) :
  PhyslibStatisticalMechanics.Stellar.ColdFermi.number (4 * Real.pi * g / h ^ 3) p =
    PhyslibStatisticalMechanics.FermiGas.count
      (PhyslibStatisticalMechanics.FermiGas.coefficient g m h) (p ^ 2 / (2 * m))
```

Hypotheses:

- `hm : 0 < m`
- `hp : 0 ≤ p`

### `PhyslibStatisticalMechanics.Stellar.ColdFermi.chemical_pos`

The chemical potential is strictly positive for positive rest mass.

```lean
theorem PhyslibStatisticalMechanics.Stellar.ColdFermi.chemical_pos {m : ℝ} (hm : 0 < m) (p : ℝ) :
  0 < PhyslibStatisticalMechanics.Stellar.ColdFermi.chemical m p
```

Hypotheses:

- `hm : 0 < m`

### `PhyslibStatisticalMechanics.Stellar.ColdFermi.chemical_deriv`

Derivative of the local Fermi energy with respect to the momentum cutoff.

```lean
theorem PhyslibStatisticalMechanics.Stellar.ColdFermi.chemical_deriv {m : ℝ} (hm : 0 < m) (p : ℝ) :
  HasDerivAt (PhyslibStatisticalMechanics.Stellar.ColdFermi.chemical m)
    (p / PhyslibStatisticalMechanics.Stellar.ColdFermi.chemical m p) p
```

Hypotheses:

- `hm : 0 < m`

### `PhyslibStatisticalMechanics.Stellar.ColdFermi.energy_deriv`

Adding a momentum shell increases the energy by μ times its particle count.

```lean
theorem PhyslibStatisticalMechanics.Stellar.ColdFermi.energy_deriv (A m p : ℝ) :
  HasDerivAt (PhyslibStatisticalMechanics.Stellar.ColdFermi.energy A m)
    (A * p ^ 2 * PhyslibStatisticalMechanics.Stellar.ColdFermi.chemical m p) p
```

### `PhyslibStatisticalMechanics.Stellar.ColdFermi.pressure_deriv`

Pressure derivative from the momentum integral.

```lean
theorem PhyslibStatisticalMechanics.Stellar.ColdFermi.pressure_deriv {m : ℝ} (A p : ℝ) (hm : 0 < m) :
  HasDerivAt (PhyslibStatisticalMechanics.Stellar.ColdFermi.pressure A m)
    (A * p ^ 4 / (3 * PhyslibStatisticalMechanics.Stellar.ColdFermi.chemical m p)) p
```

Hypotheses:

- `hm : 0 < m`

### `PhyslibStatisticalMechanics.Stellar.ColdFermi.enthalpy`

Zero-temperature enthalpy identity e + P = nμ, proved by integrating
the derivative of the boundary product nμ.

```lean
theorem PhyslibStatisticalMechanics.Stellar.ColdFermi.enthalpy {m : ℝ} (A p : ℝ) (hm : 0 < m) :
  PhyslibStatisticalMechanics.Stellar.ColdFermi.energy A m p +
      PhyslibStatisticalMechanics.Stellar.ColdFermi.pressure A m p =
    PhyslibStatisticalMechanics.Stellar.ColdFermi.number A p *
      PhyslibStatisticalMechanics.Stellar.ColdFermi.chemical m p
```

Hypotheses:

- `hm : 0 < m`

### `PhyslibStatisticalMechanics.Stellar.ColdFermi.pressure_bounds`

The cold ideal Fermi pressure is nonnegative and no larger than a third
of the total energy density.

```lean
theorem PhyslibStatisticalMechanics.Stellar.ColdFermi.pressure_bounds {A m p : ℝ} (hA : 0 < A) (hm : 0 < m)
  (hp : 0 ≤ p) :
  0 ≤ PhyslibStatisticalMechanics.Stellar.ColdFermi.pressure A m p ∧
    PhyslibStatisticalMechanics.Stellar.ColdFermi.pressure A m p ≤
      PhyslibStatisticalMechanics.Stellar.ColdFermi.energy A m p / 3
```

Hypotheses:

- `hA : 0 < A`
- `hm : 0 < m`
- `hp : 0 ≤ p`

### `PhyslibStatisticalMechanics.Stellar.ColdFermi.sound_speed`

The squared sound speed dP/de of the one-component cold gas, parameterised
by Fermi momentum, is subluminal.

```lean
theorem PhyslibStatisticalMechanics.Stellar.ColdFermi.sound_speed {A m p : ℝ} (hA : 0 < A) (hm : 0 < m)
  (hp : 0 < p) :
  deriv (PhyslibStatisticalMechanics.Stellar.ColdFermi.pressure A m) p /
        deriv (PhyslibStatisticalMechanics.Stellar.ColdFermi.energy A m) p =
      p ^ 2 / (3 * (m ^ 2 + p ^ 2)) ∧
    p ^ 2 / (3 * (m ^ 2 + p ^ 2)) < 1 / 3
```

Hypotheses:

- `hA : 0 < A`
- `hm : 0 < m`
- `hp : 0 < p`

### `PhyslibStatisticalMechanics.Stellar.ColdFermi.hydrostatic_iff`

Cold hydrostatic equilibrium is equivalent to a vanishing derivative
of the redshifted chemical potential. Here M, N and p are the enclosed mass,
lapse and Fermi momentum as functions of areal radius. Assume the mass and
lapse equations, differentiability of the momentum profile and nonzero matter
density at the radius in question. No uniform-density assumption is made.

```lean
theorem PhyslibStatisticalMechanics.Stellar.ColdFermi.hydrostatic_iff {A m : ℝ} {M N p : ℝ → ℝ} {r p' : ℝ}
  (hA : 0 < A) (hm : 0 < m) (hr : 0 < r) (hgap : 2 * M r < r) (hp : 0 < p r) (hN : 0 < N r)
  (hM' :
    HasDerivAt M
      (4 * Real.pi * r ^ 2 * PhyslibStatisticalMechanics.Stellar.ColdFermi.energy A m (p r)) r)
  (hp' : HasDerivAt p p' r)
  (hN' :
    HasDerivAt N
      (N r *
        PhyslibStatisticalMechanics.Stellar.gravity r (M r)
          (PhyslibStatisticalMechanics.Stellar.ColdFermi.pressure A m (p r)))
      r) :
  PhyslibStatisticalMechanics.Stellar.TOVAt M
      (fun t => PhyslibStatisticalMechanics.Stellar.ColdFermi.pressure A m (p t))
      (PhyslibStatisticalMechanics.Stellar.ColdFermi.energy A m (p r)) r ↔
    HasDerivAt (fun t => N t * PhyslibStatisticalMechanics.Stellar.ColdFermi.chemical m (p t)) 0 r
```

Hypotheses:

- `hA : 0 < A`
- `hm : 0 < m`
- `hr : 0 < r`
- `hgap : 2 * M r < r`
- `hp : 0 < p r`
- `hN : 0 < N r`
- `hM' : HasDerivAt M (4 * Real.pi * r ^ 2 * PhyslibStatisticalMechanics.Stellar.ColdFermi.energy A m (p r)) r`
- `hp' : HasDerivAt p p' r`
- `hN' : HasDerivAt N (N r * PhyslibStatisticalMechanics.Stellar.gravity r (M r) (PhyslibStatisticalMechanics.Stellar.ColdFermi.pressure A m (p r))) r`
