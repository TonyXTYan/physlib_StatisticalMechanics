# Maxwell–Jüttner gas in its rest frame

Module `PhyslibStatisticalMechanics.Relativistic.Juttner`, source [`PhyslibStatisticalMechanics/Relativistic/Juttner.lean`](../../../PhyslibStatisticalMechanics/Relativistic/Juttner.lean).

Assume an isotropic classical ideal gas of massive particles at positive temperature.
Write u = |p|/(mc), z = mc²/(k_B T) and γ = √(1+u²). We use the rest-frame momentum
volume d³p, suppressing the constant factor 4π(mc)³. In particular there is no extra
1/γ in the radial probability law. Subtracting the rest energy in the exponential
multiplies every unnormalised integral by exp z and leaves expectations unchanged.

We prove convergence, identify the normaliser using the hyperbolic integral for K₂,
derive the ideal-gas pressure from momentum flux and relate the energy fluctuations
to the temperature derivative. The moment recurrence gives the ultra-relativistic
and nonrelativistic limits. All integrals here are continuum integrals.

### `PhyslibStatisticalMechanics.Juttner.lorentz`

Lorentz factor as a function of the magnitude of momentum in units of mc.

```lean
def PhyslibStatisticalMechanics.Juttner.lorentz (u : ℝ) : ℝ
```

Definition:

```lean
def lorentz (u : ℝ) := √(1 + u^2)
```

### `PhyslibStatisticalMechanics.Juttner.kinetic`

Kinetic energy divided by the rest energy.

```lean
def PhyslibStatisticalMechanics.Juttner.kinetic (u : ℝ) : ℝ
```

Definition:

```lean
def kinetic (u : ℝ) := lorentz u - 1
```

### `PhyslibStatisticalMechanics.Juttner.weight`

The Boltzmann factor with the rest energy subtracted.

```lean
def PhyslibStatisticalMechanics.Juttner.weight (z u : ℝ) : ℝ
```

Definition:

```lean
def weight (z u : ℝ) := exp (-z * kinetic u)
```

### `PhyslibStatisticalMechanics.Juttner.density`

Radial weight for the rest-frame measure d³p.

```lean
def PhyslibStatisticalMechanics.Juttner.density (z u : ℝ) : ℝ
```

Definition:

```lean
def density (z u : ℝ) := u^2 * weight z u
```

### `PhyslibStatisticalMechanics.Juttner.moment`

Unnormalised nth moment of the kinetic energy in units of mc².

```lean
def PhyslibStatisticalMechanics.Juttner.moment (n : ℕ) (z : ℝ) : ℝ
```

Definition:

```lean
def moment (n : ℕ) (z : ℝ) := ∫ u in Ioi 0, kinetic u ^ n * density z u
```

### `PhyslibStatisticalMechanics.Juttner.scaledZ`

Radial partition integral with the constant rest energy removed.

```lean
def PhyslibStatisticalMechanics.Juttner.scaledZ (z : ℝ) : ℝ
```

Definition:

```lean
def scaledZ (z : ℝ) := ∫ u in Ioi 0, density z u
```

### `PhyslibStatisticalMechanics.Juttner.mean`

Normalised expectation of a radial observable, provided it is integrable.

```lean
def PhyslibStatisticalMechanics.Juttner.mean (z : ℝ) (f : ℝ → ℝ) : ℝ
```

Definition:

```lean
def mean (z : ℝ) (f : ℝ → ℝ) := (∫ u in Ioi 0, f u * density z u) / scaledZ z
```

### `PhyslibStatisticalMechanics.Juttner.lorentz_sq`

Mass shell with positive rest mass.

```lean
theorem PhyslibStatisticalMechanics.Juttner.lorentz_sq (u : ℝ) :
  PhyslibStatisticalMechanics.Juttner.lorentz u ^ 2 = 1 + u ^ 2
```

### `PhyslibStatisticalMechanics.Juttner.one_le_lorentz`

The Lorentz factor is at least one.

```lean
theorem PhyslibStatisticalMechanics.Juttner.one_le_lorentz (u : ℝ) :
  1 ≤ PhyslibStatisticalMechanics.Juttner.lorentz u
```

### `PhyslibStatisticalMechanics.Juttner.lorentz_pos`

Positive rest mass excludes a zero Lorentz factor.

```lean
theorem PhyslibStatisticalMechanics.Juttner.lorentz_pos (u : ℝ) :
  0 < PhyslibStatisticalMechanics.Juttner.lorentz u
```

### `PhyslibStatisticalMechanics.Juttner.lt_lorentz`

Massive particles have speed strictly below c.

```lean
theorem PhyslibStatisticalMechanics.Juttner.lt_lorentz (u : ℝ) :
  u < PhyslibStatisticalMechanics.Juttner.lorentz u
```

### `PhyslibStatisticalMechanics.Juttner.kinetic_bounds`

The relativistic kinetic energy lies between zero and pc.

```lean
theorem PhyslibStatisticalMechanics.Juttner.kinetic_bounds {u : ℝ} (hu : 0 ≤ u) :
  0 ≤ PhyslibStatisticalMechanics.Juttner.kinetic u ∧
    PhyslibStatisticalMechanics.Juttner.kinetic u ≤ u
```

Hypotheses:

- `hu : 0 ≤ u`

### `PhyslibStatisticalMechanics.Juttner.lorentz_deriv`

Differentiating the dispersion gives the particle speed in units of c.

```lean
theorem PhyslibStatisticalMechanics.Juttner.lorentz_deriv (u : ℝ) :
  HasDerivAt PhyslibStatisticalMechanics.Juttner.lorentz
    (u / PhyslibStatisticalMechanics.Juttner.lorentz u) u
```

### `PhyslibStatisticalMechanics.Juttner.tail_limit`

Exponential decay dominates every power of momentum, including all boundary
terms used in the momentum integrations by parts.

```lean
theorem PhyslibStatisticalMechanics.Juttner.tail_limit {z : ℝ} (n : ℕ) (hz : 0 < z) :
  Filter.Tendsto (fun u => u ^ n * PhyslibStatisticalMechanics.Juttner.weight z u) Filter.atTop
    (nhds 0)
```

Hypotheses:

- `hz : 0 < z`

### `PhyslibStatisticalMechanics.Juttner.moment_integrable`

Every nonnegative integer energy moment exists at positive inverse temperature.

```lean
theorem PhyslibStatisticalMechanics.Juttner.moment_integrable {z : ℝ} (n : ℕ) (hz : 0 < z) :
  MeasureTheory.IntegrableOn
    (fun u =>
      PhyslibStatisticalMechanics.Juttner.kinetic u ^ n *
        PhyslibStatisticalMechanics.Juttner.density z u)
    (Set.Ioi 0) MeasureTheory.volume
```

Hypotheses:

- `hz : 0 < z`

### `PhyslibStatisticalMechanics.Juttner.scaledZ_pos`

The partition integral is strictly positive.

```lean
theorem PhyslibStatisticalMechanics.Juttner.scaledZ_pos {z : ℝ} (hz : 0 < z) :
  0 < PhyslibStatisticalMechanics.Juttner.scaledZ z
```

Hypotheses:

- `hz : 0 < z`

### `PhyslibStatisticalMechanics.Juttner.moment_zero`

The zeroth moment is the partition integral with the rest energy removed.

```lean
theorem PhyslibStatisticalMechanics.Juttner.moment_zero (z : ℝ) :
  PhyslibStatisticalMechanics.Juttner.moment 0 z = PhyslibStatisticalMechanics.Juttner.scaledZ z
```

### `PhyslibStatisticalMechanics.Juttner.mean_one`

The scaled density gives a probability measure after normalisation.

```lean
theorem PhyslibStatisticalMechanics.Juttner.mean_one {z : ℝ} (hz : 0 < z) :
  (PhyslibStatisticalMechanics.Juttner.mean z fun x => 1) = 1
```

Hypotheses:

- `hz : 0 < z`

### `PhyslibStatisticalMechanics.Juttner.pressure`

Pressure divided by the number density and k_B T. The momentum flux
along any axis is a third of p⋅v on angular averaging.

```lean
def PhyslibStatisticalMechanics.Juttner.pressure (z : ℝ) : ℝ
```

Definition:

```lean
def pressure (z : ℝ) := z / 3 * mean z (fun u => u^2 / lorentz u)
```

### `PhyslibStatisticalMechanics.Juttner.pressure_eq_one`

Integrating the derivative of u³ exp(−z(γ−1)) yields the ideal gas law.
The boundary term at infinity vanishes for every z > 0.

```lean
theorem PhyslibStatisticalMechanics.Juttner.pressure_eq_one {z : ℝ} (hz : 0 < z) :
  PhyslibStatisticalMechanics.Juttner.pressure z = 1
```

Hypotheses:

- `hz : 0 < z`

### `PhyslibStatisticalMechanics.Juttner.speed`

Speed in units of c.

```lean
def PhyslibStatisticalMechanics.Juttner.speed (u : ℝ) : ℝ
```

Definition:

```lean
def speed (u : ℝ) := u / lorentz u
```

### `PhyslibStatisticalMechanics.Juttner.mean_speed_bounds`

At finite positive temperature massive particles travel at positive mean speed below c.

```lean
theorem PhyslibStatisticalMechanics.Juttner.mean_speed_bounds {z : ℝ} (hz : 0 < z) :
  0 < PhyslibStatisticalMechanics.Juttner.mean z PhyslibStatisticalMechanics.Juttner.speed ∧
    PhyslibStatisticalMechanics.Juttner.mean z PhyslibStatisticalMechanics.Juttner.speed < 1
```

Hypotheses:

- `hz : 0 < z`

### `PhyslibStatisticalMechanics.Juttner.mean_speed`

The mean speed follows from a second momentum integral. This expression uses
the scaled normaliser so all exponentials have nonpositive arguments.

```lean
theorem PhyslibStatisticalMechanics.Juttner.mean_speed {z : ℝ} (hz : 0 < z) :
  PhyslibStatisticalMechanics.Juttner.mean z PhyslibStatisticalMechanics.Juttner.speed =
    2 * (z + 1) / (z ^ 3 * PhyslibStatisticalMechanics.Juttner.scaledZ z)
```

Hypotheses:

- `hz : 0 < z`

### `PhyslibStatisticalMechanics.Juttner.besselK2`

Modified Bessel function K₂ on positive arguments, defined by its
hyperbolic integral representation.

```lean
def PhyslibStatisticalMechanics.Juttner.besselK2 (z : ℝ) : ℝ
```

Definition:

```lean
def besselK2 (z : ℝ) := ∫ t in Ioi 0, cosh (2*t) * exp (-z * cosh t)
```

### `PhyslibStatisticalMechanics.Juttner.scaledZ_eq_bessel`

The rest-frame radial normaliser. Substitute u = sinh t in K₂ and
integrate the derivative of u γ exp(−z(γ−1)).

```lean
theorem PhyslibStatisticalMechanics.Juttner.scaledZ_eq_bessel {z : ℝ} (hz : 0 < z) :
  PhyslibStatisticalMechanics.Juttner.scaledZ z =
    Real.exp z * PhyslibStatisticalMechanics.Juttner.besselK2 z / z
```

Hypotheses:

- `hz : 0 < z`

### `PhyslibStatisticalMechanics.Juttner.unscaled_integral`

With the rest energy retained, the momentum integral is K₂(z)/z.

```lean
theorem PhyslibStatisticalMechanics.Juttner.unscaled_integral {z : ℝ} (hz : 0 < z) :
  ∫ (u : ℝ) in Set.Ioi 0, u ^ 2 * Real.exp (-z * PhyslibStatisticalMechanics.Juttner.lorentz u) =
    PhyslibStatisticalMechanics.Juttner.besselK2 z / z
```

Hypotheses:

- `hz : 0 < z`

### `PhyslibStatisticalMechanics.Juttner.moment_deriv`

Differentiation under the integral is justified on z' > z/2 by the
integrable next energy moment evaluated at z/2.

```lean
theorem PhyslibStatisticalMechanics.Juttner.moment_deriv {z : ℝ} (n : ℕ) (hz : 0 < z) :
  HasDerivAt (PhyslibStatisticalMechanics.Juttner.moment n)
    (-PhyslibStatisticalMechanics.Juttner.moment (n + 1) z) z
```

Hypotheses:

- `hz : 0 < z`

### `PhyslibStatisticalMechanics.Juttner.energy`

Mean kinetic energy in units of mc².

```lean
def PhyslibStatisticalMechanics.Juttner.energy (z : ℝ) : ℝ
```

Definition:

```lean
def energy (z : ℝ) := moment 1 z / scaledZ z
```

### `PhyslibStatisticalMechanics.Juttner.capacity`

Heat capacity per particle in units of k_B, written as the variance of
X = z(γ−1).

```lean
def PhyslibStatisticalMechanics.Juttner.capacity (z : ℝ) : ℝ
```

Definition:

```lean
def capacity (z : ℝ) := z^2 * (moment 2 z / scaledZ z - energy z ^ 2)
```

### `PhyslibStatisticalMechanics.Juttner.mean_scaled`

The first moment measures the mean kinetic energy in units of k_B T.

```lean
theorem PhyslibStatisticalMechanics.Juttner.mean_scaled (z : ℝ) :
  (PhyslibStatisticalMechanics.Juttner.mean z fun u =>
      z * PhyslibStatisticalMechanics.Juttner.kinetic u) =
    z * PhyslibStatisticalMechanics.Juttner.energy z
```

### `PhyslibStatisticalMechanics.Juttner.log_scaledZ_deriv`

The derivative of a log partition sum gives minus the mean kinetic energy
in rest-energy units because the rest energy was subtracted.

```lean
theorem PhyslibStatisticalMechanics.Juttner.log_scaledZ_deriv {z : ℝ} (hz : 0 < z) :
  HasDerivAt (fun y => Real.log (PhyslibStatisticalMechanics.Juttner.scaledZ y))
    (-PhyslibStatisticalMechanics.Juttner.energy z) z
```

Hypotheses:

- `hz : 0 < z`

### `PhyslibStatisticalMechanics.Juttner.capacity_deriv`

Temperature response. At t = k_B T/(mc²) the derivative of the mean
kinetic energy in rest-energy units equals the dimensionless heat capacity.

```lean
theorem PhyslibStatisticalMechanics.Juttner.capacity_deriv {t : ℝ} (ht : 0 < t) :
  HasDerivAt (fun y => PhyslibStatisticalMechanics.Juttner.energy (1 / y))
    (PhyslibStatisticalMechanics.Juttner.capacity (1 / t)) t
```

Hypotheses:

- `ht : 0 < t`

### `PhyslibStatisticalMechanics.Juttner.capacity_eq_fluctuation`

The same capacity is the mean squared deviation of the dimensionless
kinetic energy. The result includes the full rest-frame integration measure.

```lean
theorem PhyslibStatisticalMechanics.Juttner.capacity_eq_fluctuation {z : ℝ} (hz : 0 < z) :
  PhyslibStatisticalMechanics.Juttner.capacity z =
    PhyslibStatisticalMechanics.Juttner.mean z fun u =>
      (z * PhyslibStatisticalMechanics.Juttner.kinetic u -
          z * PhyslibStatisticalMechanics.Juttner.energy z) ^
        2
```

Hypotheses:

- `hz : 0 < z`

### `PhyslibStatisticalMechanics.Juttner.capacity_nonneg`

Fluctuations give nonnegative heat capacity for this non-interacting gas.

```lean
theorem PhyslibStatisticalMechanics.Juttner.capacity_nonneg {z : ℝ} (hz : 0 < z) :
  0 ≤ PhyslibStatisticalMechanics.Juttner.capacity z
```

Hypotheses:

- `hz : 0 < z`

## Moment recurrence and limiting temperatures

### `PhyslibStatisticalMechanics.Juttner.scaledMoment`

The nth moment of X = z(γ−1), the kinetic energy in units of k_B T.

```lean
def PhyslibStatisticalMechanics.Juttner.scaledMoment (n : ℕ) (z : ℝ) : ℝ
```

Definition:

```lean
def scaledMoment (n : ℕ) (z : ℝ) := z^n * moment n z / scaledZ z
```

### `PhyslibStatisticalMechanics.Juttner.reducedMoment`

The nth moment of X with an additional factor 1/γ in the integrand.
The denominator is still the rest-frame normaliser.

```lean
def PhyslibStatisticalMechanics.Juttner.reducedMoment (n : ℕ) (z : ℝ) : ℝ
```

Definition:

```lean
def reducedMoment (n : ℕ) (z : ℝ) :=
  z^n * (∫ u in Ioi 0, kinetic u ^ n * density z u / lorentz u) / scaledZ z
```

### `PhyslibStatisticalMechanics.Juttner.reduced_bounds`

The reduced moments are bounded by their rest-frame counterparts.

```lean
theorem PhyslibStatisticalMechanics.Juttner.reduced_bounds {z : ℝ} (n : ℕ) (hz : 0 < z) :
  0 ≤ PhyslibStatisticalMechanics.Juttner.reducedMoment n z ∧
    PhyslibStatisticalMechanics.Juttner.reducedMoment n z ≤
      PhyslibStatisticalMechanics.Juttner.scaledMoment n z
```

Hypotheses:

- `hz : 0 < z`

### `PhyslibStatisticalMechanics.Juttner.reduced_succ`

Removing one power of X from a reduced moment.

```lean
theorem PhyslibStatisticalMechanics.Juttner.reduced_succ {z : ℝ} (n : ℕ) (hz : 0 < z) :
  PhyslibStatisticalMechanics.Juttner.reducedMoment (n + 1) z =
    z *
      (PhyslibStatisticalMechanics.Juttner.scaledMoment n z -
        PhyslibStatisticalMechanics.Juttner.reducedMoment n z)
```

Hypotheses:

- `hz : 0 < z`

### `PhyslibStatisticalMechanics.Juttner.recurrence`

Integration by parts with u³(γ−1)ⁿ exp(−z(γ−1)). This relation holds for all
integer moments and controls both temperature limits without interchanging a
limit and an improper integral.

```lean
theorem PhyslibStatisticalMechanics.Juttner.recurrence {z : ℝ} (n : ℕ) (hz : 0 < z) :
  PhyslibStatisticalMechanics.Juttner.scaledMoment (n + 1) z +
      PhyslibStatisticalMechanics.Juttner.reducedMoment (n + 1) z =
    (3 + ↑n) * PhyslibStatisticalMechanics.Juttner.scaledMoment n z +
      ↑n * PhyslibStatisticalMechanics.Juttner.reducedMoment n z
```

Hypotheses:

- `hz : 0 < z`

### `PhyslibStatisticalMechanics.Juttner.gammaMoment`

Moments of the unit-scale gamma law with shape parameter a.

```lean
def PhyslibStatisticalMechanics.Juttner.gammaMoment (a : ℝ) : ℕ → ℝ
```

Definition:

```lean
def gammaMoment (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => (a + n) * gammaMoment a n
```

### `PhyslibStatisticalMechanics.Juttner.scaledMoment_zero`

The normalised zeroth moment equals one.

```lean
theorem PhyslibStatisticalMechanics.Juttner.scaledMoment_zero {z : ℝ} (hz : 0 < z) :
  PhyslibStatisticalMechanics.Juttner.scaledMoment 0 z = 1
```

Hypotheses:

- `hz : 0 < z`

### `PhyslibStatisticalMechanics.Juttner.scaledMoment_one`

The first scaled moment is the kinetic energy in units of k_B T.

```lean
theorem PhyslibStatisticalMechanics.Juttner.scaledMoment_one (z : ℝ) :
  PhyslibStatisticalMechanics.Juttner.scaledMoment 1 z =
    z * PhyslibStatisticalMechanics.Juttner.energy z
```

### `PhyslibStatisticalMechanics.Juttner.capacity_eq_moments`

Heat capacity in terms of the first two scaled moments.

```lean
theorem PhyslibStatisticalMechanics.Juttner.capacity_eq_moments (z : ℝ) :
  PhyslibStatisticalMechanics.Juttner.capacity z =
    PhyslibStatisticalMechanics.Juttner.scaledMoment 2 z -
      PhyslibStatisticalMechanics.Juttner.scaledMoment 1 z ^ 2
```

### `PhyslibStatisticalMechanics.Juttner.scaledMoment_bound`

Uniform upper bound obtained from the positive terms in the recurrence.

```lean
theorem PhyslibStatisticalMechanics.Juttner.scaledMoment_bound {z : ℝ} (n : ℕ) (hz : 0 < z) :
  PhyslibStatisticalMechanics.Juttner.scaledMoment n z ≤
    2 ^ n * PhyslibStatisticalMechanics.Juttner.gammaMoment (3 / 2) n
```

Hypotheses:

- `hz : 0 < z`

### `PhyslibStatisticalMechanics.Juttner.hot_moment`

Ultra-relativistic limit. Every scaled kinetic moment tends to the
corresponding shape-3 gamma moment as z decreases to zero.

```lean
theorem PhyslibStatisticalMechanics.Juttner.hot_moment (n : ℕ) :
  Filter.Tendsto (PhyslibStatisticalMechanics.Juttner.scaledMoment n) (nhdsWithin 0 (Set.Ioi 0))
    (nhds (PhyslibStatisticalMechanics.Juttner.gammaMoment 3 n))
```

### `PhyslibStatisticalMechanics.Juttner.cold_moment`

Nonrelativistic limit. The scaled kinetic moments tend to those of the
three-dimensional Maxwell gas as z increases without bound.

```lean
theorem PhyslibStatisticalMechanics.Juttner.cold_moment (n : ℕ) :
  Filter.Tendsto (PhyslibStatisticalMechanics.Juttner.scaledMoment n) Filter.atTop
    (nhds (PhyslibStatisticalMechanics.Juttner.gammaMoment (3 / 2) n))
```

### `PhyslibStatisticalMechanics.Juttner.hot_capacity`

Heat capacity tends to 3 k_B per particle at high temperature.

```lean
theorem PhyslibStatisticalMechanics.Juttner.hot_capacity :
  Filter.Tendsto PhyslibStatisticalMechanics.Juttner.capacity (nhdsWithin 0 (Set.Ioi 0)) (nhds 3)
```

### `PhyslibStatisticalMechanics.Juttner.cold_capacity`

Heat capacity tends to 3 k_B/2 per particle in the cold classical limit.

```lean
theorem PhyslibStatisticalMechanics.Juttner.cold_capacity :
  Filter.Tendsto PhyslibStatisticalMechanics.Juttner.capacity Filter.atTop (nhds (3 / 2))
```
