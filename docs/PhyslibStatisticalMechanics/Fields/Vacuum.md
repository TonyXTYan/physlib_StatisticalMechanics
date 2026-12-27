# The Minkowski vacuum along a uniformly accelerated orbit

Module `PhyslibStatisticalMechanics.Fields.Vacuum`, source [`PhyslibStatisticalMechanics/Fields/Vacuum.lean`](../../../PhyslibStatisticalMechanics/Fields/Vacuum.lean).

Use c = ℏ = k_B = 1 and signature (−,+,+,+). Take as input the massless
real scalar vacuum two-point function in four-dimensional flat spacetime.
Away from the light cone its value is 1/(4π² times the squared interval).
For the Wightman ordering use the boundary value from **below** in complex
proper time. We never integrate through the coincidence pole.

The hyperbola has a stationary pullback. With z the proper time difference
times the proper acceleration, its dimensionless kernel is −1/(4 sinh²(z/2)).
This is holomorphic on −2π < Im z < 0. An estimate uniform on each closed
substrip gives an actual contour shift of the Fourier integral. Imaginary
periodicity alone would not justify such a shift. The detector calculation
uses this result to evaluate the spectrum at the middle of the strip.

### `PhyslibStatisticalMechanics.Vacuum.twoPoint`

Scalar Wightman function at a non-null separation. Here x is the signed
longitudinal displacement with transverse displacement zero, or the spatial
distance when only its square matters.

```lean
def PhyslibStatisticalMechanics.Vacuum.twoPoint (t x : ℝ) : ℝ
```

Definition:

```lean
def twoPoint (t x : ℝ) : ℝ := 1 / (4 * π^2 * (x^2 - t^2))
```

### `PhyslibStatisticalMechanics.Vacuum.boost`

The off-cone correlation is unchanged by a longitudinal boost of rapidity b.

```lean
theorem PhyslibStatisticalMechanics.Vacuum.boost {t x : ℝ} (b : ℝ) (hne : x ^ 2 ≠ t ^ 2) :
  PhyslibStatisticalMechanics.Vacuum.twoPoint (Real.cosh b * t - Real.sinh b * x)
        (Real.cosh b * x - Real.sinh b * t) =
      PhyslibStatisticalMechanics.Vacuum.twoPoint t x ∧
    PhyslibStatisticalMechanics.Vacuum.twoPoint t x ≠ 0
```

Hypotheses:

- `hne : x ^ 2 ≠ t ^ 2`

### `PhyslibStatisticalMechanics.Vacuum.spacelike`

Equal-time correlations at nonzero separation fall as the inverse square.

```lean
theorem PhyslibStatisticalMechanics.Vacuum.spacelike {x : ℝ} (hx : x ≠ 0) :
  0 < PhyslibStatisticalMechanics.Vacuum.twoPoint 0 x ∧
    x ^ 2 * PhyslibStatisticalMechanics.Vacuum.twoPoint 0 x = 1 / (4 * Real.pi ^ 2)
```

Hypotheses:

- `hx : x ≠ 0`

### `PhyslibStatisticalMechanics.Vacuum.time`

Inertial time at proper time τ on the right hyperbola.

```lean
def PhyslibStatisticalMechanics.Vacuum.time (a τ : ℝ) : ℝ
```

Definition:

```lean
def time (a τ : ℝ) : ℝ := sinh (a*τ) / a
```

### `PhyslibStatisticalMechanics.Vacuum.position`

Longitudinal position at proper time τ on the right hyperbola.

```lean
def PhyslibStatisticalMechanics.Vacuum.position (a τ : ℝ) : ℝ
```

Definition:

```lean
def position (a τ : ℝ) : ℝ := cosh (a*τ) / a
```

### `PhyslibStatisticalMechanics.Vacuum.interval`

The separation of any two points on the orbit depends only on the
proper time difference s.

```lean
theorem PhyslibStatisticalMechanics.Vacuum.interval {a : ℝ} (ha : 0 < a) (τ s : ℝ) :
  (PhyslibStatisticalMechanics.Vacuum.position a (τ + s) -
          PhyslibStatisticalMechanics.Vacuum.position a τ) ^
        2 -
      (PhyslibStatisticalMechanics.Vacuum.time a (τ + s) -
          PhyslibStatisticalMechanics.Vacuum.time a τ) ^
        2 =
    -4 * Real.sinh (a * s / 2) ^ 2 / a ^ 2
```

Hypotheses:

- `ha : 0 < a`

### `PhyslibStatisticalMechanics.Vacuum.sample`

Sample the orbit at proper time lag s from its instant of rest.
This is defined away from coincidence for positive acceleration.

```lean
def PhyslibStatisticalMechanics.Vacuum.sample (a s : ℝ) : ℝ
```

Definition:

```lean
def sample (a s : ℝ) := twoPoint (time a s - time a 0) (position a s - position a 0)
```

### `PhyslibStatisticalMechanics.Vacuum.sample_eq`

The interval is timelike. Here the sign of L² is chosen positive
for timelike separation, so the sampled correlation is −1/(4π²L²).

```lean
theorem PhyslibStatisticalMechanics.Vacuum.sample_eq {a : ℝ} (ha : 0 < a) {s : ℝ} (hs : s ≠ 0) :
  have Lsq := 4 * Real.sinh (a * s / 2) ^ 2 / a ^ 2;
  0 < Lsq ∧ PhyslibStatisticalMechanics.Vacuum.sample a s = -1 / (4 * Real.pi ^ 2 * Lsq)
```

Hypotheses:

- `ha : 0 < a`
- `hs : s ≠ 0`

### `PhyslibStatisticalMechanics.Vacuum.worldline_limit`

As acceleration goes to zero the inertial time separation tends to the
proper time lag and the spatial displacement tends to zero.

```lean
theorem PhyslibStatisticalMechanics.Vacuum.worldline_limit {s : ℝ} (hs : s ≠ 0) :
  Filter.Tendsto
      (fun a =>
        PhyslibStatisticalMechanics.Vacuum.time a s - PhyslibStatisticalMechanics.Vacuum.time a 0)
      (nhdsWithin 0 {0}ᶜ) (nhds s) ∧
    Filter.Tendsto
      (fun a =>
        PhyslibStatisticalMechanics.Vacuum.position a s -
          PhyslibStatisticalMechanics.Vacuum.position a 0)
      (nhdsWithin 0 {0}ᶜ) (nhds 0)
```

Hypotheses:

- `hs : s ≠ 0`

### `PhyslibStatisticalMechanics.Vacuum.inertial_limit`

At fixed nonzero lag the inertial value is recovered as a tends to zero.

```lean
theorem PhyslibStatisticalMechanics.Vacuum.inertial_limit {s : ℝ} (hs : s ≠ 0) :
  Filter.Tendsto (fun a => PhyslibStatisticalMechanics.Vacuum.sample a s) (nhdsWithin 0 (Set.Ioi 0))
    (nhds (PhyslibStatisticalMechanics.Vacuum.twoPoint s 0))
```

Hypotheses:

- `hs : s ≠ 0`

### `PhyslibStatisticalMechanics.Vacuum.coincidence_limit`

Subtracting the inertial correlation removes the short-distance
singularity. The finite coincidence limit is proportional to a².

```lean
theorem PhyslibStatisticalMechanics.Vacuum.coincidence_limit {a : ℝ} (ha : 0 < a) :
  Filter.Tendsto
    (fun s =>
      PhyslibStatisticalMechanics.Vacuum.sample a s -
        PhyslibStatisticalMechanics.Vacuum.twoPoint s 0)
    (nhdsWithin 0 {0}ᶜ) (nhds (a ^ 2 / (48 * Real.pi ^ 2)))
```

Hypotheses:

- `ha : 0 < a`

### `PhyslibStatisticalMechanics.Vacuum.kernel`

The dimensionless meromorphic kernel on the accelerated worldline.
Physical normalisation is a²/(4π²). Only values away from poles are used.

```lean
def PhyslibStatisticalMechanics.Vacuum.kernel (z : ℂ) : ℂ
```

Definition:

```lean
def kernel (z : ℂ) : ℂ := -1 / (4 * Complex.sinh (z / 2)^2)
```

### `PhyslibStatisticalMechanics.Vacuum.pullback`

The kernel is the pullback of the stated Minkowski vacuum for distinct points.

```lean
theorem PhyslibStatisticalMechanics.Vacuum.pullback {a : ℝ} (ha : 0 < a) (τ : ℝ) {s : ℝ} (hs : s ≠ 0) :
  ↑(PhyslibStatisticalMechanics.Vacuum.twoPoint
        (PhyslibStatisticalMechanics.Vacuum.time a (τ + s) -
          PhyslibStatisticalMechanics.Vacuum.time a τ)
        (PhyslibStatisticalMechanics.Vacuum.position a (τ + s) -
          PhyslibStatisticalMechanics.Vacuum.position a τ)) =
    ↑a ^ 2 / (4 * ↑Real.pi ^ 2) * PhyslibStatisticalMechanics.Vacuum.kernel (↑a * ↑s)
```

Hypotheses:

- `ha : 0 < a`
- `hs : s ≠ 0`

### `PhyslibStatisticalMechanics.Vacuum.imaginary_period`

Shift by one negative imaginary period. The physical interpretation is
on regular points, with the two edges approached from inside the strip.

```lean
theorem PhyslibStatisticalMechanics.Vacuum.imaginary_period (z : ℂ) :
  PhyslibStatisticalMechanics.Vacuum.kernel (z - 2 * ↑Real.pi * Complex.I) =
    PhyslibStatisticalMechanics.Vacuum.kernel z
```

### `PhyslibStatisticalMechanics.Vacuum.reflection`

Reflect about the middle of the strip, interchanging the two orderings.

```lean
theorem PhyslibStatisticalMechanics.Vacuum.reflection (z : ℂ) :
  PhyslibStatisticalMechanics.Vacuum.kernel (-z - 2 * ↑Real.pi * Complex.I) =
    PhyslibStatisticalMechanics.Vacuum.kernel z
```

### `PhyslibStatisticalMechanics.Vacuum.strip`

Allowed imaginary parts for the dimensionless time difference.

```lean
def PhyslibStatisticalMechanics.Vacuum.strip : Set ℝ
```

Definition:

```lean
def strip : Set ℝ := Ioo (-(2*π)) 0
```

### `PhyslibStatisticalMechanics.Vacuum.differentiableAt_kernel`

Holomorphy in the open strip.

```lean
theorem PhyslibStatisticalMechanics.Vacuum.differentiableAt_kernel (z : ℂ)
  (hz : z.im ∈ PhyslibStatisticalMechanics.Vacuum.strip) :
  DifferentiableAt ℂ PhyslibStatisticalMechanics.Vacuum.kernel z
```

Hypotheses:

- `hz : z.im ∈ PhyslibStatisticalMechanics.Vacuum.strip`

### `PhyslibStatisticalMechanics.Vacuum.weighted`

The sign convention is exp(−i ω z) for positive excitation gap ω.

```lean
def PhyslibStatisticalMechanics.Vacuum.weighted (ω : ℝ) (z : ℂ) : ℂ
```

Definition:

```lean
def weighted (ω : ℝ) (z : ℂ) : ℂ := Complex.exp (-ω * I * z) * kernel z
```

### `PhyslibStatisticalMechanics.Vacuum.majorant`

The Fourier integrand is absolutely bounded by an integrable function,
uniformly over each closed substrip.

```lean
theorem PhyslibStatisticalMechanics.Vacuum.majorant {v w : ℝ} (ω : ℝ)
  (hv : v ∈ PhyslibStatisticalMechanics.Vacuum.strip)
  (hw : w ∈ PhyslibStatisticalMechanics.Vacuum.strip) :
  ∃ C,
    ∀ y ∈ Set.uIcc v w,
      ∀ (x : ℝ),
        ‖PhyslibStatisticalMechanics.Vacuum.weighted ω (↑x + ↑y * Complex.I)‖ ≤ C * (1 + x ^ 2)⁻¹
```

Hypotheses:

- `hv : v ∈ PhyslibStatisticalMechanics.Vacuum.strip`
- `hw : w ∈ PhyslibStatisticalMechanics.Vacuum.strip`

### `PhyslibStatisticalMechanics.Vacuum.integrable`

Every horizontal contour strictly between the poles gives an absolutely
integrable Fourier integrand.

```lean
theorem PhyslibStatisticalMechanics.Vacuum.integrable {y : ℝ} (ω : ℝ)
  (hy : y ∈ PhyslibStatisticalMechanics.Vacuum.strip) :
  MeasureTheory.Integrable
    (fun x => PhyslibStatisticalMechanics.Vacuum.weighted ω (↑x + ↑y * Complex.I))
    MeasureTheory.volume
```

Hypotheses:

- `hy : y ∈ PhyslibStatisticalMechanics.Vacuum.strip`

### `PhyslibStatisticalMechanics.Vacuum.contour`

Fourier integral on the line Im z = y, including the shift of the
exponential. The physical iε prescription is recovered as y increases to 0.

```lean
def PhyslibStatisticalMechanics.Vacuum.contour (ω y : ℝ) : ℂ
```

Definition:

```lean
def contour (ω y : ℝ) : ℂ := ∫ x : ℝ, weighted ω (x + y*I)
```

### `PhyslibStatisticalMechanics.Vacuum.contour_shift`

Cauchy–Goursat and the vanishing sides of expanding rectangles give
equality of all horizontal Fourier integrals in the open strip.

```lean
theorem PhyslibStatisticalMechanics.Vacuum.contour_shift {v w : ℝ} (ω : ℝ)
  (hv : v ∈ PhyslibStatisticalMechanics.Vacuum.strip)
  (hw : w ∈ PhyslibStatisticalMechanics.Vacuum.strip) :
  PhyslibStatisticalMechanics.Vacuum.contour ω v = PhyslibStatisticalMechanics.Vacuum.contour ω w
```

Hypotheses:

- `hv : v ∈ PhyslibStatisticalMechanics.Vacuum.strip`
- `hw : w ∈ PhyslibStatisticalMechanics.Vacuum.strip`
