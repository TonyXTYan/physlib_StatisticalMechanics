# Response of a uniformly accelerated Unruh–DeWitt detector

Module `PhyslibStatisticalMechanics.Fields.Detector`, source [`PhyslibStatisticalMechanics/Fields/Detector.lean`](../../../PhyslibStatisticalMechanics/Fields/Detector.lean).

Take the stationary, pointlike, linearly coupled detector model, to leading
order in the coupling. Divide out the squared monopole matrix element.
Positive signed frequency denotes excitation. Work in natural units.

The input is the Wightman prescription in `Vacuum` for a massless scalar
in the four-dimensional Minkowski vacuum, and the rule taking the long-run
rate to be the boundary Fourier transform. We evaluate the actual integral.
Cauchy–Goursat shifts it to the middle of the strip. There the change of
variable u = exp x / (1 + exp x) gives Euler's beta integral. Gamma reflection
then gives the Planck denominator. The pole is avoided at every stage.

There is no claim here about finite-time switching or a derivation of the
detector coupling from a microscopic apparatus.

### `PhyslibStatisticalMechanics.Detector.contour_beta`

At the middle of the analytic strip the kernel is the derivative of
a logistic function. The remaining phase becomes a pair of complex powers.

```lean
theorem PhyslibStatisticalMechanics.Detector.contour_beta (ω : ℝ) :
  PhyslibStatisticalMechanics.Vacuum.contour ω (-Real.pi) =
    ↑(Real.exp (-Real.pi * ω)) * (1 - ↑ω * Complex.I).betaIntegral (1 + ↑ω * Complex.I)
```

### `PhyslibStatisticalMechanics.Detector.response`

Closed form for the stationary response per unit squared coupling and
squared transition matrix element at a > 0. A negative gap denotes decay.

```lean
def PhyslibStatisticalMechanics.Detector.response (a Δ : ℝ) : ℝ
```

Definition:

```lean
def response (a Δ : ℝ) : ℝ :=
  if Δ = 0 then a / (4*π^2) else Δ / (2*π*(exp (2*π*Δ/a) - 1))
```

### `PhyslibStatisticalMechanics.Detector.spectrum`

Restoring the physical normalisation and acceleration, with dτ = dx/a.

```lean
theorem PhyslibStatisticalMechanics.Detector.spectrum {a : ℝ} (ha : 0 < a) (Δ : ℝ) {y : ℝ}
  (hy : y ∈ PhyslibStatisticalMechanics.Vacuum.strip) :
  ↑(a / (4 * Real.pi ^ 2)) * PhyslibStatisticalMechanics.Vacuum.contour (Δ / a) y =
    ↑(PhyslibStatisticalMechanics.Detector.response a Δ)
```

Hypotheses:

- `ha : 0 < a`
- `hy : y ∈ PhyslibStatisticalMechanics.Vacuum.strip`

### `PhyslibStatisticalMechanics.Detector.regulated`

The regularised stationary detector integral. The oscillating test
factor is evaluated on real time, the kernel at τ − iε.

```lean
def PhyslibStatisticalMechanics.Detector.regulated (a Δ ε : ℝ) : ℂ
```

Definition:

```lean
def regulated (a Δ ε : ℝ) : ℂ :=
  ∫ τ : ℝ, Complex.exp (-Δ*I*τ) *
    (↑(a^2 / (4*π^2) : ℝ) * Vacuum.kernel (a*(τ-ε*I)))
```

### `PhyslibStatisticalMechanics.Detector.regulated_eq`

Exact Fourier integral for any positive regulator smaller than the
distance to the next pole. Its regulator dependence is an exponential.

```lean
theorem PhyslibStatisticalMechanics.Detector.regulated_eq {a ε : ℝ} (ha : 0 < a) (Δ : ℝ) (hε : 0 < ε)
  (hε' : ε < 2 * Real.pi / a) :
  PhyslibStatisticalMechanics.Detector.regulated a Δ ε =
    ↑(Real.exp (Δ * ε) * PhyslibStatisticalMechanics.Detector.response a Δ)
```

Hypotheses:

- `ha : 0 < a`
- `hε : 0 < ε`
- `hε' : ε < 2 * Real.pi / a`

### `PhyslibStatisticalMechanics.Detector.fourier_limit`

The iε boundary prescription gives the Planck response, including
the removable zero-gap case. No contour crosses the coincidence pole.

```lean
theorem PhyslibStatisticalMechanics.Detector.fourier_limit {a : ℝ} (ha : 0 < a) (Δ : ℝ) :
  Filter.Tendsto (PhyslibStatisticalMechanics.Detector.regulated a Δ) (nhdsWithin 0 (Set.Ioi 0))
    (nhds ↑(PhyslibStatisticalMechanics.Detector.response a Δ))
```

Hypotheses:

- `ha : 0 < a`

### `PhyslibStatisticalMechanics.Detector.zero_gap`

The removable zero-gap value is the two-sided limit.

```lean
theorem PhyslibStatisticalMechanics.Detector.zero_gap {a : ℝ} (ha : 0 < a) :
  Filter.Tendsto (PhyslibStatisticalMechanics.Detector.response a) (nhdsWithin 0 {0}ᶜ)
    (nhds (a / (4 * Real.pi ^ 2)))
```

Hypotheses:

- `ha : 0 < a`

### `PhyslibStatisticalMechanics.Detector.rate`

Leading transition rate for real coupling g and unit transition
matrix element. For a positive gap Δ, use Δ for excitation and −Δ for decay.

```lean
def PhyslibStatisticalMechanics.Detector.rate (g a Δ : ℝ) : ℝ
```

Definition:

```lean
def rate (g a Δ : ℝ) := g^2 * response a Δ
```

### `PhyslibStatisticalMechanics.Detector.detailed_balance`

Detailed balance follows from the Fourier integral.

```lean
theorem PhyslibStatisticalMechanics.Detector.detailed_balance {a : ℝ} (g : ℝ) (_ha : 0 < a) (Δ : ℝ) :
  PhyslibStatisticalMechanics.Detector.rate g a (-Δ) =
    Real.exp (2 * Real.pi * Δ / a) * PhyslibStatisticalMechanics.Detector.rate g a Δ
```

Hypotheses:

- `_ha : 0 < a`

### `PhyslibStatisticalMechanics.Detector.spontaneous`

The difference of downward and upward rates is the spontaneous
inertial decay rate, independent of a.

```lean
theorem PhyslibStatisticalMechanics.Detector.spontaneous {a Δ : ℝ} (g : ℝ) (ha : 0 < a) (hΔ : 0 < Δ) :
  PhyslibStatisticalMechanics.Detector.rate g a (-Δ) -
      PhyslibStatisticalMechanics.Detector.rate g a Δ =
    g ^ 2 * Δ / (2 * Real.pi)
```

Hypotheses:

- `ha : 0 < a`
- `hΔ : 0 < Δ`

### `PhyslibStatisticalMechanics.Detector.positive`

Both transitions occur when a, the gap and the squared coupling are positive.

```lean
theorem PhyslibStatisticalMechanics.Detector.positive {a Δ g : ℝ} (hg : g ≠ 0) (ha : 0 < a) (hΔ : 0 < Δ) :
  0 < PhyslibStatisticalMechanics.Detector.rate g a Δ ∧
    0 < PhyslibStatisticalMechanics.Detector.rate g a (-Δ)
```

Hypotheses:

- `hg : g ≠ 0`
- `ha : 0 < a`
- `hΔ : 0 < Δ`

### `PhyslibStatisticalMechanics.Detector.inertial_up`

Positive-gap excitation stops in the inertial limit. This is a limit
of the accelerated model. Its formula is specified only for a > 0.

```lean
theorem PhyslibStatisticalMechanics.Detector.inertial_up {Δ : ℝ} (g : ℝ) (hΔ : 0 < Δ) :
  Filter.Tendsto (fun a => PhyslibStatisticalMechanics.Detector.rate g a Δ)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
```

Hypotheses:

- `hΔ : 0 < Δ`

### `PhyslibStatisticalMechanics.Detector.inertial_down`

For a positive gap, downward transitions survive in the inertial limit.

```lean
theorem PhyslibStatisticalMechanics.Detector.inertial_down {Δ : ℝ} (g : ℝ) (hΔ : 0 < Δ) :
  Filter.Tendsto (fun a => PhyslibStatisticalMechanics.Detector.rate g a (-Δ))
    (nhdsWithin 0 (Set.Ioi 0)) (nhds (g ^ 2 * Δ / (2 * Real.pi)))
```

Hypotheses:

- `hΔ : 0 < Δ`

### `PhyslibStatisticalMechanics.Detector.regulated_integrable`

The integrand at a finite displacement inside the analytic strip is
integrable, for excitation, de-excitation and the zero-gap limit.

```lean
theorem PhyslibStatisticalMechanics.Detector.regulated_integrable {a ε : ℝ} (ha : 0 < a) (Δ : ℝ)
  (hε : 0 < ε) (hε' : ε < 2 * Real.pi / a) :
  MeasureTheory.Integrable
    (fun τ =>
      Complex.exp (-↑Δ * Complex.I * ↑τ) *
        (↑(a ^ 2 / (4 * Real.pi ^ 2)) *
          PhyslibStatisticalMechanics.Vacuum.kernel (↑a * (↑τ - ↑ε * Complex.I))))
    MeasureTheory.volume
```

Hypotheses:

- `ha : 0 < a`
- `hε : 0 < ε`
- `hε' : ε < 2 * Real.pi / a`
