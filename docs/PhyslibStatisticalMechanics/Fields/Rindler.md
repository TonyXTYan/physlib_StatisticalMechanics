# Rindler clocks and the Unruh thermometer

Module `PhyslibStatisticalMechanics.Fields.Rindler`, source [`PhyslibStatisticalMechanics/Fields/Rindler.lean`](../../../PhyslibStatisticalMechanics/Fields/Rindler.lean).

On the right wedge X > |T| use positive proper distance ρ and coordinate
time t, with arbitrary positive boost scale κ. Then T = ρ sinh(κt),
X = ρ cosh(κt). We compute the metric and proper acceleration. Use
ℏ = k_B = c = 1.

For the Minkowski vacuum and detector model specified in `Detector`,
the temperature inferred by detailed balance is unique for any positive
gap and nonzero coupling. All static Rindler probes then share a single
redshifted temperature, as in the Tolman law. The rate equation for a
weakly coupled two-level probe is an additional Markov assumption.
These are statements about this response and correlation function.
The calculation covers the scalar two-point function along this orbit.

### `PhyslibStatisticalMechanics.Rindler.lapse`

Proper time per coordinate time for a static probe.

```lean
def PhyslibStatisticalMechanics.Rindler.lapse (κ ρ : ℝ) : ℝ
```

Definition:

```lean
def lapse (κ ρ : ℝ) := κ*ρ
```

### `PhyslibStatisticalMechanics.Rindler.acceleration`

Proper acceleration magnitude on the static orbit ρ > 0.

```lean
def PhyslibStatisticalMechanics.Rindler.acceleration (ρ : ℝ) : ℝ
```

Definition:

```lean
def acceleration (ρ : ℝ) := 1/ρ
```

### `PhyslibStatisticalMechanics.Rindler.time`

Minkowski time coordinate.

```lean
def PhyslibStatisticalMechanics.Rindler.time (κ ρ t : ℝ) : ℝ
```

Definition:

```lean
def time (κ ρ t : ℝ) := ρ * sinh (κ*t)
```

### `PhyslibStatisticalMechanics.Rindler.position`

Minkowski longitudinal coordinate.

```lean
def PhyslibStatisticalMechanics.Rindler.position (κ ρ t : ℝ) : ℝ
```

Definition:

```lean
def position (κ ρ t : ℝ) := ρ * cosh (κ*t)
```

### `PhyslibStatisticalMechanics.Rindler.metric`

The pullback metric on any differentiable path in wedge coordinates.
In particular, a static clock measures proper time κρ dt.

```lean
theorem PhyslibStatisticalMechanics.Rindler.metric (κ : ℝ) {r t : ℝ → ℝ} {s u v : ℝ} (hr : HasDerivAt r u s)
  (ht : HasDerivAt t v s) :
  deriv (fun l => PhyslibStatisticalMechanics.Rindler.position κ (r l) (t l)) s ^ 2 -
      deriv (fun l => PhyslibStatisticalMechanics.Rindler.time κ (r l) (t l)) s ^ 2 =
    u ^ 2 - (PhyslibStatisticalMechanics.Rindler.lapse κ (r s) * v) ^ 2
```

Hypotheses:

- `hr : HasDerivAt r u s`
- `ht : HasDerivAt t v s`

### `PhyslibStatisticalMechanics.Rindler.orbit`

The fixed-ρ worldline stays in the right wedge and is exactly the
orbit of `Vacuum.pullback` in proper time.

```lean
theorem PhyslibStatisticalMechanics.Rindler.orbit {ρ : ℝ} (κ t : ℝ) (hρ : 0 < ρ) :
  |PhyslibStatisticalMechanics.Rindler.time κ ρ t| <
      PhyslibStatisticalMechanics.Rindler.position κ ρ t ∧
    PhyslibStatisticalMechanics.Rindler.time κ ρ t =
        PhyslibStatisticalMechanics.Vacuum.time (PhyslibStatisticalMechanics.Rindler.acceleration ρ)
          (PhyslibStatisticalMechanics.Rindler.lapse κ ρ * t) ∧
      PhyslibStatisticalMechanics.Rindler.position κ ρ t =
        PhyslibStatisticalMechanics.Vacuum.position
          (PhyslibStatisticalMechanics.Rindler.acceleration ρ)
          (PhyslibStatisticalMechanics.Rindler.lapse κ ρ * t)
```

Hypotheses:

- `hρ : 0 < ρ`

### `PhyslibStatisticalMechanics.Rindler.proper_acceleration`

The unit timelike velocity and spacelike four-acceleration along
the proper-time orbit, with acceleration magnitude a.

```lean
theorem PhyslibStatisticalMechanics.Rindler.proper_acceleration {a : ℝ} (ha : 0 < a) (τ : ℝ) :
  deriv (PhyslibStatisticalMechanics.Vacuum.position a) τ ^ 2 -
        deriv (PhyslibStatisticalMechanics.Vacuum.time a) τ ^ 2 =
      -1 ∧
    deriv (deriv (PhyslibStatisticalMechanics.Vacuum.position a)) τ ^ 2 -
        deriv (deriv (PhyslibStatisticalMechanics.Vacuum.time a)) τ ^ 2 =
      a ^ 2
```

Hypotheses:

- `ha : 0 < a`

### `PhyslibStatisticalMechanics.Rindler.temperature`

Temperature in local proper time for acceleration a.

```lean
def PhyslibStatisticalMechanics.Rindler.temperature (a : ℝ) : ℝ
```

Definition:

```lean
def temperature (a : ℝ) : ℝ := a/(2*π)
```

### `PhyslibStatisticalMechanics.Rindler.reference`

Temperature in the reference time t.

```lean
def PhyslibStatisticalMechanics.Rindler.reference (κ : ℝ) : ℝ
```

Definition:

```lean
def reference (κ : ℝ) : ℝ := κ/(2*π)
```

### `PhyslibStatisticalMechanics.Rindler.tolman`

The boost scale rescales the reference temperature but leaves the
proper temperature equal to 1/(2πρ).

```lean
theorem PhyslibStatisticalMechanics.Rindler.tolman {ρ : ℝ} (κ : ℝ) (hρ : 0 < ρ) :
  PhyslibStatisticalMechanics.Rindler.temperature
        (PhyslibStatisticalMechanics.Rindler.acceleration ρ) =
      1 / (2 * Real.pi * ρ) ∧
    PhyslibStatisticalMechanics.Rindler.lapse κ ρ *
        PhyslibStatisticalMechanics.Rindler.temperature
          (PhyslibStatisticalMechanics.Rindler.acceleration ρ) =
      PhyslibStatisticalMechanics.Rindler.reference κ
```

Hypotheses:

- `hρ : 0 < ρ`

### `PhyslibStatisticalMechanics.Rindler.boost_reflection`

The KMS reflection of the accelerated two-point kernel in boost time.
Boundary values are taken from the interior as in `Vacuum`.

```lean
theorem PhyslibStatisticalMechanics.Rindler.boost_reflection {κ : ℝ} (hκ : 0 < κ) (z : ℂ) :
  PhyslibStatisticalMechanics.Vacuum.kernel
      (↑κ * (-z - ↑(1 / PhyslibStatisticalMechanics.Rindler.reference κ) * Complex.I)) =
    PhyslibStatisticalMechanics.Vacuum.kernel (↑κ * z)
```

Hypotheses:

- `hκ : 0 < κ`

### `PhyslibStatisticalMechanics.Rindler.temperature_iff`

A positive-gap thermometer selects a unique temperature from the
actual upward and downward rates. This is the Unruh temperature for the
stationary vacuum response evaluated by `Detector.fourier_limit`.

```lean
theorem PhyslibStatisticalMechanics.Rindler.temperature_iff {a g T Δ : ℝ} (ha : 0 < a) (hΔ : 0 < Δ)
  (hg : g ≠ 0) (hT : 0 < T) :
  PhyslibStatisticalMechanics.Detector.rate g a (-Δ) =
      Real.exp (Δ / T) * PhyslibStatisticalMechanics.Detector.rate g a Δ ↔
    T = PhyslibStatisticalMechanics.Rindler.temperature a
```

Hypotheses:

- `ha : 0 < a`
- `hΔ : 0 < Δ`
- `hg : g ≠ 0`
- `hT : 0 < T`

### `PhyslibStatisticalMechanics.Rindler.total`

Total population relaxation rate of the probe.

```lean
def PhyslibStatisticalMechanics.Rindler.total (g a Δ : ℝ) : ℝ
```

Definition:

```lean
def total (g a Δ : ℝ) := Detector.rate g a Δ + Detector.rate g a (-Δ)
```

### `PhyslibStatisticalMechanics.Rindler.rates`

The spectral rates realise precisely the pair used in the thermal
master equation, including when the gap vanishes.

```lean
theorem PhyslibStatisticalMechanics.Rindler.rates {a : ℝ} (g Δ : ℝ) (ha : 0 < a) :
  PhyslibStatisticalMechanics.Detector.rate g a Δ =
      PhyslibStatisticalMechanics.Quantum.DetailedBalance.upRate
        (1 / PhyslibStatisticalMechanics.Rindler.temperature a) Δ
        (PhyslibStatisticalMechanics.Rindler.total g a Δ) ∧
    PhyslibStatisticalMechanics.Detector.rate g a (-Δ) =
      PhyslibStatisticalMechanics.Quantum.DetailedBalance.downRate
        (1 / PhyslibStatisticalMechanics.Rindler.temperature a) Δ
        (PhyslibStatisticalMechanics.Rindler.total g a Δ)
```

Hypotheses:

- `ha : 0 < a`

### `PhyslibStatisticalMechanics.Rindler.total_pos`

A detector at nonzero coupling relaxes at a strictly positive rate.

```lean
theorem PhyslibStatisticalMechanics.Rindler.total_pos {a g Δ : ℝ} (ha : 0 < a) (hg : g ≠ 0) (hΔ : 0 ≤ Δ) :
  0 < PhyslibStatisticalMechanics.Rindler.total g a Δ
```

Hypotheses:

- `ha : 0 < a`
- `hg : g ≠ 0`
- `hΔ : 0 ≤ Δ`

### `PhyslibStatisticalMechanics.Rindler.population`

The steady excited population is the same one obtained by the
supported thermometers in the static gravitational calculation.

```lean
theorem PhyslibStatisticalMechanics.Rindler.population {a g Δ : ℝ} (ha : 0 < a) (hg : g ≠ 0) (hΔ : 0 ≤ Δ) :
  PhyslibStatisticalMechanics.Detector.rate g a Δ /
      PhyslibStatisticalMechanics.Rindler.total g a Δ =
    PhyslibStatisticalMechanics.Tolman.excited Δ (PhyslibStatisticalMechanics.Rindler.temperature a)
```

Hypotheses:

- `ha : 0 < a`
- `hg : g ≠ 0`
- `hΔ : 0 ≤ Δ`

### `PhyslibStatisticalMechanics.Rindler.fourier_temperature_iff`

A thermometer defined directly by the two regulated Minkowski Fourier
integrals has one possible positive reading. Neither the Planck factor nor
a spectral detailed balance hypothesis is needed as an input.

```lean
theorem PhyslibStatisticalMechanics.Rindler.fourier_temperature_iff {a T Δ : ℝ} (ha : 0 < a) (hΔ : 0 < Δ)
  (hT : 0 < T) :
  (∃ u d,
      Filter.Tendsto (PhyslibStatisticalMechanics.Detector.regulated a Δ) (nhdsWithin 0 (Set.Ioi 0))
          (nhds ↑u) ∧
        Filter.Tendsto (PhyslibStatisticalMechanics.Detector.regulated a (-Δ))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds ↑d) ∧
          d = Real.exp (Δ / T) * u) ↔
    T = PhyslibStatisticalMechanics.Rindler.temperature a
```

Hypotheses:

- `ha : 0 < a`
- `hΔ : 0 < Δ`
- `hT : 0 < T`

### `PhyslibStatisticalMechanics.Rindler.evolved`

Excited population after a proper time t in the Markov model.

```lean
def PhyslibStatisticalMechanics.Rindler.evolved (g a Δ p t : ℝ) : ℝ
```

Definition:

```lean
def evolved (g a Δ p t : ℝ) :=
  let Γ := total g a Δ
  let q := Detector.rate g a Δ / Γ
  q + exp (-Γ*t) * (p-q)
```

### `PhyslibStatisticalMechanics.Rindler.master_population`

The population formula agrees with the diagonal part of the thermal
qubit channel, without assuming a particular initial coherence.

```lean
theorem PhyslibStatisticalMechanics.Rindler.master_population {a g Δ : ℝ} (ha : 0 < a) (hg : g ≠ 0)
  (hΔ : 0 ≤ Δ) (p : ℝ) :
  PhyslibStatisticalMechanics.Rindler.evolved g a Δ p =
    PhyslibStatisticalMechanics.Quantum.MasterEquation.excited
      (1 / PhyslibStatisticalMechanics.Rindler.temperature a) Δ
      (PhyslibStatisticalMechanics.Rindler.total g a Δ) p
```

Hypotheses:

- `ha : 0 < a`
- `hg : g ≠ 0`
- `hΔ : 0 ≤ Δ`

### `PhyslibStatisticalMechanics.Rindler.rate_equation`

The population satisfies the rate equation for the spectral rates,
including the coincident gap.

```lean
theorem PhyslibStatisticalMechanics.Rindler.rate_equation {a g Δ : ℝ} (ha : 0 < a) (hg : g ≠ 0) (hΔ : 0 ≤ Δ)
  (p t : ℝ) :
  HasDerivAt (PhyslibStatisticalMechanics.Rindler.evolved g a Δ p)
    (PhyslibStatisticalMechanics.Detector.rate g a Δ *
        (1 - PhyslibStatisticalMechanics.Rindler.evolved g a Δ p t) -
      PhyslibStatisticalMechanics.Detector.rate g a (-Δ) *
        PhyslibStatisticalMechanics.Rindler.evolved g a Δ p t)
    t
```

Hypotheses:

- `ha : 0 < a`
- `hg : g ≠ 0`
- `hΔ : 0 ≤ Δ`

### `PhyslibStatisticalMechanics.Rindler.relaxes`

Assume the qubit generator with separate raising and lowering jumps.
It damps coherence even at Δ = 0. The population rates alone do not imply
this choice at degeneracy: a single Hermitian σₓ jump would preserve the
real part of the coherence.
For physical density matrices the input additionally satisfies
0 ≤ p ≤ 1 and |z|² ≤ p(1−p). The convergence itself is algebraic.

```lean
theorem PhyslibStatisticalMechanics.Rindler.relaxes {a g Δ : ℝ} (ha : 0 < a) (hg : g ≠ 0) (hΔ : 0 ≤ Δ)
  (p : ℝ) (z : ℂ) :
  Filter.Tendsto
    (PhyslibStatisticalMechanics.Quantum.MasterEquation.solution
      (1 / PhyslibStatisticalMechanics.Rindler.temperature a) Δ
      (PhyslibStatisticalMechanics.Rindler.total g a Δ) p z)
    Filter.atTop
    (nhds
      (PhyslibStatisticalMechanics.Quantum.Thermalisation.state
        (PhyslibStatisticalMechanics.Tolman.excited Δ
          (PhyslibStatisticalMechanics.Rindler.temperature a))
        0))
```

Hypotheses:

- `ha : 0 < a`
- `hg : g ≠ 0`
- `hΔ : 0 ≤ Δ`

### `PhyslibStatisticalMechanics.Rindler.inertial`

In the inertial limit a positive gap loses its upward transitions.
Only the exponential decay from the initial excited population remains.

```lean
theorem PhyslibStatisticalMechanics.Rindler.inertial {g Δ : ℝ} (hg : g ≠ 0) (hΔ : 0 < Δ) (p t : ℝ) :
  Filter.Tendsto (fun a => PhyslibStatisticalMechanics.Rindler.evolved g a Δ p t)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds (p * Real.exp (-(g ^ 2 * Δ / (2 * Real.pi)) * t)))
```

Hypotheses:

- `hg : g ≠ 0`
- `hΔ : 0 < Δ`
