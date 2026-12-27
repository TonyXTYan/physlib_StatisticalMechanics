# Thermal propagators of one free mode

Module `PhyslibStatisticalMechanics.Fields.Propagator`, source [`PhyslibStatisticalMechanics/Fields/Propagator.lean`](../../../PhyslibStatisticalMechanics/Fields/Propagator.lean).

Use ℏ = k_B = 1. On the fundamental interval 0 < τ < β we take the
imaginary-time ordered coordinate correlation of a unit-mass oscillator
of frequency ω > 0, and the negative time-ordered fermion correlation
for a level with energy ξ relative to the chemical potential.

The bosonic input is the oscillator selection rule with squared matrix
elements (n+1)/(2ω) and n/(2ω) between adjacent levels. We sum the actual
geometric Gibbs weights. The fermionic result uses a two-state creation
operator. For boundary values the formulae mean limits **from inside**
the interval. The boson value is periodic and its derivative has a jump.
The fermion is extended antiperiodically and has a jump in its value.
The Green identities specify these sources against smooth test functions.

### `PhyslibStatisticalMechanics.Propagator.boson`

Bosonic propagator on the principal interval, including the vacuum term.

```lean
def PhyslibStatisticalMechanics.Propagator.boson (β ω τ : ℝ) : ℝ
```

Definition:

```lean
def boson (β ω τ : ℝ) : ℝ :=
  ((1 + bose (β*ω)) * exp (-ω*τ) + bose (β*ω) * exp (ω*τ)) / (2*ω)
```

### `PhyslibStatisticalMechanics.Propagator.velocity`

Slope from the same side of the period as the value of the propagator.

```lean
def PhyslibStatisticalMechanics.Propagator.velocity (β ω τ : ℝ) : ℝ
```

Definition:

```lean
def velocity (β ω τ : ℝ) : ℝ :=
  (bose (β*ω) * exp (ω*τ) - (1 + bose (β*ω)) * exp (-ω*τ)) / 2
```

### `PhyslibStatisticalMechanics.Propagator.fermion`

The fermion propagator on the principal interval. The sign convention
is G(τ) = −⟨c(τ)c†(0)⟩. The energy ξ can have either sign or vanish.

```lean
def PhyslibStatisticalMechanics.Propagator.fermion (β ξ τ : ℝ) : ℝ
```

Definition:

```lean
def fermion (β ξ τ : ℝ) : ℝ := -(1 - fermi (β*ξ)) * exp (-ξ*τ)
```

### `PhyslibStatisticalMechanics.Propagator.number_sum`

The two adjacent-level transitions out of each oscillator eigenstate,
weighted with its Gibbs probability, sum to the thermal two-point function.

```lean
theorem PhyslibStatisticalMechanics.Propagator.number_sum {β ω : ℝ} (hβ : 0 < β) (hω : 0 < ω) (τ : ℝ) :
  HasSum
    (fun n =>
      PhyslibStatisticalMechanics.QuantumModes.boseLaw (β * ω) n *
          ((↑n + 1) * Real.exp (-ω * τ) + ↑n * Real.exp (ω * τ)) /
        (2 * ω))
    (PhyslibStatisticalMechanics.Propagator.boson β ω τ)
```

Hypotheses:

- `hβ : 0 < β`
- `hω : 0 < ω`

### `PhyslibStatisticalMechanics.Propagator.create`

Creation on an empty level. The Pauli exclusion rule makes the second
column zero.

```lean
def PhyslibStatisticalMechanics.Propagator.create : Matrix (Fin 2) (Fin 2) ℂ
```

Definition:

```lean
def create : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
```

### `PhyslibStatisticalMechanics.Propagator.fermion_trace`

The Gibbs trace with the creation operator at time iτ computes the
fermion kernel. This is the stationary form of the ordered correlator.

```lean
theorem PhyslibStatisticalMechanics.Propagator.fermion_trace (β ξ τ : ℝ) :
  ↑(PhyslibStatisticalMechanics.Propagator.fermion β ξ τ) =
    -PhyslibStatisticalMechanics.Quantum.KMS.correlation
        (PhyslibStatisticalMechanics.Quantum.KMS.twoLevels ξ) β
        PhyslibStatisticalMechanics.Propagator.create.conjTranspose
        PhyslibStatisticalMechanics.Propagator.create (Complex.I * ↑τ)
```

### `PhyslibStatisticalMechanics.Propagator.decaying`

Both exponentials decay on the principal branch, a form suitable for
large βω where separate growing and decaying factors can overflow.

```lean
theorem PhyslibStatisticalMechanics.Propagator.decaying {β ω : ℝ} (hβ : 0 < β) (hω : 0 < ω) (τ : ℝ) :
  PhyslibStatisticalMechanics.Propagator.boson β ω τ =
    (1 + PhyslibStatisticalMechanics.QuantumModes.bose (β * ω)) *
        (Real.exp (-ω * τ) + Real.exp (-ω * (β - τ))) /
      (2 * ω)
```

Hypotheses:

- `hβ : 0 < β`
- `hω : 0 < ω`

### `PhyslibStatisticalMechanics.Propagator.velocity_decaying`

Write the oscillator slope using two decaying exponentials on the thermal interval.

```lean
theorem PhyslibStatisticalMechanics.Propagator.velocity_decaying {β ω : ℝ} (hβ : 0 < β) (hω : 0 < ω)
  (τ : ℝ) :
  PhyslibStatisticalMechanics.Propagator.velocity β ω τ =
    (1 + PhyslibStatisticalMechanics.QuantumModes.bose (β * ω)) *
        (Real.exp (-ω * (β - τ)) - Real.exp (-ω * τ)) /
      2
```

Hypotheses:

- `hβ : 0 < β`
- `hω : 0 < ω`

### `PhyslibStatisticalMechanics.Propagator.reflection`

Reflection about the midpoint reverses imaginary time.

```lean
theorem PhyslibStatisticalMechanics.Propagator.reflection {β ω : ℝ} (hβ : 0 < β) (hω : 0 < ω) (τ : ℝ) :
  PhyslibStatisticalMechanics.Propagator.boson β ω (β - τ) =
    PhyslibStatisticalMechanics.Propagator.boson β ω τ
```

Hypotheses:

- `hβ : 0 < β`
- `hω : 0 < ω`

### `PhyslibStatisticalMechanics.Propagator.periodic`

The cylindrical extension is continuous across the seam.

```lean
theorem PhyslibStatisticalMechanics.Propagator.periodic {β ω : ℝ} (hβ : 0 < β) (hω : 0 < ω) :
  PhyslibStatisticalMechanics.Propagator.boson β ω β =
    PhyslibStatisticalMechanics.Propagator.boson β ω 0
```

Hypotheses:

- `hβ : 0 < β`
- `hω : 0 < ω`

### `PhyslibStatisticalMechanics.Propagator.equal_time`

Equal-time fluctuation of the oscillator position.

```lean
theorem PhyslibStatisticalMechanics.Propagator.equal_time (β ω : ℝ) :
  PhyslibStatisticalMechanics.Propagator.boson β ω 0 =
    (1 + 2 * PhyslibStatisticalMechanics.QuantumModes.bose (β * ω)) / (2 * ω)
```

### `PhyslibStatisticalMechanics.Propagator.boson_pos`

The equilibrium imaginary-time correlation is positive.

```lean
theorem PhyslibStatisticalMechanics.Propagator.boson_pos {β ω : ℝ} (hβ : 0 < β) (hω : 0 < ω) (τ : ℝ) :
  0 < PhyslibStatisticalMechanics.Propagator.boson β ω τ
```

Hypotheses:

- `hβ : 0 < β`
- `hω : 0 < ω`

### `PhyslibStatisticalMechanics.Propagator.derivative`

Ordinary derivative of the principal branch. At the ends this gives
the one-sided slopes of the periodically extended Green function.

```lean
theorem PhyslibStatisticalMechanics.Propagator.derivative {ω : ℝ} (β : ℝ) (hω : 0 < ω) (τ : ℝ) :
  HasDerivAt (PhyslibStatisticalMechanics.Propagator.boson β ω)
    (PhyslibStatisticalMechanics.Propagator.velocity β ω τ) τ
```

Hypotheses:

- `hω : 0 < ω`

### `PhyslibStatisticalMechanics.Propagator.equation`

The homogeneous Euclidean equation holds away from the seam.

```lean
theorem PhyslibStatisticalMechanics.Propagator.equation {ω : ℝ} (β : ℝ) (hω : 0 < ω) (τ : ℝ) :
  HasDerivAt (PhyslibStatisticalMechanics.Propagator.velocity β ω)
    (ω ^ 2 * PhyslibStatisticalMechanics.Propagator.boson β ω τ) τ
```

Hypotheses:

- `hω : 0 < ω`

### `PhyslibStatisticalMechanics.Propagator.slope_jump`

The derivative jumps down by one on crossing the seam from β⁻ to 0⁺.

```lean
theorem PhyslibStatisticalMechanics.Propagator.slope_jump {β ω : ℝ} (hβ : 0 < β) (hω : 0 < ω) :
  PhyslibStatisticalMechanics.Propagator.velocity β ω 0 = -1 / 2 ∧
    PhyslibStatisticalMechanics.Propagator.velocity β ω β = 1 / 2
```

Hypotheses:

- `hβ : 0 < β`
- `hω : 0 < ω`

### `PhyslibStatisticalMechanics.Propagator.vacuum_limit`

At fixed positive frequency the vacuum term survives as β → ∞.

```lean
theorem PhyslibStatisticalMechanics.Propagator.vacuum_limit {ω : ℝ} (hω : 0 < ω) (τ : ℝ) :
  Filter.Tendsto (fun β => PhyslibStatisticalMechanics.Propagator.boson β ω τ) Filter.atTop
    (nhds (Real.exp (-ω * τ) / (2 * ω)))
```

Hypotheses:

- `hω : 0 < ω`

### `PhyslibStatisticalMechanics.Propagator.fermion_eq`

An equivalent expression with a single Fermi partition factor.

```lean
theorem PhyslibStatisticalMechanics.Propagator.fermion_eq (β ξ τ : ℝ) :
  PhyslibStatisticalMechanics.Propagator.fermion β ξ τ =
    -Real.exp (-ξ * τ) / (1 + Real.exp (-(β * ξ)))
```

### `PhyslibStatisticalMechanics.Propagator.particle_hole`

Reflection exchanges particles and holes.

```lean
theorem PhyslibStatisticalMechanics.Propagator.particle_hole (β ξ τ : ℝ) :
  PhyslibStatisticalMechanics.Propagator.fermion β ξ (β - τ) =
    PhyslibStatisticalMechanics.Propagator.fermion β (-ξ) τ
```

### `PhyslibStatisticalMechanics.Propagator.fermion_jump`

Crossing the antiperiodic seam gives the canonical fermion jump.

```lean
theorem PhyslibStatisticalMechanics.Propagator.fermion_jump (β ξ : ℝ) :
  PhyslibStatisticalMechanics.Propagator.fermion β ξ 0 +
      PhyslibStatisticalMechanics.Propagator.fermion β ξ β =
    -1
```

### `PhyslibStatisticalMechanics.Propagator.fermion_zero`

A zero-energy fermionic level remains half occupied.

```lean
theorem PhyslibStatisticalMechanics.Propagator.fermion_zero (β τ : ℝ) :
  PhyslibStatisticalMechanics.Propagator.fermion β 0 τ = -1 / 2
```

### `PhyslibStatisticalMechanics.Propagator.fermion_derivative`

The smooth branch of the fermionic kernel satisfies the free first-order equation.

```lean
theorem PhyslibStatisticalMechanics.Propagator.fermion_derivative (β ξ τ : ℝ) :
  HasDerivAt (PhyslibStatisticalMechanics.Propagator.fermion β ξ)
    (-ξ * PhyslibStatisticalMechanics.Propagator.fermion β ξ τ) τ
```

### `PhyslibStatisticalMechanics.Propagator.boson_green`

The unit point source for −∂² + ω², tested against a periodic function
with periodic first derivative.

```lean
theorem PhyslibStatisticalMechanics.Propagator.boson_green {β ω : ℝ} (hβ : 0 < β) (hω : 0 < ω)
  {f g k : ℝ → ℂ} (df : ∀ (τ : ℝ), HasDerivAt f (g τ) τ) (dg : ∀ (τ : ℝ), HasDerivAt g (k τ) τ)
  (hk : Continuous k) (hf : f β = f 0) (hg : g β = g 0) :
  ∫ (τ : ℝ) in 0..β,
      (↑(ω ^ 2) * f τ - k τ) * ↑(PhyslibStatisticalMechanics.Propagator.boson β ω τ) =
    f 0
```

Hypotheses:

- `hβ : 0 < β`
- `hω : 0 < ω`
- `df : ∀ (τ : ℝ), HasDerivAt f (g τ) τ`
- `dg : ∀ (τ : ℝ), HasDerivAt g (k τ) τ`
- `hk : Continuous k`
- `hf : f β = f 0`
- `hg : g β = g 0`

### `PhyslibStatisticalMechanics.Propagator.fermion_green`

The unit point source for the first-order kernel, tested against an
antiperiodic function. This fixes the sign of the Fourier resolvent.

```lean
theorem PhyslibStatisticalMechanics.Propagator.fermion_green (β ξ : ℝ) {f g : ℝ → ℂ}
  (df : ∀ (τ : ℝ), HasDerivAt f (g τ) τ) (hg : Continuous g) (hf : f β = -f 0) :
  ∫ (τ : ℝ) in 0..β, (g τ - ↑ξ * f τ) * ↑(PhyslibStatisticalMechanics.Propagator.fermion β ξ τ) =
    f 0
```

Hypotheses:

- `df : ∀ (τ : ℝ), HasDerivAt f (g τ) τ`
- `hg : Continuous g`
- `hf : f β = -f 0`
