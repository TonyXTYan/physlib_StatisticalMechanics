# Matsubara frequencies and the free thermal resolvents

Module `PhyslibStatisticalMechanics.Fields.Matsubara`, source [`PhyslibStatisticalMechanics/Fields/Matsubara.lean`](../../../PhyslibStatisticalMechanics/Fields/Matsubara.lean).

Use ℏ = k_B = 1 and β > 0. We take the Fourier transform with exp(+iντ)
on [0,β], with no prefactor. The inverse series has exp(−iντ)/β. Periodic
bosonic modes have even frequencies in units π/β. Antiperiodic fermionic
modes have odd frequencies in the same units.

The Green identities give both resolvents, including the bosonic zero
mode and levels of either sign relative to the chemical potential. We
reconstruct the kernels by convergent Fourier series. In the fermion
case we subtract the zero-energy kernel −1/2 on this interval to remove
the jump before taking the series. This distinction matters since the
unsubtracted fermion coefficients only decay as 1/|n|.

### `PhyslibStatisticalMechanics.Matsubara.bosonic`

Bosonic frequency, including the static mode at n = 0.

```lean
def PhyslibStatisticalMechanics.Matsubara.bosonic (β : ℝ) (n : ℤ) : ℝ
```

Definition:

```lean
def bosonic (β : ℝ) (n : ℤ) : ℝ := 2 * π * n / β
```

### `PhyslibStatisticalMechanics.Matsubara.fermionic`

Fermionic frequency with integer index of either sign.

```lean
def PhyslibStatisticalMechanics.Matsubara.fermionic (β : ℝ) (n : ℤ) : ℝ
```

Definition:

```lean
def fermionic (β : ℝ) (n : ℤ) : ℝ := (2 * n + 1) * π / β
```

### `PhyslibStatisticalMechanics.Matsubara.mode`

Mode in the forward transform.

```lean
def PhyslibStatisticalMechanics.Matsubara.mode (ν τ : ℝ) : ℂ
```

Definition:

```lean
def mode (ν τ : ℝ) : ℂ := Complex.exp (I * ν * τ)
```

### `PhyslibStatisticalMechanics.Matsubara.mode_zero`

Every Matsubara phase starts at one.

```lean
theorem PhyslibStatisticalMechanics.Matsubara.mode_zero (ν : ℝ) :
  PhyslibStatisticalMechanics.Matsubara.mode ν 0 = 1
```

### `PhyslibStatisticalMechanics.Matsubara.mode_mul`

Multiplication of two phases adds their frequencies.

```lean
theorem PhyslibStatisticalMechanics.Matsubara.mode_mul (a b τ : ℝ) :
  PhyslibStatisticalMechanics.Matsubara.mode a τ * PhyslibStatisticalMechanics.Matsubara.mode b τ =
    PhyslibStatisticalMechanics.Matsubara.mode (a + b) τ
```

### `PhyslibStatisticalMechanics.Matsubara.mode_translate`

Translation by the thermal period multiplies the mode by its boundary phase.

```lean
theorem PhyslibStatisticalMechanics.Matsubara.mode_translate (ν τ β : ℝ) :
  PhyslibStatisticalMechanics.Matsubara.mode ν (τ + β) =
    PhyslibStatisticalMechanics.Matsubara.mode ν τ * PhyslibStatisticalMechanics.Matsubara.mode ν β
```

### `PhyslibStatisticalMechanics.Matsubara.periodic_iff`

Periodic boundary conditions give precisely the bosonic Matsubara frequencies.

```lean
theorem PhyslibStatisticalMechanics.Matsubara.periodic_iff {β : ℝ} (hβ : 0 < β) (ν : ℝ) :
  PhyslibStatisticalMechanics.Matsubara.mode ν β = 1 ↔
    ∃ n, ν = PhyslibStatisticalMechanics.Matsubara.bosonic β n
```

Hypotheses:

- `hβ : 0 < β`

### `PhyslibStatisticalMechanics.Matsubara.antiperiodic_iff`

Antiperiodic boundary conditions likewise characterise the fermionic frequencies.

```lean
theorem PhyslibStatisticalMechanics.Matsubara.antiperiodic_iff {β : ℝ} (hβ : 0 < β) (ν : ℝ) :
  PhyslibStatisticalMechanics.Matsubara.mode ν β = -1 ↔
    ∃ n, ν = PhyslibStatisticalMechanics.Matsubara.fermionic β n
```

Hypotheses:

- `hβ : 0 < β`

### `PhyslibStatisticalMechanics.Matsubara.boson_mode`

An even multiple of π/β has periodic boundary conditions.

```lean
theorem PhyslibStatisticalMechanics.Matsubara.boson_mode {β : ℝ} (hβ : 0 < β) (n : ℤ) (τ : ℝ) :
  PhyslibStatisticalMechanics.Matsubara.mode (PhyslibStatisticalMechanics.Matsubara.bosonic β n)
      (τ + β) =
    PhyslibStatisticalMechanics.Matsubara.mode (PhyslibStatisticalMechanics.Matsubara.bosonic β n) τ
```

Hypotheses:

- `hβ : 0 < β`

### `PhyslibStatisticalMechanics.Matsubara.fermion_mode`

An odd multiple of π/β changes sign after one thermal period.

```lean
theorem PhyslibStatisticalMechanics.Matsubara.fermion_mode {β : ℝ} (hβ : 0 < β) (n : ℤ) (τ : ℝ) :
  PhyslibStatisticalMechanics.Matsubara.mode (PhyslibStatisticalMechanics.Matsubara.fermionic β n)
      (τ + β) =
    -PhyslibStatisticalMechanics.Matsubara.mode
        (PhyslibStatisticalMechanics.Matsubara.fermionic β n) τ
```

Hypotheses:

- `hβ : 0 < β`

### `PhyslibStatisticalMechanics.Matsubara.fermionic_ne_zero`

A fermionic mode cannot be static.

```lean
theorem PhyslibStatisticalMechanics.Matsubara.fermionic_ne_zero {β : ℝ} (hβ : 0 < β) (n : ℤ) :
  PhyslibStatisticalMechanics.Matsubara.fermionic β n ≠ 0
```

Hypotheses:

- `hβ : 0 < β`

### `PhyslibStatisticalMechanics.Matsubara.derivative`

An imaginary-time derivative multiplies the mode by iν.

```lean
theorem PhyslibStatisticalMechanics.Matsubara.derivative (ν τ : ℝ) :
  HasDerivAt (PhyslibStatisticalMechanics.Matsubara.mode ν)
    (Complex.I * ↑ν * PhyslibStatisticalMechanics.Matsubara.mode ν τ) τ
```

### `PhyslibStatisticalMechanics.Matsubara.second`

The second derivative of a mode multiplies it by −ν².

```lean
theorem PhyslibStatisticalMechanics.Matsubara.second (ν τ : ℝ) :
  HasDerivAt (fun t => Complex.I * ↑ν * PhyslibStatisticalMechanics.Matsubara.mode ν t)
    (-↑(ν ^ 2) * PhyslibStatisticalMechanics.Matsubara.mode ν τ) τ
```

### `PhyslibStatisticalMechanics.Matsubara.boson_transform`

The periodic oscillator propagator has Fourier coefficient 1/(ν²+ω²).
The identity includes n = 0.

```lean
theorem PhyslibStatisticalMechanics.Matsubara.boson_transform {β ω : ℝ} (hβ : 0 < β) (hω : 0 < ω) (n : ℤ) :
  have ν := PhyslibStatisticalMechanics.Matsubara.bosonic β n;
  ∫ (τ : ℝ) in 0..β,
      PhyslibStatisticalMechanics.Matsubara.mode ν τ *
        ↑(PhyslibStatisticalMechanics.Propagator.boson β ω τ) =
    (↑(ν ^ 2 + ω ^ 2))⁻¹
```

Hypotheses:

- `hβ : 0 < β`
- `hω : 0 < ω`

### `PhyslibStatisticalMechanics.Matsubara.fermion_transform`

The antiperiodic propagator in the forward convention has resolvent
1/(iν−ξ), including at zero energy relative to the chemical potential.

```lean
theorem PhyslibStatisticalMechanics.Matsubara.fermion_transform {β : ℝ} (hβ : 0 < β) (ξ : ℝ) (n : ℤ) :
  have ν := PhyslibStatisticalMechanics.Matsubara.fermionic β n;
  ∫ (τ : ℝ) in 0..β,
      PhyslibStatisticalMechanics.Matsubara.mode ν τ *
        ↑(PhyslibStatisticalMechanics.Propagator.fermion β ξ τ) =
    (Complex.I * ↑ν - ↑ξ)⁻¹
```

Hypotheses:

- `hβ : 0 < β`

### `PhyslibStatisticalMechanics.Matsubara.fermion_parts`

Real and imaginary parts with the sign fixed by the forward transform.

```lean
theorem PhyslibStatisticalMechanics.Matsubara.fermion_parts (ξ ν : ℝ) :
  (Complex.I * ↑ν - ↑ξ)⁻¹.re = -ξ / (ν ^ 2 + ξ ^ 2) ∧
    (Complex.I * ↑ν - ↑ξ)⁻¹.im = -ν / (ν ^ 2 + ξ ^ 2)
```

### `PhyslibStatisticalMechanics.Matsubara.boson_series`

**Bosonic Matsubara reconstruction.** Absolute convergence permits
evaluation anywhere on the closed thermal interval, including at the seam.

```lean
theorem PhyslibStatisticalMechanics.Matsubara.boson_series {β ω τ : ℝ} (hβ : 0 < β) (hω : 0 < ω)
  (hτ : τ ∈ Set.Icc 0 β) :
  HasSum
    (fun n =>
      (↑β)⁻¹ * (↑(PhyslibStatisticalMechanics.Matsubara.bosonic β n ^ 2 + ω ^ 2))⁻¹ *
        PhyslibStatisticalMechanics.Matsubara.mode
          (-PhyslibStatisticalMechanics.Matsubara.bosonic β n) τ)
    ↑(PhyslibStatisticalMechanics.Propagator.boson β ω τ)
```

Hypotheses:

- `hβ : 0 < β`
- `hω : 0 < ω`
- `hτ : τ ∈ Set.Icc 0 β`

### `PhyslibStatisticalMechanics.Matsubara.boson_sum`

The equal-time sum over the frequency lattice gives both thermal and
zero-point fluctuations, without inserting a cutoff.

```lean
theorem PhyslibStatisticalMechanics.Matsubara.boson_sum {β ω : ℝ} (hβ : 0 < β) (hω : 0 < ω) :
  HasSum (fun n => 1 / (β * (PhyslibStatisticalMechanics.Matsubara.bosonic β n ^ 2 + ω ^ 2)))
    ((1 + 2 * PhyslibStatisticalMechanics.QuantumModes.bose (β * ω)) / (2 * ω))
```

Hypotheses:

- `hβ : 0 < β`
- `hω : 0 < ω`

### `PhyslibStatisticalMechanics.Matsubara.residual`

Resolvent with the 1/(iν) tail removed. The unsubtracted resolvent
is the quantity in `fermion_transform`.

```lean
def PhyslibStatisticalMechanics.Matsubara.residual (ξ ν : ℝ) : ℂ
```

Definition:

```lean
def residual (ξ ν : ℝ) : ℂ := (I * ν - ξ)⁻¹ - (I * ν)⁻¹
```

### `PhyslibStatisticalMechanics.Matsubara.fermion_series`

**Fermionic Matsubara reconstruction.** Subtraction removes the common
jump with the zero-energy kernel. The series is absolutely convergent
and recovers the difference even at both endpoints.

```lean
theorem PhyslibStatisticalMechanics.Matsubara.fermion_series {β τ : ℝ} (hβ : 0 < β) (ξ : ℝ)
  (hτ : τ ∈ Set.Icc 0 β) :
  HasSum
    (fun n =>
      (↑β)⁻¹ *
          PhyslibStatisticalMechanics.Matsubara.residual ξ
            (PhyslibStatisticalMechanics.Matsubara.fermionic β n) *
        PhyslibStatisticalMechanics.Matsubara.mode
          (-PhyslibStatisticalMechanics.Matsubara.fermionic β n) τ)
    ↑(PhyslibStatisticalMechanics.Propagator.fermion β ξ τ + 1 / 2)
```

Hypotheses:

- `hβ : 0 < β`
- `hτ : τ ∈ Set.Icc 0 β`

### `PhyslibStatisticalMechanics.Matsubara.fermion_sum`

The real equal-time sum on the odd lattice measures the deviation
from half filling. At zero energy every summand vanishes.

```lean
theorem PhyslibStatisticalMechanics.Matsubara.fermion_sum {β : ℝ} (hβ : 0 < β) (ξ : ℝ) :
  HasSum (fun n => ξ / (β * (PhyslibStatisticalMechanics.Matsubara.fermionic β n ^ 2 + ξ ^ 2)))
    (1 / 2 - PhyslibStatisticalMechanics.QuantumModes.fermi (β * ξ))
```

Hypotheses:

- `hβ : 0 < β`
