# Quantum fluctuation–dissipation relation

Module `PhyslibStatisticalMechanics.Quantum.FluctuationDissipation`, source [`PhyslibStatisticalMechanics/Quantum/FluctuationDissipation.lean`](../../../PhyslibStatisticalMechanics/Quantum/FluctuationDissipation.lean).

In units ℏ = 1 the weight S(ω) occurs with phase exp(iωt) in ⟨A A(t)⟩.
We take half the sum and difference of the forward and reverse spectra.
These are respectively the symmetrised noise and the dissipative part χ″
in the convention where positive-frequency absorption is positive. A
common Fourier normalisation cancels. The finite line calculation derives
both spectra from the matrix anticommutator and commutator. An elastic
line at ω = 0 can carry noise with no absorption.

The continuous example uses the susceptibility of a driven damped
oscillator of unit mass. We compute its harmonic response and find the
noise **assuming** equilibrium detailed balance with this response.
The two-sided zero-frequency limit fixes the continuous extension.
A derivation of the damping from a bath Hamiltonian lies outside this model.

### `PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.noise`

The symmetrised spectrum.

```lean
def PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.noise (S : ℝ → ℝ) (ω : ℝ) : ℝ
```

Definition:

```lean
def noise (S : ℝ → ℝ) (ω : ℝ) : ℝ := (S ω + S (-ω)) / 2
```

### `PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.loss`

Dissipative part χ″ in the same units as the noise.

```lean
def PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.loss (S : ℝ → ℝ) (ω : ℝ) : ℝ
```

Definition:

```lean
def loss (S : ℝ → ℝ) (ω : ℝ) : ℝ := (S ω - S (-ω)) / 2
```

### `PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.factor`

Thermal multiplier coth(x/2) for non-zero reduced frequency x.

```lean
def PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.factor (x : ℝ) : ℝ
```

Definition:

```lean
def factor (x : ℝ) : ℝ := (1 + exp (-x)) / (1 - exp (-x))
```

### `PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.Balanced`

Detailed balance of a signed-frequency spectrum.

```lean
def PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.Balanced (β : ℝ) (S : ℝ → ℝ) : Prop
```

Definition:

```lean
def Balanced (β : ℝ) (S : ℝ → ℝ) : Prop := ∀ ω, S (-ω) = exp (-β * ω) * S ω
```

### `PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.factor_coth`

The exponential expression for the thermal factor agrees with coth(x/2) away from zero.
Both expressions use totalised division at zero.

```lean
theorem PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.factor_coth (x : ℝ) :
  PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.factor x =
    Real.cosh (x / 2) / Real.sinh (x / 2)
```

### `PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.elastic`

The finite zero-frequency rule also applies to purely elastic spectral weight.

```lean
theorem PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.elastic (S : ℝ → ℝ) :
  PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.noise S 0 = S 0 ∧
    PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.loss S 0 = 0
```

### `PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.balanced_iff`

Detailed balance is exactly the version of fluctuation–dissipation
with no division by a vanishing frequency factor.

```lean
theorem PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.balanced_iff (β : ℝ) (S : ℝ → ℝ) :
  PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.Balanced β S ↔
    ∀ (ω : ℝ),
      (1 - Real.exp (-β * ω)) *
          PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.noise S ω =
        (1 + Real.exp (-β * ω)) *
          PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.loss S ω
```

### `PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.inverse`

Unsymmetrised spectrum in terms of the response.

```lean
theorem PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.inverse {S : ℝ → ℝ} {β ω : ℝ}
  (h : PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.Balanced β S) (hne : β * ω ≠ 0) :
  S ω =
    2 * PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.loss S ω /
      (1 - Real.exp (-β * ω))
```

Hypotheses:

- `h : PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.Balanced β S`
- `hne : β * ω ≠ 0`

### `PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.fdt`

**Quantum fluctuation–dissipation relation.** Applied line by line,
or to densities having the stated detailed balance symmetry.

```lean
theorem PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.fdt {S : ℝ → ℝ} {β ω : ℝ}
  (h : PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.Balanced β S) (hne : β * ω ≠ 0) :
  PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.noise S ω =
    PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.factor (β * ω) *
      PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.loss S ω
```

Hypotheses:

- `h : PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.Balanced β S`
- `hne : β * ω ≠ 0`

### `PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.passive`

A non-negative equilibrium spectrum is passive at positive frequency.

```lean
theorem PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.passive {S : ℝ → ℝ} {β ω : ℝ}
  (h : PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.Balanced β S) (hS : 0 ≤ S ω)
  (hx : 0 ≤ β * ω) : 0 ≤ PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.loss S ω
```

Hypotheses:

- `h : PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.Balanced β S`
- `hS : 0 ≤ S ω`
- `hx : 0 ≤ β * ω`

### `PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.high_frequency`

At high reduced frequency the quantum multiplier tends to one.

```lean
theorem PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.high_frequency :
  Filter.Tendsto PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.factor Filter.atTop
    (nhds 1)
```

### `PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.low_frequency`

In the low-frequency limit the multiplier behaves as 2/(βω).

```lean
theorem PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.low_frequency {β : ℝ} (hβ : 0 < β) :
  Filter.Tendsto
    (fun ω => ω * PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.factor (β * ω))
    (nhdsWithin 0 {0}ᶜ) (nhds (2 / β))
```

Hypotheses:

- `hβ : 0 < β`

### `PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.finite_balance`

Finite Gibbs systems obey the required spectral symmetry for every
Hermitian observable, including degenerate energy gaps.

```lean
theorem PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.finite_balance.{u_1} {d : Type u_1}
  [Fintype d] {A : Matrix d d ℂ} (E : d → ℝ) (β : ℝ) (hA : A.IsHermitian) :
  PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.Balanced β
    (PhyslibStatisticalMechanics.Quantum.DetailedBalance.line E β A)
```

Hypotheses:

- `hA : A.IsHermitian`

### `PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.finite_fdt`

The finite quantum fluctuation–dissipation theorem.

```lean
theorem PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.finite_fdt.{u_1} {β ω : ℝ} {d : Type u_1}
  [Fintype d] {A : Matrix d d ℂ} (E : d → ℝ) (hA : A.IsHermitian) (hne : β * ω ≠ 0) :
  PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.noise
      (PhyslibStatisticalMechanics.Quantum.DetailedBalance.line E β A) ω =
    PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.factor (β * ω) *
      PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.loss
        (PhyslibStatisticalMechanics.Quantum.DetailedBalance.line E β A) ω
```

Hypotheses:

- `hA : A.IsHermitian`
- `hne : β * ω ≠ 0`

### `PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.elastic_flip`

A vanishing gap can retain all the signal. One cannot recover this
elastic line by dividing the commutator by a thermal factor.

```lean
theorem PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.elastic_flip (β : ℝ) :
  PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.noise
        (PhyslibStatisticalMechanics.Quantum.DetailedBalance.line
          (PhyslibStatisticalMechanics.Quantum.KMS.twoLevels 0) β
          PhyslibStatisticalMechanics.Quantum.KMS.flip)
        0 =
      1 ∧
    PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.loss
        (PhyslibStatisticalMechanics.Quantum.DetailedBalance.line
          (PhyslibStatisticalMechanics.Quantum.KMS.twoLevels 0) β
          PhyslibStatisticalMechanics.Quantum.KMS.flip)
        0 =
      0
```

### `PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.finite_correlations`

Time correlation of half the anticommutator, and of half the commutator
in the order [A,A(t)]. Both formulae use the same set of signed gaps.

```lean
theorem PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.finite_correlations.{u_1} {d : Type u_1}
  [Fintype d] {A : Matrix d d ℂ} [DecidableEq d] (E : d → ℝ) (β : ℝ) (hA : A.IsHermitian) (z : ℂ) :
  have B := PhyslibStatisticalMechanics.Quantum.KMS.evolve E z A;
  have S := PhyslibStatisticalMechanics.Quantum.DetailedBalance.line E β A;
  (PhyslibStatisticalMechanics.Quantum.KMS.density E β * (A * B + B * A)).trace / 2 =
      ∑ ω ∈ PhyslibStatisticalMechanics.Quantum.DetailedBalance.gaps E,
        ↑(PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.noise S ω) *
          PhyslibStatisticalMechanics.Quantum.KMS.phase ω z ∧
    (PhyslibStatisticalMechanics.Quantum.KMS.density E β * (A * B - B * A)).trace / 2 =
      ∑ ω ∈ PhyslibStatisticalMechanics.Quantum.DetailedBalance.gaps E,
        ↑(PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.loss S ω) *
          PhyslibStatisticalMechanics.Quantum.KMS.phase ω z
```

Hypotheses:

- `hA : A.IsHermitian`

### `PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.response`

Frequency response for a drive exp(−iωt) and restoring force −Ω² x
with viscous damping force −η x'.

```lean
def PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.response (Ω η ω : ℝ) : ℂ
```

Definition:

```lean
def response (Ω η ω : ℝ) : ℂ :=
  (((Ω^2 - ω^2 : ℝ) : ℂ) - Complex.I * (η * ω : ℝ))⁻¹
```

### `PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.absorption`

The absorptive part of this susceptibility.

```lean
def PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.absorption (Ω η ω : ℝ) : ℝ
```

Definition:

```lean
def absorption (Ω η ω : ℝ) : ℝ :=
  η * ω / ((Ω^2 - ω^2)^2 + (η * ω)^2)
```

### `PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.response_im`

The imaginary part of the oscillator susceptibility is the dissipative response.

```lean
theorem PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.response_im (Ω η ω : ℝ) :
  (PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.response Ω η ω).im =
    PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.absorption Ω η ω
```

### `PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.forced`

The response solves the forced oscillator equation for each real
drive frequency, including resonance. No transient is included.

```lean
theorem PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.forced {Ω η : ℝ} (hΩ : 0 < Ω)
  (hη : 0 < η) (ω t : ℝ) :
  have a := -Complex.I * ↑ω;
  have drive := fun s => Complex.exp (a * ↑s);
  have x := fun s =>
    PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.response Ω η ω * drive s;
  have v := fun s => a * x s;
  HasDerivAt x (v t) t ∧ HasDerivAt v (drive t - ↑η * v t - ↑(Ω ^ 2) * x t) t
```

Hypotheses:

- `hΩ : 0 < Ω`
- `hη : 0 < η`

### `PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.spectrum`

Spectrum reconstructed from the prescribed loss by equilibrium detailed balance.
The value at zero is proved below by a two-sided limit.

```lean
def PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.spectrum (β Ω η ω : ℝ) : ℝ
```

Definition:

```lean
def spectrum (β Ω η ω : ℝ) : ℝ :=
  if ω = 0 then 2 * η / (β * Ω^4) else 2 * absorption Ω η ω / (1 - exp (-β * ω))
```

### `PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.absorption_odd`

Reversing the driving frequency reverses the dissipative response.

```lean
theorem PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.absorption_odd (Ω η ω : ℝ) :
  PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.absorption Ω η (-ω) =
    -PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.absorption Ω η ω
```

### `PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.spectrum_balance`

The reconstructed positive and negative frequency branches match.

```lean
theorem PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.spectrum_balance (β Ω η : ℝ) :
  PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.Balanced β
    (PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.spectrum β Ω η)
```

### `PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.spectrum_loss`

The constructed spectrum returns the postulated absorption, even at zero.

```lean
theorem PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.spectrum_loss {β : ℝ} (hβ : 0 < β)
  (Ω η ω : ℝ) :
  PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.loss
      (PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.spectrum β Ω η) ω =
    PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.absorption Ω η ω
```

Hypotheses:

- `hβ : 0 < β`

### `PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.spectrum_pos`

For strictly positive damping the model gives strictly positive spectral
weight on both sides of zero, with a finite positive central value.

```lean
theorem PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.spectrum_pos {β Ω η : ℝ} (hβ : 0 < β)
  (hΩ : 0 < Ω) (hη : 0 < η) (ω : ℝ) :
  0 < PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.spectrum β Ω η ω
```

Hypotheses:

- `hβ : 0 < β`
- `hΩ : 0 < Ω`
- `hη : 0 < η`

### `PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.oscillator_fdt`

The damped oscillator fluctuation spectrum, away from the removable
singularity at zero.

```lean
theorem PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.oscillator_fdt {β ω : ℝ} (hβ : 0 < β)
  (Ω η : ℝ) (hω : ω ≠ 0) :
  PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.noise
      (PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.spectrum β Ω η) ω =
    PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.factor (β * ω) *
      PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.absorption Ω η ω
```

Hypotheses:

- `hβ : 0 < β`
- `hω : ω ≠ 0`

### `PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.spectrum_zero`

Both kinds of noise have the same two-sided limit at zero frequency.

```lean
theorem PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.spectrum_zero {β Ω : ℝ} (hβ : 0 < β)
  (hΩ : 0 < Ω) (η : ℝ) :
  Filter.Tendsto (PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.spectrum β Ω η)
      (nhdsWithin 0 {0}ᶜ) (nhds (2 * η / (β * Ω ^ 4))) ∧
    Filter.Tendsto
      (PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.noise
        (PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.spectrum β Ω η))
      (nhdsWithin 0 {0}ᶜ) (nhds (2 * η / (β * Ω ^ 4)))
```

Hypotheses:

- `hβ : 0 < β`
- `hΩ : 0 < Ω`

### `PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.unique_spectrum`

Among spectra continuous at zero, detailed balance and the oscillator
response determine all frequencies. Without continuity the value at
zero is unconstrained. Here a spectrum is an ordinary function. This
statement says nothing about singular measures.

```lean
theorem PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.unique_spectrum {S : ℝ → ℝ} {β Ω : ℝ}
  (hβ : 0 < β) (hΩ : 0 < Ω) (η : ℝ)
  (h : PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.Balanced β S)
  (hc : ContinuousAt S 0)
  (hl :
    PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.loss S =
      PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.absorption Ω η) :
  S = PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.spectrum β Ω η
```

Hypotheses:

- `hβ : 0 < β`
- `hΩ : 0 < Ω`
- `h : PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.Balanced β S`
- `hc : ContinuousAt S 0`
- `hl : PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.loss S = PhyslibStatisticalMechanics.Quantum.FluctuationDissipation.absorption Ω η`
