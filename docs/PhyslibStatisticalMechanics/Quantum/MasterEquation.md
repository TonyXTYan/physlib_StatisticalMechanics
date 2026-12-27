# The thermal qubit master equation

Module `PhyslibStatisticalMechanics.Quantum.MasterEquation`, source [`PhyslibStatisticalMechanics/Quantum/MasterEquation.lean`](../../../PhyslibStatisticalMechanics/Quantum/MasterEquation.lean).

We solve the time-independent Gorini–Kossakowski–Sudarshan–Lindblad
equation with raising and lowering jumps, fixed level separation ω and
thermal rate ratio exp(−βω). Γ is the sum of the rates. We take ℏ = 1
and write the ground state first. The ground–excited coherence therefore
rotates with phase +ωt in the Schrödinger picture.

The generator is an input, with no extra pure dephasing term. The solution
is unique, composes in time and, for Γ,t ≥ 0, is realised by the four
Kraus operators of generalised amplitude damping followed by free rotation.
For Γ > 0 even initially coherent states tend to the Gibbs state.

### `PhyslibStatisticalMechanics.Quantum.MasterEquation.dissipator`

Dissipator of one jump operator.

```lean
def PhyslibStatisticalMechanics.Quantum.MasterEquation.dissipator
  (L ρ : PhyslibStatisticalMechanics.Quantum.Thermalisation.Qubit) :
  PhyslibStatisticalMechanics.Quantum.Thermalisation.Qubit
```

Definition:

```lean
def dissipator (L ρ : Qubit) : Qubit :=
  L * ρ * Lᴴ - (2⁻¹ : ℂ) • (Lᴴ * L * ρ + ρ * (Lᴴ * L))
```

### `PhyslibStatisticalMechanics.Quantum.MasterEquation.lower`

The lowering jump. Its adjoint excites the system.

```lean
def PhyslibStatisticalMechanics.Quantum.MasterEquation.lower :
  PhyslibStatisticalMechanics.Quantum.Thermalisation.Qubit
```

Definition:

```lean
def lower : Qubit := !![0, 1; 0, 0]
```

### `PhyslibStatisticalMechanics.Quantum.MasterEquation.generator`

The thermal master equation generator, including the Hamiltonian commutator.

```lean
def PhyslibStatisticalMechanics.Quantum.MasterEquation.generator (β ω Γ : ℝ)
  (ρ : PhyslibStatisticalMechanics.Quantum.Thermalisation.Qubit) :
  PhyslibStatisticalMechanics.Quantum.Thermalisation.Qubit
```

Definition:

```lean
def generator (β ω Γ : ℝ) (ρ : Qubit) : Qubit :=
  let H : Qubit := !![0, 0; 0, ω]
  (-Complex.I) • (H * ρ - ρ * H) + (downRate β ω Γ : ℂ) • dissipator lower ρ +
    (upRate β ω Γ : ℂ) • dissipator lowerᴴ ρ
```

### `PhyslibStatisticalMechanics.Quantum.MasterEquation.exponent`

Complex growth rate of the upper off-diagonal entry.

```lean
def PhyslibStatisticalMechanics.Quantum.MasterEquation.exponent (ω Γ : ℝ) : ℂ
```

Definition:

```lean
def exponent (ω Γ : ℝ) : ℂ := Complex.I * ω - Γ / 2
```

### `PhyslibStatisticalMechanics.Quantum.MasterEquation.generator_state`

The two transition rates add in the decoherence rate and enter with
opposite signs in the population current.

```lean
theorem PhyslibStatisticalMechanics.Quantum.MasterEquation.generator_state (β ω Γ p : ℝ) (z : ℂ) :
  PhyslibStatisticalMechanics.Quantum.MasterEquation.generator β ω Γ
      (PhyslibStatisticalMechanics.Quantum.Thermalisation.state p z) =
    !![-↑(PhyslibStatisticalMechanics.Quantum.DetailedBalance.current β ω Γ p),
        PhyslibStatisticalMechanics.Quantum.MasterEquation.exponent ω Γ * z;
      PhyslibStatisticalMechanics.Quantum.MasterEquation.exponent (-ω) Γ * star z,
        ↑(PhyslibStatisticalMechanics.Quantum.DetailedBalance.current β ω Γ p)]
```

### `PhyslibStatisticalMechanics.Quantum.MasterEquation.excited`

Explicit population in the excited level.

```lean
def PhyslibStatisticalMechanics.Quantum.MasterEquation.excited (β ω Γ p t : ℝ) : ℝ
```

Definition:

```lean
def excited (β ω Γ p t : ℝ) : ℝ :=
  population (fermi (β * ω)) (Real.exp (-Γ * t)) p
```

### `PhyslibStatisticalMechanics.Quantum.MasterEquation.coherence`

The complete complex coherence, including its phase.

```lean
def PhyslibStatisticalMechanics.Quantum.MasterEquation.coherence (ω Γ : ℝ) (z : ℂ) (t : ℝ) : ℂ
```

Definition:

```lean
def coherence (ω Γ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (exponent ω Γ * t) * z
```

### `PhyslibStatisticalMechanics.Quantum.MasterEquation.solution`

Density matrix at time t for input state (p,z).

```lean
def PhyslibStatisticalMechanics.Quantum.MasterEquation.solution (β ω Γ p : ℝ) (z : ℂ) (t : ℝ) :
  PhyslibStatisticalMechanics.Quantum.Thermalisation.Qubit
```

Definition:

```lean
def solution (β ω Γ p : ℝ) (z : ℂ) (t : ℝ) : Qubit :=
  state (excited β ω Γ p t) (coherence ω Γ z t)
```

### `PhyslibStatisticalMechanics.Quantum.MasterEquation.initial`

At zero time the solution recovers the initial population and coherence.

```lean
theorem PhyslibStatisticalMechanics.Quantum.MasterEquation.initial (β ω Γ p : ℝ) (z : ℂ) :
  PhyslibStatisticalMechanics.Quantum.MasterEquation.solution β ω Γ p z 0 =
    PhyslibStatisticalMechanics.Quantum.Thermalisation.state p z
```

### `PhyslibStatisticalMechanics.Quantum.MasterEquation.compose`

The same evolution can be restarted at any intermediate time.

```lean
theorem PhyslibStatisticalMechanics.Quantum.MasterEquation.compose (β ω Γ p : ℝ) (z : ℂ) (s t : ℝ) :
  PhyslibStatisticalMechanics.Quantum.MasterEquation.solution β ω Γ p z (s + t) =
    PhyslibStatisticalMechanics.Quantum.MasterEquation.solution β ω Γ
      (PhyslibStatisticalMechanics.Quantum.MasterEquation.excited β ω Γ p s)
      (PhyslibStatisticalMechanics.Quantum.MasterEquation.coherence ω Γ z s) t
```

### `PhyslibStatisticalMechanics.Quantum.MasterEquation.excited_deriv`

Population dynamics implement the net jump current.

```lean
theorem PhyslibStatisticalMechanics.Quantum.MasterEquation.excited_deriv (β ω Γ p t : ℝ) :
  HasDerivAt (PhyslibStatisticalMechanics.Quantum.MasterEquation.excited β ω Γ p)
    (PhyslibStatisticalMechanics.Quantum.DetailedBalance.current β ω Γ
      (PhyslibStatisticalMechanics.Quantum.MasterEquation.excited β ω Γ p t))
    t
```

### `PhyslibStatisticalMechanics.Quantum.MasterEquation.coherence_deriv`

The coherence obeys a linear equation at half the population damping rate.

```lean
theorem PhyslibStatisticalMechanics.Quantum.MasterEquation.coherence_deriv (ω Γ : ℝ) (z : ℂ) (t : ℝ) :
  HasDerivAt (PhyslibStatisticalMechanics.Quantum.MasterEquation.coherence ω Γ z)
    (PhyslibStatisticalMechanics.Quantum.MasterEquation.exponent ω Γ *
      PhyslibStatisticalMechanics.Quantum.MasterEquation.coherence ω Γ z t)
    t
```

### `PhyslibStatisticalMechanics.Quantum.MasterEquation.conjugate`

The conjugate coherence rotates with the opposite signed frequency.

```lean
theorem PhyslibStatisticalMechanics.Quantum.MasterEquation.conjugate (ω Γ : ℝ) (z : ℂ) (t : ℝ) :
  star (PhyslibStatisticalMechanics.Quantum.MasterEquation.coherence ω Γ z t) =
    PhyslibStatisticalMechanics.Quantum.MasterEquation.coherence (-ω) Γ (star z) t
```

### `PhyslibStatisticalMechanics.Quantum.MasterEquation.solves`

**Master equation.** Every entry has the derivative prescribed by
the Hamiltonian and jump operators.

```lean
theorem PhyslibStatisticalMechanics.Quantum.MasterEquation.solves (β ω Γ p : ℝ) (z : ℂ) (t : ℝ)
  (i j : Fin 2) :
  HasDerivAt (fun s => PhyslibStatisticalMechanics.Quantum.MasterEquation.solution β ω Γ p z s i j)
    (PhyslibStatisticalMechanics.Quantum.MasterEquation.generator β ω Γ
      (PhyslibStatisticalMechanics.Quantum.MasterEquation.solution β ω Γ p z t) i j)
    t
```

### `PhyslibStatisticalMechanics.Quantum.MasterEquation.unique`

Uniqueness on each finite time interval. Any differentiable path of
trace-one Hermitian matrices in population and coherence coordinates solving
the matrix equation has the same endpoint.

```lean
theorem PhyslibStatisticalMechanics.Quantum.MasterEquation.unique {β ω Γ t : ℝ} {P : ℝ → ℝ} {Z : ℝ → ℂ}
  (ht : 0 ≤ t)
  (h :
    ∀ s ∈ Set.Icc 0 t,
      ∀ (i j : Fin 2),
        HasDerivAt
          (fun r => PhyslibStatisticalMechanics.Quantum.Thermalisation.state (P r) (Z r) i j)
          (PhyslibStatisticalMechanics.Quantum.MasterEquation.generator β ω Γ
            (PhyslibStatisticalMechanics.Quantum.Thermalisation.state (P s) (Z s)) i j)
          s) :
  PhyslibStatisticalMechanics.Quantum.Thermalisation.state (P t) (Z t) =
    PhyslibStatisticalMechanics.Quantum.MasterEquation.solution β ω Γ (P 0) (Z 0) t
```

Hypotheses:

- `ht : 0 ≤ t`
- `h : ∀ s ∈ Set.Icc 0 t, ∀ (i j : Fin 2), HasDerivAt (fun r => PhyslibStatisticalMechanics.Quantum.Thermalisation.state (P r) (Z r) i j) (PhyslibStatisticalMechanics.Quantum.MasterEquation.generator β ω Γ (PhyslibStatisticalMechanics.Quantum.Thermalisation.state (P s) (Z s)) i j) s`

### `PhyslibStatisticalMechanics.Quantum.MasterEquation.rotation`

Free rotation, with a physically irrelevant global phase chosen so
that the excited basis vector is unchanged.

```lean
def PhyslibStatisticalMechanics.Quantum.MasterEquation.rotation (ω t : ℝ) :
  PhyslibStatisticalMechanics.Quantum.Thermalisation.Qubit
```

Definition:

```lean
def rotation (ω t : ℝ) : Qubit := !![KMS.phase ω t, 0; 0, 1]
```

### `PhyslibStatisticalMechanics.Quantum.MasterEquation.unitary`

Free rotation preserves the inner product.

```lean
theorem PhyslibStatisticalMechanics.Quantum.MasterEquation.unitary (ω t : ℝ) :
  Matrix.conjTranspose (PhyslibStatisticalMechanics.Quantum.MasterEquation.rotation ω t) *
      PhyslibStatisticalMechanics.Quantum.MasterEquation.rotation ω t =
    1
```

### `PhyslibStatisticalMechanics.Quantum.MasterEquation.rotate_state`

Free evolution multiplies the coherence by a phase and preserves both populations.

```lean
theorem PhyslibStatisticalMechanics.Quantum.MasterEquation.rotate_state (ω t p : ℝ) (z : ℂ) :
  PhyslibStatisticalMechanics.Quantum.MasterEquation.rotation ω t *
        PhyslibStatisticalMechanics.Quantum.Thermalisation.state p z *
      Matrix.conjTranspose (PhyslibStatisticalMechanics.Quantum.MasterEquation.rotation ω t) =
    PhyslibStatisticalMechanics.Quantum.Thermalisation.state p
      (PhyslibStatisticalMechanics.Quantum.KMS.phase ω ↑t * z)
```

### `PhyslibStatisticalMechanics.Quantum.MasterEquation.operators`

A Kraus representation in the Schrödinger picture.

```lean
def PhyslibStatisticalMechanics.Quantum.MasterEquation.operators (β ω Γ t : ℝ) (i : Fin 4) :
  PhyslibStatisticalMechanics.Quantum.Thermalisation.Qubit
```

Definition:

```lean
def operators (β ω Γ t : ℝ) (i : Fin 4) : Qubit :=
  rotation ω t * kraus (fermi (β * ω)) (Real.exp (-Γ*t)) i
```

### `PhyslibStatisticalMechanics.Quantum.MasterEquation.complete`

Completeness for every non-negative duration and total rate.

```lean
theorem PhyslibStatisticalMechanics.Quantum.MasterEquation.complete {Γ t : ℝ} (β ω : ℝ) (hΓ : 0 ≤ Γ)
  (ht : 0 ≤ t) :
  IsKrausChannel (PhyslibStatisticalMechanics.Quantum.MasterEquation.operators β ω Γ t)
```

Hypotheses:

- `hΓ : 0 ≤ Γ`
- `ht : 0 ≤ t`

### `PhyslibStatisticalMechanics.Quantum.MasterEquation.coherence_eq`

The coherence amplitude decays by the square root of the population relaxation factor.

```lean
theorem PhyslibStatisticalMechanics.Quantum.MasterEquation.coherence_eq (ω Γ : ℝ) (z : ℂ) (t : ℝ) :
  PhyslibStatisticalMechanics.Quantum.MasterEquation.coherence ω Γ z t =
    PhyslibStatisticalMechanics.Quantum.KMS.phase ω ↑t * (↑√(Real.exp (-Γ * t)) * z)
```

### `PhyslibStatisticalMechanics.Quantum.MasterEquation.kraus_solution`

The differential equation and the finite-time Kraus map give the same
answer, including at zero time and for initial coherences.

```lean
theorem PhyslibStatisticalMechanics.Quantum.MasterEquation.kraus_solution {Γ t : ℝ} (β ω p : ℝ) (z : ℂ)
  (hΓ : 0 ≤ Γ) (ht : 0 ≤ t) :
  krausApply (PhyslibStatisticalMechanics.Quantum.MasterEquation.operators β ω Γ t)
      (PhyslibStatisticalMechanics.Quantum.Thermalisation.state p z) =
    PhyslibStatisticalMechanics.Quantum.MasterEquation.solution β ω Γ p z t
```

Hypotheses:

- `hΓ : 0 ≤ Γ`
- `ht : 0 ≤ t`

### `PhyslibStatisticalMechanics.Quantum.MasterEquation.physical`

The Bloch ball is forward invariant. Equality in the input coherence bound
is allowed.

```lean
theorem PhyslibStatisticalMechanics.Quantum.MasterEquation.physical {Γ t p : ℝ} {z : ℂ} (β ω : ℝ)
  (hΓ : 0 ≤ Γ) (ht : 0 ≤ t) (hp : p ∈ Set.Icc 0 1) (hz : Complex.normSq z ≤ p * (1 - p)) :
  Matrix.PosSemidef (PhyslibStatisticalMechanics.Quantum.MasterEquation.solution β ω Γ p z t) ∧
    Matrix.trace (PhyslibStatisticalMechanics.Quantum.MasterEquation.solution β ω Γ p z t) = 1
```

Hypotheses:

- `hΓ : 0 ≤ Γ`
- `ht : 0 ≤ t`
- `hp : p ∈ Set.Icc 0 1`
- `hz : Complex.normSq z ≤ p * (1 - p)`

### `PhyslibStatisticalMechanics.Quantum.MasterEquation.fixed`

A diagonal Gibbs input is fixed.

```lean
theorem PhyslibStatisticalMechanics.Quantum.MasterEquation.fixed (β ω Γ t : ℝ) :
  PhyslibStatisticalMechanics.Quantum.MasterEquation.solution β ω Γ
      (PhyslibStatisticalMechanics.QuantumModes.fermi (β * ω)) 0 t =
    PhyslibStatisticalMechanics.Quantum.Thermalisation.state
      (PhyslibStatisticalMechanics.QuantumModes.fermi (β * ω)) 0
```

### `PhyslibStatisticalMechanics.Quantum.MasterEquation.coherence_norm`

The magnitude decays at half the population relaxation rate.

```lean
theorem PhyslibStatisticalMechanics.Quantum.MasterEquation.coherence_norm (ω Γ : ℝ) (z : ℂ) (t : ℝ) :
  ‖PhyslibStatisticalMechanics.Quantum.MasterEquation.coherence ω Γ z t‖ =
    Real.exp (-(Γ / 2) * t) * ‖z‖
```

### `PhyslibStatisticalMechanics.Quantum.MasterEquation.interior`

Both levels are populated after any strictly positive time, even from
a pure energy eigenstate.

```lean
theorem PhyslibStatisticalMechanics.Quantum.MasterEquation.interior {Γ t p : ℝ} (β ω : ℝ) (hΓ : 0 < Γ)
  (ht : 0 < t) (hp : p ∈ Set.Icc 0 1) :
  PhyslibStatisticalMechanics.Quantum.MasterEquation.excited β ω Γ p t ∈ Set.Ioo 0 1
```

Hypotheses:

- `hΓ : 0 < Γ`
- `ht : 0 < t`
- `hp : p ∈ Set.Icc 0 1`

### `PhyslibStatisticalMechanics.Quantum.MasterEquation.second_law`

For diagonal input away from equilibrium, system plus bath entropy
increases strictly at every finite forward time. The entropy is continuous
at a pure input even when its derivative there diverges.

```lean
theorem PhyslibStatisticalMechanics.Quantum.MasterEquation.second_law {Γ p : ℝ} (β ω : ℝ) (hΓ : 0 < Γ)
  (hp : p ∈ Set.Icc 0 1) (hne : p ≠ PhyslibStatisticalMechanics.QuantumModes.fermi (β * ω)) :
  StrictMonoOn
    (fun t =>
      PhyslibStatisticalMechanics.Quantum.DetailedBalance.entropy
          (PhyslibStatisticalMechanics.Quantum.MasterEquation.excited β ω Γ p t) -
        β * ω * PhyslibStatisticalMechanics.Quantum.MasterEquation.excited β ω Γ p t)
    (Set.Ici 0)
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hp : p ∈ Set.Icc 0 1`
- `hne : p ≠ PhyslibStatisticalMechanics.QuantumModes.fermi (β * ω)`

### `PhyslibStatisticalMechanics.Quantum.MasterEquation.relaxes`

Long-time relaxation to Gibbs equilibrium, including the decay of both
real components of the coherence.

```lean
theorem PhyslibStatisticalMechanics.Quantum.MasterEquation.relaxes {Γ : ℝ} (β ω p : ℝ) (z : ℂ)
  (hΓ : 0 < Γ) :
  Filter.Tendsto (PhyslibStatisticalMechanics.Quantum.MasterEquation.solution β ω Γ p z)
    Filter.atTop
    (nhds
      (PhyslibStatisticalMechanics.Quantum.Thermalisation.state
        (PhyslibStatisticalMechanics.QuantumModes.fermi (β * ω)) 0))
```

Hypotheses:

- `hΓ : 0 < Γ`
