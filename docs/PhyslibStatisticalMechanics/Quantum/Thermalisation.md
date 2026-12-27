# A qubit in contact with a heat bath

Module `PhyslibStatisticalMechanics.Quantum.Thermalisation`, source [`PhyslibStatisticalMechanics/Quantum/Thermalisation.lean`](../../../PhyslibStatisticalMechanics/Quantum/Thermalisation.lean).

The generalised amplitude damping channel has an equilibrium excited population q
and retains a fraction t of the initial population difference from equilibrium.
It retains a fraction √t of each complex coherence, in the energy basis in an
interaction picture. Both q and t are in the closed unit interval. Taking
q = 1/(1 + exp x) for reduced gap x gives the two-level Gibbs state.
For positive level spacing, q > 1/2 describes population inversion.
The excited population is the second diagonal entry. The upper off-diagonal
coherence z obeys |z|² ≤ p(1 − p) precisely when the input is positive.

The model assumes repeated identical contacts without memory. The four Kraus
operators specify the full quantum dynamics.
Their completeness gives trace preservation and their form ensures positivity.
Strict relaxation requires t < 1. At t = 1 the channel fixes every state.

### `PhyslibStatisticalMechanics.Quantum.Thermalisation.Qubit`

Matrices in the energy basis, ground state first.

```lean
abbrev PhyslibStatisticalMechanics.Quantum.Thermalisation.Qubit : Type
```

Definition:

```lean
abbrev Qubit := Matrix (Fin 2) (Fin 2) ℂ
```

### `PhyslibStatisticalMechanics.Quantum.Thermalisation.kraus`

Kraus operators for decay and excitation, including the no-jump branches.

```lean
def PhyslibStatisticalMechanics.Quantum.Thermalisation.kraus (q t : ℝ) :
  Fin 4 → PhyslibStatisticalMechanics.Quantum.Thermalisation.Qubit
```

Definition:

```lean
def kraus (q t : ℝ) : Fin 4 → Qubit :=
  ![ (√(1-q) : ℂ) • !![1, 0; 0, (√t : ℂ)],
     (√(1-q) : ℂ) • !![0, (√(1-t) : ℂ); 0, 0],
     (√q : ℂ) • !![(√t : ℂ), 0; 0, 1],
     (√q : ℂ) • !![0, 0; (√(1-t) : ℂ), 0] ]
```

### `PhyslibStatisticalMechanics.Quantum.Thermalisation.step`

One contact acts on the entire matrix, including any initial coherence.

```lean
def PhyslibStatisticalMechanics.Quantum.Thermalisation.step (q t : ℝ)
  (ρ : PhyslibStatisticalMechanics.Quantum.Thermalisation.Qubit) :
  PhyslibStatisticalMechanics.Quantum.Thermalisation.Qubit
```

Definition:

```lean
def step (q t : ℝ) (ρ : Qubit) : Qubit := krausApply (kraus q t) ρ
```

### `PhyslibStatisticalMechanics.Quantum.Thermalisation.state`

A trace-one Hermitian qubit with excited population p and coherence z.
Positivity of the initial state is needed for a physical interpretation.

```lean
def PhyslibStatisticalMechanics.Quantum.Thermalisation.state (p : ℝ) (z : ℂ) :
  PhyslibStatisticalMechanics.Quantum.Thermalisation.Qubit
```

Definition:

```lean
def state (p : ℝ) (z : ℂ) : Qubit :=
  !![1 - (p : ℂ), z; star z, (p : ℂ)]
```

### `PhyslibStatisticalMechanics.Quantum.Thermalisation.population`

Excited population after one contact.

```lean
def PhyslibStatisticalMechanics.Quantum.Thermalisation.population (q t p : ℝ) : ℝ
```

Definition:

```lean
def population (q t p : ℝ) : ℝ := q + t * (p - q)
```

### `PhyslibStatisticalMechanics.Quantum.Thermalisation.channel`

Completeness of the four Kraus operators.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Thermalisation.channel {q t : ℝ} (hq : q ∈ Set.Icc 0 1)
  (ht : t ∈ Set.Icc 0 1) :
  IsKrausChannel (PhyslibStatisticalMechanics.Quantum.Thermalisation.kraus q t)
```

Hypotheses:

- `hq : q ∈ Set.Icc 0 1`
- `ht : t ∈ Set.Icc 0 1`

### `PhyslibStatisticalMechanics.Quantum.Thermalisation.positive`

The Kraus representation preserves positivity even for non-diagonal inputs.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Thermalisation.positive (q t : ℝ)
  {ρ : PhyslibStatisticalMechanics.Quantum.Thermalisation.Qubit} (h : Matrix.PosSemidef ρ) :
  Matrix.PosSemidef (PhyslibStatisticalMechanics.Quantum.Thermalisation.step q t ρ)
```

Hypotheses:

- `h : Matrix.PosSemidef ρ`

### `PhyslibStatisticalMechanics.Quantum.Thermalisation.trace`

Every contact preserves trace for arbitrary input matrices.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Thermalisation.trace {q t : ℝ} (hq : q ∈ Set.Icc 0 1)
  (ht : t ∈ Set.Icc 0 1) (ρ : PhyslibStatisticalMechanics.Quantum.Thermalisation.Qubit) :
  Matrix.trace (PhyslibStatisticalMechanics.Quantum.Thermalisation.step q t ρ) = Matrix.trace ρ
```

Hypotheses:

- `hq : q ∈ Set.Icc 0 1`
- `ht : t ∈ Set.Icc 0 1`

### `PhyslibStatisticalMechanics.Quantum.Thermalisation.update`

The channel moves the population towards q and damps each coherence by √t.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Thermalisation.update {q t : ℝ} (hq : q ∈ Set.Icc 0 1)
  (ht : t ∈ Set.Icc 0 1) (p : ℝ) (z : ℂ) :
  PhyslibStatisticalMechanics.Quantum.Thermalisation.step q t
      (PhyslibStatisticalMechanics.Quantum.Thermalisation.state p z) =
    PhyslibStatisticalMechanics.Quantum.Thermalisation.state
      (PhyslibStatisticalMechanics.Quantum.Thermalisation.population q t p) (↑√t * z)
```

Hypotheses:

- `hq : q ∈ Set.Icc 0 1`
- `ht : t ∈ Set.Icc 0 1`

### `PhyslibStatisticalMechanics.Quantum.Thermalisation.normal_form`

Any Hermitian qubit of unit trace has the form used in the update rule.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Thermalisation.normal_form
  {ρ : PhyslibStatisticalMechanics.Quantum.Thermalisation.Qubit} (herm : Matrix.IsHermitian ρ)
  (tr : Matrix.trace ρ = 1) :
  ρ = PhyslibStatisticalMechanics.Quantum.Thermalisation.state (ρ 1 1).re (ρ 0 1)
```

Hypotheses:

- `herm : Matrix.IsHermitian ρ`
- `tr : Matrix.trace ρ = 1`

### `PhyslibStatisticalMechanics.Quantum.Thermalisation.state_trace`

Every state in these coordinates has unit trace, even before imposing
the population and coherence bounds.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Thermalisation.state_trace (p : ℝ) (z : ℂ) :
  Matrix.trace (PhyslibStatisticalMechanics.Quantum.Thermalisation.state p z) = 1
```

### `PhyslibStatisticalMechanics.Quantum.Thermalisation.state_det`

The determinant measures the remaining allowance for coherence.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Thermalisation.state_det (p : ℝ) (z : ℂ) :
  Matrix.det (PhyslibStatisticalMechanics.Quantum.Thermalisation.state p z) =
    ↑(p * (1 - p) - Complex.normSq z)
```

### `PhyslibStatisticalMechanics.Quantum.Thermalisation.state_posSemidef_iff`

The population and coherence inequalities characterise physical qubit
states exactly, including pure states at either pole of the Bloch sphere.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Thermalisation.state_posSemidef_iff (p : ℝ) (z : ℂ) :
  Matrix.PosSemidef (PhyslibStatisticalMechanics.Quantum.Thermalisation.state p z) ↔
    p ∈ Set.Icc 0 1 ∧ Complex.normSq z ≤ p * (1 - p)
```

### `PhyslibStatisticalMechanics.Quantum.Thermalisation.preserves_bounds`

One contact maps the Bloch ball into itself. The coherence bound
applies to the propagated population, including both endpoint contacts.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Thermalisation.preserves_bounds {q t : ℝ} (hq : q ∈ Set.Icc 0 1)
  (ht : t ∈ Set.Icc 0 1) {p : ℝ} {z : ℂ} (hp : p ∈ Set.Icc 0 1)
  (hz : Complex.normSq z ≤ p * (1 - p)) :
  PhyslibStatisticalMechanics.Quantum.Thermalisation.population q t p ∈ Set.Icc 0 1 ∧
    t * Complex.normSq z ≤
      PhyslibStatisticalMechanics.Quantum.Thermalisation.population q t p *
        (1 - PhyslibStatisticalMechanics.Quantum.Thermalisation.population q t p)
```

Hypotheses:

- `hq : q ∈ Set.Icc 0 1`
- `ht : t ∈ Set.Icc 0 1`
- `hp : p ∈ Set.Icc 0 1`
- `hz : Complex.normSq z ≤ p * (1 - p)`

### `PhyslibStatisticalMechanics.Quantum.Thermalisation.equilibrium`

The equilibrium state is a density matrix.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Thermalisation.equilibrium {q : ℝ} (hq : q ∈ Set.Icc 0 1) :
  Matrix.PosSemidef (PhyslibStatisticalMechanics.Quantum.Thermalisation.state q 0) ∧
    Matrix.trace (PhyslibStatisticalMechanics.Quantum.Thermalisation.state q 0) = 1
```

Hypotheses:

- `hq : q ∈ Set.Icc 0 1`

### `PhyslibStatisticalMechanics.Quantum.Thermalisation.detailed_balance`

At equilibrium the two opposite population flows are equal.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Thermalisation.detailed_balance (q t : ℝ) :
  (1 - q) * PhyslibStatisticalMechanics.Quantum.Thermalisation.population q t 0 =
    q * (1 - PhyslibStatisticalMechanics.Quantum.Thermalisation.population q t 1)
```

### `PhyslibStatisticalMechanics.Quantum.Thermalisation.stationary`

The diagonal equilibrium state is fixed for every contact time.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Thermalisation.stationary {q t : ℝ} (hq : q ∈ Set.Icc 0 1)
  (ht : t ∈ Set.Icc 0 1) :
  PhyslibStatisticalMechanics.Quantum.Thermalisation.step q t
      (PhyslibStatisticalMechanics.Quantum.Thermalisation.state q 0) =
    PhyslibStatisticalMechanics.Quantum.Thermalisation.state q 0
```

Hypotheses:

- `hq : q ∈ Set.Icc 0 1`
- `ht : t ∈ Set.Icc 0 1`

### `PhyslibStatisticalMechanics.Quantum.Thermalisation.iterate`

Exact n-step state, with population and coherence relaxing at distinct rates.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Thermalisation.iterate {q t : ℝ} (hq : q ∈ Set.Icc 0 1)
  (ht : t ∈ Set.Icc 0 1) (p : ℝ) (z : ℂ) (n : ℕ) :
  (PhyslibStatisticalMechanics.Quantum.Thermalisation.step q t)^[n]
      (PhyslibStatisticalMechanics.Quantum.Thermalisation.state p z) =
    PhyslibStatisticalMechanics.Quantum.Thermalisation.state
      (PhyslibStatisticalMechanics.Quantum.Thermalisation.population q (t ^ n) p) (↑√t ^ n * z)
```

Hypotheses:

- `hq : q ∈ Set.Icc 0 1`
- `ht : t ∈ Set.Icc 0 1`

### `PhyslibStatisticalMechanics.Quantum.Thermalisation.relaxes`

A strict contact converges to the target from every initial density matrix,
including ones with non-zero coherence.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Thermalisation.relaxes {q t : ℝ} (hq : q ∈ Set.Icc 0 1)
  (ht : t ∈ Set.Ico 0 1) {ρ : PhyslibStatisticalMechanics.Quantum.Thermalisation.Qubit}
  (psd : Matrix.PosSemidef ρ) (tr : Matrix.trace ρ = 1) :
  Filter.Tendsto (fun n => (PhyslibStatisticalMechanics.Quantum.Thermalisation.step q t)^[n] ρ)
    Filter.atTop (nhds (PhyslibStatisticalMechanics.Quantum.Thermalisation.state q 0))
```

Hypotheses:

- `hq : q ∈ Set.Icc 0 1`
- `ht : t ∈ Set.Ico 0 1`
- `psd : Matrix.PosSemidef ρ`
- `tr : Matrix.trace ρ = 1`

### `PhyslibStatisticalMechanics.Quantum.Thermalisation.fixed_iff`

A strict contact has just one stationary density matrix.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Thermalisation.fixed_iff {q t : ℝ} (hq : q ∈ Set.Icc 0 1)
  (ht : t ∈ Set.Ico 0 1) {ρ : PhyslibStatisticalMechanics.Quantum.Thermalisation.Qubit}
  (psd : Matrix.PosSemidef ρ) (tr : Matrix.trace ρ = 1) :
  PhyslibStatisticalMechanics.Quantum.Thermalisation.step q t ρ = ρ ↔
    ρ = PhyslibStatisticalMechanics.Quantum.Thermalisation.state q 0
```

Hypotheses:

- `hq : q ∈ Set.Icc 0 1`
- `ht : t ∈ Set.Ico 0 1`
- `psd : Matrix.PosSemidef ρ`
- `tr : Matrix.trace ρ = 1`

### `PhyslibStatisticalMechanics.Quantum.Thermalisation.no_contact`

At t = 1 every density matrix is stationary, regardless of q.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Thermalisation.no_contact {q : ℝ} (hq : q ∈ Set.Icc 0 1)
  {ρ : PhyslibStatisticalMechanics.Quantum.Thermalisation.Qubit} (psd : Matrix.PosSemidef ρ)
  (tr : Matrix.trace ρ = 1) : PhyslibStatisticalMechanics.Quantum.Thermalisation.step q 1 ρ = ρ
```

Hypotheses:

- `hq : q ∈ Set.Icc 0 1`
- `psd : Matrix.PosSemidef ρ`
- `tr : Matrix.trace ρ = 1`
