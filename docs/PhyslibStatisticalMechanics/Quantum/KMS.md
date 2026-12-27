# The finite Kubo–Martin–Schwinger condition

Module `PhyslibStatisticalMechanics.Quantum.KMS`, source [`PhyslibStatisticalMechanics/Quantum/KMS.lean`](../../../PhyslibStatisticalMechanics/Quantum/KMS.lean).

Take ℏ = 1, β = 1/(k_B T) and a complete energy eigenbasis. Repeated
energies are allowed. For arbitrary complex matrices A and B the Gibbs
correlation F(z) = ⟨A τ_z(B)⟩ is entire. On the closed strip 0 ≤ Im z ≤ β
it is bounded, and its upper edge gives the reversed product ⟨τ_t(B) A⟩.
Here τ_t(B) = exp(iHt) B exp(−iHt).

Conversely even the boundary identity at t = 0 for **all** matrices
determines the trace-one state. The proof works inside the full finite
matrix algebra. It makes no assumption about the thermodynamic limit.
The algebraic identities also apply to β = 0 (the tracial state) and
negative β. The closed strip statement uses β ≥ 0.

### `PhyslibStatisticalMechanics.Quantum.KMS.phase`

Phase of a transition of energy ω at complex time z.

```lean
def PhyslibStatisticalMechanics.Quantum.KMS.phase (ω : ℝ) (z : ℂ) : ℂ
```

Definition:

```lean
def phase (ω : ℝ) (z : ℂ) : ℂ := exp (I * z * ω)
```

### `PhyslibStatisticalMechanics.Quantum.KMS.phase_add`

The transition phase is multiplicative under addition of complex times.

```lean
theorem PhyslibStatisticalMechanics.Quantum.KMS.phase_add (ω : ℝ) (z w : ℂ) :
  PhyslibStatisticalMechanics.Quantum.KMS.phase ω (z + w) =
    PhyslibStatisticalMechanics.Quantum.KMS.phase ω z *
      PhyslibStatisticalMechanics.Quantum.KMS.phase ω w
```

### `PhyslibStatisticalMechanics.Quantum.KMS.phase_imag`

Moving vertically in complex time changes the modulus by a Boltzmann factor.

```lean
theorem PhyslibStatisticalMechanics.Quantum.KMS.phase_imag (ω β : ℝ) :
  PhyslibStatisticalMechanics.Quantum.KMS.phase ω (Complex.I * ↑β) = ↑(Real.exp (-β * ω))
```

### `PhyslibStatisticalMechanics.Quantum.KMS.norm_phase`

The size of a transition phase depends only on the imaginary time shift.

```lean
theorem PhyslibStatisticalMechanics.Quantum.KMS.norm_phase (ω : ℝ) (z : ℂ) :
  ‖PhyslibStatisticalMechanics.Quantum.KMS.phase ω z‖ = Real.exp (-z.im * ω)
```

### `PhyslibStatisticalMechanics.Quantum.KMS.phase_parts`

Oscillatory and decaying factors, separated for direct evaluation.

```lean
theorem PhyslibStatisticalMechanics.Quantum.KMS.phase_parts (ω t τ : ℝ) :
  PhyslibStatisticalMechanics.Quantum.KMS.phase ω (↑t + Complex.I * ↑τ) =
    ↑(Real.exp (-τ * ω)) * (↑(Real.cos (ω * t)) + ↑(Real.sin (ω * t)) * Complex.I)
```

### `PhyslibStatisticalMechanics.Quantum.KMS.evolve`

Heisenberg evolution in the energy eigenbasis.

```lean
def PhyslibStatisticalMechanics.Quantum.KMS.evolve.{u_1} {d : Type u_1} (E : d → ℝ) (z : ℂ)
  (B : Matrix d d ℂ) : Matrix d d ℂ
```

Definition:

```lean
def evolve (E : d → ℝ) (z : ℂ) (B : Matrix d d ℂ) : Matrix d d ℂ :=
  Matrix.of fun i j => phase (E i - E j) z * B i j
```

### `PhyslibStatisticalMechanics.Quantum.KMS.evolve_zero`

At time zero the observable is unchanged.

```lean
theorem PhyslibStatisticalMechanics.Quantum.KMS.evolve_zero.{u_1} {d : Type u_1} (E : d → ℝ)
  (B : Matrix d d ℂ) : PhyslibStatisticalMechanics.Quantum.KMS.evolve E 0 B = B
```

### `PhyslibStatisticalMechanics.Quantum.KMS.evolve_add`

Successive complex-time evolutions add their time arguments.

```lean
theorem PhyslibStatisticalMechanics.Quantum.KMS.evolve_add.{u_1} {d : Type u_1} (E : d → ℝ) (z w : ℂ)
  (B : Matrix d d ℂ) :
  PhyslibStatisticalMechanics.Quantum.KMS.evolve E (z + w) B =
    PhyslibStatisticalMechanics.Quantum.KMS.evolve E z
      (PhyslibStatisticalMechanics.Quantum.KMS.evolve E w B)
```

### `PhyslibStatisticalMechanics.Quantum.KMS.evolve_adjoint`

At real times, Heisenberg evolution respects adjoints.

```lean
theorem PhyslibStatisticalMechanics.Quantum.KMS.evolve_adjoint.{u_1} {d : Type u_1} (E : d → ℝ) (t : ℝ)
  (B : Matrix d d ℂ) :
  PhyslibStatisticalMechanics.Quantum.KMS.evolve E (↑t) B.conjTranspose =
    (PhyslibStatisticalMechanics.Quantum.KMS.evolve E (↑t) B).conjTranspose
```

### `PhyslibStatisticalMechanics.Quantum.KMS.evolve_mul`

Complex time translation respects products, including for non-commuting operators.

```lean
theorem PhyslibStatisticalMechanics.Quantum.KMS.evolve_mul.{u_1} {d : Type u_1} [Fintype d] (E : d → ℝ)
  (z : ℂ) (A B : Matrix d d ℂ) :
  PhyslibStatisticalMechanics.Quantum.KMS.evolve E z (A * B) =
    PhyslibStatisticalMechanics.Quantum.KMS.evolve E z A *
      PhyslibStatisticalMechanics.Quantum.KMS.evolve E z B
```

### `PhyslibStatisticalMechanics.Quantum.KMS.weight`

Probability of eigenvector i, with multiplicities counted separately.

```lean
def PhyslibStatisticalMechanics.Quantum.KMS.weight.{u_1} {d : Type u_1} (E : d → ℝ) (β : ℝ) : d → ℝ
```

Definition:

```lean
def weight (E : d → ℝ) (β : ℝ) : d → ℝ := gibbs (fun i => β * E i)
```

### `PhyslibStatisticalMechanics.Quantum.KMS.weight_shift`

Exact balance between any pair, valid also within a degenerate level.

```lean
theorem PhyslibStatisticalMechanics.Quantum.KMS.weight_shift.{u_1} {d : Type u_1} (E : d → ℝ) (β : ℝ)
  (i j : d) :
  PhyslibStatisticalMechanics.Quantum.KMS.weight E β i * Real.exp (-β * (E j - E i)) =
    PhyslibStatisticalMechanics.Quantum.KMS.weight E β j
```

### `PhyslibStatisticalMechanics.Quantum.KMS.weight_pos`

Each level in the finite basis has positive Gibbs weight.

```lean
theorem PhyslibStatisticalMechanics.Quantum.KMS.weight_pos.{u_1} {d : Type u_1} [Fintype d] (E : d → ℝ)
  (β : ℝ) (i : d) : 0 < PhyslibStatisticalMechanics.Quantum.KMS.weight E β i
```

### `PhyslibStatisticalMechanics.Quantum.KMS.sum_weight`

The Gibbs weights on a nonempty energy basis sum to one.

```lean
theorem PhyslibStatisticalMechanics.Quantum.KMS.sum_weight.{u_1} {d : Type u_1} [Fintype d] [Nonempty d]
  (E : d → ℝ) (β : ℝ) : ∑ i, PhyslibStatisticalMechanics.Quantum.KMS.weight E β i = 1
```

Hypotheses:

- `[Nonempty d]`

### `PhyslibStatisticalMechanics.Quantum.KMS.density`

Gibbs density operator written in this basis.

```lean
def PhyslibStatisticalMechanics.Quantum.KMS.density.{u_1} {d : Type u_1} [DecidableEq d] (E : d → ℝ)
  (β : ℝ) : Matrix d d ℂ
```

Definition:

```lean
def density (E : d → ℝ) (β : ℝ) : Matrix d d ℂ :=
  Matrix.diagonal fun i => (weight E β i : ℂ)
```

### `PhyslibStatisticalMechanics.Quantum.KMS.gibbs_basis`

Conjugating the spectral density by any unitary basis change gives the
normalised operator exponential used in the free energy theorem at β > 0.
At β = 0 both expressions reduce algebraically to the uniform mixture.

```lean
theorem PhyslibStatisticalMechanics.Quantum.KMS.gibbs_basis.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  [Nonempty d] (E : d → ℝ) (β : ℝ) (U : ↥𝐔[d]) :
  ↑↑(PhyslibStatisticalMechanics.Quantum.gibbsState
          ((HermitianMat.conj ↑U) (HermitianMat.diagonal ℂ E)) β⁻¹) =
    ↑U * PhyslibStatisticalMechanics.Quantum.KMS.density E β * (↑U).conjTranspose
```

Hypotheses:

- `[Nonempty d]`

### `PhyslibStatisticalMechanics.Quantum.KMS.heisenberg`

For each pair of levels the evolution solves the Heisenberg equation
dB/dt = i[H,B]. The derivative also exists at every complex time.

```lean
theorem PhyslibStatisticalMechanics.Quantum.KMS.heisenberg.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  (E : d → ℝ) (B : Matrix d d ℂ) (z : ℂ) (i j : d) :
  have H := Matrix.diagonal fun k => ↑(E k);
  have X := PhyslibStatisticalMechanics.Quantum.KMS.evolve E z B;
  HasDerivAt (fun w => PhyslibStatisticalMechanics.Quantum.KMS.evolve E w B i j)
    (Complex.I * (H * X - X * H) i j) z
```

### `PhyslibStatisticalMechanics.Quantum.KMS.twist`

Imaginary translation interchanges the side on which the density acts.

```lean
theorem PhyslibStatisticalMechanics.Quantum.KMS.twist.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  (E : d → ℝ) (β : ℝ) (B : Matrix d d ℂ) (z : ℂ) :
  PhyslibStatisticalMechanics.Quantum.KMS.evolve E (z + Complex.I * ↑β) B *
      PhyslibStatisticalMechanics.Quantum.KMS.density E β =
    PhyslibStatisticalMechanics.Quantum.KMS.density E β *
      PhyslibStatisticalMechanics.Quantum.KMS.evolve E z B
```

### `PhyslibStatisticalMechanics.Quantum.KMS.correlation`

The unsymmetrised two-point function, with A held at time zero.

```lean
def PhyslibStatisticalMechanics.Quantum.KMS.correlation.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  (E : d → ℝ) (β : ℝ) (A B : Matrix d d ℂ) (z : ℂ) : ℂ
```

Definition:

```lean
def correlation (E : d → ℝ) (β : ℝ) (A B : Matrix d d ℂ) (z : ℂ) : ℂ :=
  (density E β * (A * evolve E z B)).trace
```

### `PhyslibStatisticalMechanics.Quantum.KMS.expansion`

The finite spectral expansion keeps both signs of each energy difference.

```lean
theorem PhyslibStatisticalMechanics.Quantum.KMS.expansion.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  (E : d → ℝ) (β : ℝ) (A B : Matrix d d ℂ) (z : ℂ) :
  PhyslibStatisticalMechanics.Quantum.KMS.correlation E β A B z =
    ∑ i,
      ∑ j,
        ↑(PhyslibStatisticalMechanics.Quantum.KMS.weight E β i) *
            PhyslibStatisticalMechanics.Quantum.KMS.phase (E j - E i) z *
          (A i j * B j i)
```

### `PhyslibStatisticalMechanics.Quantum.KMS.entire`

The continuation exists on the whole complex plane for finite systems.

```lean
theorem PhyslibStatisticalMechanics.Quantum.KMS.entire.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  (E : d → ℝ) (β : ℝ) (A B : Matrix d d ℂ) (z : ℂ) :
  AnalyticAt ℂ (PhyslibStatisticalMechanics.Quantum.KMS.correlation E β A B) z
```

### `PhyslibStatisticalMechanics.Quantum.KMS.strip_bound`

A bound independent of real time on the entire closed strip.

```lean
theorem PhyslibStatisticalMechanics.Quantum.KMS.strip_bound.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  (E : d → ℝ) (β : ℝ) (A B : Matrix d d ℂ) (z : ℂ) (hz : z.im ∈ Set.Icc 0 β) :
  ‖PhyslibStatisticalMechanics.Quantum.KMS.correlation E β A B z‖ ≤ ∑ i, ∑ j, ‖A i j‖ * ‖B j i‖
```

Hypotheses:

- `hz : z.im ∈ Set.Icc 0 β`

### `PhyslibStatisticalMechanics.Quantum.KMS.boundary`

**KMS boundary condition.** The identity holds for complex z. Taking
real z gives the boundary values on the two edges of the strip.

```lean
theorem PhyslibStatisticalMechanics.Quantum.KMS.boundary.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  (E : d → ℝ) (β : ℝ) (A B : Matrix d d ℂ) (z : ℂ) :
  PhyslibStatisticalMechanics.Quantum.KMS.correlation E β A B (z + Complex.I * ↑β) =
    (PhyslibStatisticalMechanics.Quantum.KMS.density E β *
        (PhyslibStatisticalMechanics.Quantum.KMS.evolve E z B * A)).trace
```

### `PhyslibStatisticalMechanics.Quantum.KMS.IsKMS`

The t = 0 boundary identity, tested against every pair of matrices.

```lean
def PhyslibStatisticalMechanics.Quantum.KMS.IsKMS.{u_1} {d : Type u_1} [Fintype d] (E : d → ℝ) (β : ℝ)
  (ρ : Matrix d d ℂ) : Prop
```

Definition:

```lean
def IsKMS (E : d → ℝ) (β : ℝ) (ρ : Matrix d d ℂ) : Prop :=
  ∀ A B, (ρ * (A * evolve E (I * β) B)).trace = (ρ * (B * A)).trace
```

### `PhyslibStatisticalMechanics.Quantum.KMS.isKMS_density`

The finite Gibbs matrix satisfies the boundary identity for all operator pairs.

```lean
theorem PhyslibStatisticalMechanics.Quantum.KMS.isKMS_density.{u_1} {d : Type u_1} [Fintype d]
  [DecidableEq d] (E : d → ℝ) (β : ℝ) :
  PhyslibStatisticalMechanics.Quantum.KMS.IsKMS E β
    (PhyslibStatisticalMechanics.Quantum.KMS.density E β)
```

### `PhyslibStatisticalMechanics.Quantum.KMS.isKMS_iff`

**Uniqueness of the finite thermal state.** Together with trace one,
the boundary identity fixes every entry and forces positivity.

```lean
theorem PhyslibStatisticalMechanics.Quantum.KMS.isKMS_iff.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  [Nonempty d] (E : d → ℝ) (β : ℝ) {ρ : Matrix d d ℂ} (tr : ρ.trace = 1) :
  PhyslibStatisticalMechanics.Quantum.KMS.IsKMS E β ρ ↔
    ρ = PhyslibStatisticalMechanics.Quantum.KMS.density E β
```

Hypotheses:

- `[Nonempty d]`
- `tr : ρ.trace = 1`

### `PhyslibStatisticalMechanics.Quantum.KMS.twoLevels`

A two-level system, with energy zero assigned to its ground state.

```lean
def PhyslibStatisticalMechanics.Quantum.KMS.twoLevels (ω : ℝ) : Fin 2 → ℝ
```

Definition:

```lean
def twoLevels (ω : ℝ) : Fin 2 → ℝ := ![0, ω]
```

### `PhyslibStatisticalMechanics.Quantum.KMS.excited`

The Gibbs probability for the excited level is the same logistic function
as the occupation probability of a single fermion orbital.

```lean
theorem PhyslibStatisticalMechanics.Quantum.KMS.excited (ω β : ℝ) :
  PhyslibStatisticalMechanics.Quantum.KMS.weight
      (PhyslibStatisticalMechanics.Quantum.KMS.twoLevels ω) β 1 =
    PhyslibStatisticalMechanics.QuantumModes.fermi (β * ω)
```

### `PhyslibStatisticalMechanics.Quantum.KMS.ground`

For levels 0 and ω the first probability is the complement of the Fermi factor.

```lean
theorem PhyslibStatisticalMechanics.Quantum.KMS.ground (ω β : ℝ) :
  PhyslibStatisticalMechanics.Quantum.KMS.weight
      (PhyslibStatisticalMechanics.Quantum.KMS.twoLevels ω) β 0 =
    1 - PhyslibStatisticalMechanics.QuantumModes.fermi (β * ω)
```

### `PhyslibStatisticalMechanics.Quantum.KMS.flip`

The Pauli X operator changes the energy eigenstate on either side of the gap.

```lean
def PhyslibStatisticalMechanics.Quantum.KMS.flip : Matrix (Fin 2) (Fin 2) ℂ
```

Definition:

```lean
def flip : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
```

### `PhyslibStatisticalMechanics.Quantum.KMS.qubit`

Both lines of the qubit two-point function, also at a vanishing gap.

```lean
theorem PhyslibStatisticalMechanics.Quantum.KMS.qubit (ω β : ℝ) (z : ℂ) :
  PhyslibStatisticalMechanics.Quantum.KMS.correlation
      (PhyslibStatisticalMechanics.Quantum.KMS.twoLevels ω) β
      PhyslibStatisticalMechanics.Quantum.KMS.flip PhyslibStatisticalMechanics.Quantum.KMS.flip z =
    ↑(1 - PhyslibStatisticalMechanics.QuantumModes.fermi (β * ω)) *
        PhyslibStatisticalMechanics.Quantum.KMS.phase ω z +
      ↑(PhyslibStatisticalMechanics.QuantumModes.fermi (β * ω)) *
        PhyslibStatisticalMechanics.Quantum.KMS.phase (-ω) z
```
