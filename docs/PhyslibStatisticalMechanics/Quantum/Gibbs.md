# Quantum Gibbs states and the free energy minimum

Module `PhyslibStatisticalMechanics.Quantum.Gibbs`, source [`PhyslibStatisticalMechanics/Quantum/Gibbs.lean`](../../../PhyslibStatisticalMechanics/Quantum/Gibbs.lean).

The Hamiltonian H is an arbitrary finite complex Hermitian matrix on a
nonempty index type. Write θ = k_B T in the same energy units as H.
At positive θ the normalised exponential exp(−H/θ)/Z is the unique
minimiser of Tr(ρH) − θ Sᵥₙ(ρ) over **all** mixed states. No commutation
of the trial state and H is assumed. The algebraic parameter value θ = 0
uses total division in Lean and has no zero-temperature interpretation.

The minimum follows by dephasing and the classical Gibbs inequality.
Independently, taking the matrix logarithm gives the exact gap as θ
times Physlib's quantum relative entropy. The reference has full rank
so this relative entropy is finite even for a rank-deficient trial state.

### `PhyslibStatisticalMechanics.Quantum.costs`

Dimensionless costs, one per energy eigenvector including multiplicities.

```lean
def PhyslibStatisticalMechanics.Quantum.costs.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  (H : HermitianMat d ℂ) (θ : ℝ) (i : d) : ℝ
```

Definition:

```lean
def costs (H : HermitianMat d ℂ) (θ : ℝ) (i : d) := H.H.eigenvalues i / θ
```

### `PhyslibStatisticalMechanics.Quantum.partition`

Quantum partition function at thermal energy θ = k_B T.

```lean
def PhyslibStatisticalMechanics.Quantum.partition.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  (H : HermitianMat d ℂ) (θ : ℝ) : ℝ
```

Definition:

```lean
def partition (H : HermitianMat d ℂ) (θ : ℝ) := partitionSum (costs H θ)
```

### `PhyslibStatisticalMechanics.Quantum.partition_pos`

The finite spectrum is nonempty, so the normalising factor is positive.

```lean
theorem PhyslibStatisticalMechanics.Quantum.partition_pos.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  [Nonempty d] (H : HermitianMat d ℂ) (θ : ℝ) :
  0 < PhyslibStatisticalMechanics.Quantum.partition H θ
```

Hypotheses:

- `[Nonempty d]`

### `PhyslibStatisticalMechanics.Quantum.gibbsState`

Quantum thermal state, with Gibbs probabilities in an energy eigenbasis.

```lean
def PhyslibStatisticalMechanics.Quantum.gibbsState.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  [Nonempty d] (H : HermitianMat d ℂ) (θ : ℝ) : MState d
```

Definition:

```lean
def gibbsState (H : HermitianMat d ℂ) (θ : ℝ) : MState d :=
  mixture H.H.eigenvectorUnitary (gibbs (costs H θ)) (isProb_gibbs (hasSum_fintype _).summable)
```

### `PhyslibStatisticalMechanics.Quantum.populations_gibbs`

An energy measurement in the spectral basis returns the classical Gibbs weights.

```lean
theorem PhyslibStatisticalMechanics.Quantum.populations_gibbs.{u_1} {d : Type u_1} [Fintype d]
  [DecidableEq d] [Nonempty d] (H : HermitianMat d ℂ) (θ : ℝ) :
  PhyslibStatisticalMechanics.Quantum.populations ⋯.eigenvectorUnitary
      (PhyslibStatisticalMechanics.Quantum.gibbsState H θ) =
    PhyslibStatisticalMechanics.gibbs (PhyslibStatisticalMechanics.Quantum.costs H θ)
```

Hypotheses:

- `[Nonempty d]`

### `PhyslibStatisticalMechanics.Quantum.gibbsState_cfc`

Functional calculus in H recovers the density matrix without choosing
vectors within degenerate eigenspaces.

```lean
theorem PhyslibStatisticalMechanics.Quantum.gibbsState_cfc.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  [Nonempty d] (H : HermitianMat d ℂ) (θ : ℝ) :
  ↑(PhyslibStatisticalMechanics.Quantum.gibbsState H θ) =
    H.cfc fun x => Real.exp (-(x / θ)) / PhyslibStatisticalMechanics.Quantum.partition H θ
```

Hypotheses:

- `[Nonempty d]`

### `PhyslibStatisticalMechanics.Quantum.partition_eq_trace`

The partition function is Tr exp(−H/θ).

```lean
theorem PhyslibStatisticalMechanics.Quantum.partition_eq_trace.{u_1} {d : Type u_1} [Fintype d]
  [DecidableEq d] (H : HermitianMat d ℂ) (θ : ℝ) :
  PhyslibStatisticalMechanics.Quantum.partition H θ = (-θ⁻¹ • H).exp.trace
```

### `PhyslibStatisticalMechanics.Quantum.partition_basis`

A supplied diagonalisation computes Z without sorting eigenvalues.

```lean
theorem PhyslibStatisticalMechanics.Quantum.partition_basis.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  (U : ↥𝐔[d]) (E : d → ℝ) (θ : ℝ) :
  PhyslibStatisticalMechanics.Quantum.partition ((HermitianMat.conj ↑U) (HermitianMat.diagonal ℂ E))
      θ =
    PhyslibStatisticalMechanics.partitionSum fun i => E i / θ
```

### `PhyslibStatisticalMechanics.Quantum.gibbsState_basis`

Any orthonormal energy eigenbasis gives the same Gibbs state.

```lean
theorem PhyslibStatisticalMechanics.Quantum.gibbsState_basis.{u_1} {d : Type u_1} [Fintype d]
  [DecidableEq d] [Nonempty d] (U : ↥𝐔[d]) (E : d → ℝ) (θ : ℝ) :
  PhyslibStatisticalMechanics.Quantum.gibbsState
      ((HermitianMat.conj ↑U) (HermitianMat.diagonal ℂ E)) θ =
    PhyslibStatisticalMechanics.Quantum.mixture U
      (PhyslibStatisticalMechanics.gibbs fun i => E i / θ) ⋯
```

Hypotheses:

- `[Nonempty d]`

### `PhyslibStatisticalMechanics.Quantum.gibbsState_eq_exp`

The state is exp(−H/θ)/Z, with the exponential defined by spectral calculus.

```lean
theorem PhyslibStatisticalMechanics.Quantum.gibbsState_eq_exp.{u_1} {d : Type u_1} [Fintype d]
  [DecidableEq d] [Nonempty d] (H : HermitianMat d ℂ) (θ : ℝ) :
  ↑(PhyslibStatisticalMechanics.Quantum.gibbsState H θ) =
    (PhyslibStatisticalMechanics.Quantum.partition H θ)⁻¹ • (-θ⁻¹ • H).exp
```

Hypotheses:

- `[Nonempty d]`

### `PhyslibStatisticalMechanics.Quantum.gibbsState_full_rank`

All occupations are positive. In particular the density operator has full rank.

```lean
theorem PhyslibStatisticalMechanics.Quantum.gibbsState_full_rank.{u_1} {d : Type u_1} [Fintype d]
  [DecidableEq d] [Nonempty d] (H : HermitianMat d ℂ) (θ : ℝ) :
  (↑(PhyslibStatisticalMechanics.Quantum.gibbsState H θ)).NonSingular
```

Hypotheses:

- `[Nonempty d]`

### `PhyslibStatisticalMechanics.Quantum.log_gibbsState`

The density matrix logarithm is an affine function of the Hamiltonian.

```lean
theorem PhyslibStatisticalMechanics.Quantum.log_gibbsState.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  [Nonempty d] (H : HermitianMat d ℂ) (θ : ℝ) :
  (↑(PhyslibStatisticalMechanics.Quantum.gibbsState H θ)).log =
    -θ⁻¹ • H - Real.log (PhyslibStatisticalMechanics.Quantum.partition H θ) • 1
```

Hypotheses:

- `[Nonempty d]`

### `PhyslibStatisticalMechanics.Quantum.freeEnergy`

Free energy of a trial state in energy units, at bath thermal energy θ.

```lean
def PhyslibStatisticalMechanics.Quantum.freeEnergy.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  (H : HermitianMat d ℂ) (θ : ℝ) (ρ : MState d) : ℝ
```

Definition:

```lean
def freeEnergy (H : HermitianMat d ℂ) (θ : ℝ) (ρ : MState d) :=
  ⟪ρ.M, H⟫ - θ * Sᵥₙ ρ
```

### `PhyslibStatisticalMechanics.Quantum.relative_gibbs_finite`

The relative entropy to a thermal state cannot diverge.

```lean
theorem PhyslibStatisticalMechanics.Quantum.relative_gibbs_finite.{u_1} {d : Type u_1} [Fintype d]
  [DecidableEq d] [Nonempty d] (H : HermitianMat d ℂ) (θ : ℝ) (ρ : MState d) :
  𝐃(ρ‖PhyslibStatisticalMechanics.Quantum.gibbsState H θ) ≠ ⊤
```

Hypotheses:

- `[Nonempty d]`

### `PhyslibStatisticalMechanics.Quantum.freeEnergy_eq_relative`

Free energy decomposes into the equilibrium value and the cost of
departing from the Gibbs state, measured by Umegaki relative entropy.

```lean
theorem PhyslibStatisticalMechanics.Quantum.freeEnergy_eq_relative.{u_1} {d : Type u_1} [Fintype d]
  [DecidableEq d] [Nonempty d] (H : HermitianMat d ℂ) {θ : ℝ} (hθ : 0 < θ) (ρ : MState d) :
  PhyslibStatisticalMechanics.Quantum.freeEnergy H θ ρ =
    -θ * Real.log (PhyslibStatisticalMechanics.Quantum.partition H θ) +
      θ * 𝐃(ρ‖PhyslibStatisticalMechanics.Quantum.gibbsState H θ).toReal
```

Hypotheses:

- `[Nonempty d]`
- `hθ : 0 < θ`

### `PhyslibStatisticalMechanics.Quantum.freeEnergy_gibbs`

The equilibrium free energy is −k_B T log Z.

```lean
theorem PhyslibStatisticalMechanics.Quantum.freeEnergy_gibbs.{u_1} {d : Type u_1} [Fintype d]
  [DecidableEq d] [Nonempty d] (H : HermitianMat d ℂ) {θ : ℝ} (hθ : 0 < θ) :
  PhyslibStatisticalMechanics.Quantum.freeEnergy H θ
      (PhyslibStatisticalMechanics.Quantum.gibbsState H θ) =
    -θ * Real.log (PhyslibStatisticalMechanics.Quantum.partition H θ)
```

Hypotheses:

- `[Nonempty d]`
- `hθ : 0 < θ`

### `PhyslibStatisticalMechanics.Quantum.freeEnergy_minimum`

**Quantum variational principle.** Any state, with or without
coherence between energy levels, has at least the Gibbs free energy.

```lean
theorem PhyslibStatisticalMechanics.Quantum.freeEnergy_minimum.{u_1} {d : Type u_1} [Fintype d]
  [DecidableEq d] [Nonempty d] (H : HermitianMat d ℂ) {θ : ℝ} (hθ : 0 < θ) (ρ : MState d) :
  PhyslibStatisticalMechanics.Quantum.freeEnergy H θ
      (PhyslibStatisticalMechanics.Quantum.gibbsState H θ) ≤
    PhyslibStatisticalMechanics.Quantum.freeEnergy H θ ρ
```

Hypotheses:

- `[Nonempty d]`
- `hθ : 0 < θ`

### `PhyslibStatisticalMechanics.Quantum.entropy_maximum`

With an upper bound on mean energy fixed at the equilibrium value,
the Gibbs state maximises entropy over arbitrary trial states.

```lean
theorem PhyslibStatisticalMechanics.Quantum.entropy_maximum.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  [Nonempty d] (H : HermitianMat d ℂ) {θ : ℝ} (hθ : 0 < θ) (ρ : MState d)
  (hE : inner ℝ (↑ρ) H ≤ inner ℝ (↑(PhyslibStatisticalMechanics.Quantum.gibbsState H θ)) H) :
  Sᵥₙ ρ ≤ Sᵥₙ (PhyslibStatisticalMechanics.Quantum.gibbsState H θ)
```

Hypotheses:

- `[Nonempty d]`
- `hθ : 0 < θ`
- `hE : inner ℝ (↑ρ) H ≤ inner ℝ (↑(PhyslibStatisticalMechanics.Quantum.gibbsState H θ)) H`

### `PhyslibStatisticalMechanics.Quantum.freeEnergy_eq_iff`

The minimiser is unique even for degenerate Hamiltonians.

```lean
theorem PhyslibStatisticalMechanics.Quantum.freeEnergy_eq_iff.{u_1} {d : Type u_1} [Fintype d]
  [DecidableEq d] [Nonempty d] (H : HermitianMat d ℂ) {θ : ℝ} (hθ : 0 < θ) (ρ : MState d) :
  PhyslibStatisticalMechanics.Quantum.freeEnergy H θ ρ =
      PhyslibStatisticalMechanics.Quantum.freeEnergy H θ
        (PhyslibStatisticalMechanics.Quantum.gibbsState H θ) ↔
    ρ = PhyslibStatisticalMechanics.Quantum.gibbsState H θ
```

Hypotheses:

- `[Nonempty d]`
- `hθ : 0 < θ`

### `PhyslibStatisticalMechanics.Quantum.freeEnergy_shift`

Moving the zero of energy shifts the free energy by the same constant.

```lean
theorem PhyslibStatisticalMechanics.Quantum.freeEnergy_shift.{u_1} {d : Type u_1} [Fintype d]
  [DecidableEq d] (H : HermitianMat d ℂ) (θ c : ℝ) (ρ : MState d) :
  PhyslibStatisticalMechanics.Quantum.freeEnergy (H + c • 1) θ ρ =
    PhyslibStatisticalMechanics.Quantum.freeEnergy H θ ρ + c
```

### `PhyslibStatisticalMechanics.Quantum.gibbs_shift`

Changing the energy origin does not change the density operator.

```lean
theorem PhyslibStatisticalMechanics.Quantum.gibbs_shift.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  [Nonempty d] (H : HermitianMat d ℂ) {θ : ℝ} (hθ : 0 < θ) (c : ℝ) :
  PhyslibStatisticalMechanics.Quantum.gibbsState (H + c • 1) θ =
    PhyslibStatisticalMechanics.Quantum.gibbsState H θ
```

Hypotheses:

- `[Nonempty d]`
- `hθ : 0 < θ`
