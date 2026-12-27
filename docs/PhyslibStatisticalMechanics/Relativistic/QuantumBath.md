# Work from a pair of quantum systems at gravitational equilibrium

Module `PhyslibStatisticalMechanics.Relativistic.QuantumBath`, source [`PhyslibStatisticalMechanics/Relativistic/QuantumBath.lean`](../../../PhyslibStatisticalMechanics/Relativistic/QuantumBath.lean).

Take finite systems held at fixed clock rates A and B relative to a common
reference time. Local thermal energies a and b are in units of energy
(k_B times the local temperature), so the Tolman condition is A a = B b.
The energies measured at the reference clock are additive at the beginning
and end of a cyclic drive. Interactions can act during the drive.

With initial Gibbs marginals, the work delivered by any joint unitary is
bounded by the redshifted thermal energy times the decrease in mutual
information. For an initial product state no positive work is possible.
An entangled state with the very same two marginals can have a different
work bound. We make no assertion that every unitary can be realised.

### `PhyslibStatisticalMechanics.QuantumBath.energy`

Expected energy at the reference clock, with no interaction energy.

```lean
def PhyslibStatisticalMechanics.QuantumBath.energy.{u_1, u_2} {d : Type u_1} {e : Type u_2} [Fintype d]
  [Fintype e] [DecidableEq d] [DecidableEq e] (A B : ℝ) (H : HermitianMat d ℂ)
  (K : HermitianMat e ℂ) (ρ : MState (d × e)) : ℝ
```

Definition:

```lean
def energy (A B : ℝ) (H : HermitianMat d ℂ) (K : HermitianMat e ℂ)
    (ρ : MState (d × e)) : ℝ :=
  A * ⟪ρ.traceRight.M, H⟫ + B * ⟪ρ.traceLeft.M, K⟫
```

### `PhyslibStatisticalMechanics.QuantumBath.decomposition`

Correlations contribute a separate term to the composite free energy.

```lean
theorem PhyslibStatisticalMechanics.QuantumBath.decomposition.{u_1, u_2} {d : Type u_1} {e : Type u_2}
  [Fintype d] [Fintype e] [DecidableEq d] [DecidableEq e] (H : HermitianMat d ℂ)
  (K : HermitianMat e ℂ) (ρ : MState (d × e)) {A B a b θ : ℝ} (ha : A * a = θ) (hb : B * b = θ) :
  PhyslibStatisticalMechanics.QuantumBath.energy A B H K ρ - θ * Sᵥₙ ρ =
    A * PhyslibStatisticalMechanics.Quantum.freeEnergy H a ρ.traceRight +
        B * PhyslibStatisticalMechanics.Quantum.freeEnergy K b ρ.traceLeft +
      θ * qMutualInfo ρ
```

Hypotheses:

- `ha : A * a = θ`
- `hb : B * b = θ`

### `PhyslibStatisticalMechanics.QuantumBath.gibbs_redshift`

Redshifting both the Hamiltonian and thermal energy leaves the state invariant.

```lean
theorem PhyslibStatisticalMechanics.QuantumBath.gibbs_redshift.{u_1} {d : Type u_1} [Fintype d]
  [DecidableEq d] [Nonempty d] (H : HermitianMat d ℂ) (a : ℝ) {A : ℝ} (hA : 0 < A) :
  PhyslibStatisticalMechanics.Quantum.gibbsState (A • H) (A * a) =
    PhyslibStatisticalMechanics.Quantum.gibbsState H a
```

Hypotheses:

- `[Nonempty d]`
- `hA : 0 < A`

### `PhyslibStatisticalMechanics.QuantumBath.work_le_information`

A cyclic unitary drive with initially thermal marginals. Positive work
requires a strict decrease of mutual information, measured in nats.

```lean
theorem PhyslibStatisticalMechanics.QuantumBath.work_le_information.{u_1, u_2} {d : Type u_1} {e : Type u_2}
  [Fintype d] [Fintype e] [DecidableEq d] [DecidableEq e] [Nonempty d] [Nonempty e]
  (H : HermitianMat d ℂ) (K : HermitianMat e ℂ) {A B a b θ : ℝ} (hA : 0 < A) (hB : 0 < B)
  (ha : 0 < a) (hb : 0 < b) (h1 : A * a = θ) (h2 : B * b = θ) (ρ : MState (d × e)) (U : ↥𝐔[d × e])
  (l : ρ.traceRight = PhyslibStatisticalMechanics.Quantum.gibbsState H a)
  (r : ρ.traceLeft = PhyslibStatisticalMechanics.Quantum.gibbsState K b) :
  PhyslibStatisticalMechanics.QuantumBath.energy A B H K ρ -
      PhyslibStatisticalMechanics.QuantumBath.energy A B H K (ρ.uConj U) ≤
    θ * (qMutualInfo ρ - qMutualInfo (ρ.uConj U))
```

Hypotheses:

- `[Nonempty d]`
- `[Nonempty e]`
- `hA : 0 < A`
- `hB : 0 < B`
- `ha : 0 < a`
- `hb : 0 < b`
- `h1 : A * a = θ`
- `h2 : B * b = θ`
- `l : ρ.traceRight = PhyslibStatisticalMechanics.Quantum.gibbsState H a`
- `r : ρ.traceLeft = PhyslibStatisticalMechanics.Quantum.gibbsState K b`

### `PhyslibStatisticalMechanics.QuantumBath.passive`

A product of local Gibbs states at a common redshifted temperature is
passive even under joint operations on both systems.

```lean
theorem PhyslibStatisticalMechanics.QuantumBath.passive.{u_1, u_2} {d : Type u_1} {e : Type u_2} [Fintype d]
  [Fintype e] [DecidableEq d] [DecidableEq e] [Nonempty d] [Nonempty e] (H : HermitianMat d ℂ)
  (K : HermitianMat e ℂ) {A B a b : ℝ} (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 0 < b)
  (ht : A * a = B * b) (U : ↥𝐔[d × e]) :
  have ρ :=
    PhyslibStatisticalMechanics.Quantum.gibbsState H a ⊗ᴹ
      PhyslibStatisticalMechanics.Quantum.gibbsState K b;
  PhyslibStatisticalMechanics.QuantumBath.energy A B H K ρ ≤
    PhyslibStatisticalMechanics.QuantumBath.energy A B H K (ρ.uConj U)
```

Hypotheses:

- `[Nonempty d]`
- `[Nonempty e]`
- `hA : 0 < A`
- `hB : 0 < B`
- `ha : 0 < a`
- `hb : 0 < b`
- `ht : A * a = B * b`
