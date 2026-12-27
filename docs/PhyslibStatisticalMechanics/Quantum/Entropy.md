# Von Neumann entropy and removal of coherences

Module `PhyslibStatisticalMechanics.Quantum.Entropy`, source [`PhyslibStatisticalMechanics/Quantum/Entropy.lean`](../../../PhyslibStatisticalMechanics/Quantum/Entropy.lean).

We use Physlib's finite-dimensional complex density matrices `MState` and
its von Neumann entropy `Sᵥₙ` in units of k_B with natural logarithms.
A measurement here resolves a complete orthonormal basis, even within
a degenerate eigenspace. Forgetting the outcome removes coherences in
that basis. The mean of any observable diagonal in the basis is preserved.

Squared overlaps of the measurement basis and an eigenbasis form a
doubly stochastic matrix. Strict concavity determines exactly when
dephasing preserves entropy, including zero or repeated eigenvalues.

### `PhyslibStatisticalMechanics.Quantum.entropy_uConj`

A unitary change of state preserves von Neumann entropy.

```lean
theorem PhyslibStatisticalMechanics.Quantum.entropy_uConj.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  (ρ : MState d) (U : ↥𝐔[d]) : Sᵥₙ (ρ.uConj U) = Sᵥₙ ρ
```

### `PhyslibStatisticalMechanics.Quantum.populations`

Probabilities of the basis vectors given by the columns of U.

```lean
def PhyslibStatisticalMechanics.Quantum.populations.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  (U : ↥𝐔[d]) (ρ : MState d) (i : d) : ℝ
```

Definition:

```lean
def populations (U : 𝐔[d]) (ρ : MState d) (i : d) : ℝ :=
  ((ρ.uConj (star U)).m i i).re
```

### `PhyslibStatisticalMechanics.Quantum.populations_isProb`

Positivity and the trace-one condition give normalised probabilities.

```lean
theorem PhyslibStatisticalMechanics.Quantum.populations_isProb.{u_1} {d : Type u_1} [Fintype d]
  [DecidableEq d] (U : ↥𝐔[d]) (ρ : MState d) :
  PhyslibStatisticalMechanics.IsProb (PhyslibStatisticalMechanics.Quantum.populations U ρ)
```

### `PhyslibStatisticalMechanics.Quantum.mixture`

A density matrix with the given probabilities in the columns of U.

```lean
def PhyslibStatisticalMechanics.Quantum.mixture.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  (U : ↥𝐔[d]) (p : d → ℝ) (hp : PhyslibStatisticalMechanics.IsProb p) : MState d
```

Definition:

```lean
def mixture (U : 𝐔[d]) (p : d → ℝ) (hp : IsProb p) : MState d where
  M := (diagonal ℂ p).conj U.val
  nonneg := conj_nonneg _ (diagonal_nonneg.mpr hp.nonneg)
  tr := by
    have h := hp.hasSum.tsum_eq
    rw [tsum_fintype] at h
    rw [trace_conj_unitary, trace_diagonal, h]
```

### `PhyslibStatisticalMechanics.Quantum.entropy_mixture`

Entropy of an orthogonal mixture is the Shannon entropy of its weights.

```lean
theorem PhyslibStatisticalMechanics.Quantum.entropy_mixture.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  (U : ↥𝐔[d]) {p : d → ℝ} (hp : PhyslibStatisticalMechanics.IsProb p) :
  Sᵥₙ (PhyslibStatisticalMechanics.Quantum.mixture U p hp) = PhyslibStatisticalMechanics.entropy p
```

Hypotheses:

- `hp : PhyslibStatisticalMechanics.IsProb p`

### `PhyslibStatisticalMechanics.Quantum.populations_mixture`

Measuring in the original basis of a mixture recovers its weights.

```lean
theorem PhyslibStatisticalMechanics.Quantum.populations_mixture.{u_1} {d : Type u_1} [Fintype d]
  [DecidableEq d] (U : ↥𝐔[d]) {p : d → ℝ} (hp : PhyslibStatisticalMechanics.IsProb p) :
  PhyslibStatisticalMechanics.Quantum.populations U
      (PhyslibStatisticalMechanics.Quantum.mixture U p hp) =
    p
```

Hypotheses:

- `hp : PhyslibStatisticalMechanics.IsProb p`

### `PhyslibStatisticalMechanics.Quantum.dephase`

Dephasing in a chosen orthonormal basis, with the measurement result discarded.

```lean
def PhyslibStatisticalMechanics.Quantum.dephase.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  (U : ↥𝐔[d]) (ρ : MState d) : MState d
```

Definition:

```lean
def dephase (U : 𝐔[d]) (ρ : MState d) : MState d :=
  mixture U (populations U ρ) (populations_isProb U ρ)
```

### `PhyslibStatisticalMechanics.Quantum.populations_dephase`

An immediate repetition of the measurement has the same statistics.

```lean
theorem PhyslibStatisticalMechanics.Quantum.populations_dephase.{u_1} {d : Type u_1} [Fintype d]
  [DecidableEq d] (U : ↥𝐔[d]) (ρ : MState d) :
  PhyslibStatisticalMechanics.Quantum.populations U
      (PhyslibStatisticalMechanics.Quantum.dephase U ρ) =
    PhyslibStatisticalMechanics.Quantum.populations U ρ
```

### `PhyslibStatisticalMechanics.Quantum.mean_eq_population_sum`

Expectation of an observable diagonal in the measurement basis.

```lean
theorem PhyslibStatisticalMechanics.Quantum.mean_eq_population_sum.{u_1} {d : Type u_1} [Fintype d]
  [DecidableEq d] (U : ↥𝐔[d]) (ρ : MState d) (E : d → ℝ) :
  inner ℝ (↑ρ) ((HermitianMat.conj ↑U) (HermitianMat.diagonal ℂ E)) =
    ∑ i, PhyslibStatisticalMechanics.Quantum.populations U ρ i * E i
```

### `PhyslibStatisticalMechanics.Quantum.purity_mixture`

Purity is the sum of squared probabilities in an orthogonal mixture.

```lean
theorem PhyslibStatisticalMechanics.Quantum.purity_mixture.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  (U : ↥𝐔[d]) {p : d → ℝ} (hp : PhyslibStatisticalMechanics.IsProb p) :
  ↑(PhyslibStatisticalMechanics.Quantum.mixture U p hp).purity = ∑ i, p i ^ 2
```

Hypotheses:

- `hp : PhyslibStatisticalMechanics.IsProb p`

### `PhyslibStatisticalMechanics.Quantum.relative_mixture`

Relative entropy to an orthogonal mixture with strictly positive weights
depends on the full input entropy and the populations in the reference basis.
Coherences contribute to the former.

```lean
theorem PhyslibStatisticalMechanics.Quantum.relative_mixture.{u_1} {d : Type u_1} [Fintype d]
  [DecidableEq d] (U : ↥𝐔[d]) (ρ : MState d) {p : d → ℝ} (hp : PhyslibStatisticalMechanics.IsProb p)
  (hpos : ∀ (i : d), 0 < p i) :
  𝐃(ρ‖PhyslibStatisticalMechanics.Quantum.mixture U p hp) ≠ ⊤ ∧
    𝐃(ρ‖PhyslibStatisticalMechanics.Quantum.mixture U p hp).toReal =
      -Sᵥₙ ρ - ∑ i, PhyslibStatisticalMechanics.Quantum.populations U ρ i * Real.log (p i)
```

Hypotheses:

- `hp : PhyslibStatisticalMechanics.IsProb p`
- `hpos : ∀ (i : d), 0 < p i`

### `PhyslibStatisticalMechanics.Quantum.mean_dephase`

Dephasing preserves the mean energy in an energy eigenbasis.

```lean
theorem PhyslibStatisticalMechanics.Quantum.mean_dephase.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  (H : HermitianMat d ℂ) (ρ : MState d) :
  inner ℝ (↑(PhyslibStatisticalMechanics.Quantum.dephase ⋯.eigenvectorUnitary ρ)) H = inner ℝ (↑ρ) H
```

### `PhyslibStatisticalMechanics.Quantum.entropy_le_dephase`

Dephasing cannot lower entropy, for any input state and any basis.

```lean
theorem PhyslibStatisticalMechanics.Quantum.entropy_le_dephase.{u_1} {d : Type u_1} [Fintype d]
  [DecidableEq d] (U : ↥𝐔[d]) (ρ : MState d) :
  Sᵥₙ ρ ≤ Sᵥₙ (PhyslibStatisticalMechanics.Quantum.dephase U ρ)
```

### `PhyslibStatisticalMechanics.Quantum.entropy_dephase_eq_iff`

Equality holds precisely when the state already has no coherences
in the chosen basis.

```lean
theorem PhyslibStatisticalMechanics.Quantum.entropy_dephase_eq_iff.{u_1} {d : Type u_1} [Fintype d]
  [DecidableEq d] (U : ↥𝐔[d]) (ρ : MState d) :
  Sᵥₙ ρ = Sᵥₙ (PhyslibStatisticalMechanics.Quantum.dephase U ρ) ↔
    ρ = PhyslibStatisticalMechanics.Quantum.dephase U ρ
```
