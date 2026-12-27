# The Ising model on a finite set of bonds and the periodic chain

Module `PhyslibStatisticalMechanics.Ensembles.Ising`, source [`PhyslibStatisticalMechanics/Ensembles/Ising.lean`](../../../PhyslibStatisticalMechanics/Ensembles/Ising.lean).

Each bond is counted once, with its two endpoints specified by maps `l` and `r`.
Parallel bonds and loops are allowed. On the ring of `n + 1` sites we count the
bond from each site to its cyclic successor, even for one or two sites.

The periodic partition sum is the trace of a power of the transfer matrix.
We evaluate that trace for any real coupling and uniform field. Its dominant
root gives a limiting reduced pressure per spin differentiable in the field at any finite β. The inverse
temperature has units of reciprocal energy, `β = 1/(k_B T)`.

### `PhyslibStatisticalMechanics.Ising.spin`

The two values of a spin. An up spin is encoded by `true`.

```lean
def PhyslibStatisticalMechanics.Ising.spin (b : Bool) : ℝ
```

Definition:

```lean
def spin (b : Bool) : ℝ := if b then 1 else -1
```

### `PhyslibStatisticalMechanics.Ising.magnetisation`

The total spin in units of the single-site magnetic moment.

```lean
def PhyslibStatisticalMechanics.Ising.magnetisation.{u_1} {V : Type u_1} [Fintype V] (σ : V → Bool) : ℝ
```

Definition:

```lean
def magnetisation (σ : V → Bool) : ℝ := ∑ i, spin (σ i)
```

### `PhyslibStatisticalMechanics.Ising.hamiltonian`

Ising energy `-J ∑ σᵢσⱼ - h ∑ σᵢ`, with ferromagnetic coupling for positive `J`.

```lean
def PhyslibStatisticalMechanics.Ising.hamiltonian.{u_1, u_2} {V : Type u_1} {E : Type u_2} [Fintype V]
  [Fintype E] (l r : E → V) (J h : ℝ) (σ : V → Bool) : ℝ
```

Definition:

```lean
def hamiltonian (l r : E → V) (J h : ℝ) (σ : V → Bool) : ℝ :=
  -J * (∑ e, spin (σ (l e)) * spin (σ (r e))) - h * magnetisation σ
```

### `PhyslibStatisticalMechanics.Ising.flip`

Global spin reversal.

```lean
def PhyslibStatisticalMechanics.Ising.flip.{u_3} (V : Type u_3) : Equiv.Perm (V → Bool)
```

Definition:

```lean
def flip (V : Type*) : Equiv.Perm (V → Bool) where
  toFun σ i := !(σ i)
  invFun σ i := !(σ i)
  left_inv σ := by funext i; simp
  right_inv σ := by funext i; simp
```

### `PhyslibStatisticalMechanics.Ising.spin_flip`

Flipping a configuration negates each spin.

```lean
theorem PhyslibStatisticalMechanics.Ising.spin_flip.{u_1} {V : Type u_1} (σ : V → Bool) (i : V) :
  PhyslibStatisticalMechanics.Ising.spin ((PhyslibStatisticalMechanics.Ising.flip V) σ i) =
    -PhyslibStatisticalMechanics.Ising.spin (σ i)
```

### `PhyslibStatisticalMechanics.Ising.magnetisation_flip`

Reversing every spin changes the sign of the magnetisation.

```lean
theorem PhyslibStatisticalMechanics.Ising.magnetisation_flip.{u_1} {V : Type u_1} [Fintype V]
  (σ : V → Bool) :
  PhyslibStatisticalMechanics.Ising.magnetisation ((PhyslibStatisticalMechanics.Ising.flip V) σ) =
    -PhyslibStatisticalMechanics.Ising.magnetisation σ
```

### `PhyslibStatisticalMechanics.Ising.hamiltonian_flip`

Reversing every spin is equivalent to reversing the uniform field.

```lean
theorem PhyslibStatisticalMechanics.Ising.hamiltonian_flip.{u_1, u_2} {V : Type u_1} {E : Type u_2}
  [Fintype V] [Fintype E] (l r : E → V) (J h : ℝ) (σ : V → Bool) :
  PhyslibStatisticalMechanics.Ising.hamiltonian l r J h
      ((PhyslibStatisticalMechanics.Ising.flip V) σ) =
    PhyslibStatisticalMechanics.Ising.hamiltonian l r J (-h) σ
```

### `PhyslibStatisticalMechanics.Ising.partitionSum_neg_field`

The partition sum is even in the field on any finite bond system.

```lean
theorem PhyslibStatisticalMechanics.Ising.partitionSum_neg_field.{u_1, u_2} {V : Type u_1} {E : Type u_2}
  [Fintype V] [Fintype E] [DecidableEq V] (l r : E → V) (β J h : ℝ) :
  (PhyslibStatisticalMechanics.partitionSum fun σ =>
      β * PhyslibStatisticalMechanics.Ising.hamiltonian l r J (-h) σ) =
    PhyslibStatisticalMechanics.partitionSum fun σ =>
      β * PhyslibStatisticalMechanics.Ising.hamiltonian l r J h σ
```

### `PhyslibStatisticalMechanics.Ising.mean_zero_field`

The finite-volume Gibbs mean of total magnetisation vanishes at zero
field, even if a short simulation stays in one phase.

```lean
theorem PhyslibStatisticalMechanics.Ising.mean_zero_field.{u_1, u_2} {V : Type u_1} {E : Type u_2}
  [Fintype V] [Fintype E] [DecidableEq V] (l r : E → V) (β J : ℝ) :
  PhyslibStatisticalMechanics.FiniteGibbs.mean
      (PhyslibStatisticalMechanics.gibbs fun σ =>
        β * PhyslibStatisticalMechanics.Ising.hamiltonian l r J 0 σ)
      PhyslibStatisticalMechanics.Ising.magnetisation =
    0
```

### `PhyslibStatisticalMechanics.Ising.susceptibility_zero_field`

Exact zero-field susceptibility of a finite spin system. The derivative
of the mean total magnetisation equals β times its second moment. Divide by
the site count for the response per spin. No infinite-volume limit is taken.

```lean
theorem PhyslibStatisticalMechanics.Ising.susceptibility_zero_field.{u_1, u_2} {V : Type u_1} {E : Type u_2}
  [Fintype V] [Fintype E] [DecidableEq V] (l r : E → V) (β J : ℝ) :
  HasDerivAt
    (fun h =>
      PhyslibStatisticalMechanics.FiniteGibbs.mean
        (PhyslibStatisticalMechanics.gibbs fun σ =>
          β * PhyslibStatisticalMechanics.Ising.hamiltonian l r J h σ)
        PhyslibStatisticalMechanics.Ising.magnetisation)
    (β *
      PhyslibStatisticalMechanics.FiniteGibbs.mean
        (PhyslibStatisticalMechanics.gibbs fun σ =>
          β * PhyslibStatisticalMechanics.Ising.hamiltonian l r J 0 σ)
        fun σ => PhyslibStatisticalMechanics.Ising.magnetisation σ ^ 2)
    0
```

### `PhyslibStatisticalMechanics.Ising.transfer`

A bond weight with half of each endpoint's field energy.

```lean
def PhyslibStatisticalMechanics.Ising.transfer (β J h : ℝ) : Matrix Bool Bool ℝ
```

Definition:

```lean
def transfer (β J h : ℝ) : Matrix Bool Bool ℝ :=
  Matrix.of fun a b => exp (β * (J * (spin a * spin b) + h * (spin a + spin b) / 2))
```

### `PhyslibStatisticalMechanics.Ising.trace_pow_eq_sum`

Closing a path by identifying its endpoint spins gives a matrix trace.

```lean
theorem PhyslibStatisticalMechanics.Ising.trace_pow_eq_sum (M : Matrix Bool Bool ℝ) (n : ℕ) :
  (M ^ (n + 1)).trace = ∑ σ, ∏ i, M (σ i) (σ ((finRotate (n + 1)) i))
```

### `PhyslibStatisticalMechanics.Ising.ringPartition`

The partition function of the ring, summed over all spin configurations.

```lean
def PhyslibStatisticalMechanics.Ising.ringPartition (n : ℕ) (β J h : ℝ) : ℝ
```

Definition:

```lean
def ringPartition (n : ℕ) (β J h : ℝ) : ℝ :=
  partitionSum fun σ => β * hamiltonian id (finRotate (n + 1)) J h σ
```

### `PhyslibStatisticalMechanics.Ising.ringPartition_eq_trace`

The transfer matrix represents the whole configuration sum, including the
bond joining the last site to the first.

```lean
theorem PhyslibStatisticalMechanics.Ising.ringPartition_eq_trace (n : ℕ) (β J h : ℝ) :
  PhyslibStatisticalMechanics.Ising.ringPartition n β J h =
    (PhyslibStatisticalMechanics.Ising.transfer β J h ^ (n + 1)).trace
```

### `PhyslibStatisticalMechanics.Ising.root`

The two roots of the transfer matrix characteristic polynomial. Taking
`plus = true` gives the larger one.

```lean
def PhyslibStatisticalMechanics.Ising.root (β J h : ℝ) (plus : Bool) : ℝ
```

Definition:

```lean
def root (β J h : ℝ) (plus : Bool) : ℝ :=
  let a := exp (β * (J + h))
  let d := exp (β * (J - h))
  let b := exp (β * (-J))
  (a + d + spin plus * √((a - d)^2 + 4 * b^2)) / 2
```

### `PhyslibStatisticalMechanics.Ising.ringPartition_eq`

**Exact one-dimensional Ising partition sum** for a periodic chain at
arbitrary uniform field, without a thermodynamic limit.

```lean
theorem PhyslibStatisticalMechanics.Ising.ringPartition_eq (n : ℕ) (β J h : ℝ) :
  PhyslibStatisticalMechanics.Ising.ringPartition n β J h =
    PhyslibStatisticalMechanics.Ising.root β J h true ^ (n + 1) +
      PhyslibStatisticalMechanics.Ising.root β J h false ^ (n + 1)
```

### `PhyslibStatisticalMechanics.Ising.ringPartition_zero_field`

At zero field the two roots are the sum and difference of the parallel
and antiparallel bond weights.

```lean
theorem PhyslibStatisticalMechanics.Ising.ringPartition_zero_field (n : ℕ) (β J : ℝ) :
  PhyslibStatisticalMechanics.Ising.ringPartition n β J 0 =
    (Real.exp (β * J) + Real.exp (-(β * J))) ^ (n + 1) +
      (Real.exp (β * J) - Real.exp (-(β * J))) ^ (n + 1)
```

### `PhyslibStatisticalMechanics.Ising.root_gap`

At any finite field and coupling the larger root is positive and dominates
in absolute value, even when the smaller root is negative.

```lean
theorem PhyslibStatisticalMechanics.Ising.root_gap (β J h : ℝ) :
  |PhyslibStatisticalMechanics.Ising.root β J h false| <
    PhyslibStatisticalMechanics.Ising.root β J h true
```

### `PhyslibStatisticalMechanics.Ising.pressure_limit`

Reduced pressure per spin in the infinite periodic chain.

```lean
theorem PhyslibStatisticalMechanics.Ising.pressure_limit (β J h : ℝ) :
  Filter.Tendsto
    (fun n => Real.log (PhyslibStatisticalMechanics.Ising.ringPartition n β J h) / (↑n + 1))
    Filter.atTop (nhds (Real.log (PhyslibStatisticalMechanics.Ising.root β J h true)))
```

### `PhyslibStatisticalMechanics.Ising.differentiable_pressure`

The limiting pressure is differentiable at every field for finite β.
In particular there is no field cusp at zero in this one-dimensional model.

```lean
theorem PhyslibStatisticalMechanics.Ising.differentiable_pressure (β J : ℝ) :
  Differentiable ℝ fun h => Real.log (PhyslibStatisticalMechanics.Ising.root β J h true)
```
