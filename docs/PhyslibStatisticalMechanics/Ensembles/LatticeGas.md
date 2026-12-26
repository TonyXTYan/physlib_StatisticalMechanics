# An interacting lattice gas and particle–hole symmetry

Module `PhyslibStatisticalMechanics.Ensembles.LatticeGas`, source [`PhyslibStatisticalMechanics/Ensembles/LatticeGas.lean`](../../../PhyslibStatisticalMechanics/Ensembles/LatticeGas.lean).

A site is vacant or singly occupied. Each bond with both ends occupied
contributes `-ε` to the energy. With `true` encoding both an occupied site
and an up spin, the state spaces coincide. On a regular lattice the change
of variables `nᵢ = (1 + σᵢ)/2` gives a uniform Ising field.

The comparison uses grand canonical probabilities, keeping the constant
energy shift in the partition sum. Exchanging particles and holes reflects
the chemical potential about `-d ε/2`, where the equilibrium filling is one half.

### `PhyslibStatisticalMechanics.LatticeGas.occupation`

The number at a site is zero or one.

```lean
def PhyslibStatisticalMechanics.LatticeGas.occupation (b : Bool) : ℕ
```

Definition:

```lean
def occupation (b : Bool) : ℕ := if b then 1 else 0
```

### `PhyslibStatisticalMechanics.LatticeGas.number`

Number of occupied sites.

```lean
def PhyslibStatisticalMechanics.LatticeGas.number.{u_1} {V : Type u_1} [Fintype V] (σ : V → Bool) : ℕ
```

Definition:

```lean
def number (σ : V → Bool) : ℕ := ∑ i, occupation (σ i)
```

### `PhyslibStatisticalMechanics.LatticeGas.energy`

Pair energy, with positive `ε` for attraction. The two endpoint maps
list each bond once, as in the Ising Hamiltonian.

```lean
def PhyslibStatisticalMechanics.LatticeGas.energy.{u_1, u_2} {V : Type u_1} {E : Type u_2} [Fintype E]
  (l r : E → V) (ε : ℝ) (σ : V → Bool) : ℝ
```

Definition:

```lean
def energy (l r : E → V) (ε : ℝ) (σ : V → Bool) : ℝ :=
  -ε * ∑ e, (occupation (σ (l e)) : ℝ) * occupation (σ (r e))
```

### `PhyslibStatisticalMechanics.LatticeGas.Regular`

Every site occurs `d` times among all bond endpoints, expressed by
summing arbitrary site observables over the endpoints.

```lean
def PhyslibStatisticalMechanics.LatticeGas.Regular.{u_1, u_2} {V : Type u_1} {E : Type u_2} [Fintype V]
  [Fintype E] (l r : E → V) (d : ℕ) : Prop
```

Definition:

```lean
def Regular (l r : E → V) (d : ℕ) : Prop :=
  ∀ f : V → ℝ, ∑ e, (f (l e) + f (r e)) = d * ∑ i, f i
```

### `PhyslibStatisticalMechanics.LatticeGas.regular_ring`

The periodic chain has degree two, counting both ends of a loop.

```lean
theorem PhyslibStatisticalMechanics.LatticeGas.regular_ring (n : ℕ) :
  PhyslibStatisticalMechanics.LatticeGas.Regular id (⇑(finRotate (n + 1))) 2
```

### `PhyslibStatisticalMechanics.LatticeGas.field`

Coupling the gas to a reservoir produces this magnetic field.

```lean
def PhyslibStatisticalMechanics.LatticeGas.field (d : ℕ) (ε μ : ℝ) : ℝ
```

Definition:

```lean
def field (d : ℕ) (ε μ : ℝ) : ℝ := d * ε / 4 + μ / 2
```

### `PhyslibStatisticalMechanics.LatticeGas.occupation_eq`

The microscopic change of variables.

```lean
theorem PhyslibStatisticalMechanics.LatticeGas.occupation_eq (b : Bool) :
  ↑(PhyslibStatisticalMechanics.LatticeGas.occupation b) =
    (1 + PhyslibStatisticalMechanics.Ising.spin b) / 2
```

### `PhyslibStatisticalMechanics.LatticeGas.number_eq`

The total spin measures the excess of particles over holes.

```lean
theorem PhyslibStatisticalMechanics.LatticeGas.number_eq.{u_1} {V : Type u_1} [Fintype V] (σ : V → Bool) :
  ↑(PhyslibStatisticalMechanics.LatticeGas.number σ) =
    (↑(Fintype.card V) + PhyslibStatisticalMechanics.Ising.magnetisation σ) / 2
```

### `PhyslibStatisticalMechanics.LatticeGas.energy_sub_mu_number`

**Lattice gas–Ising correspondence.** On a regular lattice the grand
canonical energy is the Ising energy plus a configuration-independent shift.

```lean
theorem PhyslibStatisticalMechanics.LatticeGas.energy_sub_mu_number.{u_1, u_2} {V : Type u_1} {E : Type u_2}
  [Fintype V] [Fintype E] {l r : E → V} {d : ℕ}
  (hd : PhyslibStatisticalMechanics.LatticeGas.Regular l r d) (ε μ : ℝ) (σ : V → Bool) :
  PhyslibStatisticalMechanics.LatticeGas.energy l r ε σ -
      μ * ↑(PhyslibStatisticalMechanics.LatticeGas.number σ) =
    PhyslibStatisticalMechanics.Ising.hamiltonian l r (ε / 4)
        (PhyslibStatisticalMechanics.LatticeGas.field d ε μ) σ -
      (ε * ↑(Fintype.card E) / 4 + μ * ↑(Fintype.card V) / 2)
```

Hypotheses:

- `hd : PhyslibStatisticalMechanics.LatticeGas.Regular l r d`

### `PhyslibStatisticalMechanics.LatticeGas.partitionSum_eq`

The grand partition sum includes the Boltzmann factor of the energy shift.

```lean
theorem PhyslibStatisticalMechanics.LatticeGas.partitionSum_eq.{u_1, u_2} {V : Type u_1} {E : Type u_2}
  [Fintype V] [Fintype E] {l r : E → V} {d : ℕ}
  (hd : PhyslibStatisticalMechanics.LatticeGas.Regular l r d) (β ε μ : ℝ) :
  PhyslibStatisticalMechanics.partitionSum
      (PhyslibStatisticalMechanics.GrandCanonical.exponent
        (PhyslibStatisticalMechanics.LatticeGas.energy l r ε)
        PhyslibStatisticalMechanics.LatticeGas.number β μ) =
    Real.exp (β * (ε * ↑(Fintype.card E) / 4 + μ * ↑(Fintype.card V) / 2)) *
      PhyslibStatisticalMechanics.partitionSum fun σ =>
        β *
          PhyslibStatisticalMechanics.Ising.hamiltonian l r (ε / 4)
            (PhyslibStatisticalMechanics.LatticeGas.field d ε μ) σ
```

Hypotheses:

- `hd : PhyslibStatisticalMechanics.LatticeGas.Regular l r d`

### `PhyslibStatisticalMechanics.LatticeGas.probability_eq`

The normalised distributions agree configuration by configuration.

```lean
theorem PhyslibStatisticalMechanics.LatticeGas.probability_eq.{u_1, u_2} {V : Type u_1} {E : Type u_2}
  [Fintype V] [Fintype E] {l r : E → V} {d : ℕ}
  (hd : PhyslibStatisticalMechanics.LatticeGas.Regular l r d) (β ε μ : ℝ) (σ : V → Bool) :
  PhyslibStatisticalMechanics.GrandCanonical.probability
      (PhyslibStatisticalMechanics.LatticeGas.energy l r ε)
      PhyslibStatisticalMechanics.LatticeGas.number β μ σ =
    PhyslibStatisticalMechanics.gibbs
      (fun τ =>
        β *
          PhyslibStatisticalMechanics.Ising.hamiltonian l r (ε / 4)
            (PhyslibStatisticalMechanics.LatticeGas.field d ε μ) τ)
      σ
```

Hypotheses:

- `hd : PhyslibStatisticalMechanics.LatticeGas.Regular l r d`

### `PhyslibStatisticalMechanics.LatticeGas.number_flip`

Exchanging particles and holes replaces the particle count by its complement.

```lean
theorem PhyslibStatisticalMechanics.LatticeGas.number_flip.{u_1} {V : Type u_1} [Fintype V] (σ : V → Bool) :
  ↑(PhyslibStatisticalMechanics.LatticeGas.number ((PhyslibStatisticalMechanics.Ising.flip V) σ)) =
    ↑(Fintype.card V) - ↑(PhyslibStatisticalMechanics.LatticeGas.number σ)
```

### `PhyslibStatisticalMechanics.LatticeGas.probability_flip`

**Particle–hole symmetry.** On a regular lattice, reversing every occupation
and reflecting the chemical potential about `-d ε/2` leaves probabilities unchanged.

```lean
theorem PhyslibStatisticalMechanics.LatticeGas.probability_flip.{u_1, u_2} {V : Type u_1} {E : Type u_2}
  [Fintype V] [Fintype E] {l r : E → V} {d : ℕ} [DecidableEq V]
  (hd : PhyslibStatisticalMechanics.LatticeGas.Regular l r d) (β ε μ : ℝ) (σ : V → Bool) :
  PhyslibStatisticalMechanics.GrandCanonical.probability
      (PhyslibStatisticalMechanics.LatticeGas.energy l r ε)
      PhyslibStatisticalMechanics.LatticeGas.number β μ
      ((PhyslibStatisticalMechanics.Ising.flip V) σ) =
    PhyslibStatisticalMechanics.GrandCanonical.probability
      (PhyslibStatisticalMechanics.LatticeGas.energy l r ε)
      PhyslibStatisticalMechanics.LatticeGas.number β (-(↑d * ε) - μ) σ
```

Hypotheses:

- `hd : PhyslibStatisticalMechanics.LatticeGas.Regular l r d`

### `PhyslibStatisticalMechanics.LatticeGas.meanNumber_add_reflected`

At reflected chemical potentials, the two mean particle numbers add up to
the total number of sites. This requires regularity but no limit in the lattice size.

```lean
theorem PhyslibStatisticalMechanics.LatticeGas.meanNumber_add_reflected.{u_1, u_2} {V : Type u_1}
  {E : Type u_2} [Fintype V] [Fintype E] {l r : E → V} {d : ℕ} [DecidableEq V]
  (hd : PhyslibStatisticalMechanics.LatticeGas.Regular l r d) (β ε μ : ℝ) :
  PhyslibStatisticalMechanics.GrandCanonical.meanNumber
        (PhyslibStatisticalMechanics.LatticeGas.energy l r ε)
        PhyslibStatisticalMechanics.LatticeGas.number β μ +
      PhyslibStatisticalMechanics.GrandCanonical.meanNumber
        (PhyslibStatisticalMechanics.LatticeGas.energy l r ε)
        PhyslibStatisticalMechanics.LatticeGas.number β (-(↑d * ε) - μ) =
    ↑(Fintype.card V)
```

Hypotheses:

- `hd : PhyslibStatisticalMechanics.LatticeGas.Regular l r d`

### `PhyslibStatisticalMechanics.LatticeGas.meanNumber_half`

At the symmetry point a regular lattice gas has exactly half filling in
expectation, including when the number of sites is odd.

```lean
theorem PhyslibStatisticalMechanics.LatticeGas.meanNumber_half.{u_1, u_2} {V : Type u_1} {E : Type u_2}
  [Fintype V] [Fintype E] {l r : E → V} {d : ℕ} [DecidableEq V]
  (hd : PhyslibStatisticalMechanics.LatticeGas.Regular l r d) (β ε : ℝ) :
  PhyslibStatisticalMechanics.GrandCanonical.meanNumber
      (PhyslibStatisticalMechanics.LatticeGas.energy l r ε)
      PhyslibStatisticalMechanics.LatticeGas.number β (-(↑d * ε) / 2) =
    ↑(Fintype.card V) / 2
```

Hypotheses:

- `hd : PhyslibStatisticalMechanics.LatticeGas.Regular l r d`

### `PhyslibStatisticalMechanics.LatticeGas.meanNumber_half_iff`

On a nonempty regular lattice at positive inverse temperature, the symmetry
point is the unique chemical potential that gives half filling.

```lean
theorem PhyslibStatisticalMechanics.LatticeGas.meanNumber_half_iff.{u_1, u_2} {V : Type u_1} {E : Type u_2}
  [Fintype V] [Fintype E] {l r : E → V} {d : ℕ} [DecidableEq V] [Nonempty V]
  (hd : PhyslibStatisticalMechanics.LatticeGas.Regular l r d) {β : ℝ} (hβ : 0 < β) (ε μ : ℝ) :
  PhyslibStatisticalMechanics.GrandCanonical.meanNumber
        (PhyslibStatisticalMechanics.LatticeGas.energy l r ε)
        PhyslibStatisticalMechanics.LatticeGas.number β μ =
      ↑(Fintype.card V) / 2 ↔
    μ = -(↑d * ε) / 2
```

Hypotheses:

- `[Nonempty V]`
- `hd : PhyslibStatisticalMechanics.LatticeGas.Regular l r d`
- `hβ : 0 < β`

### `PhyslibStatisticalMechanics.LatticeGas.ring_partitionSum`

On a periodic chain the gas partition sum is therefore known explicitly
at every chemical potential, with the shift included.

```lean
theorem PhyslibStatisticalMechanics.LatticeGas.ring_partitionSum (n : ℕ) (β ε μ : ℝ) :
  PhyslibStatisticalMechanics.partitionSum
      (PhyslibStatisticalMechanics.GrandCanonical.exponent
        (PhyslibStatisticalMechanics.LatticeGas.energy id (⇑(finRotate (n + 1))) ε)
        PhyslibStatisticalMechanics.LatticeGas.number β μ) =
    Real.exp (β * (ε * ↑(n + 1) / 4 + μ * ↑(n + 1) / 2)) *
      (PhyslibStatisticalMechanics.Ising.root β (ε / 4)
            (PhyslibStatisticalMechanics.LatticeGas.field 2 ε μ) true ^
          (n + 1) +
        PhyslibStatisticalMechanics.Ising.root β (ε / 4)
            (PhyslibStatisticalMechanics.LatticeGas.field 2 ε μ) false ^
          (n + 1))
```
