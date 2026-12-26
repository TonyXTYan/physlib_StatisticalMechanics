# Exchanging particles with a reservoir

Module `PhyslibStatisticalMechanics.Ensembles.GrandCanonical`, source [`PhyslibStatisticalMechanics/Ensembles/GrandCanonical.lean`](../../../PhyslibStatisticalMechanics/Ensembles/GrandCanonical.lean).

A state `s` has energy `E s` and particle count `N s`. The inverse temperature
is `β = 1/(k_B T)`, the chemical potential is `μ`, and the entropy in this file
is dimensionless. The partition sum `Ξ` uses all the states, including the
distinct states with the same particle count.

At positive inverse temperature and finite `Ξ`, the grand potential `-log Ξ / β`
bounds `⟨E⟩ - μ ⟨N⟩ - S/β` from below for distributions with both means finite.
Only the Gibbs distribution can reach it. Attainment by this distribution
requires finite means for it too. These statements allow infinitely many states.

In the finite case, differentiating the potential in `μ` gives minus the mean
particle count. Its susceptibility is `β Var(N)`. If particle numbers differ
between two states then increasing `μ` strictly increases the mean count.

### `PhyslibStatisticalMechanics.GrandCanonical.exponent`

The reduced energy `β(E - μN)`.

```lean
def PhyslibStatisticalMechanics.GrandCanonical.exponent.{u_1} {S : Type u_1} (E : S → ℝ) (N : S → ℕ)
  (β μ : ℝ) (s : S) : ℝ
```

Definition:

```lean
def exponent (E : S → ℝ) (N : S → ℕ) (β μ : ℝ) (s : S) : ℝ :=
  β * (E s - μ * N s)
```

### `PhyslibStatisticalMechanics.GrandCanonical.probability`

Grand canonical weights with the same chemical potential for all states.

```lean
def PhyslibStatisticalMechanics.GrandCanonical.probability.{u_1} {S : Type u_1} (E : S → ℝ) (N : S → ℕ)
  (β μ : ℝ) : S → ℝ
```

Definition:

```lean
def probability (E : S → ℝ) (N : S → ℕ) (β μ : ℝ) : S → ℝ :=
  gibbs (exponent E N β μ)
```

### `PhyslibStatisticalMechanics.GrandCanonical.potential`

The grand potential `Ω = -log Ξ / β`.

```lean
def PhyslibStatisticalMechanics.GrandCanonical.potential.{u_1} {S : Type u_1} (E : S → ℝ) (N : S → ℕ)
  (β μ : ℝ) : ℝ
```

Definition:

```lean
def potential (E : S → ℝ) (N : S → ℕ) (β μ : ℝ) : ℝ :=
  -log (partitionSum (exponent E N β μ)) / β
```

### `PhyslibStatisticalMechanics.GrandCanonical.trialPotential`

The grand potential functional for trial weights `q`.

```lean
def PhyslibStatisticalMechanics.GrandCanonical.trialPotential.{u_1} {S : Type u_1} (E : S → ℝ)
  (N : S → ℕ) (β μ : ℝ) (q : S → ℝ) : ℝ
```

Definition:

```lean
def trialPotential (E : S → ℝ) (N : S → ℕ) (β μ : ℝ) (q : S → ℝ) : ℝ :=
  (∑' s, q s * E s) - μ * (∑' s, q s * (N s : ℝ)) - entropy q / β
```

### `PhyslibStatisticalMechanics.GrandCanonical.isProb_probability`

Normalisation requires a finite grand partition sum.

```lean
theorem PhyslibStatisticalMechanics.GrandCanonical.isProb_probability.{u_1} {S : Type u_1} {E : S → ℝ}
  {N : S → ℕ} {β μ : ℝ} [Nonempty S]
  (hZ :
    Summable fun s => Real.exp (-PhyslibStatisticalMechanics.GrandCanonical.exponent E N β μ s)) :
  PhyslibStatisticalMechanics.IsProb
    (PhyslibStatisticalMechanics.GrandCanonical.probability E N β μ)
```

Hypotheses:

- `[Nonempty S]`
- `hZ : Summable fun s => Real.exp (-PhyslibStatisticalMechanics.GrandCanonical.exponent E N β μ s)`

### `PhyslibStatisticalMechanics.GrandCanonical.potential_le_trialPotential`

**Grand potential variational bound.** The trial distribution need not have the
same mean energy or particle number as the equilibrium distribution.

```lean
theorem PhyslibStatisticalMechanics.GrandCanonical.potential_le_trialPotential.{u_1} {S : Type u_1}
  {E : S → ℝ} {N : S → ℕ} {β μ : ℝ} {q : S → ℝ} [Nonempty S] (hβ : 0 < β)
  (hZ : Summable fun s => Real.exp (-PhyslibStatisticalMechanics.GrandCanonical.exponent E N β μ s))
  (hq : PhyslibStatisticalMechanics.IsProb q) (hE : Summable fun s => q s * E s)
  (hN : Summable fun s => q s * ↑(N s)) :
  PhyslibStatisticalMechanics.GrandCanonical.potential E N β μ ≤
    PhyslibStatisticalMechanics.GrandCanonical.trialPotential E N β μ q
```

Hypotheses:

- `[Nonempty S]`
- `hβ : 0 < β`
- `hZ : Summable fun s => Real.exp (-PhyslibStatisticalMechanics.GrandCanonical.exponent E N β μ s)`
- `hq : PhyslibStatisticalMechanics.IsProb q`
- `hE : Summable fun s => q s * E s`
- `hN : Summable fun s => q s * ↑(N s)`

### `PhyslibStatisticalMechanics.GrandCanonical.trialPotential_eq_iff`

**Equality and uniqueness.** Among distributions with finite mean energy and
particle number, attaining the grand potential is equivalent to being grand canonical.

```lean
theorem PhyslibStatisticalMechanics.GrandCanonical.trialPotential_eq_iff.{u_1} {S : Type u_1} {E : S → ℝ}
  {N : S → ℕ} {β μ : ℝ} {q : S → ℝ} [Nonempty S] (hβ : 0 < β)
  (hZ : Summable fun s => Real.exp (-PhyslibStatisticalMechanics.GrandCanonical.exponent E N β μ s))
  (hq : PhyslibStatisticalMechanics.IsProb q) (hE : Summable fun s => q s * E s)
  (hN : Summable fun s => q s * ↑(N s)) :
  PhyslibStatisticalMechanics.GrandCanonical.trialPotential E N β μ q =
      PhyslibStatisticalMechanics.GrandCanonical.potential E N β μ ↔
    q = PhyslibStatisticalMechanics.GrandCanonical.probability E N β μ
```

Hypotheses:

- `[Nonempty S]`
- `hβ : 0 < β`
- `hZ : Summable fun s => Real.exp (-PhyslibStatisticalMechanics.GrandCanonical.exponent E N β μ s)`
- `hq : PhyslibStatisticalMechanics.IsProb q`
- `hE : Summable fun s => q s * E s`
- `hN : Summable fun s => q s * ↑(N s)`

### `PhyslibStatisticalMechanics.GrandCanonical.trialPotential_probability`

The equilibrium distribution attains the bound whenever its two means are finite.

```lean
theorem PhyslibStatisticalMechanics.GrandCanonical.trialPotential_probability.{u_1} {S : Type u_1}
  {E : S → ℝ} {N : S → ℕ} {β μ : ℝ} [Nonempty S] (hβ : 0 < β)
  (hZ : Summable fun s => Real.exp (-PhyslibStatisticalMechanics.GrandCanonical.exponent E N β μ s))
  (hE : Summable fun s => PhyslibStatisticalMechanics.GrandCanonical.probability E N β μ s * E s)
  (hN :
    Summable fun s => PhyslibStatisticalMechanics.GrandCanonical.probability E N β μ s * ↑(N s)) :
  PhyslibStatisticalMechanics.GrandCanonical.trialPotential E N β μ
      (PhyslibStatisticalMechanics.GrandCanonical.probability E N β μ) =
    PhyslibStatisticalMechanics.GrandCanonical.potential E N β μ
```

Hypotheses:

- `[Nonempty S]`
- `hβ : 0 < β`
- `hZ : Summable fun s => Real.exp (-PhyslibStatisticalMechanics.GrandCanonical.exponent E N β μ s)`
- `hE : Summable fun s => PhyslibStatisticalMechanics.GrandCanonical.probability E N β μ s * E s`
- `hN : Summable fun s => PhyslibStatisticalMechanics.GrandCanonical.probability E N β μ s * ↑(N s)`

### `PhyslibStatisticalMechanics.GrandCanonical.meanNumber`

The equilibrium mean number of particles on a finite state space.

```lean
def PhyslibStatisticalMechanics.GrandCanonical.meanNumber.{u_1} {S : Type u_1} [Fintype S] (E : S → ℝ)
  (N : S → ℕ) (β μ : ℝ) : ℝ
```

Definition:

```lean
def meanNumber (E : S → ℝ) (N : S → ℕ) (β μ : ℝ) : ℝ :=
  mean (probability E N β μ) (fun s => N s)
```

### `PhyslibStatisticalMechanics.GrandCanonical.hasDerivAt_potential`

At fixed inverse temperature `∂Ω/∂μ = -⟨N⟩`.

```lean
theorem PhyslibStatisticalMechanics.GrandCanonical.hasDerivAt_potential.{u_1} {S : Type u_1} {β : ℝ}
  [Nonempty S] [Fintype S] (E : S → ℝ) (N : S → ℕ) (hβ : 0 < β) (μ : ℝ) :
  HasDerivAt (PhyslibStatisticalMechanics.GrandCanonical.potential E N β)
    (-PhyslibStatisticalMechanics.GrandCanonical.meanNumber E N β μ) μ
```

Hypotheses:

- `[Nonempty S]`
- `hβ : 0 < β`

### `PhyslibStatisticalMechanics.GrandCanonical.hasDerivAt_mean_observable`

Chemical response of any observable that does not itself depend on `μ`.

```lean
theorem PhyslibStatisticalMechanics.GrandCanonical.hasDerivAt_mean_observable.{u_1} {S : Type u_1}
  [Nonempty S] [Fintype S] (E : S → ℝ) (N : S → ℕ) (β μ : ℝ) (A : S → ℝ) :
  HasDerivAt
    (fun m =>
      PhyslibStatisticalMechanics.FiniteGibbs.mean
        (PhyslibStatisticalMechanics.GrandCanonical.probability E N β m) A)
    (β *
      PhyslibStatisticalMechanics.FiniteGibbs.covariance
        (PhyslibStatisticalMechanics.GrandCanonical.probability E N β μ) A fun s => ↑(N s))
    μ
```

Hypotheses:

- `[Nonempty S]`

### `PhyslibStatisticalMechanics.GrandCanonical.hasDerivAt_meanNumber`

**Particle number fluctuations.** At fixed `β`, `∂⟨N⟩/∂μ = β Var(N)`.

```lean
theorem PhyslibStatisticalMechanics.GrandCanonical.hasDerivAt_meanNumber.{u_1} {S : Type u_1} [Nonempty S]
  [Fintype S] (E : S → ℝ) (N : S → ℕ) (β μ : ℝ) :
  HasDerivAt (PhyslibStatisticalMechanics.GrandCanonical.meanNumber E N β)
    (β *
      PhyslibStatisticalMechanics.FiniteGibbs.variance
        (PhyslibStatisticalMechanics.GrandCanonical.probability E N β μ) fun s => ↑(N s))
    μ
```

Hypotheses:

- `[Nonempty S]`

### `PhyslibStatisticalMechanics.GrandCanonical.monotone_meanNumber`

Increasing the chemical potential cannot decrease the mean count at positive temperature.

```lean
theorem PhyslibStatisticalMechanics.GrandCanonical.monotone_meanNumber.{u_1} {S : Type u_1} {β : ℝ}
  [Nonempty S] [Fintype S] (E : S → ℝ) (N : S → ℕ) (hβ : 0 < β) :
  Monotone (PhyslibStatisticalMechanics.GrandCanonical.meanNumber E N β)
```

Hypotheses:

- `[Nonempty S]`
- `hβ : 0 < β`

### `PhyslibStatisticalMechanics.GrandCanonical.strictMono_meanNumber`

If the count can change and temperature is positive, the mean count determines
the chemical potential uniquely whenever it is attained.

```lean
theorem PhyslibStatisticalMechanics.GrandCanonical.strictMono_meanNumber.{u_1} {S : Type u_1} {N : S → ℕ}
  {β : ℝ} [Nonempty S] [Fintype S] (E : S → ℝ) (hN : ∃ i j, N i ≠ N j) (hβ : 0 < β) :
  StrictMono (PhyslibStatisticalMechanics.GrandCanonical.meanNumber E N β)
```

Hypotheses:

- `[Nonempty S]`
- `hN : ∃ i j, N i ≠ N j`
- `hβ : 0 < β`
