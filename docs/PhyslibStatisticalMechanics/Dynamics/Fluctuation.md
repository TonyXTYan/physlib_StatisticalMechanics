# Entropy production and fluctuation relations on finite spaces

Module `PhyslibStatisticalMechanics.Dynamics.Fluctuation`, source [`PhyslibStatisticalMechanics/Dynamics/Fluctuation.lean`](../../../PhyslibStatisticalMechanics/Dynamics/Fluctuation.lean).

## Overview

Label trajectories by a finite set `S`. Let `p i` be the forward probability of trajectory
`i`, and `q i` the probability of its reverse in the backward experiment. On their common
support, the log likelihood ratio `σ = log (p / q)` is dimensionless entropy production.
The identification with heat and physical entropy requires a model of the reverse process.

The exponential average of `-σ` is one. Its mean production is non-negative and vanishes
exactly when both probability laws agree. With an involution pairing trajectories within
the same experiment, probabilities of opposite values of `σ` obey the detailed fluctuation
relation. We require identical supports, excluding both missing reverse partners and
reverse-only paths. Common null events are allowed.

For one jump of a Markov chain this gives a strict test of irreversibility in a
steady state. With reversible dynamics, the loss of relative entropy to equilibrium
is the mean production in the forward and reverse experiments. For an instantaneous
change of energies in a canonical system, the work obeys Jarzynski's equality and
exceeds the free energy change on average unless every state shifts by the same amount.

### `PhyslibStatisticalMechanics.production`

Entropy production in units of Boltzmann's constant, a log likelihood ratio.
Only its values on the common support have physical significance.

```lean
def PhyslibStatisticalMechanics.production.{u_1} {S : Type u_1} (p q : S → ℝ) (i : S) : ℝ
```

Definition:

```lean
noncomputable def production (p q : S → ℝ) (i : S) : ℝ := log (p i / q i)
```

### `PhyslibStatisticalMechanics.weight_exp_neg_production`

Exponential tilting by minus the entropy production recovers the reverse weight.

```lean
theorem PhyslibStatisticalMechanics.weight_exp_neg_production.{u_1} {S : Type u_1} {p q : S → ℝ}
  (hp : PhyslibStatisticalMechanics.IsProb p) (hq : PhyslibStatisticalMechanics.IsProb q)
  (support : ∀ (i : S), p i = 0 ↔ q i = 0) (i : S) :
  p i * Real.exp (-PhyslibStatisticalMechanics.production p q i) = q i
```

Hypotheses:

- `hp : PhyslibStatisticalMechanics.IsProb p`
- `hq : PhyslibStatisticalMechanics.IsProb q`
- `support : ∀ (i : S), p i = 0 ↔ q i = 0`

### `PhyslibStatisticalMechanics.integral_fluctuation`

The integral fluctuation theorem for forward and reverse path probabilities
with the same support.

```lean
theorem PhyslibStatisticalMechanics.integral_fluctuation.{u_1} {S : Type u_1} {p q : S → ℝ} [Fintype S]
  (hp : PhyslibStatisticalMechanics.IsProb p) (hq : PhyslibStatisticalMechanics.IsProb q)
  (support : ∀ (i : S), p i = 0 ↔ q i = 0) :
  ∑ i, p i * Real.exp (-PhyslibStatisticalMechanics.production p q i) = 1
```

Hypotheses:

- `hp : PhyslibStatisticalMechanics.IsProb p`
- `hq : PhyslibStatisticalMechanics.IsProb q`
- `support : ∀ (i : S), p i = 0 ↔ q i = 0`

### `PhyslibStatisticalMechanics.detailed_fluctuation`

The detailed fluctuation theorem. For an involution `rev` and `q i = p (rev i)`,
the probability of `σ = s` is `exp s` times the probability of `σ = -s`.

```lean
theorem PhyslibStatisticalMechanics.detailed_fluctuation.{u_1} {S : Type u_1} {p : S → ℝ} [Fintype S]
  (hp : PhyslibStatisticalMechanics.IsProb p) (rev : S ≃ S) (hrev : Function.Involutive ⇑rev)
  (support : ∀ (i : S), p i = 0 ↔ p (rev i) = 0) (s : ℝ) :
  (∑ i, if PhyslibStatisticalMechanics.production p (p ∘ ⇑rev) i = s then p i else 0) =
    Real.exp s * ∑ i, if PhyslibStatisticalMechanics.production p (p ∘ ⇑rev) i = -s then p i else 0
```

Hypotheses:

- `hp : PhyslibStatisticalMechanics.IsProb p`
- `hrev : Function.Involutive ⇑rev`
- `support : ∀ (i : S), p i = 0 ↔ p (rev i) = 0`

### `PhyslibStatisticalMechanics.meanProduction`

Mean dimensionless entropy production, the relative entropy of the forward
law with respect to the reversed law when their supports agree.

```lean
def PhyslibStatisticalMechanics.meanProduction.{u_1} {S : Type u_1} [Fintype S] (p q : S → ℝ) : ℝ
```

Definition:

```lean
noncomputable def meanProduction (p q : S → ℝ) : ℝ := ∑ i, p i * production p q i
```

### `PhyslibStatisticalMechanics.meanProduction_nonneg`

The second-law inequality for a pair of finite path laws with common support.

```lean
theorem PhyslibStatisticalMechanics.meanProduction_nonneg.{u_1} {S : Type u_1} {p q : S → ℝ} [Fintype S]
  (hp : PhyslibStatisticalMechanics.IsProb p) (hq : PhyslibStatisticalMechanics.IsProb q)
  (support : ∀ (i : S), p i = 0 ↔ q i = 0) : 0 ≤ PhyslibStatisticalMechanics.meanProduction p q
```

Hypotheses:

- `hp : PhyslibStatisticalMechanics.IsProb p`
- `hq : PhyslibStatisticalMechanics.IsProb q`
- `support : ∀ (i : S), p i = 0 ↔ q i = 0`

### `PhyslibStatisticalMechanics.meanProduction_eq_zero_iff`

The entropy production vanishes on average exactly when the forward path law
is indistinguishable from the reversed law.

```lean
theorem PhyslibStatisticalMechanics.meanProduction_eq_zero_iff.{u_1} {S : Type u_1} {p q : S → ℝ}
  [Fintype S] (hp : PhyslibStatisticalMechanics.IsProb p)
  (hq : PhyslibStatisticalMechanics.IsProb q) (support : ∀ (i : S), p i = 0 ↔ q i = 0) :
  PhyslibStatisticalMechanics.meanProduction p q = 0 ↔ p = q
```

Hypotheses:

- `hp : PhyslibStatisticalMechanics.IsProb p`
- `hq : PhyslibStatisticalMechanics.IsProb q`
- `support : ∀ (i : S), p i = 0 ↔ q i = 0`

### `PhyslibStatisticalMechanics.Transition.jumpLaw`

Joint probability of the initial and final states during one step.

```lean
def PhyslibStatisticalMechanics.Transition.jumpLaw.{u_1} {S : Type u_1}
  (K : PhyslibStatisticalMechanics.Transition S) (p : S → ℝ) (ij : S × S) : ℝ
```

Definition:

```lean
noncomputable def jumpLaw (p : S → ℝ) (ij : S × S) : ℝ :=
  p ij.1 * K.prob ij.1 ij.2
```

### `PhyslibStatisticalMechanics.Transition.reverseLaw`

Probability assigned to the reversed jump by the same dynamics started in `q`.
For a forward law starting in `p`, take `q = K.step p`.

```lean
def PhyslibStatisticalMechanics.Transition.reverseLaw.{u_1} {S : Type u_1}
  (K : PhyslibStatisticalMechanics.Transition S) (q : S → ℝ) : S × S → ℝ
```

Definition:

```lean
noncomputable def reverseLaw (q : S → ℝ) : S × S → ℝ := K.jumpLaw q ∘ Prod.swap
```

### `PhyslibStatisticalMechanics.Transition.isProb_jumpLaw`

A normalised initial law gives a probability law on ordered jumps.

```lean
theorem PhyslibStatisticalMechanics.Transition.isProb_jumpLaw.{u_1} {S : Type u_1} {p : S → ℝ} [Fintype S]
  (K : PhyslibStatisticalMechanics.Transition S) (hp : PhyslibStatisticalMechanics.IsProb p) :
  PhyslibStatisticalMechanics.IsProb (K.jumpLaw p)
```

Hypotheses:

- `hp : PhyslibStatisticalMechanics.IsProb p`

### `PhyslibStatisticalMechanics.Transition.isProb_reverseLaw`

Reversing the order of the jump preserves normalisation.

```lean
theorem PhyslibStatisticalMechanics.Transition.isProb_reverseLaw.{u_1} {S : Type u_1} {q : S → ℝ}
  [Fintype S] (K : PhyslibStatisticalMechanics.Transition S)
  (hq : PhyslibStatisticalMechanics.IsProb q) : PhyslibStatisticalMechanics.IsProb (K.reverseLaw q)
```

Hypotheses:

- `hq : PhyslibStatisticalMechanics.IsProb q`

### `PhyslibStatisticalMechanics.Transition.production_pos_iff_not_detailedBalance`

At a steady state, mean production per step is strictly positive precisely
when detailed balance fails. The forward and reverse jumps must have common support.
Each ordered pair is counted once.

```lean
theorem PhyslibStatisticalMechanics.Transition.production_pos_iff_not_detailedBalance.{u_1} {S : Type u_1}
  {p : S → ℝ} [Fintype S] (K : PhyslibStatisticalMechanics.Transition S)
  (hp : PhyslibStatisticalMechanics.IsProb p) (steady : K.step p = p)
  (support : ∀ (ij : S × S), K.jumpLaw p ij = 0 ↔ K.reverseLaw p ij = 0) :
  0 < PhyslibStatisticalMechanics.meanProduction (K.jumpLaw p) (K.reverseLaw (K.step p)) ↔
    ¬K.DetailedBalance p
```

Hypotheses:

- `hp : PhyslibStatisticalMechanics.IsProb p`
- `steady : K.step p = p`
- `support : ∀ (ij : S × S), K.jumpLaw p ij = 0 ↔ K.reverseLaw p ij = 0`

### `PhyslibStatisticalMechanics.Transition.relativeEntropy_drop`

The loss of relative entropy in a reversible chain equals the mean production
in the one-step experiment, with the reverse initialised in the forward final law.
This identity holds for positive weights. With normalised `p` and `r`, the left side
is the drop in `D(p ∥ r)`. Rescaling `r` changes both relative entropies by the same
additive constant.

```lean
theorem PhyslibStatisticalMechanics.Transition.relativeEntropy_drop.{u_1} {S : Type u_1} {p : S → ℝ}
  [Fintype S] (K : PhyslibStatisticalMechanics.Transition S) {r : S → ℝ} (hr : ∀ (i : S), 0 < r i)
  (balance : K.DetailedBalance r) (hp : ∀ (i : S), 0 < p i) (hq : ∀ (i : S), 0 < K.step p i) :
  PhyslibStatisticalMechanics.meanProduction p r -
      PhyslibStatisticalMechanics.meanProduction (K.step p) r =
    PhyslibStatisticalMechanics.meanProduction (K.jumpLaw p) (K.reverseLaw (K.step p))
```

Hypotheses:

- `hr : ∀ (i : S), 0 < r i`
- `balance : K.DetailedBalance r`
- `hp : ∀ (i : S), 0 < p i`
- `hq : ∀ (i : S), 0 < K.step p i`

### `PhyslibStatisticalMechanics.Transition.step_pos_of_stationary`

A positive stationary law ensures that every state has an incoming transition,
so a step preserves strict positivity of any initial probability distribution.

```lean
theorem PhyslibStatisticalMechanics.Transition.step_pos_of_stationary.{u_1} {S : Type u_1} {p : S → ℝ}
  [Fintype S] (K : PhyslibStatisticalMechanics.Transition S) {r : S → ℝ} (hr : ∀ (i : S), 0 < r i)
  (fixed : K.step r = r) (hp : PhyslibStatisticalMechanics.IsProb p) (hp' : ∀ (i : S), 0 < p i)
  (j : S) : 0 < K.step p j
```

Hypotheses:

- `hr : ∀ (i : S), 0 < r i`
- `fixed : K.step r = r`
- `hp : PhyslibStatisticalMechanics.IsProb p`
- `hp' : ∀ (i : S), 0 < p i`

### `PhyslibStatisticalMechanics.Transition.relativeEntropy_step_le`

A finite H-theorem. Relative entropy to positive reversible weights
does not increase after a step from a strictly positive initial law.
Edges may vanish, since detailed balance gives the same support in both directions.
The weights need not be normalised, since their overall scale cancels.

```lean
theorem PhyslibStatisticalMechanics.Transition.relativeEntropy_step_le.{u_1} {S : Type u_1} {p : S → ℝ}
  [Fintype S] (K : PhyslibStatisticalMechanics.Transition S) {r : S → ℝ} (hr' : ∀ (i : S), 0 < r i)
  (balance : K.DetailedBalance r) (hp : PhyslibStatisticalMechanics.IsProb p)
  (hp' : ∀ (i : S), 0 < p i) :
  PhyslibStatisticalMechanics.meanProduction (K.step p) r ≤
    PhyslibStatisticalMechanics.meanProduction p r
```

Hypotheses:

- `hr' : ∀ (i : S), 0 < r i`
- `balance : K.DetailedBalance r`
- `hp : PhyslibStatisticalMechanics.IsProb p`
- `hp' : ∀ (i : S), 0 < p i`

## A sudden change of energy levels

Use the same finite states before and after the change, at a fixed positive
inverse bath temperature `β`. Let `X = β E₀`, `Y = β E₁`. During the instantaneous
switch the state does not change, so `Y i - X i` is `β` times work done **on** the
system. The initial state is sampled from the canonical law for `X`.

### `PhyslibStatisticalMechanics.jarzynski_quench`

Jarzynski's equality for the sudden switch. The expectation of `exp (-β W)`
is the ratio of final to initial partition sums, i.e. `exp (-β ΔF)`.

```lean
theorem PhyslibStatisticalMechanics.jarzynski_quench.{u_1} {S : Type u_1} [Fintype S] [Nonempty S]
  (X Y : S → ℝ) :
  ∑ i, PhyslibStatisticalMechanics.gibbs X i * Real.exp (-(Y i - X i)) =
    PhyslibStatisticalMechanics.partitionSum Y / PhyslibStatisticalMechanics.partitionSum X
```

Hypotheses:

- `[Nonempty S]`

### `PhyslibStatisticalMechanics.meanProduction_quench`

The mean log likelihood ratio comparing the forward and reverse switches is
`β (⟨W⟩ - ΔF)`. The reverse experiment starts in equilibrium for the final levels.
The switch alone leaves the system's Shannon entropy unchanged. A thermodynamic
interpretation as total entropy production requires further physics, for example
complete relaxation to the bath after the switch.

```lean
theorem PhyslibStatisticalMechanics.meanProduction_quench.{u_1} {S : Type u_1} [Fintype S] [Nonempty S]
  (X Y : S → ℝ) :
  PhyslibStatisticalMechanics.meanProduction (PhyslibStatisticalMechanics.gibbs X)
      (PhyslibStatisticalMechanics.gibbs Y) =
    ∑ i, PhyslibStatisticalMechanics.gibbs X i * (Y i - X i) -
      (Real.log (PhyslibStatisticalMechanics.partitionSum X) -
        Real.log (PhyslibStatisticalMechanics.partitionSum Y))
```

Hypotheses:

- `[Nonempty S]`

### `PhyslibStatisticalMechanics.quench_work_ge`

In units of `k_B T` the mean work put in is at least the change in
Helmholtz free energy.

```lean
theorem PhyslibStatisticalMechanics.quench_work_ge.{u_1} {S : Type u_1} [Fintype S] [Nonempty S]
  (X Y : S → ℝ) :
  Real.log (PhyslibStatisticalMechanics.partitionSum X) -
      Real.log (PhyslibStatisticalMechanics.partitionSum Y) ≤
    ∑ i, PhyslibStatisticalMechanics.gibbs X i * (Y i - X i)
```

Hypotheses:

- `[Nonempty S]`

### `PhyslibStatisticalMechanics.quench_work_gt`

Any two levels undergoing different energy shifts give strictly positive
dissipated work in the sudden switch.

```lean
theorem PhyslibStatisticalMechanics.quench_work_gt.{u_1} {S : Type u_1} [Fintype S] [Nonempty S]
  (X Y : S → ℝ) (different : ∃ i j, Y i - X i ≠ Y j - X j) :
  Real.log (PhyslibStatisticalMechanics.partitionSum X) -
      Real.log (PhyslibStatisticalMechanics.partitionSum Y) <
    ∑ i, PhyslibStatisticalMechanics.gibbs X i * (Y i - X i)
```

Hypotheses:

- `[Nonempty S]`
- `different : ∃ i j, Y i - X i ≠ Y j - X j`
