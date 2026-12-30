# How much work can a record buy?

Module `PhyslibStatisticalMechanics.Ensembles.Feedback`, source [`PhyslibStatisticalMechanics/Ensembles/Feedback.lean`](../../../PhyslibStatisticalMechanics/Ensembles/Feedback.lean).

## Overview

A finite system starts with Gibbs weights for the reduced energies `X = β E`.
A measurement leaves the state alone. Conditional on the complete record `r`,
the initial law is `q r` and the controller permutes the states. Even several
successive permutations amount to one permutation on each complete branch.

Work is positive out, in units of k_B T. The record's information in nats
bounds the mean work. The difference is the average excess free energy of
the final conditional laws. Copying a reading adds no information, even if
the controller waits for that copy before extracting work.

## Key results

* `work_le_information` applies Gibbs' inequality to each final conditional law.
* `information_chain` splits a two-part record into first and conditional gains.
* `no_gain` handles a reading that leaves the posterior unchanged.

No heat bath acts during the protocol. Erasing the record and the energy cost
of a physical measurement are outside the model.

### `PhyslibStatisticalMechanics.Feedback.information`

Entropy lost on learning a record with probabilities `w` and posteriors `q`.

```lean
def PhyslibStatisticalMechanics.Feedback.information.{u_1, u_2} {S : Type u_1} {R : Type u_2}
  [Fintype R] (p : S → ℝ) (w : R → ℝ) (q : R → S → ℝ) : ℝ
```

Definition:

```lean
def information (p : S → ℝ) (w : R → ℝ) (q : R → S → ℝ) : ℝ :=
  entropy p - mean w (fun r => entropy (q r))
```

### `PhyslibStatisticalMechanics.Feedback.no_gain`

A redundant observation, including a copy conditional on the original, adds zero.

```lean
theorem PhyslibStatisticalMechanics.Feedback.no_gain.{u_1, u_2} {S : Type u_1} {R : Type u_2} [Fintype R]
  (p : S → ℝ) {w : R → ℝ} (hw : PhyslibStatisticalMechanics.IsProb w) :
  (PhyslibStatisticalMechanics.Feedback.information p w fun x => p) = 0
```

Hypotheses:

- `hw : PhyslibStatisticalMechanics.IsProb w`

### `PhyslibStatisticalMechanics.Feedback.information_chain`

Chain rule. The first posterior entropy cancels between the two gains.
The weights of the second observation are conditional on the first.

```lean
theorem PhyslibStatisticalMechanics.Feedback.information_chain.{u_1, u_2, u_3} {S : Type u_1} {R : Type u_2}
  {T : Type u_3} [Fintype R] [Fintype T] (p : S → ℝ) (w : R → ℝ) (q : R → S → ℝ) (v : R → T → ℝ)
  (u : R → T → S → ℝ) :
  (PhyslibStatisticalMechanics.Feedback.information p (fun a => w a.1 * v a.1 a.2) fun a =>
      u a.1 a.2) =
    PhyslibStatisticalMechanics.Feedback.information p w q +
      PhyslibStatisticalMechanics.FiniteGibbs.mean w fun r =>
        PhyslibStatisticalMechanics.Feedback.information (q r) (v r) (u r)
```

### `PhyslibStatisticalMechanics.Feedback.excess`

Excess over Gibbs free energy in thermal units.

```lean
def PhyslibStatisticalMechanics.Feedback.excess.{u_1} {S : Type u_1} [Fintype S] (X p : S → ℝ) : ℝ
```

Definition:

```lean
def excess (X p : S → ℝ) : ℝ := mean p X + log (partitionSum X) - entropy p
```

### `PhyslibStatisticalMechanics.Feedback.entropy_perm`

`σ` maps a final state back to its initial state.

```lean
theorem PhyslibStatisticalMechanics.Feedback.entropy_perm.{u_1} {S : Type u_1} [Fintype S] (p : S → ℝ)
  (σ : Equiv.Perm S) :
  PhyslibStatisticalMechanics.entropy (p ∘ ⇑σ) = PhyslibStatisticalMechanics.entropy p
```

### `PhyslibStatisticalMechanics.Feedback.work`

Average final energy subtracted from average starting energy.

```lean
def PhyslibStatisticalMechanics.Feedback.work.{u_1, u_2} {S : Type u_1} {R : Type u_2} [Fintype R]
  [Fintype S] (X : S → ℝ) (w : R → ℝ) (q : R → S → ℝ) (σ : R → Equiv.Perm S) : ℝ
```

Definition:

```lean
def work (X : S → ℝ) (w : R → ℝ) (q : R → S → ℝ) (σ : R → Equiv.Perm S) : ℝ :=
  mean (gibbs X) X - mean w (fun r => mean (q r ∘ σ r) X)
```

### `PhyslibStatisticalMechanics.Feedback.balance`

Exact work balance, written with the excess on each branch.
Its algebra needs only normalised record weights.

```lean
theorem PhyslibStatisticalMechanics.Feedback.balance.{u_1, u_2} {S : Type u_1} {R : Type u_2} [Fintype R]
  [Fintype S] [Nonempty S] (X : S → ℝ) {w : R → ℝ} (hw : PhyslibStatisticalMechanics.IsProb w)
  (q : R → S → ℝ) (σ : R → Equiv.Perm S) :
  (PhyslibStatisticalMechanics.Feedback.work X w q σ +
      PhyslibStatisticalMechanics.FiniteGibbs.mean w fun r =>
        PhyslibStatisticalMechanics.Feedback.excess X (q r ∘ ⇑(σ r))) =
    PhyslibStatisticalMechanics.Feedback.information (PhyslibStatisticalMechanics.gibbs X) w q
```

Hypotheses:

- `[Nonempty S]`
- `hw : PhyslibStatisticalMechanics.IsProb w`

### `PhyslibStatisticalMechanics.Feedback.work_le_information`

For a nondisturbing measurement the mixture of posteriors recovers the starting law.
It is enough to supply a single complete record, with any correlations between readings.

```lean
theorem PhyslibStatisticalMechanics.Feedback.work_le_information.{u_1, u_2} {S : Type u_1} {R : Type u_2}
  [Fintype R] [Fintype S] [Nonempty S] (X : S → ℝ) {w : R → ℝ}
  (hw : PhyslibStatisticalMechanics.IsProb w) {q : R → S → ℝ}
  (hq : ∀ (r : R), PhyslibStatisticalMechanics.IsProb (q r))
  (hprior : ∀ (s : S), ∑ r, w r * q r s = PhyslibStatisticalMechanics.gibbs X s)
  (σ : R → Equiv.Perm S) :
  (PhyslibStatisticalMechanics.FiniteGibbs.mean w fun r =>
      PhyslibStatisticalMechanics.FiniteGibbs.mean (q r) X -
        PhyslibStatisticalMechanics.FiniteGibbs.mean (q r ∘ ⇑(σ r)) X) ≤
    PhyslibStatisticalMechanics.Feedback.information (PhyslibStatisticalMechanics.gibbs X) w q
```

Hypotheses:

- `[Nonempty S]`
- `hw : PhyslibStatisticalMechanics.IsProb w`
- `hq : ∀ (r : R), PhyslibStatisticalMechanics.IsProb (q r)`
- `hprior : ∀ (s : S), ∑ r, w r * q r s = PhyslibStatisticalMechanics.gibbs X s`
