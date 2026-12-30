# Fluctuations at fixed energy and at fixed temperature

Module `PhyslibStatisticalMechanics.Ensembles.EnergyShell`, source [`PhyslibStatisticalMechanics/Ensembles/EnergyShell.lean`](../../../PhyslibStatisticalMechanics/Ensembles/EnergyShell.lean).

## Overview

For a finite system use reduced energies `X = β E`. Conditional on an exact
energy shell the Boltzmann weight cancels. For example, in a finite ideal
Bose gas at fixed particle number, count each occupation vector once.
Choose the ground level occupation as observable to compare fluctuations.

A canonical variance contains fluctuations within shells and fluctuations
of the shell means. The former enter as a weighted average. An individual
shell need not have smaller variance than the full system.

## Key results

* `conditional_mean` gives the uniform counting rule on a nonempty shell.
* `variance_mixture` separates the two contributions for any finite mixture.

### `PhyslibStatisticalMechanics.EnergyShell.conditional_mean`

Any nonempty set of states of equal reduced energy carries the uniform
conditional law. The observable can itself be a square or an indicator.

```lean
theorem PhyslibStatisticalMechanics.EnergyShell.conditional_mean.{u_1} {S : Type u_1} [Fintype S]
  (X A : S → ℝ) (shell : Finset S) (hne : shell.Nonempty) (x : ℝ) (hx : ∀ s ∈ shell, X s = x) :
  (∑ s ∈ shell, PhyslibStatisticalMechanics.gibbs X s * A s) /
      ∑ s ∈ shell, PhyslibStatisticalMechanics.gibbs X s =
    (∑ s ∈ shell, A s) / ↑shell.card
```

Hypotheses:

- `hne : shell.Nonempty`
- `hx : ∀ s ∈ shell, X s = x`

### `PhyslibStatisticalMechanics.EnergyShell.mean_mixture`

Average the conditional means with the probabilities of their shells.

```lean
theorem PhyslibStatisticalMechanics.EnergyShell.mean_mixture.{u_1, u_2} {S : Type u_1} {R : Type u_2}
  [Fintype S] [Fintype R] {p : S → ℝ} {w : R → ℝ} {q : R → S → ℝ}
  (hmix : ∀ (s : S), ∑ r, w r * q r s = p s) (A : S → ℝ) :
  PhyslibStatisticalMechanics.FiniteGibbs.mean p A =
    PhyslibStatisticalMechanics.FiniteGibbs.mean w fun r =>
      PhyslibStatisticalMechanics.FiniteGibbs.mean (q r) A
```

Hypotheses:

- `hmix : ∀ (s : S), ∑ r, w r * q r s = p s`

### `PhyslibStatisticalMechanics.EnergyShell.variance_mixture`

Law of total variance. The identity is algebraic. For a probability
mixture, `w` gives the shell probabilities and each `q r` the law on that shell.

```lean
theorem PhyslibStatisticalMechanics.EnergyShell.variance_mixture.{u_1, u_2} {S : Type u_1} {R : Type u_2}
  [Fintype S] [Fintype R] {p : S → ℝ} {w : R → ℝ} {q : R → S → ℝ}
  (hmix : ∀ (s : S), ∑ r, w r * q r s = p s) (A : S → ℝ) :
  PhyslibStatisticalMechanics.FiniteGibbs.variance p A =
    (PhyslibStatisticalMechanics.FiniteGibbs.mean w fun r =>
        PhyslibStatisticalMechanics.FiniteGibbs.variance (q r) A) +
      PhyslibStatisticalMechanics.FiniteGibbs.variance w fun r =>
        PhyslibStatisticalMechanics.FiniteGibbs.mean (q r) A
```

Hypotheses:

- `hmix : ∀ (s : S), ∑ r, w r * q r s = p s`

### `PhyslibStatisticalMechanics.EnergyShell.within_le_total`

Only the average within-shell variance is guaranteed to be no larger.

```lean
theorem PhyslibStatisticalMechanics.EnergyShell.within_le_total.{u_1, u_2} {S : Type u_1} {R : Type u_2}
  [Fintype S] [Fintype R] {p : S → ℝ} {w : R → ℝ} {q : R → S → ℝ}
  (hw : PhyslibStatisticalMechanics.IsProb w) (hmix : ∀ (s : S), ∑ r, w r * q r s = p s)
  (A : S → ℝ) :
  (PhyslibStatisticalMechanics.FiniteGibbs.mean w fun r =>
      PhyslibStatisticalMechanics.FiniteGibbs.variance (q r) A) ≤
    PhyslibStatisticalMechanics.FiniteGibbs.variance p A
```

Hypotheses:

- `hw : PhyslibStatisticalMechanics.IsProb w`
- `hmix : ∀ (s : S), ∑ r, w r * q r s = p s`
