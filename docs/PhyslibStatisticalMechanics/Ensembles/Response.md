# Equilibrium fluctuations and response to a field

Module `PhyslibStatisticalMechanics.Ensembles.Response`, source [`PhyslibStatisticalMechanics/Ensembles/Response.lean`](../../../PhyslibStatisticalMechanics/Ensembles/Response.lean).

For a finite set of states, let the reduced energy of state `s` at field `t` be `X t s`.
If its field derivative at the point of interest is `-B s`, then the derivative
of the log partition sum is the Gibbs mean of `B`. The derivative of the mean of
any fixed observable `A` is its covariance with `B`. This is a static response
between equilibrium distributions. The observable and set of states are held fixed.

For a linear coupling the second derivative of the log partition sum is the
variance of the coupled observable. It is strictly positive whenever two states
give different values, even if some energies are degenerate.

For the energy itself the covariance identity makes its mean strictly decreasing
in inverse temperature for any nonconstant spectrum. An entropy bound and the
intermediate value theorem then give the exact range at positive inverse temperature.
For a related result with unrestricted real inverse temperatures see Yuktha Vemula
and Cassandra Yang, [BoltzmannEntropy, MaxEntConverse](https://github.com/cmu-21-321/project-boltzmann-distribution/blob/main/BoltzmannEntropy/MaxEntConverse.lean).
Here the bound by `log |S|` avoids a limit of the Gibbs probabilities.

### `PhyslibStatisticalMechanics.FiniteGibbs.mean`

The mean of `A` under weights `q`.

```lean
def PhyslibStatisticalMechanics.FiniteGibbs.mean.{u_1} {S : Type u_1} [Fintype S] (q A : S → ℝ) : ℝ
```

Definition:

```lean
def mean (q A : S → ℝ) : ℝ := ∑ s, q s * A s
```

### `PhyslibStatisticalMechanics.FiniteGibbs.covariance`

Covariance of two observables for a normalised distribution.

```lean
def PhyslibStatisticalMechanics.FiniteGibbs.covariance.{u_1} {S : Type u_1} [Fintype S]
  (q A B : S → ℝ) : ℝ
```

Definition:

```lean
def covariance (q A B : S → ℝ) : ℝ :=
  mean q (fun s => A s * B s) - mean q A * mean q B
```

### `PhyslibStatisticalMechanics.FiniteGibbs.variance`

Variance of an observable for a normalised distribution.

```lean
def PhyslibStatisticalMechanics.FiniteGibbs.variance.{u_1} {S : Type u_1} [Fintype S] (q A : S → ℝ) : ℝ
```

Definition:

```lean
def variance (q A : S → ℝ) : ℝ := covariance q A A
```

### `PhyslibStatisticalMechanics.FiniteGibbs.covariance_comm`

Static cross responses are reciprocal for fields coupled linearly to `A` and `B`.

```lean
theorem PhyslibStatisticalMechanics.FiniteGibbs.covariance_comm.{u_1} {S : Type u_1} [Fintype S]
  (q A B : S → ℝ) :
  PhyslibStatisticalMechanics.FiniteGibbs.covariance q A B =
    PhyslibStatisticalMechanics.FiniteGibbs.covariance q B A
```

### `PhyslibStatisticalMechanics.FiniteGibbs.covariance_mul`

Scaling the coupled observable scales the covariance by the same factor.

```lean
theorem PhyslibStatisticalMechanics.FiniteGibbs.covariance_mul.{u_1} {S : Type u_1} [Fintype S]
  (q A B : S → ℝ) (c : ℝ) :
  (PhyslibStatisticalMechanics.FiniteGibbs.covariance q A fun s => c * B s) =
    c * PhyslibStatisticalMechanics.FiniteGibbs.covariance q A B
```

### `PhyslibStatisticalMechanics.FiniteGibbs.variance_eq_sum`

The mean square fluctuation agrees with the difference of moments.

```lean
theorem PhyslibStatisticalMechanics.FiniteGibbs.variance_eq_sum.{u_1} {S : Type u_1} [Fintype S] {q : S → ℝ}
  (hq : PhyslibStatisticalMechanics.IsProb q) (A : S → ℝ) :
  PhyslibStatisticalMechanics.FiniteGibbs.variance q A =
    ∑ s, q s * (A s - PhyslibStatisticalMechanics.FiniteGibbs.mean q A) ^ 2
```

Hypotheses:

- `hq : PhyslibStatisticalMechanics.IsProb q`

### `PhyslibStatisticalMechanics.FiniteGibbs.variance_nonneg`

Variances are nonnegative, including for a constant observable.

```lean
theorem PhyslibStatisticalMechanics.FiniteGibbs.variance_nonneg.{u_1} {S : Type u_1} [Fintype S] {q : S → ℝ}
  (hq : PhyslibStatisticalMechanics.IsProb q) (A : S → ℝ) :
  0 ≤ PhyslibStatisticalMechanics.FiniteGibbs.variance q A
```

Hypotheses:

- `hq : PhyslibStatisticalMechanics.IsProb q`

### `PhyslibStatisticalMechanics.FiniteGibbs.variance_pos`

Every finite Gibbs weight is strictly positive. Thus any two distinct values suffice
for a strictly positive variance.

```lean
theorem PhyslibStatisticalMechanics.FiniteGibbs.variance_pos.{u_1} {S : Type u_1} [Fintype S] [Nonempty S]
  (X A : S → ℝ) (h : ∃ i j, A i ≠ A j) :
  0 < PhyslibStatisticalMechanics.FiniteGibbs.variance (PhyslibStatisticalMechanics.gibbs X) A
```

Hypotheses:

- `[Nonempty S]`
- `h : ∃ i j, A i ≠ A j`

### `PhyslibStatisticalMechanics.FiniteGibbs.hasDerivAt_partitionSum`

If `∂X/∂t = -B`, then `∂Z/∂t = Z ⟨B⟩`.

```lean
theorem PhyslibStatisticalMechanics.FiniteGibbs.hasDerivAt_partitionSum.{u_1} {S : Type u_1} [Fintype S]
  [Nonempty S] {X : ℝ → S → ℝ} {B : S → ℝ} {t : ℝ}
  (hX : ∀ (s : S), HasDerivAt (fun u => X u s) (-B s) t) :
  HasDerivAt (fun u => PhyslibStatisticalMechanics.partitionSum (X u))
    (PhyslibStatisticalMechanics.partitionSum (X t) *
      PhyslibStatisticalMechanics.FiniteGibbs.mean (PhyslibStatisticalMechanics.gibbs (X t)) B)
    t
```

Hypotheses:

- `[Nonempty S]`
- `hX : ∀ (s : S), HasDerivAt (fun u => X u s) (-B s) t`

### `PhyslibStatisticalMechanics.FiniteGibbs.hasDerivAt_log_partitionSum`

The first derivative of `log Z` gives the mean coupled observable.

```lean
theorem PhyslibStatisticalMechanics.FiniteGibbs.hasDerivAt_log_partitionSum.{u_1} {S : Type u_1} [Fintype S]
  [Nonempty S] {X : ℝ → S → ℝ} {B : S → ℝ} {t : ℝ}
  (hX : ∀ (s : S), HasDerivAt (fun u => X u s) (-B s) t) :
  HasDerivAt (fun u => Real.log (PhyslibStatisticalMechanics.partitionSum (X u)))
    (PhyslibStatisticalMechanics.FiniteGibbs.mean (PhyslibStatisticalMechanics.gibbs (X t)) B) t
```

Hypotheses:

- `[Nonempty S]`
- `hX : ∀ (s : S), HasDerivAt (fun u => X u s) (-B s) t`

### `PhyslibStatisticalMechanics.FiniteGibbs.hasDerivAt_gibbs`

A state's probability changes in proportion to its deviation from the mean of `B`.

```lean
theorem PhyslibStatisticalMechanics.FiniteGibbs.hasDerivAt_gibbs.{u_1} {S : Type u_1} [Fintype S]
  [Nonempty S] {X : ℝ → S → ℝ} {B : S → ℝ} {t : ℝ}
  (hX : ∀ (s : S), HasDerivAt (fun u => X u s) (-B s) t) (s : S) :
  HasDerivAt (fun u => PhyslibStatisticalMechanics.gibbs (X u) s)
    (PhyslibStatisticalMechanics.gibbs (X t) s *
      (B s -
        PhyslibStatisticalMechanics.FiniteGibbs.mean (PhyslibStatisticalMechanics.gibbs (X t)) B))
    t
```

Hypotheses:

- `[Nonempty S]`
- `hX : ∀ (s : S), HasDerivAt (fun u => X u s) (-B s) t`

### `PhyslibStatisticalMechanics.FiniteGibbs.hasDerivAt_mean`

**Equilibrium response.** For a field-independent observable `A`,
`∂⟨A⟩/∂t = Cov(A,B)` where `B = -∂X/∂t`.

```lean
theorem PhyslibStatisticalMechanics.FiniteGibbs.hasDerivAt_mean.{u_1} {S : Type u_1} [Fintype S]
  [Nonempty S] {X : ℝ → S → ℝ} {B : S → ℝ} {t : ℝ}
  (hX : ∀ (s : S), HasDerivAt (fun u => X u s) (-B s) t) (A : S → ℝ) :
  HasDerivAt
    (fun u =>
      PhyslibStatisticalMechanics.FiniteGibbs.mean (PhyslibStatisticalMechanics.gibbs (X u)) A)
    (PhyslibStatisticalMechanics.FiniteGibbs.covariance (PhyslibStatisticalMechanics.gibbs (X t)) A
      B)
    t
```

Hypotheses:

- `[Nonempty S]`
- `hX : ∀ (s : S), HasDerivAt (fun u => X u s) (-B s) t`

### `PhyslibStatisticalMechanics.FiniteGibbs.hasDerivAt_deriv_log_partitionSum`

A field with fixed coupling has `∂² log Z / ∂t² = Var(B)`.

```lean
theorem PhyslibStatisticalMechanics.FiniteGibbs.hasDerivAt_deriv_log_partitionSum.{u_1} {S : Type u_1}
  [Fintype S] [Nonempty S] {X : ℝ → S → ℝ} {B : S → ℝ}
  (hX : ∀ (t : ℝ) (s : S), HasDerivAt (fun u => X u s) (-B s) t) (t : ℝ) :
  HasDerivAt (deriv fun u => Real.log (PhyslibStatisticalMechanics.partitionSum (X u)))
    (PhyslibStatisticalMechanics.FiniteGibbs.variance (PhyslibStatisticalMechanics.gibbs (X t)) B) t
```

Hypotheses:

- `[Nonempty S]`
- `hX : ∀ (t : ℝ) (s : S), HasDerivAt (fun u => X u s) (-B s) t`

### `PhyslibStatisticalMechanics.FiniteGibbs.meanEnergy`

Mean energy of a finite Gibbs law at real inverse temperature `β`.

```lean
def PhyslibStatisticalMechanics.FiniteGibbs.meanEnergy.{u_1} {S : Type u_1} [Fintype S] (E : S → ℝ)
  (β : ℝ) : ℝ
```

Definition:

```lean
def meanEnergy (E : S → ℝ) (β : ℝ) : ℝ := mean (gibbs (fun s => β * E s)) E
```

### `PhyslibStatisticalMechanics.FiniteGibbs.hasDerivAt_meanEnergy`

The canonical specialisation of the covariance rule on the entire real line.

```lean
theorem PhyslibStatisticalMechanics.FiniteGibbs.hasDerivAt_meanEnergy.{u_1} {S : Type u_1} [Fintype S]
  [Nonempty S] (E : S → ℝ) (β : ℝ) :
  HasDerivAt (PhyslibStatisticalMechanics.FiniteGibbs.meanEnergy E)
    (-PhyslibStatisticalMechanics.FiniteGibbs.variance
        (PhyslibStatisticalMechanics.gibbs fun s => β * E s) E)
    β
```

Hypotheses:

- `[Nonempty S]`

### `PhyslibStatisticalMechanics.FiniteGibbs.strictAnti_meanEnergy`

A nonconstant finite spectrum makes the Gibbs mean energy strictly decreasing in `β`.

```lean
theorem PhyslibStatisticalMechanics.FiniteGibbs.strictAnti_meanEnergy.{u_1} {S : Type u_1} [Fintype S]
  [Nonempty S] (E : S → ℝ) (hne : ∃ i j, E i ≠ E j) :
  StrictAnti (PhyslibStatisticalMechanics.FiniteGibbs.meanEnergy E)
```

Hypotheses:

- `[Nonempty S]`
- `hne : ∃ i j, E i ≠ E j`

### `PhyslibStatisticalMechanics.FiniteGibbs.meanEnergy_zero`

At zero inverse temperature all microstates are equally likely.

```lean
theorem PhyslibStatisticalMechanics.FiniteGibbs.meanEnergy_zero.{u_1} {S : Type u_1} [Fintype S]
  (E : S → ℝ) :
  PhyslibStatisticalMechanics.FiniteGibbs.meanEnergy E 0 = (∑ s, E s) / ↑(Fintype.card S)
```

### `PhyslibStatisticalMechanics.FiniteGibbs.meanEnergy_gap`

Taking `i` to be a ground state bounds the mean energy excess by
`log |S| / β` at positive `β`. The undivided inequality holds for every real `β`.

```lean
theorem PhyslibStatisticalMechanics.FiniteGibbs.meanEnergy_gap.{u_1} {S : Type u_1} [Fintype S] [Nonempty S]
  (E : S → ℝ) (β : ℝ) (i : S) :
  β * (PhyslibStatisticalMechanics.FiniteGibbs.meanEnergy E β - E i) ≤ Real.log ↑(Fintype.card S)
```

Hypotheses:

- `[Nonempty S]`

### `PhyslibStatisticalMechanics.FiniteGibbs.existsUnique_pos_meanEnergy_iff`

**Which energies are attained at positive temperature?** On a nonconstant
finite spectrum, a unique positive inverse temperature gives the target mean
exactly when it lies strictly between the ground energy and the uniform mean.

```lean
theorem PhyslibStatisticalMechanics.FiniteGibbs.existsUnique_pos_meanEnergy_iff.{u_1} {S : Type u_1}
  [Fintype S] [Nonempty S] (E : S → ℝ) (hne : ∃ i j, E i ≠ E j) (U : ℝ) :
  (∃! β, 0 < β ∧ PhyslibStatisticalMechanics.FiniteGibbs.meanEnergy E β = U) ↔
    (∃ i, E i < U) ∧ U < (∑ s, E s) / ↑(Fintype.card S)
```

Hypotheses:

- `[Nonempty S]`
- `hne : ∃ i j, E i ≠ E j`
