# From detailed balance to Clausius and Carnot

Module `PhyslibStatisticalMechanics.Thermodynamics.SecondLaw`, source [`PhyslibStatisticalMechanics/Thermodynamics/SecondLaw.lean`](../../../PhyslibStatisticalMechanics/Thermodynamics/SecondLaw.lean).

Measure entropy in units of the Boltzmann constant and temperature in energy
units. Heat is positive into the system and work is positive out. During a
thermal step the Hamiltonian is fixed, so the change of mean energy is heat.
A reversible transition matrix means detailed balance with a bath. A process
using this matrix may still produce entropy.

The macroscopic cycle results allow any legs obeying the local entropy bound.
Other strokes, such as entropy-preserving isolated changes of energy levels,
can also be included. The Carnot bound uses cyclic energy and entropy balance.

### `PhyslibStatisticalMechanics.SecondLaw.relative_eq`

Relative entropy to unnormalised Boltzmann weights equals reduced mean
energy minus entropy. The missing log partition sum cancels between states.

```lean
theorem PhyslibStatisticalMechanics.SecondLaw.relative_eq.{u_1} {S : Type u_1} [Fintype S] {p : S → ℝ}
  (hp : ∀ (i : S), 0 < p i) (E : S → ℝ) (T : ℝ) :
  (PhyslibStatisticalMechanics.meanProduction p fun i => Real.exp (-(E i / T))) =
    PhyslibStatisticalMechanics.FiniteGibbs.mean p E / T - PhyslibStatisticalMechanics.entropy p
```

Hypotheses:

- `hp : ∀ (i : S), 0 < p i`

### `PhyslibStatisticalMechanics.SecondLaw.entropy_balance`

Microscopic second law at fixed energy levels. The excess of the entropy
change over heat divided by temperature is the one-step mean log ratio.

```lean
theorem PhyslibStatisticalMechanics.SecondLaw.entropy_balance.{u_1} {S : Type u_1} [Fintype S] {p : S → ℝ}
  (K : PhyslibStatisticalMechanics.Transition S) (hp : PhyslibStatisticalMechanics.IsProb p)
  (pos : ∀ (i : S), 0 < p i) (E : S → ℝ) {T : ℝ} (hT : 0 < T)
  (db : K.DetailedBalance fun i => Real.exp (-(E i / T))) :
  PhyslibStatisticalMechanics.entropy (K.step p) - PhyslibStatisticalMechanics.entropy p -
      (PhyslibStatisticalMechanics.FiniteGibbs.mean (K.step p) E -
          PhyslibStatisticalMechanics.FiniteGibbs.mean p E) /
        T =
    PhyslibStatisticalMechanics.meanProduction (K.jumpLaw p) (K.reverseLaw (K.step p))
```

Hypotheses:

- `hp : PhyslibStatisticalMechanics.IsProb p`
- `pos : ∀ (i : S), 0 < p i`
- `hT : 0 < T`
- `db : K.DetailedBalance fun i => Real.exp (-(E i / T))`

### `PhyslibStatisticalMechanics.SecondLaw.clausius_step`

The Clausius inequality follows from contraction of relative entropy
for a finite bath step with detailed balance and positive initial law.

```lean
theorem PhyslibStatisticalMechanics.SecondLaw.clausius_step.{u_1} {S : Type u_1} [Fintype S] {p : S → ℝ}
  (K : PhyslibStatisticalMechanics.Transition S) (hp : PhyslibStatisticalMechanics.IsProb p)
  (pos : ∀ (i : S), 0 < p i) (E : S → ℝ) {T : ℝ} (hT : 0 < T)
  (db : K.DetailedBalance fun i => Real.exp (-(E i / T))) :
  (PhyslibStatisticalMechanics.FiniteGibbs.mean (K.step p) E -
        PhyslibStatisticalMechanics.FiniteGibbs.mean p E) /
      T ≤
    PhyslibStatisticalMechanics.entropy (K.step p) - PhyslibStatisticalMechanics.entropy p
```

Hypotheses:

- `hp : PhyslibStatisticalMechanics.IsProb p`
- `pos : ∀ (i : S), 0 < p i`
- `hT : 0 < T`
- `db : K.DetailedBalance fun i => Real.exp (-(E i / T))`

### `PhyslibStatisticalMechanics.SecondLaw.clausius_cycle`

Summing the local bounds for a closed cycle. Each thermal leg has a
single bath. An isolated leg has zero heat and can use any positive T.

```lean
theorem PhyslibStatisticalMechanics.SecondLaw.clausius_cycle.{u_2} {I : Type u_2} [Fintype I]
  (Q T ΔS : I → ℝ) (bound : ∀ (i : I), Q i / T i ≤ ΔS i) (cycle : ∑ i, ΔS i = 0) :
  ∑ i, Q i / T i ≤ 0
```

Hypotheses:

- `bound : ∀ (i : I), Q i / T i ≤ ΔS i`
- `cycle : ∑ i, ΔS i = 0`

### `PhyslibStatisticalMechanics.SecondLaw.clausius_itinerary`

For a finite cyclic itinerary, local bounds suffice. The successor map
visits each state index once as an arrival, so the entropy increments telescope.

```lean
theorem PhyslibStatisticalMechanics.SecondLaw.clausius_itinerary.{u_2} {I : Type u_2} [Fintype I]
  (next : Equiv.Perm I) (Q T σ : I → ℝ) (bound : ∀ (i : I), Q i / T i ≤ σ (next i) - σ i) :
  ∑ i, Q i / T i ≤ 0
```

Hypotheses:

- `bound : ∀ (i : I), Q i / T i ≤ σ (next i) - σ i`

### `PhyslibStatisticalMechanics.SecondLaw.generated`

Total reservoir entropy change for signed heats into a cyclic working body.

```lean
def PhyslibStatisticalMechanics.SecondLaw.generated (Th Tc Qh Qc : ℝ) : ℝ
```

Definition:

```lean
noncomputable def generated (Th Tc Qh Qc : ℝ) : ℝ := -(Qh / Th + Qc / Tc)
```

### `PhyslibStatisticalMechanics.SecondLaw.efficiency_gap`

The exact efficiency deficit of a two-bath cycle. Only the first law
and nonzero divisors are needed for this identity.

```lean
theorem PhyslibStatisticalMechanics.SecondLaw.efficiency_gap {Th Tc Qh Qc W : ℝ} (hc : 0 < Tc)
  (hot : Tc < Th) (input : 0 < Qh) (energy : W = Qh + Qc) :
  1 - Tc / Th - W / Qh = Tc * PhyslibStatisticalMechanics.SecondLaw.generated Th Tc Qh Qc / Qh
```

Hypotheses:

- `hc : 0 < Tc`
- `hot : Tc < Th`
- `input : 0 < Qh`
- `energy : W = Qh + Qc`

### `PhyslibStatisticalMechanics.SecondLaw.carnot`

The two-reservoir Carnot bound under the first law and Clausius inequality.
Equality occurs exactly at zero entropy production.

```lean
theorem PhyslibStatisticalMechanics.SecondLaw.carnot {Th Tc Qh Qc W : ℝ} (hc : 0 < Tc) (hot : Tc < Th)
  (input : 0 < Qh) (energy : W = Qh + Qc) (clausius : Qh / Th + Qc / Tc ≤ 0) :
  W / Qh ≤ 1 - Tc / Th ∧
    (W / Qh = 1 - Tc / Th ↔ PhyslibStatisticalMechanics.SecondLaw.generated Th Tc Qh Qc = 0)
```

Hypotheses:

- `hc : 0 < Tc`
- `hot : Tc < Th`
- `input : 0 < Qh`
- `energy : W = Qh + Qc`
- `clausius : Qh / Th + Qc / Tc ≤ 0`

### `PhyslibStatisticalMechanics.SecondLaw.refrigerator`

A cyclic refrigerator extracting positive cold heat requires positive
work input. Its coefficient of performance is bounded by Tc / (Th - Tc).

```lean
theorem PhyslibStatisticalMechanics.SecondLaw.refrigerator {Th Tc Qh Qc W : ℝ} (hc : 0 < Tc) (hot : Tc < Th)
  (cool : 0 < Qc) (energy : W = Qh + Qc) (clausius : Qh / Th + Qc / Tc ≤ 0) :
  0 < -W ∧ Qc / -W ≤ Tc / (Th - Tc)
```

Hypotheses:

- `hc : 0 < Tc`
- `hot : Tc < Th`
- `cool : 0 < Qc`
- `energy : W = Qh + Qc`
- `clausius : Qh / Th + Qc / Tc ≤ 0`

### `PhyslibStatisticalMechanics.SecondLaw.two_contact_engine`

An engine alternates between two fixed spectra and baths. Level changes
between the contacts leave the state probabilities unchanged. Heat is the
change of mean energy during each contact. Returning to the original law and
spectrum makes their sum the net work delivered, by the first law.

```lean
theorem PhyslibStatisticalMechanics.SecondLaw.two_contact_engine.{u_1} {S : Type u_1} [Fintype S]
  {p : S → ℝ} {Th Tc Qh Qc : ℝ} (H C : PhyslibStatisticalMechanics.Transition S)
  (hp : PhyslibStatisticalMechanics.IsProb p) (pos : ∀ (i : S), 0 < p i)
  (hotLevels coldLevels : S → ℝ) (hc : 0 < Tc) (hot : Tc < Th)
  (dh : H.DetailedBalance fun i => Real.exp (-(hotLevels i / Th)))
  (dc : C.DetailedBalance fun i => Real.exp (-(coldLevels i / Tc))) (closed : C.step (H.step p) = p)
  (qh :
    Qh =
      PhyslibStatisticalMechanics.FiniteGibbs.mean (H.step p) hotLevels -
        PhyslibStatisticalMechanics.FiniteGibbs.mean p hotLevels)
  (qc :
    Qc =
      PhyslibStatisticalMechanics.FiniteGibbs.mean p coldLevels -
        PhyslibStatisticalMechanics.FiniteGibbs.mean (H.step p) coldLevels)
  (input : 0 < Qh) : (Qh + Qc) / Qh ≤ 1 - Tc / Th
```

Hypotheses:

- `hp : PhyslibStatisticalMechanics.IsProb p`
- `pos : ∀ (i : S), 0 < p i`
- `hc : 0 < Tc`
- `hot : Tc < Th`
- `dh : H.DetailedBalance fun i => Real.exp (-(hotLevels i / Th))`
- `dc : C.DetailedBalance fun i => Real.exp (-(coldLevels i / Tc))`
- `closed : C.step (H.step p) = p`
- `qh : Qh = PhyslibStatisticalMechanics.FiniteGibbs.mean (H.step p) hotLevels - PhyslibStatisticalMechanics.FiniteGibbs.mean p hotLevels`
- `qc : Qc = PhyslibStatisticalMechanics.FiniteGibbs.mean p coldLevels - PhyslibStatisticalMechanics.FiniteGibbs.mean (H.step p) coldLevels`
- `input : 0 < Qh`

### `PhyslibStatisticalMechanics.SecondLaw.thermalise`

Idealised complete thermalisation. The final state is drawn from the
Gibbs distribution independently of the initial state.

```lean
def PhyslibStatisticalMechanics.SecondLaw.thermalise.{u_1} {S : Type u_1} [Fintype S] [Nonempty S]
  (E : S → ℝ) (T : ℝ) : PhyslibStatisticalMechanics.Transition S
```

Definition:

```lean
noncomputable def thermalise (E : S → ℝ) (T : ℝ) : Transition S where
  prob _ := gibbs (fun i => E i / T)
  row _ := isProb_gibbs Summable.of_finite
```

### `PhyslibStatisticalMechanics.SecondLaw.thermalise_balance`

Complete thermalisation obeys detailed balance with the bath.

```lean
theorem PhyslibStatisticalMechanics.SecondLaw.thermalise_balance.{u_1} {S : Type u_1} [Fintype S]
  [Nonempty S] (E : S → ℝ) (T : ℝ) :
  (PhyslibStatisticalMechanics.SecondLaw.thermalise E T).DetailedBalance fun i =>
    Real.exp (-(E i / T))
```

Hypotheses:

- `[Nonempty S]`

### `PhyslibStatisticalMechanics.SecondLaw.thermalise_step`

The equilibrium law after complete thermalisation.

```lean
theorem PhyslibStatisticalMechanics.SecondLaw.thermalise_step.{u_1} {S : Type u_1} [Fintype S] {p : S → ℝ}
  [Nonempty S] (E : S → ℝ) (T : ℝ) (hp : PhyslibStatisticalMechanics.IsProb p) :
  (PhyslibStatisticalMechanics.SecondLaw.thermalise E T).step p =
    PhyslibStatisticalMechanics.gibbs fun i => E i / T
```

Hypotheses:

- `[Nonempty S]`
- `hp : PhyslibStatisticalMechanics.IsProb p`

### `PhyslibStatisticalMechanics.SecondLaw.otto`

A finite Otto cycle with complete thermalisation. Change all energy
levels from E to rE and back with probabilities held fixed. The two heats
are the mean energy changes at fixed levels during the hot and cold steps.
For 1 < r < Th/Tc it delivers positive work at efficiency 1 − 1/r.

```lean
theorem PhyslibStatisticalMechanics.SecondLaw.otto.{u_1} {S : Type u_1} [Fintype S] {Th Tc : ℝ} [Nonempty S]
  (E : S → ℝ) (gap : ∃ i j, E i ≠ E j) (hc : 0 < Tc) {r : ℝ} (hr : 1 < r)
  (operating : r * Tc < Th) :
  have hot := fun i => r * E i;
  have initial := PhyslibStatisticalMechanics.gibbs fun i => E i / Tc;
  have middle := (PhyslibStatisticalMechanics.SecondLaw.thermalise hot Th).step initial;
  have final := (PhyslibStatisticalMechanics.SecondLaw.thermalise E Tc).step middle;
  have q :=
    PhyslibStatisticalMechanics.FiniteGibbs.mean middle hot -
      PhyslibStatisticalMechanics.FiniteGibbs.mean initial hot;
  have w :=
    q +
      (PhyslibStatisticalMechanics.FiniteGibbs.mean final E -
        PhyslibStatisticalMechanics.FiniteGibbs.mean middle E);
  final = initial ∧ 0 < q ∧ 0 < w ∧ w / q = 1 - 1 / r ∧ w / q < 1 - Tc / Th
```

Hypotheses:

- `[Nonempty S]`
- `gap : ∃ i j, E i ≠ E j`
- `hc : 0 < Tc`
- `hr : 1 < r`
- `operating : r * Tc < Th`
