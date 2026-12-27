# The qubit Otto cycle with incomplete thermal contacts

Module `PhyslibStatisticalMechanics.Quantum.Otto`, source [`PhyslibStatisticalMechanics/Quantum/Otto.lean`](../../../PhyslibStatisticalMechanics/Quantum/Otto.lean).

Use energy units for temperature (k_B T). The ground level is zero and the
work strokes change only the gap. Work is positive **out** and heat positive
**in**. In a common energy basis, in the interaction picture, take the work
strokes to preserve the density matrix. The hot and cold contacts are the
generalised amplitude damping channels at their respective Gibbs populations.

Each contact retains a fraction of the previous population difference from
equilibrium, from zero for full thermalisation up to but excluding one.
An entire round is another such channel. Its unique periodic state gives the
heat received, work delivered, engine condition and strict Carnot bound.
The efficiency ratio is asserted only when the engine receives positive heat.
No relation between contact time and the retention factors is assumed.

### `PhyslibStatisticalMechanics.Quantum.Otto.Cycle`

Two ordered gaps and bath temperatures, with a strictly relaxing contact
at each temperature. Temperatures and gaps are in the same energy units.

```lean
structure PhyslibStatisticalMechanics.Quantum.Otto.Cycle : Type
```

Definition:

```lean
structure Cycle where
  hotGap : ℝ
  coldGap : ℝ
  hotBath : ℝ
  coldBath : ℝ
  retainHot : ℝ
  retainCold : ℝ
  gap_pos : 0 < coldGap
  gap_lt : coldGap < hotGap
  bath_pos : 0 < coldBath
  bath_lt : coldBath < hotBath
  hot_contact : retainHot ∈ Set.Ico (0 : ℝ) 1
  cold_contact : retainCold ∈ Set.Ico (0 : ℝ) 1
```

### `PhyslibStatisticalMechanics.Quantum.Otto.thermal_range`

Positive-temperature two-level Gibbs populations lie between zero and one.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Otto.thermal_range (x : ℝ) :
  PhyslibStatisticalMechanics.QuantumModes.fermi x ∈ Set.Icc 0 1
```

### `PhyslibStatisticalMechanics.Quantum.Otto.gibbs_fixed`

For a reduced gap x, a contact with Gibbs target 1/(1 + exp x)
leaves the two-level Gibbs state invariant.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Otto.gibbs_fixed (x t : ℝ) (ht : t ∈ Set.Icc 0 1) :
  PhyslibStatisticalMechanics.Quantum.Thermalisation.step
      (PhyslibStatisticalMechanics.QuantumModes.fermi x) t
      (PhyslibStatisticalMechanics.Quantum.Thermalisation.state
        (PhyslibStatisticalMechanics.QuantumModes.fermiLaw x true) 0) =
    PhyslibStatisticalMechanics.Quantum.Thermalisation.state
      (PhyslibStatisticalMechanics.QuantumModes.fermiLaw x true) 0
```

Hypotheses:

- `ht : t ∈ Set.Icc 0 1`

### `PhyslibStatisticalMechanics.Quantum.Otto.hot`

Hot equilibrium excitation probability.

```lean
def PhyslibStatisticalMechanics.Quantum.Otto.hot (c : PhyslibStatisticalMechanics.Quantum.Otto.Cycle) :
  ℝ
```

Definition:

```lean
def hot : ℝ := fermi (c.hotGap / c.hotBath)
```

### `PhyslibStatisticalMechanics.Quantum.Otto.cold`

Cold equilibrium excitation probability.

```lean
def PhyslibStatisticalMechanics.Quantum.Otto.cold (c : PhyslibStatisticalMechanics.Quantum.Otto.Cycle) :
  ℝ
```

Definition:

```lean
def cold : ℝ := fermi (c.coldGap / c.coldBath)
```

### `PhyslibStatisticalMechanics.Quantum.Otto.cycle`

The complete cycle, starting immediately after the cold contact.

```lean
def PhyslibStatisticalMechanics.Quantum.Otto.cycle (c : PhyslibStatisticalMechanics.Quantum.Otto.Cycle)
  (ρ : PhyslibStatisticalMechanics.Quantum.Thermalisation.Qubit) :
  PhyslibStatisticalMechanics.Quantum.Thermalisation.Qubit
```

Definition:

```lean
def cycle (ρ : Qubit) : Qubit :=
  step (cold c) c.retainCold (step (hot c) c.retainHot ρ)
```

### `PhyslibStatisticalMechanics.Quantum.Otto.start`

Periodic population just before the hot contact.

```lean
def PhyslibStatisticalMechanics.Quantum.Otto.start
  (c : PhyslibStatisticalMechanics.Quantum.Otto.Cycle) : ℝ
```

Definition:

```lean
def start : ℝ :=
  ((1 - c.retainCold) * cold c + c.retainCold * (1 - c.retainHot) * hot c) /
    (1 - c.retainCold * c.retainHot)
```

### `PhyslibStatisticalMechanics.Quantum.Otto.middle`

Periodic population just after the hot contact.

```lean
def PhyslibStatisticalMechanics.Quantum.Otto.middle
  (c : PhyslibStatisticalMechanics.Quantum.Otto.Cycle) : ℝ
```

Definition:

```lean
def middle : ℝ := population (hot c) c.retainHot (start c)
```

### `PhyslibStatisticalMechanics.Quantum.Otto.retention`

Net retention for the two contacts.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Otto.retention
  (c : PhyslibStatisticalMechanics.Quantum.Otto.Cycle) : c.retainCold * c.retainHot ∈ Set.Ico 0 1
```

### `PhyslibStatisticalMechanics.Quantum.Otto.start_range`

The periodic population is a convex combination of the two bath populations.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Otto.start_range
  (c : PhyslibStatisticalMechanics.Quantum.Otto.Cycle) :
  PhyslibStatisticalMechanics.Quantum.Otto.start c ∈ Set.Icc 0 1
```

### `PhyslibStatisticalMechanics.Quantum.Otto.effective`

Two contacts compose to a single damping map on trace-one Hermitian
matrices. This accounts for the decay of coherence as well as population.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Otto.effective
  (c : PhyslibStatisticalMechanics.Quantum.Otto.Cycle)
  {ρ : PhyslibStatisticalMechanics.Quantum.Thermalisation.Qubit} (herm : Matrix.IsHermitian ρ)
  (tr : Matrix.trace ρ = 1) :
  PhyslibStatisticalMechanics.Quantum.Otto.cycle c ρ =
    PhyslibStatisticalMechanics.Quantum.Thermalisation.step
      (PhyslibStatisticalMechanics.Quantum.Otto.start c) (c.retainCold * c.retainHot) ρ
```

Hypotheses:

- `herm : Matrix.IsHermitian ρ`
- `tr : Matrix.trace ρ = 1`

### `PhyslibStatisticalMechanics.Quantum.Otto.periodic_iff`

The diagonal periodic state is the unique stationary density matrix.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Otto.periodic_iff
  (c : PhyslibStatisticalMechanics.Quantum.Otto.Cycle)
  {ρ : PhyslibStatisticalMechanics.Quantum.Thermalisation.Qubit} (psd : Matrix.PosSemidef ρ)
  (tr : Matrix.trace ρ = 1) :
  PhyslibStatisticalMechanics.Quantum.Otto.cycle c ρ = ρ ↔
    ρ =
      PhyslibStatisticalMechanics.Quantum.Thermalisation.state
        (PhyslibStatisticalMechanics.Quantum.Otto.start c) 0
```

Hypotheses:

- `psd : Matrix.PosSemidef ρ`
- `tr : Matrix.trace ρ = 1`

### `PhyslibStatisticalMechanics.Quantum.Otto.tends_periodic`

Every input density matrix tends to the periodic state under repeated
cycles, without requiring it to start in a diagonal state.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Otto.tends_periodic
  (c : PhyslibStatisticalMechanics.Quantum.Otto.Cycle)
  {ρ : PhyslibStatisticalMechanics.Quantum.Thermalisation.Qubit} (psd : Matrix.PosSemidef ρ)
  (tr : Matrix.trace ρ = 1) :
  Filter.Tendsto (fun n => (PhyslibStatisticalMechanics.Quantum.Otto.cycle c)^[n] ρ) Filter.atTop
    (nhds
      (PhyslibStatisticalMechanics.Quantum.Thermalisation.state
        (PhyslibStatisticalMechanics.Quantum.Otto.start c) 0))
```

Hypotheses:

- `psd : Matrix.PosSemidef ρ`
- `tr : Matrix.trace ρ = 1`

### `PhyslibStatisticalMechanics.Quantum.Otto.fraction`

Fraction of the full-contact population swing left by incomplete contacts.

```lean
def PhyslibStatisticalMechanics.Quantum.Otto.fraction
  (c : PhyslibStatisticalMechanics.Quantum.Otto.Cycle) : ℝ
```

Definition:

```lean
def fraction : ℝ :=
  ((1 - c.retainHot) * (1 - c.retainCold)) / (1 - c.retainCold * c.retainHot)
```

### `PhyslibStatisticalMechanics.Quantum.Otto.fraction_range`

The factor is positive and at most one.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Otto.fraction_range
  (c : PhyslibStatisticalMechanics.Quantum.Otto.Cycle) :
  PhyslibStatisticalMechanics.Quantum.Otto.fraction c ∈ Set.Ioc 0 1
```

### `PhyslibStatisticalMechanics.Quantum.Otto.swing`

The sign of the change during the hot contact matches that of the
difference between the equilibrium populations.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Otto.swing
  (c : PhyslibStatisticalMechanics.Quantum.Otto.Cycle) :
  PhyslibStatisticalMechanics.Quantum.Otto.middle c -
      PhyslibStatisticalMechanics.Quantum.Otto.start c =
    PhyslibStatisticalMechanics.Quantum.Otto.fraction c *
      (PhyslibStatisticalMechanics.Quantum.Otto.hot c -
        PhyslibStatisticalMechanics.Quantum.Otto.cold c)
```

### `PhyslibStatisticalMechanics.Quantum.Otto.hotHeat`

Signed heat received from the hot bath at the fixed large gap.

```lean
def PhyslibStatisticalMechanics.Quantum.Otto.hotHeat
  (c : PhyslibStatisticalMechanics.Quantum.Otto.Cycle) : ℝ
```

Definition:

```lean
def hotHeat : ℝ := c.hotGap * (middle c - start c)
```

### `PhyslibStatisticalMechanics.Quantum.Otto.coldHeat`

Signed heat received from the cold bath at the fixed small gap.

```lean
def PhyslibStatisticalMechanics.Quantum.Otto.coldHeat
  (c : PhyslibStatisticalMechanics.Quantum.Otto.Cycle) : ℝ
```

Definition:

```lean
def coldHeat : ℝ := c.coldGap * (start c - middle c)
```

### `PhyslibStatisticalMechanics.Quantum.Otto.workOut`

Work delivered in the gap decrease minus work supplied in the gap increase.

```lean
def PhyslibStatisticalMechanics.Quantum.Otto.workOut
  (c : PhyslibStatisticalMechanics.Quantum.Otto.Cycle) : ℝ
```

Definition:

```lean
def workOut : ℝ :=
  (c.hotGap - c.coldGap) * middle c - (c.hotGap - c.coldGap) * start c
```

### `PhyslibStatisticalMechanics.Quantum.Otto.first_law`

Energy conservation includes both work strokes and the two contacts.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Otto.first_law
  (c : PhyslibStatisticalMechanics.Quantum.Otto.Cycle) :
  PhyslibStatisticalMechanics.Quantum.Otto.workOut c =
    PhyslibStatisticalMechanics.Quantum.Otto.hotHeat c +
      PhyslibStatisticalMechanics.Quantum.Otto.coldHeat c
```

### `PhyslibStatisticalMechanics.Quantum.Otto.work_eq`

Incomplete contacts rescale the output work of the fully thermalised cycle.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Otto.work_eq
  (c : PhyslibStatisticalMechanics.Quantum.Otto.Cycle) :
  PhyslibStatisticalMechanics.Quantum.Otto.workOut c =
    (c.hotGap - c.coldGap) * PhyslibStatisticalMechanics.Quantum.Otto.fraction c *
      (PhyslibStatisticalMechanics.Quantum.Otto.hot c -
        PhyslibStatisticalMechanics.Quantum.Otto.cold c)
```

### `PhyslibStatisticalMechanics.Quantum.Otto.engine_iff`

Positive delivered work is equivalent to a smaller reduced gap at the hot bath.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Otto.engine_iff
  (c : PhyslibStatisticalMechanics.Quantum.Otto.Cycle) :
  0 < PhyslibStatisticalMechanics.Quantum.Otto.workOut c ↔
    c.hotGap / c.hotBath < c.coldGap / c.coldBath
```

### `PhyslibStatisticalMechanics.Quantum.Otto.efficiency`

A working engine takes heat in at the hot bath, releases it at the cold
bath and has the ideal Otto efficiency strictly below Carnot.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Otto.efficiency
  (c : PhyslibStatisticalMechanics.Quantum.Otto.Cycle)
  (engine : 0 < PhyslibStatisticalMechanics.Quantum.Otto.workOut c) :
  0 < PhyslibStatisticalMechanics.Quantum.Otto.hotHeat c ∧
    PhyslibStatisticalMechanics.Quantum.Otto.coldHeat c < 0 ∧
      PhyslibStatisticalMechanics.Quantum.Otto.workOut c /
            PhyslibStatisticalMechanics.Quantum.Otto.hotHeat c =
          1 - c.coldGap / c.hotGap ∧
        PhyslibStatisticalMechanics.Quantum.Otto.workOut c /
            PhyslibStatisticalMechanics.Quantum.Otto.hotHeat c <
          1 - c.coldBath / c.hotBath
```

Hypotheses:

- `engine : 0 < PhyslibStatisticalMechanics.Quantum.Otto.workOut c`

### `PhyslibStatisticalMechanics.Quantum.Otto.stall`

At equal reduced gaps both heats and the output work vanish. No
efficiency is assigned to this zero-input boundary.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Otto.stall (c : PhyslibStatisticalMechanics.Quantum.Otto.Cycle)
  (equal : c.hotGap / c.hotBath = c.coldGap / c.coldBath) :
  PhyslibStatisticalMechanics.Quantum.Otto.hotHeat c = 0 ∧
    PhyslibStatisticalMechanics.Quantum.Otto.coldHeat c = 0 ∧
      PhyslibStatisticalMechanics.Quantum.Otto.workOut c = 0
```

Hypotheses:

- `equal : c.hotGap / c.hotBath = c.coldGap / c.coldBath`

### `PhyslibStatisticalMechanics.Quantum.Otto.refrigerator`

Reversing the reduced-gap inequality makes the cycle extract cold heat
at the expense of work. The coefficient of performance is independent of
contact duration within this model.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Otto.refrigerator
  (c : PhyslibStatisticalMechanics.Quantum.Otto.Cycle)
  (cool : c.coldGap / c.coldBath < c.hotGap / c.hotBath) :
  0 < PhyslibStatisticalMechanics.Quantum.Otto.coldHeat c ∧
    PhyslibStatisticalMechanics.Quantum.Otto.hotHeat c < 0 ∧
      PhyslibStatisticalMechanics.Quantum.Otto.workOut c < 0 ∧
        PhyslibStatisticalMechanics.Quantum.Otto.coldHeat c /
            -PhyslibStatisticalMechanics.Quantum.Otto.workOut c =
          c.coldGap / (c.hotGap - c.coldGap)
```

Hypotheses:

- `cool : c.coldGap / c.coldBath < c.hotGap / c.hotBath`

### Reset fractions, including an idle contact

The fraction a reset by a contact is one minus its retention. The following
population results allow equal gaps, equal bath temperatures and one contact
to be omitted. If both are omitted every state is periodic and there is no
unique starting population. The strict operating theorems above concern two
active contacts and strictly ordered gaps and bath temperatures.

### `PhyslibStatisticalMechanics.Quantum.Otto.afterCold`

Periodic starting population for reset fractions a (hot) and b (cold),
with hot and cold thermal targets u and v.

```lean
def PhyslibStatisticalMechanics.Quantum.Otto.afterCold (a b u v : ℝ) : ℝ
```

Definition:

```lean
def afterCold (a b u v : ℝ) : ℝ :=
  ((1-b)*a*u + b*v) / ((1-b)*a + b)
```

### `PhyslibStatisticalMechanics.Quantum.Otto.reset_orbit`

A unique periodic population exists when either contact is active.
The swing formula includes zero heat for a missing hot or cold contact.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Otto.reset_orbit {a b u v : ℝ} (ha : a ∈ Set.Icc 0 1)
  (hb : b ∈ Set.Icc 0 1) (h : 0 < a + b) (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
  have p := PhyslibStatisticalMechanics.Quantum.Otto.afterCold a b u v;
  p ∈ Set.Icc 0 1 ∧
    (∀ (x : ℝ),
        PhyslibStatisticalMechanics.Quantum.Thermalisation.population v (1 - b)
              (PhyslibStatisticalMechanics.Quantum.Thermalisation.population u (1 - a) x) =
            x ↔
          x = p) ∧
      PhyslibStatisticalMechanics.Quantum.Thermalisation.population u (1 - a) p - p =
        a * b / ((1 - b) * a + b) * (u - v)
```

Hypotheses:

- `ha : a ∈ Set.Icc 0 1`
- `hb : b ∈ Set.Icc 0 1`
- `h : 0 < a + b`
- `hu : u ∈ Set.Icc 0 1`
- `hv : v ∈ Set.Icc 0 1`

### `PhyslibStatisticalMechanics.Quantum.Otto.afterCold_eq`

The reset parametrisation and the two strictly relaxing Kraus contacts
give exactly the same pre-hot population.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Otto.afterCold_eq
  (c : PhyslibStatisticalMechanics.Quantum.Otto.Cycle) :
  PhyslibStatisticalMechanics.Quantum.Otto.afterCold (1 - c.retainHot) (1 - c.retainCold)
      (PhyslibStatisticalMechanics.Quantum.Otto.hot c)
      (PhyslibStatisticalMechanics.Quantum.Otto.cold c) =
    PhyslibStatisticalMechanics.Quantum.Otto.start c
```

### `PhyslibStatisticalMechanics.Quantum.Otto.reset_entropy`

The bath entropy change in a periodic cycle is non-negative. This also
covers equal gaps, equal temperatures and the one-contact case.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Otto.reset_entropy {a b h k t s : ℝ} (ha : a ∈ Set.Icc 0 1)
  (hb : b ∈ Set.Icc 0 1) (contact : 0 < a + b) (ht : 0 < t) (hs : 0 < s) :
  have u := PhyslibStatisticalMechanics.QuantumModes.fermi (h / t);
  have v := PhyslibStatisticalMechanics.QuantumModes.fermi (k / s);
  have p := PhyslibStatisticalMechanics.Quantum.Otto.afterCold a b u v;
  have p' := PhyslibStatisticalMechanics.Quantum.Thermalisation.population u (1 - a) p;
  0 ≤ -(h * (p' - p) / t + k * (p - p') / s)
```

Hypotheses:

- `ha : a ∈ Set.Icc 0 1`
- `hb : b ∈ Set.Icc 0 1`
- `contact : 0 < a + b`
- `ht : 0 < t`
- `hs : 0 < s`
