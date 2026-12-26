# Local updates on a finite lattice

Module `PhyslibStatisticalMechanics.Dynamics.LocalUpdates`, source [`PhyslibStatisticalMechanics/Dynamics/LocalUpdates.lean`](../../../PhyslibStatisticalMechanics/Dynamics/LocalUpdates.lean).

A transition with a strictly positive power mixes at all times, including between
successive blocks. On a finite product, the ability to set one coordinate at a time
(including retaining its current value) suffices. The random scan heat bath and the
Metropolis chain with a uniform single-site proposal both have this property, even
for interacting energies. No bound uniform in the number of sites is asserted.

### `PhyslibStatisticalMechanics.Transition.block`

The transition over a block of `m` steps, starting with the identity at zero.

```lean
def PhyslibStatisticalMechanics.Transition.block.{u_1} {S : Type u_1} [Fintype S]
  (K : PhyslibStatisticalMechanics.Transition S) : ℕ → PhyslibStatisticalMechanics.Transition S
```

Definition:

```lean
def block : ℕ → Transition S := by
  classical
  exact Nat.rec
    ⟨fun i j => if i = j then 1 else 0, fun i =>
      ⟨fun j => ite_nonneg zero_le_one le_rfl, by
        simpa using hasSum_fintype (fun j => if i = j then (1 : ℝ) else 0)⟩⟩
    (fun _ L => ⟨fun i => K.step (L.prob i), fun i => K.isProb_step (L.row i)⟩)
```

### `PhyslibStatisticalMechanics.Transition.block_step`

Forming a block agrees with iterating the action on laws.

```lean
theorem PhyslibStatisticalMechanics.Transition.block_step.{u_1} {S : Type u_1} [Fintype S]
  (K : PhyslibStatisticalMechanics.Transition S) (m : ℕ) : (K.block m).step = K.step^[m]
```

### `PhyslibStatisticalMechanics.Transition.block_pos_succ`

Append an allowed edge to a positive-probability path.

```lean
theorem PhyslibStatisticalMechanics.Transition.block_pos_succ.{u_1} {S : Type u_1} [Fintype S]
  (K : PhyslibStatisticalMechanics.Transition S) {m : ℕ} {i j k : S} (h : 0 < (K.block m).prob i j)
  (e : 0 < K.prob j k) : 0 < (K.block (m + 1)).prob i k
```

Hypotheses:

- `h : 0 < (K.block m).prob i j`
- `e : 0 < K.prob j k`

### `PhyslibStatisticalMechanics.Transition.tendsto_of_block_pos`

A positive power gives convergence from any initial distribution. The power
length and entrywise lower bound can depend on the state space.

```lean
theorem PhyslibStatisticalMechanics.Transition.tendsto_of_block_pos.{u_1} {S : Type u_1} [Fintype S]
  (K : PhyslibStatisticalMechanics.Transition S) {p q : S → ℝ} [Nonempty S]
  (hp : PhyslibStatisticalMechanics.IsProb p) (hq : PhyslibStatisticalMechanics.IsProb q)
  (fixed : K.step q = q) {m : ℕ} (hm : 0 < m) (pos : ∀ (i j : S), 0 < (K.block m).prob i j) :
  Filter.Tendsto (fun n => K.step^[n] p) Filter.atTop (nhds q)
```

Hypotheses:

- `[Nonempty S]`
- `hp : PhyslibStatisticalMechanics.IsProb p`
- `hq : PhyslibStatisticalMechanics.IsProb q`
- `fixed : K.step q = q`
- `hm : 0 < m`
- `pos : ∀ (i j : S), 0 < (K.block m).prob i j`

### `PhyslibStatisticalMechanics.Transition.agreeOff`

Two configurations agree away from site `a`. This includes the case of
two identical configurations, to allow padding a path with stays.

```lean
def PhyslibStatisticalMechanics.Transition.agreeOff.{u_2, u_3} {ι : Type u_2} {A : Type u_3} (a : ι)
  (x y : ι → A) : Prop
```

Definition:

```lean
def agreeOff (a : ι) (x y : ι → A) : Prop := ∀ b, b ≠ a → x b = y b
```

### `PhyslibStatisticalMechanics.Transition.block_pos_on`

For any kernel allowing all single-site assignments, one can prescribe
the final configuration on a set of sites in exactly its cardinality many steps.

```lean
theorem PhyslibStatisticalMechanics.Transition.block_pos_on.{u_2, u_3} {ι : Type u_2} {A : Type u_3}
  [Fintype ι] [DecidableEq ι] [Fintype A] (L : PhyslibStatisticalMechanics.Transition (ι → A))
  (moves :
    ∀ (a : ι) (x y : ι → A), PhyslibStatisticalMechanics.Transition.agreeOff a x y → 0 < L.prob x y)
  (s : Finset ι) (x y : ι → A) (agree : ∀ b ∉ s, x b = y b) : 0 < (L.block s.card).prob x y
```

Hypotheses:

- `moves : ∀ (a : ι) (x y : ι → A), PhyslibStatisticalMechanics.Transition.agreeOff a x y → 0 < L.prob x y`
- `agree : ∀ b ∉ s, x b = y b`

### `PhyslibStatisticalMechanics.Transition.fibreWeight`

Weights restricted to configurations with the exterior fixed.

```lean
def PhyslibStatisticalMechanics.Transition.fibreWeight.{u_2, u_3} {ι : Type u_2} {A : Type u_3}
  (w : (ι → A) → ℝ) (a : ι) (x y : ι → A) : ℝ
```

Definition:

```lean
def fibreWeight (a : ι) (x y : ι → A) : ℝ := if agreeOff a x y then w y else 0
```

### `PhyslibStatisticalMechanics.Transition.resample`

Resample a chosen site from its exact conditional law. The weights can
be unnormalised and can include arbitrary interactions between sites.

```lean
def PhyslibStatisticalMechanics.Transition.resample.{u_2, u_3} {ι : Type u_2} {A : Type u_3} [Fintype ι]
  [DecidableEq ι] [Fintype A] (w : (ι → A) → ℝ) (hw : ∀ (x : ι → A), 0 < w x) (a : ι) :
  PhyslibStatisticalMechanics.Transition (ι → A)
```

Definition:

```lean
def resample (a : ι) : Transition (ι → A) where
  prob x y := fibreWeight w a x y / ∑ z, fibreWeight w a x z
  row x := by
    have h := fibre_pos w a x hw
    constructor
    · exact fun y => div_nonneg (ite_nonneg (hw y).le le_rfl) h.le
    · have hs := (hasSum_fintype (fibreWeight w a x)).div_const (∑ z, fibreWeight w a x z)
      rwa [div_self h.ne'] at hs
```

### `PhyslibStatisticalMechanics.Transition.resample_detailedBalance`

Balanced flow within each fibre and zero flow between different fibres.

```lean
theorem PhyslibStatisticalMechanics.Transition.resample_detailedBalance.{u_2, u_3} {ι : Type u_2}
  {A : Type u_3} [Fintype ι] [DecidableEq ι] [Fintype A] (w : (ι → A) → ℝ)
  (hw : ∀ (x : ι → A), 0 < w x) (a : ι) :
  (PhyslibStatisticalMechanics.Transition.resample w hw a).DetailedBalance w
```

Hypotheses:

- `hw : ∀ (x : ι → A), 0 < w x`

### `PhyslibStatisticalMechanics.Transition.heatBath`

Random scan heat bath, choosing one site uniformly at each step.

```lean
def PhyslibStatisticalMechanics.Transition.heatBath.{u_2, u_3} {ι : Type u_2} {A : Type u_3} [Fintype ι]
  [DecidableEq ι] [Fintype A] (w : (ι → A) → ℝ) (hw : ∀ (x : ι → A), 0 < w x) [Nonempty ι] :
  PhyslibStatisticalMechanics.Transition (ι → A)
```

Definition:

```lean
def heatBath : Transition (ι → A) where
  prob x y := ∑ a, gibbs (fun _ : ι => 0) a * (resample w hw a).prob x y
  row x := by
    have h := isProb_gibbs (X := fun _ : ι => 0) (hasSum_fintype _).summable
    constructor
    · exact fun y => Finset.sum_nonneg fun a _ =>
        mul_nonneg (h.nonneg a) (((resample w hw a).row x).nonneg y)
    · convert hasSum_fintype
        (fun y => ∑ a, gibbs (fun _ : ι => 0) a * (resample w hw a).prob x y) using 1
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, fun a => ((resample w hw a).row x).sum_eq_one, mul_one]
      exact h.sum_eq_one.symm
```

### `PhyslibStatisticalMechanics.Transition.heatBath_detailedBalance`

Randomised choice of site preserves detailed balance.

```lean
theorem PhyslibStatisticalMechanics.Transition.heatBath_detailedBalance.{u_2, u_3} {ι : Type u_2}
  {A : Type u_3} [Fintype ι] [DecidableEq ι] [Fintype A] (w : (ι → A) → ℝ)
  (hw : ∀ (x : ι → A), 0 < w x) [Nonempty ι] :
  (PhyslibStatisticalMechanics.Transition.heatBath w hw).DetailedBalance w
```

Hypotheses:

- `hw : ∀ (x : ι → A), 0 < w x`
- `[Nonempty ι]`

### `PhyslibStatisticalMechanics.Transition.heatBath_pos`

Every single-site change and every stay has positive probability.

```lean
theorem PhyslibStatisticalMechanics.Transition.heatBath_pos.{u_2, u_3} {ι : Type u_2} {A : Type u_3}
  [Fintype ι] [DecidableEq ι] [Fintype A] (w : (ι → A) → ℝ) (hw : ∀ (x : ι → A), 0 < w x)
  [Nonempty ι] (a : ι) (x y : ι → A) (e : PhyslibStatisticalMechanics.Transition.agreeOff a x y) :
  0 < (PhyslibStatisticalMechanics.Transition.heatBath w hw).prob x y
```

Hypotheses:

- `hw : ∀ (x : ι → A), 0 < w x`
- `[Nonempty ι]`
- `e : PhyslibStatisticalMechanics.Transition.agreeOff a x y`

### `PhyslibStatisticalMechanics.Transition.heatBath_zero`

A change requiring two or more sites cannot occur in a single heat bath step.

```lean
theorem PhyslibStatisticalMechanics.Transition.heatBath_zero.{u_2, u_3} {ι : Type u_2} {A : Type u_3}
  [Fintype ι] [DecidableEq ι] [Fintype A] (w : (ι → A) → ℝ) (hw : ∀ (x : ι → A), 0 < w x)
  [Nonempty ι] (x y : ι → A)
  (h : ∀ (a : ι), ¬PhyslibStatisticalMechanics.Transition.agreeOff a x y) :
  (PhyslibStatisticalMechanics.Transition.heatBath w hw).prob x y = 0
```

Hypotheses:

- `hw : ∀ (x : ι → A), 0 < w x`
- `[Nonempty ι]`
- `h : ∀ (a : ι), ¬PhyslibStatisticalMechanics.Transition.agreeOff a x y`

### `PhyslibStatisticalMechanics.Transition.tendsto_local`

Convergence under detailed balance and positive single-site updates.
There is no assumption on the probability of simultaneous changes.

```lean
theorem PhyslibStatisticalMechanics.Transition.tendsto_local.{u_2, u_3} {ι : Type u_2} {A : Type u_3}
  [Fintype ι] [DecidableEq ι] [Fintype A] (w : (ι → A) → ℝ) [Nonempty ι] [Nonempty A]
  {r : (ι → A) → ℝ} (L : PhyslibStatisticalMechanics.Transition (ι → A))
  (mass : PhyslibStatisticalMechanics.IsProb w) (hr : PhyslibStatisticalMechanics.IsProb r)
  (balance : L.DetailedBalance w)
  (moves :
    ∀ (a : ι) (x y : ι → A),
      PhyslibStatisticalMechanics.Transition.agreeOff a x y → 0 < L.prob x y) :
  Filter.Tendsto (fun n => L.step^[n] r) Filter.atTop (nhds w)
```

Hypotheses:

- `[Nonempty ι]`
- `[Nonempty A]`
- `mass : PhyslibStatisticalMechanics.IsProb w`
- `hr : PhyslibStatisticalMechanics.IsProb r`
- `balance : L.DetailedBalance w`
- `moves : ∀ (a : ι) (x y : ι → A), PhyslibStatisticalMechanics.Transition.agreeOff a x y → 0 < L.prob x y`

### `PhyslibStatisticalMechanics.Transition.tendsto_heatBath`

Random scan heat bath converges to every strictly positive finite target law.

```lean
theorem PhyslibStatisticalMechanics.Transition.tendsto_heatBath.{u_2, u_3} {ι : Type u_2} {A : Type u_3}
  [Fintype ι] [DecidableEq ι] [Fintype A] (w : (ι → A) → ℝ) (hw : ∀ (x : ι → A), 0 < w x)
  [Nonempty ι] [Nonempty A] {r : (ι → A) → ℝ} (mass : PhyslibStatisticalMechanics.IsProb w)
  (hr : PhyslibStatisticalMechanics.IsProb r) :
  Filter.Tendsto (fun n => (PhyslibStatisticalMechanics.Transition.heatBath w hw).step^[n] r)
    Filter.atTop (nhds w)
```

Hypotheses:

- `hw : ∀ (x : ι → A), 0 < w x`
- `[Nonempty ι]`
- `[Nonempty A]`
- `mass : PhyslibStatisticalMechanics.IsProb w`
- `hr : PhyslibStatisticalMechanics.IsProb r`

### `PhyslibStatisticalMechanics.Transition.tendsto_heatBath_gibbs`

Every finite dimensionless cost gives a positive normalised target for
the heat bath. The initial law can be concentrated on a single configuration.

```lean
theorem PhyslibStatisticalMechanics.Transition.tendsto_heatBath_gibbs.{u_2, u_3} {ι : Type u_2}
  {A : Type u_3} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty ι] [Nonempty A] {r : (ι → A) → ℝ}
  (X : (ι → A) → ℝ) (hr : PhyslibStatisticalMechanics.IsProb r) :
  Filter.Tendsto
    (fun n =>
      (PhyslibStatisticalMechanics.Transition.heatBath (PhyslibStatisticalMechanics.gibbs X)
              ⋯).step^[n]
        r)
    Filter.atTop (nhds (PhyslibStatisticalMechanics.gibbs X))
```

Hypotheses:

- `[Nonempty ι]`
- `[Nonempty A]`
- `hr : PhyslibStatisticalMechanics.IsProb r`

### `PhyslibStatisticalMechanics.Transition.tendsto_local_metropolis`

Local Metropolis converges under symmetric proposals which allow every
single-site assignment, including proposing the current value.

```lean
theorem PhyslibStatisticalMechanics.Transition.tendsto_local_metropolis.{u_2, u_3} {ι : Type u_2}
  {A : Type u_3} [Fintype ι] [DecidableEq ι] [Fintype A] (w : (ι → A) → ℝ)
  (hw : ∀ (x : ι → A), 0 < w x) [Nonempty ι] [Nonempty A] {r : (ι → A) → ℝ} [DecidableEq A]
  (L : PhyslibStatisticalMechanics.Transition (ι → A)) (mass : PhyslibStatisticalMechanics.IsProb w)
  (hr : PhyslibStatisticalMechanics.IsProb r) (symm : ∀ (x y : ι → A), L.prob x y = L.prob y x)
  (moves :
    ∀ (a : ι) (x y : ι → A),
      PhyslibStatisticalMechanics.Transition.agreeOff a x y → 0 < L.prob x y) :
  Filter.Tendsto (fun n => (L.metropolis w hw).step^[n] r) Filter.atTop (nhds w)
```

Hypotheses:

- `hw : ∀ (x : ι → A), 0 < w x`
- `[Nonempty ι]`
- `[Nonempty A]`
- `mass : PhyslibStatisticalMechanics.IsProb w`
- `hr : PhyslibStatisticalMechanics.IsProb r`
- `symm : ∀ (x y : ι → A), L.prob x y = L.prob y x`
- `moves : ∀ (a : ι) (x y : ι → A), PhyslibStatisticalMechanics.Transition.agreeOff a x y → 0 < L.prob x y`

### `PhyslibStatisticalMechanics.Transition.tendsto_site_metropolis_gibbs`

A concrete local proposal draws the new site value uniformly, independently
of the other sites. The Metropolis correction then samples any finite Gibbs law.

```lean
theorem PhyslibStatisticalMechanics.Transition.tendsto_site_metropolis_gibbs.{u_2, u_3} {ι : Type u_2}
  {A : Type u_3} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty ι] [Nonempty A] {r : (ι → A) → ℝ}
  [DecidableEq A] (X : (ι → A) → ℝ) (hr : PhyslibStatisticalMechanics.IsProb r) :
  have L := PhyslibStatisticalMechanics.Transition.heatBath (fun x => 1) ⋯;
  Filter.Tendsto (fun n => (L.metropolis (PhyslibStatisticalMechanics.gibbs X) ⋯).step^[n] r)
    Filter.atTop (nhds (PhyslibStatisticalMechanics.gibbs X))
```

Hypotheses:

- `[Nonempty ι]`
- `[Nonempty A]`
- `hr : PhyslibStatisticalMechanics.IsProb r`
