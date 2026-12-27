# Fourier conduction on an insulated network

Module `PhyslibStatisticalMechanics.Dynamics.HeatConduction`, source [`PhyslibStatisticalMechanics/Dynamics/HeatConduction.lean`](../../../PhyslibStatisticalMechanics/Dynamics/HeatConduction.lean).

Use a finite thermal network with temperature-independent heat capacities.
A symmetric edge conductance includes the conductivity and the contact geometry.
The constitutive law is linear and local. A sum over all ordered pairs visits
each edge twice. The two time-derivative theorems are pointwise consequences
of the semidiscrete heat equation, without assuming a global solution.

### `PhyslibStatisticalMechanics.HeatConduction.power`

Net incoming thermal power at a vertex by Fourier's law.

```lean
def PhyslibStatisticalMechanics.HeatConduction.power.{u_1} {V : Type u_1} [Fintype V] (G : V → V → ℝ)
  (T : V → ℝ) (i : V) : ℝ
```

Definition:

```lean
def power (G : V → V → ℝ) (T : V → ℝ) (i : V) : ℝ :=
  ∑ j, G i j * (T j - T i)
```

### `PhyslibStatisticalMechanics.HeatConduction.weak_form`

Summation by parts on the network.

```lean
theorem PhyslibStatisticalMechanics.HeatConduction.weak_form.{u_1} {V : Type u_1} [Fintype V]
  {G : V → V → ℝ} (sym : ∀ (i j : V), G i j = G j i) (T f : V → ℝ) :
  ∑ i, f i * PhyslibStatisticalMechanics.HeatConduction.power G T i =
    (∑ i, ∑ j, G i j * (f i - f j) * (T j - T i)) / 2
```

Hypotheses:

- `sym : ∀ (i j : V), G i j = G j i`

### `PhyslibStatisticalMechanics.HeatConduction.conservative`

Net power vanishes in the absence of external sources.

```lean
theorem PhyslibStatisticalMechanics.HeatConduction.conservative.{u_1} {V : Type u_1} [Fintype V]
  {G : V → V → ℝ} (sym : ∀ (i j : V), G i j = G j i) (T : V → ℝ) :
  ∑ i, PhyslibStatisticalMechanics.HeatConduction.power G T i = 0
```

Hypotheses:

- `sym : ∀ (i j : V), G i j = G j i`

### `PhyslibStatisticalMechanics.HeatConduction.production`

The entropy production rate expressed using local heat inflows.

```lean
def PhyslibStatisticalMechanics.HeatConduction.production.{u_1} {V : Type u_1} [Fintype V]
  (G : V → V → ℝ) (T : V → ℝ) : ℝ
```

Definition:

```lean
def production (G : V → V → ℝ) (T : V → ℝ) : ℝ := ∑ i, power G T i / T i
```

### `PhyslibStatisticalMechanics.HeatConduction.production_eq`

Each conducting edge produces entropy in proportion to the squared temperature gap.

```lean
theorem PhyslibStatisticalMechanics.HeatConduction.production_eq.{u_1} {V : Type u_1} [Fintype V]
  {G : V → V → ℝ} (sym : ∀ (i j : V), G i j = G j i) {T : V → ℝ} (ht : ∀ (i : V), 0 < T i) :
  PhyslibStatisticalMechanics.HeatConduction.production G T =
    (∑ i, ∑ j, G i j * (T j - T i) ^ 2 / (T i * T j)) / 2
```

Hypotheses:

- `sym : ∀ (i j : V), G i j = G j i`
- `ht : ∀ (i : V), 0 < T i`

### `PhyslibStatisticalMechanics.HeatConduction.production_nonneg`

Non-negative conductances and positive temperatures give non-negative production.

```lean
theorem PhyslibStatisticalMechanics.HeatConduction.production_nonneg.{u_1} {V : Type u_1} [Fintype V]
  {G : V → V → ℝ} (sym : ∀ (i j : V), G i j = G j i) (hg : ∀ (i j : V), 0 ≤ G i j) {T : V → ℝ}
  (ht : ∀ (i : V), 0 < T i) : 0 ≤ PhyslibStatisticalMechanics.HeatConduction.production G T
```

Hypotheses:

- `sym : ∀ (i j : V), G i j = G j i`
- `hg : ∀ (i j : V), 0 ≤ G i j`
- `ht : ∀ (i : V), 0 < T i`

### `PhyslibStatisticalMechanics.HeatConduction.production_zero_iff`

Equilibrium requires equal temperatures on conducting edges. Isolated
components need not have a common temperature.

```lean
theorem PhyslibStatisticalMechanics.HeatConduction.production_zero_iff.{u_1} {V : Type u_1} [Fintype V]
  {G : V → V → ℝ} (sym : ∀ (i j : V), G i j = G j i) (hg : ∀ (i j : V), 0 ≤ G i j) {T : V → ℝ}
  (ht : ∀ (i : V), 0 < T i) :
  PhyslibStatisticalMechanics.HeatConduction.production G T = 0 ↔ ∀ (i j : V), 0 < G i j → T i = T j
```

Hypotheses:

- `sym : ∀ (i j : V), G i j = G j i`
- `hg : ∀ (i j : V), 0 ≤ G i j`
- `ht : ∀ (i : V), 0 < T i`

### `PhyslibStatisticalMechanics.HeatConduction.energy_deriv`

The semidiscrete heat equation with fixed positive heat capacities
preserves total energy at every instant where the equation holds.

```lean
theorem PhyslibStatisticalMechanics.HeatConduction.energy_deriv.{u_1} {V : Type u_1} [Fintype V]
  {G : V → V → ℝ} {C : V → ℝ} {T : ℝ → V → ℝ} {t : ℝ} (sym : ∀ (i j : V), G i j = G j i)
  (hc : ∀ (i : V), 0 < C i)
  (ode :
    ∀ (i : V),
      HasDerivAt (fun s => T s i) (PhyslibStatisticalMechanics.HeatConduction.power G (T t) i / C i)
        t) :
  HasDerivAt (fun s => ∑ i, C i * T s i) 0 t
```

Hypotheses:

- `sym : ∀ (i j : V), G i j = G j i`
- `hc : ∀ (i : V), 0 < C i`
- `ode : ∀ (i : V), HasDerivAt (fun s => T s i) (PhyslibStatisticalMechanics.HeatConduction.power G (T t) i / C i) t`

### `PhyslibStatisticalMechanics.HeatConduction.entropy_deriv`

Differentiating the entropy relative to unit reference temperature
gives the network production rate.

```lean
theorem PhyslibStatisticalMechanics.HeatConduction.entropy_deriv.{u_1} {V : Type u_1} [Fintype V]
  {G : V → V → ℝ} {C : V → ℝ} {T : ℝ → V → ℝ} {t : ℝ} (hc : ∀ (i : V), 0 < C i)
  (ht : ∀ (i : V), 0 < T t i)
  (ode :
    ∀ (i : V),
      HasDerivAt (fun s => T s i) (PhyslibStatisticalMechanics.HeatConduction.power G (T t) i / C i)
        t) :
  HasDerivAt (fun s => ∑ i, C i * Real.log (T s i))
    (PhyslibStatisticalMechanics.HeatConduction.production G (T t)) t
```

Hypotheses:

- `hc : ∀ (i : V), 0 < C i`
- `ht : ∀ (i : V), 0 < T t i`
- `ode : ∀ (i : V), HasDerivAt (fun s => T s i) (PhyslibStatisticalMechanics.HeatConduction.power G (T t) i / C i) t`

### `PhyslibStatisticalMechanics.HeatConduction.step`

Forward Euler for one time step.

```lean
def PhyslibStatisticalMechanics.HeatConduction.step.{u_1} {V : Type u_1} [Fintype V] (G : V → V → ℝ)
  (C T : V → ℝ) (dt : ℝ) (i : V) : ℝ
```

Definition:

```lean
def step (G : V → V → ℝ) (C T : V → ℝ) (dt : ℝ) (i : V) :=
  T i + dt / C i * power G T i
```

### `PhyslibStatisticalMechanics.HeatConduction.step_energy`

Euler steps conserve the capacity-weighted sum even without a step
size restriction. For temperatures this is the total thermal energy.

```lean
theorem PhyslibStatisticalMechanics.HeatConduction.step_energy.{u_1} {V : Type u_1} [Fintype V]
  {G : V → V → ℝ} {C : V → ℝ} (sym : ∀ (i j : V), G i j = G j i) (hc : ∀ (i : V), 0 < C i)
  (T : V → ℝ) (dt : ℝ) :
  ∑ i, C i * PhyslibStatisticalMechanics.HeatConduction.step G C T dt i = ∑ i, C i * T i
```

Hypotheses:

- `sym : ∀ (i j : V), G i j = G j i`
- `hc : ∀ (i : V), 0 < C i`

### `PhyslibStatisticalMechanics.HeatConduction.step_mono`

Euler steps preserve order under the local time step restriction.

```lean
theorem PhyslibStatisticalMechanics.HeatConduction.step_mono.{u_1} {V : Type u_1} [Fintype V]
  {G : V → V → ℝ} {C T U : V → ℝ} {dt : ℝ} (hg : ∀ (i j : V), 0 ≤ G i j) (hc : ∀ (i : V), 0 < C i)
  (hd : 0 ≤ dt) (cfl : ∀ (i : V), dt * ∑ j, G i j ≤ C i) (h : ∀ (j : V), T j ≤ U j) (i : V) :
  PhyslibStatisticalMechanics.HeatConduction.step G C T dt i ≤
    PhyslibStatisticalMechanics.HeatConduction.step G C U dt i
```

Hypotheses:

- `hg : ∀ (i j : V), 0 ≤ G i j`
- `hc : ∀ (i : V), 0 < C i`
- `hd : 0 ≤ dt`
- `cfl : ∀ (i : V), dt * ∑ j, G i j ≤ C i`
- `h : ∀ (j : V), T j ≤ U j`

### `PhyslibStatisticalMechanics.HeatConduction.step_bounds`

If the step exchanges at most the local heat capacity, every new
temperature stays between the old bounds.

```lean
theorem PhyslibStatisticalMechanics.HeatConduction.step_bounds.{u_1} {V : Type u_1} [Fintype V]
  {G : V → V → ℝ} {C T : V → ℝ} {dt a b : ℝ} (hg : ∀ (i j : V), 0 ≤ G i j) (hc : ∀ (i : V), 0 < C i)
  (hd : 0 ≤ dt) (cfl : ∀ (i : V), dt * ∑ j, G i j ≤ C i) (bounds : ∀ (i : V), a ≤ T i ∧ T i ≤ b)
  (i : V) :
  a ≤ PhyslibStatisticalMechanics.HeatConduction.step G C T dt i ∧
    PhyslibStatisticalMechanics.HeatConduction.step G C T dt i ≤ b
```

Hypotheses:

- `hg : ∀ (i j : V), 0 ≤ G i j`
- `hc : ∀ (i : V), 0 < C i`
- `hd : 0 ≤ dt`
- `cfl : ∀ (i : V), dt * ∑ j, G i j ≤ C i`
- `bounds : ∀ (i : V), a ≤ T i ∧ T i ≤ b`

### `PhyslibStatisticalMechanics.HeatConduction.step_entropy`

A stable Euler step starting from positive temperatures leaves every
temperature positive and cannot decrease total entropy.

```lean
theorem PhyslibStatisticalMechanics.HeatConduction.step_entropy.{u_1} {V : Type u_1} [Fintype V]
  {G : V → V → ℝ} {C T : V → ℝ} {dt : ℝ} (sym : ∀ (i j : V), G i j = G j i)
  (hg : ∀ (i j : V), 0 ≤ G i j) (hc : ∀ (i : V), 0 < C i) (hd : 0 ≤ dt)
  (cfl : ∀ (i : V), dt * ∑ j, G i j ≤ C i) (ht : ∀ (i : V), 0 < T i) :
  (∀ (i : V), 0 < PhyslibStatisticalMechanics.HeatConduction.step G C T dt i) ∧
    ∑ i, C i * Real.log (T i) ≤
      ∑ i, C i * Real.log (PhyslibStatisticalMechanics.HeatConduction.step G C T dt i)
```

Hypotheses:

- `sym : ∀ (i j : V), G i j = G j i`
- `hg : ∀ (i j : V), 0 ≤ G i j`
- `hc : ∀ (i : V), 0 < C i`
- `hd : 0 ≤ dt`
- `cfl : ∀ (i : V), dt * ∑ j, G i j ≤ C i`
- `ht : ∀ (i : V), 0 < T i`
