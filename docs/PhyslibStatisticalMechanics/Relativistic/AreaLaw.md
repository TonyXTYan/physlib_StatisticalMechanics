# Schwarzschild entropy and the area law

Module `PhyslibStatisticalMechanics.Relativistic.AreaLaw`, source [`PhyslibStatisticalMechanics/Relativistic/AreaLaw.lean`](../../../PhyslibStatisticalMechanics/Relativistic/AreaLaw.lean).

For the static, uncharged, non-rotating family use Planck units, mass M > 0
and energy M. Combine the temperature selected by Euclidean regularity
with dS = dM/T. The area law solves this differential equation, and any
other differentiable solution differs by a constant. Taking S = A/4 fixes
that constant. This does not count microscopic states.

A separate merger bound assumes initially well-separated holes and a
Schwarzschild remnant, with no extra energy supplied and negligible binding
energy at the initial separation. The classical area inequality is an
**input** to the bound. The geometry of a merger is not modelled.

### `PhyslibStatisticalMechanics.AreaLaw.area`

Horizon area, using the areal radius 2M.

```lean
def PhyslibStatisticalMechanics.AreaLaw.area (M : ℝ) : ℝ
```

Definition:

```lean
def area (M : ℝ) := 4*π*(2*M)^2
```

### `PhyslibStatisticalMechanics.AreaLaw.entropy`

Entropy in units of the Boltzmann constant, with additive constant zero.

```lean
def PhyslibStatisticalMechanics.AreaLaw.entropy (M : ℝ) : ℝ
```

Definition:

```lean
def entropy (M : ℝ) := area M / 4
```

### `PhyslibStatisticalMechanics.AreaLaw.mass`

Energy along the equilibrium family as a function of temperature T > 0.

```lean
def PhyslibStatisticalMechanics.AreaLaw.mass (T : ℝ) : ℝ
```

Definition:

```lean
def mass (T : ℝ) := 1/(8*π*T)
```

### `PhyslibStatisticalMechanics.AreaLaw.capacity`

Heat capacity dM/dT evaluated at mass M.

```lean
def PhyslibStatisticalMechanics.AreaLaw.capacity (M : ℝ) : ℝ
```

Definition:

```lean
def capacity (M : ℝ) := -8*π*M^2
```

### `PhyslibStatisticalMechanics.AreaLaw.entropy_eq`

In Planck units one quarter of the Schwarzschild area equals 4πM².

```lean
theorem PhyslibStatisticalMechanics.AreaLaw.entropy_eq (M : ℝ) :
  PhyslibStatisticalMechanics.AreaLaw.entropy M = 4 * Real.pi * M ^ 2
```

### `PhyslibStatisticalMechanics.AreaLaw.area_deriv`

The area variation multiplied by surface gravity gives the mass
variation after division by 8π.

```lean
theorem PhyslibStatisticalMechanics.AreaLaw.area_deriv {M : ℝ} (hm : 0 < M) :
  HasDerivAt PhyslibStatisticalMechanics.AreaLaw.area
    (8 * Real.pi / PhyslibStatisticalMechanics.Hawking.surfaceGravity M) M
```

Hypotheses:

- `hm : 0 < M`

### `PhyslibStatisticalMechanics.AreaLaw.first_law`

The first law dM = T dS follows for S = A/4 and the regular temperature.

```lean
theorem PhyslibStatisticalMechanics.AreaLaw.first_law {M : ℝ} (hm : 0 < M) :
  HasDerivAt PhyslibStatisticalMechanics.AreaLaw.entropy
    (1 / PhyslibStatisticalMechanics.Hawking.temperature M) M
```

Hypotheses:

- `hm : 0 < M`

### `PhyslibStatisticalMechanics.AreaLaw.unique_up_to_constant`

Conversely, the first law along the positive mass family determines the
entropy up to an additive constant, with no assumed power law for S.

```lean
theorem PhyslibStatisticalMechanics.AreaLaw.unique_up_to_constant {S : ℝ → ℝ}
  (d : ∀ m > 0, HasDerivAt S (1 / PhyslibStatisticalMechanics.Hawking.temperature m) m) :
  ∃ C, ∀ m > 0, S m = PhyslibStatisticalMechanics.AreaLaw.area m / 4 + C
```

Hypotheses:

- `d : ∀ m > 0, HasDerivAt S (1 / PhyslibStatisticalMechanics.Hawking.temperature m) m`

### `PhyslibStatisticalMechanics.AreaLaw.change`

In a change of positive masses the entropy difference is fixed even
if the additive entropy constant has not been chosen.

```lean
theorem PhyslibStatisticalMechanics.AreaLaw.change {M : ℝ} {S : ℝ → ℝ}
  (d : ∀ m > 0, HasDerivAt S (1 / PhyslibStatisticalMechanics.Hawking.temperature m) m) (hm : 0 < M)
  {δ : ℝ} (hf : 0 < M + δ) : S (M + δ) - S M = 4 * Real.pi * δ * (2 * M + δ)
```

Hypotheses:

- `d : ∀ m > 0, HasDerivAt S (1 / PhyslibStatisticalMechanics.Hawking.temperature m) m`
- `hm : 0 < M`
- `hf : 0 < M + δ`

### `PhyslibStatisticalMechanics.AreaLaw.remainder`

Finite mass changes differ from the linear approximation δ/T by
a positive quadratic term, for both accretion and evaporation.

```lean
theorem PhyslibStatisticalMechanics.AreaLaw.remainder {M : ℝ} (hm : 0 < M) {δ : ℝ} (hf : 0 < M + δ)
  (hd : δ ≠ 0) :
  PhyslibStatisticalMechanics.AreaLaw.entropy (M + δ) -
          PhyslibStatisticalMechanics.AreaLaw.entropy M -
        δ / PhyslibStatisticalMechanics.Hawking.temperature M =
      4 * Real.pi * δ ^ 2 ∧
    δ / PhyslibStatisticalMechanics.Hawking.temperature M <
      PhyslibStatisticalMechanics.AreaLaw.entropy (M + δ) -
        PhyslibStatisticalMechanics.AreaLaw.entropy M
```

Hypotheses:

- `hm : 0 < M`
- `hf : 0 < M + δ`
- `hd : δ ≠ 0`

### `PhyslibStatisticalMechanics.AreaLaw.smarr`

The Schwarzschild Smarr relation.

```lean
theorem PhyslibStatisticalMechanics.AreaLaw.smarr {M : ℝ} (hm : 0 < M) :
  2 * PhyslibStatisticalMechanics.Hawking.temperature M *
      PhyslibStatisticalMechanics.AreaLaw.entropy M =
    M
```

Hypotheses:

- `hm : 0 < M`

### `PhyslibStatisticalMechanics.AreaLaw.heat_capacity`

The temperature determines the unique positive mass and the heat
capacity is strictly negative along this family.

```lean
theorem PhyslibStatisticalMechanics.AreaLaw.heat_capacity {M : ℝ} (hm : 0 < M) :
  PhyslibStatisticalMechanics.AreaLaw.mass (PhyslibStatisticalMechanics.Hawking.temperature M) = M ∧
    HasDerivAt PhyslibStatisticalMechanics.AreaLaw.mass
        (PhyslibStatisticalMechanics.AreaLaw.capacity M)
        (PhyslibStatisticalMechanics.Hawking.temperature M) ∧
      PhyslibStatisticalMechanics.AreaLaw.capacity M =
          -2 * PhyslibStatisticalMechanics.AreaLaw.entropy M ∧
        PhyslibStatisticalMechanics.AreaLaw.capacity M < 0
```

Hypotheses:

- `hm : 0 < M`

### `PhyslibStatisticalMechanics.AreaLaw.colder`

Higher mass means lower temperature at infinity.

```lean
theorem PhyslibStatisticalMechanics.AreaLaw.colder {M N : ℝ} (hm : 0 < M) (hmn : M < N) :
  PhyslibStatisticalMechanics.Hawking.temperature N <
    PhyslibStatisticalMechanics.Hawking.temperature M
```

Hypotheses:

- `hm : 0 < M`
- `hmn : M < N`

### `PhyslibStatisticalMechanics.AreaLaw.equal_mass_minimum`

For two holes with fixed total mass, equal mass sharing minimises
their summed entropy. Moving a small amount of mass from the cooler to
the hotter member is thus thermodynamically disfavoured.

```lean
theorem PhyslibStatisticalMechanics.AreaLaw.equal_mass_minimum (M N : ℝ) :
  PhyslibStatisticalMechanics.AreaLaw.entropy M + PhyslibStatisticalMechanics.AreaLaw.entropy N -
      2 * PhyslibStatisticalMechanics.AreaLaw.entropy ((M + N) / 2) =
    2 * Real.pi * (M - N) ^ 2
```

### `PhyslibStatisticalMechanics.AreaLaw.merger_iff`

The area inequality is equivalent to this square-root lower bound on
the remnant mass.

```lean
theorem PhyslibStatisticalMechanics.AreaLaw.merger_iff {M N m : ℝ} (hf : 0 ≤ m) :
  PhyslibStatisticalMechanics.AreaLaw.area M + PhyslibStatisticalMechanics.AreaLaw.area N ≤
      PhyslibStatisticalMechanics.AreaLaw.area m ↔
    √(M ^ 2 + N ^ 2) ≤ m
```

Hypotheses:

- `hf : 0 ≤ m`

### `PhyslibStatisticalMechanics.AreaLaw.radiated_bound`

The radiated fraction cannot exceed 1 − 1/√2. The first bound
retains the actual mass ratio and is stronger for unequal holes.

```lean
theorem PhyslibStatisticalMechanics.AreaLaw.radiated_bound {M N E : ℝ} (hm : 0 < M) (hn : 0 < N)
  (hf : 0 ≤ M + N - E)
  (harea :
    PhyslibStatisticalMechanics.AreaLaw.area M + PhyslibStatisticalMechanics.AreaLaw.area N ≤
      PhyslibStatisticalMechanics.AreaLaw.area (M + N - E)) :
  E / (M + N) ≤ 1 - √(M ^ 2 + N ^ 2) / (M + N) ∧ 1 - √(M ^ 2 + N ^ 2) / (M + N) ≤ 1 - 1 / √2
```

Hypotheses:

- `hm : 0 < M`
- `hn : 0 < N`
- `hf : 0 ≤ M + N - E`
- `harea : PhyslibStatisticalMechanics.AreaLaw.area M + PhyslibStatisticalMechanics.AreaLaw.area N ≤ PhyslibStatisticalMechanics.AreaLaw.area (M + N - E)`
