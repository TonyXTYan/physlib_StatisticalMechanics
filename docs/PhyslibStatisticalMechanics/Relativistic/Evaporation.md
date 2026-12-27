# A quasi-static evaporation model with a positive cut-off

Module `PhyslibStatisticalMechanics.Relativistic.Evaporation`, source [`PhyslibStatisticalMechanics/Relativistic/Evaporation.lean`](../../../PhyslibStatisticalMechanics/Relativistic/Evaporation.lean).

Use Planck units. The model prescribes an outward luminosity α/M² at
infinity with constant α > 0, and no incoming energy. This is a distinct
physical assumption from the static equilibrium calculation. It uses the
instantaneous Schwarzschild temperature but describes mass loss.

The analytic solution is unique while the mass is positive. Stop at a
specified mass m strictly between zero and the initial mass. All endpoint
powers are evaluated from that positive-mass solution. There is no prediction
of complete evaporation or of physics below the cut-off.

For the ideal photon example assume a perfect blackbody of horizon area
radiating at the temperature at infinity. This deliberately omits greybody
factors, species thresholds and the variation of the emission coefficient.

### `PhyslibStatisticalMechanics.Evaporation.power`

Prescribed outward luminosity at mass M.

```lean
def PhyslibStatisticalMechanics.Evaporation.power (α M : ℝ) : ℝ
```

Definition:

```lean
def power (α M : ℝ) : ℝ := α / M^2
```

### `PhyslibStatisticalMechanics.Evaporation.lifetime`

Time to fall from initial mass M to a positive cut-off m < M.

```lean
def PhyslibStatisticalMechanics.Evaporation.lifetime (M m α : ℝ) : ℝ
```

Definition:

```lean
def lifetime (M m α : ℝ) : ℝ := (M^3 - m^3) / (3*α)
```

### `PhyslibStatisticalMechanics.Evaporation.massAt`

Explicit positive-mass solution, used only while the radicand is positive.

```lean
def PhyslibStatisticalMechanics.Evaporation.massAt (M α t : ℝ) : ℝ
```

Definition:

```lean
def massAt (M α t : ℝ) : ℝ := (M^3 - 3*α*t)^((3 : ℝ)⁻¹)
```

### `PhyslibStatisticalMechanics.Evaporation.photonCoefficient`

The photon-only blackbody coefficient.

```lean
def PhyslibStatisticalMechanics.Evaporation.photonCoefficient : ℝ
```

Definition:

```lean
def photonCoefficient : ℝ := 1/(15360*π)
```

### `PhyslibStatisticalMechanics.Evaporation.blackbody`

The Planck spectrum integrated over ordinary frequency and outward
angles gives the stated luminosity. Here ℏ = 1, so h = 2π.

```lean
theorem PhyslibStatisticalMechanics.Evaporation.blackbody {M : ℝ} (hM : 0 < M) :
  PhyslibStatisticalMechanics.AreaLaw.area M *
      ((∫ (u : ℝ) in 0..1, 1 * u / 2) *
        ∫ (ν : ℝ) in Set.Ioi 0,
          PhyslibStatisticalMechanics.Radiation.spectrum 1 (2 * Real.pi) 1
            (PhyslibStatisticalMechanics.Hawking.temperature M) ν) =
    PhyslibStatisticalMechanics.Evaporation.power
      PhyslibStatisticalMechanics.Evaporation.photonCoefficient M
```

Hypotheses:

- `hM : 0 < M`

### `PhyslibStatisticalMechanics.Evaporation.lifetime_pos`

Reaching a strictly smaller positive cut-off takes positive time for α > 0.

```lean
theorem PhyslibStatisticalMechanics.Evaporation.lifetime_pos {M m α : ℝ} (hm : 0 < m) (hlt : m < M)
  (ha : 0 < α) : 0 < PhyslibStatisticalMechanics.Evaporation.lifetime M m α
```

Hypotheses:

- `hm : 0 < m`
- `hlt : m < M`
- `ha : 0 < α`

### `PhyslibStatisticalMechanics.Evaporation.safe`

No pole occurs on the allowed closed interval, including at the cut-off.

```lean
theorem PhyslibStatisticalMechanics.Evaporation.safe {M m α t : ℝ} (hm : 0 < m) (ha : 0 < α)
  (ht : t ≤ PhyslibStatisticalMechanics.Evaporation.lifetime M m α) : 0 < M ^ 3 - 3 * α * t
```

Hypotheses:

- `hm : 0 < m`
- `ha : 0 < α`
- `ht : t ≤ PhyslibStatisticalMechanics.Evaporation.lifetime M m α`

### `PhyslibStatisticalMechanics.Evaporation.cubic`

Cubing the solution gives a linear function of time.

```lean
theorem PhyslibStatisticalMechanics.Evaporation.cubic {M α t : ℝ} (h : 0 < M ^ 3 - 3 * α * t) :
  0 < PhyslibStatisticalMechanics.Evaporation.massAt M α t ∧
    PhyslibStatisticalMechanics.Evaporation.massAt M α t ^ 3 = M ^ 3 - 3 * α * t
```

Hypotheses:

- `h : 0 < M ^ 3 - 3 * α * t`

### `PhyslibStatisticalMechanics.Evaporation.solves`

The explicit solution satisfies energy balance with the prescribed
outward power. At the cut-off this derivative supplies the left derivative.

```lean
theorem PhyslibStatisticalMechanics.Evaporation.solves {M α t : ℝ} (h : 0 < M ^ 3 - 3 * α * t) :
  HasDerivAt (PhyslibStatisticalMechanics.Evaporation.massAt M α)
    (-PhyslibStatisticalMechanics.Evaporation.power α
        (PhyslibStatisticalMechanics.Evaporation.massAt M α t))
    t
```

Hypotheses:

- `h : 0 < M ^ 3 - 3 * α * t`

### `PhyslibStatisticalMechanics.Evaporation.endpoints`

Start at the specified mass and reach the specified cut-off exactly.

```lean
theorem PhyslibStatisticalMechanics.Evaporation.endpoints {M m α : ℝ} (hm : 0 < m) (hlt : m < M)
  (ha : 0 < α) :
  PhyslibStatisticalMechanics.Evaporation.massAt M α 0 = M ∧
    PhyslibStatisticalMechanics.Evaporation.massAt M α
        (PhyslibStatisticalMechanics.Evaporation.lifetime M m α) =
      m
```

Hypotheses:

- `hm : 0 < m`
- `hlt : m < M`
- `ha : 0 < α`

### `PhyslibStatisticalMechanics.Evaporation.invariant`

Along any positive solution, M(t)³ + 3αt is constant. Only continuity
is required at the final instant.

```lean
theorem PhyslibStatisticalMechanics.Evaporation.invariant {α t : ℝ} {x : ℝ → ℝ} (ht : 0 ≤ t)
  (hc : ContinuousOn x (Set.Icc 0 t)) (hp : ∀ s ∈ Set.Ico 0 t, 0 < x s)
  (d : ∀ s ∈ Set.Ico 0 t, HasDerivAt x (-PhyslibStatisticalMechanics.Evaporation.power α (x s)) s) :
  x t ^ 3 = x 0 ^ 3 - 3 * α * t
```

Hypotheses:

- `ht : 0 ≤ t`
- `hc : ContinuousOn x (Set.Icc 0 t)`
- `hp : ∀ s ∈ Set.Ico 0 t, 0 < x s`
- `d : ∀ s ∈ Set.Ico 0 t, HasDerivAt x (-PhyslibStatisticalMechanics.Evaporation.power α (x s)) s`

### `PhyslibStatisticalMechanics.Evaporation.unique`

The mass at the end of any interval is unique.

```lean
theorem PhyslibStatisticalMechanics.Evaporation.unique {α t : ℝ} {x : ℝ → ℝ} (ht : 0 ≤ t)
  (hc : ContinuousOn x (Set.Icc 0 t)) (hp : ∀ s ∈ Set.Icc 0 t, 0 < x s)
  (d : ∀ s ∈ Set.Ico 0 t, HasDerivAt x (-PhyslibStatisticalMechanics.Evaporation.power α (x s)) s) :
  x t = PhyslibStatisticalMechanics.Evaporation.massAt (x 0) α t
```

Hypotheses:

- `ht : 0 ≤ t`
- `hc : ContinuousOn x (Set.Icc 0 t)`
- `hp : ∀ s ∈ Set.Icc 0 t, 0 < x s`
- `d : ∀ s ∈ Set.Ico 0 t, HasDerivAt x (-PhyslibStatisticalMechanics.Evaporation.power α (x s)) s`

### `PhyslibStatisticalMechanics.Evaporation.decreasing`

Mass strictly decreases on the entire allowed interval, so the cut-off
is reached for the first time at the stated lifetime.

```lean
theorem PhyslibStatisticalMechanics.Evaporation.decreasing {M m α : ℝ} (hm : 0 < m) (ha : 0 < α) :
  StrictAntiOn (PhyslibStatisticalMechanics.Evaporation.massAt M α)
    (Set.Icc 0 (PhyslibStatisticalMechanics.Evaporation.lifetime M m α))
```

Hypotheses:

- `hm : 0 < m`
- `ha : 0 < α`

### `PhyslibStatisticalMechanics.Evaporation.heating`

Temperature and luminosity both increase as the mass decreases.

```lean
theorem PhyslibStatisticalMechanics.Evaporation.heating {M m α t : ℝ} (hm : 0 < m) (ha : 0 < α) {s : ℝ}
  (hs : s ∈ Set.Icc 0 (PhyslibStatisticalMechanics.Evaporation.lifetime M m α))
  (ht : t ∈ Set.Icc 0 (PhyslibStatisticalMechanics.Evaporation.lifetime M m α)) (hst : s < t) :
  PhyslibStatisticalMechanics.Hawking.temperature
        (PhyslibStatisticalMechanics.Evaporation.massAt M α s) <
      PhyslibStatisticalMechanics.Hawking.temperature
        (PhyslibStatisticalMechanics.Evaporation.massAt M α t) ∧
    PhyslibStatisticalMechanics.Evaporation.power α
        (PhyslibStatisticalMechanics.Evaporation.massAt M α s) <
      PhyslibStatisticalMechanics.Evaporation.power α
        (PhyslibStatisticalMechanics.Evaporation.massAt M α t)
```

Hypotheses:

- `hm : 0 < m`
- `ha : 0 < α`
- `hs : s ∈ Set.Icc 0 (PhyslibStatisticalMechanics.Evaporation.lifetime M m α)`
- `ht : t ∈ Set.Icc 0 (PhyslibStatisticalMechanics.Evaporation.lifetime M m α)`
- `hst : s < t`

### `PhyslibStatisticalMechanics.Evaporation.fraction`

At any time fraction in [0,1] the cube of the mass interpolates
linearly. The remaining lifetime has the complementary fraction.

```lean
theorem PhyslibStatisticalMechanics.Evaporation.fraction {M m α f : ℝ} (hm : 0 < m) (hlt : m < M)
  (ha : 0 < α) (hf : f ∈ Set.Icc 0 1) :
  have τ := PhyslibStatisticalMechanics.Evaporation.lifetime M m α;
  have x := PhyslibStatisticalMechanics.Evaporation.massAt M α (f * τ);
  x = ((1 - f) * M ^ 3 + f * m ^ 3) ^ 3⁻¹ ∧
    PhyslibStatisticalMechanics.Evaporation.lifetime x m α = (1 - f) * τ
```

Hypotheses:

- `hm : 0 < m`
- `hlt : m < M`
- `ha : 0 < α`
- `hf : f ∈ Set.Icc 0 1`

### `PhyslibStatisticalMechanics.Evaporation.emitted`

The total energy radiated to infinity equals the loss of mass.

```lean
theorem PhyslibStatisticalMechanics.Evaporation.emitted {M m α t : ℝ} (hm : 0 < m) (hlt : m < M)
  (ha : 0 < α) (ht : t ∈ Set.Icc 0 (PhyslibStatisticalMechanics.Evaporation.lifetime M m α)) :
  ∫ (s : ℝ) in 0..t,
      PhyslibStatisticalMechanics.Evaporation.power α
        (PhyslibStatisticalMechanics.Evaporation.massAt M α s) =
    M - PhyslibStatisticalMechanics.Evaporation.massAt M α t
```

Hypotheses:

- `hm : 0 < m`
- `hlt : m < M`
- `ha : 0 < α`
- `ht : t ∈ Set.Icc 0 (PhyslibStatisticalMechanics.Evaporation.lifetime M m α)`

### `PhyslibStatisticalMechanics.Evaporation.entropy_rate`

The horizon loses entropy at a rate equal to minus the outward power
divided by the instantaneous temperature.

```lean
theorem PhyslibStatisticalMechanics.Evaporation.entropy_rate {M α t : ℝ} (h : 0 < M ^ 3 - 3 * α * t) :
  HasDerivAt
    (fun s =>
      PhyslibStatisticalMechanics.AreaLaw.entropy
        (PhyslibStatisticalMechanics.Evaporation.massAt M α s))
    (-(PhyslibStatisticalMechanics.Evaporation.power α
          (PhyslibStatisticalMechanics.Evaporation.massAt M α t) /
        PhyslibStatisticalMechanics.Hawking.temperature
          (PhyslibStatisticalMechanics.Evaporation.massAt M α t)))
    t
```

Hypotheses:

- `h : 0 < M ^ 3 - 3 * α * t`

### `PhyslibStatisticalMechanics.Evaporation.net_entropy`

For ideal photon emission, assume the outgoing entropy current is
4P/(3T) with no incoming flux or correlations. The net coarse-grained
entropy then increases at P/(3T). This is not a statement about the
fine-grained entropy of the complete quantum state.

```lean
theorem PhyslibStatisticalMechanics.Evaporation.net_entropy {M α t : ℝ} {S : ℝ → ℝ} (ha : 0 < α)
  (h : 0 < M ^ 3 - 3 * α * t)
  (d :
    HasDerivAt S
      (4 *
          PhyslibStatisticalMechanics.Evaporation.power α
            (PhyslibStatisticalMechanics.Evaporation.massAt M α t) /
        (3 *
          PhyslibStatisticalMechanics.Hawking.temperature
            (PhyslibStatisticalMechanics.Evaporation.massAt M α t)))
      t) :
  have σ :=
    PhyslibStatisticalMechanics.Evaporation.power α
        (PhyslibStatisticalMechanics.Evaporation.massAt M α t) /
      (3 *
        PhyslibStatisticalMechanics.Hawking.temperature
          (PhyslibStatisticalMechanics.Evaporation.massAt M α t));
  HasDerivAt
      (fun s =>
        PhyslibStatisticalMechanics.AreaLaw.entropy
            (PhyslibStatisticalMechanics.Evaporation.massAt M α s) +
          S s)
      σ t ∧
    0 < σ
```

Hypotheses:

- `ha : 0 < α`
- `h : 0 < M ^ 3 - 3 * α * t`
- `d : HasDerivAt S (4 * PhyslibStatisticalMechanics.Evaporation.power α (PhyslibStatisticalMechanics.Evaporation.massAt M α t) / (3 * PhyslibStatisticalMechanics.Hawking.temperature (PhyslibStatisticalMechanics.Evaporation.massAt M α t))) t`
