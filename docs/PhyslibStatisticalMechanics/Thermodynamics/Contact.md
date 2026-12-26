# Temperature and equilibrium of two Einstein solids

Module `PhyslibStatisticalMechanics.Thermodynamics.Contact`, source [`PhyslibStatisticalMechanics/Thermodynamics/Contact.lean`](../../../PhyslibStatisticalMechanics/Thermodynamics/Contact.lean).

Use the common oscillator quantum as the unit of energy. The smooth entropy function
agrees with the limit in `entropy_limit` at positive integer mode and energy densities.
Its derivative also equals the exact backward difference of the finite shell entropy
there. In the bulk model the densities can be arbitrary positive real numbers.

At fixed total energy we call a split an equilibrium if it maximises the sum of the
two entropies over positive splits. For bodies with negligible interaction energy
and no work or particle exchange, this occurs precisely at equal temperature. The
maximum is unique. The sign of the initial entropy slope describes the favourable
direction of heat transfer. Selecting that direction dynamically is a physical input.

### `PhyslibStatisticalMechanics.Einstein.beta_pos`

The entropy slope is positive at positive mode and energy densities.

```lean
theorem PhyslibStatisticalMechanics.Einstein.beta_pos {n u : ℝ} (hn : 0 < n) (hu : 0 < u) :
  0 < PhyslibStatisticalMechanics.Einstein.beta n u
```

Hypotheses:

- `hn : 0 < n`
- `hu : 0 < u`

### `PhyslibStatisticalMechanics.Einstein.temperature`

The temperature inferred from the occupation `u/n`, in Physlib's units.

```lean
def PhyslibStatisticalMechanics.Einstein.temperature (kB : BoltzmannConstant) (n u : ℝ) : Temperature
```

Definition:

```lean
def temperature (kB : BoltzmannConstant) (n u : ℝ) : Temperature :=
  Temperature.ofβ kB (beta n u).toNNReal
```

### `PhyslibStatisticalMechanics.Einstein.temperature_beta`

Physlib's inverse temperature agrees with the slope of the dimensionless entropy.

```lean
theorem PhyslibStatisticalMechanics.Einstein.temperature_beta {n u : ℝ} (kB : BoltzmannConstant)
  (hn : 0 < n) (hu : 0 < u) :
  ↑(Temperature.β kB (PhyslibStatisticalMechanics.Einstein.temperature kB n u)) =
    PhyslibStatisticalMechanics.Einstein.beta n u
```

Hypotheses:

- `hn : 0 < n`
- `hu : 0 < u`

### `PhyslibStatisticalMechanics.Einstein.temperature_pos`

Positive mode and energy densities give a positive absolute temperature.

```lean
theorem PhyslibStatisticalMechanics.Einstein.temperature_pos {n u : ℝ} (kB : BoltzmannConstant) (hn : 0 < n)
  (hu : 0 < u) : 0 < (PhyslibStatisticalMechanics.Einstein.temperature kB n u).toReal
```

Hypotheses:

- `hn : 0 < n`
- `hu : 0 < u`

### `PhyslibStatisticalMechanics.Einstein.hasDerivAt_bulkEntropy`

The derivative of entropy measured in units of `kB` is the inverse temperature.

```lean
theorem PhyslibStatisticalMechanics.Einstein.hasDerivAt_bulkEntropy {n u : ℝ} (hn : 0 < n) (hu : 0 < u) :
  HasDerivAt (PhyslibStatisticalMechanics.Einstein.bulkEntropy n)
    (PhyslibStatisticalMechanics.Einstein.beta n u) u
```

Hypotheses:

- `hn : 0 < n`
- `hu : 0 < u`

### `PhyslibStatisticalMechanics.Einstein.hasDerivAt_entropy`

Holding the number of modes fixed, the entropy in physical units obeys
`dS/dU = 1/T`. Here both energy and `kB` use the common oscillator quantum.

```lean
theorem PhyslibStatisticalMechanics.Einstein.hasDerivAt_entropy {n u : ℝ} (kB : BoltzmannConstant)
  (hn : 0 < n) (hu : 0 < u) :
  HasDerivAt (fun x => kB.val * PhyslibStatisticalMechanics.Einstein.bulkEntropy n x)
    (1 / (PhyslibStatisticalMechanics.Einstein.temperature kB n u).toReal) u
```

Hypotheses:

- `hn : 0 < n`
- `hu : 0 < u`

### `PhyslibStatisticalMechanics.Einstein.transfer_derivative`

Move heat from the first body to the second. At zero transfer the
entropy slope is `1/T₂ - 1/T₁`, positive if the first body is hotter.

```lean
theorem PhyslibStatisticalMechanics.Einstein.transfer_derivative {n m u v : ℝ} (kB : BoltzmannConstant)
  (hn : 0 < n) (hu : 0 < u) (hm : 0 < m) (hv : 0 < v) :
  HasDerivAt
    (fun x =>
      kB.val * PhyslibStatisticalMechanics.Einstein.bulkEntropy n (u - x) +
        kB.val * PhyslibStatisticalMechanics.Einstein.bulkEntropy m (v + x))
    (1 / (PhyslibStatisticalMechanics.Einstein.temperature kB m v).toReal -
      1 / (PhyslibStatisticalMechanics.Einstein.temperature kB n u).toReal)
    0
```

Hypotheses:

- `hn : 0 < n`
- `hu : 0 < u`
- `hm : 0 < m`
- `hv : 0 < v`

### `PhyslibStatisticalMechanics.Einstein.transfer_deriv_pos`

When the donor is hotter, the slope for a transfer to the receiver is positive.

```lean
theorem PhyslibStatisticalMechanics.Einstein.transfer_deriv_pos {n m u v : ℝ} (kB : BoltzmannConstant)
  (hn : 0 < n) (hu : 0 < u) (hm : 0 < m) (hv : 0 < v)
  (hot :
    (PhyslibStatisticalMechanics.Einstein.temperature kB m v).toReal <
      (PhyslibStatisticalMechanics.Einstein.temperature kB n u).toReal) :
  0 <
    deriv
      (fun x =>
        kB.val * PhyslibStatisticalMechanics.Einstein.bulkEntropy n (u - x) +
          kB.val * PhyslibStatisticalMechanics.Einstein.bulkEntropy m (v + x))
      0
```

Hypotheses:

- `hn : 0 < n`
- `hu : 0 < u`
- `hm : 0 < m`
- `hv : 0 < v`
- `hot : (PhyslibStatisticalMechanics.Einstein.temperature kB m v).toReal < (PhyslibStatisticalMechanics.Einstein.temperature kB n u).toReal`

### `PhyslibStatisticalMechanics.Einstein.InEquilibrium`

A split of the conserved energy maximises the joint entropy among positive splits.
Use energies in quanta and entropies in units of `kB`.

```lean
def PhyslibStatisticalMechanics.Einstein.InEquilibrium (n u m v : ℝ) : Prop
```

Definition:

```lean
def InEquilibrium (n u m v : ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → a + b = u + v →
    bulkEntropy n a + bulkEntropy m b ≤ bulkEntropy n u + bulkEntropy m v
```

### `PhyslibStatisticalMechanics.Einstein.entropy_lt_tangent`

At fixed mode density the entropy lies strictly below its tangent away from
the point of contact.

```lean
theorem PhyslibStatisticalMechanics.Einstein.entropy_lt_tangent {n u w : ℝ} (hn : 0 < n) (hu : 0 < u)
  (hw : 0 < w) (hne : w ≠ u) :
  PhyslibStatisticalMechanics.Einstein.bulkEntropy n w <
    PhyslibStatisticalMechanics.Einstein.bulkEntropy n u +
      PhyslibStatisticalMechanics.Einstein.beta n u * (w - u)
```

Hypotheses:

- `hn : 0 < n`
- `hu : 0 < u`
- `hw : 0 < w`
- `hne : w ≠ u`

### `PhyslibStatisticalMechanics.Einstein.strict_maximum`

At equal inverse temperatures each other positive split has strictly less entropy.

```lean
theorem PhyslibStatisticalMechanics.Einstein.strict_maximum {n m u v : ℝ} (hn : 0 < n) (hu : 0 < u)
  (hm : 0 < m) (hv : 0 < v)
  (he :
    PhyslibStatisticalMechanics.Einstein.beta n u = PhyslibStatisticalMechanics.Einstein.beta m v)
  {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : a + b = u + v) (hne : a ≠ u) :
  PhyslibStatisticalMechanics.Einstein.bulkEntropy n a +
      PhyslibStatisticalMechanics.Einstein.bulkEntropy m b <
    PhyslibStatisticalMechanics.Einstein.bulkEntropy n u +
      PhyslibStatisticalMechanics.Einstein.bulkEntropy m v
```

Hypotheses:

- `hn : 0 < n`
- `hu : 0 < u`
- `hm : 0 < m`
- `hv : 0 < v`
- `he : PhyslibStatisticalMechanics.Einstein.beta n u = PhyslibStatisticalMechanics.Einstein.beta m v`
- `ha : 0 < a`
- `hb : 0 < b`
- `hs : a + b = u + v`
- `hne : a ≠ u`

### `PhyslibStatisticalMechanics.Einstein.inEquilibrium_iff_beta`

An interior split maximises total entropy exactly when both slopes coincide.

```lean
theorem PhyslibStatisticalMechanics.Einstein.inEquilibrium_iff_beta {n m u v : ℝ} (hn : 0 < n) (hu : 0 < u)
  (hm : 0 < m) (hv : 0 < v) :
  PhyslibStatisticalMechanics.Einstein.InEquilibrium n u m v ↔
    PhyslibStatisticalMechanics.Einstein.beta n u = PhyslibStatisticalMechanics.Einstein.beta m v
```

Hypotheses:

- `hn : 0 < n`
- `hu : 0 < u`
- `hm : 0 < m`
- `hv : 0 < v`

### `PhyslibStatisticalMechanics.Einstein.proportional_split`

For fixed total energy `w`, sharing in proportion to the mode densities gives
an equilibrium. By `strict_maximum` every other positive split is worse.

```lean
theorem PhyslibStatisticalMechanics.Einstein.proportional_split {n m w : ℝ} (hn : 0 < n) (hm : 0 < m)
  (hw : 0 < w) :
  PhyslibStatisticalMechanics.Einstein.InEquilibrium n (n * w / (n + m)) m (m * w / (n + m))
```

Hypotheses:

- `hn : 0 < n`
- `hm : 0 < m`
- `hw : 0 < w`

### `PhyslibStatisticalMechanics.Einstein.existsUnique_equilibrium`

A positive energy budget admits exactly one positive equilibrium split.

```lean
theorem PhyslibStatisticalMechanics.Einstein.existsUnique_equilibrium {n m w : ℝ} (hn : 0 < n) (hm : 0 < m)
  (hw : 0 < w) :
  ∃! a, a ∈ Set.Ioo 0 w ∧ PhyslibStatisticalMechanics.Einstein.InEquilibrium n a m (w - a)
```

Hypotheses:

- `hn : 0 < n`
- `hm : 0 < m`
- `hw : 0 < w`

### `PhyslibStatisticalMechanics.Einstein.inEquilibrium_iff_temperature`

The equilibrium criterion is equality of temperatures.

```lean
theorem PhyslibStatisticalMechanics.Einstein.inEquilibrium_iff_temperature {n m u v : ℝ}
  (kB : BoltzmannConstant) (hn : 0 < n) (hu : 0 < u) (hm : 0 < m) (hv : 0 < v) :
  PhyslibStatisticalMechanics.Einstein.InEquilibrium n u m v ↔
    PhyslibStatisticalMechanics.Einstein.temperature kB n u =
      PhyslibStatisticalMechanics.Einstein.temperature kB m v
```

Hypotheses:

- `hn : 0 < n`
- `hu : 0 < u`
- `hm : 0 < m`
- `hv : 0 < v`

### `PhyslibStatisticalMechanics.Einstein.zeroth_law`

Zeroth law for this equilibrium criterion.

```lean
theorem PhyslibStatisticalMechanics.Einstein.zeroth_law {n m r u v w : ℝ} (hn : 0 < n) (hu : 0 < u)
  (hm : 0 < m) (hv : 0 < v) (hr : 0 < r) (hw : 0 < w)
  (h₁ : PhyslibStatisticalMechanics.Einstein.InEquilibrium n u m v)
  (h₂ : PhyslibStatisticalMechanics.Einstein.InEquilibrium m v r w) :
  PhyslibStatisticalMechanics.Einstein.InEquilibrium n u r w
```

Hypotheses:

- `hn : 0 < n`
- `hu : 0 < u`
- `hm : 0 < m`
- `hv : 0 < v`
- `hr : 0 < r`
- `hw : 0 < w`
- `h₁ : PhyslibStatisticalMechanics.Einstein.InEquilibrium n u m v`
- `h₂ : PhyslibStatisticalMechanics.Einstein.InEquilibrium m v r w`
