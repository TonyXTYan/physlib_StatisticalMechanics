# Diffusion and linear mobility on a line

Module `PhyslibStatisticalMechanics.Dynamics.Diffusion`, source [`PhyslibStatisticalMechanics/Dynamics/Diffusion.lean`](../../../PhyslibStatisticalMechanics/Dynamics/Diffusion.lean).

A walker jumps independently at fixed time intervals, with step length a
and forward probability p. Recursion conditions on the first jump and hence
defines expectations of arbitrary functions on the finite set of reachable
positions. The first two moments follow without a Gaussian approximation.

For a constant force we prescribe the ratio of the two jump probabilities
by local detailed balance. The zero-force derivative of the exact drift
velocity gives the mobility. Thermal energy θ is Boltzmann's constant times
absolute temperature. These statements concern the lattice model itself,
without taking a continuum limit.

### `PhyslibStatisticalMechanics.Diffusion.walk`

Expected value of f after n steps, starting at x.

```lean
def PhyslibStatisticalMechanics.Diffusion.walk (p a : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
```

Definition:

```lean
def walk (p a : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => f x
  | n+1, x => p * walk p a f n (x+a) + (1-p) * walk p a f n (x-a)
```

### `PhyslibStatisticalMechanics.Diffusion.walk_const`

Constant observables are preserved, in particular total probability is one.

```lean
theorem PhyslibStatisticalMechanics.Diffusion.walk_const (p a c : ℝ) (n : ℕ) (x : ℝ) :
  PhyslibStatisticalMechanics.Diffusion.walk p a (fun x => c) n x = c
```

### `PhyslibStatisticalMechanics.Diffusion.walk_nonneg`

Non-negative observables have non-negative expectations.

```lean
theorem PhyslibStatisticalMechanics.Diffusion.walk_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (a : ℝ)
  {f : ℝ → ℝ} (hf : ∀ (x : ℝ), 0 ≤ f x) (n : ℕ) (x : ℝ) :
  0 ≤ PhyslibStatisticalMechanics.Diffusion.walk p a f n x
```

Hypotheses:

- `hp : 0 ≤ p`
- `hp' : p ≤ 1`
- `hf : ∀ (x : ℝ), 0 ≤ f x`

### `PhyslibStatisticalMechanics.Diffusion.increment`

Expected displacement per step.

```lean
def PhyslibStatisticalMechanics.Diffusion.increment (p a : ℝ) : ℝ
```

Definition:

```lean
def increment (p a : ℝ) := a * (2*p-1)
```

### `PhyslibStatisticalMechanics.Diffusion.walk_mean`

Mean position including any initial offset.

```lean
theorem PhyslibStatisticalMechanics.Diffusion.walk_mean (p a : ℝ) (n : ℕ) (x : ℝ) :
  PhyslibStatisticalMechanics.Diffusion.walk p a id n x =
    x + ↑n * PhyslibStatisticalMechanics.Diffusion.increment p a
```

### `PhyslibStatisticalMechanics.Diffusion.walk_square`

The second moment about any fixed reference point is a diffusive term
plus the squared displacement of the mean from that reference point.

```lean
theorem PhyslibStatisticalMechanics.Diffusion.walk_square (p a : ℝ) (n : ℕ) (x b : ℝ) :
  PhyslibStatisticalMechanics.Diffusion.walk p a (fun y => (y - b) ^ 2) n x =
    4 * ↑n * p * (1 - p) * a ^ 2 +
      (x + ↑n * PhyslibStatisticalMechanics.Diffusion.increment p a - b) ^ 2
```

### `PhyslibStatisticalMechanics.Diffusion.walk_variance`

The variance grows linearly even under bias.

```lean
theorem PhyslibStatisticalMechanics.Diffusion.walk_variance (p a : ℝ) (n : ℕ) (x : ℝ) :
  PhyslibStatisticalMechanics.Diffusion.walk p a
      (fun y => (y - PhyslibStatisticalMechanics.Diffusion.walk p a id n x) ^ 2) n x =
    4 * ↑n * p * (1 - p) * a ^ 2
```

### `PhyslibStatisticalMechanics.Diffusion.coefficient`

Zero-field diffusion coefficient for a step interval dt.

```lean
def PhyslibStatisticalMechanics.Diffusion.coefficient (a dt : ℝ) : ℝ
```

Definition:

```lean
def coefficient (a dt : ℝ) := a^2 / (2*dt)
```

### `PhyslibStatisticalMechanics.Diffusion.heat_equation`

The unbiased averaging kernel obeys the discrete heat equation.
Its coefficient agrees with the one from mean square displacement.

```lean
theorem PhyslibStatisticalMechanics.Diffusion.heat_equation {a dt : ℝ} (ha : 0 < a) (hd : 0 < dt)
  (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
  (PhyslibStatisticalMechanics.Diffusion.walk (1 / 2) a f (n + 1) x -
        PhyslibStatisticalMechanics.Diffusion.walk (1 / 2) a f n x) /
      dt =
    PhyslibStatisticalMechanics.Diffusion.coefficient a dt *
      ((PhyslibStatisticalMechanics.Diffusion.walk (1 / 2) a f n (x + a) -
            2 * PhyslibStatisticalMechanics.Diffusion.walk (1 / 2) a f n x +
          PhyslibStatisticalMechanics.Diffusion.walk (1 / 2) a f n (x - a)) /
        a ^ 2)
```

Hypotheses:

- `ha : 0 < a`
- `hd : 0 < dt`

### `PhyslibStatisticalMechanics.Diffusion.mean_square_displacement`

Exact mean square displacement 2Dt at t = n dt for the unbiased walk.

```lean
theorem PhyslibStatisticalMechanics.Diffusion.mean_square_displacement (a : ℝ) {dt : ℝ} (hd : 0 < dt)
  (n : ℕ) (x : ℝ) :
  PhyslibStatisticalMechanics.Diffusion.walk (1 / 2) a (fun y => (y - x) ^ 2) n x =
    2 * PhyslibStatisticalMechanics.Diffusion.coefficient a dt * (↑n * dt)
```

Hypotheses:

- `hd : 0 < dt`

### `PhyslibStatisticalMechanics.Diffusion.forward`

Forward probability for work F a on a positive jump.

```lean
def PhyslibStatisticalMechanics.Diffusion.forward (a θ F : ℝ) : ℝ
```

Definition:

```lean
def forward (a θ F : ℝ) := exp (F*a/θ) / (1 + exp (F*a/θ))
```

### `PhyslibStatisticalMechanics.Diffusion.forward_bounds`

The two transition probabilities are strictly positive for finite bias.

```lean
theorem PhyslibStatisticalMechanics.Diffusion.forward_bounds (a θ F : ℝ) :
  0 < PhyslibStatisticalMechanics.Diffusion.forward a θ F ∧
    PhyslibStatisticalMechanics.Diffusion.forward a θ F < 1
```

### `PhyslibStatisticalMechanics.Diffusion.balance_iff`

Local detailed balance fixes the normalised forward probability uniquely.

```lean
theorem PhyslibStatisticalMechanics.Diffusion.balance_iff (a θ F p : ℝ) :
  p = Real.exp (F * a / θ) * (1 - p) ↔ p = PhyslibStatisticalMechanics.Diffusion.forward a θ F
```

### `PhyslibStatisticalMechanics.Diffusion.forward_zero`

With no applied force the locally balanced rule is the unbiased walk.

```lean
theorem PhyslibStatisticalMechanics.Diffusion.forward_zero (a θ : ℝ) :
  PhyslibStatisticalMechanics.Diffusion.forward a θ 0 = 1 / 2
```

### `PhyslibStatisticalMechanics.Diffusion.velocity`

Expected displacement divided by the time per jump.

```lean
def PhyslibStatisticalMechanics.Diffusion.velocity (a dt θ F : ℝ) : ℝ
```

Definition:

```lean
def velocity (a dt θ F : ℝ) := increment (forward a θ F) a / dt
```

### `PhyslibStatisticalMechanics.Diffusion.drift`

At any finite bias, mean displacement equals drift velocity times elapsed time.

```lean
theorem PhyslibStatisticalMechanics.Diffusion.drift (a θ F : ℝ) {dt : ℝ} (hd : 0 < dt) (n : ℕ) (x : ℝ) :
  PhyslibStatisticalMechanics.Diffusion.walk (PhyslibStatisticalMechanics.Diffusion.forward a θ F) a
        id n x -
      x =
    PhyslibStatisticalMechanics.Diffusion.velocity a dt θ F * (↑n * dt)
```

Hypotheses:

- `hd : 0 < dt`

### `PhyslibStatisticalMechanics.Diffusion.einstein`

Einstein's relation between zero-force mobility and the diffusion coefficient.
Use positive step interval and thermal energy.

```lean
theorem PhyslibStatisticalMechanics.Diffusion.einstein (a : ℝ) {dt θ : ℝ} (hd : 0 < dt) (ht : 0 < θ) :
  HasDerivAt (PhyslibStatisticalMechanics.Diffusion.velocity a dt θ)
    (PhyslibStatisticalMechanics.Diffusion.coefficient a dt / θ) 0
```

Hypotheses:

- `hd : 0 < dt`
- `ht : 0 < θ`
