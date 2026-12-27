# Landauer's bound for a driven bit and a finite thermal bath

Module `PhyslibStatisticalMechanics.Quantum.Erasure`, source [`PhyslibStatisticalMechanics/Quantum/Erasure.lean`](../../../PhyslibStatisticalMechanics/Quantum/Erasure.lean).

A diagonal memory with degenerate states starts uncorrelated with
a finite bath at positive temperature. The bath's energy eigenstates have
reduced energies X = E/(k_B T). A drive acts by any joint unitary U. The bath
Hamiltonian is unchanged at the endpoints and heat **to** the bath is its
increase of mean energy. The model has no side information or extra heat sink.

Use product-basis populations only. They determine the bath energy and the
memory readout probabilities even when the final state is coherent or
entangled. For an initially unbiased bit we also identify the excess heat by
introducing an auxiliary final spectrum which adds
−log r to the energy for a bit outcome of probability r. The two-measurement
work bound then incurs exactly the binary entropy correction. These auxiliary
energies do not represent a physical change of the bit Hamiltonian.

When the initial memory has full rank, every final readout has positive
probability. A complete reset is then only a limit. Any change away from
a uniform bit costs strictly more than the limiting bound.

### Arbitrary initial bias, including a pure memory

Dephasing in the product basis after the unitary cannot decrease entropy.
Given the final memory marginal, apply the Gibbs inequality conditionally to
the bath. The atomwise form below also works on rows of zero probability.

### `PhyslibStatisticalMechanics.Quantum.Erasure.entropy_after`

The product-basis readout of a unitarily driven diagonal state has at
least the initial entropy.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Erasure.entropy_after.{u_1} {S : Type u_1} [Fintype S]
  [DecidableEq S] (V : ↥𝐔[S]) {p : S → ℝ} (hp : PhyslibStatisticalMechanics.IsProb p) :
  PhyslibStatisticalMechanics.entropy p ≤
    PhyslibStatisticalMechanics.entropy
      ((PhyslibStatisticalMechanics.Quantum.TPM.transition V).step p)
```

Hypotheses:

- `hp : PhyslibStatisticalMechanics.IsProb p`

### `PhyslibStatisticalMechanics.Quantum.Erasure.positive_after`

A full-support diagonal state has positive readout probabilities in
every rotated basis, since a unitary preserves the uniform distribution.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Erasure.positive_after.{u_1} {S : Type u_1} [Fintype S]
  [DecidableEq S] (U : ↥𝐔[S]) {p : S → ℝ} (hp : PhyslibStatisticalMechanics.IsProb p)
  (full : ∀ (i : S), 0 < p i) (j : S) :
  0 < (PhyslibStatisticalMechanics.Quantum.TPM.transition U).step p j
```

Hypotheses:

- `hp : PhyslibStatisticalMechanics.IsProb p`
- `full : ∀ (i : S), 0 < p i`

### `PhyslibStatisticalMechanics.Quantum.Erasure.marginal`

Memory marginal of an arbitrary distribution in the product basis.

```lean
def PhyslibStatisticalMechanics.Quantum.Erasure.marginal.{u_1, u_2} {A : Type u_1} {B : Type u_2}
  [Fintype B] (r : A × B → ℝ) (b : A) : ℝ
```

Definition:

```lean
def marginal (r : A × B → ℝ) (b : A) : ℝ := ∑ i, r (b,i)
```

### `PhyslibStatisticalMechanics.Quantum.Erasure.marginal_prob`

Total probability is preserved on summing out the bath.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Erasure.marginal_prob.{u_1, u_2} {A : Type u_1} {B : Type u_2}
  [Fintype A] [Fintype B] {r : A × B → ℝ} (hr : PhyslibStatisticalMechanics.IsProb r) :
  PhyslibStatisticalMechanics.IsProb (PhyslibStatisticalMechanics.Quantum.Erasure.marginal r)
```

Hypotheses:

- `hr : PhyslibStatisticalMechanics.IsProb r`

### `PhyslibStatisticalMechanics.Quantum.Erasure.entropy_bit`

The Shannon entropy of a bit depends only on the chance of reading true.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Erasure.entropy_bit {m : Bool → ℝ}
  (h : PhyslibStatisticalMechanics.IsProb m) :
  PhyslibStatisticalMechanics.entropy m = Real.binEntropy (m true)
```

Hypotheses:

- `h : PhyslibStatisticalMechanics.IsProb m`

### `PhyslibStatisticalMechanics.Quantum.Erasure.productLaw`

A diagonal memory with arbitrary prior law, independent of a Gibbs bath.

```lean
def PhyslibStatisticalMechanics.Quantum.Erasure.productLaw.{u_1, u_2} {A : Type u_1} {B : Type u_2}
  (X : B → ℝ) (m : A → ℝ) (x : A × B) : ℝ
```

Definition:

```lean
def productLaw (X : B → ℝ) (m : A → ℝ) (x : A × B) : ℝ :=
  m x.1 * gibbs X x.2
```

### `PhyslibStatisticalMechanics.Quantum.Erasure.product_prob`

An initially uncorrelated memory and thermal bath form a probability law.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Erasure.product_prob.{u_1, u_2} {A : Type u_1} {B : Type u_2}
  [Fintype A] [Fintype B] [Nonempty B] (X : B → ℝ) {m : A → ℝ}
  (hm : PhyslibStatisticalMechanics.IsProb m) :
  PhyslibStatisticalMechanics.IsProb (PhyslibStatisticalMechanics.Quantum.Erasure.productLaw X m)
```

Hypotheses:

- `[Nonempty B]`
- `hm : PhyslibStatisticalMechanics.IsProb m`

### `PhyslibStatisticalMechanics.Quantum.Erasure.landauer_entropy`

The signed loss of Shannon entropy of a finite memory is a lower bound
on heat delivered to the bath in units of k_B T. The memory starts diagonal,
independent of the Gibbs bath. The final entropy is for a readout in the
memory basis, even if the drive has generated coherences.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Erasure.landauer_entropy.{u_1, u_2} {A : Type u_1}
  {B : Type u_2} [Fintype A] [Fintype B] [Nonempty B] (X : B → ℝ) [DecidableEq A] [DecidableEq B]
  (U : ↥𝐔[A × B]) {m : A → ℝ} (hm : PhyslibStatisticalMechanics.IsProb m) :
  have start := PhyslibStatisticalMechanics.Quantum.Erasure.productLaw X m;
  have finish := (PhyslibStatisticalMechanics.Quantum.TPM.transition U).step start;
  PhyslibStatisticalMechanics.entropy m -
      PhyslibStatisticalMechanics.entropy
        (PhyslibStatisticalMechanics.Quantum.Erasure.marginal finish) ≤
    ∑ x, finish x * X x.2 - ∑ x, start x * X x.2
```

Hypotheses:

- `[Nonempty B]`
- `hm : PhyslibStatisticalMechanics.IsProb m`

### `PhyslibStatisticalMechanics.Quantum.Erasure.marginal_pos`

Every memory outcome remains possible for a full-support prior and
finite, positive-temperature Gibbs bath.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Erasure.marginal_pos.{u_1, u_2} {A : Type u_1} {B : Type u_2}
  [Fintype A] [Fintype B] [Nonempty B] (X : B → ℝ) [DecidableEq A] [DecidableEq B] (U : ↥𝐔[A × B])
  {m : A → ℝ} (hm : PhyslibStatisticalMechanics.IsProb m) (full : ∀ (a : A), 0 < m a) (a : A) :
  0 <
    PhyslibStatisticalMechanics.Quantum.Erasure.marginal
      ((PhyslibStatisticalMechanics.Quantum.TPM.transition U).step
        (PhyslibStatisticalMechanics.Quantum.Erasure.productLaw X m))
      a
```

Hypotheses:

- `[Nonempty B]`
- `hm : PhyslibStatisticalMechanics.IsProb m`
- `full : ∀ (a : A), 0 < m a`

### `PhyslibStatisticalMechanics.Quantum.Erasure.landauer_biased`

The change in binary entropy bounds heat to the bath, also at prior
probabilities zero and one. The error probability is that of reading true
for a reset towards false.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Erasure.landauer_biased.{u_2} {B : Type u_2} [Fintype B]
  [Nonempty B] (X : B → ℝ) [DecidableEq B] (U : ↥𝐔[Bool × B]) {m : Bool → ℝ}
  (hm : PhyslibStatisticalMechanics.IsProb m) :
  have start := PhyslibStatisticalMechanics.Quantum.Erasure.productLaw X m;
  have finish := (PhyslibStatisticalMechanics.Quantum.TPM.transition U).step start;
  Real.binEntropy (m true) -
      Real.binEntropy (PhyslibStatisticalMechanics.Quantum.Erasure.marginal finish true) ≤
    ∑ x, finish x * X x.2 - ∑ x, start x * X x.2
```

Hypotheses:

- `[Nonempty B]`
- `hm : PhyslibStatisticalMechanics.IsProb m`

### `PhyslibStatisticalMechanics.Quantum.Erasure.landauer_heat`

Landauer's bound in the energy unit of the fixed bath levels E.
The scale θ = k_B T is positive. An increase in bit entropy permits
negative heat into the bath.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Erasure.landauer_heat.{u_2} {B : Type u_2} [Fintype B]
  [Nonempty B] [DecidableEq B] (U : ↥𝐔[Bool × B]) (E : B → ℝ) {θ : ℝ} (hθ : 0 < θ) {m : Bool → ℝ}
  (hm : PhyslibStatisticalMechanics.IsProb m) :
  have start := PhyslibStatisticalMechanics.Quantum.Erasure.productLaw (fun i => E i / θ) m;
  have finish := (PhyslibStatisticalMechanics.Quantum.TPM.transition U).step start;
  θ *
      (Real.binEntropy (m true) -
        Real.binEntropy (PhyslibStatisticalMechanics.Quantum.Erasure.marginal finish true)) ≤
    ∑ x, finish x * E x.2 - ∑ x, start x * E x.2
```

Hypotheses:

- `[Nonempty B]`
- `hθ : 0 < θ`
- `hm : PhyslibStatisticalMechanics.IsProb m`

### Strict excess for an initially unbiased bit

### `PhyslibStatisticalMechanics.Quantum.Erasure.levels`

Joint reduced energies of a degenerate bit and a bath.

```lean
def PhyslibStatisticalMechanics.Quantum.Erasure.levels.{u_1} {B : Type u_1} (X : B → ℝ) (x : Bool × B) :
  ℝ
```

Definition:

```lean
def levels (X : B → ℝ) (x : Bool × B) : ℝ := X x.2
```

### `PhyslibStatisticalMechanics.Quantum.Erasure.partition`

The memory contributes a factor of two to the partition sum.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Erasure.partition.{u_1} {B : Type u_1} [Fintype B] (X : B → ℝ) :
  PhyslibStatisticalMechanics.partitionSum (PhyslibStatisticalMechanics.Quantum.Erasure.levels X) =
    2 * PhyslibStatisticalMechanics.partitionSum X
```

### `PhyslibStatisticalMechanics.Quantum.Erasure.initial`

The input is a uniform bit independent of the Gibbs bath.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Erasure.initial.{u_1} {B : Type u_1} [Fintype B] (X : B → ℝ)
  (b : Bool) (i : B) :
  PhyslibStatisticalMechanics.gibbs (PhyslibStatisticalMechanics.Quantum.Erasure.levels X) (b, i) =
    1 / 2 * PhyslibStatisticalMechanics.gibbs X i
```

### `PhyslibStatisticalMechanics.Quantum.Erasure.output`

Readout distribution of the bit and the bath in the product basis.

```lean
def PhyslibStatisticalMechanics.Quantum.Erasure.output.{u_1} {B : Type u_1} [Fintype B] [DecidableEq B]
  (U : ↥𝐔[Bool × B]) (X : B → ℝ) : Bool × B → ℝ
```

Definition:

```lean
def output : Bool × B → ℝ := (TPM.transition U).step (gibbs (levels X))
```

### `PhyslibStatisticalMechanics.Quantum.Erasure.output_diagonal`

The readout probabilities are diagonal entries of the evolved density matrix.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Erasure.output_diagonal.{u_1} {B : Type u_1} [Fintype B]
  [DecidableEq B] (U : ↥𝐔[Bool × B]) (X : B → ℝ) (j : Bool × B) :
  ((↑U *
          Matrix.diagonal fun i =>
            ↑(PhyslibStatisticalMechanics.gibbs
                (PhyslibStatisticalMechanics.Quantum.Erasure.levels X) i)) *
        star ↑U)
      j j =
    ↑(PhyslibStatisticalMechanics.Quantum.Erasure.output U X j)
```

### `PhyslibStatisticalMechanics.Quantum.Erasure.bit`

Memory readout probabilities. For a reset towards false the error is
the probability of true.

```lean
def PhyslibStatisticalMechanics.Quantum.Erasure.bit.{u_1} {B : Type u_1} [Fintype B] [DecidableEq B]
  (U : ↥𝐔[Bool × B]) (X : B → ℝ) (b : Bool) : ℝ
```

Definition:

```lean
def bit (b : Bool) : ℝ := ∑ i, output U X (b,i)
```

### `PhyslibStatisticalMechanics.Quantum.Erasure.heat`

Heat into the bath in units of k_B T.

```lean
def PhyslibStatisticalMechanics.Quantum.Erasure.heat.{u_1} {B : Type u_1} [Fintype B] [DecidableEq B]
  (U : ↥𝐔[Bool × B]) (X : B → ℝ) : ℝ
```

Definition:

```lean
def heat : ℝ :=
  (∑ x, output U X x * X x.2) - ∑ x, gibbs (levels X) x * X x.2
```

### `PhyslibStatisticalMechanics.Quantum.Erasure.output_prob`

The joint readout has total probability one.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Erasure.output_prob.{u_1} {B : Type u_1} [Fintype B]
  [DecidableEq B] (U : ↥𝐔[Bool × B]) (X : B → ℝ) [Nonempty B] :
  PhyslibStatisticalMechanics.IsProb (PhyslibStatisticalMechanics.Quantum.Erasure.output U X)
```

Hypotheses:

- `[Nonempty B]`

### `PhyslibStatisticalMechanics.Quantum.Erasure.bit_prob`

The bit marginal is a probability distribution.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Erasure.bit_prob.{u_1} {B : Type u_1} [Fintype B]
  [DecidableEq B] (U : ↥𝐔[Bool × B]) (X : B → ℝ) [Nonempty B] :
  PhyslibStatisticalMechanics.IsProb (PhyslibStatisticalMechanics.Quantum.Erasure.bit U X)
```

Hypotheses:

- `[Nonempty B]`

### `PhyslibStatisticalMechanics.Quantum.Erasure.output_pos`

Every joint readout remains possible, since the transition preserves
uniform weights and the initial Gibbs weights are positive.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Erasure.output_pos.{u_1} {B : Type u_1} [Fintype B]
  [DecidableEq B] (U : ↥𝐔[Bool × B]) (X : B → ℝ) [Nonempty B] (j : Bool × B) :
  0 < PhyslibStatisticalMechanics.Quantum.Erasure.output U X j
```

Hypotheses:

- `[Nonempty B]`

### `PhyslibStatisticalMechanics.Quantum.Erasure.bit_pos`

No unitary can reset a maximally mixed memory exactly with a finite
positive-temperature Gibbs bath.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Erasure.bit_pos.{u_1} {B : Type u_1} [Fintype B] [DecidableEq B]
  (U : ↥𝐔[Bool × B]) (X : B → ℝ) [Nonempty B] (b : Bool) :
  0 < PhyslibStatisticalMechanics.Quantum.Erasure.bit U X b
```

Hypotheses:

- `[Nonempty B]`

### `PhyslibStatisticalMechanics.Quantum.Erasure.trial`

Auxiliary output energies encoding the measured distribution of the bit.

```lean
def PhyslibStatisticalMechanics.Quantum.Erasure.trial.{u_1} {B : Type u_1} [Fintype B] [DecidableEq B]
  (U : ↥𝐔[Bool × B]) (X : B → ℝ) (b : Bool × B) : ℝ
```

Definition:

```lean
def trial (b : Bool × B) : ℝ := X b.2 - log (bit U X b.1)
```

### `PhyslibStatisticalMechanics.Quantum.Erasure.excess_heat`

The heat above the imperfect-reset bound equals a path relative entropy
for the auxiliary energy levels.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Erasure.excess_heat.{u_1} {B : Type u_1} [Fintype B]
  [DecidableEq B] (U : ↥𝐔[Bool × B]) (X : B → ℝ) [Nonempty B] :
  PhyslibStatisticalMechanics.Quantum.Erasure.heat U X -
      (Real.log 2 - Real.binEntropy (PhyslibStatisticalMechanics.Quantum.Erasure.bit U X true)) =
    PhyslibStatisticalMechanics.meanProduction
      (PhyslibStatisticalMechanics.Quantum.TPM.forward U
        (PhyslibStatisticalMechanics.Quantum.Erasure.levels X))
      (PhyslibStatisticalMechanics.Quantum.TPM.backward U
        (PhyslibStatisticalMechanics.Quantum.Erasure.trial U X))
```

Hypotheses:

- `[Nonempty B]`

### `PhyslibStatisticalMechanics.Quantum.Erasure.landauer`

Landauer's bound with the binary entropy of the reset error.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Erasure.landauer.{u_1} {B : Type u_1} [Fintype B]
  [DecidableEq B] (U : ↥𝐔[Bool × B]) (X : B → ℝ) [Nonempty B] :
  Real.log 2 - Real.binEntropy (PhyslibStatisticalMechanics.Quantum.Erasure.bit U X true) ≤
    PhyslibStatisticalMechanics.Quantum.Erasure.heat U X
```

Hypotheses:

- `[Nonempty B]`

### `PhyslibStatisticalMechanics.Quantum.Erasure.landauer_strict`

Strict finite-bath excess whenever the readout differs from an unbiased bit.
Equality would restore the original Gibbs bath populations, costing no heat.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Erasure.landauer_strict.{u_1} {B : Type u_1} [Fintype B]
  [DecidableEq B] (U : ↥𝐔[Bool × B]) (X : B → ℝ) [Nonempty B]
  (changed : PhyslibStatisticalMechanics.Quantum.Erasure.bit U X true ≠ 1 / 2) :
  Real.log 2 - Real.binEntropy (PhyslibStatisticalMechanics.Quantum.Erasure.bit U X true) <
    PhyslibStatisticalMechanics.Quantum.Erasure.heat U X
```

Hypotheses:

- `[Nonempty B]`
- `changed : PhyslibStatisticalMechanics.Quantum.Erasure.bit U X true ≠ 1 / 2`

### A finite eraser: swap the bit with a thermal qubit

### `PhyslibStatisticalMechanics.Quantum.Erasure.swap`

The joint SWAP exchanges the logical and thermal bits.

```lean
def PhyslibStatisticalMechanics.Quantum.Erasure.swap : ↥𝐔[Bool × Bool]
```

Definition:

```lean
def swap : unitaryGroup (Bool × Bool) ℂ := by
  let A : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
    Matrix.of fun x y => if x.swap = y then 1 else 0
  refine ⟨A, Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  apply Matrix.ext
  intro i j
  simp [A, Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply]
```

### `PhyslibStatisticalMechanics.Quantum.Erasure.swap_transfer`

Exact readout and heat for a SWAP with a thermal qubit. The bath
acquires the initial bit populations, even when the memory is pure.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Erasure.swap_transfer (E : Bool → ℝ) {m : Bool → ℝ}
  (hm : PhyslibStatisticalMechanics.IsProb m) :
  have start := PhyslibStatisticalMechanics.Quantum.Erasure.productLaw E m;
  have finish :=
    (PhyslibStatisticalMechanics.Quantum.TPM.transition
          PhyslibStatisticalMechanics.Quantum.Erasure.swap).step
      start;
  PhyslibStatisticalMechanics.Quantum.Erasure.marginal finish =
      PhyslibStatisticalMechanics.gibbs E ∧
    ∑ x, finish x * E x.2 - ∑ x, start x * E x.2 =
      ∑ i, (m i - PhyslibStatisticalMechanics.gibbs E i) * E i
```

Hypotheses:

- `hm : PhyslibStatisticalMechanics.IsProb m`

### `PhyslibStatisticalMechanics.Quantum.Erasure.swap_readout`

A one-qubit bath gives the reset error directly from its initial Gibbs
excitation probability.

```lean
theorem PhyslibStatisticalMechanics.Quantum.Erasure.swap_readout (E : Bool → ℝ) (b : Bool) :
  PhyslibStatisticalMechanics.Quantum.Erasure.bit PhyslibStatisticalMechanics.Quantum.Erasure.swap E
      b =
    PhyslibStatisticalMechanics.gibbs E b
```
