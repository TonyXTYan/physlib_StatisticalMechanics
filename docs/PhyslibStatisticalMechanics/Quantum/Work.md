# Work from two projective energy measurements

Module `PhyslibStatisticalMechanics.Quantum.Work`, source [`PhyslibStatisticalMechanics/Quantum/Work.lean`](../../../PhyslibStatisticalMechanics/Quantum/Work.lean).

Take a closed finite system and a unitary drive expressed between the initial
and final energy bases. Labels index individual eigenvectors, allowing repeated
energies. The initial Gibbs state is diagonal in the first basis. By the Born
rule an initial outcome i is followed by j with probability |Uⱼᵢ|². Unitarity
makes the transition doubly stochastic. The same transition describes the
diagonal of an evolved density matrix that was initially diagonal.

For two levels, a single probability parametrises every such transition.
A real unitary realises each probability in [0,1]. At a zero gap we resolve
a chosen orthonormal basis of the degenerate level. Work statistics sum
paths of equal work, so no basis resolution is required to report the work.

Use dimensionless energies X = βE₀, Y = βE₁ at the same positive inverse
temperature. Work is positive **on** the system. For the reversed experiment
start in the final Gibbs state and use the adjoint drive in the reversed bases.
The likelihood ratio is only taken on supported paths. The weighted identities
hold even for zero-probability transitions and give the work distribution,
Jarzynski equality and mean work bound. Whether a physical reversing protocol
implements these adjoint transition probabilities is a separate assumption.

### `PhyslibStatisticalMechanics.Quantum.TPM.column_sum`

The Born weights in one input column of a unitary drive sum to one.

```lean
theorem PhyslibStatisticalMechanics.Quantum.TPM.column_sum.{u_1} {S : Type u_1} [Fintype S] [DecidableEq S]
  (U : ↥𝐔[S]) (i : S) : ∑ j, Complex.normSq (↑U j i) = 1
```

### `PhyslibStatisticalMechanics.Quantum.TPM.transition`

Conditional probabilities for the two measurements. The input is the
first argument of the transition, corresponding to a column of U.

```lean
def PhyslibStatisticalMechanics.Quantum.TPM.transition.{u_1} {S : Type u_1} [Fintype S] [DecidableEq S]
  (U : ↥𝐔[S]) : PhyslibStatisticalMechanics.Transition S
```

Definition:

```lean
def transition : Transition S where
  prob i j := Complex.normSq (U j i)
  row i := ⟨fun j => Complex.normSq_nonneg _, by
    simpa only [column_sum U i] using hasSum_fintype (fun j => Complex.normSq (U j i))⟩
```

### `PhyslibStatisticalMechanics.Quantum.TPM.adjoint`

The adjoint drive transposes the conditional probabilities.

```lean
theorem PhyslibStatisticalMechanics.Quantum.TPM.adjoint.{u_1} {S : Type u_1} [Fintype S] [DecidableEq S]
  (U : ↥𝐔[S]) (i j : S) :
  (PhyslibStatisticalMechanics.Quantum.TPM.transition (star U)).prob j i =
    (PhyslibStatisticalMechanics.Quantum.TPM.transition U).prob i j
```

### `PhyslibStatisticalMechanics.Quantum.TPM.incoming`

Each row of U also has unit sum of squared moduli, including in the
presence of degeneracies and forbidden paths.

```lean
theorem PhyslibStatisticalMechanics.Quantum.TPM.incoming.{u_1} {S : Type u_1} [Fintype S] [DecidableEq S]
  (U : ↥𝐔[S]) (j : S) : ∑ i, (PhyslibStatisticalMechanics.Quantum.TPM.transition U).prob i j = 1
```

### `PhyslibStatisticalMechanics.Quantum.TPM.diagonal_after`

Evolving a diagonal state and reading its diagonal gives exactly the
transition step. Coherences of the output need not vanish.

```lean
theorem PhyslibStatisticalMechanics.Quantum.TPM.diagonal_after.{u_1} {S : Type u_1} [Fintype S]
  [DecidableEq S] (U : ↥𝐔[S]) (p : S → ℝ) (j : S) :
  ((↑U * Matrix.diagonal fun i => ↑(p i)) * star ↑U) j j =
    ↑((PhyslibStatisticalMechanics.Quantum.TPM.transition U).step p j)
```

### `PhyslibStatisticalMechanics.Quantum.TPM.forward`

Joint forward law, indexed by the input and output eigenvectors.

```lean
def PhyslibStatisticalMechanics.Quantum.TPM.forward.{u_1} {S : Type u_1} [Fintype S] [DecidableEq S]
  (U : ↥𝐔[S]) (X : S → ℝ) : S × S → ℝ
```

Definition:

```lean
def forward : S × S → ℝ := (transition U).jumpLaw (gibbs X)
```

### `PhyslibStatisticalMechanics.Quantum.TPM.backward`

Joint reverse law in forward-path order. Input to the reverse drive
is the second index, drawn from the Gibbs state of the final levels.

```lean
def PhyslibStatisticalMechanics.Quantum.TPM.backward.{u_1} {S : Type u_1} [Fintype S] [DecidableEq S]
  (U : ↥𝐔[S]) (Y : S → ℝ) : S × S → ℝ
```

Definition:

```lean
def backward : S × S → ℝ := (transition (star U)).reverseLaw (gibbs Y)
```

### `PhyslibStatisticalMechanics.Quantum.TPM.work`

Reduced work βW on the forward trajectory. Reverse work is its negative.

```lean
def PhyslibStatisticalMechanics.Quantum.TPM.work.{u_1} {S : Type u_1} (X Y : S → ℝ) (ij : S × S) : ℝ
```

Definition:

```lean
def work (ij : S × S) : ℝ := Y ij.2 - X ij.1
```

### `PhyslibStatisticalMechanics.Quantum.TPM.deltaF`

Reduced Helmholtz free energy difference β(F₁ − F₀).

```lean
def PhyslibStatisticalMechanics.Quantum.TPM.deltaF.{u_1} {S : Type u_1} (X Y : S → ℝ) : ℝ
```

Definition:

```lean
def deltaF : ℝ := log (partitionSum X) - log (partitionSum Y)
```

### `PhyslibStatisticalMechanics.Quantum.TPM.forward_prob`

Gibbs preparation and the first measurement give a normalised path law.

```lean
theorem PhyslibStatisticalMechanics.Quantum.TPM.forward_prob.{u_1} {S : Type u_1} [Fintype S]
  [DecidableEq S] (U : ↥𝐔[S]) (X : S → ℝ) [Nonempty S] :
  PhyslibStatisticalMechanics.IsProb (PhyslibStatisticalMechanics.Quantum.TPM.forward U X)
```

Hypotheses:

- `[Nonempty S]`

### `PhyslibStatisticalMechanics.Quantum.TPM.backward_prob`

Reverse trajectories also have total probability one.

```lean
theorem PhyslibStatisticalMechanics.Quantum.TPM.backward_prob.{u_1} {S : Type u_1} [Fintype S]
  [DecidableEq S] (U : ↥𝐔[S]) (Y : S → ℝ) [Nonempty S] :
  PhyslibStatisticalMechanics.IsProb (PhyslibStatisticalMechanics.Quantum.TPM.backward U Y)
```

Hypotheses:

- `[Nonempty S]`

### `PhyslibStatisticalMechanics.Quantum.TPM.support`

Both experiments have exactly the same support under reversal.

```lean
theorem PhyslibStatisticalMechanics.Quantum.TPM.support.{u_1} {S : Type u_1} [Fintype S] [DecidableEq S]
  (U : ↥𝐔[S]) (X Y : S → ℝ) [Nonempty S] (ij : S × S) :
  PhyslibStatisticalMechanics.Quantum.TPM.forward U X ij = 0 ↔
    PhyslibStatisticalMechanics.Quantum.TPM.backward U Y ij = 0
```

Hypotheses:

- `[Nonempty S]`

### `PhyslibStatisticalMechanics.Quantum.TPM.log_ratio`

Crooks' path identity. Logarithms are taken only for supported paths.

```lean
theorem PhyslibStatisticalMechanics.Quantum.TPM.log_ratio.{u_1} {S : Type u_1} [Fintype S] [DecidableEq S]
  (U : ↥𝐔[S]) (X Y : S → ℝ) [Nonempty S] (ij : S × S)
  (h : PhyslibStatisticalMechanics.Quantum.TPM.forward U X ij ≠ 0) :
  PhyslibStatisticalMechanics.production (PhyslibStatisticalMechanics.Quantum.TPM.forward U X)
      (PhyslibStatisticalMechanics.Quantum.TPM.backward U Y) ij =
    PhyslibStatisticalMechanics.Quantum.TPM.work X Y ij -
      PhyslibStatisticalMechanics.Quantum.TPM.deltaF X Y
```

Hypotheses:

- `[Nonempty S]`
- `h : PhyslibStatisticalMechanics.Quantum.TPM.forward U X ij ≠ 0`

### `PhyslibStatisticalMechanics.Quantum.TPM.reweight`

Exponential weighting also handles pairs of forbidden trajectories.

```lean
theorem PhyslibStatisticalMechanics.Quantum.TPM.reweight.{u_1} {S : Type u_1} [Fintype S] [DecidableEq S]
  (U : ↥𝐔[S]) (X Y : S → ℝ) [Nonempty S] (ij : S × S) :
  PhyslibStatisticalMechanics.Quantum.TPM.forward U X ij *
      Real.exp
        (-(PhyslibStatisticalMechanics.Quantum.TPM.work X Y ij -
            PhyslibStatisticalMechanics.Quantum.TPM.deltaF X Y)) =
    PhyslibStatisticalMechanics.Quantum.TPM.backward U Y ij
```

Hypotheses:

- `[Nonempty S]`

### `PhyslibStatisticalMechanics.Quantum.TPM.crooks`

Crooks' theorem for the work distribution. The sum on the right collects
all reverse paths with reduced reverse work −w, including degenerate levels.

```lean
theorem PhyslibStatisticalMechanics.Quantum.TPM.crooks.{u_1} {S : Type u_1} [Fintype S] [DecidableEq S]
  (U : ↥𝐔[S]) (X Y : S → ℝ) [Nonempty S] (w : ℝ) :
  (∑ ij,
      if PhyslibStatisticalMechanics.Quantum.TPM.work X Y ij = w then
        PhyslibStatisticalMechanics.Quantum.TPM.forward U X ij
      else 0) =
    Real.exp (w - PhyslibStatisticalMechanics.Quantum.TPM.deltaF X Y) *
      ∑ ij,
        if PhyslibStatisticalMechanics.Quantum.TPM.work X Y ij = w then
          PhyslibStatisticalMechanics.Quantum.TPM.backward U Y ij
        else 0
```

Hypotheses:

- `[Nonempty S]`

### `PhyslibStatisticalMechanics.Quantum.TPM.jarzynski`

Jarzynski's equality for a unitary drive, with no assumption that initial
and final Hamiltonians commute.

```lean
theorem PhyslibStatisticalMechanics.Quantum.TPM.jarzynski.{u_1} {S : Type u_1} [Fintype S] [DecidableEq S]
  (U : ↥𝐔[S]) (X Y : S → ℝ) [Nonempty S] :
  ∑ ij,
      PhyslibStatisticalMechanics.Quantum.TPM.forward U X ij *
        Real.exp (-PhyslibStatisticalMechanics.Quantum.TPM.work X Y ij) =
    PhyslibStatisticalMechanics.partitionSum Y / PhyslibStatisticalMechanics.partitionSum X
```

Hypotheses:

- `[Nonempty S]`

### `PhyslibStatisticalMechanics.Quantum.TPM.dissipation`

Mean dissipation is the relative entropy of the two path laws even
when both assign zero probability to some paths.

```lean
theorem PhyslibStatisticalMechanics.Quantum.TPM.dissipation.{u_1} {S : Type u_1} [Fintype S] [DecidableEq S]
  (U : ↥𝐔[S]) (X Y : S → ℝ) [Nonempty S] :
  PhyslibStatisticalMechanics.meanProduction (PhyslibStatisticalMechanics.Quantum.TPM.forward U X)
      (PhyslibStatisticalMechanics.Quantum.TPM.backward U Y) =
    ∑ ij,
        PhyslibStatisticalMechanics.Quantum.TPM.forward U X ij *
          PhyslibStatisticalMechanics.Quantum.TPM.work X Y ij -
      PhyslibStatisticalMechanics.Quantum.TPM.deltaF X Y
```

Hypotheses:

- `[Nonempty S]`

### `PhyslibStatisticalMechanics.Quantum.TPM.work_bound`

Non-negative mean dissipation.

```lean
theorem PhyslibStatisticalMechanics.Quantum.TPM.work_bound.{u_1} {S : Type u_1} [Fintype S] [DecidableEq S]
  (U : ↥𝐔[S]) (X Y : S → ℝ) [Nonempty S] :
  PhyslibStatisticalMechanics.Quantum.TPM.deltaF X Y ≤
    ∑ ij,
      PhyslibStatisticalMechanics.Quantum.TPM.forward U X ij *
        PhyslibStatisticalMechanics.Quantum.TPM.work X Y ij
```

Hypotheses:

- `[Nonempty S]`

### `PhyslibStatisticalMechanics.Quantum.TPM.work_eq_iff`

Reversible mean work requires indistinguishable path laws.

```lean
theorem PhyslibStatisticalMechanics.Quantum.TPM.work_eq_iff.{u_1} {S : Type u_1} [Fintype S] [DecidableEq S]
  (U : ↥𝐔[S]) (X Y : S → ℝ) [Nonempty S] :
  ∑ ij,
        PhyslibStatisticalMechanics.Quantum.TPM.forward U X ij *
          PhyslibStatisticalMechanics.Quantum.TPM.work X Y ij =
      PhyslibStatisticalMechanics.Quantum.TPM.deltaF X Y ↔
    PhyslibStatisticalMechanics.Quantum.TPM.forward U X =
      PhyslibStatisticalMechanics.Quantum.TPM.backward U Y
```

Hypotheses:

- `[Nonempty S]`

### `PhyslibStatisticalMechanics.Quantum.TPM.forward_marginal`

The final marginal of the forward experiment.

```lean
theorem PhyslibStatisticalMechanics.Quantum.TPM.forward_marginal.{u_1} {S : Type u_1} [Fintype S]
  [DecidableEq S] (U : ↥𝐔[S]) (X : S → ℝ) (j : S) :
  ∑ i, PhyslibStatisticalMechanics.Quantum.TPM.forward U X (i, j) =
    (PhyslibStatisticalMechanics.Quantum.TPM.transition U).step
      (PhyslibStatisticalMechanics.gibbs X) j
```

### `PhyslibStatisticalMechanics.Quantum.TPM.backward_marginal`

The reverse experiment starts in equilibrium at the final levels.

```lean
theorem PhyslibStatisticalMechanics.Quantum.TPM.backward_marginal.{u_1} {S : Type u_1} [Fintype S]
  [DecidableEq S] (U : ↥𝐔[S]) (Y : S → ℝ) (j : S) :
  ∑ i, PhyslibStatisticalMechanics.Quantum.TPM.backward U Y (i, j) =
    PhyslibStatisticalMechanics.gibbs Y j
```

### `PhyslibStatisticalMechanics.Quantum.TPM.expected_work`

The work average uses the output diagonal, not the final reference state.
This also applies to auxiliary energy labels used for entropy bounds.

```lean
theorem PhyslibStatisticalMechanics.Quantum.TPM.expected_work.{u_1} {S : Type u_1} [Fintype S]
  [DecidableEq S] (U : ↥𝐔[S]) (X Y : S → ℝ) :
  ∑ ij,
      PhyslibStatisticalMechanics.Quantum.TPM.forward U X ij *
        PhyslibStatisticalMechanics.Quantum.TPM.work X Y ij =
    ∑ j,
        (PhyslibStatisticalMechanics.Quantum.TPM.transition U).step
            (PhyslibStatisticalMechanics.gibbs X) j *
          Y j -
      ∑ i, PhyslibStatisticalMechanics.gibbs X i * X i
```

### `PhyslibStatisticalMechanics.Quantum.TPM.degenerate_initial`

A fully degenerate initial spectrum gives the uniform law on final
eigenvectors for every drive. Summing any function of work, including an
indicator of a work value, removes all dependence on the resolved basis.

```lean
theorem PhyslibStatisticalMechanics.Quantum.TPM.degenerate_initial.{u_1} {S : Type u_1} [Fintype S]
  [DecidableEq S] (U : ↥𝐔[S]) (Y : S → ℝ) (a : ℝ) (φ : ℝ → ℝ) :
  ∑ ij,
      PhyslibStatisticalMechanics.Quantum.TPM.forward U (fun x => a) ij *
        φ (PhyslibStatisticalMechanics.Quantum.TPM.work (fun x => a) Y ij) =
    ∑ j, 1 / ↑(Fintype.card S) * φ (Y j - a)
```

### `PhyslibStatisticalMechanics.Quantum.TPM.degenerate_final`

When all final levels have the same energy, only the initial Gibbs
probabilities enter the work distribution, for any drive.

```lean
theorem PhyslibStatisticalMechanics.Quantum.TPM.degenerate_final.{u_1} {S : Type u_1} [Fintype S]
  [DecidableEq S] (U : ↥𝐔[S]) (X : S → ℝ) (b : ℝ) (φ : ℝ → ℝ) :
  ∑ ij,
      PhyslibStatisticalMechanics.Quantum.TPM.forward U X ij *
        φ (PhyslibStatisticalMechanics.Quantum.TPM.work X (fun x => b) ij) =
    ∑ i, PhyslibStatisticalMechanics.gibbs X i * φ (b - X i)
```

### `PhyslibStatisticalMechanics.Quantum.TPM.flipDrive`

A real unitary drive with tunable transition probability f. It reduces
to the Hadamard matrix at f = 1/2 and exchanges both levels at f = 1.

```lean
def PhyslibStatisticalMechanics.Quantum.TPM.flipDrive (f : ℝ) (hf : f ∈ Set.Icc 0 1) : ↥𝐔[Fin 2]
```

Definition:

```lean
def flipDrive (f : ℝ) (hf : f ∈ Set.Icc (0 : ℝ) 1) : unitaryGroup (Fin 2) ℂ := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![√(1-f), √f; √f, -√(1-f)]
  have root {x : ℝ} (hx : 0 ≤ x) : (√x : ℂ) ^ 2 = x := by
    rw [← Complex.ofReal_pow, sq_sqrt hx]
  refine ⟨A, mem_unitaryGroup_iff.mpr ?_⟩
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;>
    simp [A] <;> ring_nf <;>
    simp [root hf.1, root (sub_nonneg.mpr hf.2)]
```

### `PhyslibStatisticalMechanics.Quantum.TPM.flip_realised`

The Born probability of changing levels is f throughout the closed
interval, including the two deterministic endpoints.

```lean
theorem PhyslibStatisticalMechanics.Quantum.TPM.flip_realised (f : ℝ) (hf : f ∈ Set.Icc 0 1) :
  (PhyslibStatisticalMechanics.Quantum.TPM.transition
          (PhyslibStatisticalMechanics.Quantum.TPM.flipDrive f hf)).prob
      0 1 =
    f
```

Hypotheses:

- `hf : f ∈ Set.Icc 0 1`

### `PhyslibStatisticalMechanics.Quantum.TPM.two_level_transition`

Every two-level unitary, including one with complex phases, has a single
flip probability. The conditional law is symmetric by double stochasticity.

```lean
theorem PhyslibStatisticalMechanics.Quantum.TPM.two_level_transition (V : ↥𝐔[Fin 2]) :
  have K := PhyslibStatisticalMechanics.Quantum.TPM.transition V;
  have f := K.prob 0 1;
  f ∈ Set.Icc 0 1 ∧ ∀ (i j : Fin 2), K.prob i j = if i = j then 1 - f else f
```

### `PhyslibStatisticalMechanics.Quantum.TPM.two_level_paths`

The four forward probabilities in initial-major order for reduced levels
0 and x. At zero gap the labels resolve a chosen basis in the degenerate
eigenspace. A measurement of the energy alone sums over equal-energy labels.

```lean
theorem PhyslibStatisticalMechanics.Quantum.TPM.two_level_paths (V : ↥𝐔[Fin 2]) (x : ℝ) :
  have p := PhyslibStatisticalMechanics.Quantum.TPM.forward V ![0, x];
  have f := (PhyslibStatisticalMechanics.Quantum.TPM.transition V).prob 0 1;
  have r := Real.exp (-x);
  p (0, 0) = (1 - f) / (1 + r) ∧
    p (0, 1) = f / (1 + r) ∧ p (1, 0) = r * f / (1 + r) ∧ p (1, 1) = r * (1 - f) / (1 + r)
```

### `PhyslibStatisticalMechanics.Quantum.TPM.two_level_reverse`

In forward-path order the two reverse weights for changing level are
interchanged. The Gibbs preparation now uses the final gap y.

```lean
theorem PhyslibStatisticalMechanics.Quantum.TPM.two_level_reverse (V : ↥𝐔[Fin 2]) (y : ℝ) :
  have p := PhyslibStatisticalMechanics.Quantum.TPM.backward V ![0, y];
  have f := (PhyslibStatisticalMechanics.Quantum.TPM.transition V).prob 0 1;
  have r := Real.exp (-y);
  p (0, 0) = (1 - f) / (1 + r) ∧
    p (0, 1) = r * f / (1 + r) ∧ p (1, 0) = f / (1 + r) ∧ p (1, 1) = r * (1 - f) / (1 + r)
```

### `PhyslibStatisticalMechanics.Quantum.TPM.two_level_mean`

The mean reduced work follows by weighting the four possible level
changes. Degenerate levels and forbidden transitions require no division
by a path probability.

```lean
theorem PhyslibStatisticalMechanics.Quantum.TPM.two_level_mean (V : ↥𝐔[Fin 2]) (x y : ℝ) :
  have X := ![0, x];
  have Y := ![0, y];
  have f := (PhyslibStatisticalMechanics.Quantum.TPM.transition V).prob 0 1;
  have r := Real.exp (-x);
  ∑ ij,
      PhyslibStatisticalMechanics.Quantum.TPM.forward V X ij *
        PhyslibStatisticalMechanics.Quantum.TPM.work X Y ij =
    (f * y - r * f * x + r * (1 - f) * (y - x)) / (1 + r)
```
