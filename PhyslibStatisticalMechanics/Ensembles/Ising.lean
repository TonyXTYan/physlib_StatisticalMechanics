/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Logic.Equiv.Fin.Rotate
import PhyslibStatisticalMechanics.Ensembles.Response

/-!
# The Ising model on a finite set of bonds and the periodic chain

Each bond is counted once, with its two endpoints specified by maps `l` and `r`.
Parallel bonds and loops are allowed. On the ring of `n + 1` sites we count the
bond from each site to its cyclic successor, even for one or two sites.

The periodic partition sum is the trace of a power of the transfer matrix.
We evaluate that trace for any real coupling and uniform field. Its dominant
root gives a limiting reduced pressure per spin differentiable in the field at any finite β. The inverse
temperature has units of reciprocal energy, `β = 1/(k_B T)`.
-/

namespace PhyslibStatisticalMechanics.Ising

open Real

noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E]

/-- The two values of a spin. An up spin is encoded by `true`. -/
def spin (b : Bool) : ℝ := if b then 1 else -1

/-- The total spin in units of the single-site magnetic moment. -/
def magnetisation (σ : V → Bool) : ℝ := ∑ i, spin (σ i)

/-- Ising energy `-J ∑ σᵢσⱼ - h ∑ σᵢ`, with ferromagnetic coupling for positive `J`. -/
def hamiltonian (l r : E → V) (J h : ℝ) (σ : V → Bool) : ℝ :=
  -J * (∑ e, spin (σ (l e)) * spin (σ (r e))) - h * magnetisation σ

/-- Global spin reversal. -/
def flip (V : Type*) : Equiv.Perm (V → Bool) where
  toFun σ i := !(σ i)
  invFun σ i := !(σ i)
  left_inv σ := by funext i; simp
  right_inv σ := by funext i; simp

omit [Fintype V] in
/-- Flipping a configuration negates each spin. -/
theorem spin_flip (σ : V → Bool) (i : V) : spin (flip V σ i) = -spin (σ i) := by
  change spin (!(σ i)) = -spin (σ i)
  cases σ i <;> simp [spin]

/-- Reversing every spin changes the sign of the magnetisation. -/
theorem magnetisation_flip (σ : V → Bool) :
    magnetisation (flip V σ) = -magnetisation σ := by
  simp only [magnetisation, spin_flip, Finset.sum_neg_distrib]

/-- Reversing every spin is equivalent to reversing the uniform field. -/
theorem hamiltonian_flip (l r : E → V) (J h : ℝ) (σ : V → Bool) :
    hamiltonian l r J h (flip V σ) = hamiltonian l r J (-h) σ := by
  simp only [hamiltonian, magnetisation_flip, spin_flip, neg_mul, mul_neg, neg_neg]

/-- The partition sum is even in the field on any finite bond system. -/
theorem partitionSum_neg_field [DecidableEq V] (l r : E → V) (β J h : ℝ) :
    partitionSum (fun σ => β * hamiltonian l r J (-h) σ) =
      partitionSum (fun σ => β * hamiltonian l r J h σ) := by
  simp only [partitionSum, tsum_fintype]
  exact Fintype.sum_equiv (flip V) _ _ fun σ => by rw [hamiltonian_flip]

open FiniteGibbs

/-- The finite-volume Gibbs mean of total magnetisation vanishes at zero
field, even if a short simulation stays in one phase. -/
theorem mean_zero_field [DecidableEq V] (l r : E → V) (β J : ℝ) :
    mean (gibbs (fun σ => β * hamiltonian l r J 0 σ)) magnetisation = 0 := by
  let p := gibbs (fun σ => β * hamiltonian l r J 0 σ)
  have same (σ : V → Bool) : p (flip V σ) = p σ := by
    simp only [p, gibbs, hamiltonian_flip, neg_zero]
  have h : mean p magnetisation = -mean p magnetisation := by
    unfold mean
    rw [← Finset.sum_neg_distrib]
    apply Fintype.sum_equiv (flip V)
    intro σ
    rw [same, magnetisation_flip, mul_neg, neg_neg]
  change mean p magnetisation = 0
  linarith

/-- Exact zero-field susceptibility of a finite spin system. The derivative
of the mean total magnetisation equals β times its second moment. Divide by
the site count for the response per spin. No infinite-volume limit is taken. -/
theorem susceptibility_zero_field [DecidableEq V] (l r : E → V) (β J : ℝ) :
    HasDerivAt (fun h => mean (gibbs (fun σ => β * hamiltonian l r J h σ)) magnetisation)
      (β * mean (gibbs (fun σ => β * hamiltonian l r J 0 σ))
        (fun σ => magnetisation σ ^ 2)) 0 := by
  let X := fun (h : ℝ) σ => β * hamiltonian l r J h σ
  have hd (σ : V → Bool) : HasDerivAt (fun u => X u σ) (-(β * magnetisation σ)) 0 := by
    unfold X hamiltonian
    exact (((hasDerivAt_const (0 : ℝ) _).sub
      ((hasDerivAt_id' (0 : ℝ)).mul_const (magnetisation σ))).const_mul β).congr_deriv (by ring)
  refine (hasDerivAt_mean (X := X) (B := fun σ => β * magnetisation σ)
    hd magnetisation).congr_deriv ?_
  rw [covariance_mul]
  simp only [covariance, X, mean_zero_field, zero_mul, sub_zero, sq]

/-- A bond weight with half of each endpoint's field energy. -/
def transfer (β J h : ℝ) : Matrix Bool Bool ℝ :=
  Matrix.of fun a b => exp (β * (J * (spin a * spin b) + h * (spin a + spin b) / 2))

/-- Split a path at its first internal spin. -/
private theorem sum_cons (n : ℕ) (f : (Fin (n + 1) → Bool) → ℝ) :
    ∑ σ, f σ = ∑ a : Bool, ∑ v : Fin n → Bool, f (Fin.cons a v) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp f, Fintype.sum_prod_type]
  rfl

private theorem paths (M : Matrix Bool Bool ℝ) (n : ℕ) (a b : Bool) :
    (M ^ (n + 1)) a b = ∑ v : Fin n → Bool, ∏ i : Fin (n + 1),
      M (Fin.cons (α := fun _ => Bool) a v i) (Fin.snoc (α := fun _ => Bool) v b i) := by
  induction n generalizing a with
  | zero =>
    rw [pow_one, Fintype.sum_unique, Fin.prod_univ_succ]
    simp
    exact congrArg (M a) (Fin.snoc_last (α := fun _ : Fin 1 => Bool) b default).symm
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, sum_cons]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    conv_rhs => rw [Fin.prod_univ_succ, ← Fin.cons_snoc_eq_snoc_cons]
    simp only [Fin.cons_zero, Fin.cons_succ]

/-- Closing a path by identifying its endpoint spins gives a matrix trace. -/
theorem trace_pow_eq_sum (M : Matrix Bool Bool ℝ) (n : ℕ) :
    (M ^ (n + 1)).trace = ∑ σ : Fin (n + 1) → Bool,
      ∏ i, M (σ i) (σ (finRotate _ i)) := by
  rw [Matrix.trace, sum_cons]
  simp only [Matrix.diag_apply, paths, Fin.snoc_eq_cons_rotate]

/-- The partition function of the ring, summed over all spin configurations. -/
def ringPartition (n : ℕ) (β J h : ℝ) : ℝ :=
  partitionSum fun σ => β * hamiltonian id (finRotate (n + 1)) J h σ

/-- The transfer matrix represents the whole configuration sum, including the
bond joining the last site to the first. -/
theorem ringPartition_eq_trace (n : ℕ) (β J h : ℝ) :
    ringPartition n β J h = (transfer β J h ^ (n + 1)).trace := by
  rw [ringPartition, partitionSum, tsum_fintype, trace_pow_eq_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [transfer, Matrix.of_apply, ← Real.exp_sum]
  congr 1
  have hs := Equiv.sum_comp (finRotate (n + 1)) (fun i => spin (σ i))
  simp only [hamiltonian, magnetisation, id_eq, ← Finset.mul_sum, Finset.sum_add_distrib,
    div_eq_mul_inv, ← Finset.sum_mul, hs]
  ring

private theorem trace_pow_roots (M : Matrix Bool Bool ℝ) (x y : ℝ)
    (hs : x + y = M true true + M false false)
    (hp : x * y = M true true * M false false - M true false * M false true)
    (n : ℕ) : (M ^ n).trace = x ^ n + y ^ n := by
  have hc : M ^ 2 = (x + y) • M - (x * y) • (1 : Matrix Bool Bool ℝ) := by
    rw [hs, hp, sq]
    ext i j
    cases i <;> cases j <;>
      simp [Matrix.mul_apply] <;> ring
  induction n using Nat.twoStepInduction with
  | zero => norm_num [Matrix.trace]
  | one => simpa [Matrix.trace, Fintype.sum_bool] using hs.symm
  | more n ih ih' =>
    rw [pow_add, hc, mul_sub, Matrix.mul_smul, Matrix.mul_smul, mul_one, ← pow_succ,
      Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, ih', ih, smul_eq_mul, smul_eq_mul]
    ring

/-- The two roots of the transfer matrix characteristic polynomial. Taking
`plus = true` gives the larger one. -/
def root (β J h : ℝ) (plus : Bool) : ℝ :=
  let a := exp (β * (J + h))
  let d := exp (β * (J - h))
  let b := exp (β * (-J))
  (a + d + spin plus * √((a - d)^2 + 4 * b^2)) / 2

/-- **Exact one-dimensional Ising partition sum** for a periodic chain at
arbitrary uniform field, without a thermodynamic limit. -/
theorem ringPartition_eq (n : ℕ) (β J h : ℝ) :
    ringPartition n β J h = root β J h true ^ (n + 1) + root β J h false ^ (n + 1) := by
  rw [ringPartition_eq_trace]
  apply trace_pow_roots
  · simp [root, transfer, spin]
    ring_nf
  · have hsq := Real.sq_sqrt (show 0 ≤ (exp (β * (J + h)) - exp (β * (J - h))) ^ 2 +
        4 * exp (β * (-J)) ^ 2 by positivity)
    simp [root, transfer, spin, show h * (1 + 1) / 2 = h by ring,
      show h * (-1 - 1) / 2 = -h by ring, ← sub_eq_add_neg] at *
    linear_combination -hsq / 4

/-- At zero field the two roots are the sum and difference of the parallel
and antiparallel bond weights. -/
theorem ringPartition_zero_field (n : ℕ) (β J : ℝ) :
    ringPartition n β J 0 = (exp (β * J) + exp (-(β * J))) ^ (n + 1) +
      (exp (β * J) - exp (-(β * J))) ^ (n + 1) := by
  rw [ringPartition_eq_trace]
  apply trace_pow_roots <;> simp [transfer, spin]
  ring

open Filter Topology

/-- At any finite field and coupling the larger root is positive and dominates
in absolute value, even when the smaller root is negative. -/
theorem root_gap (β J h : ℝ) : |root β J h false| < root β J h true := by
  have pos : 0 < exp (β * (J + h)) + exp (β * (J - h)) := by positivity
  have discr : 0 < √((exp (β * (J + h)) - exp (β * (J - h)))^2 +
      4 * exp (β * (-J))^2) := by positivity
  rw [mul_neg] at discr
  simp [root, spin, abs_lt]
  constructor <;> linarith

/-- Reduced pressure per spin in the infinite periodic chain. -/
theorem pressure_limit (β J h : ℝ) :
    Tendsto (fun n : ℕ => log (ringPartition n β J h) / (n + 1 : ℝ))
      atTop (𝓝 (log (root β J h true))) := by
  let a := root β J h true
  let b := root β J h false
  have ha : 0 < a := (abs_nonneg _).trans_lt (root_gap β J h)
  have gap : |b / a| < 1 := by
    rw [abs_div, abs_of_pos ha, div_lt_one ha]
    exact root_gap β J h
  have small := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one gap).comp
    (tendsto_add_atTop_nat 1)
  change Tendsto (fun n : ℕ => (b/a)^(n+1)) atTop (𝓝 0) at small
  have corr := small.const_add 1
  rw [add_zero] at corr
  have inf : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) (fun n => by simp)
      tendsto_natCast_atTop_atTop
  have lim := ((corr.log one_ne_zero).div_atTop inf).const_add (log a)
  rw [add_zero] at lim
  refine lim.congr' ?_
  filter_upwards [corr.eventually (lt_mem_nhds zero_lt_one)] with n hn
  change 0 < 1 + (b/a)^(n+1) at hn
  have fac : ringPartition n β J h = a^(n+1) * (1 + (b/a)^(n+1)) := by
    rw [ringPartition_eq, div_pow, mul_add, mul_one, mul_div_cancel₀ _ (pow_ne_zero _ ha.ne')]
  rw [fac, log_mul (pow_ne_zero _ ha.ne') hn.ne', log_pow, Nat.cast_add, Nat.cast_one]
  field_simp

/-- The limiting pressure is differentiable at every field for finite β.
In particular there is no field cusp at zero in this one-dimensional model. -/
theorem differentiable_pressure (β J : ℝ) :
    Differentiable ℝ (fun h => log (root β J h true)) := by
  intro h
  refine DifferentiableAt.log (f := fun x => root β J x true) ?_
    ((abs_nonneg _).trans_lt (root_gap β J h)).ne'
  simp only [root, spin, ite_true, one_mul]
  fun_prop (disch := positivity)

-- With no interactions or field each configuration has unit weight.
example (n : ℕ) (β : ℝ) : ringPartition n β 0 0 = 2 ^ (n + 1) := by
  rw [ringPartition_zero_field]
  norm_num

end

end PhyslibStatisticalMechanics.Ising
