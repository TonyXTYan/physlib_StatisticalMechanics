/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Local equivalence of ensembles for two-level sites

With one unit of excitation energy per occupied site, the microcanonical ensemble
is uniform on the `k`-subsets of the `n` labelled sites. Observe a prescribed binary
word on a fixed block. Its probability is the number of completions divided by
the shell size. For any sequence of shells with limiting density `p`, the word
probability tends to its value for independent Bernoulli sites of parameter `p`.

For a finite dimensionless field `x`, the choice `p = exp x / (1 + exp x)` gives
canonical weights at `x = -β`, or grand canonical weights at `x = β(μ - 1)`.
With this unit energy gap the positive-temperature canonical case has `0 < p < 1/2`.
The general density limit concerns the probabilities of fixed words.
This is local convergence. A measurement of the entire system can still distinguish
an exact count from a fluctuating count.
-/

@[expose] public section

noncomputable section
namespace PhyslibStatisticalMechanics.BinarySites

open Nat Filter Topology Real

/-- Labelled configurations of `n` sites with exactly `k` excitations. -/
def shell (n k : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard k

/-- Counting the allowed microstates. -/
theorem shell_card (n k : ℕ) : (shell n k).card = n.choose k := by
  simp [shell, Finset.card_powersetCard]

/-- Probability of a *specified* word with `a` ones and `b` zeros in the uniform
shell. The numerator counts assignments on the remaining labelled sites.
An impossible word or shell is assigned zero. -/
def wordProbability (n k a b : ℕ) : ℝ :=
  if a ≤ k ∧ b ≤ n - k then
    ((shell (n - (a + b)) (k - a)).card : ℝ) / (shell n k).card
  else 0

/-- The counting ratio is the uniform probability of the cylinder event.
The prescribed occupied sites A and empty sites B may be anywhere in the
system. Removing A gives a bijection with configurations on the free sites. -/
theorem wordProbability_event {n k : ℕ} (hk : k ≤ n) (A B : Finset (Fin n))
    (hab : Disjoint A B) :
    wordProbability n k A.card B.card =
      (((shell n k).filter fun s => A ⊆ s ∧ Disjoint s B).card : ℝ) / (shell n k).card := by
  let free := (Finset.univ : Finset (Fin n)) \ (A ∪ B)
  have hfree : free.card = n - (A.card + B.card) := by
    simp [free, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_union_of_disjoint hab]
  have outside (t : Finset (Fin n)) (ht : t ⊆ free) : Disjoint t A ∧ Disjoint t B := by
    constructor <;> apply Finset.disjoint_left.mpr
    · exact fun _ h ha => (Finset.mem_sdiff.mp (ht h)).2 (Finset.mem_union_left _ ha)
    · exact fun _ h hb => (Finset.mem_sdiff.mp (ht h)).2 (Finset.mem_union_right _ hb)
  unfold wordProbability
  split
  · next ok =>
      have bij : ((shell n k).filter fun s => A ⊆ s ∧ Disjoint s B).card =
          (free.powersetCard (k - A.card)).card := by
        refine Finset.card_bij' (fun s _ => s \ A) (fun t _ => t ∪ A) ?_ ?_ ?_ ?_
        · intro s hs
          obtain ⟨mem, sub, disj⟩ := Finset.mem_filter.mp hs
          refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
          · intro i hi
            obtain ⟨si, ai⟩ := Finset.mem_sdiff.mp hi
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hi' =>
              (Finset.mem_union.mp hi').elim ai (Finset.disjoint_left.mp disj si)⟩
          · rw [Finset.card_sdiff_of_subset sub, (Finset.mem_powersetCard.mp mem).2]
        · intro t ht
          obtain ⟨sub, size⟩ := Finset.mem_powersetCard.mp ht
          obtain ⟨da, db⟩ := outside t sub
          refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right, ?_⟩
          · rw [Finset.card_union_of_disjoint da, size, Nat.sub_add_cancel ok.1]
          · exact Finset.disjoint_union_left.mpr ⟨db, hab⟩
        · exact fun _ hs => Finset.sdiff_union_of_subset (Finset.mem_filter.mp hs).2.1
        · exact fun t ht => Finset.union_sdiff_cancel_right
            (outside t (Finset.mem_powersetCard.mp ht).1).1
      rw [bij, Finset.card_powersetCard, hfree, shell_card]
  · next bad =>
      have empty : ((shell n k).filter fun s => A ⊆ s ∧ Disjoint s B) = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun s hs => bad ?_
        obtain ⟨mem, sub, disj⟩ := Finset.mem_filter.mp hs
        have size : s.card = k := (Finset.mem_powersetCard.mp mem).2
        have bound := Finset.card_le_univ (s ∪ B)
        rw [Finset.card_union_of_disjoint disj, Fintype.card_fin] at bound
        have := Finset.card_le_card sub
        omega
      simp [empty]

private theorem count_identity {n k a b : ℕ} (hk : k ≤ n) (ha : a ≤ k) (hb : b ≤ n-k) :
    (n - (a+b)).choose (k-a) * n.descFactorial (a+b) =
      k.descFactorial a * (n-k).descFactorial b * n.choose k := by
  have h₁ := choose_mul_factorial_mul_factorial (show k-a ≤ n-(a+b) by omega)
  rw [show n-(a+b)-(k-a) = n-k-b by omega] at h₁
  apply Nat.mul_right_cancel (Nat.mul_pos (factorial_pos (k-a)) (factorial_pos (n-k-b)))
  calc
    _ = ((n - (a+b)).choose (k-a) * (k-a)! * (n-k-b)!) * n.descFactorial (a+b) := by ring
    _ = n ! := by rw [h₁, factorial_mul_descFactorial (by omega)]
    _ = n.choose k * ((k-a)! * k.descFactorial a) * ((n-k-b)! * (n-k).descFactorial b) := by
      rw [factorial_mul_descFactorial ha, factorial_mul_descFactorial hb,
        choose_mul_factorial_mul_factorial hk]
    _ = _ := by ring

/-- The exact sampling-without-replacement formula, including impossible words. -/
theorem wordProbability_eq {n k a b : ℕ} (hk : k ≤ n) (hsize : a + b ≤ n) :
    wordProbability n k a b =
      (k.descFactorial a : ℝ) * (n-k).descFactorial b / n.descFactorial (a+b) := by
  unfold wordProbability
  simp only [shell_card]
  split
  · next h =>
      have hp : (0 : ℝ) < n.choose k := by exact_mod_cast choose_pos hk
      have hq : (0 : ℝ) < n.descFactorial (a+b) := by exact_mod_cast descFactorial_pos.mpr hsize
      apply (div_eq_div_iff hp.ne' hq.ne').mpr
      exact_mod_cast count_identity hk h.1 h.2
  · next h =>
      rcases not_and_or.mp h with h | h
      · simp [descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge h)]
      · simp [descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge h)]

private theorem falling_limit {k : ℕ → ℕ} {p : ℝ} (hp : 0 ≤ p)
    (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 p)) (a : ℕ) :
    Tendsto (fun n => ((k n).descFactorial a : ℝ) / (n : ℝ) ^ a) atTop (𝓝 (p ^ a)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hl : Tendsto (fun n => ((k n - a : ℕ) : ℝ) / n) atTop (𝓝 p) := by
      have lim := (hk.sub (tendsto_const_div_atTop_nhds_zero_nat (a : ℝ))).max
        (tendsto_const_nhds (x := (0 : ℝ)))
      rw [sub_zero, max_eq_left hp] at lim
      refine lim.congr' (Eventually.of_forall fun n => ?_)
      dsimp only
      rw [← sub_div]
      rcases le_total a (k n) with h | h
      · rw [Nat.cast_sub h, max_eq_left (div_nonneg (sub_nonneg.mpr (by exact_mod_cast h))
          (by positivity))]
      · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_div,
          max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast h))
            (by positivity))]
    rw [_root_.pow_succ']
    exact (hl.mul ih).congr' (Eventually.of_forall fun n => by
      dsimp only
      rw [descFactorial_succ, Nat.cast_mul, _root_.div_mul_div_comm, _root_.pow_succ'])

/-- At fixed block size, every pattern has the independent-site probability in the
limit. This includes the endpoint densities 0 and 1. -/
theorem local_equivalence {k : ℕ → ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (hle : ∀ n, k n ≤ n) (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 p)) (a b : ℕ) :
    Tendsto (fun n => wordProbability n (k n) a b) atTop (𝓝 (p ^ a * (1-p) ^ b)) := by
  have full : Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_self (by positivity : (n : ℝ) ≠ 0)).symm
  have rest : Tendsto (fun n => ((n - k n : ℕ) : ℝ) / n) atTop (𝓝 (1-p)) :=
    (full.sub hk).congr' (Eventually.of_forall fun n => by dsimp only; rw [Nat.cast_sub (hle n), sub_div])
  have lim := ((falling_limit h0 hk a).mul (falling_limit (sub_nonneg.mpr h1) rest b)).div
    (falling_limit zero_le_one full (a+b)) (by simp)
  rw [one_pow, div_one] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_ge_atTop (a+b), eventually_gt_atTop 0] with n hn hn'
  simp only [Pi.div_apply]
  rw [wordProbability_eq (hle n) hn, _root_.div_mul_div_comm, ← pow_add, div_div_div_cancel_right₀]
  positivity

/-- An explicit sequence of shells realising the canonical local limit for any
finite field. The exponent counts occupied sites in a particular word. -/
theorem canonical_limit (x : ℝ) (a b : ℕ) :
    let p := exp x / (1 + exp x)
    Tendsto (fun n : ℕ => wordProbability n ⌊p * n⌋₊ a b) atTop
      (𝓝 (exp (a * x) / (1 + exp x) ^ (a + b))) := by
  intro p
  have hp : 0 ≤ p := by unfold p; positivity
  have h1 : p ≤ 1 := (div_le_one (by positivity : 0 < 1 + exp x)).mpr (by linarith)
  have hle : ∀ n : ℕ, ⌊p * n⌋₊ ≤ n := by
    intro n
    exact Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) h1)
  have hk := (tendsto_nat_floor_mul_div_atTop hp).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have one : 1 - p = 1 / (1 + exp x) := by
    unfold p
    field_simp
    ring
  have lim := local_equivalence hp h1 hle hk a b
  rw [one, div_pow, div_pow, one_pow,
    _root_.div_mul_div_comm, mul_one, ← pow_add, ← exp_nat_mul] at lim
  exact lim

end PhyslibStatisticalMechanics.BinarySites
