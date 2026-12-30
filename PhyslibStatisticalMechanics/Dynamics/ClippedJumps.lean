/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Dynamics.Markov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Clipping jump probabilities in a two-state sampler

A trial can support at most the probability of proposing the move and passing
any preliminary acceptance test. Take this capacity as given in each direction.
The realised jump probability is the smaller of the requested probability and
the capacity. The remaining probability stays on the diagonal.

All probabilities refer to one step. Positive current goes from `false` to
`true`. If the intended chain satisfies detailed balance with nonzero flow,
the clipped chain preserves that law exactly when the two directions retain
the same fraction of their requested probabilities.
-/

namespace PhyslibStatisticalMechanics.ClippedJumps

noncomputable section

/-- Two rows with forward probability `u` and reverse probability `v`. -/
def chain (u v : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    Transition Bool where
  prob i j := if i = j then 1 - (if i then v else u) else (if i then v else u)
  row i := by
    constructor
    · intro j
      cases i <;> cases j
      · exact sub_nonneg.mpr hu.2
      · exact hu.1
      · exact hv.1
      · exact sub_nonneg.mpr hv.2
    · convert hasSum_fintype _ using 1
      rw [Fintype.sum_bool]
      cases i <;> simp <;> ring

/-- Cap the forward and reverse jumps separately and put all rejections back
on the diagonal. A capacity above one has no effect. -/
def clip (K : Transition Bool) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : Transition Bool :=
  chain (min (K.prob false true) x) (min (K.prob true false) y)
    ⟨le_min ((K.row false).nonneg true) hx, (min_le_left _ _).trans ((K.row false).le_one true)⟩
    ⟨le_min ((K.row true).nonneg false) hy, (min_le_left _ _).trans ((K.row true).le_one false)⟩

/-- Probability flowing into `true` minus probability flowing out, per step. -/
def current (K : Transition Bool) (p : Bool → ℝ) : ℝ :=
  p false * K.prob false true - p true * K.prob true false

variable (K : Transition Bool) (p : Bool → ℝ)

/-- The current is the one-step change in the mass of the second state. -/
theorem change_eq_current : K.step p true - p true = current K p := by
  have row := (K.row true).sum_eq_one
  rw [Fintype.sum_bool] at row
  have h : K.prob true true = 1 - K.prob true false := by linarith
  rw [Transition.step, Fintype.sum_bool, h, current]
  ring

/-- With two states there is just one independent detailed balance equation. -/
theorem balance_iff : K.DetailedBalance p ↔ current K p = 0 := by
  rw [current, sub_eq_zero]
  constructor
  · exact fun h => h false true
  · intro h i j
    cases i <;> cases j
    · rfl
    · exact h
    · exact h.symm
    · rfl

/-- For two states, stationarity and zero current are equivalent. -/
theorem stationary_iff : K.step p = p ↔ current K p = 0 := by
  constructor
  · intro h
    rw [← change_eq_current, h, sub_self]
  · exact fun h => K.stationary_of_detailedBalance ((balance_iff K p).mpr h)

/-- When at least one jump is possible the stationary mass of `true` is
the forward probability divided by the sum of the two jump probabilities. -/
theorem stationary_mass_iff (hp : IsProb p) (h : 0 < K.prob false true + K.prob true false) :
    K.step p = p ↔ p true = K.prob false true / (K.prob false true + K.prob true false) := by
  have mass := hp.sum_eq_one
  rw [Fintype.sum_bool] at mass
  have hfalse : p false = 1 - p true := by linarith
  rw [stationary_iff, current, hfalse, eq_div_iff h.ne']
  constructor <;> intro he <;> nlinarith only [he]

variable {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)

/-- The capped current at any initial weights. -/
theorem clipped_current :
    current (clip K x y hx hy) p =
      p false * min (K.prob false true) x - p true * min (K.prob true false) y := by
  rfl

/-- For initially balanced jumps, equal retained fractions preserve balance
even if both jumps are clipped. When the common flow vanishes, any fractions work. -/
theorem preserves_iff (balanced : K.DetailedBalance p) {s t : ℝ}
    (forward : min (K.prob false true) x = s * K.prob false true)
    (reverse : min (K.prob true false) y = t * K.prob true false) :
    (clip K x y hx hy).DetailedBalance p ↔ s = t ∨ p false * K.prob false true = 0 := by
  have factor : current (clip K x y hx hy) p = (s - t) * (p false * K.prob false true) := by
    rw [clipped_current, forward, reverse]
    calc
      _ = s * (p false * K.prob false true) - t * (p true * K.prob true false) := by ring
      _ = _ := by rw [← balanced false true, sub_mul]
  rw [balance_iff, factor, mul_eq_zero, sub_eq_zero]

/-- A common cap changes the law. The initial jumps are 1/5 and 2/5, balanced
at (2/3, 1/3). Capping both at 3/10 creates a forward current of 1/30 at
that law. The new stationary distribution is (3/5, 2/5). -/
theorem common_cap_counterexample :
    let K := chain (1/5) (2/5) (by constructor <;> norm_num) (by constructor <;> norm_num)
    let L := clip K (3/10) (3/10) (by norm_num) (by norm_num)
    let p : Bool → ℝ := fun i => if i then 1/3 else 2/3
    let q : Bool → ℝ := fun i => if i then 2/5 else 3/5
    IsProb p ∧ K.DetailedBalance p ∧ current L p = 1/30 ∧ L.step p ≠ p ∧
      IsProb q ∧ L.step q = q := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro i
      cases i <;> norm_num
    · convert hasSum_fintype _ using 1
      rw [Fintype.sum_bool]
      norm_num
  · rw [balance_iff]
    norm_num [current, chain]
  · norm_num [current, clip, chain, min_def]
  · intro h
    have hz := (stationary_iff _ _).mp h
    norm_num [current, clip, chain, min_def] at hz
  · constructor
    · intro i
      cases i <;> norm_num
    · convert hasSum_fintype _ using 1
      rw [Fintype.sum_bool]
      norm_num
  · rw [stationary_iff]
    norm_num [current, clip, chain, min_def]

end

end PhyslibStatisticalMechanics.ClippedJumps
