/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Dynamics.Markov

/-!
# Local updates on a finite lattice

A transition with a strictly positive power mixes at all times, including between
successive blocks. On a finite product, the ability to set one coordinate at a time
(including retaining its current value) suffices. The random scan heat bath and the
Metropolis chain with a uniform single-site proposal both have this property, even
for interacting energies. No bound uniform in the number of sites is asserted.
-/

noncomputable section

namespace PhyslibStatisticalMechanics.Transition

open Filter Topology

variable {S : Type*} [Fintype S] (K : Transition S) {p q : S → ℝ}

/-- The transition over a block of `m` steps, starting with the identity at zero. -/
def block : ℕ → Transition S := by
  classical
  exact Nat.rec
    ⟨fun i j => if i = j then 1 else 0, fun i =>
      ⟨fun j => ite_nonneg zero_le_one le_rfl, by
        simpa using hasSum_fintype (fun j => if i = j then (1 : ℝ) else 0)⟩⟩
    (fun _ L => ⟨fun i => K.step (L.prob i), fun i => K.isProb_step (L.row i)⟩)

/-- Forming a block agrees with iterating the action on laws. -/
theorem block_step (m : ℕ) : (K.block m).step = K.step^[m] := by
  classical
  induction m with
  | zero =>
    funext r j
    simp [block, step, mul_ite]
  | succ m ih =>
    rw [Function.iterate_succ', ← ih]
    funext r j
    change ∑ i, r i * K.step ((K.block m).prob i) j = K.step ((K.block m).step r) j
    simp only [step, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]

/-- Append an allowed edge to a positive-probability path. -/
theorem block_pos_succ {m : ℕ} {i j k : S}
    (h : 0 < (K.block m).prob i j) (e : 0 < K.prob j k) :
    0 < (K.block (m+1)).prob i k := by
  change 0 < ∑ x, (K.block m).prob i x * K.prob x k
  exact (mul_pos h e).trans_le (Finset.single_le_sum
    (f := fun x => (K.block m).prob i x * K.prob x k)
    (fun x _ => mul_nonneg (((K.block m).row i).nonneg x) ((K.row x).nonneg k))
    (Finset.mem_univ j))

/-- A positive power gives convergence from any initial distribution. The power
length and entrywise lower bound can depend on the state space. -/
theorem tendsto_of_block_pos [Nonempty S] (hp : IsProb p) (hq : IsProb q)
    (fixed : K.step q = q) {m : ℕ} (hm : 0 < m)
    (pos : ∀ i j, 0 < (K.block m).prob i j) :
    Tendsto (fun n : ℕ => K.step^[n] p) atTop (𝓝 q) := by
  obtain ⟨⟨a,b⟩, _, h⟩ := Finset.exists_min_image Finset.univ
    (fun v : S × S => (K.block m).prob v.1 v.2) Finset.univ_nonempty
  let ε := (K.block m).prob a b
  have hε : ε ≤ 1 := ((K.block m).row a).le_one b
  have common (i j : S) : ε * q j ≤ (K.block m).prob i j :=
    (mul_le_of_le_one_right (pos a b).le (hq.le_one j)).trans (h (i,j) (Finset.mem_univ _))
  have bound (n : ℕ) : distance (K.step^[n] p) q ≤ (1 - ε)^(n / m) * distance p q := by
    have rem := K.distance_iterate_le hp hq fixed hq (show (0 : ℝ) ≤ 1 by norm_num)
      (fun i j => by rw [zero_mul]; exact (K.row i).nonneg j) (n % m)
    simp only [sub_zero, one_pow, one_mul] at rem
    have mass : IsProb (K.step^[n % m] p) := by
      rw [← block_step]
      exact isProb_step _ hp
    have est := (K.block m).distance_iterate_le mass hq
      (by rw [block_step]; exact Function.iterate_fixed fixed m) hq hε common (n / m)
    rw [block_step, ← Function.iterate_mul, ← Function.iterate_add_apply,
      Nat.div_add_mod n m] at est
    exact est.trans (mul_le_mul_of_nonneg_left rem (pow_nonneg (sub_nonneg.mpr hε) _))
  have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hε)
    (sub_lt_self (1 : ℝ) (pos a b))).comp (Nat.tendsto_div_const_atTop hm.ne')).mul_const
      (distance p q)
  rw [zero_mul] at hlim
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hlim
  rw [Real.dist_eq]
  exact (Finset.single_le_sum (f := fun j => |(K.step^[n] p) j - q j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans (bound n)

section Sites

open scoped Classical

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]

/-- Two configurations agree away from site `a`. This includes the case of
two identical configurations, to allow padding a path with stays. -/
def agreeOff (a : ι) (x y : ι → A) : Prop := ∀ b, b ≠ a → x b = y b

/-- For any kernel allowing all single-site assignments, one can prescribe
the final configuration on a set of sites in exactly its cardinality many steps. -/
theorem block_pos_on (L : Transition (ι → A))
    (moves : ∀ a x y, agreeOff a x y → 0 < L.prob x y) (s : Finset ι)
    (x y : ι → A) (agree : ∀ b ∉ s, x b = y b) :
    0 < (L.block s.card).prob x y := by
  induction s using Finset.induction_on generalizing y with
  | empty =>
    have : x = y := funext fun b => agree b (by simp)
    subst y
    simp [block]
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha]
    let z := Function.update y a (x a)
    apply L.block_pos_succ (j := z)
    · apply ih
      intro b hb
      by_cases h : b = a
      · simp [z, h]
      · rw [show z b = y b from Function.update_of_ne h _ _]
        exact agree b (by simp [h, hb])
    · exact moves a z y fun b h => Function.update_of_ne h _ _

variable (w : (ι → A) → ℝ) (hw : ∀ x, 0 < w x)

/-- Weights restricted to configurations with the exterior fixed. -/
def fibreWeight (a : ι) (x y : ι → A) : ℝ := if agreeOff a x y then w y else 0

private theorem fibre_pos (a : ι) (x : ι → A) (pos : ∀ z, 0 < w z) :
    0 < ∑ y, fibreWeight w a x y := by
  apply Finset.sum_pos'
  · exact fun y _ => ite_nonneg (pos y).le le_rfl
  · exact ⟨x, Finset.mem_univ _, by
      rw [fibreWeight, ite_eq_left (show agreeOff a x x from fun _ _ => rfl)]
      exact pos x⟩

/-- Resample a chosen site from its exact conditional law. The weights can
be unnormalised and can include arbitrary interactions between sites. -/
def resample (a : ι) : Transition (ι → A) where
  prob x y := fibreWeight w a x y / ∑ z, fibreWeight w a x z
  row x := by
    have h := fibre_pos w a x hw
    constructor
    · exact fun y => div_nonneg (ite_nonneg (hw y).le le_rfl) h.le
    · have hs := (hasSum_fintype (fibreWeight w a x)).div_const (∑ z, fibreWeight w a x z)
      rwa [div_self h.ne'] at hs

/-- Balanced flow within each fibre and zero flow between different fibres. -/
theorem resample_detailedBalance (a : ι) : (resample w hw a).DetailedBalance w := by
  intro x y
  have rev : agreeOff a y x ↔ agreeOff a x y :=
    ⟨fun h b hb => (h b hb).symm, fun h b hb => (h b hb).symm⟩
  by_cases e : agreeOff a x y
  · have he : fibreWeight w a x = fibreWeight w a y := by
      funext z
      have iff : agreeOff a x z ↔ agreeOff a y z :=
        ⟨fun h b hb => (e b hb).symm.trans (h b hb), fun h b hb => (e b hb).trans (h b hb)⟩
      simp only [fibreWeight, iff]
    simp only [resample, he]
    simp only [fibreWeight, rev, e, ite_true,
      show agreeOff a y y from fun _ _ => rfl]
    ring
  · simp [resample, fibreWeight, rev, e]

variable [Nonempty ι]

/-- Random scan heat bath, choosing one site uniformly at each step. -/
def heatBath : Transition (ι → A) where
  prob x y := ∑ a, gibbs (fun _ : ι => 0) a * (resample w hw a).prob x y
  row x := by
    have h := isProb_gibbs (X := fun _ : ι => 0) (hasSum_fintype _).summable
    constructor
    · exact fun y => Finset.sum_nonneg fun a _ =>
        mul_nonneg (h.nonneg a) (((resample w hw a).row x).nonneg y)
    · convert hasSum_fintype
        (fun y => ∑ a, gibbs (fun _ : ι => 0) a * (resample w hw a).prob x y) using 1
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, fun a => ((resample w hw a).row x).sum_eq_one, mul_one]
      exact h.sum_eq_one.symm

/-- Randomised choice of site preserves detailed balance. -/
theorem heatBath_detailedBalance : (heatBath w hw).DetailedBalance w := by
  intro x y
  simp only [heatBath, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_left_comm, resample_detailedBalance w hw a x y, mul_left_comm]

/-- Every single-site change and every stay has positive probability. -/
theorem heatBath_pos (a : ι) (x y : ι → A) (e : agreeOff a x y) :
    0 < (heatBath w hw).prob x y := by
  have h := gibbs_pos (X := fun _ : ι => 0) (hasSum_fintype _).summable
  apply Finset.sum_pos'
  · exact fun b _ => mul_nonneg (h b).le (((resample w hw b).row x).nonneg y)
  · refine ⟨a, Finset.mem_univ _, mul_pos (h a) (div_pos ?_ (fibre_pos w a x hw))⟩
    simpa [fibreWeight, e] using hw y

/-- A change requiring two or more sites cannot occur in a single heat bath step. -/
theorem heatBath_zero (x y : ι → A) (h : ∀ a, ¬ agreeOff a x y) :
    (heatBath w hw).prob x y = 0 := by
  simp [heatBath, resample, fibreWeight, h]

variable [Nonempty A] {r : (ι → A) → ℝ}

/-- Convergence under detailed balance and positive single-site updates.
There is no assumption on the probability of simultaneous changes. -/
theorem tendsto_local (L : Transition (ι → A)) (mass : IsProb w) (hr : IsProb r)
    (balance : L.DetailedBalance w)
    (moves : ∀ a x y, agreeOff a x y → 0 < L.prob x y) :
    Tendsto (fun n : ℕ => L.step^[n] r) atTop (𝓝 w) :=
  L.tendsto_of_block_pos hr mass (L.stationary_of_detailedBalance balance)
    Fintype.card_pos (fun x y => L.block_pos_on moves Finset.univ x y
      (fun b hb => (hb (Finset.mem_univ b)).elim))

/-- Random scan heat bath converges to every strictly positive finite target law. -/
theorem tendsto_heatBath (mass : IsProb w) (hr : IsProb r) :
    Tendsto (fun n : ℕ => (heatBath w hw).step^[n] r) atTop (𝓝 w) :=
  tendsto_local w _ mass hr (heatBath_detailedBalance w hw) (heatBath_pos w hw)

/-- Every finite dimensionless cost gives a positive normalised target for
the heat bath. The initial law can be concentrated on a single configuration. -/
theorem tendsto_heatBath_gibbs (X : (ι → A) → ℝ) (hr : IsProb r) :
    Tendsto (fun n : ℕ =>
      (heatBath (gibbs X) (gibbs_pos (hasSum_fintype _).summable)).step^[n] r)
        atTop (𝓝 (gibbs X)) :=
  tendsto_heatBath _ _ (isProb_gibbs (hasSum_fintype _).summable) hr

variable [DecidableEq A]

/-- Local Metropolis converges under symmetric proposals which allow every
single-site assignment, including proposing the current value. -/
theorem tendsto_local_metropolis (L : Transition (ι → A)) (mass : IsProb w)
    (hr : IsProb r) (symm : ∀ x y, L.prob x y = L.prob y x)
    (moves : ∀ a x y, agreeOff a x y → 0 < L.prob x y) :
    Tendsto (fun n : ℕ => (L.metropolis w hw).step^[n] r) atTop (𝓝 w) := by
  refine tendsto_local w _ mass hr (L.metropolis_detailedBalance hw symm) ?_
  intro a x y e
  have h := mul_pos (moves a x y e) (div_pos (lt_min (hw x) (hw y)) (hw x))
  by_cases eq : x = y
  · subst y
    have bound : ∑ z, L.accepted w x z ≤ 1 := by
      refine le_trans ?_ (L.row x).sum_eq_one.le
      exact Finset.sum_le_sum fun z _ => mul_le_of_le_one_right ((L.row x).nonneg z)
        ((div_le_one (hw x)).2 (min_le_left _ _))
    exact h.trans_le (le_add_of_nonneg_right (by simp [sub_nonneg.mpr bound]))
  · simpa [metropolis, eq, accepted] using h

/-- A concrete local proposal draws the new site value uniformly, independently
of the other sites. The Metropolis correction then samples any finite Gibbs law. -/
theorem tendsto_site_metropolis_gibbs (X : (ι → A) → ℝ) (hr : IsProb r) :
    let L := heatBath (fun _ : ι → A => 1) (fun _ => zero_lt_one)
    Tendsto (fun n : ℕ =>
      (L.metropolis (gibbs X) (gibbs_pos (hasSum_fintype _).summable)).step^[n] r)
        atTop (𝓝 (gibbs X)) := by
  intro L
  refine tendsto_local_metropolis _ _ L (isProb_gibbs (hasSum_fintype _).summable) hr ?_
    (heatBath_pos _ _)
  intro x y
  simpa only [one_mul] using
    heatBath_detailedBalance (fun _ : ι → A => 1) (fun _ => zero_lt_one) x y

end Sites

end PhyslibStatisticalMechanics.Transition
