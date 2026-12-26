/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Dynamics.Fluctuation
import PhyslibStatisticalMechanics.Ensembles.Response

/-!
# From detailed balance to Clausius and Carnot

Measure entropy in units of the Boltzmann constant and temperature in energy
units. Heat is positive into the system and work is positive out. During a
thermal step the Hamiltonian is fixed, so the change of mean energy is heat.
A reversible transition matrix means detailed balance with a bath. A process
using this matrix may still produce entropy.

The macroscopic cycle results allow any legs obeying the local entropy bound.
Other strokes, such as entropy-preserving isolated changes of energy levels,
can also be included. The Carnot bound uses cyclic energy and entropy balance.
-/

namespace PhyslibStatisticalMechanics.SecondLaw

open FiniteGibbs Real

variable {S : Type*} [Fintype S] {p : S → ℝ}

/-- Relative entropy to unnormalised Boltzmann weights equals reduced mean
energy minus entropy. The missing log partition sum cancels between states. -/
theorem relative_eq (hp : ∀ i, 0 < p i) (E : S → ℝ) (T : ℝ) :
    meanProduction p (fun i => exp (-(E i / T))) = mean p E / T - entropy p := by
  rw [meanProduction, mean, div_eq_mul_inv, Finset.sum_mul, entropy, tsum_fintype, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [production, log_div (hp i).ne' (exp_pos _).ne', log_exp, negMulLog]
  ring

/-- Microscopic second law at fixed energy levels. The excess of the entropy
change over heat divided by temperature is the one-step mean log ratio. -/
theorem entropy_balance (K : Transition S) (hp : IsProb p) (pos : ∀ i, 0 < p i)
    (E : S → ℝ) {T : ℝ} (hT : 0 < T)
    (db : K.DetailedBalance (fun i => exp (-(E i / T)))) :
    entropy (K.step p) - entropy p - (mean (K.step p) E - mean p E) / T =
      meanProduction (K.jumpLaw p) (K.reverseLaw (K.step p)) := by
  have hq := K.step_pos_of_stationary (fun i => exp_pos _) (K.stationary_of_detailedBalance db) hp pos
  rw [← K.relativeEntropy_drop (fun i => exp_pos _) db pos hq, relative_eq pos, relative_eq hq]
  field_simp
  ring

/-- The Clausius inequality follows from contraction of relative entropy
for a finite bath step with detailed balance and positive initial law. -/
theorem clausius_step (K : Transition S) (hp : IsProb p) (pos : ∀ i, 0 < p i)
    (E : S → ℝ) {T : ℝ} (hT : 0 < T)
    (db : K.DetailedBalance (fun i => exp (-(E i / T)))) :
    (mean (K.step p) E - mean p E) / T ≤ entropy (K.step p) - entropy p := by
  have le := K.relativeEntropy_step_le (fun i => exp_pos _) db hp pos
  have hq := K.step_pos_of_stationary (fun i => exp_pos _) (K.stationary_of_detailedBalance db) hp pos
  rw [relative_eq pos, relative_eq hq] at le
  rw [sub_div]
  field_simp at le ⊢
  linarith

/-- Summing the local bounds for a closed cycle. Each thermal leg has a
single bath. An isolated leg has zero heat and can use any positive T. -/
theorem clausius_cycle {I : Type*} [Fintype I] (Q T ΔS : I → ℝ)
    (bound : ∀ i, Q i / T i ≤ ΔS i) (cycle : ∑ i, ΔS i = 0) :
    ∑ i, Q i / T i ≤ 0 :=
  (Finset.sum_le_sum fun i _ => bound i).trans_eq cycle

/-- For a finite cyclic itinerary, local bounds suffice. The successor map
visits each state index once as an arrival, so the entropy increments telescope. -/
theorem clausius_itinerary {I : Type*} [Fintype I] (next : Equiv.Perm I)
    (Q T σ : I → ℝ) (bound : ∀ i, Q i / T i ≤ σ (next i) - σ i) :
    ∑ i, Q i / T i ≤ 0 := by
  apply clausius_cycle Q T _ bound
  rw [Finset.sum_sub_distrib, Equiv.sum_comp next σ, sub_self]

variable {Th Tc Qh Qc W : ℝ}

/-- Total reservoir entropy change for signed heats into a cyclic working body. -/
noncomputable def generated (Th Tc Qh Qc : ℝ) : ℝ := -(Qh / Th + Qc / Tc)

/-- The exact efficiency deficit of a two-bath cycle. Only the first law
and nonzero divisors are needed for this identity. -/
theorem efficiency_gap (hc : 0 < Tc) (hot : Tc < Th) (input : 0 < Qh)
    (energy : W = Qh + Qc) :
    1 - Tc / Th - W / Qh = Tc * generated Th Tc Qh Qc / Qh := by
  have hh := hc.trans hot
  rw [energy, generated]
  field_simp
  ring

/-- The two-reservoir Carnot bound under the first law and Clausius inequality.
Equality occurs exactly at zero entropy production. -/
theorem carnot (hc : 0 < Tc) (hot : Tc < Th) (input : 0 < Qh)
    (energy : W = Qh + Qc) (clausius : Qh / Th + Qc / Tc ≤ 0) :
    W / Qh ≤ 1 - Tc / Th ∧ (W / Qh = 1 - Tc / Th ↔ generated Th Tc Qh Qc = 0) := by
  have gap := efficiency_gap hc hot input energy
  constructor
  · rw [← sub_nonneg, gap]
    exact div_nonneg (mul_nonneg hc.le (neg_nonneg.mpr clausius)) input.le
  · rw [eq_comm, ← sub_eq_zero, gap, div_eq_zero_iff, mul_eq_zero,
      or_iff_right hc.ne', or_iff_left input.ne']

/-- A cyclic refrigerator extracting positive cold heat requires positive
work input. Its coefficient of performance is bounded by Tc / (Th - Tc). -/
theorem refrigerator (hc : 0 < Tc) (hot : Tc < Th) (cool : 0 < Qc)
    (energy : W = Qh + Qc) (clausius : Qh / Th + Qc / Tc ≤ 0) :
    0 < -W ∧ Qc / (-W) ≤ Tc / (Th - Tc) := by
  have hh := hc.trans hot
  have ht := sub_pos.mpr hot
  field_simp at clausius
  have h : Qc * (Th - Tc) ≤ Tc * (-W) := by rw [energy]; linarith
  have pos := pos_of_mul_pos_right ((mul_pos cool ht).trans_le h) hc.le
  exact ⟨pos, (div_le_div_iff₀ pos ht).mpr h⟩

/-- An engine alternates between two fixed spectra and baths. Level changes
between the contacts leave the state probabilities unchanged. Heat is the
change of mean energy during each contact. Returning to the original law and
spectrum makes their sum the net work delivered, by the first law. -/
theorem two_contact_engine (H C : Transition S) (hp : IsProb p) (pos : ∀ i, 0 < p i)
    (hotLevels coldLevels : S → ℝ) (hc : 0 < Tc) (hot : Tc < Th)
    (dh : H.DetailedBalance (fun i => exp (-(hotLevels i / Th))))
    (dc : C.DetailedBalance (fun i => exp (-(coldLevels i / Tc))))
    (closed : C.step (H.step p) = p)
    (qh : Qh = mean (H.step p) hotLevels - mean p hotLevels)
    (qc : Qc = mean p coldLevels - mean (H.step p) coldLevels)
    (input : 0 < Qh) :
    (Qh + Qc) / Qh ≤ 1 - Tc / Th := by
  have pos' := H.step_pos_of_stationary (fun i => exp_pos _)
    (H.stationary_of_detailedBalance dh) hp pos
  have h := clausius_step H hp pos hotLevels (hc.trans hot) dh
  have c := clausius_step C (H.isProb_step hp) pos' coldLevels hc dc
  rw [closed, ← qc] at c
  rw [← qh] at h
  exact (carnot hc hot input rfl (show Qh / Th + Qc / Tc ≤ 0 by linarith)).1

variable [Nonempty S]

/-- Idealised complete thermalisation. The final state is drawn from the
Gibbs distribution independently of the initial state. -/
noncomputable def thermalise (E : S → ℝ) (T : ℝ) : Transition S where
  prob _ := gibbs (fun i => E i / T)
  row _ := isProb_gibbs Summable.of_finite

/-- Complete thermalisation obeys detailed balance with the bath. -/
theorem thermalise_balance (E : S → ℝ) (T : ℝ) :
    (thermalise E T).DetailedBalance (fun i => exp (-(E i / T))) := by
  intro i j
  simp only [thermalise, gibbs]
  ring

/-- The equilibrium law after complete thermalisation. -/
theorem thermalise_step (E : S → ℝ) (T : ℝ) (hp : IsProb p) :
    (thermalise E T).step p = gibbs (fun i => E i / T) := by
  funext i
  simp only [Transition.step, thermalise, ← Finset.sum_mul, hp.sum_eq_one, one_mul]

/-- A finite Otto cycle with complete thermalisation. Change all energy
levels from E to rE and back with probabilities held fixed. The two heats
are the mean energy changes at fixed levels during the hot and cold steps.
For 1 < r < Th/Tc it delivers positive work at efficiency 1 − 1/r. -/
theorem otto (E : S → ℝ) (gap : ∃ i j, E i ≠ E j) (hc : 0 < Tc)
    {r : ℝ} (hr : 1 < r) (operating : r * Tc < Th) :
    let hot := fun i => r * E i
    let initial := gibbs (fun i => E i / Tc)
    let middle := (thermalise hot Th).step initial
    let final := (thermalise E Tc).step middle
    let q := mean middle hot - mean initial hot
    let w := q + (mean final E - mean middle E)
    final = initial ∧ 0 < q ∧ 0 < w ∧ w / q = 1 - 1/r ∧ w / q < 1 - Tc/Th := by
  intro hot initial middle final q w
  have hr' : 0 < r := by linarith
  have hh := (mul_pos hr' hc).trans operating
  have law : IsProb initial := isProb_gibbs Summable.of_finite
  have closed : final = initial :=
    thermalise_step _ _ ((thermalise hot Th).isProb_step law)
  have diff : 0 < mean middle E - mean initial E := by
    have inv : r / Th < 1 / Tc := (div_lt_div_iff₀ hh hc).mpr (by linarith)
    have h := strictAnti_meanEnergy E gap inv
    unfold meanEnergy at h
    unfold middle
    rw [thermalise_step _ _ law]
    simp only [hot, initial, div_mul_eq_mul_div, one_mul] at h ⊢
    exact sub_pos.mpr h
  have scale (u : S → ℝ) : mean u hot = r * mean u E := by
    unfold mean hot
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have heat : q = r * (mean middle E - mean initial E) := by
    unfold q
    rw [scale, scale, mul_sub]
  have work : w = (r - 1) * (mean middle E - mean initial E) := by
    unfold w
    rw [heat, closed]
    ring
  have eff : w / q = 1 - 1 / r := by
    rw [work, heat, mul_div_mul_right _ _ diff.ne']
    field_simp
  refine ⟨closed, heat.symm ▸ mul_pos hr' diff, work.symm ▸ mul_pos (sub_pos.mpr hr) diff,
    eff, ?_⟩
  rw [eff]
  exact sub_lt_sub_left ((div_lt_div_iff₀ hh hr').mpr (by linarith)) _

end PhyslibStatisticalMechanics.SecondLaw
