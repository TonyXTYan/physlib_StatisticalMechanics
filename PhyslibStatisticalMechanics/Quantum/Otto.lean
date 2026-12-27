/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Quantum.Thermalisation
import PhyslibStatisticalMechanics.Ensembles.QuantumModes

/-!
# The qubit Otto cycle with incomplete thermal contacts

Use energy units for temperature (k_B T). The ground level is zero and the
work strokes change only the gap. Work is positive **out** and heat positive
**in**. In a common energy basis, in the interaction picture, take the work
strokes to preserve the density matrix. The hot and cold contacts are the
generalised amplitude damping channels at their respective Gibbs populations.

Each contact retains a fraction of the previous population difference from
equilibrium, from zero for full thermalisation up to but excluding one.
An entire round is another such channel. Its unique periodic state gives the
heat received, work delivered, engine condition and strict Carnot bound.
The efficiency ratio is asserted only when the engine receives positive heat.
No relation between contact time and the retention factors is assumed.
-/

namespace PhyslibStatisticalMechanics.Quantum.Otto

open Thermalisation QuantumModes Real Filter Topology
open scoped ComplexOrder

noncomputable section

/-- Two ordered gaps and bath temperatures, with a strictly relaxing contact
at each temperature. Temperatures and gaps are in the same energy units. -/
structure Cycle where
  hotGap : ℝ
  coldGap : ℝ
  hotBath : ℝ
  coldBath : ℝ
  retainHot : ℝ
  retainCold : ℝ
  gap_pos : 0 < coldGap
  gap_lt : coldGap < hotGap
  bath_pos : 0 < coldBath
  bath_lt : coldBath < hotBath
  hot_contact : retainHot ∈ Set.Ico (0 : ℝ) 1
  cold_contact : retainCold ∈ Set.Ico (0 : ℝ) 1

variable (c : Cycle)

/-- Positive-temperature two-level Gibbs populations lie between zero and one. -/
theorem thermal_range (x : ℝ) : fermi x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [← fermi_probability]
  exact ⟨(fermi_isProb x).nonneg _, (fermi_isProb x).le_one _⟩

/-- For a reduced gap x, a contact with Gibbs target 1/(1 + exp x)
leaves the two-level Gibbs state invariant. -/
theorem gibbs_fixed (x t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    step (fermi x) t (state (fermiLaw x true) 0) = state (fermiLaw x true) 0 := by
  rw [fermi_probability]
  exact stationary (thermal_range x) ht

/-- Hot equilibrium excitation probability. -/
def hot : ℝ := fermi (c.hotGap / c.hotBath)

/-- Cold equilibrium excitation probability. -/
def cold : ℝ := fermi (c.coldGap / c.coldBath)

/-- The complete cycle, starting immediately after the cold contact. -/
def cycle (ρ : Qubit) : Qubit :=
  step (cold c) c.retainCold (step (hot c) c.retainHot ρ)

/-- Periodic population just before the hot contact. -/
def start : ℝ :=
  ((1 - c.retainCold) * cold c + c.retainCold * (1 - c.retainHot) * hot c) /
    (1 - c.retainCold * c.retainHot)

/-- Periodic population just after the hot contact. -/
def middle : ℝ := population (hot c) c.retainHot (start c)

/-- Net retention for the two contacts. -/
theorem retention : c.retainCold * c.retainHot ∈ Set.Ico (0 : ℝ) 1 := by
  exact ⟨mul_nonneg c.cold_contact.1 c.hot_contact.1,
    (mul_le_of_le_one_right c.cold_contact.1 c.hot_contact.2.le).trans_lt c.cold_contact.2⟩

/-- The periodic population is a convex combination of the two bath populations. -/
theorem start_range : start c ∈ Set.Icc (0 : ℝ) 1 := by
  have h := (retention c).2
  have a : 0 ≤ 1 - c.retainCold := sub_nonneg.mpr c.cold_contact.2.le
  have b : 0 ≤ c.retainCold * (1 - c.retainHot) :=
    mul_nonneg c.cold_contact.1 (sub_nonneg.mpr c.hot_contact.2.le)
  have hh : hot c ∈ Set.Icc (0 : ℝ) 1 := thermal_range _
  have hc : cold c ∈ Set.Icc (0 : ℝ) 1 := thermal_range _
  unfold start
  refine ⟨div_nonneg (add_nonneg (mul_nonneg a hc.1) (mul_nonneg b hh.1))
    (sub_nonneg.mpr h.le), (div_le_iff₀ (sub_pos.mpr h)).mpr ?_⟩
  linarith [mul_le_mul_of_nonneg_left hc.2 a, mul_le_mul_of_nonneg_left hh.2 b]

private theorem compose (p : ℝ) :
    population (cold c) c.retainCold (population (hot c) c.retainHot p) =
      population (start c) (c.retainCold * c.retainHot) p := by
  have h := (sub_pos.mpr (retention c).2).ne'
  unfold population start
  field_simp
  ring

/-- Two contacts compose to a single damping map on trace-one Hermitian
matrices. This accounts for the decay of coherence as well as population. -/
theorem effective {ρ : Qubit} (herm : ρ.IsHermitian) (tr : ρ.trace = 1) :
    cycle c ρ = step (start c) (c.retainCold * c.retainHot) ρ := by
  have hh : hot c ∈ Set.Icc (0 : ℝ) 1 := thermal_range _
  have hc : cold c ∈ Set.Icc (0 : ℝ) 1 := thermal_range _
  rw [normal_form herm tr, cycle,
    update hh ⟨c.hot_contact.1, c.hot_contact.2.le⟩,
    update hc ⟨c.cold_contact.1, c.cold_contact.2.le⟩,
    update (start_range c) ⟨(retention c).1, (retention c).2.le⟩, compose,
    sqrt_mul c.cold_contact.1, Complex.ofReal_mul, mul_assoc]

/-- The diagonal periodic state is the unique stationary density matrix. -/
theorem periodic_iff {ρ : Qubit} (psd : ρ.PosSemidef) (tr : ρ.trace = 1) :
    cycle c ρ = ρ ↔ ρ = state (start c) 0 := by
  rw [effective c psd.isHermitian tr]
  exact fixed_iff (start_range c) (retention c) psd tr

/-- Every input density matrix tends to the periodic state under repeated
cycles, without requiring it to start in a diagonal state. -/
theorem tends_periodic {ρ : Qubit} (psd : ρ.PosSemidef) (tr : ρ.trace = 1) :
    Tendsto (fun n : ℕ => (cycle c)^[n] ρ) atTop (𝓝 (state (start c) 0)) := by
  let f := step (start c) (c.retainCold * c.retainHot)
  have eq (n : ℕ) : (cycle c)^[n] ρ = f^[n] ρ ∧
      (f^[n] ρ).PosSemidef ∧ (f^[n] ρ).trace = 1 := by
    induction n with
    | zero => simp only [Function.iterate_zero_apply, psd, tr, and_self]
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1]
      exact ⟨effective c ih.2.1.isHermitian ih.2.2, positive _ _ ih.2.1,
        (Thermalisation.trace (start_range c) ⟨(retention c).1, (retention c).2.le⟩ _).trans
          ih.2.2⟩
  simp_rw [fun n => (eq n).1]
  exact relaxes (start_range c) (retention c) psd tr

/-- Fraction of the full-contact population swing left by incomplete contacts. -/
def fraction : ℝ :=
  ((1 - c.retainHot) * (1 - c.retainCold)) / (1 - c.retainCold * c.retainHot)

/-- The factor is positive and at most one. -/
theorem fraction_range : fraction c ∈ Set.Ioc (0 : ℝ) 1 := by
  have d := sub_pos.mpr (retention c).2
  unfold fraction
  refine ⟨div_pos (mul_pos (sub_pos.mpr c.hot_contact.2) (sub_pos.mpr c.cold_contact.2)) d,
    (div_le_iff₀ d).mpr ?_⟩
  linarith [mul_nonneg c.hot_contact.1 (sub_nonneg.mpr c.cold_contact.2.le),
    mul_nonneg c.cold_contact.1 (sub_nonneg.mpr c.hot_contact.2.le)]

/-- The sign of the change during the hot contact matches that of the
difference between the equilibrium populations. -/
theorem swing : middle c - start c = fraction c * (hot c - cold c) := by
  have h := (sub_pos.mpr (retention c).2).ne'
  unfold middle population start fraction
  have h' : 1 - c.retainHot * c.retainCold ≠ 0 := by rwa [mul_comm]
  field_simp [h, h']
  ring

/-- Signed heat received from the hot bath at the fixed large gap. -/
def hotHeat : ℝ := c.hotGap * (middle c - start c)

/-- Signed heat received from the cold bath at the fixed small gap. -/
def coldHeat : ℝ := c.coldGap * (start c - middle c)

/-- Work delivered in the gap decrease minus work supplied in the gap increase. -/
def workOut : ℝ :=
  (c.hotGap - c.coldGap) * middle c - (c.hotGap - c.coldGap) * start c

/-- Energy conservation includes both work strokes and the two contacts. -/
theorem first_law : workOut c = hotHeat c + coldHeat c := by
  unfold workOut hotHeat coldHeat
  ring

/-- Incomplete contacts rescale the output work of the fully thermalised cycle. -/
theorem work_eq :
    workOut c = (c.hotGap - c.coldGap) * fraction c * (hot c - cold c) := by
  rw [workOut, ← mul_sub, swing, mul_assoc]

/-- Positive delivered work is equivalent to a smaller reduced gap at the hot bath. -/
theorem engine_iff :
    0 < workOut c ↔ c.hotGap / c.hotBath < c.coldGap / c.coldBath := by
  have h := mul_pos (sub_pos.mpr c.gap_lt) (fraction_range c).1
  rw [work_eq, mul_pos_iff_of_pos_left h, sub_pos, cold, hot, fermi, fermi,
    one_div, one_div, inv_lt_inv₀ (by positivity) (by positivity),
    add_lt_add_iff_right, exp_lt_exp]

/-- A working engine takes heat in at the hot bath, releases it at the cold
bath and has the ideal Otto efficiency strictly below Carnot. -/
theorem efficiency (engine : 0 < workOut c) :
    0 < hotHeat c ∧ coldHeat c < 0 ∧
    workOut c / hotHeat c = 1 - c.coldGap / c.hotGap ∧
    workOut c / hotHeat c < 1 - c.coldBath / c.hotBath := by
  have dh := c.gap_pos.trans c.gap_lt
  have th := c.bath_pos.trans c.bath_lt
  have pos : 0 < middle c - start c := by
    rw [workOut, ← mul_sub] at engine
    exact pos_of_mul_pos_right engine (sub_pos.mpr c.gap_lt).le
  have ratio : workOut c / hotHeat c = 1 - c.coldGap / c.hotGap := by
    rw [workOut, ← mul_sub, hotHeat, mul_div_mul_right _ _ pos.ne']
    field_simp
  refine ⟨mul_pos dh pos, mul_neg_of_pos_of_neg c.gap_pos (by linarith), ratio, ?_⟩
  rw [ratio, sub_lt_sub_iff_left]
  have h := (div_lt_div_iff₀ th c.bath_pos).mp ((engine_iff c).mp engine)
  exact (div_lt_div_iff₀ th dh).mpr (by linarith)

/-- At equal reduced gaps both heats and the output work vanish. No
efficiency is assigned to this zero-input boundary. -/
theorem stall (equal : c.hotGap / c.hotBath = c.coldGap / c.coldBath) :
    hotHeat c = 0 ∧ coldHeat c = 0 ∧ workOut c = 0 := by
  have e : hot c = cold c := by rw [hot, cold, equal]
  have h : middle c = start c := sub_eq_zero.mp (by rw [swing, e, sub_self, mul_zero])
  simp [first_law, hotHeat, coldHeat, h]

/-- Reversing the reduced-gap inequality makes the cycle extract cold heat
at the expense of work. The coefficient of performance is independent of
contact duration within this model. -/
theorem refrigerator (cool : c.coldGap / c.coldBath < c.hotGap / c.hotBath) :
    0 < coldHeat c ∧ hotHeat c < 0 ∧ workOut c < 0 ∧
      coldHeat c / (-workOut c) = c.coldGap / (c.hotGap - c.coldGap) := by
  have less : hot c < cold c := by
    rw [hot, cold, fermi, fermi, one_div, one_div, inv_lt_inv₀ (by positivity) (by positivity),
      add_lt_add_iff_right, exp_lt_exp]
    exact cool
  have h : middle c - start c < 0 := by
    rw [swing]
    exact mul_neg_of_pos_of_neg (fraction_range c).1 (sub_neg.mpr less)
  have h' : 0 < start c - middle c := by linarith
  rw [workOut, ← mul_sub, hotHeat, coldHeat]
  refine ⟨mul_pos c.gap_pos h', mul_neg_of_pos_of_neg (c.gap_pos.trans c.gap_lt) h,
    mul_neg_of_pos_of_neg (sub_pos.mpr c.gap_lt) h, ?_⟩
  rw [← mul_neg, neg_sub, mul_div_mul_right _ _ h'.ne']

/-! ### Reset fractions, including an idle contact

The fraction a reset by a contact is one minus its retention. The following
population results allow equal gaps, equal bath temperatures and one contact
to be omitted. If both are omitted every state is periodic and there is no
unique starting population. The strict operating theorems above concern two
active contacts and strictly ordered gaps and bath temperatures.
-/

/-- Periodic starting population for reset fractions a (hot) and b (cold),
with hot and cold thermal targets u and v. -/
def afterCold (a b u v : ℝ) : ℝ :=
  ((1-b)*a*u + b*v) / ((1-b)*a + b)

private theorem active {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (h : 0 < a+b) : 0 < (1-b)*a+b := by
  rcases hb.1.eq_or_lt with e | h'
  · rw [← e, sub_zero, one_mul, add_zero]
    simpa [← e] using h
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hb.2) ha.1) h'

/-- A unique periodic population exists when either contact is active.
The swing formula includes zero heat for a missing hot or cold contact. -/
theorem reset_orbit {a b u v : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (h : 0 < a+b)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    let p := afterCold a b u v
    p ∈ Set.Icc (0 : ℝ) 1 ∧
    (∀ x, population v (1-b) (population u (1-a) x) = x ↔ x = p) ∧
    population u (1-a) p - p = a*b/((1-b)*a+b) * (u-v) := by
  have pos := active ha hb h
  have left := mul_nonneg (sub_nonneg.mpr hb.2) ha.1
  unfold afterCold population
  refine ⟨⟨div_nonneg (add_nonneg (mul_nonneg left hu.1) (mul_nonneg hb.1 hv.1))
    pos.le, (div_le_iff₀ pos).mpr ?_⟩, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hu.2 left, mul_le_mul_of_nonneg_left hv.2 hb.1]
  · intro x
    rw [eq_div_iff pos.ne']
    constructor <;> intro e <;> linarith
  · rw [div_mul_eq_mul_div, eq_div_iff pos.ne']
    have balance := div_mul_cancel₀ ((1-b)*a*u+b*v) pos.ne'
    linear_combination -a * balance

/-- The reset parametrisation and the two strictly relaxing Kraus contacts
give exactly the same pre-hot population. -/
theorem afterCold_eq :
    afterCold (1-c.retainHot) (1-c.retainCold) (hot c) (cold c) = start c := by
  unfold afterCold start
  congr 1 <;> ring

/-- The bath entropy change in a periodic cycle is non-negative. This also
covers equal gaps, equal temperatures and the one-contact case. -/
theorem reset_entropy {a b h k t s : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (contact : 0 < a+b)
    (ht : 0 < t) (hs : 0 < s) :
    let u := fermi (h/t)
    let v := fermi (k/s)
    let p := afterCold a b u v
    let p' := population u (1-a) p
    0 ≤ -(h*(p'-p)/t + k*(p-p')/s) := by
  intro u v p p'
  have rate := div_nonneg (mul_nonneg ha.1 hb.1) (active ha hb contact).le
  have swing' : p' - p = a*b/((1-b)*a+b) * (u-v) :=
    (reset_orbit ha hb contact (thermal_range _) (thermal_range _)).2.2
  have opposite : StrictAnti fermi := by
    intro x y less
    rw [fermi, fermi, one_div, one_div, inv_lt_inv₀ (by positivity) (by positivity),
      add_lt_add_iff_right, exp_lt_exp]
    exact less
  have prod : 0 ≤ (u-v)*(k/s-h/t) := by
    rcases le_total (h/t) (k/s) with le | le
    · exact mul_nonneg (sub_nonneg.mpr (opposite.antitone le)) (sub_nonneg.mpr le)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (opposite.antitone le))
        (sub_nonpos.mpr le)
  refine (mul_nonneg rate prod).trans_eq ?_
  rw [← mul_assoc, ← swing']
  field_simp
  ring

end

end PhyslibStatisticalMechanics.Quantum.Otto
