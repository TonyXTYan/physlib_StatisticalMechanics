/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Relativistic.Distribution

/-!
# The relativistic Boltzmann H-theorem on a finite velocity set

A homogeneous gas has equally weighted momentum cells. Each channel
describes a reversible binary collision, listed once, with the same
non-negative rate coefficient in each direction. The classical collision
model uses products of incoming occupations (molecular chaos). Relativistic
kinematics enters through conservation of the entire four-momentum, with
rest energy included.

The sign and equality case of entropy production hold for an arbitrary
finite network. Monotonicity assumes a differentiable solution with
strictly positive occupations. For one elastic centre-of-momentum
channel we construct such a solution and obtain the exact relaxation
rate. This does not take a continuum limit or prove that all equilibria
of a sparse network are thermal.
-/

namespace PhyslibStatisticalMechanics.CollisionEntropy

open Real MassShell Set Matrix Filter
open scoped Topology

noncomputable section

/-- Forward direction: a,b → c,d. Reverse direction: c,d → a,b. -/
structure Channel (ι : Type*) where
  a : ι
  b : ι
  c : ι
  d : ι

variable {ι κ : Type*}

/-- Change in the total one-particle observable in one forward event. -/
def jump (r : Channel ι) (g : ι → ℝ) := g r.c + g r.d - (g r.a + g r.b)

/-- The on-shell collision constraint on the four-vectors. Requiring
individual momenta to lie on the future shell is separate. -/
def Conserves (r : Channel ι) (p : ι → Four) : Prop :=
  p r.a + p r.b = p r.c + p r.d

/-- Conservation survives a common Lorentz transformation. -/
theorem conserves_transform {r : Channel ι} {p : ι → Four}
    (h : Conserves r p) (Λ : LorentzGroup 3) :
    Conserves r (fun i => Λ.1 *ᵥ p i) := by
  unfold Conserves
  rw [← mulVec_add, ← mulVec_add, h]

/-- Forward pair product. -/
def forward (r : Channel ι) (f : ι → ℝ) := f r.a * f r.b

/-- Reverse pair product. -/
def reverse (r : Channel ι) (f : ι → ℝ) := f r.c * f r.d

/-- Departure from balance before multiplying by the rate coefficient. -/
def imbalance (r : Channel ι) (f : ι → ℝ) := forward r f - reverse r f

/-- The Maxwell–Jüttner occupation is balanced on each conserving
channel, in every frame. -/
theorem detailed_balance {r : Channel ι} {p : ι → Four}
    (h : Conserves r p) (β μ : ℝ) (u : Four) :
    imbalance r (fun i => distribution β μ u (p i)) = 0 := by
  unfold imbalance forward reverse distribution
  rw [sub_eq_zero, ← exp_add, ← exp_add]
  have e := congrArg (pair u) h
  rw [pair_add, pair_add] at e
  congr 1
  linear_combination -β * e

/-- The sign of entropy production in one channel depends only on
its forward and reverse rates. -/
def dissipation (a b : ℝ) := (a - b) * (log a - log b)

/-- Non-negative production for positive forward and reverse rates. -/
theorem dissipation_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ dissipation a b := by
  rcases le_total a b with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
      (sub_nonpos.mpr (log_le_log ha h))
  · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (log_le_log hb h))

/-- Production stops precisely at detailed balance. -/
theorem dissipation_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    dissipation a b = 0 ↔ a = b := by
  rw [dissipation, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  exact ⟨fun h => h.elim id (strictMonoOn_log.injOn ha hb), Or.inl⟩

/-- Each entry counts outgoing copies minus incoming copies of a cell.
This convention also handles collisions involving repeated indices. -/
def change [DecidableEq ι] (r : Channel ι) (i : ι) : ℝ :=
  jump r (fun j => if i = j then 1 else 0)

/-- Gain minus loss for specified signed forward rates. -/
def net [DecidableEq ι] [Fintype κ] (C : κ → Channel ι) (rates : κ → ℝ) (i : ι) :=
  ∑ k, rates k * change (C k) i

section Network

variable [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Weak form: summing changes cell by cell is the same as summing
the jumps of the observable over collision channels. -/
theorem weak_form (C : κ → Channel ι) (rates : κ → ℝ) (g : ι → ℝ) :
    ∑ i, g i * net C rates i = ∑ k, rates k * jump (C k) g := by
  simp only [net, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [mul_left_comm (g _) (rates k), ← Finset.mul_sum]
  simp [change, jump, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- Each event preserves the particle count. -/
theorem number_conservation (C : κ → Channel ι) (rates : κ → ℝ) :
    ∑ i, net C rates i = 0 := by
  simpa [jump] using weak_form C rates (fun _ => 1)

/-- Conservation of energy and each momentum component for a network
of conserving collisions, independently of the occupation law. -/
theorem four_conservation {C : κ → Channel ι} {p : ι → Four}
    (hc : ∀ k, Conserves (C k) p) (rates : κ → ℝ) (j : Coord) :
    ∑ i, p i j * net C rates i = 0 := by
  rw [weak_form]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h := congrFun (hc k) j
  change p (C k).a j + p (C k).b j = p (C k).c j + p (C k).d j at h
  rw [jump, h, sub_self, mul_zero]

/-- Reversible classical collision rates. -/
def rates (C : κ → Channel ι) (w : κ → ℝ) (f : ι → ℝ) (k : κ) :=
  w k * imbalance (C k) f

/-- Boltzmann H, up to the particle count. With k_B = 1, entropy is −H. -/
def H (f : ι → ℝ) := ∑ i, (f i * log (f i) - f i)

/-- Entropy production summed once per reversible channel. -/
def production (C : κ → Channel ι) (w : κ → ℝ) (f : ι → ℝ) :=
  ∑ k, w k * dissipation (forward (C k) f) (reverse (C k) f)

/-- Differential form of the finite Boltzmann equation at one time. -/
def Solves (C : κ → Channel ι) (w : κ → ℝ) (f : ℝ → ι → ℝ) (t : ℝ) : Prop :=
  ∀ i, HasDerivAt (fun s => f s i) (net C (rates C w (f t)) i) t

variable {C : κ → Channel ι} {w : κ → ℝ} {f : ι → ℝ}

omit [Fintype ι] in
/-- The equilibrium distribution solves the full network equation. -/
theorem stationary {p : ι → Four} (hc : ∀ k, Conserves (C k) p)
    (w : κ → ℝ) (β μ : ℝ) (u : Four) (t : ℝ) :
    Solves C w (fun _ i => distribution β μ u (p i)) t := by
  intro i
  simpa [net, rates, detailed_balance (hc _)] using
    hasDerivAt_const t (distribution β μ u (p i))

omit [Fintype ι] [DecidableEq ι] in
/-- Non-negative total production, including inactive channels. -/
theorem production_nonneg (C : κ → Channel ι) (hw : ∀ k, 0 ≤ w k) (hf : ∀ i, 0 < f i) :
    0 ≤ production C w f :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hw k)
    (dissipation_nonneg (mul_pos (hf _) (hf _)) (mul_pos (hf _) (hf _)))

omit [Fintype ι] [DecidableEq ι] in
/-- With positive coefficients, zero production is equivalent to
detailed balance on every channel. -/
theorem production_zero_iff (C : κ → Channel ι) (hw : ∀ k, 0 < w k)
    (hf : ∀ i, 0 < f i) :
    production C w f = 0 ↔ ∀ k, imbalance (C k) f = 0 := by
  have h (k : κ) : 0 ≤ w k * dissipation (forward (C k) f) (reverse (C k) f) :=
    mul_nonneg (hw k).le (dissipation_nonneg (mul_pos (hf _) (hf _)) (mul_pos (hf _) (hf _)))
  rw [production, Finset.sum_eq_zero_iff_of_nonneg (fun k _ => h k)]
  simp only [Finset.mem_univ, forall_true_left]
  refine forall_congr' fun k => ?_
  rw [mul_eq_zero, or_iff_right (hw k).ne',
    dissipation_zero_iff (a := forward (C k) f) (b := reverse (C k) f)
      (mul_pos (hf _) (hf _)) (mul_pos (hf _) (hf _)), imbalance,
    sub_eq_zero]

omit [Fintype ι] [DecidableEq ι] in
private theorem log_jump (r : Channel ι) (hf : ∀ i, 0 < f i) :
    jump r (fun i => log (f i)) = log (reverse r f) - log (forward r f) := by
  rw [reverse, forward, log_mul (hf _).ne' (hf _).ne', log_mul (hf _).ne' (hf _).ne']
  rfl

/-- The exact instantaneous derivative along any positive solution. -/
theorem H_derivative {F : ℝ → ι → ℝ} {t : ℝ} (hs : Solves C w F t)
    (hp : ∀ i, 0 < F t i) :
    HasDerivAt (fun s => H (F s)) (-production C w (F t)) t := by
  have h (i : ι) : HasDerivAt (fun s => F s i * log (F s i) - F s i)
      (log (F t i) * net C (rates C w (F t)) i) t := by
    convert ((hs i).mul ((hs i).log (hp i).ne')).sub (hs i) using 1
    have := hp i
    field_simp
    ring
  have e := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i)
  rw [weak_form] at e
  refine e.congr_deriv ?_
  rw [production, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [log_jump _ hp, rates, imbalance, dissipation]
  ring

/-- H never increases on an interval supporting a positive solution. -/
theorem H_antitone {F : ℝ → ι → ℝ} {D : Set ℝ}
    (hd : Convex ℝ D) (hw : ∀ k, 0 ≤ w k)
    (hs : ∀ t ∈ D, Solves C w F t) (hp : ∀ t ∈ D, ∀ i, 0 < F t i) :
    AntitoneOn (fun t => H (F t)) D := by
  have h (t) (ht : t ∈ D) := H_derivative (hs t ht) (hp t ht)
  exact antitoneOn_of_deriv_nonpos hd
    (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(h t (interior_subset ht)).deriv]
      exact neg_nonpos.mpr (production_nonneg C hw (hp t (interior_subset ht))))

end Network

namespace FourBeam

/-- Four momentum cells at equal angular weight. The centre-of-momentum
collision turns the pair along the x-axis into the pair along the y-axis. -/
def channel : Channel (Fin 4) := ⟨0, 1, 2, 3⟩

/-- The momentum magnitude p is common to all four beams. -/
def beams (m p : ℝ) : Fin 4 → Four :=
  let E := energy (m^2) p
  ![components E p 0 0, components E (-p) 0 0, components E 0 p 0, components E 0 (-p) 0]

/-- The four cells have positive energy and the same rest mass. -/
theorem on_shell (m : ℝ) {p : ℝ} (hp : 0 < p) (i : Fin 4) :
    pair (beams m p i) (beams m p i) = m^2 ∧ 0 < beams m p i time := by
  have he := energy_sq (sq_nonneg m) p
  have ht : 0 < energy (m^2) p := by unfold energy; positivity
  constructor
  · fin_cases i <;> simp [beams, pair_components] <;> nlinarith
  · fin_cases i <;> exact ht

/-- The channel conserves energy and momentum, also after any common
Lorentz transformation by `conserves_transform`. -/
theorem elastic (m p : ℝ) : Conserves channel (beams m p) := by
  funext i
  rcases i with i|i <;> fin_cases i <;> simp [channel, beams, components]

/-- Occupations in the order +x, −x, +y, −y. -/
abbrev State := Fin 4 → ℝ

/-- A net amount u of scattering from the first pair into the second. -/
def shift (f : State) (u : ℝ) : State :=
  ![f 0 - u, f 1 - u, f 2 + u, f 3 + u]

/-- The number of particles, in the same cell units as f. -/
def count (f : State) := f 0 + f 1 + f 2 + f 3

/-- The signed transferred amount at time t. -/
def transfer (f : State) (w t : ℝ) :=
  imbalance channel f / count f * (1 - exp (-(w * count f * t)))

/-- Time evolution of a single reverse pair of reactions. -/
def evolve (f : State) (w t : ℝ) := shift f (transfer f w t)

/-- Endpoint of the relaxation curve for strictly positive rates. -/
def endpoint (f : State) := shift f (imbalance channel f / count f)

variable {f : State} {t w : ℝ}

/-- A non-empty positive beam population has positive total count. -/
theorem count_pos (hf : ∀ i, 0 < f i) : 0 < count f :=
  add_pos (add_pos (add_pos (hf _) (hf _)) (hf _)) (hf _)

/-- A finite transfer preserves particle count. -/
theorem count_shift (f : State) (u : ℝ) : count (shift f u) = count f := by
  simp [count, shift]
  ring

/-- A finite transfer preserves the full four-momentum. -/
theorem momentum_shift {p : Fin 4 → Four} (h : Conserves channel p) (f : State)
    (u : ℝ) (j : Coord) :
    ∑ i, p i j * shift f u i = ∑ i, p i j * f i := by
  have h' : p 0 j + p 1 j = p 2 j + p 3 j := congrFun h j
  simp [Fin.sum_univ_four, shift]
  linear_combination -u * h'

/-- The quadratic terms cancel, so the imbalance is affine in u. -/
theorem imbalance_shift (f : State) (u : ℝ) :
    imbalance channel (shift f u) = imbalance channel f - count f * u := by
  simp [channel, imbalance, forward, reverse, shift, count]
  ring

/-- The endpoint is a detailed balance state. -/
theorem endpoint_balance (hf : ∀ i, 0 < f i) : imbalance channel (endpoint f) = 0 := by
  rw [endpoint, imbalance_shift, mul_div_cancel₀ _ (count_pos hf).ne', sub_self]

/-- All four final populations are positive. -/
theorem endpoint_pos (hf : ∀ i, 0 < f i) (i : Fin 4) : 0 < endpoint f i := by
  have h0 := hf 0
  have h1 := hf 1
  have h2 := hf 2
  have h3 := hf 3
  have hn := count_pos hf
  fin_cases i <;> simp [endpoint, shift, imbalance, forward, reverse, channel] <;>
    field_simp <;> unfold count <;> rw [← sub_pos] <;> ring_nf <;> positivity

/-- At non-negative times the solution is between the initial and
balanced states, with exponentially decaying initial contribution. -/
theorem interpolate (f : State) (w t : ℝ) (i : Fin 4) :
    evolve f w t i =
      exp (-(w * count f * t)) * f i + (1 - exp (-(w * count f * t))) * endpoint f i := by
  fin_cases i <;> simp [evolve, shift, transfer, endpoint] <;> ring

/-- This is a strictly positive solution for every non-negative time. -/
theorem evolve_pos (hf : ∀ i, 0 < f i) (hw : 0 ≤ w) (ht : 0 ≤ t) (i : Fin 4) :
    0 < evolve f w t i := by
  rw [interpolate]
  exact add_pos_of_pos_of_nonneg (mul_pos (exp_pos _) (hf _))
    (mul_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg (mul_nonneg hw (count_pos hf).le) ht)))) (endpoint_pos hf i).le)

/-- At t = 0 no particles have been transferred. -/
theorem initial (f : State) (w : ℝ) : evolve f w 0 = f := by
  funext i
  simp [interpolate]

/-- The rate of approach to equilibrium is w times the conserved count. -/
theorem exact_decay (hf : ∀ i, 0 < f i) (w t : ℝ) :
    imbalance channel (evolve f w t) = imbalance channel f * exp (-(w * count f * t)) := by
  rw [evolve, imbalance_shift, transfer]
  have := count_pos hf
  field_simp
  ring

/-- Exact solution of the network equation with one elastic channel. -/
theorem solves (hf : ∀ i, 0 < f i) (w t : ℝ) :
    Solves (fun _ : Unit => channel) (fun _ => w) (evolve f w) t := by
  have e : HasDerivAt (transfer f w) (w * imbalance channel (evolve f w t)) t := by
    rw [exact_decay hf]
    convert ((((hasDerivAt_id' t).const_mul (w * count f)).neg.exp).const_sub 1).const_mul
      (imbalance channel f / count f) using 1
    · rfl
    simp only [Pi.neg_apply]
    have := count_pos hf
    field_simp
  intro i
  fin_cases i
  · simpa [net, rates, change, jump, channel, evolve, shift] using e.const_sub (f 0)
  · simpa [net, rates, change, jump, channel, evolve, shift] using e.const_sub (f 1)
  · simpa [net, rates, change, jump, channel, evolve, shift] using e.const_add (f 2)
  · simpa [net, rates, change, jump, channel, evolve, shift] using e.const_add (f 3)

/-- The production displayed for the four incident populations. -/
theorem production_eq (hf : ∀ i, 0 < f i) (w : ℝ) :
    production (fun _ : Unit => channel) (fun _ => w) f =
      w * (f 0 * f 1 - f 2 * f 3) * log (f 0 * f 1 / (f 2 * f 3)) := by
  rw [log_div (mul_pos (hf _) (hf _)).ne' (mul_pos (hf _) (hf _)).ne']
  simp [production, channel, dissipation, forward, reverse, mul_assoc]

/-- H is non-increasing on the entire physical time domain. -/
theorem H_decreases (hf : ∀ i, 0 < f i) (hw : 0 ≤ w) :
    AntitoneOn (fun t => H (evolve f w t)) (Ici 0) :=
  H_antitone (C := fun _ : Unit => channel) (w := fun _ => w) (convex_Ici _)
    (fun _ => hw) (fun t _ => solves hf w t) (fun _ ht => evolve_pos hf hw ht)

/-- Away from detailed balance, H falls strictly at all finite times. -/
theorem H_strict (hf : ∀ i, 0 < f i) (hw : 0 < w) (h : imbalance channel f ≠ 0) :
    StrictAntiOn (fun t => H (evolve f w t)) (Ici 0) := by
  have derivAt (t) (ht : 0 ≤ t) := H_derivative (solves hf w t) (evolve_pos hf hw.le ht)
  refine strictAntiOn_of_deriv_neg (convex_Ici _)
    (fun t ht => (derivAt t ht).continuousAt.continuousWithinAt) ?_
  intro t ht
  have ht' : 0 ≤ t := interior_subset ht
  rw [(derivAt t ht').deriv, neg_lt_zero]
  apply lt_of_le_of_ne (production_nonneg _ (fun _ => hw.le) (evolve_pos hf hw.le ht'))
  intro hz
  have he := (production_zero_iff _ (fun _ => hw) (evolve_pos hf hw.le ht')).mp hz.symm ()
  rw [exact_decay hf] at he
  exact mul_ne_zero h (exp_pos _).ne' he

/-- The solution tends to its balanced endpoint as t tends to infinity. -/
theorem tendsto_endpoint (hf : ∀ i, 0 < f i) (hw : 0 < w) :
    Tendsto (evolve f w) atTop (𝓝 (endpoint f)) := by
  have he := tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (mul_pos hw (count_pos hf)))
  rw [tendsto_pi_nhds]
  intro i
  simp_rw [interpolate]
  simpa [Function.comp_def] using
    (he.mul_const (f i)).add ((tendsto_const_nhds (x := (1:ℝ)) |>.sub he).mul_const (endpoint f i))

end FourBeam

end

end PhyslibStatisticalMechanics.CollisionEntropy
