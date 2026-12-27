/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Dynamics.Virial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Module

/-!
# A circular binary in virial balance

In an inertial plane take two particles of mass one with opposite positions
on the unit circle. Their separation is two. In units where G = 4, mutual
gravity supplies exactly the centripetal acceleration at unit angular speed.
This example tests the mechanical assumptions of the long-time virial
theorem independently of any thermodynamic equation of state.
-/

namespace PhyslibStatisticalMechanics.BinaryOrbit
noncomputable section
open PhyslibStatisticalMechanics Virial Real
open ClassicalMechanics PointParticle ReferenceFrame
open scoped BigOperators Classical RealInnerProductSpace

-- Orthonormal inertial coordinates in the orbital plane.
private def reference : ReferenceFrame 2 where
  timeOrigin := ⟨0⟩
  origin := fun _ => ⟨fun _ => 0⟩
  origin_smooth := contMDiff_const
  basis := fun _ => (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  basis_smooth _ := contMDiff_const
  gram_matrix_constant _ _ := rfl

private theorem inertial : reference.IsInertial where
  velocity_constant t x := by simp [ReferenceFrame.velocity, reference, mfderiv_const]; rfl
  basis_constant _ _ := rfl

private theorem orthonormal : reference.Orthonormal := by
  intro t
  exact (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal

private def i : reference.Vector := ⟨![1,0]⟩
private def j : reference.Vector := ⟨![0,1]⟩

-- Unit masses move on opposite points of the unit circle, with G = 4.
private def arc (t : ℝ) := cos t • i + sin t • j
private def tangent (t : ℝ) := -sin t • i + cos t • j
private theorem d_arc (t : ℝ) : HasDerivAt arc (tangent t) t :=
  ((hasDerivAt_cos t).smul_const i).add ((hasDerivAt_sin t).smul_const j)

private theorem d_tangent (t : ℝ) : HasDerivAt tangent (-arc t) t := by
  apply (((hasDerivAt_sin t).neg.smul_const i).add ((hasDerivAt_cos t).smul_const j)).congr_deriv
  simp [arc, neg_add_rev, add_comm]

private theorem norm_arc (t : ℝ) : ‖arc t‖ = 1 := by
  have h := ReferenceFrame.Vector.norm_euclidean_if_orthonormal orthonormal (arc t)
  change ‖arc t‖ ^ 2 = ∑ l, (cos t * ![(1:ℝ),0] l + sin t * ![(0:ℝ),1] l)^2 at h
  simp [Fin.sum_univ_two, cos_sq_add_sin_sq] at h
  exact h.resolve_right (by linarith [norm_nonneg (arc t)])

private theorem separate (t : ℝ) : arc t ≠ -arc t := by
  intro h
  have hz : arc t = 0 := by
    have k : (2:ℝ) • arc t = 0 := by rw [two_smul, ← eq_neg_iff_add_eq_zero]; exact h
    exact (smul_eq_zero.mp k).resolve_left (by norm_num)
  simpa [hz] using norm_arc t

private def east : reference.Particle where
  mass := ⟨1,zero_lt_one⟩
  pos := arc
  pos_twice_differentiable :=
    ⟨fun t => (d_arc t).differentiableAt, by
      rw [show deriv arc = tangent from funext fun t => (d_arc t).deriv]
      exact fun t => (d_tangent t).differentiableAt⟩

private def west : reference.Particle where
  mass := ⟨1,zero_lt_one⟩
  pos := -arc
  pos_twice_differentiable :=
    ⟨fun t => (d_arc t).neg.differentiableAt, by
      rw [show deriv (-arc) = -tangent from funext fun t => (d_arc t).neg.deriv]
      exact fun t => (d_tangent t).neg.differentiableAt⟩

private theorem accel_east : east.acceleration = -arc := by
  change deriv (deriv arc) = _
  rw [show deriv arc = tangent from funext fun t => (d_arc t).deriv]
  exact funext fun t => (d_tangent t).deriv

private theorem accel_west : west.acceleration = arc := by
  change deriv (deriv (-arc)) = _
  rw [show deriv (-arc) = -tangent from funext fun t => (d_arc t).neg.deriv]
  exact funext fun t => (d_tangent t).neg.deriv.trans (neg_neg _)

private def bodies : Multiset reference.Particle := {east,west}
private def p : bodies := ⟨east,0,Multiset.count_pos.mpr (by simp [bodies])⟩
private def q : bodies := ⟨west,0,Multiset.count_pos.mpr (by simp [bodies])⟩
private theorem distinct : p ≠ q := fun h =>
  separate 0 (congrArg (fun b : bodies => b.1.pos 0) h)

private theorem all_bodies : (Finset.univ : Finset bodies) = {p,q} := by
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [Finset.card_univ, Multiset.card_coe, Finset.card_pair distinct]
  simp [bodies]

private theorem pair (a : bodies) : a = p ∨ a = q := by
  simpa only [all_bodies, Finset.mem_insert, Finset.mem_singleton] using Finset.mem_univ a

private def inside : reference.InternalForce bodies where
  target := p
  source := q
  source_ne_target := distinct.symm
  value := -arc

private def forces : Multiset (reference.InternalForce bodies) :=
  {inside,inside.reverse}

private theorem force_sum {u v : reference.Force bodies} (h : u ≠ v)
    (w : bodies) (t : ℝ) :
    (∑ f : ({u,v} : Multiset (reference.Force bodies)) with f.1.target = w, f.1 t) =
      (if u.target = w then u t else 0) + (if v.target = w then v t else 0) := by
  let F := ({u,v} : Multiset (reference.Force bodies))
  let u' : F := ⟨u,0,Multiset.count_pos.mpr (by simp [F])⟩
  let v' : F := ⟨v,0,Multiset.count_pos.mpr (by simp [F])⟩
  have h' : u' ≠ v' := fun he => h (congrArg (fun a : F => a.1) he)
  have e : (Finset.univ : Finset F) = {u',v'} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, Multiset.card_coe, Finset.card_pair h']
    simp [F]
  rw [Finset.sum_filter, e, Finset.sum_pair h']

private theorem f_net (w : bodies) (t : ℝ) :
    netForce w forces 0 t = if w = p then -arc t else arc t := by
  have e : forces.map InternalForce.toForce + 0 =
      {inside.toForce,inside.reverse.toForce} := by simp [forces]
  have h : inside.toForce ≠ inside.reverse.toForce := fun he =>
    distinct (congrArg Force.target he)
  unfold netForce
  dsimp only
  rw [e, force_sum h]
  rcases pair w with rfl | rfl <;> simp [inside,InternalForce.reverse,distinct,distinct.symm]

private abbrev system : NewtonianSystem 2 where
  frame := reference
  frame_inertial := inertial
  particles := bodies
  internalForces := forces
  externalForces := 0
  newton_second_law w := by
    funext t
    rw [f_net]
    rcases pair w with rfl | rfl
    · change _ = (1:ℝ) • east.acceleration t
      simp [accel_east]
    · change _ = (1:ℝ) • west.acceleration t
      simp [accel_west,distinct.symm]
  newton_third_law := by
    have eq : inside.reverse.reverse = inside := by simp [inside,InternalForce.reverse]
    simp [forces,eq]
    exact Multiset.pair_comm _ _

private theorem dist (t : ℝ) : ‖arc t - -arc t‖ = 2 := by
  rw [sub_neg_eq_add, ←two_smul ℝ, norm_smul, norm_arc]
  norm_num

private theorem grav : IsGravitating 4 system := by
  intro t
  constructor
  · intro a b hne
    rcases pair a with rfl | rfl <;> rcases pair b with rfl | rfl
    · exact False.elim (hne rfl)
    · exact separate t
    · exact (separate t).symm
    · exact False.elim (hne rfl)
  · intro a
    change netForce a forces 0 t = ∑ b : bodies, force 4 system t a b
    rw [f_net,all_bodies, Finset.sum_pair distinct]
    rcases pair a with rfl | rfl
    · simp [force]
      rw [ite_eq_right distinct]
      change -arc t = (-(4*(1:ℝ)*1) / ‖arc t - -arc t‖^3) • (arc t - -arc t)
      rw [dist]
      module
    · simp [force,distinct.symm]
      change arc t = (-(4*(1:ℝ)*1) / ‖-arc t - arc t‖^3) • (-arc t - arc t)
      rw [norm_sub_rev,dist]
      module

private theorem potential_exact (t : ℝ) : gravitationalEnergy 4 system t = -2 := by
  rw [gravitationalEnergy,all_bodies,Finset.sum_pair distinct,Finset.sum_pair distinct,
    Finset.sum_pair distinct]
  simp [pairEnergy,distinct.symm]
  rw [ite_eq_right distinct]
  change ((-(4*(1:ℝ)*1) / ‖arc t - -arc t‖) + (-(4*(1:ℝ)*1) / ‖-arc t - arc t‖)) / 2 = -2
  rw [norm_sub_rev (-arc t),dist]
  norm_num

private theorem norm_tangent (t : ℝ) : ‖tangent t‖ = 1 := by
  have h := ReferenceFrame.Vector.norm_euclidean_if_orthonormal orthonormal (tangent t)
  change ‖tangent t‖ ^ 2 =
    ∑ l, (-sin t * ![(1:ℝ),0] l + cos t * ![(0:ℝ),1] l)^2 at h
  simp [Fin.sum_univ_two, sin_sq_add_cos_sq] at h
  exact h.resolve_right (by linarith [norm_nonneg (tangent t)])

private theorem kinetic_exact (t : ℝ) : system.kineticEnergy t = 1 := by
  rw [NewtonianSystem.kineticEnergy,all_bodies,Finset.sum_pair distinct]
  unfold NewtonianSystem.Particle.kineticEnergy
  change (1:ℝ) * ‖deriv arc t‖^2 / 2 + 1 * ‖deriv (-arc) t‖^2 / 2 = 1
  rw [(d_arc t).deriv,(d_arc t).neg.deriv,norm_neg,norm_tangent]
  norm_num

private theorem average_const (v : ℝ) :
    Filter.Tendsto (average (fun _ => v)) Filter.atTop (nhds v) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with t ht
  simp [average, intervalIntegral.integral_const]
  field_simp

private theorem bound (t : ℝ) (_ : 0 ≤ t) :
    |system.virial t| ≤ |system.virial 0| := by
  have e := average_balance grav t
  rw [show system.kineticEnergy = fun _ => 1 from funext kinetic_exact,
    show gravitationalEnergy 4 system = fun _ => -2 from funext potential_exact] at e
  by_cases ht : t = 0
  · simp [ht]
  simp [average] at e
  field_simp at e
  have he : system.virial t = system.virial 0 := by linarith
  rw [he]

/-- Two particles with Newtonian mutual attraction can have constant positive
kinetic energy, constant negative gravitational energy, bounded scalar
virial and convergent time averages satisfying 2K + U = 0. -/
theorem exists_circular_binary : ∃ S : NewtonianSystem 2,
    Fintype.card S.Particle = 2 ∧ S.externalForces = 0 ∧ IsGravitating 4 S ∧
    (∀ t, S.kineticEnergy t = 1 ∧ gravitationalEnergy 4 S t = -2) ∧
    (∀ t, 0 ≤ t → |S.virial t| ≤ |S.virial 0|) ∧
    Filter.Tendsto (average S.kineticEnergy) Filter.atTop (nhds 1) ∧
    Filter.Tendsto (average (gravitationalEnergy 4 S)) Filter.atTop (nhds (-2)) := by
  refine ⟨system, ?_, rfl, grav, fun t => ⟨kinetic_exact t, potential_exact t⟩, bound, ?_, ?_⟩
  · change Fintype.card bodies = 2
    rw [Multiset.card_coe]
    simp [bodies]
  · rw [show system.kineticEnergy = fun _ => 1 from funext kinetic_exact]
    exact average_const 1
  · rw [show gravitationalEnergy 4 system = fun _ => -2 from funext potential_exact]
    exact average_const (-2)

end
end PhyslibStatisticalMechanics.BinaryOrbit
