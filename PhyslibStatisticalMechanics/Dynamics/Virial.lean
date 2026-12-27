/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Physlib.ClassicalMechanics.PointParticle.NewtonianSystem.Virial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Newtonian gravity and negative heat capacity

For a finite Newtonian system, assume a collision-free trajectory with the
net force on each particle given solely by pairwise inverse-square attraction.
Pairing the ordered forces shows that the force virial is the gravitational
potential energy. Physlib supplies the instantaneous virial identity. Integration
gives a boundary term that vanishes on a full period and tends to zero in the
average when the scalar virial stays bounded.

The thermodynamic model uses the averaged relation 2K + U = 0, three classical
translational degrees of freedom per particle, and a homologous family with
U = −B/R and fixed B > 0. Thermal energy is θ = k_B T. No external potential,
wall pressure, changes of particle count or claims about stability are included.
-/

namespace PhyslibStatisticalMechanics.Virial

open ClassicalMechanics.PointParticle ClassicalMechanics.ReferenceFrame Real Filter MeasureTheory
open scoped Classical InnerProductSpace Topology

noncomputable section

section System

variable {d : ℕ} (G : ℝ) (S : NewtonianSystem d)

/-- Gravitational force of q on p, excluding self-interaction. -/
def force (t : ℝ) (p q : S.Particle) : S.Vector :=
  if p = q then 0 else
    (-(G * p.mass.val * q.mass.val) / ‖p.pos t - q.pos t‖^3) • (p.pos t - q.pos t)

/-- Potential of the pair, counted once. -/
def pairEnergy (t : ℝ) (p q : S.Particle) : ℝ :=
  if p = q then 0 else -(G * p.mass.val * q.mass.val) / ‖p.pos t - q.pos t‖

/-- Gravitational potential energy with the factor 1/2 removing double counting. -/
def gravitationalEnergy (t : ℝ) := (∑ p : S.Particle, ∑ q : S.Particle, pairEnergy G S t p q) / 2

/-- All particles are separated and Newtonian gravitation is the entire net
force. The algebraic identities work for any G, with positive G for gravity. -/
def IsGravitating : Prop :=
  ∀ t : ℝ, (∀ p q : S.Particle, p ≠ q → p.pos t ≠ q.pos t) ∧
    ∀ p : S.Particle, netForce p S.internalForces S.externalForces t =
      ∑ q : S.Particle, force G S t p q

variable {G S}

/-- The force virial of a pair equals its gravitational potential energy. -/
theorem pair_virial (h : IsGravitating G S) (t : ℝ) (p q : S.Particle) :
    ⟪p.pos t, force G S t p q⟫_ℝ + ⟪q.pos t, force G S t q p⟫_ℝ =
      pairEnergy G S t p q := by
  by_cases hp : p = q
  · subst q
    simp [force, pairEnergy]
  have hd : ‖p.pos t - q.pos t‖ ≠ 0 := norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr ((h t).1 p q hp))
  have hf : force G S t q p = -force G S t p q := by
    rw [force, force, ite_eq_right hp, ite_eq_right (Ne.symm hp), norm_sub_rev,
      ← neg_sub (p.pos t), smul_neg, mul_right_comm G]
  rw [hf, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left, force, pairEnergy,
    ite_eq_right hp, ite_eq_right hp, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp

/-- The virial due to all net forces contains a single copy of every pair energy. -/
theorem forceVirial_eq (h : IsGravitating G S) (t : ℝ) :
    S.forceVirial t = gravitationalEnergy G S t := by
  unfold NewtonianSystem.forceVirial gravitationalEnergy
  simp_rw [(h t).2, inner_sum, ← pair_virial h t, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun p q => ⟪q.pos t, force G S t q p⟫_ℝ)]
  ring

/-- The instantaneous derivative contains the virial residual. -/
theorem virial_deriv (h : IsGravitating G S) (t : ℝ) :
    HasDerivAt S.virial (2 * S.kineticEnergy t + gravitationalEnergy G S t) t := by
  rw [← forceVirial_eq h]
  exact S.hasDerivAt_virial t

private theorem potential_cont (h : IsGravitating G S) :
    Continuous (gravitationalEnergy G S) := by
  unfold gravitationalEnergy
  apply Continuous.div_const
  apply continuous_finsetSum
  intro p _
  apply continuous_finsetSum
  intro q _
  by_cases hp : p = q
  · simp only [pairEnergy, hp, ite_true]
    exact continuous_const
  simp only [pairEnergy, ite_eq_right hp]
  have hc (p : S.Particle) : Continuous p.pos := p.1.pos_twice_differentiable.1.continuous
  exact continuous_const.div ((hc p).sub (hc q)).norm fun t =>
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr ((h t).1 p q hp))

private theorem kinetic_cont (S : NewtonianSystem d) : Continuous S.kineticEnergy := by
  unfold NewtonianSystem.kineticEnergy
  exact continuous_finsetSum _ fun p _ =>
    continuous_iff_continuousAt.mpr fun t => (p.hasDerivAt_kineticEnergy t).continuousAt

/-- Average of an observable over the time from 0 to T, for T positive. -/
def average (f : ℝ → ℝ) (T : ℝ) := (∫ t in 0..T, f t) / T

/-- Exact finite-time identity retaining the endpoint contribution. -/
theorem average_balance (h : IsGravitating G S) (T : ℝ) :
    2 * average S.kineticEnergy T + average (gravitationalEnergy G S) T =
      (S.virial T - S.virial 0) / T := by
  have hk : Continuous (fun t => 2 * S.kineticEnergy t) := continuous_const.mul (kinetic_cont S)
  have hu := potential_cont h
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T)
    (fun t _ => virial_deriv h t) ((hk.add hu).intervalIntegrable 0 T)
  rw [intervalIntegral.integral_add (hk.intervalIntegrable 0 T) (hu.intervalIntegrable 0 T),
    intervalIntegral.integral_const_mul] at he
  rw [← he, average, average]
  ring

/-- A period of the virial, or simply matching endpoint values, suffices
for exact balance of the time-averaged energies. -/
theorem period_balance (h : IsGravitating G S) {T : ℝ} (_hT : 0 < T)
    (hperiod : S.virial T = S.virial 0) :
    2 * average S.kineticEnergy T + average (gravitationalEnergy G S) T = 0 := by
  rw [average_balance h, hperiod, sub_self, zero_div]


/-- A bounded scalar virial suffices for the long-time averaged residual to
vanish. The energy averages need not converge separately. -/
theorem average_limit (h : IsGravitating G S) {B : ℝ}
    (hb : ∀ t : ℝ, 0 ≤ t → |S.virial t| ≤ B) :
    Tendsto (fun T => 2 * average S.kineticEnergy T + average (gravitationalEnergy G S) T)
      atTop (𝓝 0) := by
  have hb' := abs_le.mp (hb 0 le_rfl)
  have hu : Tendsto (fun t : ℝ => 2*B / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hl : Tendsto (fun t : ℝ => -(2*B) / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [average_balance h]
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hb t ht.le)).1]) ht.le
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [average_balance h]
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hb t ht.le)).2]) ht.le

/-- If both averages exist, their limits obey 2K + U = 0. -/
theorem limiting_balance (h : IsGravitating G S) {B K U : ℝ}
    (hb : ∀ t : ℝ, 0 ≤ t → |S.virial t| ≤ B)
    (hK : Tendsto (average S.kineticEnergy) atTop (𝓝 K))
    (hU : Tendsto (average (gravitationalEnergy G S)) atTop (𝓝 U)) :
    2*K + U = 0 :=
  tendsto_nhds_unique ((hK.const_mul 2).add hU) (average_limit h hb)

end System

/-! ## Homologous equilibrium sequence -/

/-- Translational kinetic energy of n classical particles, θ = k_B T. -/
def kinetic (n θ : ℝ) := 3 * n * θ / 2

/-- Inverse-radius potential with fixed binding coefficient B. -/
def potential (B R : ℝ) := -B / R

/-- Total kinetic and potential energy. -/
def energy (n θ B R : ℝ) := kinetic n θ + potential B R

/-- Virial residual of a supplied state, which may be away from equilibrium. -/
def residual (n θ B R : ℝ) := 2 * kinetic n θ + potential B R

/-- Equilibrium thermal energy at radius R. -/
def virialTheta (n B R : ℝ) := B / (3*n*R)

/-- Equilibrium radius at thermal energy θ. -/
def virialRadius (n B θ : ℝ) := B / (3*n*θ)

/-- Equilibrium total energy at radius R. -/
def virialEnergy (B R : ℝ) := -B / (2*R)

/-- Thermal slope dE/dθ at fixed n and B along the equilibrium sequence. -/
def capacity (n : ℝ) := -(3*n/2)

variable {n θ B R : ℝ}

/-- The assumed limiting kinetic and potential energies put a bounded
self-gravitating system on the equilibrium sequence. -/
theorem residual_of_averages {d : ℕ} {G b : ℝ} {S : NewtonianSystem d}
    (h : IsGravitating G S) (hb : ∀ t : ℝ, 0 ≤ t → |S.virial t| ≤ b)
    (hK : Tendsto (average S.kineticEnergy) atTop (𝓝 (kinetic n θ)))
    (hU : Tendsto (average (gravitationalEnergy G S)) atTop (𝓝 (potential B R))) :
    residual n θ B R = 0 := limiting_balance h hb hK hU

/-- Positive inputs give physical radii and temperatures. -/
theorem parameters_pos (hn : 0 < n) (hθ : 0 < θ) (hB : 0 < B) (hR : 0 < R) :
    0 < virialTheta n B R ∧ 0 < virialRadius n B θ := by
  unfold virialTheta virialRadius
  constructor <;> positivity

/-- Binding energy fixes the equilibrium temperature uniquely at a given radius. -/
theorem residual_iff_theta (hn : 0 < n) (hR : 0 < R) :
    residual n θ B R = 0 ↔ θ = virialTheta n B R := by
  rw [residual, kinetic, potential, virialTheta, eq_div_iff (by positivity : 3*n*R ≠ 0)]
  field_simp
  constructor <;> intro h <;> linarith

/-- Conversely the thermal energy fixes the equilibrium radius uniquely. -/
theorem residual_iff_radius (hn : 0 < n) (hθ : 0 < θ) (hR : 0 < R) :
    residual n θ B R = 0 ↔ R = virialRadius n B θ := by
  rw [residual_iff_theta hn hR, virialTheta, virialRadius,
    eq_div_iff (by positivity : 3*n*R ≠ 0), eq_div_iff (by positivity : 3*n*θ ≠ 0)]
  rw [show θ * (3*n*R) = R * (3*n*θ) by ring]

/-- The energy of an isolated virialised system equals minus its kinetic energy
and half its potential energy. -/
theorem energy_at_balance (h : residual n θ B R = 0) :
    energy n θ B R = -kinetic n θ ∧ energy n θ B R = virialEnergy B R := by
  unfold energy virialEnergy
  unfold residual potential at h
  unfold potential
  rw [neg_div] at h
  constructor <;> field_simp <;> linarith

/-- An explicit parameterisation of the equilibrium sequence by positive θ. -/
theorem equilibrium (hn : 0 < n) (hB : 0 < B) (hθ : 0 < θ) :
    residual n θ B (virialRadius n B θ) = 0 := by
  have hR : 0 < virialRadius n B θ := by unfold virialRadius; positivity
  exact (residual_iff_radius hn hθ hR).2 rfl

/-- Heat capacity along the isolated equilibrium sequence in units of k_B.
The radius varies with θ while particle number and binding coefficient are fixed. -/
theorem equilibrium_deriv (hn : 0 < n) (hB : 0 < B) (hθ : 0 < θ) :
    HasDerivAt (fun t => energy n t B (virialRadius n B t)) (capacity n) θ := by
  have hd : HasDerivAt (fun t => -kinetic n t) (capacity n) θ := by
    simpa only [kinetic, capacity, mul_one] using!
      (((hasDerivAt_id' θ).const_mul (3*n)).div_const 2).neg
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hθ] with t ht
  exact (energy_at_balance (equilibrium hn hB ht)).1

/-- Restoring physical temperature multiplies the thermal slope by k_B. -/
theorem negative_heat_capacity {k T : ℝ} (hn : 0 < n) (hB : 0 < B) (hk : 0 < k) (hT : 0 < T) :
    HasDerivAt (fun t => energy n (k*t) B (virialRadius n B (k*t))) (-(3*n*k/2)) T ∧
      -(3*n*k/2) < 0 := by
  constructor
  · have h := (equilibrium_deriv hn hB (mul_pos hk hT)).comp T ((hasDerivAt_id' T).const_mul k)
    convert h using 1
    · rfl
    · unfold capacity
      ring
  · exact neg_neg_of_pos (by positivity)

/-- Along the sequence the hotter configuration is smaller and has less energy. -/
theorem hotter_smaller {θ' : ℝ} (hn : 0 < n) (hB : 0 < B) (hθ : 0 < θ) (hh : θ < θ') :
    virialRadius n B θ' < virialRadius n B θ ∧
      energy n θ' B (virialRadius n B θ') < energy n θ B (virialRadius n B θ) := by
  constructor
  · exact div_lt_div_of_pos_left hB (by positivity : 0 < 3*n*θ)
      (mul_lt_mul_of_pos_left hh (by positivity))
  · rw [(energy_at_balance (equilibrium hn hB (hθ.trans hh))).1,
      (energy_at_balance (equilibrium hn hB hθ)).1]
    exact neg_lt_neg (div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left hh (by positivity : 0 < 3*n)) (by norm_num : (0:ℝ) < 2))

end

end PhyslibStatisticalMechanics.Virial
