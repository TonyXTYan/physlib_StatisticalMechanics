/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibStatisticalMechanics.Ensembles.Maxwell
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Tactic.FieldSimp

/-!
# Kinetic pressure and mean free paths

A particle in a box moves freely between elastic wall impacts. For a
wall of area A a distance L from its opposite, the impulse magnitude is
2m|u| and the return frequency is |u|/(2L) for normal velocity u.
We average the directional pressures to obtain the scalar pressure.
For the thermal calculation we use the Maxwell speed law in the rest frame.

Collision rates use the dilute-gas swept-volume approximation, with
number density n and velocity-independent cross section σ. The fixed
target model takes independent trials to the constant hazard limit. For
moving identical particles we specify the relative speed density, using
the Maxwell parameter for reduced mass. The resulting mean distance per
collision is a ratio of ensemble rates. There is no assumption that
flight times conditional on every speed have the same mean.
-/

@[expose] public section
namespace PhyslibStatisticalMechanics.KineticTheory
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology

/-- Time-averaged pressure on one wall due to one particle. -/
def wall (m L A u : ℝ) := (2*m*|u|) * (|u|/(2*L)) / A

/-- Pressure times volume equals twice the normal kinetic energy.
A parallel trajectory gives zero pressure. -/
theorem wall_momentum (m u : ℝ) {L A : ℝ} (hl : 0 < L) (ha : 0 < A) :
    wall m L A u * (L*A) = m*u^2 := by
  unfold wall
  field_simp
  rw [sq_abs]

/-- A box of volume V may have unequal edge lengths. Mean pressure
over the axes times V equals twice the kinetic energy divided by d. -/
theorem average_wall {d : ℕ} (_hd : 0 < d) (m : ℝ) (L A u : Fin d → ℝ) (V : ℝ)
    (hl : ∀ i, 0 < L i) (ha : ∀ i, 0 < A i) (hV : ∀ i, L i*A i = V) :
    ((∑ i, wall m (L i) (A i) (u i)) / d) * V = (m / d) * ∑ i, (u i)^2 := by
  rw [div_mul_eq_mul_div, Finset.sum_mul, div_mul_eq_mul_div, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hV i, wall_momentum m (u i) (hl i) (ha i)]

/-- Number density times average momentum flux in d dimensions for a
Maxwell speed distribution with Gaussian parameter a. -/
def thermalPressure (d : ℕ) (n m a : ℝ) :=
  n * (m / d) * ∫ v in Ioi (0 : ℝ), v^2 * Maxwell.speedDensity d a v

/-- The Maxwell average of the scalar pressure gives the ideal equation of
state in every positive dimension. n is the number of particles per volume. -/
theorem maxwell_pressure {d : ℕ} (hd : 0 < d) (n : ℝ) {m : ℝ} (hm : 0 < m)
    (kB : BoltzmannConstant) {T : Temperature} (ht : 0 < T.val) :
    thermalPressure d n m (m/(2*kB*T.val)) = n * kB * T.val := by
  have hk := kB.val_pos
  have hT : 0 < (T.val : ℝ) := by exact_mod_cast ht
  rw [thermalPressure, Maxwell.mean_square_speed hd (by positivity)]
  field_simp

/-- Encounters per unit time in the swept-volume model. u is the relative
speed or its mean for a constant cross section. -/
def rate (n σ u : ℝ) := n*σ*u

/-- The swept-volume model takes the expected encounter count to be
density times swept volume. Its derivative is the encounter rate. -/
theorem swept_volume (n σ u t : ℝ) :
    HasDerivAt (fun s => n * (σ * (u*s))) (rate n σ u) t := by
  refine ((((hasDerivAt_id' t).const_mul u).const_mul σ).const_mul n).congr_deriv ?_
  unfold rate
  ring

/-- For fixed targets divide the interval t into k independent trials.
Each trial has hit probability equal to number density times the small
swept volume, valid for sufficiently large k and non-negative inputs.
The limiting survival law is exponential. -/
theorem survival_limit (n σ u t : ℝ) :
    Tendsto (fun k : ℕ => (1 - n * (σ * (u * t)) / k)^k)
      atTop (𝓝 (exp (-rate n σ u * t))) := by
  simpa only [neg_div, ← sub_eq_add_neg, rate, neg_mul, mul_assoc] using
    tendsto_one_add_div_pow_exp (-(n * (σ * (u * t))))

/-- The integral of the no-collision probability over positive times is
the mean waiting time for an exponential clock. -/
theorem exponential_wait {ν : ℝ} (h : 0 < ν) :
    (∫ t in Ioi (0 : ℝ), exp (-ν*t)) = 1/ν := by
  rw [integral_exp_mul_Ioi (neg_neg_of_pos h)]
  simp

/-- Against fixed scatterers, assume a Poisson clock with the swept-volume
rate. Speed times mean waiting time is independent of the incident speed. -/
theorem fixed_path {n σ u : ℝ} (hn : 0 < n) (hs : 0 < σ) (hu : 0 < u) :
    u * (∫ t in Ioi (0 : ℝ), exp (-rate n σ u*t)) = 1/(n*σ) := by
  rw [exponential_wait (show 0 < rate n σ u from mul_pos (mul_pos hn hs) hu)]
  unfold rate
  field_simp

/-- Maxwell mean speed for Gaussian parameter a. -/
def meanSpeed (d : ℕ) (a : ℝ) := ∫ v in Ioi (0 : ℝ), v * Maxwell.speedDensity d a v

/-- The mean speed is a ratio of radial partition integrals. Only positive
a gives a probability density and hence a physical mean speed. -/
theorem mean_speed_eq {d : ℕ} (hd : 0 < d) (a : ℝ) :
    meanSpeed d a = Maxwell.radialZ (d+1) a / Maxwell.radialZ d a := by
  unfold meanSpeed Maxwell.speedDensity
  simp only [← mul_div_assoc]
  rw [integral_div]
  unfold Maxwell.radialZ
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hd, Nat.add_sub_cancel]

/-- Halving the Maxwell parameter, as for the relative speed of two
identical particles, multiplies the mean speed by √2. -/
theorem relative_speed {d : ℕ} (hd : 0 < d) {a : ℝ} (ha : 0 < a) :
    meanSpeed d (a/2) = √2 * meanSpeed d a := by
  have hp : 0 < a/2 := by positivity
  have hd' : 0 < d+1 := Nat.succ_pos d
  have scale (j : ℕ) (hj : 0 < j) :
      Maxwell.radialZ j (a/2) = Maxwell.radialZ j a / (2:ℝ)^(-(j:ℝ)/2) := by
    rw [Maxwell.radialZ_eq hj hp, Maxwell.radialZ_eq hj ha, div_rpow ha.le (by norm_num)]
    ring
  rw [mean_speed_eq hd, mean_speed_eq hd, scale _ hd', scale _ hd, Nat.cast_add, Nat.cast_one,
    show -((d:ℝ)+1)/2 = -(d:ℝ)/2 - 1/2 by ring, Real.rpow_sub (by norm_num : (0:ℝ) < 2),
    sqrt_eq_rpow]
  have hz := Maxwell.radialZ_pos hd ha
  field_simp

/-- For a dilute gas with single-particle Maxwell parameter a and relative
speed parameter a/2, distance travelled per unit time divided by collision
frequency yields the standard mean free path for identical particles. -/
theorem moving_path {d : ℕ} (hd : 0 < d) {a n σ : ℝ}
    (ha : 0 < a) (hn : 0 < n) (hs : 0 < σ) :
    meanSpeed d a / rate n σ (meanSpeed d (a/2)) = 1/(√2*n*σ) := by
  have hv : 0 < meanSpeed d a := by
    rw [mean_speed_eq hd]
    exact div_pos (Maxwell.radialZ_pos (Nat.succ_pos d) ha) (Maxwell.radialZ_pos hd ha)
  rw [rate, relative_speed hd ha]
  field_simp

end
end PhyslibStatisticalMechanics.KineticTheory
