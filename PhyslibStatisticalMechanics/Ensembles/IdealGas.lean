/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Physlib.StatisticalMechanics.MicroCanonicalEnsemble.IdealGas
import Physlib.Thermodynamics.Temperature.Basic
import PhyslibStatisticalMechanics.Ensembles.Counting

/-!
# Classical monatomic ideal gas

Physlib evaluates the phase-space integral for labelled particles of unit mass in
a cube. Using inverse temperature `1/(m k_B T)` in that integral gives the weight
for kinetic energy `p²/(2m)`. We assume classical indistinguishability (divide by
`N!`) and a phase-space cell of volume `h³` per particle. The resulting
dimensionless partition function fixes the additive constant in the entropy.

Pressure and entropy are defined by derivatives of the Helmholtz free energy.
Stirling's formula gives the Sackur–Tetrode entropy per particle in the limit
of fixed positive volume per particle and fixed positive temperature.
-/

namespace PhyslibStatisticalMechanics.IdealGas

open Real Filter Topology

noncomputable section

variable (kB : BoltzmannConstant) (N : ℕ) {m h V T : ℝ}

/-- The canonical phase-space integral with the Gibbs and cell-volume factors. -/
def partition (m h V T : ℝ) : ℝ :=
  _root_.IdealGas.partitionZ (N, V) (1 / (m * kB * T)) /
    ((N.factorial : ℝ) * h ^ (3 * N))

/-- The dimensionless partition function in terms of mass, volume and temperature. -/
theorem partition_eq (hm : 0 < m) (hV : 0 < V) (hT : 0 < T) (h : ℝ) :
    partition kB N m h V T =
      V ^ N * (2 * π * m * kB * T) ^ (3 * (N : ℝ) / 2) /
        ((N.factorial : ℝ) * h ^ (3 * N)) := by
  have hk := kB.val_pos
  rw [partition, _root_.IdealGas.partitionZ_eq N hV (by positivity), one_div,
    div_inv_eq_mul, ← mul_assoc, ← mul_assoc]

/-- The phase-space integral is finite and the partition function is positive. -/
theorem partition_pos (hm : 0 < m) (hh : 0 < h) (hV : 0 < V) (hT : 0 < T) :
    0 < partition kB N m h V T := by
  have hk := kB.val_pos
  have hn := Nat.factorial_pos N
  rw [partition_eq kB N hm hV hT]
  positivity

/-- Separating the temperature and volume dependence of the log partition function. -/
theorem log_partition (hm : 0 < m) (hh : 0 < h) (hV : 0 < V) (hT : 0 < T) :
    log (partition kB N m h V T) =
      N * (log V + 3 / 2 * (log (2 * π * m * kB) + log T) - 3 * log h) -
        log (N.factorial : ℝ) := by
  have hk := kB.val_pos
  have hn := Nat.factorial_pos N
  rw [partition_eq kB N hm hV hT, log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_rpow (by positivity),
    log_mul (by positivity) hT.ne', log_mul (x := (N.factorial : ℝ)) (by positivity) (by positivity), log_pow,
    Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Helmholtz free energy from the dimensionless partition function. -/
def freeEnergy (m h V T : ℝ) : ℝ := -↑kB * T * log (partition kB N m h V T)

/-- Pressure at fixed temperature and particle number. -/
def pressure (m h V T : ℝ) : ℝ := -deriv (fun v => freeEnergy kB N m h v T) V

/-- Entropy at fixed volume and particle number. -/
def entropy (m h V T : ℝ) : ℝ := -deriv (freeEnergy kB N m h V) T

/-- The ideal gas law from the volume derivative, with the Gibbs factor included. -/
theorem pressure_mul_volume (hm : 0 < m) (hh : 0 < h) (hV : 0 < V) (hT : 0 < T) :
    pressure kB N m h V T * V = N * (kB : ℝ) * T := by
  have hv := (((((hasDerivAt_log hV.ne').add_const
    (3 / 2 * (log (2 * π * m * kB) + log T))).sub_const (3 * log h)).const_mul
      (N : ℝ)).sub_const (log (N.factorial : ℝ))).const_mul (-(kB : ℝ) * T)
  have hf := hv.congr_of_eventuallyEq (f₁ := fun v => freeEnergy kB N m h v T) (by
    filter_upwards [lt_mem_nhds hV] with v hv'
    simp only [freeEnergy, log_partition kB N hm hh hv' hT])
  rw [pressure, hf.deriv]
  field_simp

/-- The exact entropy retains `log(N!)` at every finite particle number. -/
theorem entropy_eq (hm : 0 < m) (hh : 0 < h) (hV : 0 < V) (hT : 0 < T) :
    entropy kB N m h V T =
      (kB : ℝ) * (log (partition kB N m h V T) + 3 * N / 2) := by
  have ht := ((((((hasDerivAt_log hT.ne').const_add (log (2 * π * m * kB))).const_mul
    (3 / 2 : ℝ)).const_add (log V)).sub_const (3 * log h)).const_mul (N : ℝ)).sub_const
      (log (N.factorial : ℝ))
  have hz := ht.congr_of_eventuallyEq (f₁ := fun t => log (partition kB N m h V t)) (by
    filter_upwards [lt_mem_nhds hT] with t ht'
    exact log_partition kB N hm hh hV ht')
  have hf := ((hasDerivAt_id' T).const_mul (-(kB : ℝ))).fun_mul hz
  unfold entropy freeEnergy
  rw [hf.deriv]
  field_simp
  ring

/-- Internal energy reconstructed as `F + TS` is the equipartition value. -/
theorem internalEnergy_eq (hm : 0 < m) (hh : 0 < h) (hV : 0 < V) (hT : 0 < T) :
    freeEnergy kB N m h V T + T * entropy kB N m h V T =
      3 * N * (kB : ℝ) * T / 2 := by
  rw [entropy_eq kB N hm hh hV hT, freeEnergy]
  ring

/-- Sackur–Tetrode entropy per particle at specific volume `v`.
The dimensionless argument is `v / λ³` for thermal wavelength `λ = h / √(2πmk_BT)`. -/
def sackurTetrode (m h v T : ℝ) : ℝ :=
  (kB : ℝ) * (log (v * (2 * π * m * kB * T) ^ (3 / 2 : ℝ) / h ^ 3) + 5 / 2)

/-- Thermodynamic limit at fixed specific volume and temperature. The additional
unit in the constant `5/2` comes from the factorial in the partition function. -/
theorem entropy_per_particle_limit {v : ℝ} (hm : 0 < m) (hh : 0 < h)
    (hv : 0 < v) (hT : 0 < T) :
    Tendsto (fun n : ℕ => entropy kB n m h (n * v) T / n)
      atTop (𝓝 (sackurTetrode kB m h v T)) := by
  have hf := Einstein.factorial_limit (a := 1) one_pos
  simp only [one_mul, Nat.cast_one, log_one] at hf
  have hs := tendsto_const_nhds (x := sackurTetrode kB m h v T) |>.sub (hf.const_mul (kB : ℝ))
  rw [mul_zero, sub_zero] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hk := kB.val_pos
  rw [entropy_eq kB n hm hh (by positivity) hT, log_partition kB n hm hh (by positivity) hT,
    log_mul (by positivity) hv.ne', sackurTetrode, log_div (by positivity) (by positivity),
    log_mul hv.ne' (by positivity), log_rpow (by positivity),
    log_mul (by positivity) hT.ne', log_pow]
  push_cast
  field_simp
  ring

example : pressure 1 2 1 1 3 4 * 3 = 2 * (↑(1 : BoltzmannConstant) : ℝ) * 4 :=
  pressure_mul_volume 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end

end PhyslibStatisticalMechanics.IdealGas
