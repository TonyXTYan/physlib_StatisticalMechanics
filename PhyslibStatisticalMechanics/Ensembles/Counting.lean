/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Analysis.SpecialFunctions.Stirling
import PhyslibStatisticalMechanics.Ensembles.MaximumEntropy

/-!
# Counting states of an Einstein solid

The modes are distinguishable and share a common energy quantum. We measure energies
in quanta above the ground state, entropies in units of the Boltzmann constant.
For `n + 1` modes with `q` quanta, stars and bars gives `(n + q).choose q` states.
The offset by one makes the discrete entropy slope particularly simple.

Assume equal probabilities on this shell. Its entropy is the logarithm of its size.
Scaling to `n * L + 1` modes and `q * L` quanta, Stirling's formula gives the limit
of entropy divided by `L`. No continuity in the energy of a finite solid is assumed.
-/

namespace PhyslibStatisticalMechanics.Einstein

open Filter Topology Real

noncomputable section

/-- Occupation numbers for `n + 1` modes, with total excitation `q`. -/
def shell (n q : ℕ) : Finset (Fin (n + 1) →₀ ℕ) :=
  Finset.univ.finsuppAntidiag q

/-- Number of microstates in the shell. -/
def multiplicity (n q : ℕ) : ℕ := (shell n q).card

/-- Stars and bars for the oscillator occupations. -/
theorem multiplicity_eq (n q : ℕ) : multiplicity n q = (n + q).choose q := by
  rw [multiplicity, shell, Finset.card_finsuppAntidiag_nat_eq_choose]
  simp [show n + 1 + q - 1 = n + q by omega]

/-- Every shell has a state, including the shell with zero excitations. -/
theorem multiplicity_pos (n q : ℕ) : 0 < multiplicity n q := by
  rw [multiplicity_eq]
  exact Nat.choose_pos (Nat.le_add_left q n)

/-- The shell gains states according to this exact recurrence. -/
theorem multiplicity_succ (n q : ℕ) :
    (n + q + 1) * multiplicity n q = multiplicity n (q + 1) * (q + 1) := by
  rw [multiplicity_eq, multiplicity_eq, ← Nat.add_assoc, Nat.add_one_mul_choose_eq]

/-- The microcanonical postulate assigns equal probability to each microstate. -/
def uniform (n q : ℕ) : ↥(shell n q) → ℝ := gibbs (fun _ => 0)

/-- There is one share of the total probability per occupation vector. -/
theorem uniform_apply (n q : ℕ) (s : ↥(shell n q)) :
    uniform n q s = 1 / (multiplicity n q : ℝ) := by
  simp [uniform, gibbs, partitionSum, tsum_fintype, multiplicity]

/-- Equal weights on an oscillator shell form a probability law. -/
theorem isProb_uniform (n q : ℕ) : IsProb (uniform n q) := by
  have : Nonempty ↥(shell n q) := (Finset.card_pos.mp (multiplicity_pos n q)).to_subtype
  exact isProb_gibbs Summable.of_finite

/-- Boltzmann's shell entropy formula, in units of the Boltzmann constant. -/
theorem entropy_uniform (n q : ℕ) :
    entropy (uniform n q) = log (multiplicity n q) := by
  have : Nonempty ↥(shell n q) := (Finset.card_pos.mp (multiplicity_pos n q)).to_subtype
  rw [uniform, entropy_gibbs (X := fun _ : ↥(shell n q) => 0) Summable.of_finite Summable.of_finite]
  simp [partitionSum, tsum_fintype, multiplicity]

/-- Inverse temperature in reciprocal quantum units, for positive mode and energy densities. -/
def beta (n u : ℝ) : ℝ := log ((n + u) / u)

/-- Removing one quantum from the solid costs exactly this much entropy. -/
theorem entropy_difference (n q : ℕ) :
    entropy (uniform n (q + 1)) - entropy (uniform n q) = beta n (q + 1) := by
  have h : (0 : ℝ) < multiplicity n q := by exact_mod_cast multiplicity_pos n q
  have k : (0 : ℝ) < multiplicity n (q + 1) := by exact_mod_cast multiplicity_pos n (q + 1)
  rw [entropy_uniform, entropy_uniform, ← log_div k.ne' h.ne', beta]
  congr 1
  rw [div_eq_div_iff h.ne' (by positivity), ← add_assoc]
  exact_mod_cast (multiplicity_succ n q).symm

/-- Smooth entropy per unit of scaling, in units of the Boltzmann constant. -/
def bulkEntropy (n u : ℝ) : ℝ :=
  (n + u) * log (n + u) - n * log n - u * log u

/-- Stirling asymptotics for the logarithm of `(a * l)!` per unit of scaling. -/
theorem factorial_limit {a : ℕ} (ha : 0 < a) :
    Tendsto (fun l : ℕ => log ((a * l).factorial : ℝ) / l - a * (log l - 1))
      atTop (𝓝 ((a : ℝ) * log a)) := by
  have hmul : Tendsto (fun l : ℕ => a * l) atTop atTop :=
    tendsto_atTop_mono (fun l => Nat.le_mul_of_pos_left l ha) tendsto_id
  have hs := ((Stirling.tendsto_stirlingSeq_sqrt_pi.comp hmul).log
    (by positivity)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlog : Tendsto (fun l : ℕ => log l / (l : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have hc := tendsto_const_div_atTop_nhds_zero_nat (log (2 * a))
  have h := ((hs.add (((hc.add hlog).const_mul (1/2 : ℝ)))).add_const (a * log a))
  simp only [mul_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with l hl
  simp only [Function.comp_apply, Stirling.log_stirlingSeq_formula, Nat.cast_mul]
  rw [← mul_assoc (2 : ℝ), log_mul (by positivity) (by positivity),
    log_div (by positivity) (by positivity), log_exp, log_mul (show (a : ℝ) ≠ 0 by positivity) (show (l : ℝ) ≠ 0 by positivity)]
  field_simp
  ring

/-- Entropy per unit of scaling converges to `bulkEntropy` for fixed positive
`n` and `q`. The state has `n * l + 1` modes and `q * l` quanta. -/
theorem entropy_limit {n q : ℕ} (hn : 0 < n) (hq : 0 < q) :
    Tendsto (fun l : ℕ => entropy (uniform (n * l) (q * l)) / l)
      atTop (𝓝 (bulkEntropy n q)) := by
  have h := ((factorial_limit (Nat.add_pos_left hn q)).sub
    (factorial_limit hn)).sub (factorial_limit hq)
  rw [Nat.cast_add] at h
  apply h.congr
  intro l
  rw [entropy_uniform, multiplicity_eq, add_mul n]
  have he : (↑((n*l + q*l).choose (q*l)) : ℝ) * ↑(n*l).factorial * ↑(q*l).factorial =
      ↑(n*l + q*l).factorial := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial (n*l) (q*l)
  have hp : (0 : ℝ) < ↑((n*l + q*l).choose (q*l)) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left (q*l) (n*l))
  rw [← he, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
  ring

end

end PhyslibStatisticalMechanics.Einstein
