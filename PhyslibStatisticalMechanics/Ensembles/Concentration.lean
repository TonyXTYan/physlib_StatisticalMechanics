/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Ensembles.Counting
import PhyslibStatisticalMechanics.Ensembles.Equivalence

/-!
# Concentration of the binary canonical ensemble

For independent two-level sites, a change of Bernoulli parameter gives an exponential
bound on the mass of an entire tail of excitation shells. The exponent is the binary
relative entropy. The proof works directly with finite shell counts. We also bound
the contribution of atypical shells to a prescribed local observation and prove
the exact exponential rate at every fixed rational density in the open unit interval.

The Bernoulli model allows any interior parameter `p`. For canonical sites with
unit energy gap and positive inverse temperature `β`, one has
`p = exp (-β) / (1 + exp (-β)) < 1/2`.
-/

noncomputable section
namespace PhyslibStatisticalMechanics.BinarySites

open Filter Topology Real

/-- Canonical probability of the shell with `k` occupied sites, for single-site
occupation probability `p`. Every configuration on that shell has the same weight. -/
def shellMass (p : ℝ) (n k : ℕ) : ℝ :=
  (shell n k).card * (p ^ k * (1-p) ^ (n-k))

/-- The shell masses sum to one by the binomial theorem. -/
theorem sum_shellMass (p : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), shellMass p n k = 1 := by
  simpa [shellMass, shell_card, mul_comm, mul_left_comm, mul_assoc] using
    (add_pow p (1-p) n).symm

variable {p q : ℝ}

/-- Relative entropy of Bernoulli parameter `q` with respect to `p`, written
as the negative mean log likelihood ratio. Both parameters will be interior. -/
def binaryRate (q p : ℝ) : ℝ :=
  -(q * log (p/q) + (1-q) * log ((1-p)/(1-q)))

/-- A deviation to a distinct interior density has strictly positive cost. -/
theorem binaryRate_pos (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hne : p ≠ q) : 0 < binaryRate q p := by
  have hp' := sub_pos.mpr hp.2
  have hq' := sub_pos.mpr hq.2
  have a := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos hp.1 hq.1)
    (mt (div_eq_one_iff_eq hq.1.ne').mp hne)) hq.1
  have b := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hp' hq')) hq'.le
  rw [mul_sub, mul_div_cancel₀ _ hq.1.ne'] at a
  rw [mul_sub, mul_div_cancel₀ _ hq'.ne'] at b
  unfold binaryRate
  linarith

private theorem change_parameter (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {n k : ℕ} (hk : k ≤ n) :
    shellMass p n k = shellMass q n k *
      exp (k * log (p/q) + (n - (k : ℝ)) * log ((1-p)/(1-q))) := by
  have hp' := sub_pos.mpr hp.2
  have hq' := sub_pos.mpr hq.2
  rw [← Nat.cast_sub hk, exp_add, exp_nat_mul, exp_nat_mul,
    exp_log (div_pos hp.1 hq.1), exp_log (div_pos hp' hq')]
  unfold shellMass
  rw [mul_assoc, mul_mul_mul_comm (q^k), ← mul_pow, ← mul_pow,
    mul_div_cancel₀ _ hq.1.ne', mul_div_cancel₀ _ hq'.ne']

/-- Chernoff bound for either tail, or any collection of shells beyond `q` on
the side away from `p`. For `q > p` the condition is `k ≥ n q`, and for `q < p`
it is `k ≤ n q`. -/
theorem shell_tail_le (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {n : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range (n+1))
    (side : ∀ k ∈ s, 0 ≤ (q-p) * (k - (n : ℝ)*q)) :
    ∑ k ∈ s, shellMass p n k ≤ exp (-(n : ℝ) * binaryRate q p) := by
  have hp' := sub_pos.mpr hp.2
  have hq' := sub_pos.mpr hq.2
  have nn (k : ℕ) : 0 ≤ shellMass q n k :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hq.1.le _) (pow_nonneg hq'.le _))
  calc
    _ ≤ ∑ k ∈ s, shellMass q n k * exp (-(n : ℝ) * binaryRate q p) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [change_parameter hp hq (Nat.le_of_lt_succ (Finset.mem_range.mp (hs hk)))]
      apply mul_le_mul_of_nonneg_left _ (nn k)
      apply exp_le_exp.mpr
      have sign : 0 ≤ (log ((1-p)/(1-q)) - log (p/q)) * (k - (n : ℝ)*q) := by
        rcases le_or_gt p q with h | h
        · rcases h.eq_or_lt with rfl | h
          · simp [div_self hq.1.ne', div_self hq'.ne']
          have cmp : log (p/q) ≤ log ((1-p)/(1-q)) := log_le_log (div_pos hp.1 hq.1)
            ((div_le_div_iff₀ hq.1 hq').mpr (by linarith))
          exact mul_nonneg (sub_nonneg.mpr cmp)
            (nonneg_of_mul_nonneg_right (side k hk) (sub_pos.mpr h))
        · have cmp : log ((1-p)/(1-q)) ≤ log (p/q) := log_le_log (div_pos hp' hq')
            ((div_le_div_iff₀ hq' hq.1).mpr (by linarith))
          exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr cmp)
            (nonpos_of_mul_nonneg_right (side k hk) (sub_neg.mpr h))
      unfold binaryRate
      linarith
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      apply mul_le_of_le_one_left (exp_pos _).le
      exact (Finset.sum_le_sum_of_subset_of_nonneg hs (fun k _ _ => nn k)).trans_eq
        (sum_shellMass q n)

/-- Shells outside an open interval of densities. Count inequalities avoid
division by zero for the empty system. -/
def atypical (l u : ℝ) (n : ℕ) : Finset ℕ :=
  (Finset.range (n+1)).filter fun k => (k : ℝ) ≤ n*l ∨ n*u ≤ (k : ℝ)

variable {l u : ℝ}

/-- Exponential concentration between two fixed interior cutoffs straddling `p`. -/
theorem atypical_le (hl : 0 < l) (hlp : l < p) (hpu : p < u) (hu : u < 1) (n : ℕ) :
    ∑ k ∈ atypical l u n, shellMass p n k ≤
      exp (-(n : ℝ) * binaryRate l p) + exp (-(n : ℝ) * binaryRate u p) := by
  have hp : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hl.trans hlp, hpu.trans hu⟩
  have sub : atypical l u n ⊆ Finset.range (n+1) := Finset.filter_subset _ _
  rw [← Finset.sum_filter_add_sum_filter_not (atypical l u n) (fun k => (k : ℝ) ≤ n*l)]
  apply add_le_add
  · apply shell_tail_le hp ⟨hl, hlp.trans hp.2⟩ ((Finset.filter_subset _ _).trans sub)
    intro k hk
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlp.le)
      (sub_nonpos.mpr (Finset.mem_filter.mp hk).2)
  · apply shell_tail_le hp ⟨hp.1.trans hpu, hu⟩ ((Finset.filter_subset _ _).trans sub)
    intro k hk
    obtain ⟨hk, notlow⟩ := Finset.mem_filter.mp hk
    exact mul_nonneg (sub_nonneg.mpr hpu.le)
      (sub_nonneg.mpr ((Finset.mem_filter.mp hk).2.resolve_left notlow))

private theorem rate_limit (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hne : p ≠ q) :
    Tendsto (fun n : ℕ => exp (-(n : ℝ) * binaryRate q p)) atTop (𝓝 0) := by
  simp_rw [neg_mul, ← mul_neg, exp_nat_mul]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos (binaryRate_pos hp hq hne)))

/-- The canonical probability of being outside any such density interval vanishes. -/
theorem tendsto_atypical (hl : 0 < l) (hlp : l < p) (hpu : p < u) (hu : u < 1) :
    Tendsto (fun n => ∑ k ∈ atypical l u n, shellMass p n k) atTop (𝓝 0) := by
  have hp : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hl.trans hlp, hpu.trans hu⟩
  have h := (rate_limit hp ⟨hl, hlp.trans hp.2⟩ hlp.ne').add
    (rate_limit hp ⟨hp.1.trans hpu, hu⟩ hpu.ne)
  rw [zero_add] at h
  refine squeeze_zero (fun n => Finset.sum_nonneg fun k _ => ?_) (atypical_le hl hlp hpu hu) h
  exact mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (pow_nonneg hp.1.le _) (pow_nonneg (sub_nonneg.mpr hp.2.le) _))

/-- Conditioning on the count, then mixing over all shells, gives the independent
site probability exactly at finite size for every specified word that fits. -/
theorem sum_shellMass_wordProbability (p : ℝ) {n a b : ℕ} (fit : a+b ≤ n) :
    ∑ k ∈ Finset.range (n+1), shellMass p n k * wordProbability n k a b =
      p^a * (1-p)^b := by
  let s := (Finset.range (n+1)).filter fun k => a ≤ k ∧ b ≤ n-k
  have restr : ∑ k ∈ Finset.range (n+1), shellMass p n k * wordProbability n k a b =
      ∑ k ∈ s, shellMass p n k * wordProbability n k a b := by
    unfold s
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : a ≤ k ∧ b ≤ n-k <;> simp [wordProbability, h]
  rw [restr]
  calc
    _ = ∑ j ∈ Finset.range (n-(a+b)+1), p^a * (1-p)^b * shellMass p (n-(a+b)) j := by
      refine Finset.sum_bij' (fun k _ => k-a) (fun j _ => j+a) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        simp only [s, Finset.mem_filter, Finset.mem_range] at hk
        rw [Finset.mem_range]
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        simp only [s, Finset.mem_filter, Finset.mem_range]
        omega
      · exact fun k hk => Nat.sub_add_cancel (Finset.mem_filter.mp hk).2.1
      · exact fun j _ => Nat.add_sub_cancel j a
      · intro k hk
        obtain ⟨hk, ok⟩ := Finset.mem_filter.mp hk
        have hkn := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        have pos : (0 : ℝ) < (shell n k).card := by
          rw [shell_card]
          exact_mod_cast Nat.choose_pos hkn
        rw [wordProbability, ite_eq_left ok]
        unfold shellMass
        rw [show n-(a+b)-(k-a) = n-k-b by omega]
        have h1 : p ^ k = p ^ a * p ^ (k-a) := by rw [← pow_add, Nat.add_sub_of_le ok.1]
        have h2 : (1-p)^(n-k) = (1-p)^b * (1-p)^(n-k-b) := by
          rw [← pow_add, Nat.add_sub_of_le ok.2]
        rw [h1, h2]
        field_simp
    _ = _ := by rw [← Finset.mul_sum, sum_shellMass, mul_one]

private theorem word_le_one {n k : ℕ} (hk : k ≤ n) (a b : ℕ) :
    wordProbability n k a b ≤ 1 := by
  rw [wordProbability]
  split
  · next h =>
      have pos : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
      rw [shell_card, shell_card, div_le_one pos]
      exact_mod_cast calc
        (n-(a+b)).choose (k-a) ≤ (n-a).choose (k-a) := Nat.choose_le_choose _ (by omega)
        _ = (n-a).choose (n-k) := Nat.choose_symm_of_eq_add (by omega)
        _ ≤ n.choose (n-k) := Nat.choose_le_choose _ (Nat.sub_le _ _)
        _ = n.choose k := Nat.choose_symm hk
  · exact zero_le_one

/-- Contribution to the probability of a prescribed word from shells with
density strictly between the cutoffs. This is a joint probability, before
renormalisation by the mass inside the window. -/
def typicalWord (l u p : ℝ) (n a b : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n+1) \ atypical l u n, shellMass p n k * wordProbability n k a b

private theorem missing_mass (hl : 0 < l) (hlp : l < p) (hpu : p < u) (hu : u < 1)
    {n a b : ℕ} (fit : a+b ≤ n) :
    p^a * (1-p)^b - typicalWord l u p n a b ∈
      Set.Icc 0 (∑ k ∈ atypical l u n, shellMass p n k) := by
  have sub : atypical l u n ⊆ Finset.range (n+1) := Finset.filter_subset _ _
  have nn (k : ℕ) : 0 ≤ shellMass p n k := mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (pow_nonneg (hl.trans hlp).le _) (pow_nonneg (sub_nonneg.mpr (hpu.trans hu).le) _))
  rw [← sum_shellMass_wordProbability p fit, typicalWord, ← Finset.sum_sdiff sub,
    add_sub_cancel_left]
  constructor
  · apply Finset.sum_nonneg
    intro k _
    apply mul_nonneg (nn k)
    unfold wordProbability
    split <;> positivity
  · exact Finset.sum_le_sum fun k hk => mul_le_of_le_one_right (nn k)
      (word_le_one (Nat.le_of_lt_succ (Finset.mem_range.mp (sub hk))) a b)

/-- Discarding atypical shells changes a local probability by at most the sum
of the two exponential tail bounds, uniformly over all words that fit. -/
theorem typicalWord_error (hl : 0 < l) (hlp : l < p) (hpu : p < u) (hu : u < 1)
    {n a b : ℕ} (fit : a+b ≤ n) :
    |p^a * (1-p)^b - typicalWord l u p n a b| ≤
      exp (-(n : ℝ) * binaryRate l p) + exp (-(n : ℝ) * binaryRate u p) := by
  have h := missing_mass hl hlp hpu hu fit
  rw [abs_of_nonneg h.1]
  exact h.2.trans (atypical_le hl hlp hpu hu n)

/-- Mixing just the typical shells recovers every fixed word probability in
the limit. This complements `local_equivalence` for a single shell sequence. -/
theorem tendsto_typicalWord (hl : 0 < l) (hlp : l < p) (hpu : p < u) (hu : u < 1)
    (a b : ℕ) :
    Tendsto (fun n => typicalWord l u p n a b) atTop (𝓝 (p^a * (1-p)^b)) := by
  have h : Tendsto (fun n => p^a * (1-p)^b - typicalWord l u p n a b) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_atypical hl hlp hpu hu)
    · filter_upwards [eventually_ge_atTop (a+b)] with n hn
      exact (missing_mass hl hlp hpu hu hn).1
    · filter_upwards [eventually_ge_atTop (a+b)] with n hn
      exact (missing_mass hl hlp hpu hu hn).2
  simpa using (tendsto_const_nhds (x := p^a * (1-p)^b)).sub h

/-- At half filling, the interval from one quarter to three quarters already
recovers the probability of every fixed word in the large-system limit. -/
theorem half_filling_typicalWord (a b : ℕ) :
    Tendsto (fun n => typicalWord (1/4) (3/4) (1/2) n a b) atTop (𝓝 ((1/2 : ℝ)^(a+b))) := by
  have h := tendsto_typicalWord (l := 1/4) (u := 3/4) (p := 1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) a b
  rwa [show (1 : ℝ) - 1/2 = 1/2 by norm_num, ← pow_add] at h

/-- Exact large-deviation rate for the shell with `k L` occupied and `m L`
empty sites, with both counts growing in a fixed ratio. This matches the exponent
in `shell_tail_le` at that density. The binomial count is also the multiplicity
in `Einstein.entropy_limit`, which supplies the Stirling asymptotics. -/
theorem log_shellMass_limit {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun L : ℕ =>
      log (shellMass p ((k+m)*L) (k*L)) / (((k+m)*L : ℕ) : ℝ))
      atTop (𝓝 (-binaryRate (k / ((k : ℝ)+m)) p)) := by
  have hp' := sub_pos.mpr hp.2
  have hk' : (0 : ℝ) < k := by positivity
  have hm' : (0 : ℝ) < m := by positivity
  have hsum := add_pos hk' hm'
  have hc : 1 - k / ((k : ℝ)+m) = m / ((k : ℝ)+m) := by
    field_simp
    ring
  have rate : -binaryRate (k / ((k : ℝ)+m)) p =
      (Einstein.bulkEntropy m k + (k * log p + m * log (1-p))) / ((k : ℝ)+m) := by
    rw [binaryRate, hc, neg_neg, log_div hp.1.ne' (div_pos hk' hsum).ne',
      log_div hp'.ne' (div_pos hm' hsum).ne', log_div hk'.ne' hsum.ne',
      log_div hm'.ne' hsum.ne', Einstein.bulkEntropy, add_comm (m : ℝ) k]
    field_simp
    ring
  rw [rate]
  refine (((Einstein.entropy_limit hm hk).add_const (k * log p + m * log (1-p))).div_const
    ((k : ℝ)+m)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with L hL
  have hpos : (0 : ℝ) < (m*L + k*L).choose (k*L) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left (k*L) (m*L))
  simp only [Einstein.entropy_uniform, Einstein.multiplicity_eq, shellMass, shell_card,
    Nat.add_comm k m, Nat.add_mul, Nat.add_sub_cancel]
  rw [log_mul hpos.ne' (mul_pos (pow_pos hp.1 _) (pow_pos hp' _)).ne',
    log_mul (pow_pos hp.1 _).ne' (pow_pos hp' _).ne', log_pow, log_pow]
  push_cast
  field_simp
  ring

end PhyslibStatisticalMechanics.BinarySites
