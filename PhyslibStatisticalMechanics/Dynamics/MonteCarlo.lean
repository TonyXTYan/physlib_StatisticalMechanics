/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Dynamics.Sampling
import PhyslibStatisticalMechanics.Dynamics.LocalUpdates

/-!
# From a Markov contraction to finite Monte Carlo error

Work with a finite Markov chain and a stationary probability p. A lower
bound δ p on each row with 0 < δ ≤ 1 gives an L² contraction on centred observations.
For a reversible chain this bounds the absolute spectral gap from below.
No reversibility is required for the contraction argument itself.

For observations in equilibrium, the covariance at lag k is the stationary
inner product of the centred observable with its k-step forecast. The
finite-window results assume this population covariance model. They do
not estimate a gap from a trace. The separate mixing bias bound applies
to a single reading after a transient start.
-/

noncomputable section
namespace PhyslibStatisticalMechanics.MonteCarlo
open Finset FiniteGibbs Sampling

variable {S : Type*} [Fintype S]

/-- Expected next reading, conditional on the current state. -/
def forecast (K : Transition S) (f : S → ℝ) (i : S) : ℝ :=
  ∑ j, K.prob i j * f j

/-- Second moment, equal to the variance for a centred observable. -/
def moment (p f : S → ℝ) : ℝ := ∑ i, p i * (f i)^2

/-- One-step L² contraction with factor at most 1−δ on centred observables. -/
def HasGap (K : Transition S) (p : S → ℝ) (δ : ℝ) : Prop :=
  0 < δ ∧ δ ≤ 1 ∧ ∀ f : S → ℝ, mean p f = 0 →
    moment p (forecast K f) ≤ (1-δ)^2 * moment p f

/-- Lag covariance for a centred scalar observable in stationarity. -/
def lag (K : Transition S) (p f : S → ℝ) (k : ℕ) : ℝ :=
  ∑ i, p i * f i * (forecast K)^[k] f i

variable {K : Transition S} {p f : S → ℝ} {δ : ℝ}

private theorem positive (hp : IsProb p) (g : S → ℝ) : 0 ≤ moment p g :=
  sum_nonneg fun i _ => mul_nonneg (hp.nonneg i) (sq_nonneg _)

private theorem cauchy (w : S → ℝ) (hw : ∀ i, 0 ≤ w i) (a b : S → ℝ) :
    (∑ i, w i * a i * b i)^2 ≤ moment w a * moment w b := by
  have h := sum_mul_sq_le_sq_mul_sq univ
    (fun i => Real.sqrt (w i) * a i) (fun i => Real.sqrt (w i) * b i)
  have hi (i : S) : Real.sqrt (w i) * a i * (Real.sqrt (w i) * b i) =
      w i * a i * b i := by
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (hw i), mul_assoc]
  simpa only [hi, mul_pow, Real.sq_sqrt (hw _), moment] using h

private theorem invariant (hs : K.step p = p) (g : S → ℝ) :
    mean p (forecast K g) = mean p g := by
  unfold mean forecast
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, show ∀ j, ∑ i, p i * K.prob i j = p j from fun j => congrFun hs j]

/-- A common refresh component supplies a quantitative gap. The bound applies
also to a block of steps when only its product kernel has this property. -/
theorem gap_of_common (hp : IsProb p) (hs : K.step p = p) (hδ : 0 < δ) (hd : δ ≤ 1)
    (common : ∀ i j, δ * p j ≤ K.prob i j) : HasGap K p δ := by
  refine ⟨hδ, hd, ?_⟩
  intro g hg
  let w := fun i j => K.prob i j - δ * p j
  have row (i : S) : ∑ j, w i j = 1-δ := by
    simp only [w, sum_sub_distrib, ← mul_sum, (K.row i).sum_eq_one, hp.sum_eq_one, mul_one]
  have col (j : S) : ∑ i, p i * w i j = (1-δ)*p j := by
    have hh : ∑ i, p i * K.prob i j = p j := congrFun hs j
    simp only [w, mul_sub, sum_sub_distrib, hh, ← sum_mul, hp.sum_eq_one]
    ring
  have bound (i : S) : (forecast K g i)^2 ≤ (1-δ) * moment (w i) g := by
    have h := cauchy (w i) (fun j => sub_nonneg.mpr (common i j)) (fun _ => 1) g
    have h1 : moment (w i) (fun _ => 1) = 1-δ := by simpa [moment] using row i
    have h2 : ∑ j, w i j * g j = forecast K g i := by
      unfold mean at hg
      simp only [w, sub_mul, sum_sub_distrib, mul_assoc δ, ← mul_sum, hg, mul_zero, sub_zero,
        forecast]
    simpa only [mul_one, h1, h2] using h
  calc
    _ ≤ ∑ i, p i * ((1-δ) * moment (w i) g) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bound i) (hp.nonneg i)
    _ = (1-δ) * ∑ j, (∑ i, p i * w i j) * (g j)^2 := by
      simp only [moment, sum_mul, mul_sum, mul_assoc, mul_left_comm (p _) (1-δ)]
      rw [sum_comm]
    _ = _ := by simp only [col, moment, mul_assoc, ← mul_sum, sq]

/-- For symmetric proposals bounded below by δ > 0, Metropolis with a
positive normalised target has an absolute L² gap at least δ. -/
theorem metropolis_gap [DecidableEq S] (hp : IsProb p) (pos : ∀ i, 0 < p i)
    (symm : ∀ i j, K.prob i j = K.prob j i) (hδ : 0 < δ) (hd : δ ≤ 1)
    (lower : ∀ i j, δ ≤ K.prob i j) :
    HasGap (K.metropolis p pos) p δ :=
  gap_of_common hp
    ((K.metropolis p pos).stationary_of_detailedBalance (K.metropolis_detailedBalance pos symm))
    hδ hd (K.metropolis_common pos hp lower)

/-- For local chains the one-step minorisation can fail. If m steps
allow every pair, the smallest m-step entry supplies a gap for observations
spaced m steps apart. It can be very small. -/
theorem block_gap [Nonempty S] (hp : IsProb p) (hs : K.step p = p) {m : ℕ}
    (pos : ∀ i j, 0 < (K.block m).prob i j) :
    ∃ δ, HasGap (K.block m) p δ := by
  obtain ⟨⟨i,j⟩, _, h⟩ := exists_min_image univ
    (fun v : S × S => (K.block m).prob v.1 v.2) univ_nonempty
  refine ⟨_, gap_of_common hp ?_ (pos i j) (((K.block m).row i).le_one j) ?_⟩
  · rw [K.block_step]
    exact Function.iterate_fixed hs m
  · intro a b
    exact (mul_le_of_le_one_right (pos i j).le (hp.le_one b)).trans (h (a,b) (mem_univ _))

/-- Any real eigenmode with zero mean and positive variance has eigenvalue
of absolute value at most 1−δ. This controls alternating modes as well. -/
theorem eigenvalue_bound (gap : HasGap K p δ)
    (hf : mean p f = 0) (hv : 0 < moment p f) {r : ℝ}
    (he : ∀ i, forecast K f i = r * f i) : |r| ≤ 1-δ := by
  have h := gap.2.2 f hf
  have e : moment p (forecast K f) = r^2 * moment p f := by
    simp only [moment, he, mul_pow, mul_left_comm (p _) (r^2), mul_sum]
  rw [e] at h
  rw [← sq_le_sq₀ (abs_nonneg _) (sub_nonneg.mpr gap.2.1), sq_abs]
  exact le_of_mul_le_mul_right h hv

/-- Geometric autocovariance bound for the exact stationary kernel. -/
theorem lag_bound (hp : IsProb p) (hs : K.step p = p) (gap : HasGap K p δ)
    (hf : mean p f = 0) (k : ℕ) :
    |lag K p f k| ≤ (1-δ)^k * moment p f := by
  have iter (n : ℕ) : mean p ((forecast K)^[n] f) = 0 ∧
      moment p ((forecast K)^[n] f) ≤ ((1-δ)^n)^2 * moment p f := by
    induction n with
    | zero => simp [hf]
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ' (1-δ) n, mul_pow, mul_assoc, invariant hs]
      exact ⟨ih.1, (gap.2.2 _ ih.1).trans (mul_le_mul_of_nonneg_left ih.2 (sq_nonneg _))⟩
  have hv := positive hp f
  rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg (pow_nonneg (sub_nonneg.mpr gap.2.1) k) hv),
    sq_abs, mul_pow]
  exact (cauchy p hp.nonneg f ((forecast K)^[k] f)).trans
    ((mul_le_mul_of_nonneg_left (iter k).2 hv).trans_eq (by ring))

/-- For a single eigenmode the lag dependence is exactly geometric.
A negative eigenvalue causes alternating correlations. -/
theorem lag_eigen {r : ℝ} (he : ∀ i, forecast K f i = r * f i) (k : ℕ) :
    lag K p f k = r^k * moment p f := by
  have step (n : ℕ) (i : S) : (forecast K)^[n] f i = r^n * f i := by
    induction n generalizing i with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ, mul_assoc, ← he]
      simp only [forecast, ih, mul_left_comm (K.prob i _) (r^n), mul_sum]
  unfold lag moment
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [step]
  ring

private theorem geometric (hδ : 0 < δ) (hd : δ ≤ 1) (n : ℕ) :
    (∑ k ∈ range n, (1-δ)^(k+1)) ≤ (1-δ)/δ := by
  simp only [pow_succ, ← sum_mul]
  have h : (∑ k ∈ range n, (1-δ)^k) * δ ≤ 1 := by
    have e := geom_sum_mul (1-δ) n
    linarith [pow_nonneg (sub_nonneg.mpr hd) n]
  rw [le_div_iff₀ hδ, mul_right_comm]
  exact mul_le_of_le_one_left (sub_nonneg.mpr hd) h

variable {Ω : Type*} [Fintype Ω] {q : Ω → ℝ} {n : ℕ}

/-- A finite-n upper bound for the sample mean variance. For an independent
refresh (δ = 1) it gives the usual variance divided by n. It suffices to
specify the lag covariances of the observed window, without any asymptotics. -/
theorem variance_bound (hp : IsProb p) (hs : K.step p = p)
    (gap : HasGap K p δ) (hf : mean p f = 0)
    (hq : IsProb q) (X : ℕ → Ω → ℝ) (hn : 0 < n)
    (hc : ∀ i j, i ≤ j → j < n → covariance q (X i) (X j) = lag K p f (j-i)) :
    variance q (average X n) ≤ (2-δ)/δ * moment p f / n := by
  have hv := positive hp f
  have hz : lag K p f 0 = moment p f := by
    simp [lag, moment, sq, mul_assoc]
  have hsum : (∑ k ∈ range n, ((n : ℝ)-1-k) * lag K p f (k+1)) ≤
      (n : ℝ) * moment p f * ((1-δ)/δ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (geometric gap.1 gap.2.1 n) (by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro k hk
    have hkn : (k : ℝ)+1 ≤ n := by exact_mod_cast (mem_range.mp hk : k+1 ≤ n)
    have h := (le_abs_self _).trans (lag_bound hp hs gap hf (k+1))
    have ha : 0 ≤ 1-δ := sub_nonneg.mpr gap.2.1
    calc
      _ ≤ ((n : ℝ)-1-k) * ((1-δ)^(k+1) * moment p f) :=
        mul_le_mul_of_nonneg_left h (by linarith)
      _ ≤ (n : ℝ) * ((1-δ)^(k+1) * moment p f) :=
        mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg (α := ℝ) k)]) (by positivity)
      _ = _ := by ring
  rw [variance_average hq X (lag K p f) hn hc, hz]
  refine (div_le_div_of_nonneg_right (add_le_add_right
    (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 2)) _) (sq_nonneg _)).trans_eq ?_
  field_simp [gap.1.ne']
  ring

/-- Probability of an absolute deviation at least e from the population
mean, under the given probability law on trajectories. -/
def tail (q A : Ω → ℝ) (e : ℝ) : ℝ :=
  ∑ s, if e ≤ |A s - mean q A| then q s else 0

/-- Chebyshev bound for an observable of the entire trajectory. -/
theorem tail_le (hq : IsProb q) (A : Ω → ℝ) {e : ℝ} (he : 0 < e) :
    tail q A e ≤ variance q A / e^2 := by
  rw [le_div_iff₀ (by positivity), variance_eq_sum hq, tail, sum_mul]
  apply sum_le_sum
  intro s _
  split
  · rename_i h
    have hs := pow_le_pow_left₀ he.le h 2
    rw [sq_abs] at hs
    exact mul_le_mul_of_nonneg_left hs (hq.nonneg s)
  · rw [zero_mul]
    exact mul_nonneg (hq.nonneg s) (sq_nonneg _)

/-- Non-asymptotic probability bound. The reference is the expectation
under the window law. This equals the equilibrium mean for a stationary run.
No Gaussian approximation or assumption of independent readings is used. -/
theorem error_bound (hp : IsProb p) (hs : K.step p = p)
    (gap : HasGap K p δ) (hf : mean p f = 0)
    (hq : IsProb q) (X : ℕ → Ω → ℝ) (hn : 0 < n)
    (hc : ∀ i j, i ≤ j → j < n → covariance q (X i) (X j) = lag K p f (j-i))
    {e : ℝ} (he : 0 < e) :
    tail q (average X n) e ≤ (2-δ)/δ * moment p f / n / e^2 :=
  (tail_le hq _ he).trans (div_le_div_of_nonneg_right
    (variance_bound hp hs gap hf hq X hn hc) (sq_nonneg _))

/-- For a bounded observable, the bias of one reading after m steps
is bounded from any initial distribution r. The bound decays geometrically
when 0 < δ ≤ 1. The distance here is twice total variation. -/
theorem mixing_bias (hp : IsProb p) (hs : K.step p = p) (hd : δ ≤ 1)
    (common : ∀ i j, δ * p j ≤ K.prob i j) {r : S → ℝ} (hr : IsProb r)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ i, |f i| ≤ B) (m : ℕ) :
    |mean (K.step^[m] r) f - mean p f| ≤ B * ((1-δ)^m * Transition.distance r p) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (K.distance_iterate_le hr hp hs hp hd common m) hB)
  unfold mean Transition.distance
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← sub_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hb i) (abs_nonneg _)

/-- Conditional expectations iterated k times give the same result as
one expectation under the k-step transition law. -/
theorem forecast_block (K : Transition S) (f : S → ℝ) (k : ℕ) :
    forecast (K.block k) f = (forecast K)^[k] f := by
  induction k generalizing f with
  | zero =>
    classical
    funext i
    simp [forecast, Transition.block, ite_mul]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ← ih]
    funext i
    change (∑ j, K.step ((K.block n).prob i) j * f j) =
      ∑ t, (K.block n).prob i t * forecast K f t
    simp only [Transition.step, forecast, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]

/-- Two-time marginals of a stationary Markov run Y, specified through
expectations against every pair function. No conditions outside the window. -/
def StationaryPairs (K : Transition S) (p : S → ℝ) (q : Ω → ℝ)
    (Y : ℕ → Ω → S) (n : ℕ) : Prop :=
  ∀ i j, i ≤ j → j < n → ∀ g : S → S → ℝ,
    mean q (fun ω => g (Y i ω) (Y j ω)) =
      ∑ s, p s * forecast (K.block (j-i)) (g s) s

variable {Y : ℕ → Ω → S}

/-- Every observation has the equilibrium mean. -/
theorem StationaryPairs.marginal (law : StationaryPairs K p q Y n)
    (f : S → ℝ) {i : ℕ} (hi : i < n) : mean q (f ∘ Y i) = mean p f := by
  simpa [Function.comp_def, forecast_block, mean] using
    law i i le_rfl hi (fun s _ => f s)

/-- The covariance model used for the sample error follows from stationary
pair laws, by applying them to the product of two centred readings. -/
theorem StationaryPairs.cov (law : StationaryPairs K p q Y n) (hf : mean p f = 0)
    (i j : ℕ) (hij : i ≤ j) (hj : j < n) :
    covariance q (f ∘ Y i) (f ∘ Y j) = lag K p f (j-i) := by
  rw [covariance, law.marginal f hj, hf, mul_zero, sub_zero]
  refine (law i j hij hj (fun s t => f s * f t)).trans ?_
  unfold lag
  rw [← forecast_block]
  apply sum_congr rfl
  intro s _
  simp only [forecast, mul_assoc, mul_left_comm ((K.block _).prob s _) (f s), mul_sum]

/-- End-to-end finite error bound for stationary pairs under a common refresh
component. The probability concerns deviation from the equilibrium mean of
the centred observable, which is zero. -/
theorem stationary_error (hp : IsProb p) (hs : K.step p = p)
    (hδ : 0 < δ) (hd : δ ≤ 1) (common : ∀ i j, δ * p j ≤ K.prob i j)
    (hf : mean p f = 0) (hq : IsProb q) (hn : 0 < n) (law : StationaryPairs K p q Y n)
    {e : ℝ} (he : 0 < e) :
    (∑ ω, if e ≤ |average (fun i => f ∘ Y i) n ω| then q ω else 0) ≤
      (2-δ)/δ * moment p f / n / e^2 := by
  have hz : mean q (average (fun i => f ∘ Y i) n) = 0 := by
    have heq : average (fun i => f ∘ Y i) n =
        fun ω => ∑ i ∈ range n, (f ∘ Y i) ω * (n : ℝ)⁻¹ := by
      funext ω
      rw [average, div_eq_mul_inv, sum_mul]
    rw [heq, mean]
    simp only [mul_sum, ← mul_assoc]
    rw [sum_comm]
    apply sum_eq_zero
    intro i hi
    rw [← sum_mul]
    change mean q (f ∘ Y i) * _ = 0
    rw [law.marginal f (mem_range.mp hi), hf, zero_mul]
  have bound := error_bound hp hs (gap_of_common hp hs hδ hd common) hf hq
    (fun i => f ∘ Y i) hn (law.cov hf) he
  simpa only [tail, hz, sub_zero] using bound

end PhyslibStatisticalMechanics.MonteCarlo
end
