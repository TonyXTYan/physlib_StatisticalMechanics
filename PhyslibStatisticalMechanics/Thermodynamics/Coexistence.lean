/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibStatisticalMechanics.Thermodynamics.VanDerWaals
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Parametrising the van der Waals coexistence curve

Use the ratio of the two free volumes as parameter. At each ratio above one
the equal-area equation is linear in the liquid free volume after cancelling
positive factors. A third root of the isobar follows from Rolle's theorem.
The three roots determine the cubic and hence the stability of each branch.

The units and conventions are those of `VanDerWaals`. At fixed positive
temperature we prove existence exactly below criticality. Comparison of
the Gibbs minima then gives uniqueness.
-/

@[expose] public section
noncomputable section
namespace PhyslibStatisticalMechanics.VanDerWaals

open Real Set Filter
open scoped Topology

variable {a b T p l m g r v : ℝ}

private theorem cubic (hb : 0 < b) (hv : b < v) (h : pressure a b T v = p) :
    p*v^3 - (T+p*b)*v^2 + a*v = a*b := by
  have h₁ := hb.trans hv
  have h₂ := sub_pos.mpr hv
  unfold pressure at h
  field_simp at h
  linarith

private theorem divided (hl : p*l^3 - (T+p*b)*l^2 + a*l = a*b)
    (hg : p*g^3 - (T+p*b)*g^2 + a*g = a*b) (h : l < g) :
    p*(l^2 + l*g + g^2) - (T+p*b)*(l+g) + a = 0 := by
  apply mul_left_cancel₀ (sub_pos.mpr h).ne'
  linear_combination hg - hl

private theorem vieta (hb : 0 < b) (hl : b < l) (hm : l < m) (hm' : m < g)
    (h₁ : pressure a b T l = p) (h₃ : pressure a b T m = p) (h₂ : pressure a b T g = p) :
    T+p*b = p*(l+m+g) ∧ a = p*(l*m+l*g+m*g) ∧ p*(l*m*g) = a*b := by
  have hg := hm.trans hm'
  have cl := cubic hb hl h₁
  have cm := cubic hb (hl.trans hm) h₃
  have cg := cubic hb (hl.trans hg) h₂
  have dl := divided cl cm hm
  have dg := divided cm cg hm'
  have hs : T+p*b = p*(l+m+g) := by
    apply mul_left_cancel₀ (sub_pos.mpr hg).ne'
    linear_combination dl - dg
  have hA : a = p*(l*m+l*g+m*g) := by rw [hs] at dl; linarith
  have hab : p*(l*m*g) = a*b := by
    rw [hs] at cl
    linear_combination cl - l * hA
  exact ⟨hs, hA, hab⟩

private theorem rootSlope (hb : 0 < b) (hv : b < v) (h : pressure a b T v = p)
    (hs : T+p*b = p*(v+l+g)) (ha : a = p*(v*l + v*g + l*g)) :
    slope a b T v * ((v-b)*v^2) = -p*(v-l)*(v-g) := by
  have h₁ := hb.trans hv
  have h₂ := sub_pos.mpr hv
  calc
    _ = -3*p*v^2+2*(T+p*b)*v-a := by
      rw [← h, slope, pressure]
      field_simp
      ring
    _ = _ := by rw [hs,ha]; ring

/-- Equal endpoint pressures and chemical potentials force a positive
saturation pressure, negative slopes at both endpoints and a positive
slope at the intervening root. The temperature must be subcritical.
The two volumes straddle the critical volume and pg is bounded by a/b. -/
theorem maxwell_stability (ha : 0 < a) (hb : 0 < b) (hl : b < l) (hg : l < g)
    (h₁ : pressure a b T l = p) (h₂ : pressure a b T g = p)
    (hμ : potential a b T p l = potential a b T p g) :
    0 < p ∧ T < 8*a/(27*b) ∧ slope a b T l < 0 ∧ slope a b T g < 0 ∧
    l < 3*b ∧ 3*b < g ∧ p*g < a/b ∧
    ∃ m ∈ Ioo l g, pressure a b T m = p ∧ 0 < slope a b T m := by
  have hc : ContinuousOn (fun v => -potential a b T p v) (Icc l g) :=
    fun v h => (potential_deriv a T p hb (hl.trans_le h.1)).continuousAt.continuousWithinAt
  obtain ⟨m, ⟨hm,hm'⟩, he⟩ := exists_hasDerivAt_eq_zero
    (f' := fun v => pressure a b T v - p) hg hc (congrArg Neg.neg hμ)
    (fun v h => potential_deriv a T p hb (hl.trans h.1))
  have h₃ := sub_eq_zero.mp he
  obtain ⟨hs,hA,hab⟩ := vieta hb hl hm hm' h₁ h₃ h₂
  have hpl := hb.trans hl
  have hpm := hpl.trans hm
  have hpg := hpl.trans hg
  have hp : 0 < p := pos_of_mul_pos_left (hab.symm ▸ mul_pos ha hb : 0 < p*(l*m*g))
    (by positivity)
  have hml := sub_pos.mpr hm
  have hgm := sub_pos.mpr hm'
  have hgl := sub_pos.mpr hg
  have hmb := sub_pos.mpr (hl.trans hm)
  have hsm : 0 < slope a b T m := by
    have h := rootSlope (l := l) (g := g) hb (hl.trans hm) h₃ (by linarith) (by linarith)
    apply pos_of_mul_pos_left _ (show 0 ≤ (m-b)*m^2 by positivity)
    rw [h, show -p*(m-l)*(m-g) = p*(m-l)*(g-m) by ring]
    positivity
  refine ⟨hp, ?_, ?_, ?_, ?_, ?_, ?_, m, ⟨hm,hm'⟩, h₃, hsm⟩
  · unfold slope at hsm
    field_simp at hsm
    rw [lt_div_iff₀ (by positivity)]
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ m^3 by positivity)
    have h : 0 ≤ 2*a*(m-3*b)^2*(4*m-3*b) :=
      mul_nonneg (by positivity) (by linarith)
    linear_combination 27*b * hsm + h
  · have h := rootSlope (l := m) (g := g) hb hl h₁ hs hA
    have hlb := sub_pos.mpr hl
    apply neg_of_mul_neg_left _ (show 0 ≤ (l-b)*l^2 by positivity)
    rw [h, show -p*(l-m)*(l-g) = -(p*(m-l)*(g-l)) by ring]
    exact neg_neg_of_pos (by positivity)
  · have h := rootSlope (l := l) (g := m) hb (hl.trans hg) h₂ (by linarith) (by linarith)
    have hgb := sub_pos.mpr (hl.trans hg)
    apply neg_of_mul_neg_left _ (show 0 ≤ (g-b)*g^2 by positivity)
    rw [h, show -p*(g-l)*(g-m) = -(p*(g-l)*(g-m)) by ring]
    exact neg_neg_of_pos (by positivity)
  · apply lt_of_mul_lt_mul_left _ ha.le
    have h : 0 < p*l*(g*(m-l)+m*(g-l)) := by positivity
    linear_combination h + 3 * hab + l * hA
  · apply lt_of_mul_lt_mul_left _ ha.le
    have h : 0 < p*g*(m*(g-l)+l*(g-m)) := by positivity
    linear_combination h - 3 * hab - g * hA
  · rw [lt_div_iff₀ hb]
    apply lt_of_mul_lt_mul_right _ hb.le
    have h : 0 < p*g*(l*m-b*b) := by
      exact mul_pos (mul_pos hp hpg)
        (sub_pos.mpr (mul_lt_mul hl (hl.trans hm).le hb hpl.le))
    linear_combination h + hab

private theorem ratio_pos (hr : 1 < r) :
    0 < r^2 - 1 - 2*r*log r ∧ 0 < (r+1)*log r - 2*(r-1) := by
  have h : ∀ x ∈ Icc 1 r, 0 < x := fun _ hx => zero_lt_one.trans_le hx.1
  have dn : ∀ x ∈ Icc 1 r, HasDerivAt (fun x => x^2 - 1 - 2*x*log x)
      (2*x-2*(log x + 1)) x := by
    intro x hx
    have hx' := h x hx
    have d := hasDerivAt_id' x
    refine (((d.pow 2).sub_const 1).sub ((d.const_mul 2).mul (d.log hx'.ne'))).congr_deriv ?_
    field_simp
    ring
  have dd : ∀ x ∈ Icc 1 r, HasDerivAt (fun x => (x+1)*log x - 2*(x-1))
      (log x + x⁻¹ - 1) x := by
    intro x hx
    have hx' := h x hx
    have d := hasDerivAt_id' x
    refine (((d.add_const 1).mul (d.log hx'.ne')).sub
      ((d.sub_const 1).const_mul 2)).congr_deriv ?_
    field_simp
    ring
  have pos : ∀ f f' : ℝ → ℝ, (∀ x ∈ Icc 1 r, HasDerivAt f (f' x) x) →
      (∀ x ∈ Ioo 1 r, 0 < f' x) → f 1 < f r := by
    intro f f' hf hf'
    obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope f f' hr
      (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
      (fun x hx => hf x (Ioo_subset_Icc_self hx))
    have hp := hf' x hx
    rw [he, lt_div_iff₀ (sub_pos.mpr hr)] at hp
    linarith
  constructor
  · have hp := pos _ (fun x => 2*x-2*(log x + 1)) dn (by
      intro x hx
      linarith [log_lt_sub_one_of_pos (h x (Ioo_subset_Icc_self hx)) hx.1.ne'])
    simpa using hp
  · have hp := pos _ (fun x => log x + x⁻¹ - 1) dd (by
      intro x hx
      have hh := log_lt_sub_one_of_pos (inv_pos.mpr (h x (Ioo_subset_Icc_self hx)))
        (inv_ne_one.mpr hx.1.ne')
      rw [log_inv] at hh
      linarith)
    simpa using hp

/-- Liquid free volume when the ratio of vapour to liquid free volume is r > 1.
The excluded volume b sets the volume scale. -/
def liquidFree (b r : ℝ) :=
  b * (r^2 - 1 - 2*r*log r) / (r*((r+1)*log r - 2*(r-1)))

/-- Both numerator and denominator are strictly positive on the physical domain. -/
theorem liquidFree_pos (hb : 0 < b) (hr : 1 < r) : 0 < liquidFree b r := by
  obtain ⟨hn,hd⟩ := ratio_pos hr
  exact div_pos (mul_pos hb hn) (mul_pos (zero_lt_one.trans hr) hd)

private theorem balance_iff {x c : ℝ} (hb : 0 < b) (hr : 1 < r) (hx : 0 < x)
    (hc : 0 < c) (hl : l = b+x) (hg : g = b+r*x) (ha : a = c*l^2*g^2)
    (ht : T = c*(l-b)*(g-b)*(l+g)) (hp : p = c*((l-b)*(g-b)-b^2)) :
    potential a b T p l = potential a b T p g ↔ x = liquidFree b r := by
  have hr₀ := zero_lt_one.trans hr
  have h₁ : 0 < l := by rw [hl]; positivity
  have h₂ : 0 < g := by rw [hg]; positivity
  have he : potential a b T p l - potential a b T p g =
      c*x^2 * (x*(r*((r+1)*log r - 2*(r-1))) - b*(r^2 - 1 - 2*r*log r)) := by
    rw [potential, potential, free, free, ha, ht, hp, show l-b=x by linarith,
      show g-b=r*x by linarith, log_mul hr₀.ne' hx.ne']
    field_simp
    rw [hl,hg]
    ring
  have hd := (ratio_pos hr).2
  rw [← sub_eq_zero, he, mul_eq_zero, or_iff_right (by positivity : c*x^2 ≠ 0),
    sub_eq_zero, liquidFree, eq_div_iff (mul_pos hr₀ hd).ne']

/-- For given attraction and excluded volume, fixing the ratio of free
volumes above one determines the liquid volume, temperature and saturation
pressure uniquely. The vapour volume is fixed by the ratio hypothesis.
No additional stability or equal-area hypotheses are needed in the reverse direction. -/
theorem coexist_iff_ratio (ha : 0 < a) (hb : 0 < b) (hr : 1 < r) (hl : b < l)
    (hg : g - b = r*(l-b)) :
    Coexist a b T p l g ↔
      l - b = liquidFree b r ∧
      T = a/(l^2*g^2)*(l-b)*(g-b)*(l+g) ∧
      p = a/(l^2*g^2)*((l-b)*(g-b)-b^2) := by
  have hx := sub_pos.mpr hl
  have hlg : l < g := by linarith [mul_lt_mul_of_pos_right hr hx]
  have h₁ := hb.trans hl
  have h₂ := h₁.trans hlg
  have hy := sub_pos.mpr (hl.trans hlg)
  let c := a/(l^2*g^2)
  have hc : 0 < c := by unfold c; positivity
  have he : a = c*l^2*g^2 := by unfold c; field_simp
  have left : pressure a b T l = p ↔ T = (p+c*g^2)*(l-b) := by
    rw [pressure, he, sub_eq_iff_eq_add, div_eq_iff hx.ne']
    field_simp
  have right : pressure a b T g = p ↔ T = (p+c*l^2)*(g-b) := by
    rw [pressure, he, sub_eq_iff_eq_add, div_eq_iff hy.ne']
    field_simp
  have bal := balance_iff (T := T) (p := p) hb hr hx hc (show l = b+(l-b) by ring)
    (show g = b+r*(l-b) by linarith) he
  constructor
  · rintro ⟨_, _, hpl, hpg, _, _, harea⟩
    have eql := left.mp hpl
    have eqg := right.mp hpg
    have hp : p = c*((l-b)*(g-b)-b^2) := by
      apply mul_left_cancel₀ (sub_pos.mpr hlg).ne'
      linear_combination eql - eqg
    have ht : T = c*(l-b)*(g-b)*(l+g) := by rw [eql,hp]; ring
    exact ⟨(bal ht hp).mp ((maxwell_iff a T p hb hl hlg).mp harea), ht, hp⟩
  · rintro ⟨hfree, ht, hp⟩
    have hpl : pressure a b T l = p := by rw [left,ht,hp]; unfold c; ring
    have hpg : pressure a b T g = p := by rw [right,ht,hp]; unfold c; ring
    have hμ := (bal ht hp).mpr hfree
    obtain ⟨_, _, hsl, hsg, _⟩ := maxwell_stability ha hb hl hlg hpl hpg hμ
    exact ⟨hl, hlg, hpl, hpg, hsl, hsg, (maxwell_iff a T p hb hl hlg).mpr hμ⟩

/-- Every ratio r > 1 of free volumes occurs for each material with a,b > 0,
at positive pressure and positive subcritical temperature. -/
theorem coexistence_of_ratio (ha : 0 < a) (hb : 0 < b) (hr : 1 < r) :
    ∃ T p l g, 0 < T ∧ T < 8*a/(27*b) ∧ 0 < p ∧
      g - b = r*(l-b) ∧ Coexist a b T p l g := by
  let l := b + liquidFree b r
  let g := b + r * liquidFree b r
  let T := a/(l^2*g^2)*(l-b)*(g-b)*(l+g)
  let p := a/(l^2*g^2)*((l-b)*(g-b)-b^2)
  have hx := liquidFree_pos hb hr
  have hl : b < l := by unfold l; linarith
  have hg : g - b = r*(l-b) := by unfold l g; ring
  have h : Coexist a b T p l g :=
    (coexist_iff_ratio ha hb hr hl hg).mpr ⟨by unfold l; ring, rfl, rfl⟩
  obtain ⟨_, hlg, hpl, hpg, _, _, harea⟩ := (show Coexist a b T p l g from h)
  obtain ⟨hp, ht, _⟩ := maxwell_stability ha hb hl hlg hpl hpg
    ((maxwell_iff a T p hb hl hlg).mp harea)
  refine ⟨T, p, l, g, ?_, ht, hp, hg, h⟩
  have h₁ := hb.trans hl
  have h₂ := h₁.trans hlg
  have h₃ := sub_pos.mpr hl
  have h₄ := sub_pos.mpr (hl.trans hlg)
  unfold T
  positivity

/-- Saturation temperature as a function of the ratio r > 1 of free volumes. -/
def saturationTemperature (a b r : ℝ) :=
  let l := b + liquidFree b r
  let g := b + r * liquidFree b r
  a/(l^2*g^2)*(l-b)*(g-b)*(l+g)

private theorem sat_bounds (ha : 0 < a) (hb : 0 < b) (hr : 1 < r) :
    (∃ p l g, 0 < p ∧ Coexist a b (saturationTemperature a b r) p l g) ∧
    2*b/r ≤ liquidFree b r ∧ liquidFree b r ≤ 2*b ∧
    saturationTemperature a b r * log r < 2*a/b := by
  obtain ⟨T,p,l,g,_,_,hp,hg,h⟩ := coexistence_of_ratio ha hb hr
  have hl := h.1
  obtain ⟨hx,ht,_⟩ := (coexist_iff_ratio ha hb hr hl hg).mp h
  have he : T = saturationTemperature a b r := by
    unfold saturationTemperature
    rw [← hx, ← hg, add_sub_cancel, add_sub_cancel]
    exact ht
  rw [← he, ← hx]
  refine ⟨⟨p, l, g, hp, h⟩, ?_⟩
  obtain ⟨_,hlg,hpl,hpg,_,_,harea⟩ := h
  have hμ := (maxwell_iff a T p hb hl hlg).mp harea
  obtain ⟨_, _, _, _, hlo, hhi, hpg', _⟩ := maxwell_stability ha hb hl hlg hpl hpg hμ
  have hr₀ := zero_lt_one.trans hr
  have h₁ := hb.trans hl
  have h₂ := h₁.trans hlg
  refine ⟨(div_le_iff₀ hr₀).mpr (by linarith), by linarith, ?_⟩
  rw [potential, potential, free, free, hg, log_mul hr₀.ne' (sub_pos.mpr hl).ne'] at hμ
  have h : a/l < a/b := by gcongr
  linarith [div_pos ha h₂, mul_pos hp h₁, show 2*a/b = a/b + a/b by ring]

/-- The two volumes approach the critical volume from opposite sides as
the free-volume ratio decreases to one. This gives the critical temperature. -/
theorem saturation_critical (ha : 0 < a) (hb : 0 < b) :
    Tendsto (saturationTemperature a b) (𝓝[>] 1) (𝓝 (8*a/(27*b))) := by
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hc : Tendsto (fun _ : ℝ => 2*b) (𝓝[>] 1) (𝓝 (2*b)) := tendsto_const_nhds
  have hx : Tendsto (liquidFree b) (𝓝[>] 1) (𝓝 (2*b)) := by
    have hd := hc.div hr one_ne_zero
    rw [div_one] at hd
    refine hd.squeeze' hc ?_ ?_
    · exact eventually_mem_nhdsWithin.mono fun _ h => (sat_bounds ha hb h).2.1
    · exact eventually_mem_nhdsWithin.mono fun _ h => (sat_bounds ha hb h).2.2.1
  have hl := hx.const_add b
  have hg := (hr.mul hx).const_add b
  have hi := (((tendsto_const_nhds (x := a)).div
    ((hl.pow 2).mul (hg.pow 2)) (by positivity)).mul (hl.sub_const b)).mul (hg.sub_const b)
  have h := hi.mul (hl.add hg)
  rw [show a / ((b + 2*b)^2 * (b + 1*(2*b))^2) * (b + 2*b - b) *
      (b + 1*(2*b) - b) * ((b + 2*b) + (b + 1*(2*b))) = 8*a/(27*b) by field_simp; ring] at h
  exact h

/-- For every positive temperature the Maxwell construction admits
two distinct stable phases at positive pressure exactly below the
critical temperature. This is an existence result at fixed T. -/
theorem coexistence_iff_subcritical (ha : 0 < a) (hb : 0 < b) (ht : 0 < T) :
    (∃ p l g, 0 < p ∧ Coexist a b T p l g) ↔ T < 8*a/(27*b) := by
  constructor
  · rintro ⟨p, l, g, _, hl, hg, hpl, hpg, _, _, harea⟩
    exact (maxwell_stability ha hb hl hg hpl hpg
      ((maxwell_iff a T p hb hl hg).mp harea)).2.1
  intro hT
  -- Pick ratios whose temperatures straddle T.
  obtain ⟨x,hx,hTx⟩ := (eventually_mem_nhdsWithin.and
    ((saturation_critical ha hb).eventually (lt_mem_nhds hT))).exists
  change 1 < x at hx
  let y := max x (exp (2*a/b/T))
  have hxy : x ≤ y := le_max_left _ _
  have hy : 1 < y := hx.trans_le hxy
  have hyT : saturationTemperature a b y < T := by
    have h : 2*a/b/T ≤ log y := (le_log_iff_exp_le (zero_lt_one.trans hy)).mpr (le_max_right _ _)
    have hi := (div_le_iff₀ ht).mp h
    apply lt_of_mul_lt_mul_right _ (log_pos hy).le
    linarith [(sat_bounds ha hb hy).2.2.2]
  have hc : ContinuousOn (saturationTemperature a b) (Icc x y) := by
    intro r hr
    have h := hx.trans_le hr.1
    have h₀ := zero_lt_one.trans h
    have hd := (ratio_pos h).2
    have hu : ContinuousAt (liquidFree b) r := by
      unfold liquidFree
      exact ContinuousAt.div (by fun_prop (disch := positivity))
        (by fun_prop (disch := positivity)) (by positivity)
    have hu₀ := liquidFree_pos hb h
    apply ContinuousAt.continuousWithinAt
    unfold saturationTemperature
    fun_prop (disch := positivity)
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc' hxy hc (show T ∈ _ from ⟨hyT.le, le_of_lt hTx⟩)
  rw [← he]
  exact (sat_bounds ha hb (hx.trans_le hr.1)).1


private theorem potential_mvt {x y : ℝ} (hb : 0 < b) (hx : b < x) (hxy : x < y)
    (T p a : ℝ) :
    ∃ w ∈ Ioo x y, p - pressure a b T w =
      (potential a b T p y - potential a b T p x)/(y-x) := by
  obtain ⟨w, hw, he⟩ := exists_hasDerivAt_eq_slope (fun v => -potential a b T p v)
    (fun v => pressure a b T v - p) hxy
    (fun v h => (potential_deriv a T p hb (hx.trans_le h.1)).continuousAt.continuousWithinAt)
    (fun v h => potential_deriv a T p hb (hx.trans h.1))
  exact ⟨w, hw, by rw [← neg_sub, he, ← neg_div]; ring⟩

/-- The coexisting liquid and vapour volumes are the only global minima
of the homogeneous isothermal potential at saturation pressure. Phase
mixtures use the convex envelope and can also attain the minimum. -/
theorem Coexist.minimum (h : Coexist a b T p l g) (ha : 0 < a) (hb : 0 < b)
    (hv : b < v) (hvl : v ≠ l) (hvg : v ≠ g) :
    potential a b T p l < potential a b T p v ∧
    potential a b T p g < potential a b T p v := by
  obtain ⟨hl,hg,hpl,hpg,_,_,harea⟩ := h
  have hμ := (maxwell_iff a T p hb hl hg).mp harea
  obtain ⟨hp,_,_,_,_,_,_,m,⟨hm,hm'⟩,hpm,_⟩ := maxwell_stability ha hb hl hg hpl hpg hμ
  obtain ⟨hs,hA,hab⟩ := vieta hb hl hm hm' hpl hpm hpg
  have fact : ∀ w, b < w → (p - pressure a b T w) * ((w-b)*w^2) =
      p*(w-l)*(w-m)*(w-g) := by
    intro w hw
    have hw₀ := hb.trans hw
    have hw₁ := sub_pos.mpr hw
    calc
      _ = p*w^3-(T+p*b)*w^2+a*w-a*b := by unfold pressure; field_simp; ring
      _ = _ := by rw [hs, ← hab, hA]; ring
  rw [← hμ, and_self]
  rcases lt_or_gt_of_ne hvl with h | h
  · obtain ⟨w, ⟨hw,hw'⟩, he⟩ := potential_mvt hb hv h T p a
    have hw₁ := sub_pos.mpr (hv.trans hw)
    have hw₂ := hb.trans (hv.trans hw)
    have hn : p - pressure a b T w < 0 := by
      apply neg_of_mul_neg_left _ (show 0 ≤ (w-b)*w^2 by positivity)
      rw [fact w (hv.trans hw)]
      exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg hp (sub_neg.mpr hw')) (sub_neg.mpr (hw'.trans hm)))
        (sub_neg.mpr (hw'.trans hg))
    rw [he, div_lt_iff₀ (sub_pos.mpr h)] at hn
    linarith
  by_cases hvm : v ≤ m
  · obtain ⟨w, ⟨hw,hw'⟩, he⟩ := potential_mvt hb hl h T p a
    have hw₁ := sub_pos.mpr (hl.trans hw)
    have hw₂ := hb.trans (hl.trans hw)
    have hpos : 0 < p - pressure a b T w := by
      apply pos_of_mul_pos_left _ (show 0 ≤ (w-b)*w^2 by positivity)
      rw [fact w (hl.trans hw)]
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
        (mul_pos hp (sub_pos.mpr hw)) (sub_neg.mpr (hw'.trans_le hvm)))
        (sub_neg.mpr ((hw'.trans_le hvm).trans hm'))
    rw [he, lt_div_iff₀ (sub_pos.mpr h)] at hpos
    linarith
  rw [hμ]
  rcases lt_or_gt_of_ne hvg with h' | h'
  · obtain ⟨w, ⟨hw,hw'⟩, he⟩ := potential_mvt hb hv h' T p a
    have hw₁ := sub_pos.mpr (hv.trans hw)
    have hw₂ := hb.trans (hv.trans hw)
    have hn : p - pressure a b T w < 0 := by
      apply neg_of_mul_neg_left _ (show 0 ≤ (w-b)*w^2 by positivity)
      rw [fact w (hv.trans hw)]
      exact mul_neg_of_pos_of_neg (mul_pos (mul_pos hp (sub_pos.mpr (h.trans hw)))
        (sub_pos.mpr ((lt_of_not_ge hvm).trans hw))) (sub_neg.mpr hw')
    rw [he, div_lt_iff₀ (sub_pos.mpr h')] at hn
    linarith
  · obtain ⟨w, ⟨hw,hw'⟩, he⟩ := potential_mvt hb (hl.trans hg) h' T p a
    have hw₁ := sub_pos.mpr ((hl.trans hg).trans hw)
    have hw₂ := hb.trans ((hl.trans hg).trans hw)
    have hpos : 0 < p - pressure a b T w := by
      apply pos_of_mul_pos_left _ (show 0 ≤ (w-b)*w^2 by positivity)
      rw [fact w ((hl.trans hg).trans hw)]
      exact mul_pos (mul_pos (mul_pos hp (sub_pos.mpr (hg.trans hw)))
        (sub_pos.mpr (hm'.trans hw))) (sub_pos.mpr hw)
    rw [he, lt_div_iff₀ (sub_pos.mpr h')] at hpos
    linarith

private theorem span (ha : 0 < a) (hb : 0 < b) (h : Coexist a b T p l g) :
    l < 3*b ∧ 3*b < g := by
  obtain ⟨hl,hg,hpl,hpg,_,_,harea⟩ := h
  obtain ⟨_,_,_,_,hlo,hhi,_⟩ := maxwell_stability ha hb hl hg hpl hpg
    ((maxwell_iff a T p hb hl hg).mp harea)
  exact ⟨hlo,hhi⟩

private theorem pressure_le {q u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : Coexist a b T p l g) (k : Coexist a b T q u v) : p ≤ q := by
  by_contra! hqp
  have hul := (span ha hb k).1.trans (span ha hb h).2
  have hul' : u ≠ l := by
    intro h'
    exact hqp.ne (k.2.2.1.symm.trans (h' ▸ h.2.2.1))
  have hvg : g ≠ v := by
    intro h'
    exact hqp.ne (k.2.2.2.1.symm.trans (h' ▸ h.2.2.2.1))
  have h₁ := (h.minimum ha hb k.1 hul' hul.ne).2
  have h₂ := (k.minimum ha hb (h.1.trans h.2.1) hul.ne' hvg).1
  unfold potential at h₁ h₂
  linarith [mul_pos (sub_pos.mpr hqp) (sub_pos.mpr hul)]

/-- At fixed material constants and temperature the saturation pressure
and both coexisting volumes are unique. -/
theorem coexistence_unique {q u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : Coexist a b T p l g) (k : Coexist a b T q u v) :
    p = q ∧ l = u ∧ g = v := by
  have he := le_antisymm (pressure_le ha hb h k) (pressure_le ha hb k h)
  subst q
  have hlv := (span ha hb h).1.trans (span ha hb k).2
  have hug := (span ha hb k).1.trans (span ha hb h).2
  refine ⟨rfl, ?_, ?_⟩
  · by_contra hne
    exact ((h.minimum ha hb k.1 (Ne.symm hne) hug.ne).1).not_ge
      (k.minimum ha hb h.1 hne hlv.ne).1.le
  · by_contra hne
    exact ((h.minimum ha hb (k.1.trans k.2.1) hlv.ne' (Ne.symm hne)).2).not_ge
      (k.minimum ha hb (h.1.trans h.2.1) hug.ne' hne).2.le

end PhyslibStatisticalMechanics.VanDerWaals
