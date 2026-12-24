/-
Copyright (c) 2026 InteractingSLE contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InteractingSLE.Spec.Supplement.S7ArcUnion
import InteractingSLE.Frozen.Spec.unboundedPart
import QuantumZipper.Common.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Supplement §7.2: the elementary filling fact

Packet PROVE-SUPP7 (specification supplement §7.2, `source/spec/p481-528.md`, "Elementary filling fact", p. 490).

**Elementary filling fact.** Suppose two injective compact arcs in the closed upper half-plane have distinct real seeds
`x₂ < x₁` and meet only at their common final point. Their union is a simple arc `J` from `x₂` to `x₁` (contacts
with the real line in its interior allowed). Join its endpoints by a simple arc strictly in the lower half-plane; the
union is a Jordan curve. For any `x ∈ (x₂, x₁) \ J`, a sufficiently small upper half-disc at `x` lies in its bounded
Jordan domain: first just below the real line, since the joining arc is below and `J` is above, and then across a
small disc disjoint from `J`. Consequently that half-disc is separated from infinity in the upper half-plane by `J`,
and `x` is not a boundary point of the joint unbounded component. The proof also covers a real common endpoint and a
singleton one of the two arcs (the single-arc form `filling_arc`).

In Lean the joining arc is the lower semicircle `lowerArc x₂ x₁` on the diameter `[x₂, x₁]`; the Jordan curve
theorem is `InteractingSLE.jordan_curve_components` (PROVE-GEO-JORDAN) and the arc-union lemma is
`Supp7.ArcUnion.jordanCurve_union_of_arcs` (copied from the DLA workspace). "Below the real line" is made precise as
follows: the open lower half-disc lies in one complementary component; if it were the unbounded one, the bottom point of
the semicircle, a point of the frontier of the bounded component, could not be approached from the bounded component
(points near it are in the lower half-disc, on the semicircle, or joined to infinity by a downward ray).

* `exists_jordanDomain_of_arc` : the bounded Jordan domain of `J ∪ lowerArc` contains the lower half-disc, and its
  upper points are filled by `J` (also the closing step of G14 and G15);
* `filling_arc` : the filling fact for a simple arc `J = range c` from `x₂` to `x₁`;
* `notMem_closure_unboundedPart_of_arc` : `x` is not in the closure of the unbounded part of `ℍ \ J`;
* `filling_two_arcs`, `notMem_closure_unboundedPart_of_two_arcs` : the source's two-arc form.
-/

set_option autoImplicit false

noncomputable section

open Set Function Metric Complex Bornology
open QuantumZipper (H)
open scoped unitInterval

namespace InteractingSLE

namespace Supp7

/-! ### The lower semicircle -/

/-- The lower semicircle on the diameter `[x₂, x₁]`: `t ↦ m − R cos(πt) − i R sin(πt)`, `m = (x₁ + x₂)/2`,
`R = (x₁ − x₂)/2`. -/
def lowerArcFun (x₂ x₁ t : ℝ) : ℂ :=
  (((x₁ + x₂) / 2 - (x₁ - x₂) / 2 * Real.cos (Real.pi * t) : ℝ) : ℂ) -
    (((x₁ - x₂) / 2 * Real.sin (Real.pi * t) : ℝ) : ℂ) * Complex.I

@[simp] theorem lowerArcFun_re (x₂ x₁ t : ℝ) :
    (lowerArcFun x₂ x₁ t).re = (x₁ + x₂) / 2 - (x₁ - x₂) / 2 * Real.cos (Real.pi * t) := by
  simp only [lowerArcFun, sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]
  ring

@[simp] theorem lowerArcFun_im (x₂ x₁ t : ℝ) :
    (lowerArcFun x₂ x₁ t).im = -((x₁ - x₂) / 2 * Real.sin (Real.pi * t)) := by
  simp only [lowerArcFun, sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  ring

/-- The lower semicircle as a path from `x₂` to `x₁`. -/
def lowerArc (x₂ x₁ : ℝ) : Path (x₂ : ℂ) (x₁ : ℂ) where
  toFun t := lowerArcFun x₂ x₁ t
  continuous_toFun := by unfold lowerArcFun; fun_prop
  source' := by apply Complex.ext <;> simp; ring
  target' := by apply Complex.ext <;> simp; ring

theorem lowerArc_apply (x₂ x₁ : ℝ) (t : I) : lowerArc x₂ x₁ t = lowerArcFun x₂ x₁ t := rfl

theorem lowerArc_im_nonpos {x₂ x₁ : ℝ} (h21 : x₂ < x₁) (t : I) : (lowerArc x₂ x₁ t).im ≤ 0 := by
  rw [lowerArc_apply, lowerArcFun_im, neg_nonpos]
  refine mul_nonneg (by linarith) (Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le t.2.1) ?_)
  calc Real.pi * t ≤ Real.pi * 1 := mul_le_mul_of_nonneg_left t.2.2 Real.pi_pos.le
    _ = Real.pi := mul_one _

/-- The semicircle meets the real line only at its endpoints. -/
theorem lowerArc_im_eq_zero {x₂ x₁ : ℝ} (h21 : x₂ < x₁) {t : I} (h : (lowerArc x₂ x₁ t).im = 0) :
    t = 0 ∨ t = 1 := by
  by_contra hne
  push Not at hne
  have h0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h' => hne.1 (Subtype.ext h'.symm)
  have h1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h' => hne.2 (Subtype.ext h')
  have hs : 0 < Real.sin (Real.pi * t) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0) (by nlinarith [Real.pi_pos])
  rw [lowerArc_apply, lowerArcFun_im] at h
  have : 0 < (x₁ - x₂) / 2 * Real.sin (Real.pi * t) := mul_pos (by linarith) hs
  linarith

theorem lowerArc_injective {x₂ x₁ : ℝ} (h21 : x₂ < x₁) : Injective (lowerArc x₂ x₁) := by
  intro s t hst
  have hre := congrArg Complex.re hst
  simp only [lowerArc_apply, lowerArcFun_re] at hre
  have hc : Real.cos (Real.pi * s) = Real.cos (Real.pi * t) := by
    have hR : (x₁ - x₂) / 2 ≠ 0 := by linarith
    have := mul_left_cancel₀ hR (by linarith : (x₁ - x₂) / 2 * Real.cos (Real.pi * s) =
      (x₁ - x₂) / 2 * Real.cos (Real.pi * t))
    exact this
  have hmem : ∀ u : I, Real.pi * u ∈ Icc 0 Real.pi := fun u =>
    ⟨mul_nonneg Real.pi_pos.le u.2.1, by nlinarith [Real.pi_pos, u.2.2]⟩
  have := Real.injOn_cos (hmem s) (hmem t) hc
  exact Subtype.ext (mul_left_cancel₀ Real.pi_pos.ne' this)

/-- Every point of the semicircle is at distance `R` from the center `m`. -/
theorem dist_lowerArc_center (x₂ x₁ : ℝ) (t : I) :
    dist (lowerArc x₂ x₁ t) (((x₁ + x₂) / 2 : ℝ) : ℂ) = |(x₁ - x₂) / 2| := by
  rw [dist_eq_re_im, lowerArc_apply, lowerArcFun_re, lowerArcFun_im, ofReal_re, ofReal_im]
  have h := Real.sin_sq_add_cos_sq (Real.pi * t)
  rw [show ((x₁ + x₂) / 2 - (x₁ - x₂) / 2 * Real.cos (Real.pi * t) - (x₁ + x₂) / 2) ^ 2 +
      (-((x₁ - x₂) / 2 * Real.sin (Real.pi * t)) - 0) ^ 2 = ((x₁ - x₂) / 2) ^ 2 by
    linear_combination ((x₁ - x₂) / 2) ^ 2 * h]
  exact Real.sqrt_sq_eq_abs _

/-- Every point of the closed lower half-plane at distance `R` from `m` is on the semicircle. -/
theorem mem_range_lowerArc {x₂ x₁ : ℝ} (h21 : x₂ < x₁) {u : ℂ} (hu : u.im ≤ 0)
    (hd : dist u (((x₁ + x₂) / 2 : ℝ) : ℂ) = (x₁ - x₂) / 2) : u ∈ range (lowerArc x₂ x₁) := by
  set m := (x₁ + x₂) / 2 with hm
  set R := (x₁ - x₂) / 2 with hRdef
  have hR : 0 < R := by rw [hRdef]; linarith
  have hsq : (u.re - m) ^ 2 + u.im ^ 2 = R ^ 2 := by
    rw [dist_eq_re_im, ofReal_re, ofReal_im, sub_zero] at hd
    have := Real.sq_sqrt (add_nonneg (sq_nonneg (u.re - m)) (sq_nonneg u.im))
    rw [hd] at this; linarith
  have hre : u.re ∈ Icc ((lowerArc x₂ x₁ 0).re) ((lowerArc x₂ x₁ 1).re) := by
    rw [Path.source, Path.target, ofReal_re, ofReal_re]
    have : (u.re - m) ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg u.im]
    have habs : |u.re - m| ≤ R := abs_le_of_sq_le_sq' this hR.le |> fun h => abs_le.2 h
    constructor <;> [linarith [(abs_le.1 habs).1, hm, hRdef]; linarith [(abs_le.1 habs).2, hm, hRdef]]
  obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 (continuous_re.comp (lowerArc x₂ x₁).continuous) hre
  refine ⟨t, Complex.ext ht ?_⟩
  have hsqt : ((lowerArc x₂ x₁ t).re - m) ^ 2 + (lowerArc x₂ x₁ t).im ^ 2 = R ^ 2 := by
    have hd' := dist_lowerArc_center x₂ x₁ t
    rw [abs_of_pos hR, dist_eq_re_im, ofReal_re, ofReal_im, sub_zero] at hd'
    have := Real.sq_sqrt (add_nonneg (sq_nonneg ((lowerArc x₂ x₁ t).re - m))
      (sq_nonneg (lowerArc x₂ x₁ t).im))
    rw [hd'] at this; linarith
  simp only [Function.comp_apply] at ht
  rw [ht] at hsqt
  have h2 : (lowerArc x₂ x₁ t).im ^ 2 = u.im ^ 2 := by linarith
  have h3 := lowerArc_im_nonpos h21 t
  nlinarith [sq_nonneg ((lowerArc x₂ x₁ t).im - u.im), sq_nonneg ((lowerArc x₂ x₁ t).im + u.im)]

/-! ### The filling fact for one arc -/

theorem dist_ofReal_ofReal (x y : ℝ) : dist (x : ℂ) (y : ℂ) = |x - y| := by
  rw [Complex.dist_eq, ← ofReal_sub, norm_real, Real.norm_eq_abs]

/-- A downward vertical ray from a point of the open lower half-plane outside the closed disc `B̄(m, R)` stays in
the open lower half-plane and outside that disc. -/
theorem dist_sub_mul_I_ge {u : ℂ} {m : ℝ} (hu : u.im < 0) {s : ℝ} (hs : 0 ≤ s) :
    dist u (m : ℂ) ≤ dist (u - (s : ℂ) * Complex.I) (m : ℂ) := by
  rw [dist_eq_re_im, dist_eq_re_im]
  apply Real.sqrt_le_sqrt
  simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  nlinarith

/-- **The bounded Jordan domain of an arc closed below** (supplement §7.2, the elementary filling fact; also the
closing step of Lemmas G14 and G15: "close the prefix by a simple lower-half-plane arc; the upper part of its
bounded Jordan side is separated from infinity"). Let `J = range c` be a simple arc in the closed upper half-plane from
`x₂` to `x₁` (`x₂ < x₁`), closed by the lower semicircle `lowerArc x₂ x₁`. The bounded complementary component `U`
of this Jordan curve has frontier the curve, contains the open lower half-disc on `[x₂, x₁]`, and every point of
`ℍ ∩ U` has a bounded connected component in `ℍ \ J` (it lies in the filled hull of `J`). -/
theorem exists_jordanDomain_of_arc {x₂ x₁ : ℝ} (h21 : x₂ < x₁) (c : Path (x₂ : ℂ) (x₁ : ℂ))
    (hinj : Injective c) (him : ∀ t, 0 ≤ (c t).im) :
    ∃ y : ℂ, IsBounded (connectedComponentIn (range c ∪ range (lowerArc x₂ x₁))ᶜ y) ∧
      frontier (connectedComponentIn (range c ∪ range (lowerArc x₂ x₁))ᶜ y) =
        range c ∪ range (lowerArc x₂ x₁) ∧
      {z : ℂ | z.im < 0} ∩ ball (((x₁ + x₂) / 2 : ℝ) : ℂ) ((x₁ - x₂) / 2) ⊆
        connectedComponentIn (range c ∪ range (lowerArc x₂ x₁))ᶜ y ∧
      ∀ z ∈ H ∩ connectedComponentIn (range c ∪ range (lowerArc x₂ x₁))ᶜ y,
        IsBounded (connectedComponentIn (H \ range c) z) := by
  set b := lowerArc x₂ x₁ with hbdef
  set m : ℝ := (x₁ + x₂) / 2 with hm
  set R : ℝ := (x₁ - x₂) / 2 with hR
  have hRpos : 0 < R := by rw [hR]; linarith
  have hbd : ∀ t, dist (b t) (m : ℂ) = R := fun t => by
    rw [hbdef, hm, dist_lowerArc_center, abs_of_pos (by linarith)]
  -- the two arcs meet only at their endpoints
  have hAB : range c ∩ range b = {c 0, c 1} := by
    apply Subset.antisymm
    · rintro z ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
      have h1 := him s
      have h2 := lowerArc_im_nonpos h21 t
      have h0 : (b t).im = 0 := by rw [ht] at h2 ⊢; linarith
      rcases lowerArc_im_eq_zero h21 h0 with rfl | rfl
      · left; rw [← ht, Path.source, Path.source]
      · right; rw [← ht, Path.target, Path.target]; exact mem_singleton _
    · rintro z (rfl | rfl)
      · exact ⟨mem_range_self _, 0, by rw [Path.source, Path.source]⟩
      · exact ⟨mem_range_self _, 1, by rw [Path.target, Path.target]⟩
  have hK : LQGMetric.JordanMap.IsJordanCurve (range c ∪ range b) :=
    ArcUnion.jordanCurve_union_of_arcs c.continuous hinj b.continuous (lowerArc_injective h21)
      (by rw [Path.source, Path.source]) (by rw [Path.target, Path.target]) hAB
  set K := range c ∪ range b with hKdef
  obtain ⟨y₁, -, y₀, -, hbdd, -, hdisj, hunion, hfr₁, -⟩ := jordan_curve_components hK
  set U := connectedComponentIn Kᶜ y₁ with hU
  set V := connectedComponentIn Kᶜ y₀ with hV
  have hcomp : ∀ z ∈ Kᶜ, z ∈ U ∨ z ∈ V := fun z hz => by rw [hunion] at hz; exact hz
  -- the open lower half-disc
  set D := {z : ℂ | z.im < 0} ∩ ball (m : ℂ) R with hD
  have hDconn : IsPreconnected D :=
    ((convex_halfSpace_im_lt 0).inter (convex_ball _ _)).isPreconnected
  have hDK : D ⊆ Kᶜ := by
    rintro z ⟨hz1, hz2⟩ (⟨s, rfl⟩ | ⟨t, rfl⟩)
    · exact absurd (him s) (not_le.2 hz1)
    · rw [mem_ball, hbd t] at hz2; exact lt_irrefl _ hz2
  set z₀ : ℂ := (m : ℂ) - ((R / 2 : ℝ) : ℂ) * Complex.I with hz₀
  have hz₀D : z₀ ∈ D := by
    refine ⟨?_, ?_⟩
    · simp only [hz₀, mem_ofPred_eq, sub_im, ofReal_im, mul_im, ofReal_re, I_re, I_im]
      linarith
    · rw [mem_ball, hz₀, dist_eq_re_im]
      simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
      rw [show (m - (R / 2 * 0 - 0 * 1) - m) ^ 2 + (0 - (R / 2 * 1 + 0 * 0) - 0) ^ 2 = (R / 2) ^ 2 by ring,
        Real.sqrt_sq (by linarith)]
      linarith
  -- the lower half-disc lies in the bounded component
  have hDU : D ⊆ U := by
    have hDcc : D ⊆ connectedComponentIn Kᶜ z₀ := hDconn.subset_connectedComponentIn hz₀D hDK
    rcases hcomp z₀ (hDK hz₀D) with h | h
    · rwa [← connectedComponentIn_eq h] at hDcc
    · exfalso
      rw [← connectedComponentIn_eq h] at hDcc
      set p : ℂ := (m : ℂ) - (R : ℂ) * Complex.I with hp
      have hpim : p.im = -R := by simp [hp]
      have hpK : p ∈ K := by
        refine Or.inr (mem_range_lowerArc h21 (by rw [hpim]; linarith) ?_)
        rw [← hm, ← hR, hp, dist_eq_re_im]
        simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
        rw [show (m - (R * 0 - 0 * 1) - m) ^ 2 + (0 - (R * 1 + 0 * 0) - 0) ^ 2 = R ^ 2 by ring,
          Real.sqrt_sq hRpos.le]
      have hpcl : p ∈ closure U := by
        rw [← hfr₁] at hpK; exact frontier_subset_closure hpK
      obtain ⟨u, huU, hpu⟩ := Metric.mem_closure_iff.1 hpcl (R / 2) (half_pos hRpos)
      have huK : u ∈ Kᶜ := connectedComponentIn_subset _ _ huU
      have huim : u.im < -(R / 2) := by
        have h1 : |p.im - u.im| ≤ dist p u := by
          rw [dist_eq_re_im]
          exact Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
        rw [hpim] at h1
        linarith [(abs_le.1 h1).1, (abs_le.1 h1).2]
      rcases lt_trichotomy (dist u (m : ℂ)) R with hlt | heq | hgt
      · exact Set.disjoint_left.1 hdisj huU (hDcc ⟨show u.im < 0 by linarith, hlt⟩)
      · exact huK (Or.inr (mem_range_lowerArc h21 (by linarith) (by rw [← hm, ← hR]; exact heq)))
      · -- the downward ray from `u` joins it to infinity in the complement
        set ray := (fun s : ℝ => u - (s : ℂ) * Complex.I) '' Ici 0 with hray
        have hrayc : IsPreconnected ray :=
          isPreconnected_Ici.image _ (by fun_prop : Continuous fun s : ℝ => u - (s : ℂ) * Complex.I).continuousOn
        have hrayK : ray ⊆ Kᶜ := by
          rintro _ ⟨s, hs, rfl⟩ (⟨t, ht⟩ | ⟨t, ht⟩)
          · have h1 := him t
            rw [ht] at h1
            simp only [sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im] at h1
            rw [mem_Ici] at hs
            linarith
          · have h1 := hbd t
            rw [ht] at h1
            have h2 := dist_sub_mul_I_ge (m := m) (show u.im < 0 by linarith) (mem_Ici.1 hs)
            linarith
        have hu0 : u ∈ ray := ⟨0, mem_Ici.2 le_rfl, by simp⟩
        have hsub : ray ⊆ U := by
          have := hrayc.subset_connectedComponentIn hu0 hrayK
          rwa [← connectedComponentIn_eq huU] at this
        obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hbdd.subset hsub)
        have hmem : u - ((max C 0 + 1 : ℝ) : ℂ) * Complex.I ∈ ray := ⟨max C 0 + 1, by
          rw [mem_Ici]; positivity, rfl⟩
        have h1 := hC _ hmem
        have h2 := abs_im_le_norm (u - ((max C 0 + 1 : ℝ) : ℂ) * Complex.I)
        simp only [sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im] at h2
        rw [abs_of_neg (by nlinarith [le_max_right C 0])] at h2
        linarith [le_max_left C 0]
  refine ⟨y₁, hbdd, hfr₁, hDU, fun z hz => ?_⟩
  have hsub : H \ range c ⊆ Kᶜ := by
    rintro w ⟨hwH, hwc⟩ (hw | ⟨t, rfl⟩)
    · exact hwc hw
    · exact absurd (lowerArc_im_nonpos h21 t) (not_le.2 hwH)
  refine hbdd.subset ((connectedComponentIn_mono z hsub).trans ?_)
  rw [hU, connectedComponentIn_eq hz.2]

/-- **The elementary filling fact** (supplement §7.2, p. 490), for a simple arc `J = range c` in the closed upper
half-plane from `x₂` to `x₁` (`x₂ < x₁`; contacts with the real line allowed): for every `x ∈ (x₂, x₁) \ J` there
is `r > 0` such that every point of `ℍ` within distance `r` of `x` has a bounded connected component in `ℍ \ J`,
i.e. a small upper half-disc at `x` is separated from infinity in `ℍ` by `J`. -/
theorem filling_arc {x₂ x₁ : ℝ} (h21 : x₂ < x₁) (c : Path (x₂ : ℂ) (x₁ : ℂ)) (hinj : Injective c)
    (him : ∀ t, 0 ≤ (c t).im) {x : ℝ} (hx : x ∈ Ioo x₂ x₁) (hxc : (x : ℂ) ∉ range c) :
    ∃ r > 0, ∀ z ∈ H, dist z x < r → IsBounded (connectedComponentIn (H \ range c) z) := by
  obtain ⟨y₁, hbdd, -, hDU, hfill⟩ := exists_jordanDomain_of_arc h21 c hinj him
  set b := lowerArc x₂ x₁ with hbdef
  set m : ℝ := (x₁ + x₂) / 2 with hm
  set R : ℝ := (x₁ - x₂) / 2 with hR
  have hRpos : 0 < R := by rw [hR]; linarith
  have hbd : ∀ t, dist (b t) (m : ℂ) = R := fun t => by
    rw [hbdef, hm, dist_lowerArc_center, abs_of_pos (by linarith)]
  set K := range c ∪ range b with hKdef
  set U := connectedComponentIn Kᶜ y₁ with hU
  set D := {z : ℂ | z.im < 0} ∩ ball (m : ℂ) R with hD
  -- a small disc at `x` disjoint from `K`
  have hxm : |x - m| < R := by
    rw [abs_lt, hm, hR]; constructor <;> linarith [hx.1, hx.2]
  have hcl : IsClosed (range c) := (isCompact_range c.continuous).isClosed
  have hinf : 0 < infDist (x : ℂ) (range c) :=
    (hcl.notMem_iff_infDist_pos ⟨_, mem_range_self 0⟩).1 hxc
  set r := min (R - |x - m|) (infDist (x : ℂ) (range c)) with hr
  have hrpos : 0 < r := lt_min (by linarith) hinf
  have hballK : ball (x : ℂ) r ⊆ Kᶜ := by
    intro z hz hzK
    rw [mem_ball] at hz
    rcases hzK with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have h1 : infDist (x : ℂ) (range c) ≤ dist (x : ℂ) (c t) := infDist_le_dist_of_mem (mem_range_self t)
      rw [dist_comm] at hz
      linarith [min_le_right (R - |x - m|) (infDist (x : ℂ) (range c))]
    · have h1 := hbd t
      have h2 := dist_triangle (b t) (x : ℂ) (m : ℂ)
      rw [dist_ofReal_ofReal] at h2
      linarith [min_le_left (R - |x - m|) (infDist (x : ℂ) (range c))]
  set z₁ : ℂ := (x : ℂ) - ((r / 2 : ℝ) : ℂ) * Complex.I with hz₁
  have hz₁x : dist z₁ (x : ℂ) = r / 2 := by
    rw [hz₁, dist_eq_re_im]
    simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    rw [show (x - (r / 2 * 0 - 0 * 1) - x) ^ 2 + (0 - (r / 2 * 1 + 0 * 0) - 0) ^ 2 = (r / 2) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
  have hz₁ball : z₁ ∈ ball (x : ℂ) r := by rw [mem_ball, hz₁x]; linarith
  have hz₁D : z₁ ∈ D := by
    refine ⟨?_, ?_⟩
    · simp only [hz₁, mem_ofPred_eq, sub_im, ofReal_im, mul_im, ofReal_re, I_re, I_im]
      linarith
    · rw [mem_ball]
      have h2 := dist_triangle z₁ (x : ℂ) (m : ℂ)
      rw [dist_ofReal_ofReal, hz₁x] at h2
      linarith [min_le_left (R - |x - m|) (infDist (x : ℂ) (range c))]
  have hballU : ball (x : ℂ) r ⊆ U := by
    have := (convex_ball (x : ℂ) r).isPreconnected.subset_connectedComponentIn hz₁ball hballK
    rwa [← connectedComponentIn_eq (hDU hz₁D)] at this
  exact ⟨r, hrpos, fun z hzH hzx => hfill z ⟨hzH, hballU (mem_ball.2 hzx)⟩⟩

/-- **The elementary filling fact**, consequence: an original real point strictly between the two seeds and off
the arc is not a boundary point of the joint unbounded component (it is not in the closure of the unbounded part
of `ℍ \ J`; `unboundedPart` is the frozen W0 notion). -/
theorem notMem_closure_unboundedPart_of_arc {x₂ x₁ : ℝ} (h21 : x₂ < x₁) (c : Path (x₂ : ℂ) (x₁ : ℂ))
    (hinj : Injective c) (him : ∀ t, 0 ≤ (c t).im) {x : ℝ} (hx : x ∈ Ioo x₂ x₁) (hxc : (x : ℂ) ∉ range c) :
    (x : ℂ) ∉ closure (unboundedPart (H \ range c)) := by
  obtain ⟨r, hr, hb⟩ := filling_arc h21 c hinj him hx hxc
  intro hcl
  obtain ⟨w, ⟨hwU, hwub⟩, hxw⟩ := Metric.mem_closure_iff.1 hcl r hr
  rw [dist_comm] at hxw
  exact hwub (hb w hwU.1 hxw)

/-! ### The source's two-arc form -/

/-- Two injective arcs from the seeds `x₁` (`a`) and `x₂` (`b`) meeting only at their common final point `q` form
one simple arc `b ⋆ a⁻¹` from `x₂` to `x₁`. -/
theorem injective_trans_symm {x₂ x₁ : ℝ} {q : ℂ} (a : Path (x₁ : ℂ) q) (b : Path (x₂ : ℂ) q)
    (ha : Injective a) (hb : Injective b) (hab : range a ∩ range b = {q}) :
    Injective (b.trans a.symm) := by
  have has : Injective a.symm := fun s t h => by
    simp only [Path.symm_apply] at h
    exact unitInterval.symm_involutive.injective (ha h)
  refine ArcUnion.path_trans_injective hb has fun s t h => ?_
  rw [Path.symm_apply] at h
  have hq : b s ∈ range a ∩ range b := ⟨h ▸ mem_range_self _, mem_range_self _⟩
  rw [hab, mem_singleton_iff] at hq
  refine ⟨hb (hq.trans b.target.symm), ?_⟩
  have h1 : a (unitInterval.symm t) = a 1 := (h.symm.trans hq).trans a.target.symm
  exact unitInterval.symm_eq_one.1 (ha h1)

/-- **The elementary filling fact** (supplement §7.2, p. 490), the source's form: two injective compact arcs `a`, `b`
in the closed upper half-plane from the real seeds `x₁ > x₂` meeting only at their common final point `q` (which may
be real). For `x ∈ (x₂, x₁)` off both arcs, a small upper half-disc at `x` is separated from infinity in `ℍ` by
`J = a ∪ b`. -/
theorem filling_two_arcs {x₂ x₁ : ℝ} (h21 : x₂ < x₁) {q : ℂ} (a : Path (x₁ : ℂ) q) (b : Path (x₂ : ℂ) q)
    (ha : Injective a) (hb : Injective b) (haim : ∀ t, 0 ≤ (a t).im) (hbim : ∀ t, 0 ≤ (b t).im)
    (hab : range a ∩ range b = {q}) {x : ℝ} (hx : x ∈ Ioo x₂ x₁) (hxJ : (x : ℂ) ∉ range a ∪ range b) :
    ∃ r > 0, ∀ z ∈ H, dist z x < r →
      IsBounded (connectedComponentIn (H \ (range a ∪ range b)) z) := by
  have hrange : range (b.trans a.symm) = range a ∪ range b := by
    rw [Path.trans_range, Path.symm_range, union_comm]
  have him : ∀ t, 0 ≤ ((b.trans a.symm) t).im := fun t => by
    have : (b.trans a.symm) t ∈ range a ∪ range b := hrange ▸ mem_range_self t
    rcases this with ⟨u, hu⟩ | ⟨u, hu⟩
    · rw [← hu]; exact haim u
    · rw [← hu]; exact hbim u
  rw [← hrange] at hxJ ⊢
  exact filling_arc h21 _ (injective_trans_symm a b ha hb hab) him hx hxJ

/-- **The elementary filling fact**, the source's conclusion: an original real point strictly between the two seeds
and off both arcs is not a boundary point of the joint unbounded component of `ℍ \ (a ∪ b)`. -/
theorem notMem_closure_unboundedPart_of_two_arcs {x₂ x₁ : ℝ} (h21 : x₂ < x₁) {q : ℂ} (a : Path (x₁ : ℂ) q)
    (b : Path (x₂ : ℂ) q) (ha : Injective a) (hb : Injective b) (haim : ∀ t, 0 ≤ (a t).im)
    (hbim : ∀ t, 0 ≤ (b t).im) (hab : range a ∩ range b = {q}) {x : ℝ} (hx : x ∈ Ioo x₂ x₁)
    (hxJ : (x : ℂ) ∉ range a ∪ range b) :
    (x : ℂ) ∉ closure (unboundedPart (H \ (range a ∪ range b))) := by
  obtain ⟨r, hr, hbd⟩ := filling_two_arcs h21 a b ha hb haim hbim hab hx hxJ
  intro hcl
  obtain ⟨w, ⟨hwU, hwub⟩, hxw⟩ := Metric.mem_closure_iff.1 hcl r hr
  rw [dist_comm] at hxw
  exact hwub (hbd w hwU.1 hxw)

end Supp7

end InteractingSLE
