import PositiveQMetric.S15.BridgedSpanObstruction
import PositiveQMetric.S15.Span

/-!
# Lemma 13.13 at radius one for length-capped parents, uniformly over canonical rules

`BridgedSpanObstruction` shows that IF-11's `I11UniformOccupationInput` (S18's `ParentOccupation`,
no length cap) forces the absence of singular points at middle contacts of parents. The paper's
own use of Lemma 13.13 in Lemma 13.29 is for a parent "of length at most `A_H s_r`"
(text line 4195), and the paper's interior bound is `T(B_r(x)) ≤ A L r^β` (line 3410).

This file proves the paper's statement in S18's vocabulary, for capped parents:
* `constrained_shell_contraction`, `constrained_nested_span_bound`: SV-15.12 for **constrained**
  geodesics (the paper: "the local proof of the occupation estimate applies to this constrained
  parent because every annulus used near these points lies inside K", line 4316). A successful
  all-arm shell whose connectors stay in `K` contracts first-to-last visit spans by
  `C/(1+C)`; bad shells only use monotonicity.
* `CappedParentOccupation`: `ParentOccupation` restricted to parents of length at most `Lcap`.
* `cappedParentOccupation_of_shells` (deterministic): if every middle point carries at least
  `n₀` successful shells among the first `N` nested scales `R₀ b^{-k}`, then capped parents have
  visit spans `≤ (C/(1+C))^{n₀} Lcap` on balls of radius `R₀ b^{-N}` about middle contacts.
* **`i11_cappedUniformOccupation`**: the radius-one quantile, uniformly over canonical `PreStrong`
  rules (`I11CappedUniformOccupationInput`), from XFER-1's bundle and one named input,
  `I11UniformShellDensityInput`: Lemma 12.9's all-arm successes, at density `θ` among `N` nested
  scales around every middle point, outside probability `q/8` for `N ≥ N₀(q)`, uniformly over
  canonical rules (Lemma 12.9 + Lemma 2.9; owners §12 and E-24/INDEP-1).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

open Assembly Interfaces

variable {d : ℕ}

/-! ### Constrained geodesics in time form -/

/-- Unit speed gives the length of every subinterval. -/
theorem len_eq_of_hasUnitSpeedOn {A : ExtMetric (Space d)} {P : ℝ → Space d} {a b : ℝ}
    (hunit : HasUnitSpeedOn (A.pt ∘ P) (Icc a b)) {u v : ℝ} (hu : a ≤ u) (huv : u ≤ v)
    (hv : v ≤ b) : A.len P u v = ENNReal.ofReal (v - u) := by
  have h := hunit ⟨hu, huv.trans hv⟩ ⟨hu.trans huv, hv⟩
  rw [NNReal.coe_one, one_mul] at h
  have hI : Icc a b ∩ Icc u v = Icc u v := Set.inter_eq_right.mpr (Icc_subset_Icc hu hv)
  rw [hI] at h
  exact h

/-- A path on `[0,L]` that is a constrained geodesic in time form: the elapsed time between
two of its points is at most the length of any curve in `K` joining them. -/
def ConstrainedTimeGeodesic (A : ExtMetric (Space d)) (K : Set (Space d)) (P : ℝ → Space d)
    (L : ℝ) : Prop :=
  ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ L → ∀ (γ : ℝ → Space d) (e f : ℝ), A.IsCurve γ e f →
    MapsTo γ (Icc e f) K → γ e = P u → γ f = P v → ENNReal.ofReal (v - u) ≤ A.len γ e f

/-- A visit span bounds the difference of any two visit times. -/
theorem sub_le_visitSpan {X : Type*} {P : ℝ → X} {L : ℝ} {K : Set X} {s t : ℝ}
    (hs : s ∈ visitTimes P L K) (ht : t ∈ visitTimes P L K) : t - s ≤ visitSpan P L K := by
  have hne : (visitTimes P L K).Nonempty := ⟨s, hs⟩
  have h1 := le_csSup (visitTimes_bddAbove P L K) ht
  have h2 := csInf_le (visitTimes_bddBelow P L K) hs
  simp only [visitSpan, ite_eq_left hne]
  linarith

/-- **SV-15.12, one shell, for a constrained geodesic.** If all crossing arms of the shell
`cbox x r ⊆ obox x R` are joined by connectors in `K` of length at most `C` times the arm
lengths, the first-to-last visit span contracts by `C/(1+C)`. -/
theorem constrained_shell_contraction {A : ExtMetric (Space d)} {K : Set (Space d)} {C : ℝ}
    (hC : 0 ≤ C) (x : Space d) {r R : ℝ} (hrR : r ≤ R)
    (hsuccess : AllArmAnnulus A (HigherDimLFPP.DGZ.cbox x r) (HigherDimLFPP.DGZ.obox x R)
      univ K C)
    {P : ℝ → Space d} {L : ℝ} (hP : A.IsCurve P 0 L) (hambient : ContinuousOn P (Icc 0 L))
    (hK : MapsTo P (Icc 0 L) K)
    (hspd : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ L → A.len P u v = ENNReal.ofReal (v - u))
    (hgeo : ConstrainedTimeGeodesic A K P L)
    (hstart : P 0 ∉ HigherDimLFPP.DGZ.obox x R) (hend : P L ∉ HigherDimLFPP.DGZ.obox x R) :
    visitSpan P L (HigherDimLFPP.DGZ.cbox x r) ≤
      C / (1 + C) * visitSpan P L (HigherDimLFPP.DGZ.cbox x R) := by
  classical
  have hnest := HigherDimLQGMetric.DGZ.cbox_mono (c := x) hrR
  by_cases hin : (visitTimes P L (HigherDimLFPP.DGZ.cbox x r)).Nonempty
  · have hout : (visitTimes P L (HigherDimLFPP.DGZ.cbox x R)).Nonempty :=
      hin.mono (fun _ ht => ⟨ht.1, hnest ht.2⟩)
    obtain ⟨a, b, ha, hb, hab, hspanOut, hlastOut⟩ := visitSpan_attained hambient
      (HigherDimLFPP.DGZ.isClosed_cbox x R) hout
    obtain ⟨s, t, hs, ht, hst, hspanIn, -⟩ := visitSpan_attained hambient
      (HigherDimLFPP.DGZ.isClosed_cbox x r) hin
    have has : a ≤ s := (hlastOut s ⟨hs.1, hnest hs.2⟩).1
    have htb : t ≤ b := (hlastOut t ⟨ht.1, hnest ht.2⟩).2
    have hclosure : closure (HigherDimLFPP.DGZ.obox x R) ⊆ HigherDimLFPP.DGZ.cbox x R :=
      closure_minimal (HigherDimLFPP.DGZ.obox_subset_cbox x R)
        (HigherDimLFPP.DGZ.isClosed_cbox x R)
    have hfirstlast : ∀ u ∈ Icc 0 L, P u ∈ closure (HigherDimLFPP.DGZ.obox x R) →
        a ≤ u ∧ u ≤ b := fun u hu hPu => hlastOut u ⟨hu, hclosure hPu⟩
    have havoid := HigherDimLQGMetric.s7b_first_last_avoid_open_closed hambient
      (HigherDimLFPP.DGZ.isOpen_obox x R) ⟨ha.1.1, hab, hb.1.2⟩ hstart hend hfirstlast
    have hPa : P a ∉ HigherDimLFPP.DGZ.obox x R := havoid.1 a ⟨ha.1.1, le_rfl⟩
    have hPb : P b ∉ HigherDimLFPP.DGZ.obox x R := havoid.2 b ⟨le_rfl, hb.1.2⟩
    let Q : ℝ → Space d := fun u => P (a + s - u)
    have hmaps : MapsTo (fun u => a + s - u) (Icc a s) (Icc 0 L) := by
      intro u hu
      constructor <;> linarith [ha.1.1, hs.1.2, hu.1, hu.2]
    have hQ : A.IsCurve Q a s := ⟨has, hP.2.comp (by fun_prop) hmaps⟩
    have hQa : ContinuousOn Q (Icc a s) := hambient.comp (by fun_prop) hmaps
    have hsub₂ : Icc t b ⊆ Icc 0 L := Icc_subset_Icc ht.1.1 hb.1.2
    have hlenQ : A.len Q a s = A.len P a s := A.len_reverse P has
    have hlenas : A.len P a s = ENNReal.ofReal (s - a) := hspd a s ha.1.1 has hs.1.2
    have hlentb : A.len P t b = ENNReal.ofReal (b - t) := hspd t b ht.1.1 htb hb.1.2
    have hfinQ : A.len Q a s < ∞ := by rw [hlenQ, hlenas]; exact ENNReal.ofReal_lt_top
    have hfinOut : A.len P t b < ∞ := by rw [hlentb]; exact ENNReal.ofReal_lt_top
    have hQK : MapsTo Q (Icc a s) K := fun u hu => hK (hmaps hu)
    have hPK : MapsTo P (Icc t b) K := fun u hu => hK (hsub₂ hu)
    have hQstart : Q a ∈ HigherDimLFPP.DGZ.cbox x r := by simpa [Q] using hs.2
    have hQend : Q s ∉ HigherDimLFPP.DGZ.obox x R := by simpa [Q] using hPa
    obtain ⟨u, hu, v, hv, γ, e, f, hγ, hγK, hγsource, hγtarget, hγlen⟩ :=
      hsuccess Q P a s t b hQ ⟨htb, hP.2.mono hsub₂⟩ hQa (hambient.mono hsub₂)
        hfinQ hfinOut hQK hPK hQstart hQend ht.2 hPb
    -- the connector joins `P (a + s - u)` to `P v` inside `K`
    have hu1 : 0 ≤ a + s - u := by linarith [ha.1.1, hu.2]
    have hu2 : a + s - u ≤ v := by linarith [hu.1, hv.1]
    have htime' : ENNReal.ofReal (v - (a + s - u)) ≤ A.len γ e f :=
      hgeo (a + s - u) v hu1 hu2 (hv.2.trans hb.1.2) γ e f hγ (fun z hz => (hγK hz).2)
        hγsource hγtarget
    rw [hlenQ, hlenas, hlentb, ← ENNReal.ofReal_add (sub_nonneg.mpr has) (sub_nonneg.mpr htb),
      ← ENNReal.ofReal_mul hC] at hγlen
    have hreal : v - (a + s - u) ≤ C * ((s - a) + (b - t)) :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (by linarith))).mp (htime'.trans hγlen)
    have hts : t - s ≤ C * ((s - a) + (b - t)) := by linarith [hu.1, hv.1]
    rw [hspanIn, hspanOut, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith
  · simp only [visitSpan, ite_eq_right hin]
    exact mul_nonneg (div_nonneg hC (by linarith)) (visitSpan_nonneg P L _)

/-- **SV-15.12, nested shells, for a constrained geodesic.** -/
theorem constrained_nested_span_bound {A : ExtMetric (Space d)} {K : Set (Space d)} {C b : ℝ}
    (hC : 0 ≤ C) (hb : 1 ≤ b) (x : Space d) (radius : ℕ → ℝ) (hradius : ∀ k, 0 ≤ radius k)
    (hnested : ∀ k, b * radius (k + 1) ≤ radius k) (good : ℕ → Bool)
    (hsuccess : ∀ k, good k → AllArmAnnulus A (HigherDimLFPP.DGZ.cbox x (radius k))
      (HigherDimLFPP.DGZ.obox x (b * radius k)) univ K C)
    {P : ℝ → Space d} {L : ℝ} (hP : A.IsCurve P 0 L) (hambient : ContinuousOn P (Icc 0 L))
    (hK : MapsTo P (Icc 0 L) K)
    (hspd : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ L → A.len P u v = ENNReal.ofReal (v - u))
    (hgeo : ConstrainedTimeGeodesic A K P L)
    (hendpoints : ∀ k, P 0 ∉ HigherDimLFPP.DGZ.obox x (b * radius k) ∧
      P L ∉ HigherDimLFPP.DGZ.obox x (b * radius k)) (N : ℕ) :
    visitSpan P L (HigherDimLFPP.DGZ.cbox x (radius N)) ≤
      (C / (1 + C)) ^ ((Finset.range N).filter (fun k => good k)).card * L := by
  let T : ℕ → ℝ := fun j => visitSpan P L (HigherDimLFPP.DGZ.cbox x (b * radius j))
  have hinside (k : ℕ) : radius k ≤ b * radius k := by nlinarith [hradius k]
  have hq : 0 ≤ C / (1 + C) := div_nonneg hC (by linarith)
  have hstep : ∀ j, T (j + 1) ≤ (if good j then C / (1 + C) else 1) * T j := by
    intro j
    have hmon : T (j + 1) ≤ visitSpan P L (HigherDimLFPP.DGZ.cbox x (radius j)) :=
      visitSpan_mono P L (HigherDimLQGMetric.DGZ.cbox_mono (hnested j))
    by_cases hg : good j
    · rw [ite_eq_left hg]
      exact hmon.trans (constrained_shell_contraction hC x (hinside j) (hsuccess j hg) hP
        hambient hK hspd hgeo (hendpoints j).1 (hendpoints j).2)
    · rw [ite_eq_right hg, one_mul]
      exact hmon.trans (visitSpan_mono P L (HigherDimLQGMetric.DGZ.cbox_mono (hinside j)))
  have hbound := span_le_pow_successes hq T good (visitSpan_le P hP.1 _) hstep N
  exact (visitSpan_mono P L (HigherDimLQGMetric.DGZ.cbox_mono (hinside N))).trans hbound

/-! ### Capped parents -/

/-- S18's `ParentOccupation` restricted to parents of length at most `Lcap` (the parents of
Lemma 13.29 have length at most `A_H s_r`). -/
def CappedParentOccupation (A : ExtMetric (Space d)) (R η m Lcap : ℝ) : Prop :=
  ∀ (a b : ℝ) (P : ℝ → cappedConstraint (0 : Space d) R),
    ConstrainedGeodesic A (cappedConstraint (0 : Space d) R) P a b →
    HasUnitSpeedOn (A.pt ∘ fun t => (P t : Space d)) (Icc a b) →
    b - a ≤ Lcap →
    cubicalRadius ((P a : Space d) - 0) = R / 2 →
    cubicalRadius ((P b : Space d) - 0) = 3 * R →
    ∀ w ∈ Icc a b, R ≤ cubicalRadius ((P w : Space d) - 0) →
      cubicalRadius ((P w : Space d) - 0) ≤ 2 * R →
    ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b, dist (P t₁ : Space d) (P w) < η * R →
      dist (P t₂ : Space d) (P w) < η * R → t₂ - t₁ < m

/-- The uncapped predicate implies the capped one. -/
theorem ParentOccupation.capped {A : ExtMetric (Space d)} {R η m : ℝ}
    (h : ParentOccupation A R η m) (Lcap : ℝ) : CappedParentOccupation A R η m Lcap :=
  fun a b P hg hu _ ha hb w hw h1 h2 t₁ ht₁ t₂ ht₂ hd₁ hd₂ =>
    h a b P hg hu ha hb w hw h1 h2 t₁ ht₁ t₂ ht₂ hd₁ hd₂

open Classical in
/-- Success indicator of the `k`-th nested all-arm shell `R₀ b^{-k}` about `x`, with connectors
in the radius-one capped constraint. -/
def shellGood (A : ExtMetric (Space d)) (C b R₀ : ℝ) (x : Space d) (k : ℕ) : Bool :=
  decide (AllArmAnnulus A (HigherDimLFPP.DGZ.cbox x (R₀ / b ^ k))
    (HigherDimLFPP.DGZ.obox x (b * (R₀ / b ^ k))) univ (cappedConstraint (0 : Space d) 1) C)

theorem cubicalRadius_lt_of_mem_obox {x z : Space d} {r : ℝ} (hr : 0 < r)
    (hz : z ∈ HigherDimLFPP.DGZ.obox x r) : cubicalRadius (z - x) < r := by
  unfold cubicalRadius
  rw [pi_norm_lt_iff hr]
  intro i
  have := hz i
  simpa [Real.norm_eq_abs] using this

/-- **Deterministic capped occupation at radius one.** If every middle point has at least `n₀`
successful shells among the first `N` nested scales, every capped parent has first-to-last
visit spans `≤ (C/(1+C))^{n₀} Lcap < κ` on balls of radius `R₀ b^{-N}` about middle
contacts. -/
theorem cappedParentOccupation_of_shells {A : ExtMetric (Space d)} (hval : Continuous A.val)
    {C b R₀ Lcap κ : ℝ} (hC : 0 ≤ C) (hb : 1 < b) (hR₀ : 0 < R₀) (hbR₀ : b * R₀ ≤ 1 / 2)
    (N n₀ : ℕ)
    (hshell : ∀ x : Space d, 1 ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ 2 →
      n₀ ≤ ((Finset.range N).filter fun k => shellGood A C b R₀ x k).card)
    (hsmall : (C / (1 + C)) ^ n₀ * Lcap < κ) :
    CappedParentOccupation A 1 (R₀ / b ^ N) κ Lcap := by
  classical
  intro a b' P hgeo hunit hcap ha hb' w hw hw1 hw2 t₁ ht₁ t₂ ht₂ hd₁ hd₂
  set L := b' - a with hLdef
  have hab : a ≤ b' := hgeo.1.1
  have hL0 : 0 ≤ L := sub_nonneg.mpr hab
  set P' : ℝ → Space d := fun t => (P (a + t) : Space d) with hP'def
  have htr : MapsTo (fun t : ℝ => a + t) (Icc 0 L) (Icc a b') := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hP' : A.IsCurve P' 0 L := ⟨hL0, hgeo.1.2.comp (by fun_prop) htr⟩
  have hamb : ContinuousOn P' (Icc 0 L) := hval.comp_continuousOn hP'.2
  have hK : MapsTo P' (Icc 0 L) (cappedConstraint (0 : Space d) 1) := fun t _ => (P (a + t)).2
  -- unit speed of the translate
  have hshift : ∀ u v : ℝ, A.len P' u v = A.len (fun t => (P t : Space d)) (a + u) (a + v) := by
    intro u v
    have hmono : MonotoneOn (fun t : ℝ => a + t) (Icc u v) := fun s _ t _ hst => by linarith
    have himg : (fun t : ℝ => a + t) '' Icc u v = Icc (a + u) (a + v) := image_const_add_Icc a u v
    show eVariationOn ((A.pt ∘ fun t => (P t : Space d)) ∘ fun t => a + t) (Icc u v) =
      eVariationOn (A.pt ∘ fun t => (P t : Space d)) (Icc (a + u) (a + v))
    rw [eVariationOn.comp_eq_of_monotoneOn _ _ hmono, himg]
  have hspd : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ L → A.len P' u v = ENNReal.ofReal (v - u) := by
    intro u v hu huv hv
    rw [hshift, len_eq_of_hasUnitSpeedOn hunit (by linarith) (by linarith) (by linarith)]
    congr 1
    ring
  -- the constrained geodesic in time form
  have hfin : A.internal (cappedConstraint (0 : Space d) 1) (P a, P b') ≠ ∞ := by
    rw [← hgeo.2, len_eq_of_hasUnitSpeedOn hunit le_rfl hab le_rfl]
    exact ENNReal.ofReal_ne_top
  have htime : ConstrainedTimeGeodesic A (cappedConstraint (0 : Space d) 1) P' L := by
    intro u v hu huv hv γ e f hγ hγK hγe hγf
    have hsub := constrained_geodesic_subconstraint A (le_refl _) P hgeo hfin
      (show a ≤ a + u by linarith) (show a + u ≤ a + v by linarith)
      (show a + v ≤ b' by linarith)
    have hint := A.internal_le_len (cappedConstraint (0 : Space d) 1) hγ hγK
    have he : (⟨γ e, hγK (left_mem_Icc.mpr hγ.1)⟩ : cappedConstraint (0 : Space d) 1) =
        P (a + u) := Subtype.ext hγe
    have hf : (⟨γ f, hγK (right_mem_Icc.mpr hγ.1)⟩ : cappedConstraint (0 : Space d) 1) =
        P (a + v) := Subtype.ext hγf
    rw [he, hf, ← hsub.2] at hint
    rw [← hspd u v hu huv hv, hshift]
    exact hint
  -- the shells about the middle contact
  set x : Space d := (P w : Space d) with hxdef
  have hx1 : 1 ≤ cubicalRadius (x - 0) := hw1
  have hx2 : cubicalRadius (x - 0) ≤ 2 := by simpa using hw2
  set radius : ℕ → ℝ := fun k => R₀ / b ^ k with hrad
  have hbpos : 0 < b := by linarith
  have hradius : ∀ k, 0 ≤ radius k := fun k => div_nonneg hR₀.le (pow_pos hbpos k).le
  have hnested : ∀ k, b * radius (k + 1) ≤ radius k := fun k => by
    simp only [radius, pow_succ]
    rw [mul_div_assoc', mul_comm (b ^ k) b, mul_div_mul_left _ _ hbpos.ne']
  have hsuccess : ∀ k, shellGood A C b R₀ x k → AllArmAnnulus A
      (HigherDimLFPP.DGZ.cbox x (radius k)) (HigherDimLFPP.DGZ.obox x (b * radius k)) univ
        (cappedConstraint (0 : Space d) 1) C :=
    fun k hk => of_decide_eq_true hk
  have houter : ∀ k, b * radius k ≤ 1 / 2 := fun k => by
    have : radius k ≤ R₀ := div_le_self hR₀.le (one_le_pow₀ hb.le)
    nlinarith
  have hendpoints : ∀ k, P' 0 ∉ HigherDimLFPP.DGZ.obox x (b * radius k) ∧
      P' L ∉ HigherDimLFPP.DGZ.obox x (b * radius k) := by
    intro k
    have hpos : 0 < b * radius k := mul_pos hbpos (div_pos hR₀ (pow_pos hbpos k))
    refine ⟨fun hin => ?_, fun hin => ?_⟩
    · have h1 := cubicalRadius_lt_of_mem_obox hpos hin
      have h2 := cubicalRadius_sub_le x (P a : Space d) 0
      have h3 : P' 0 = (P a : Space d) := by simp [P']
      rw [h3, cubicalRadius_sub_comm] at h1
      have h4 := houter k
      have : cubicalRadius ((P a : Space d) - 0) = 1 / 2 := ha
      linarith
    · have h1 := cubicalRadius_lt_of_mem_obox hpos hin
      have h2 := cubicalRadius_sub_le (P b' : Space d) x 0
      have h3 : P' L = (P b' : Space d) := by simp [P', L]
      rw [h3] at h1
      have h4 := houter k
      have : cubicalRadius ((P b' : Space d) - 0) = 3 * 1 := hb'
      linarith
  have hspan := constrained_nested_span_bound hC hb.le x radius hradius hnested
    (shellGood A C b R₀ x) hsuccess hP' hamb hK hspd htime hendpoints N
  -- the two visit times
  have hvis : ∀ t ∈ Icc a b', dist (P t : Space d) x < R₀ / b ^ N * 1 →
      t - a ∈ visitTimes P' L (HigherDimLFPP.DGZ.cbox x (radius N)) := by
    intro t ht hdt
    refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    intro i
    have hPt : P' (t - a) = (P t : Space d) := by simp [P']
    show |P' (t - a) i - x i| ≤ radius N
    rw [hPt]
    have h1 : ‖((P t : Space d) - x) i‖ ≤ ‖(P t : Space d) - x‖ := PiLp.norm_apply_le _ i
    rw [← dist_eq_norm] at h1
    simp only [mul_one] at hdt
    have h2 : ‖((P t : Space d) - x) i‖ = |(P t : Space d) i - x i| := by
      simp [Real.norm_eq_abs]
    rw [h2] at h1
    exact (h1.trans hdt.le)
  have hle := sub_le_visitSpan (hvis t₁ ht₁ hd₁) (hvis t₂ ht₂ hd₂)
  have hq0 : 0 ≤ C / (1 + C) := div_nonneg hC (by linarith)
  have hq1 : C / (1 + C) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hpow : (C / (1 + C)) ^ ((Finset.range N).filter fun k => shellGood A C b R₀ x k).card ≤
      (C / (1 + C)) ^ n₀ := pow_le_pow_of_le_one hq0 hq1 (hshell x hx1 hx2)
  have hfinal : (C / (1 + C)) ^ ((Finset.range N).filter fun k => shellGood A C b R₀ x k).card
      * L ≤ (C / (1 + C)) ^ n₀ * Lcap :=
    mul_le_mul hpow hcap hL0 (pow_nonneg hq0 _)
  linarith

/-! ### The uniform radius-one quantile -/

/-- **Named input (owners §12 and E-24/INDEP-1).** Lemma 12.9's all-arm shell successes with
connectors in the radius-one capped constraint, at density `θ` among the first `N` nested
scales `R₀ b^{-k}` around every middle point, outside probability `q/8` once `N ≥ N₀(q)`,
uniformly over canonical `PreStrong` rules (Lemma 12.9 for the single-annulus success
probability and Lemma 2.9 for the all-point density). -/
def I11UniformShellDensityInput (p : Parameters) : Prop :=
  ∃ C b R₀ θ : ℝ, 0 ≤ C ∧ 1 < b ∧ 0 < R₀ ∧ b * R₀ ≤ 1 / 2 ∧ 0 < θ ∧
    ∀ q : ℝ, 0 < q → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ E' : Rule p, Canonical p E' →
      PreStrong p E' →
        i11Law p {h | ¬ ∀ x : Space p.d, 1 ≤ cubicalRadius (x - 0) →
          cubicalRadius (x - 0) ≤ 2 →
            θ * N ≤ ((Finset.range N).filter fun k =>
              shellGood (i11Metric E' h) C b R₀ x k).card} ≤ ENNReal.ofReal (q / 8)

/-- **Lemma 13.13 at radius one for capped parents, quantiled uniformly over the canonical
family** (the length-capped form of IF-11's `I11UniformOccupationInput`). -/
def I11CappedUniformOccupationInput (p : Parameters) : Prop :=
  ∀ q κ Lcap : ℝ, 0 < q → 0 < κ → 0 ≤ Lcap → ∃ η : ℝ, 0 < η ∧ ∀ E' : Rule p, Canonical p E' →
    PreStrong p E' →
      i11Law p {h | ¬ CappedParentOccupation (i11Metric E' h) 1 η κ Lcap} ≤ ENNReal.ofReal (q / 8)

/-- **Lemma 13.13 at radius one for capped parents, uniformly over canonical rules**, from
XFER-1's bundle (continuity of the metric points, Prop. 12.7) and the shell-density input. -/
theorem i11_cappedUniformOccupation {p : Parameters} (H : XferS11Inputs p)
    (hS : I11UniformShellDensityInput p) : I11CappedUniformOccupationInput p := by
  obtain ⟨C, b, R₀, θ, hC, hb, hR₀, hbR₀, hθ, hdens⟩ := hS
  intro q κ Lcap hq hκ hL
  set qc := C / (1 + C) with hqc
  have hqc0 : 0 ≤ qc := div_nonneg hC (by linarith)
  have hqc1 : qc < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hκ (by linarith : (0 : ℝ) < Lcap + 1)) hqc1
  have hsmall : qc ^ M * Lcap < κ := by
    have h1 : qc ^ M * (Lcap + 1) < κ := by
      rwa [lt_div_iff₀ (by linarith)] at hM
    nlinarith [pow_nonneg hqc0 M]
  obtain ⟨N₀, hN₀⟩ := hdens q hq
  set N : ℕ := max N₀ ⌈(M : ℝ) / θ⌉₊ with hN
  have hMN : (M : ℝ) ≤ θ * N := by
    have h1 : (M : ℝ) / θ ≤ N :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right N₀ ⌈(M : ℝ) / θ⌉₊)
    rwa [div_le_iff₀ hθ, mul_comm] at h1
  have hbpos : 0 < b := by linarith
  refine ⟨R₀ / b ^ N, div_pos hR₀ (pow_pos hbpos N), fun E' hE' hE'pre => ?_⟩
  have hval : ∀ᵐ h ∂i11Law p, Continuous (i11Metric E' h).val :=
    (i11_unitSpeedGeodesic_of_xfer H hE' hE'pre).mono fun h hh => hh.1
  have hgood : i11Law p {h | ¬ Continuous (i11Metric E' h).val} = 0 := ae_iff.mp hval
  have hsub : {h | ¬ CappedParentOccupation (i11Metric E' h) 1 (R₀ / b ^ N) κ Lcap} ⊆
      {h | ¬ ∀ x : Space p.d, 1 ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ 2 →
          θ * N ≤ ((Finset.range N).filter fun k =>
            shellGood (i11Metric E' h) C b R₀ x k).card} ∪
        {h | ¬ Continuous (i11Metric E' h).val} := by
    intro h hh
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hcon
    apply hh
    refine cappedParentOccupation_of_shells hcon.2 hC hb hR₀ hbR₀ N M (fun x hx1 hx2 => ?_) hsmall
    have h1 := hcon.1 x hx1 hx2
    exact_mod_cast hMN.trans h1
  calc i11Law p {h | ¬ CappedParentOccupation (i11Metric E' h) 1 (R₀ / b ^ N) κ Lcap}
      ≤ _ := measure_mono hsub
    _ ≤ _ + _ := measure_union_le _ _
    _ = _ := by rw [hgood, add_zero]
    _ ≤ ENNReal.ofReal (q / 8) := hN₀ N (le_max_left _ _) E' hE' hE'pre

/-- IF-11's uncapped input implies the capped one (so the capped form is the weaker
requirement). -/
theorem i11CappedUniformOccupation_of_uniform {p : Parameters}
    (hU : I11UniformOccupationInput p) : I11CappedUniformOccupationInput p := by
  intro q κ Lcap hq hκ _
  obtain ⟨η, hη, hb⟩ := hU q κ hq hκ
  refine ⟨η, hη, fun E' hE' hE'pre => (measure_mono fun h hh => ?_).trans (hb E' hE' hE'pre)⟩
  exact fun hocc => hh (ParentOccupation.capped hocc Lcap)

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.constrained_shell_contraction
#print axioms PositiveQMetric.S15.constrained_nested_span_bound
#print axioms PositiveQMetric.S15.cappedParentOccupation_of_shells
#print axioms PositiveQMetric.S15.i11_cappedUniformOccupation
#print axioms PositiveQMetric.S15.i11CappedUniformOccupation_of_uniform
