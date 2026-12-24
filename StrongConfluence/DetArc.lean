import StrongConfluence.DetDefs

/-!
# The detour, part 2: the construction

* `exists_clear_time`: on an injective curve `P₀` there is, in every time interval, a time `t₀` near whose point the union of finitely many other injective curves is contained in the image of `P₀`
  (topology only);
* `exists_detour`: the connection of the two sides of `P₀(t₀)` in a small successful shell.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs StrongConfluence.Tkt LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal

namespace StrongConfluence.Det
variable {d : ℕ}

section Topology
variable {X : Type*} [TopologicalSpace X] [T2Space X] {P R : ℝ → X} {L l a b : ℝ}

/-- One other curve `R`: some time of `(a,b)` is not in the closure of `im R \ im P`. -/
theorem exists_clear_one (hP : ContinuousOn P (Icc 0 L)) (hPi : InjOn P (Icc 0 L)) (hR : ContinuousOn R (Icc 0 l)) (hRi : InjOn R (Icc 0 l))
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ L) : ∃ t ∈ Ioo a b, P t ∉ closure (R '' Icc 0 l \ P '' Icc 0 L) := by
  by_contra hcon
  have hcon' : ∀ t ∈ Ioo a b, P t ∈ closure (R '' Icc 0 l \ P '' Icc 0 L) := fun t ht => by_contra fun h => hcon ⟨t, ht, h⟩
  have hRc : IsCompact (R '' Icc 0 l) := isCompact_Icc.image_of_continuousOn hR
  have hsub : Ioo a b ⊆ Icc 0 L := fun t ht => ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩
  -- the inverse of `R` on its image is continuous
  have hin : ∀ t ∈ Ioo a b, P t ∈ R '' Icc 0 l := fun t ht => hRc.isClosed.closure_subset_iff.2 sdiff_subset (hcon' t ht)
  choose! φ hφ hφP using hin
  have hφc : ContinuousOn φ (Ioo a b) := by
    refine continuousOn_iff_isClosed.2 fun C hC => ?_
    have h1 : IsCompact (R '' (Icc 0 l ∩ C)) := (isCompact_Icc.inter_right hC).image_of_continuousOn (hR.mono inter_subset_left)
    obtain ⟨C', hC', h2⟩ := continuousOn_iff_isClosed.1 (hP.mono hsub) _ h1.isClosed
    refine ⟨C', hC', ?_⟩
    rw [← h2]
    ext t; constructor
    · rintro ⟨htC, ht⟩; exact ⟨⟨φ t, ⟨hφ t ht, htC⟩, hφP t ht⟩, ht⟩
    · rintro ⟨⟨s, ⟨hs, hsC⟩, he⟩, ht⟩
      have h3 : φ t = s := hRi (hφ t ht) hs ((hφP t ht).trans he.symm)
      exact ⟨by rw [mem_preimage, h3]; exact hsC, ht⟩
  have hφi : InjOn φ (Ioo a b) := fun s hs t ht h => hPi (hsub hs) (hsub ht) (by rw [← hφP s hs, ← hφP t ht, h])
  -- so `R` runs in the image of `P` on an open interval
  have hoc : OrdConnected (φ '' Ioo a b) := (isPreconnected_Ioo.image φ hφc).ordConnected
  have hm1 : a + (b - a) / 3 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hm2 : a + 2 * (b - a) / 3 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hne : φ (a + (b - a) / 3) ≠ φ (a + 2 * (b - a) / 3) := fun h => by have := hφi hm1 hm2 h; linarith
  obtain ⟨x, y, hxy, hxyφ⟩ : ∃ x y, x < y ∧ Icc x y ⊆ φ '' Ioo a b := by
    rcases hne.lt_or_gt with h | h
    · exact ⟨_, _, h, hoc.out (mem_image_of_mem φ hm1) (mem_image_of_mem φ hm2)⟩
    · exact ⟨_, _, h, hoc.out (mem_image_of_mem φ hm2) (mem_image_of_mem φ hm1)⟩
  obtain ⟨t, ht, hts⟩ := hxyφ (⟨by linarith, by linarith⟩ : (x + y) / 2 ∈ Icc x y)
  have h1 : IsClosed (R '' (Icc 0 l \ Ioo x y)) := ((isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn (hR.mono sdiff_subset)).isClosed
  have h2 : R '' Icc 0 l \ P '' Icc 0 L ⊆ R '' (Icc 0 l \ Ioo x y) := by
    rintro _ ⟨⟨s, hs, rfl⟩, hsP⟩
    refine ⟨s, ⟨hs, fun hsxy => hsP ?_⟩, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hxyφ (Ioo_subset_Icc_self hsxy)
    exact ⟨u, hsub hu, (hφP u hu).symm⟩
  obtain ⟨s, ⟨hs, hsxy⟩, he⟩ := h1.closure_subset_iff.2 h2 (hcon' t ht)
  have h3 : φ t = s := hRi (hφ t ht) hs ((hφP t ht).trans he.symm)
  exact hsxy (by rw [← h3, hts]; exact ⟨by linarith, by linarith⟩)

/-- Finitely many other curves. -/
theorem exists_clear_time {ι : Type*} [Finite ι] {R : ι → ℝ → X} {l : ι → ℝ} (hP : ContinuousOn P (Icc 0 L)) (hPi : InjOn P (Icc 0 L))
    (hR : ∀ i, ContinuousOn (R i) (Icc 0 (l i))) (hRi : ∀ i, InjOn (R i) (Icc 0 (l i))) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ L) :
    ∃ t ∈ Ioo a b, P t ∉ closure ((⋃ i, R i '' Icc 0 (l i)) \ P '' Icc 0 L) := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, ∃ a' b', a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧ ∀ t ∈ Ioo a' b', ∀ i ∈ s, P t ∉ closure (R i '' Icc 0 (l i) \ P '' Icc 0 L) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨a, b, le_rfl, hab, le_rfl, fun _ _ i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert i s _ ih =>
      obtain ⟨a', b', h1, h2, h3, h4⟩ := ih
      obtain ⟨t, ht, htn⟩ := exists_clear_one hP hPi (hR i) (hRi i) (ha.trans h1) h2 (h3.trans hb)
      have hct : ContinuousAt P t := hP.continuousAt (Icc_mem_nhds (ha.trans_lt (h1.trans_lt ht.1)) (ht.2.trans_le (h3.trans hb)))
      have hU : ∀ᶠ u in 𝓝 t, u ∈ Ioo a' b' ∧ P u ∉ closure (R i '' Icc 0 (l i) \ P '' Icc 0 L) :=
        (show ∀ᶠ u in 𝓝 t, u ∈ Ioo a' b' from Ioo_mem_nhds ht.1 ht.2).and (hct.eventually (isClosed_closure.isOpen_compl.mem_nhds htn))
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hU
      have hmem : ∀ u ∈ Ioo (t - ε) (t + ε), u ∈ Ioo a' b' ∧ P u ∉ closure (R i '' Icc 0 (l i) \ P '' Icc 0 L) := fun u hu =>
        hball u (by rw [Real.ball_eq_Ioo]; exact hu)
      have e1 := (hmem (t - ε / 2) ⟨by linarith, by linarith⟩).1
      have e2 := (hmem (t + ε / 2) ⟨by linarith, by linarith⟩).1
      refine ⟨t - ε / 2, t + ε / 2, h1.trans e1.1.le, by linarith, e2.2.le.trans h3, fun u hu k hk => ?_⟩
      have hu' := hmem u ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact hu'.2
      · exact h4 u hu'.1 k hk
  obtain ⟨a', b', h1, h2, h3, h4⟩ := key Finset.univ
  refine ⟨(a' + b') / 2, ⟨by linarith, by linarith⟩, fun h => ?_⟩
  rw [iUnion_sdiff, closure_iUnion_of_finite] at h
  obtain ⟨i, hi⟩ := mem_iUnion.1 h
  exact h4 _ ⟨by linarith, by linarith⟩ i (Finset.mem_univ i) hi

end Topology

/-! ### The detour -/

/-- `x` is enclosed by arbitrarily small successful shells of `D`. (The constant `C` may depend on the shell; `SucScales` gives one constant.) -/
def Enclosed (D : ExtMetric (Space d)) (x : Space d) : Prop :=
  ∀ U ∈ 𝓝 x, ∃ (z : Space d) (r a b C : ℝ), 0 < r ∧ 0 < a ∧ a < b ∧ x ∈ cbox z (r * a) ∧ cbox z (r * b) ⊆ U ∧ ShSucc D z r a b C

variable {D : ExtMetric (Space d)} {V S : Set (Space d)} {P : ℝ → Space d} {L a b : ℝ}

/-- A geodesic of `D_V`, seen in `D`: a curve of finite length. -/
theorem isCurve_of_geo (h : IsGeo (inMet D V) P L) : D.IsCurve P 0 L ∧ D.len P 0 L ≠ ∞ := by
  have h1 := h.isArc.isCurve
  exact ⟨isCurve_of_inMet h1, ne_top_of_le_ne_top (by rw [h.isArc.len]; exact ENNReal.ofReal_ne_top) (len_le_inMet (S := V))⟩

theorem continuousOn_of_geo (hD : Reg D) (h : IsGeo (inMet D V) P L) : ContinuousOn P (Icc 0 L) := isCurve_continuousOn hD (isCurve_of_geo h).1

/-- **The detour.** `R i`, `i ∈ ι` finite, are geodesics of `D_V` (`V` any set), `F` is the union of their images, `P₀ = R i₀`. Suppose `P₀` runs in the open set `S` during `(a,b) ⊆ [0,L₀]`,
and every point of `S` is enclosed by arbitrarily small successful shells. Then there are times `a < t₋ < t₀ < t₊ < b` and an arc `Q : [0,q] → S` (by length, `q > 0`) from `P₀(t₋)` to `P₀(t₊)`
which meets `F` only at its ends. -/
theorem exists_detour {ι : Type*} [Finite ι] (hD : Reg D) {R : ι → ℝ → Space d} {l : ι → ℝ} (hR : ∀ i, IsGeo (inMet D V) (R i) (l i)) (i₀ : ι)
    (hS : IsOpen S) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ l i₀) (hPS : MapsTo (R i₀) (Ioo a b) S) (hE : ∀ x ∈ S, Enclosed D x) :
    ∃ (t₁ t₀ t₂ : ℝ) (Q : ℝ → Space d) (q : ℝ), a < t₁ ∧ t₁ < t₀ ∧ t₀ < t₂ ∧ t₂ < b ∧ 0 < q ∧ IsArc D S Q q ∧ Q 0 = R i₀ t₁ ∧ Q q = R i₀ t₂ ∧
      ∀ s ∈ Ioo 0 q, Q s ∉ ⋃ i, R i '' Icc 0 (l i) := by
  set P := R i₀ with hPdef
  set L := l i₀ with hLdef
  have hcont : ∀ i, ContinuousOn (R i) (Icc 0 (l i)) := fun i => continuousOn_of_geo hD (hR i)
  have hinj : InjOn P (Icc 0 L) := (hR i₀).injOn
  obtain ⟨hcur, hfin⟩ := isCurve_of_geo (hR i₀)
  obtain ⟨t₀, ht₀, hclear⟩ := exists_clear_time (hcont i₀) hinj hcont (fun i => (hR i).injOn) ha hab hb
  have ht₀L : t₀ ∈ Icc 0 L := ⟨ha.trans ht₀.1.le, ht₀.2.le.trans hb⟩
  -- a neighbourhood of `P(t₀)` in `S`, off the other parts of `F` and off `P` outside `(a,b)`
  have hoff : IsClosed (P '' (Icc 0 L \ Ioo a b)) := ((isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn ((hcont i₀).mono sdiff_subset)).isClosed
  have hoff' : P t₀ ∉ P '' (Icc 0 L \ Ioo a b) := by
    rintro ⟨s, ⟨hs, hsab⟩, he⟩; exact hsab (hinj hs ht₀L he ▸ ht₀)
  obtain ⟨z, r, a', b', C, hr, ha', hab', hx, hU, hsucc⟩ := hE _ (hPS ht₀) _ (inter_mem (inter_mem (hS.mem_nhds (hPS ht₀)) (isClosed_closure.isOpen_compl.mem_nhds hclear))
    (hoff.isOpen_compl.mem_nhds hoff'))
  have hend : ∀ s ∈ Icc 0 L, P s ∈ cbox z (r * b') → s ∈ Ioo a b := fun s hs h => by_contra fun hn => (hU h).2 ⟨s, ⟨hs, hn⟩, rfl⟩
  have ha0 : P a ∉ obox z (r * b') := fun h => lt_irrefl a (hend a ⟨ha, hab.le.trans hb⟩ (Nrm.obox_subset_cbox _ _ h)).1
  have hb0 : P b ∉ obox z (r * b') := fun h => lt_irrefl b (hend b ⟨ha.trans hab.le, hb⟩ (Nrm.obox_subset_cbox _ _ h)).2
  have hsubL : Icc a t₀ ⊆ Icc 0 L := Icc_subset_Icc ha ht₀L.2
  have hsubR : Icc t₀ b ⊆ Icc 0 L := Icc_subset_Icc ht₀L.1 hb
  -- the two arms
  obtain ⟨u₁, v₁, hu₁, huv₁, hv₁, hc₁⟩ := exists_shCrossing' (z := z) hD ⟨ht₀.1.le, hcur.2.mono hsubL⟩ (ne_top_of_le_ne_top hfin (eVariationOn.mono _ hsubL)) hr ha' hab' ha0 hx
  obtain ⟨u₂, v₂, hu₂, huv₂, hv₂, hc₂⟩ := exists_shCrossing (z := z) hD ⟨ht₀.2.le, hcur.2.mono hsubR⟩ (ne_top_of_le_ne_top hfin (eVariationOn.mono _ hsubR)) hr ha' hab' hx hb0
  have hlt := (hsucc.le (Or.inr hc₁) (Or.inl hc₂)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨hc₁.finite.lt_top, hc₂.finite.lt_top⟩))
  obtain ⟨Q, m, hQ, ⟨⟨s₁, hs₁, he₁⟩, -⟩, ⟨⟨s₂, hs₂, he₂⟩, -⟩, -⟩ := exists_arc_set_lt hlt
  have hQU : MapsTo Q (Icc 0 m) (cbox z (r * b')) := fun s hs => Nrm.obox_subset_cbox _ _ (hQ.mapsTo hs).1
  have hQp : ∀ s ∈ Icc 0 m, Q s ≠ P t₀ := fun s hs h => (hQ.mapsTo hs).2 (h ▸ hx)
  have hQc : ContinuousOn Q (Icc 0 m) := hQ.continuousOn hD
  -- first contact with the second side, then last contact with the first
  have hG₁ : IsClosed (P '' Icc a t₀) := (isCompact_Icc.image_of_continuousOn ((hcont i₀).mono hsubL)).isClosed
  have hG₂ : IsClosed (P '' Icc t₀ b) := (isCompact_Icc.image_of_continuousOn ((hcont i₀).mono hsubR)).isClosed
  obtain ⟨β, hβ, ⟨t₂, ht₂, hβ₂⟩, hβmin⟩ := exists_first_hit hQc hG₂ ⟨m, right_mem_Icc.2 hQ.nonneg, s₂, ⟨hu₂.trans hs₂.1, hs₂.2.trans hv₂⟩, he₂⟩
  have hK : IsCompact (Icc 0 β ∩ Q ⁻¹' (P '' Icc a t₀)) := isCompact_Icc.of_isClosed_subset
    ((hQc.mono (Icc_subset_Icc le_rfl hβ.2)).preimage_isClosed_of_isClosed isClosed_Icc hG₁) inter_subset_left
  obtain ⟨α, ⟨hα, t₁, ht₁, hα₁⟩, hαmax⟩ := hK.exists_isGreatest ⟨0, left_mem_Icc.2 hβ.1, s₁, ⟨hu₁.trans hs₁.1, hs₁.2.trans hv₁⟩, he₁⟩
  have hαm : α ∈ Icc 0 m := ⟨hα.1, hα.2.trans hβ.2⟩
  have h1 : t₁ ≠ t₀ := fun h => hQp α hαm (by rw [← hα₁, h])
  have h2 : t₂ ≠ t₀ := fun h => hQp β hβ (by rw [← hβ₂, h])
  have h1' : t₁ < t₀ := lt_of_le_of_ne ht₁.2 h1
  have h2' : t₀ < t₂ := lt_of_le_of_ne ht₂.1 h2.symm
  have h3 : t₁ ∈ Ioo a b := hend _ (hsubL ht₁) (hα₁ ▸ hQU hαm)
  have h4 : t₂ ∈ Ioo a b := hend _ (hsubR ht₂) (hβ₂ ▸ hQU hβ)
  have hαβ : α < β := by
    refine lt_of_le_of_ne hα.2 fun h => ?_
    have h5 : P t₁ = P t₂ := by rw [hα₁, hβ₂, h]
    exact absurd (hinj (hsubL ht₁) (hsubR ht₂) h5) (h1'.trans h2').ne
  have hsubQ : ∀ s ∈ Icc 0 (β - α), α + s ∈ Icc 0 m := fun s hs => ⟨by linarith [hs.1, hα.1], by linarith [hs.2, hβ.2]⟩
  refine ⟨t₁, t₀, t₂, fun s => Q (α + s), β - α, h3.1, h1', h2', h4.2, sub_pos.2 hαβ,
    (hQ.sub hα.1 hαβ.le hβ.2).of_mapsTo fun s hs => (hU (hQU (hsubQ s hs))).1.1, by change Q (α + 0) = _; rw [add_zero, hα₁], by change Q (α + (β - α)) = _; rw [add_sub_cancel, hβ₂], fun s hs hsF => ?_⟩
  have hsm := hsubQ s ⟨hs.1.le, hs.2.le⟩
  by_cases hsP : Q (α + s) ∈ P '' Icc 0 L
  · obtain ⟨u, hu, he⟩ := hsP
    have hu' : u ∈ Ioo a b := hend u hu (he ▸ hQU hsm)
    rcases le_total u t₀ with h | h
    · have := hαmax ⟨(⟨hsm.1, by linarith [hs.2]⟩ : α + s ∈ Icc 0 β), u, ⟨hu'.1.le, h⟩, he⟩
      linarith [hs.1]
    · exact hβmin (α + s) ⟨hsm.1, by linarith [hs.2]⟩ ⟨u, ⟨h, hu'.2.le⟩, he⟩
  · exact (hU (hQU hsm)).1.2 (subset_closure ⟨hsF, hsP⟩)

/-- **The detour, for the templates at the site `(z,r)`.** `R i` are finitely many geodesics of `D_V`, `F` is the union of their images, `P₀ = R i₀` goes from the inner to the outer
boundary of `T`; every point of `S` is enclosed by arbitrarily small successful shells. Then there are times `t₁ < t₀ < t₂` with `P₀([t₁,t₂]) ⊆ S` and an arc `Q : [0,q] → S`, `q > 0`,
from `p₀ = P₀(t₁)` to `p₁ = P₀(t₂)` which meets `F` only at its ends; `P₀(t₀)` is a point of `P₀` strictly between. (That the pieces lie in `W̄` and that `P₀` stays in `T` is not needed.) -/
theorem exists_detour_site {ι : Type*} [Finite ι] (hD : Reg D) {z : Space d} {r : ℝ} (hr : 0 < r) {R : ι → ℝ → Space d} {l : ι → ℝ}
    (hR : ∀ i, IsGeo (inMet D (tV z r)) (R i) (l i)) (i₀ : ι) (h0 : R i₀ 0 ∈ cbox z (r * (5 / 4))) (h1 : R i₀ (l i₀) ∉ obox z (r * (11 / 4)))
    (hE : ∀ x ∈ tS z r, Enclosed D x) :
    ∃ (t₁ t₀ t₂ : ℝ) (Q : ℝ → Space d) (q : ℝ), 0 < t₁ ∧ t₁ < t₀ ∧ t₀ < t₂ ∧ t₂ < l i₀ ∧ MapsTo (R i₀) (Icc t₁ t₂) (tS z r) ∧
      0 < q ∧ IsArc D (tS z r) Q q ∧ Q 0 = R i₀ t₁ ∧ Q q = R i₀ t₂ ∧ ∀ s ∈ Ioo 0 q, Q s ∉ ⋃ i, R i '' Icc 0 (l i) := by
  have hc : ContinuousOn (fun t => supD z (R i₀ t)) (Icc 0 (l i₀)) := (cont_supD z).comp_continuousOn (continuousOn_of_geo hD (hR i₀))
  have h0' : supD z (R i₀ 0) ≤ r * (5 / 4) := (supD_le_iff (by positivity)).2 h0
  have h1' : r * (11 / 4) ≤ supD z (R i₀ (l i₀)) := not_lt.1 fun h => h1 ((supD_lt_iff (by positivity)).1 h)
  obtain ⟨a, b, ha, hab, hb, hfa, hfb, hm⟩ := exists_level_piece (p := r * (7 / 4)) (q := r * (9 / 4)) (hR i₀).1 hc (by linarith) (by linarith) (by linarith)
  have hab' : a < b := lt_of_le_of_ne hab fun h => by rw [h, hfb] at hfa; linarith
  have hS : MapsTo (R i₀) (Ioo a b) (tS z r) := fun t ht => (Nrm.mem_shl hr (by norm_num) (by norm_num)).2
    ⟨by linarith [(hm t ⟨ht.1.le, ht.2.le⟩).1], by linarith [(hm t ⟨ht.1.le, ht.2.le⟩).2]⟩
  obtain ⟨t₁, t₀, t₂, Q, q, e1, e2, e3, e4, hq⟩ := exists_detour hD hR i₀ isOpen_tS ha hab' hb hS hE
  exact ⟨t₁, t₀, t₂, Q, q, ha.trans_lt e1, e2, e3, e4.trans_le hb, hS.mono_left fun t ht => ⟨e1.trans_le ht.1, ht.2.trans_lt e4⟩, hq⟩

end StrongConfluence.Det
