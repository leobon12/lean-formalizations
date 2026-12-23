import NonposCharge.Proofs.S03InvDet
import NonposCharge.Proofs.S06InsArm
import NonposCharge.Proofs.S02Path

/-!
# Proposition 7.6 (`prop:lowevent`): paths

A crossing with a polygonal path in `C_2`, the part of it in a slab, the choice of a short arm with small length (pigeonhole against the escape distance of a second
field), and a measurable section of an arm.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S07Low

variable {d : ℕ}

/-- Step 1: a polygonal path in `C_2` from `C_1` to `∂C_2`. -/
theorem exists_polygonal_crossing (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {f : Space d → ℝ} (hf : Continuous f) {a : ℝ} (ha : 0 < a)
    (h : crossing ξ f ≤ ENNReal.ofReal (2 * a)) :
    ∃ (Q : ℝ → Space d) (x y : Space d), IsPolygonal Q x y ∧ MapsTo Q (Icc 0 1) (cbox 0 2) ∧ x ∈ cbox (0 : Space d) 1 ∧
      y ∈ lsph (0 : Space d) 2 ∧ weightedLength ξ f Q ≤ ENNReal.ofReal (3 * a) := by
  have hd0 : 0 < d := by omega
  have hU : IsClosed (cbox (0 : Space d) 2) ∧ Convex ℝ (cbox (0 : Space d) 2) ∧ (interior (cbox (0 : Space d) 2)).Nonempty := by
    refine ⟨HigherDimLFPP.DGZ.isClosed_cbox _ _, tn_convex_cbox 0 2, 0, ?_⟩
    refine interior_maximal (HigherDimLFPP.DGZ.obox_subset_cbox 0 2) (HigherDimLFPP.DGZ.isOpen_obox 0 2) fun i => ?_
    simp
  have hA : cbox (0 : Space d) 1 ⊆ cbox 0 2 := fun x hx i => (hx i).trans one_le_two
  have hB : lsph (0 : Space d) 2 ⊆ cbox 0 2 := fun x hx => hx.1
  obtain ⟨𝓠, -, h1, h2, -⟩ := (polygonal_paths_suffice.{0} hd hξ (Or.inr hU)).2.2 _ _ hA hB
  have h3 := h2 f hf.continuousOn
  rw [closed_crossing_eq_ofReal_acrossDist hd0 ξ hf 0 zero_le_one one_lt_two, ← crossing_eq_ofReal hd0 ξ hf] at h3
  have h4 : ⨅ Q ∈ 𝓠, weightedLength ξ f Q < ENNReal.ofReal (3 * a) :=
    h3 ▸ h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
  obtain ⟨Q, hQ, hlt⟩ := by simpa only [iInf_lt_iff] using h4
  obtain ⟨x, hx, y, hy, q, hq, rfl⟩ := h1 Q hQ
  exact ⟨_, x, y, ⟨_, _, by simp [HigherDimLFPP.ratVert], by simp [HigherDimLFPP.ratVert], rfl⟩, hq.2, hx, hy, hlt.le⟩

/-- The part of a path in a slab. -/
theorem exists_slab {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) {p q : ℝ} (h0 : g 0 ≤ p) (hpq : p < q) (h1 : q ≤ g 1) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ g a = p ∧ g b = q ∧ ∀ t ∈ Icc a b, g t ∈ Icc p q := by
  -- first time with `g = q`
  set B : Set ℝ := Icc 0 1 ∩ g ⁻¹' {q} with hB
  have hBc : IsClosed B := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  obtain ⟨b₀, hb₀, hb₀'⟩ := intermediate_value_Icc zero_le_one hg (show q ∈ Icc (g 0) (g 1) from ⟨by linarith, h1⟩)
  have hBb : BddBelow B := ⟨0, fun t ht => ht.1.1⟩
  have hb : sInf B ∈ B := hBc.csInf_mem ⟨b₀, hb₀, hb₀'⟩ hBb
  set b := sInf B
  have hgb : g b = q := hb.2
  have hlt : ∀ t ∈ Icc 0 b, g t ≤ q := fun t ht => by
    by_contra hcon
    push Not at hcon
    obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc ht.1 (hg.mono (Icc_subset_Icc_right (ht.2.trans hb.1.2))) (show q ∈ Icc (g 0) (g t) from ⟨by linarith, hcon.le⟩)
    have h2 : b ≤ s := csInf_le hBb ⟨⟨hs.1, hs.2.trans (ht.2.trans hb.1.2)⟩, hs'⟩
    have h3 : s = t := le_antisymm hs.2 (ht.2.trans h2)
    rw [h3] at hs'
    linarith
  set A : Set ℝ := Icc 0 b ∩ g ⁻¹' {p} with hA
  have hgb' : ContinuousOn g (Icc 0 b) := hg.mono (Icc_subset_Icc_right hb.1.2)
  have hAc : IsClosed A := hgb'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  obtain ⟨a₀, ha₀, ha₀'⟩ := intermediate_value_Icc hb.1.1 hgb' (show p ∈ Icc (g 0) (g b) from ⟨h0, by linarith⟩)
  have hAb : BddAbove A := ⟨b, fun t ht => ht.1.2⟩
  have ha : sSup A ∈ A := hAc.csSup_mem ⟨a₀, ha₀, ha₀'⟩ hAb
  set a := sSup A
  have hga : g a = p := ha.2
  have hab : a < b := lt_of_le_of_ne ha.1.2 fun h => by rw [h] at hga; linarith
  refine ⟨a, b, ha.1.1, hab, hb.1.2, hga, hgb, fun t ht => ⟨?_, hlt t ⟨ha.1.1.trans ht.1, ht.2⟩⟩⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc ht.2 (hgb'.mono (Icc_subset_Icc_left (ha.1.1.trans ht.1))) (show p ∈ Icc (g t) (g b) from ⟨hcon.le, by linarith⟩)
  have h2 : s ≤ a := le_csSup hAb ⟨⟨(ha.1.1.trans ht.1).trans hs.1, hs.2⟩, hs'⟩
  have h3 : s = t := le_antisymm (h2.trans ht.1) hs.1
  rw [h3] at hs'
  linarith

/-- The distance of two points of a cube of radius `r`, if the field is at most `M` there. -/
theorem distance_le_of_le {ξ : ℝ} (hξ : 0 < ξ) {f : Space d → ℝ} {x y : Space d} {r M : ℝ} (hr : 0 ≤ r) (hy : y ∈ cbox x r)
    (hM : ∀ z ∈ cbox x r, f z ≤ M) : weightedDistanceIn ξ f univ x y ≤ ENNReal.ofReal (Real.sqrt d * r * Real.exp (ξ * M)) := by
  have hx : x ∈ cbox x r := fun i => by simpa using hr
  refine (fieldDistIn_le_lfppLen (HigherDimLFPP.isPcwC1Path_segPath x y) (mapsTo_univ _ _)).trans ?_
  have hn : ‖y - x‖ ≤ Real.sqrt d * r := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_left (by positivity) |>.2 ?_
    rw [mul_pow, Real.sq_sqrt d.cast_nonneg]
    refine (Finset.sum_le_card_nsmul Finset.univ _ (r ^ 2) fun i _ => ?_).trans (by simp)
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hy i) 2
  calc _ ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt d * r * Real.exp (ξ * M)) := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht => ENNReal.ofReal_le_ofReal ?_
        rw [HigherDimLFPP.deriv_segPath, mul_comm]
        refine mul_le_mul hn (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hM _ ?_) hξ.le)) (Real.exp_pos _).le (by positivity)
        exact HigherDimLFPP.segPath_mem_of_convex (tn_convex_cbox x r) hx hy ht
    _ = _ := by simp

/-- First exit from the cube of radius `r` about the present point. -/
theorem exists_exit_from {P : ℝ → Space d} {a b t r : ℝ} (hP : ContinuousOn P (Icc a b)) (hr : 0 < r) (hat : a ≤ t) {s : ℝ}
    (hs : s ∈ Icc t b) (hout : P s ∉ obox (P t) r) :
    ∃ s' ∈ Icc t b, t < s' ∧ P s' ∈ lsph (P t) r ∧ MapsTo P (Icc t s') (cbox (P t) r) := by
  have hx : P t ∈ obox (P t) r := by intro i; simpa using hr
  have ho := HigherDimLFPP.DGZ.isOpen_obox (P t) r
  obtain ⟨τ, hτ, hfr, hb⟩ := HigherDimLQGMetric.S6a.exists_first_exit ho (hP.mono (Icc_subset_Icc_left hat)) hx hs hout
  have hcl : closure (obox (P t) r) ⊆ cbox (P t) r :=
    closure_minimal (HigherDimLFPP.DGZ.obox_subset_cbox _ r) (HigherDimLFPP.DGZ.isClosed_cbox _ r)
  have hno : P τ ∉ obox (P t) r := by
    have := hfr.2
    rwa [ho.interior_eq] at this
  refine ⟨τ, ⟨hτ.1, hτ.2.trans hs.2⟩, lt_of_le_of_ne hτ.1 fun h => hno (h ▸ hx), ⟨hcl hfr.1, hno⟩, fun u hu => ?_⟩
  rcases hu.2.eq_or_lt with h | h
  · rw [h]; exact hcl hfr.1
  · exact HigherDimLFPP.DGZ.obox_subset_cbox _ r (hb u ⟨hu.1, h⟩)

/-- Step 3: a short arm of the path whose length `∫ w` is small compared with `e^{ξF}`, if the escape distance of `F` is large. -/
theorem exists_short_arm {ξ : ℝ} (hξ : 0 < ξ) {F : Space d → ℝ} (hF : Continuous F) {P : ℝ → Space d} {a b : ℝ} (hab : a ≤ b)
    (hP : ContinuousOn P (Icc a b)) {V : Set (Space d)} (hPV : P a ∈ V) {r ϱ κ : ℝ} (hr : 0 < r) (hϱ : 0 < ϱ)
    (hfar : P b ∉ obox (P a) (ϱ + r)) (hosc : ∀ t ∈ Icc a b, ∀ y ∈ cbox (P t) r, F y ≤ F (P t) + κ)
    {w : ℝ → ℝ≥0∞} {L Λ : ℝ} (hL : 0 < L) (hΛ : 0 < Λ) (hw : ∫⁻ t in Ioc a b, w t ≤ ENNReal.ofReal L)
    (hesc : ENNReal.ofReal Λ ≤ escape ξ F V ϱ) :
    ∃ s ∈ Icc a b, ∃ s' ∈ Icc a b, s < s' ∧ P s' ∈ lsph (P s) r ∧ MapsTo P (Icc s s') (cbox (P s) r) ∧
      ENNReal.ofReal Λ * ∫⁻ t in Ioc s s', w t ≤ ENNReal.ofReal (2 * L) * ENNReal.ofReal (Real.sqrt d * r * Real.exp (ξ * (F (P s) + κ))) := by
  by_contra hcon
  push Not at hcon
  set D : ℝ → ℝ≥0∞ := fun t => weightedDistanceIn ξ F univ (P a) (P t) with hD
  -- uniform continuity
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, P s' ∈ lsph (P s) r → s ≤ s' → s + δ ≤ s' := by
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hP) r hr
    refine ⟨δ, hδ, fun s hs s' hs' hsph hss => ?_⟩
    by_contra hlt
    push Not at hlt
    have h1 := h s' hs' s hs (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)
    refine hsph.2 fun i => ?_
    rw [dist_eq_norm] at h1
    exact (PiLp.norm_apply_le (P s' - P s) i).trans_lt h1
  have key : ∀ N : ℕ, ∃ t ∈ Icc a b, ENNReal.ofReal (2 * L) * D t ≤ ENNReal.ofReal Λ * ∫⁻ u in Ioc a t, w u ∧
      (a + N * δ ≤ t ∨ ∀ s ∈ Icc t b, P s ∈ obox (P t) r) := by
    intro N
    induction N with
    | zero => exact ⟨a, ⟨le_rfl, hab⟩, by simp [hD, weightedDistanceIn_self ξ F (mem_univ (P a))], Or.inl (by simp)⟩
    | succ N ih =>
      obtain ⟨t, ht, h1, h2⟩ := ih
      by_cases hs : ∀ s ∈ Icc t b, P s ∈ obox (P t) r
      · exact ⟨t, ht, h1, Or.inr hs⟩
      have h2' := h2.resolve_right hs
      push Not at hs
      obtain ⟨s, hs, hout⟩ := hs
      obtain ⟨s', hs', hlt, hsph, hmaps⟩ := exists_exit_from hP hr ht.1 hs hout
      have hs'' : s' ∈ Icc a b := ⟨ht.1.trans hs'.1, hs'.2⟩
      refine ⟨s', hs'', ?_, Or.inl ?_⟩
      · have h3 := (hcon t ht s' hs'' hlt hsph hmaps).le
        have h4 := distance_le_of_le hξ hr.le hsph.1 (hosc t ht)
        have h5 : ∫⁻ u in Ioc a s', w u = (∫⁻ u in Ioc a t, w u) + ∫⁻ u in Ioc t s', w u := by
          rw [← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl), Ioc_union_Ioc_eq_Ioc ht.1 hlt.le]
        rw [h5, mul_add]
        calc _ ≤ ENNReal.ofReal (2 * L) * (D t + weightedDistanceIn ξ F univ (P t) (P s')) := by
              gcongr; exact weightedDistanceIn_triangle ξ hF univ _ _ _
          _ ≤ _ := by
              rw [mul_add]
              exact add_le_add h1 (le_trans (by gcongr) h3)
      · have := hδ' t ht s' hs'' hsph hlt.le
        push_cast
        linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  obtain ⟨t, ht, h1, h2⟩ := key N
  have hlast := h2.resolve_left fun h => by
    rw [div_lt_iff₀ hδ] at hN
    linarith [ht.2]
  have hout : P t ∉ obox (P a) ϱ := fun h => hfar fun i => by
    have h3 := abs_lt.1 (h i)
    have h4 := abs_lt.1 (hlast b ⟨ht.2, le_rfl⟩ i)
    exact abs_lt.2 ⟨by linarith [h3.1, h4.1], by linarith [h3.2, h4.2]⟩
  have h3 : ENNReal.ofReal Λ ≤ D t := hesc.trans (le_iInf fun Q => escape_le_of_exit hϱ Q.2.1 hPV hout)
  have h4 : ∫⁻ u in Ioc a t, w u ≤ ENNReal.ofReal L := (lintegral_mono_set (Ioc_subset_Ioc_right ht.2)).trans hw
  have h5 : ENNReal.ofReal (2 * L) * ENNReal.ofReal Λ ≤ ENNReal.ofReal Λ * ENNReal.ofReal L := by
    refine le_trans ?_ (h1.trans ?_) <;> gcongr
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
  nlinarith [mul_pos hL hΛ]

/-- A measurable section of an arm: the first hitting times. -/
theorem exists_section {φ : Space d → ℝ} (hφ : Continuous φ) (hlip : ∀ (u v : Space d) (r : ℝ), (∀ i, |u i - v i| ≤ r) → |φ u - φ v| ≤ r)
    {R : ℝ → Space d} (hR : ContinuousOn R (Icc 0 1)) {ϱ a b : ℝ} (hϱ : 0 ≤ ϱ) (hab : a ≤ b) (h0 : φ (R 0) ≤ a - ϱ) (h1 : b + ϱ ≤ φ (R 1)) :
    ∃ x : ℝ → Space d, Measurable x ∧ IsSection φ R ϱ a b x := by
  set g : ℝ → ℝ := fun s => φ (R s) with hg
  have hgc : ContinuousOn g (Icc 0 1) := hφ.comp_continuousOn hR
  set A : ℝ → Set ℝ := fun τ => insert 1 (Icc 0 1 ∩ g ⁻¹' Ici τ) with hA
  have hAb : ∀ τ, BddBelow (A τ) := fun τ => ⟨0, by rintro s (rfl | hs); exacts [zero_le_one, hs.1.1]⟩
  have hAn : ∀ τ, (A τ).Nonempty := fun τ => ⟨1, mem_insert _ _⟩
  have hAc : ∀ τ, IsClosed (A τ) := fun τ => by
    change IsClosed (insert (1 : ℝ) (Icc 0 1 ∩ g ⁻¹' Ici τ))
    rw [insert_eq]
    exact isClosed_singleton.union (hgc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
  have hmono : Monotone fun τ => sInf (A τ) := fun τ σ h =>
    csInf_le_csInf (hAb τ) (hAn σ) (insert_subset_insert fun s hs => ⟨hs.1, h.trans hs.2⟩)
  have hT : ∀ τ, sInf (A τ) ∈ Icc (0 : ℝ) 1 := fun τ => by
    rcases (hAc τ).csInf_mem (hAn τ) (hAb τ) with h | h
    · rw [h]; exact ⟨zero_le_one, le_rfl⟩
    · exact h.1
  refine ⟨fun τ => R (sInf (A τ)), ?_, ⟨hlip, hab, ?_, ?_, fun τ _ => ⟨_, hT τ, rfl⟩, fun τ hτ => ?_⟩⟩
  · have h2 : (fun τ => R (sInf (A τ))) = IccExtend zero_le_one ((Icc (0 : ℝ) 1).domRestrict R) ∘ fun τ => sInf (A τ) := by
      funext τ
      rw [Function.comp_apply, IccExtend_of_mem _ _ (hT τ)]
      rfl
    rw [h2]
    exact (continuousOn_iff_continuous_domRestrict.1 hR).Icc_extend'.measurable.comp hmono.measurable
  · intro τ hτ
    obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc zero_le_one hgc (show τ ∈ Icc (g 0) (g 1) from ⟨h0.trans hτ.1, hτ.2.trans h1⟩)
    exact ⟨R s, ⟨s, hs, rfl⟩, hs'⟩
  · have h2 : (fun τ => R (sInf (A τ))) = IccExtend zero_le_one ((Icc (0 : ℝ) 1).domRestrict R) ∘ fun τ => sInf (A τ) := by
      funext τ
      rw [Function.comp_apply, IccExtend_of_mem _ _ (hT τ)]
      rfl
    have h3 : Measurable fun τ => R (sInf (A τ)) := by
      rw [h2]
      exact (continuousOn_iff_continuous_domRestrict.1 hR).Icc_extend'.measurable.comp hmono.measurable
    exact h3.comp measurable_subtype_coe
  · have hτ1 : τ ≤ g 1 := by have := hτ.2; simp only [hg]; linarith
    have hτ0 : g 0 ≤ τ := by have := hτ.1; simp only [hg]; linarith
    have hmem : τ ≤ g (sInf (A τ)) := by
      rcases (hAc τ).csInf_mem (hAn τ) (hAb τ) with h | h
      · rw [h]; exact hτ1
      · exact h.2
    refine le_antisymm ?_ hmem
    by_contra hcon
    push Not at hcon
    obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc (hT τ).1 (hgc.mono (Icc_subset_Icc_right (hT τ).2)) (show τ ∈ Icc (g 0) (g (sInf (A τ))) from ⟨hτ0, hmem⟩)
    have h2 : sInf (A τ) ≤ s := csInf_le (hAb τ) (Or.inr ⟨⟨hs.1, hs.2.trans (hT τ).2⟩, hs'.ge⟩)
    rw [le_antisymm hs.2 h2] at hs'
    change τ < g _ at hcon
    linarith

end NonposCharge.Proofs.S07Low
