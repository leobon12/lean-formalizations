import NonposCharge.Proofs.S11CntE
import NonposCharge.Proofs.S11CntQ

/-!
# Proposition 11.17 (`prop:count`), part C7: the event `𝒯_{Z'}` is universally measurable

`exists_tpSet`: the condition `TP` is a universally measurable condition on the internal metrics in `𝐀`. The condition holds for all geodesics, so its complement is a projection of a Borel set, and no measurable choice of a geodesic
is needed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Cnt
open NonposCharge.Proofs.Sys NonposCharge.Proofs.Con NonposCharge.Proofs.Den

variable {d : ℕ}

section Meas
variable {T : Type*} [TopologicalSpace T] {D : T → ExtMetric (Space d)} {U B₁ B₂ : Set (Space d)}

theorem lsc_fix (hd : 2 ≤ d) (hD : ∀ t, IsLocallyRegular (D t)) (hDc : Continuous fun t => famA (D t)) (hU : IsClosed U) (hUA : U ⊆ annA) :
    LowerSemicontinuous fun p : T × (Space d × Space d) => intDist (D p.1) U p.2.1 p.2.2 := by
  have h := lscA hd hD hDc (ξ := 0) le_rfl (g := fun _ => 0) continuous_const hU hUA
  have e : ∀ t, tiltMet 0 ((0 : C(Space d, ℝ)) : Space d → ℝ) (D t) = D t := fun t => tilt_zero 0 (hD t)
  simpa only [e] using h

theorem setDist_le_iff (hd : 2 ≤ d) {X : ExtMetric (Space d)} (hX : IsLocallyRegular X) (hU : IsClosed U) (hUA : U ⊆ annA) (h1 : IsCompact B₁) (h2 : IsCompact B₂) (hne : (B₁ ×ˢ B₂).Nonempty) (a : ℝ≥0∞) :
    intSetDist X U B₁ B₂ ≤ a ↔ ∃ q ∈ B₁ ×ˢ B₂, intDist X U q.1 q.2 ≤ a := by
  constructor
  · intro h
    have hl := (lsc_fix (T := Unit) (D := fun _ => X) hd (fun _ => hX) continuous_const hU hUA).comp (g := fun q : Space d × Space d => ((), q)) (by fun_prop)
    obtain ⟨⟨x, y⟩, hxy, hmin⟩ := (hl.lowerSemicontinuousOn _).exists_isMinOn hne (h1.prod h2)
    have hle : intDist X U x y ≤ intSetDist X U B₁ B₂ := le_iInf₂ fun x' hx' => le_iInf₂ fun y' hy' => hmin (mk_mem_prod hx' hy')
    exact ⟨(x, y), hxy, hle.trans h⟩
  · rintro ⟨q, hq, h⟩
    exact (Bind.intSetDist_le hq.1 hq.2).trans h

variable [MeasurableSpace T] [BorelSpace T]

theorem meas_setDist (hd : 2 ≤ d) (hD : ∀ t, IsLocallyRegular (D t)) (hDc : Continuous fun t => famA (D t)) (hU : IsClosed U) (hUA : U ⊆ annA) (h1 : IsCompact B₁) (h2 : IsCompact B₂) :
    Measurable fun t => intSetDist (D t) U B₁ B₂ := by
  by_cases hne : (B₁ ×ˢ B₂).Nonempty
  · refine measurable_of_Iic fun a => ?_
    rcases eq_or_ne a ∞ with rfl | ha
    · rw [Iic_top, preimage_univ]; exact MeasurableSet.univ
    have h : (fun t => intSetDist (D t) U B₁ B₂) ⁻¹' Iic a = {t | ∃ q ∈ B₁ ×ˢ B₂, (t, q) ∈ {p : T × (Space d × Space d) | intDist (D p.1) U p.2.1 p.2.2 ≤ a}} := by
      ext t; exact setDist_le_iff hd (hD t) hU hUA h1 h2 hne a
    rw [h]
    exact (isClosed_ex_box (isClosed_lsc_le (lsc_fix hd hD hDc hU hUA) continuous_const) (h1.prod h2)).measurableSet
  · have h : ∀ t, intSetDist (D t) U B₁ B₂ = ∞ := fun t => by
      rw [not_nonempty_iff_eq_empty, prod_eq_empty_iff] at hne
      rcases hne with rfl | rfl <;> simp [intSetDist]
    simp only [h]; exact measurable_const

variable {P : T → C(ℝ, Space d)} {l : T → ℝ}

theorem meas_vis (hP : Continuous P) (hl : Continuous l) {F : Set (Space d)} (hF : IsClosed F) (b : ℝ≥0∞) : Measurable fun t => b ≤ volume {s | s ∈ Icc 0 (l t) ∧ P t s ∈ F} := by
  have hC : ∀ n : ℕ, IsClosed {t | l t ≤ n ∧ b ≤ volume {s | (t, s) ∈ {q : T × ℝ | l q.1 ≤ n ∧ 0 ≤ q.2 ∧ q.2 ≤ l q.1 ∧ P q.1 q.2 ∈ F}}} := fun n => by
    refine IsClosed.and (isClosed_le hl continuous_const) (isClosed_vol (n := n) ?_ (fun t s hs => ⟨?_, hs.2.2.1.trans hs.1⟩) b)
    · exact IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) (IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) (IsClosed.and (isClosed_le (by fun_prop) (by fun_prop))
        (hF.preimage (ev_var (T := T × ℝ) (hP.comp continuous_fst) continuous_snd))))
    · have h1 : (0 : ℝ) ≤ s := hs.2.1
      have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
  refine measurableSet_setOfPred.1 ?_
  convert MeasurableSet.iUnion fun n => (hC n).measurableSet using 1
  ext t
  simp only [mem_iUnion]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := exists_nat_ge (l t)
    exact ⟨k, hk, h.trans (measure_mono fun s hs => ⟨hk, hs.1.1, hs.1.2, hs.2⟩)⟩
  · rintro ⟨n, -, h⟩
    exact h.trans (measure_mono fun s hs => ⟨⟨hs.2.1, hs.2.2.1⟩, hs.2.2.2⟩)

/-- `IsGeo` for continuous paths, with closed conditions. -/
def GeoB (X : ExtMetric (Space d)) (U B₁ B₂ : Set (Space d)) (P : ℝ → Space d) (l : ℝ) : Prop :=
  0 ≤ l ∧ P 0 ∈ B₁ ∧ P l ∈ B₂ ∧ (∀ θ ∈ Icc (0 : ℝ) 1, P (θ * l) ∈ U) ∧ (∀ θ ∈ Icc (0 : ℝ) 1, ∀ θ' ∈ Icc (0 : ℝ) 1, θ ≤ θ' → iA X P (θ * l) (θ' * l) ≤ ENNReal.ofReal (θ' * l - θ * l)) ∧
    ENNReal.ofReal l ≤ intSetDist X U B₁ B₂

omit [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T] in
theorem geo_iff {X : ExtMetric (Space d)} (hUA : U ⊆ annA) (P : ℝ → Space d) (l : ℝ) : IsGeo X U B₁ B₂ P l ↔ GeoB X U B₁ B₂ P l := by
  constructor
  · intro h
    have hl := h.curve.1
    have hm : ∀ θ ∈ Icc (0 : ℝ) 1, θ * l ∈ Icc 0 l := fun θ hθ => ⟨mul_nonneg hθ.1 hl, mul_le_of_le_one_left hl hθ.2⟩
    refine ⟨hl, h.start, h.stop, fun θ hθ => h.maps (hm θ hθ), fun θ hθ θ' hθ' hle => ?_, h.min⟩
    have hle' := mul_le_mul_of_nonneg_right hle hl
    exact (iA_le_len h.curve (h.maps.mono_right hUA) (hm θ hθ).1 hle' (hm θ' hθ').2).trans (h.le _ _ (hm θ hθ).1 hle' (hm θ' hθ').2)
  · rintro ⟨hl, h1, h2, h3, h4, h5⟩
    rcases hl.eq_or_lt with rfl | hl'
    · have h6 := h3 0 ⟨le_rfl, zero_le_one⟩
      rw [mul_zero] at h6
      refine ⟨⟨le_rfl, by simp⟩, fun s s' e1 e2 e3 => ?_, h1, h2, fun s hs => ?_, h5⟩
      · obtain rfl : s = 0 := le_antisymm (e2.trans e3) e1
        obtain rfl : s' = 0 := le_antisymm e3 e2
        have : X.len P 0 0 = 0 := by
          change eVariationOn _ (Icc 0 0) = 0
          rw [Icc_self]; exact eVariationOn.subsingleton _ subsingleton_singleton
        rw [this]; exact zero_le
      · obtain rfl : s = 0 := le_antisymm hs.2 hs.1
        exact h6
    have key : ∀ u v, 0 ≤ u → u ≤ v → v ≤ l → iA X P u v ≤ ENNReal.ofReal (v - u) := fun u v e1 e2 e3 => by
      have h6 := h4 (u / l) ⟨by positivity, by rw [div_le_one hl']; linarith⟩ (v / l) ⟨div_nonneg (e1.trans e2) hl, by rw [div_le_one hl']; linarith⟩ (div_le_div_of_nonneg_right e2 hl)
      rwa [div_mul_cancel₀ _ hl'.ne', div_mul_cancel₀ _ hl'.ne'] at h6
    obtain ⟨k1, k2⟩ := curve_of_iA hl key
    refine ⟨k1, k2, h1, h2, fun s hs => ?_, h5⟩
    have h6 := h3 (s / l) ⟨div_nonneg hs.1 hl, by rw [div_le_one hl']; exact hs.2⟩
    rwa [div_mul_cancel₀ _ hl'.ne'] at h6

theorem meas_geo (hd : 2 ≤ d) (hD : ∀ t, IsLocallyRegular (D t)) (hDc : Continuous fun t => famA (D t)) (hU : IsClosed U) (hUA : U ⊆ annA) (h1 : IsCompact B₁) (h2 : IsCompact B₂)
    (hP : Continuous P) (hl : Continuous l) : Measurable fun t => GeoB (D t) U B₁ B₂ (P t) (l t) := by
  have hA := lsc_fix hd hD hDc (Cor.isCompact_annA (d := d)).isClosed subset_rfl
  refine (mp (isClosed_le continuous_const hl)).and ((mp (h1.isClosed.preimage (ev_const hP 0))).and ((mp (h2.isClosed.preimage (ev_var hP hl))).and (Measurable.and ?_ (Measurable.and ?_ ?_))))
  · refine mp ?_
    have h : {t | ∀ θ ∈ Icc (0 : ℝ) 1, P t (θ * l t) ∈ U} = ⋂ θ ∈ Icc (0 : ℝ) 1, {t | P t (θ * l t) ∈ U} := by ext t; simp
    rw [h]
    exact isClosed_biInter fun θ _ => hU.preimage (ev_var hP (by fun_prop))
  · refine mp ?_
    have h : {t | ∀ θ ∈ Icc (0 : ℝ) 1, ∀ θ' ∈ Icc (0 : ℝ) 1, θ ≤ θ' → iA (D t) (P t) (θ * l t) (θ' * l t) ≤ ENNReal.ofReal (θ' * l t - θ * l t)} =
        ⋂ θ ∈ Icc (0 : ℝ) 1, ⋂ θ' ∈ Icc (0 : ℝ) 1, ⋂ _ : θ ≤ θ', {t | iA (D t) (P t) (θ * l t) (θ' * l t) ≤ ENNReal.ofReal (θ' * l t - θ * l t)} := by ext t; simp only [mem_iInter]; exact Iff.rfl
    rw [h]
    refine isClosed_biInter fun θ _ => isClosed_biInter fun θ' _ => isClosed_iInter fun _ => ?_
    exact isClosed_lsc_le (hA.comp (g := fun t => (t, P t (θ * l t), P t (θ' * l t))) (continuous_id.prodMk ((ev_var hP (by fun_prop)).prodMk (ev_var hP (by fun_prop))))) (ENNReal.continuous_ofReal.comp (by fun_prop))
  · exact measurableSet_setOfPred.1 (measurableSet_le (ENNReal.measurable_ofReal.comp hl.measurable) (meas_setDist hd hD hDc hU hUA h1 h2))

end Meas

theorem geo_congr {X : ExtMetric (Space d)} {U B₁ B₂ : Set (Space d)} {P P' : ℝ → Space d} {l : ℝ} (h : EqOn P P' (Icc 0 l)) (hP : IsGeo X U B₁ B₂ P l) : IsGeo X U B₁ B₂ P' l where
  curve := curve_congr h hP.curve
  le s s' h1 h2 h3 := by rw [← len_congr (h.mono (Icc_subset_Icc h1 h3))]; exact hP.le s s' h1 h2 h3
  start := by rw [← h (left_mem_Icc.2 hP.curve.1)]; exact hP.start
  stop := by rw [← h (right_mem_Icc.2 hP.curve.1)]; exact hP.stop
  maps := hP.maps.congr h
  min := hP.min

theorem act_congr {E : ExtMetric (Space d)} {U : Set (Space d)} {r : PosReal} {u l : ℝ} {M : ℕ} {P P' : ℝ → Space d} {z : Space d} (h : EqOn P P' (Icc 0 l)) (hP : ActP E U r u M P l z) : ActP E U r u M P' l z := by
  obtain ⟨s₁, s₂, h1, h2, h3, h4, h5⟩ := hP
  refine ⟨s₁, s₂, h1, h2, h3, by rw [← h ⟨h1, h2.trans h3⟩, ← h ⟨h1.trans h2, h3⟩]; exact h4, h5.trans (measure_mono fun t ht => ⟨ht.1, ?_⟩)⟩
  rw [← h ⟨h1.trans ht.1.1, ht.1.2.trans h3⟩]; exact ht.2

/-- The part of `TP` for one path. -/
def TP1 (E : ExtMetric (Space d)) (U B₁ B₂ : Set (Space d)) (r : PosReal) (u b₁ e : ℝ) (M n₁ : ℕ) (W : Finset (Space d)) (P : ℝ → Space d) (l : ℝ) : Prop :=
  ENNReal.ofReal (l - e) ≤ intSetDist E U B₁ B₂ ∧ (∀ z ∈ W, ENNReal.ofReal (u * b₁) ≤ volume {t | t ∈ Icc 0 l ∧ P t ∈ cbox z (8 * r)}) ∧ ∃ S ⊆ W, n₁ ≤ S.card ∧ ∀ z ∈ S, ActP E U r u M P l z

theorem tp1_congr {E : ExtMetric (Space d)} {U B₁ B₂ : Set (Space d)} {r : PosReal} {u b₁ e l : ℝ} {M n₁ : ℕ} {W : Finset (Space d)} {P P' : ℝ → Space d} (h : EqOn P P' (Icc 0 l))
    (hP : TP1 E U B₁ B₂ r u b₁ e M n₁ W P l) : TP1 E U B₁ B₂ r u b₁ e M n₁ W P' l := by
  obtain ⟨h1, h2, S, h3, h4, h5⟩ := hP
  exact ⟨h1, fun z hz => (h2 z hz).trans (measure_mono fun t ht => ⟨ht.1, by rw [← h ht.1]; exact ht.2⟩), S, h3, h4, fun z hz => act_congr h (h5 z hz)⟩

theorem exists_tpSet (hd : 2 ≤ d) {U B₁ B₂ : Set (Space d)} (hU : IsClosed U) (hUA : U ⊆ annA) (h1 : IsCompact B₁) (h2 : IsCompact B₂) (r : PosReal) (u b₁ AQ e : ℝ) (M n₁ : ℕ) (W : Finset (Space d)) :
    ∃ S : Set (FamA d), IsUniversallyMeasurable S ∧ ∀ D E, IsLocallyRegular D → IsLocallyRegular E → (annPair D E ∈ S ↔ TP D E U B₁ B₂ r u b₁ AQ e M n₁ W) := by
  classical
  let Y := C(ℝ, Space d) × ℝ
  let B : Set (RP d × Y) := {q | ¬ (intSetDist q.1.1.1 U B₁ B₂ ≤ ENNReal.ofReal AQ) ∨ GeoB q.1.1.1 U B₁ B₂ q.2.1 q.2.2 ∧ ¬ TP1 q.1.1.2 U B₁ B₂ r u b₁ e M n₁ W q.2.1 q.2.2}
  have hP : Continuous fun q : RP d × Y => q.2.1 := continuous_fst.comp continuous_snd
  have hl : Continuous fun q : RP d × Y => q.2.2 := continuous_snd.comp continuous_snd
  have c1 : Continuous fun q : RP d × Y => famA q.1.1.1 := continuous_famA_fst.comp continuous_fst
  have c2 : Continuous fun q : RP d × Y => famA q.1.1.2 := continuous_famA_snd.comp continuous_fst
  have r1 : ∀ q : RP d × Y, IsLocallyRegular q.1.1.1 := fun q => q.1.2.1
  have r2 : ∀ q : RP d × Y, IsLocallyRegular q.1.1.2 := fun q => q.1.2.2
  have m1 : Measurable fun q : RP d × Y => intSetDist q.1.1.1 U B₁ B₂ ≤ ENNReal.ofReal AQ := measurableSet_setOfPred.1 (measurableSet_le (meas_setDist hd r1 c1 hU hUA h1 h2) measurable_const)
  have m2 : Measurable fun q : RP d × Y => GeoB q.1.1.1 U B₁ B₂ q.2.1 q.2.2 := meas_geo hd r1 c1 hU hUA h1 h2 hP hl
  have m3 : Measurable fun q : RP d × Y => ENNReal.ofReal (q.2.2 - e) ≤ intSetDist q.1.1.2 U B₁ B₂ :=
    measurableSet_setOfPred.1 (measurableSet_le (ENNReal.measurable_ofReal.comp (hl.sub continuous_const).measurable) (meas_setDist hd r2 c2 hU hUA h1 h2))
  have m4 : Measurable fun q : RP d × Y => ∀ z ∈ W, ENNReal.ofReal (u * b₁) ≤ volume {t | t ∈ Icc 0 q.2.2 ∧ q.2.1 t ∈ cbox z (8 * r)} := by
    refine measurableSet_setOfPred.1 ?_
    have h : {q : RP d × Y | ∀ z ∈ W, ENNReal.ofReal (u * b₁) ≤ volume {t | t ∈ Icc 0 q.2.2 ∧ q.2.1 t ∈ cbox z (8 * r)}} = ⋂ z ∈ W, {q | ENNReal.ofReal (u * b₁) ≤ volume {t | t ∈ Icc 0 q.2.2 ∧ q.2.1 t ∈ cbox z (8 * r)}} := by
      ext q; simp
    rw [h]
    exact Finset.measurableSet_biInter _ fun z _ => measurableSet_setOfPred.2 (meas_vis hP hl (HigherDimLFPP.DGZ.isClosed_cbox z (8 * r)) _)
  have m5 : Measurable fun q : RP d × Y => ∃ S ⊆ W, n₁ ≤ S.card ∧ ∀ z ∈ S, ActP q.1.1.2 U r u M q.2.1 q.2.2 z := by
    refine measurableSet_setOfPred.1 ?_
    have h : {q : RP d × Y | ∃ S ⊆ W, n₁ ≤ S.card ∧ ∀ z ∈ S, ActP q.1.1.2 U r u M q.2.1 q.2.2 z} = ⋃ S ∈ W.powerset.filter (fun S => n₁ ≤ S.card), ⋂ z ∈ S, {q | ActP q.1.1.2 U r u M q.2.1 q.2.2 z} := by
      ext q; simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, Finset.mem_filter, Finset.mem_powerset, exists_prop, and_assoc]
    rw [h]
    refine Finset.measurableSet_biUnion _ fun S _ => Finset.measurableSet_biInter _ fun z _ => ?_
    exact meas_act hP hl (lsc_fix hd r2 c2 hU hUA) (R := {x | (affE r z).symm x ∈ (ringR : Set (Space d))}) ((isClosed_shell' 8 4).preimage (continuous_symm_affE r z)) _ _
  have hB : MeasurableSet B := measurableSet_setOfPred.2 (m1.not.or (m2.and (m3.and (m4.and m5)).not))
  obtain ⟨S, hS, hSi⟩ := um_proj hB
  refine ⟨Sᶜ, fun μ _ => (hS μ).compl, fun D E hD hE => ?_⟩
  have h := hSi ⟨(D, E), hD, hE⟩
  change ¬ pA ⟨(D, E), hD, hE⟩ ∈ S ↔ _
  rw [h]
  constructor
  · intro hn
    push Not at hn
    have hn' : ∀ y : Y, intSetDist D U B₁ B₂ ≤ ENNReal.ofReal AQ ∧ (GeoB D U B₁ B₂ y.1 y.2 → TP1 E U B₁ B₂ r u b₁ e M n₁ W y.1 y.2) := fun y => by
      have := hn y
      simp only [B, mem_ofPred_eq, not_or, not_not, not_and] at this
      exact this
    refine ⟨(hn' (0, 0)).1, fun P l hP => ?_⟩
    obtain ⟨P', hP'⟩ := exists_ext hP.curve.1 (isCurve_continuousOn hD hP.curve)
    exact tp1_congr hP'.symm ((hn' (P', l)).2 ((geo_iff hUA _ _).1 (geo_congr hP' hP)))
  · rintro ⟨h3, h4⟩ ⟨⟨P, l⟩, h5 | ⟨h5, h6⟩⟩
    · exact h5 h3
    · exact h6 (h4 P l ((geo_iff hUA _ _).2 h5))

end NonposCharge.Proofs.Cnt
