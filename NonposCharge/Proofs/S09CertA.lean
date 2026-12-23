import NonposCharge.Defs.S09Cert
import PositiveQMetric.Bridges.IndepIntrinsicInclusion

/-!
# Lemma 9.7 (`lem:certcons`), first part: the level points of a path

`lenMeasure` is the image of the length measure of a path; `lenIn` is its value on Borel sets.
`le_lenIn_of_exit`: a path which leaves a box has at least the escape length of the box in it.
`exists_level_majorant`: on the level points `x(τ)` a function which satisfies the escape bound has a measurable majorant
in `τ` whose integral is at most `17^d r` times the length. (No measurability of `τ ↦ x(τ)` is needed.)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt isClosed_cbox)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- The image under `P` of the length measure of the path `P`, a measure on `ℝ^d`. -/
def lenMeasure (X : ExtMetric (Space d)) (P : ℝ → Space d) {a b : ℝ} (hP : X.IsCurve P a b) (hL : X.len P a b ≠ ∞) :
    Measure (Space d) := (curveArclengthMeasure (X.pt ∘ P) hP.1 hP.2 hL).map P

theorem continuousOn_of_isCurve {X : ExtMetric (Space d)} (hX : IsLocallyRegular X) {P : ℝ → Space d} {a b : ℝ}
    (hP : X.IsCurve P a b) : ContinuousOn P (Icc a b) :=
  hX.continuous_val.comp_continuousOn hP.2

theorem aemeasurable_curve {X : ExtMetric (Space d)} (hX : IsLocallyRegular X) {P : ℝ → Space d} {a b : ℝ}
    (hP : X.IsCurve P a b) (hL : X.len P a b ≠ ∞) :
    AEMeasurable P (curveArclengthMeasure (X.pt ∘ P) hP.1 hP.2 hL) :=
  ((continuousOn_of_isCurve hX hP).mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc

theorem lenIn_eq {X : ExtMetric (Space d)} (hX : IsLocallyRegular X) {P : ℝ → Space d} {a b : ℝ}
    (hP : X.IsCurve P a b) (hL : X.len P a b ≠ ∞) {V : Set (Space d)} (hV : MeasurableSet V) :
    lenIn X P hP hL V = lenMeasure X P hP hL V := by
  have h : lenIn X P hP hL V = ∫⁻ t, V.indicator (fun _ => (1 : ℝ≥0∞)) (P t)
      ∂(curveArclengthMeasure (X.pt ∘ P) hP.1 hP.2 hL) := by
    refine lintegral_congr fun t => ?_
    by_cases ht : P t ∈ V <;> simp [ht]
  rw [h, lenMeasure, ← lintegral_map' (f := V.indicator fun _ => (1 : ℝ≥0∞))
    ((measurable_const.indicator hV).aemeasurable) (aemeasurable_curve hX hP hL), lintegral_indicator_const hV, one_mul]

theorem lenMeasure_univ {X : ExtMetric (Space d)} (hX : IsLocallyRegular X) {P : ℝ → Space d} {a b : ℝ}
    (hP : X.IsCurve P a b) (hL : X.len P a b ≠ ∞) : lenMeasure X P hP hL univ = X.len P a b := by
  rw [lenMeasure, Measure.map_apply_of_aemeasurable (aemeasurable_curve hX hP hL) MeasurableSet.univ, preimage_univ]
  exact curveArclengthMeasure_univ (X.pt ∘ P) hP.1 hP.2 hL

/-- A part of the path which stays in `V` contributes its length to the length in `V`. -/
theorem len_le_lenIn (X : ExtMetric (Space d)) {P : ℝ → Space d} {a b : ℝ} (hP : X.IsCurve P a b) (hL : X.len P a b ≠ ∞)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) {V : Set (Space d)} (hV : ∀ u ∈ Icc s t, P u ∈ V) :
    X.len P s t ≤ lenIn X P hP hL V := by
  have h1 := curveArclengthMeasure_Ioc (X.pt ∘ P) hP.1 hP.2 hL hs ht hst
  change _ = X.len P s t at h1
  rw [← h1, ← setLIntegral_one]
  refine (setLIntegral_mono' measurableSet_Ioc fun u hu => ?_).trans (setLIntegral_le_lintegral (Ioc s t) _)
  rw [indicator_of_mem (hV u ⟨hu.1.le, hu.2⟩), ENNReal.ofReal_one]

/-- If the path contains a point outside of the box of radius `r` around its point `P s`, then its length in `V`, which contains the box, is
at least the internal distance from `P s` to the complement of the open box. -/
theorem le_lenIn_of_exit {X : ExtMetric (Space d)} (hX : IsLocallyRegular X) {P : ℝ → Space d} {a b : ℝ}
    (hP : X.IsCurve P a b) (hL : X.len P a b ≠ ∞) {U : Set (Space d)} (hU : MapsTo P (Icc a b) U) {r : ℝ} (hr : 0 < r)
    {s s' : ℝ} (hs : s ∈ Icc a b) (hs' : s' ∈ Icc a b) (hout : P s' ∉ cbox (P s) r) {w : ℝ≥0∞}
    (hw : ∀ y ∈ U, y ∉ obox (P s) r → w ≤ intDist X U (P s) y) {V : Set (Space d)} (hV : cbox (P s) r ⊆ V) :
    w ≤ lenIn X P hP hL V := by
  have hc := continuousOn_of_isCurve hX hP
  rcases le_total s s' with h | h
  · obtain ⟨t, ht, hbox, i, hi⟩ := HigherDimLFPP.DGZ.exists_exit_cbox h (hc.mono (Icc_subset_Icc hs.1 hs'.2)) hr
      (c := P s) (fun i => by simp) hout
    have htI : t ∈ Icc a b := ⟨hs.1.trans ht.1, ht.2.trans hs'.2⟩
    have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 htI.2
    refine (hw (P t) (hU htI) fun hmem => ?_).trans ((Bridges.internalEDist_le_len X ht.1 (hP.2.mono hsub)
      (hU.mono_left hsub)).trans (len_le_lenIn X hP hL hs htI ht.1 fun u hu => hV (hbox u hu)))
    have := hmem i; rw [sub_zero] at hi; linarith
  · obtain ⟨t, ht, hbox, i, hi⟩ := HigherDimLFPP.DGZ.exists_exit_cbox_rev h (hc.mono (Icc_subset_Icc hs'.1 hs.2)) hr
      (c := P s) (fun i => by simp) hout
    have htI : t ∈ Icc a b := ⟨hs'.1.trans ht.1, ht.2.trans hs.2⟩
    have hsub : Icc t s ⊆ Icc a b := Icc_subset_Icc htI.1 hs.2
    have h1 : w ≤ intDist X U (P t) (P s) := by
      rw [intDist, internalEDist_comm]
      refine hw (P t) (hU htI) fun hmem => ?_
      have := hmem i; rw [sub_zero, abs_sub_comm] at hi; linarith
    exact h1.trans ((Bridges.internalEDist_le_len X ht.2 (hP.2.mono hsub)
      (hU.mono_left hsub)).trans (len_le_lenIn X hP hL htI hs ht.2 fun u hu => hV (hbox u hu)))

/-! ### Overlap of lattice boxes -/

open Classical in
theorem tsum_indicator_cbox_le {s : ℝ} (hs : 0 < s) (p : Space d) :
    ∑' z : Zd d, (cbox (latPt s z) (8 * s)).indicator (fun _ => (1 : ℝ≥0∞)) p ≤ (17 : ℝ≥0∞) ^ d := by
  set T : Finset (Zd d) := Fintype.piFinset fun i => Finset.Icc ⌈p i / s - 8⌉ ⌊p i / s + 8⌋ with hT
  have hmem : ∀ z : Zd d, p ∈ cbox (latPt s z) (8 * s) → z ∈ T := fun z hz => by
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
    have h1 := abs_le.1 (hz i)
    rw [HigherDimLFPP.DGZ.latPt_apply] at h1
    rw [Int.ceil_le, Int.le_floor]
    constructor
    · rw [sub_le_iff_le_add, div_le_iff₀ hs]; nlinarith [h1.2]
    · rw [← sub_le_iff_le_add, le_div_iff₀ hs]; nlinarith [h1.1]
  have hcard : T.card ≤ 17 ^ d := by
    rw [hT, Fintype.card_piFinset]
    refine (Finset.prod_le_pow_card _ _ 17 fun i _ => ?_).trans (by simp)
    rw [Int.card_Icc]
    have h1 := Int.le_ceil (p i / s - 8)
    have h2 := Int.floor_le (p i / s + 8)
    have h3 : (⌊p i / s + 8⌋ : ℤ) - ⌈p i / s - 8⌉ ≤ 16 := by
      have : ((⌊p i / s + 8⌋ : ℤ) : ℝ) - (⌈p i / s - 8⌉ : ℤ) ≤ 16 := by linarith
      exact_mod_cast this
    omega
  rw [tsum_eq_sum (s := T) fun z hz => indicator_of_notMem (fun h => hz (hmem z h)) _]
  calc ∑ z ∈ T, (cbox (latPt s z) (8 * s)).indicator (fun _ => (1 : ℝ≥0∞)) p ≤ ∑ _z ∈ T, (1 : ℝ≥0∞) :=
        Finset.sum_le_sum fun z _ => indicator_le_self' (fun _ _ => zero_le) p
    _ = (T.card : ℝ≥0∞) := by simp
    _ ≤ (17 : ℝ≥0∞) ^ d := by exact_mod_cast hcard

theorem tsum_measure_cbox_le (ν : Measure (Space d)) (V : Set (Space d)) {s : ℝ} (hs : 0 < s) :
    ∑' z : Zd d, ν (V ∩ cbox (latPt s z) (8 * s)) ≤ (17 : ℝ≥0∞) ^ d * ν V := by
  have hm : ∀ z : Zd d, MeasurableSet (cbox (latPt s z) (8 * s) : Set (Space d)) := fun z => (isClosed_cbox _ _).measurableSet
  calc ∑' z : Zd d, ν (V ∩ cbox (latPt s z) (8 * s))
      = ∑' z : Zd d, ∫⁻ p in V, (cbox (latPt s z) (8 * s)).indicator (fun _ => (1 : ℝ≥0∞)) p ∂ν := by
        refine tsum_congr fun z => ?_
        rw [lintegral_indicator_const (hm z), one_mul, Measure.restrict_apply (hm z), inter_comm]
    _ = ∫⁻ p in V, ∑' z : Zd d, (cbox (latPt s z) (8 * s)).indicator (fun _ => (1 : ℝ≥0∞)) p ∂ν :=
        (lintegral_tsum fun z => (measurable_const.indicator (hm z)).aemeasurable).symm
    _ ≤ ∫⁻ _ in V, (17 : ℝ≥0∞) ^ d ∂ν := lintegral_mono fun p => tsum_indicator_cbox_le hs p
    _ = (17 : ℝ≥0∞) ^ d * ν V := setLIntegral_const _ _

/-! ### The majorant -/

/-- The nearest lattice point. -/
theorem exists_latPt_near {s : ℝ} (hs : 0 < s) (p : Space d) : ∃ z : Zd d, p ∈ cbox (latPt s z) (s / 2) := by
  refine ⟨fun i => round (p i / s), fun i => ?_⟩
  rw [HigherDimLFPP.DGZ.latPt_apply]
  have h := abs_sub_round (p i / s)
  have e : p i - s * (round (p i / s) : ℤ) = s * (p i / s - (round (p i / s) : ℤ)) := by field_simp
  rw [e, abs_mul, abs_of_pos hs]
  nlinarith

/-- The main step of the proof of Lemma 9.7(a), with `s = 2^{-i}`. `w` is the function `Λ⁻¹ u_i`. -/
theorem exists_level_majorant {X : ExtMetric (Space d)} (hX : IsLocallyRegular X) {φ : Space d → ℝ} {P : ℝ → Space d}
    {a b α β : ℝ} {x : ℝ → Space d} {l : ℕ} (h : IsLevelPath X φ P a b α β x l) {s : ℝ} (hs : 0 < s)
    (hsl : 32 * s ≤ β - α) {w : Space d → ℝ≥0∞}
    (hw : ∀ p ∈ annA, ∀ y ∈ annA, y ∉ obox p (4 * s) → w p ≤ intDist X annA p y)
    {I₀ : Set ℝ} (hI : I₀ ⊆ Icc α β) {V : Set (Space d)} (hV : MeasurableSet V) (hIV : ∀ τ ∈ I₀, cbox (x τ) (4 * s) ⊆ V) :
    ∃ G : ℝ → ℝ≥0∞, Measurable G ∧ (∀ τ ∈ I₀, w (x τ) ≤ G τ) ∧
      ∫⁻ τ, G τ ≤ ENNReal.ofReal s * (17 : ℝ≥0∞) ^ d * lenIn X P h.curve h.finite V := by
  set ν := lenMeasure X P h.curve h.finite with hν
  set J : Zd d → Set ℝ := fun z => Icc (φ (latPt s z) - s / 2) (φ (latPt s z) + s / 2) with hJ
  set m : Zd d → ℝ≥0∞ := fun z => ν (V ∩ cbox (latPt s z) (8 * s)) with hm
  refine ⟨fun τ => ∑' z, (J z).indicator (fun _ => m z) τ,
    Measurable.tsum fun z => measurable_const.indicator measurableSet_Icc, fun τ hτ => ?_, ?_⟩
  · obtain ⟨t, ht, hφ, hxt, -⟩ := h.first τ (hI hτ)
    obtain ⟨z, hz⟩ := exists_latPt_near hs (x τ)
    have hzJ : τ ∈ J z := by
      have h1 := abs_le.1 (h.lip _ _ _ hz)
      rw [hxt, hφ] at h1
      exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
    have h1 : w (x τ) ≤ m z := by
      obtain ⟨σ, hσ, hfar⟩ : ∃ σ ∈ Icc α β, 16 * s ≤ |τ - σ| := by
        have h2 := hI hτ
        rcases le_total τ ((α + β) / 2) with h3 | h3
        · exact ⟨β, ⟨h2.1.trans h2.2, le_rfl⟩, by rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)⟩
        · exact ⟨α, ⟨le_rfl, h2.1.trans h2.2⟩, le_trans (by linarith) (le_abs_self _)⟩
      obtain ⟨_, ⟨t', ht', rfl⟩, hσ'⟩ := h.sub hσ
      have hout : P t' ∉ cbox (P t) (4 * s) := fun hmem => by
        have h2 := h.lip _ _ _ hmem
        rw [hφ, hσ'] at h2; linarith
      have hVz : cbox (P t) (4 * s) ⊆ V ∩ cbox (latPt s z) (8 * s) := fun y hy => by
        refine ⟨hIV τ hτ (hxt ▸ hy), fun i => ?_⟩
        have h2 := hz i; have h3 := hy i
        rw [hxt] at h2
        calc |y i - latPt s z i| ≤ |y i - P t i| + |P t i - latPt s z i| := abs_sub_le _ _ _
          _ ≤ 8 * s := by linarith
      have h2 := le_lenIn_of_exit hX h.curve h.finite h.mem (by linarith : 0 < 4 * s) ht ht' hout
        (hw (P t) (h.mem ht)) hVz
      rwa [lenIn_eq hX _ _ (hV.inter (isClosed_cbox _ _).measurableSet), ← hxt] at h2
    refine le_trans ?_ (ENNReal.le_tsum z)
    rwa [indicator_of_mem hzJ]
  · rw [lintegral_tsum fun z => (measurable_const.indicator measurableSet_Icc).aemeasurable, lenIn_eq hX _ _ hV]
    calc ∑' z, ∫⁻ τ, (J z).indicator (fun _ => m z) τ = ∑' z, m z * ENNReal.ofReal s := by
          refine tsum_congr fun z => ?_
          rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
          congr 2; ring
      _ = (∑' z, m z) * ENNReal.ofReal s := ENNReal.tsum_mul_right
      _ ≤ (17 : ℝ≥0∞) ^ d * ν V * ENNReal.ofReal s := mul_le_mul' (tsum_measure_cbox_le ν V hs) le_rfl
      _ = _ := by ring

end NonposCharge.Proofs
