import StrongConfluence.CptDet
import StrongConfluence.LemCode

/-!
# Confinement, part 2: its consequences, one realization

* **`Confined E`**: near-minimizers stay in a bounded set, uniform over ALL endpoint sets in a compact set and all weights between `lo` and `Λ`.
* `confined_of_traps`: from traps at arbitrarily large scales.
* `Confined.region`: one compact `F` with `wE(A,B) = (wE)^{[F]}(A,B)` for all `A, B ⊆ K` and all `w`; all minimizers lie in `F`.
* `Confined.minimizer`, `Confined.geodesic`: attainment. `Confined.lsc`: `w·E` is lower semicontinuous. `Confined.geodesics_mem`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge LQGMetric.MetricGeometry
open StrongConfluence.Tkt
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal

namespace StrongConfluence.Cpt
variable {d : ℕ}

/-- **Confinement** for one metric. -/
def Confined (E : ExtMetric (Space d)) : Prop :=
  ∀ K : Set (Space d), IsCompact K → ∀ lo Λ : ℝ, 0 < lo → lo ≤ Λ → ∃ F : Set (Space d), IsCompact F ∧ ∃ e : ℝ, 0 < e ∧
    ∀ w : Space d → ℝ, Continuous w → (∀ x, lo ≤ w x) → (∀ x, w x ≤ Λ) → ∀ A ⊆ K, ∀ B ⊆ K, ∀ (P : ℝ → Space d) (u v : ℝ), (weylMet E w).IsCurve P u v → P u ∈ A → P v ∈ B →
      (weylMet E w).len P u v ≤ intSetDist (weylMet E w) univ A B + ENNReal.ofReal e → MapsTo P (Icc u v) F

/-- the hypotheses of `trap` at the scale `r` with some unit and some bound -/
def Trapped (E : ExtMetric (Space d)) (lo Λ r : ℝ) : Prop :=
  ∃ s b : ℝ, 0 < s ∧ 0 ≤ b ∧ Inner E r s (Spn.factor (Λ / lo)) b ∧ ENNReal.ofReal (s * ((Λ * b + 1) / lo)) < shCross E 0 r 3 4

theorem confined_of_traps {E : ExtMetric (Space d)} (hE : Reg E) (h : ∀ k : ℕ, ∃ᶠ n : ℕ in atTop, Trapped E (1 / ((k : ℝ) + 1)) ((k : ℝ) + 1) (2 ^ n)) : Confined E := fun K hK lo Λ hlo hΛ => by
  obtain ⟨k₁, h1⟩ := exists_nat_ge (1 / lo)
  obtain ⟨k₂, h2⟩ := exists_nat_ge Λ
  set k := max k₁ k₂ with hk
  have a1 : (k₁ : ℝ) ≤ k := by exact_mod_cast le_max_left _ _
  have a2 : (k₂ : ℝ) ≤ k := by exact_mod_cast le_max_right _ _
  have hk0 : (0 : ℝ) < k + 1 := by positivity
  have b1 : 1 / ((k : ℝ) + 1) ≤ lo := by
    rw [div_le_iff₀ hk0, ← div_le_iff₀' hlo]; linarith
  have b2 : Λ ≤ k + 1 := by linarith
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Space d)
  have hev : ∀ᶠ n : ℕ in atTop, R ≤ 2 ^ n := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop R
  obtain ⟨n, ⟨s, b, hs, hb, hin, hcr⟩, hn⟩ := ((h k).and_eventually hev).exists
  have hKr : K ⊆ cbox 0 (2 ^ n) := fun x hx i => by
    have h3 := mem_closedBall_zero_iff.1 (hR hx)
    exact ((by simpa using PiLp.norm_apply_le x i : |x i - (0 : Space d) i| ≤ ‖x‖)).trans (h3.trans hn)
  refine ⟨cbox 0 (2 ^ n * 4), Nrm.isCompact_cbox _ _, s, hs, fun w hw hwl hwΛ A hA B hB P u v hP hPA hPB hlen => ?_⟩
  exact trap hE (by positivity) hs (by positivity) (b1.trans (hΛ.trans b2)) hb hin hcr hw (fun x => b1.trans (hwl x)) (fun x => (hwΛ x).trans b2) (hA.trans hKr) (hB.trans hKr) hP hPA hPB hlen

/-- **One compact region for all endpoints in `K` and all weights.** -/
theorem Confined.region {E : ExtMetric (Space d)} (h : Confined E) {K : Set (Space d)} (hK : IsCompact K) {lo Λ : ℝ} (hlo : 0 < lo) (hΛ : lo ≤ Λ) : ∃ F : Set (Space d), IsCompact F ∧ K ⊆ F ∧
    ∀ w : Space d → ℝ, Continuous w → (∀ x, lo ≤ w x) → (∀ x, w x ≤ Λ) → ∀ A ⊆ K, ∀ B ⊆ K,
      intSetDist (weylMet E w) univ A B = intSetDist (weylMet E w) F A B ∧ ∀ (Q : ℝ → Space d) (L : ℝ), IsMinimizer (weylMet E w) univ A B Q L → MapsTo Q (Icc 0 L) F := by
  obtain ⟨F, hF, e, he, H⟩ := h K hK lo Λ hlo hΛ
  refine ⟨F ∪ K, hF.union hK, subset_union_right, fun w hw hwl hwΛ A hA B hB => ⟨le_antisymm (intSetDist_anti (subset_univ _) A B) (le_of_forall_gt fun c hc => ?_), fun Q L hQ => ?_⟩⟩
  · have h1 : intSetDist (weylMet E w) univ A B < min c (intSetDist (weylMet E w) univ A B + ENNReal.ofReal e) :=
      lt_min hc (ENNReal.lt_add_right (ne_top_of_lt hc) (ENNReal.ofReal_pos.2 he).ne')
    obtain ⟨P, L, hP, h0, hL, hlt⟩ := exists_arc_set_lt h1
    have h2 := H w hw hwl hwΛ A hA B hB P 0 L hP.isCurve h0 hL (by rw [hP.len]; exact (hlt.trans_le (min_le_right _ _)).le)
    exact (intSetDist_le_len (hP.of_mapsTo (h2.mono_right subset_union_left)) h0 hL).trans_lt (hlt.trans_le (min_le_left _ _))
  · refine (H w hw hwl hwΛ A hA B hB Q 0 L hQ.isCurve hQ.left hQ.right ?_).mono_right subset_union_left
    rw [hQ.len, hQ.length]; exact le_self_add

/-- **Attainment** between closed sets in a compact set, in particular between compact sets. -/
theorem Confined.minimizer {E : ExtMetric (Space d)} (hE : Reg E) (h : Confined E) {lo Λ : ℝ} (hlo : 0 < lo) {w : Space d → ℝ} (hw : Continuous w) (hwl : ∀ x, lo ≤ w x) (hwΛ : ∀ x, w x ≤ Λ) {A B : Set (Space d)} (hA : IsCompact A) (hB : IsCompact B)
    (hfin : intSetDist (weylMet E w) univ A B < ∞) : ∃ (Q : ℝ → Space d) (L : ℝ), IsMinimizer (weylMet E w) univ A B Q L := by
  obtain ⟨F, hF, -, H⟩ := h.region (hA.union hB) hlo ((hwl 0).trans (hwΛ 0))
  obtain ⟨h1, -⟩ := H w hw hwl hwΛ A subset_union_left B subset_union_right
  obtain ⟨Q, L, hQ⟩ := exists_minimizer (hE.weyl hw fun x => hlo.trans_le (hwl x)) hF hA.isClosed hB.isClosed (h1 ▸ hfin)
  exact ⟨Q, L, ⟨hQ.toIsArc.mono (subset_univ _), hQ.left, hQ.right, hQ.length.trans h1.symm⟩⟩

/-- **Finite distances are realized by geodesics.** -/
theorem Confined.geodesic {E : ExtMetric (Space d)} (hE : Reg E) (h : Confined E) {lo Λ : ℝ} (hlo : 0 < lo) {w : Space d → ℝ} (hw : Continuous w) (hwl : ∀ x, lo ≤ w x) (hwΛ : ∀ x, w x ≤ Λ) {x y : Space d} (hfin : weylMet E w (x, y) < ∞) :
    ∃ (Q : ℝ → Space d) (L : ℝ), IsGeo (weylMet E w) Q L ∧ Q 0 = x ∧ Q L = y := by
  have hW := hE.weyl hw fun x => hlo.trans_le (hwl x)
  obtain ⟨Q, L, hQ⟩ := h.minimizer hE hlo hw hwl hwΛ (isCompact_singleton (x := x)) (isCompact_singleton (x := y)) (by rwa [intSetDist_singletons, intDist_univ hW.isLength])
  have h0 : Q 0 = x := hQ.left
  have hL : Q L = y := hQ.right
  exact ⟨Q, L, hQ.toIsArc.isGeo (by rw [hQ.length, intSetDist_singletons, intDist_univ hW.isLength, h0, hL]), h0, hL⟩

/-- **All geodesics with ends in `K` lie in one compact set**, for all weights at once. -/
theorem Confined.geodesics_mem {E : ExtMetric (Space d)} (hE : Reg E) (h : Confined E) {K : Set (Space d)} (hK : IsCompact K) {lo Λ : ℝ} (hlo : 0 < lo) (hΛ : lo ≤ Λ) : ∃ F : Set (Space d), IsCompact F ∧
    ∀ w : Space d → ℝ, Continuous w → (∀ x, lo ≤ w x) → (∀ x, w x ≤ Λ) → ∀ (Q : ℝ → Space d) (L : ℝ), IsGeo (weylMet E w) Q L → Q 0 ∈ K → Q L ∈ K → MapsTo Q (Icc 0 L) F := by
  obtain ⟨F, hF, -, H⟩ := h.region hK hlo hΛ
  refine ⟨F, hF, fun w hw hwl hwΛ Q L hQ h0 hL => ?_⟩
  have hW := hE.weyl hw fun x => hlo.trans_le (hwl x)
  refine (H w hw hwl hwΛ {Q 0} (singleton_subset_iff.2 h0) {Q L} (singleton_subset_iff.2 hL)).2 Q L ⟨hQ.isArc, rfl, rfl, ?_⟩
  rw [intSetDist_singletons, intDist_univ hW.isLength, hQ.2 0 ⟨le_rfl, hQ.1⟩ L ⟨hQ.1, le_rfl⟩, zero_sub, abs_neg, abs_of_nonneg hQ.1]

/-- **`w·M` is lower semicontinuous** on `ℝ^d × ℝ^d`. -/
theorem Confined.lsc {M : LSCMetric (Space d)} (hE : Reg M.toExtMetric) (h : Confined M.toExtMetric) {lo Λ : ℝ} (hlo : 0 < lo) {w : Space d → ℝ} (hw : Continuous w) (hwl : ∀ x, lo ≤ w x) (hwΛ : ∀ x, w x ≤ Λ) :
    LowerSemicontinuous fun p : Space d × Space d => weylMet M.toExtMetric w p := fun p => by
  have hpos : ∀ x, 0 < w x := fun x => hlo.trans_le (hwl x)
  have hW := hE.weyl hw hpos
  obtain ⟨F, hF, hKF, H⟩ := h.region ((ProperSpace.isCompact_closedBall p.1 1).union (ProperSpace.isCompact_closedBall p.2 1)) hlo ((hwl 0).trans (hwΛ 0))
  let φ : C(Space d, ℝ) := ⟨fun x => Real.log (w x), hw.log fun x => (hpos x).ne'⟩
  have e : (fun x => Real.exp (φ x)) = w := funext fun x => Real.exp_log (hpos x)
  have h1 : LowerSemicontinuous fun q : Space d × Space d => Lem.wd F M φ q := (Lem.lsc_wd hF).comp (g := fun q : Space d × Space d => ((M, φ), q)) (by fun_prop)
  have h2 : (fun q : Space d × Space d => Lem.wd F M φ q) =ᶠ[𝓝 p] fun q => weylMet M.toExtMetric w q := by
    filter_upwards [prod_mem_nhds (Metric.closedBall_mem_nhds p.1 one_pos) (Metric.closedBall_mem_nhds p.2 one_pos)] with q hq
    have a1 : q.1 ∈ Metric.closedBall p.1 1 ∪ Metric.closedBall p.2 1 := Or.inl hq.1
    have a2 : q.2 ∈ Metric.closedBall p.1 1 ∪ Metric.closedBall p.2 1 := Or.inr hq.2
    have h3 := (H w hw hwl hwΛ {q.1} (singleton_subset_iff.2 a1) {q.2} (singleton_subset_iff.2 a2)).1
    rw [intSetDist_singletons, intSetDist_singletons, intDist_univ hW.isLength] at h3
    change Lem.wd F M φ (q.1, q.2) = weylMet M.toExtMetric w (q.1, q.2)
    rw [Lem.wd_eq hE φ (hKF a1) (hKF a2), e, h3]
  intro c hc
  have h4 := h1 p c (lt_of_lt_of_eq hc h2.self_of_nhds.symm)
  filter_upwards [h4, h2] with q hq1 hq2
  rw [← hq2]; exact hq1

/-- `w·M` as an element of the space of lsc metrics -/
theorem Confined.exists_lsc {M : LSCMetric (Space d)} (hE : Reg M.toExtMetric) (h : Confined M.toExtMetric) {lo Λ : ℝ} (hlo : 0 < lo) {w : Space d → ℝ} (hw : Continuous w) (hwl : ∀ x, lo ≤ w x) (hwΛ : ∀ x, w x ≤ Λ) :
    ∃ M' : LSCMetric (Space d), M'.toExtMetric = weylMet M.toExtMetric w := ⟨⟨(weylMet M.toExtMetric w).dist, (weylMet M.toExtMetric w).isExtMetric, h.lsc hE hlo hw hwl hwΛ⟩, rfl⟩

/-- the property passes to `v·E` -/
theorem Confined.weyl {E : ExtMetric (Space d)} (hE : Reg E) (h : Confined E) {l m : ℝ} (hl : 0 < l) {v : Space d → ℝ} (hv : Continuous v) (hvl : ∀ x, l ≤ v x) (hvm : ∀ x, v x ≤ m) : Confined (weylMet E v) := fun K hK lo Λ hlo hΛ => by
  have hpos : ∀ x, 0 < v x := fun x => hl.trans_le (hvl x)
  have hlm := (hvl 0).trans (hvm 0)
  obtain ⟨F, hF, e, he, H⟩ := h K hK (lo * l) (Λ * m) (by positivity) (mul_le_mul hΛ hlm hl.le (hlo.le.trans hΛ))
  refine ⟨F, hF, e, he, fun w hw hwl hwΛ => ?_⟩
  rw [weylMet_mul hE hv hpos hw fun x => hlo.trans_le (hwl x)]
  exact H _ (hw.mul hv) (fun x => mul_le_mul (hwl x) (hvl x) hl.le (hlo.le.trans (hwl x))) fun x => mul_le_mul (hwΛ x) (hvm x) (hpos x).le (hlo.le.trans hΛ)

end StrongConfluence.Cpt
