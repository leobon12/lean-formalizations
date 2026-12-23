import NonposCharge.Defs.S09
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Lemma 9.2 (`lem:locreg`), parts (a) and (b)

Paths of a locally regular metric: separation from (r1), the parametrization by length, limits of `1`-Lipschitz paths.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

theorem exists_obox_sub {ε : ℝ} (hε : 0 < ε) :
    ∃ ϱ : ℝ, 0 < ϱ ∧ ∀ x y : Space d, y ∈ obox x ϱ → dist y x < ε := by
  have hc : UniformContinuous fun y : Fin d → ℝ => (WithLp.toLp 2 y : Space d) := PiLp.uniformContinuous_toLp 2 _
  obtain ⟨ϱ, hϱ, h⟩ := Metric.uniformContinuous_iff.1 hc ε hε
  refine ⟨ϱ, hϱ, fun x y hy => ?_⟩
  exact @h (WithLp.ofLp y) (WithLp.ofLp x) ((dist_pi_lt_iff hϱ).2 fun i => hy i)

theorem le_dist_of_notMem_obox {x y : Space d} {ϱ : ℝ} (h : y ∉ obox x ϱ) : ϱ ≤ dist y x := by
  obtain ⟨i, hi⟩ : ∃ i, ϱ ≤ |y i - x i| := by
    by_contra h'
    exact h fun i => not_le.1 fun h'' => h' ⟨i, h''⟩
  rw [dist_eq_norm]
  have h := PiLp.norm_apply_le (y - x) i
  simp only [Real.norm_eq_abs, PiLp.sub_apply] at h
  exact hi.trans h

/-- (r1) as a separation property, uniform for base points in a compact set. -/
theorem exists_sep {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {V : Set (Space d)} (hV : IsCompact V)
    {ε : ℝ} (hε : 0 < ε) : ∃ m : ℝ≥0∞, 0 < m ∧ ∀ x ∈ V, ∀ y, D (x, y) < m → dist y x < ε := by
  obtain ⟨ϱ, hϱ, h⟩ := exists_obox_sub (d := d) hε
  refine ⟨_, hD.escape_pos V hV ϱ hϱ, fun x hx y hy => h x y ?_⟩
  by_contra hy'
  exact absurd hy (not_lt.2 ((iInf₂_le x hx).trans (iInf₂_le y hy')))

/-- `D(P(s),P(s')) ≤ |s-s'|` is the Lipschitz condition for the topology of `D`. -/
theorem lip_iff {D : ExtMetric (Space d)} {P : ℝ → Space d} {S : Set ℝ} :
    LipschitzOnWith 1 (D.pt ∘ P) S ↔ ∀ s ∈ S, ∀ s' ∈ S, D (P s, P s') ≤ ENNReal.ofReal |s - s'| := by
  constructor
  · intro h s hs s' hs'
    have h1 := h hs hs'
    rw [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq] at h1
    exact h1
  · intro h s hs s' hs'
    rw [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]
    exact h s hs s' hs'

theorem len_le_of_lip {D : ExtMetric (Space d)} {P : ℝ → Space d} {a b : ℝ}
    (h : LipschitzOnWith 1 (D.pt ∘ P) (Icc a b)) : D.len P a b ≤ ENNReal.ofReal (b - a) := by
  have h1 := h.comp_eVariationOn_le (g := id) (s := Icc a b) (mapsTo_id _)
  rwa [eVariationOn_id_Icc, ENNReal.coe_one, one_mul] at h1

theorem isCurve_continuousOn {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {P : ℝ → Space d} {a b : ℝ}
    (hP : D.IsCurve P a b) : ContinuousOn P (Icc a b) :=
  hD.continuous_val.comp_continuousOn hP.2

/-- **Lemma 9.2(a)**, the parametrization by length (for every extended metric). -/
theorem exists_length_param (D : ExtMetric (Space d)) {P : ℝ → Space d} {a b : ℝ} (hP : D.IsCurve P a b)
    (hL : D.len P a b ≠ ∞) : ∃ (Q : ℝ → Space d) (σ : ℝ → ℝ), D.IsCurve Q 0 (D.len P a b).toReal ∧
        MonotoneOn σ (Icc a b) ∧ σ '' Icc a b = Icc 0 (D.len P a b).toReal ∧ EqOn P (Q ∘ σ) (Icc a b) ∧
        ∀ s s' : ℝ, 0 ≤ s → s ≤ s' → s' ≤ (D.len P a b).toReal → D.len Q s s' = ENNReal.ofReal (s' - s) := by
  refine ⟨D.val ∘ lengthParam (D.pt ∘ P) a b, variationOnFromTo (D.pt ∘ P) (Icc a b) a,
    ⟨ENNReal.toReal_nonneg, (lipschitzOnWith_lengthParam hP.1 hP.2 hL).continuousOn⟩, ?_,
    variationOnFromTo_image_Icc hP.1 hP.2 hL, fun t ht => ?_, fun s s' h0 h1 h2 => ?_⟩
  · have hbv : BoundedVariationOn (D.pt ∘ P) (Icc a b) := hL
    exact variationOnFromTo.monotoneOn hbv.locallyBoundedVariationOn (left_mem_Icc.2 hP.1)
  · exact (congrArg D.val (lengthParam_variationOnFromTo (P := D.pt ∘ P) hL ht)).symm
  · exact curveLength_of_hasUnitSpeedOn (hasUnitSpeedOn_lengthParam hP.1 hP.2 hL) ⟨h0, h1.trans h2⟩
      ⟨h0.trans h1, h2⟩

/-- A local bound `D(Q(s),Q(s')) ≤ |s-s'|` on an interval is a global one. -/
theorem lip_of_local {D : ExtMetric (Space d)} {Q : ℝ → Space d} {a b : ℝ} {r : ℝ≥0∞} (hr : 0 < r)
    (h : ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, ENNReal.ofReal |s - s'| < r → D (Q s, Q s') ≤ ENNReal.ofReal |s - s'|) :
    ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, D (Q s, Q s') ≤ ENNReal.ofReal |s - s'| := by
  have key : ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, s ≤ s' → D (Q s, Q s') ≤ ENNReal.ofReal |s - s'| := by
    intro s hs s' hs' hss
    obtain ⟨δ, hδ, hδr⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < r := by
      obtain ⟨q, hq0, hq⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hr
      exact ⟨q, by exact_mod_cast hq0, by rwa [ENNReal.ofReal_coe_nnreal]⟩
    obtain ⟨N, hN, hNδ⟩ := exists_uniform_fine hss hδ
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    set η := (s' - s) / N with hη
    have hη0 : 0 ≤ η := div_nonneg (sub_nonneg.2 hss) hN'.le
    have hNη : (N : ℝ) * η = s' - s := by rw [hη]; field_simp
    set u : ℕ → ℝ := fun k => s + k * η with hu
    have hmem : ∀ k ≤ N, u k ∈ Icc a b := fun k hk => by
      have hk' : (k : ℝ) ≤ N := by exact_mod_cast hk
      have h1 : (k : ℝ) * η ≤ N * η := mul_le_mul_of_nonneg_right hk' hη0
      have h2 : 0 ≤ (k : ℝ) * η := by positivity
      constructor
      · change a ≤ s + k * η; linarith [hs.1]
      · change s + k * η ≤ b; linarith [hs'.2]
    have h1 := edist_le_range_sum_edist (fun k => D.pt (Q (u k))) N
    have h2 : ∀ k ∈ Finset.range N, edist (D.pt (Q (u k))) (D.pt (Q (u (k + 1)))) ≤ ENNReal.ofReal η := by
      intro k hk
      have hk' := Finset.mem_range.1 hk
      have he : |u k - u (k + 1)| = η := by
        have : u k - u (k + 1) = -η := by simp only [hu]; push_cast; ring
        rw [this, abs_neg, abs_of_nonneg hη0]
      have h3 := h (u k) (hmem k hk'.le) (u (k + 1)) (hmem _ hk')
      rw [he] at h3
      exact h3 ((ENNReal.ofReal_le_ofReal hNδ.le).trans_lt hδr)
    have h3 := h1.trans (Finset.sum_le_sum h2)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hN'.le,
      hNη] at h3
    have e0 : u 0 = s := by simp [hu]
    have eN : u N = s' := by simp only [hu]; linarith
    simp only [e0, eN] at h3
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hss)]
    exact h3
  intro s hs s' hs'
  rcases le_total s s' with h1 | h1
  · exact key s hs s' hs' h1
  · rw [D.comm, abs_sub_comm]; exact key s' hs' s hs h1

/-- **Lemma 9.2(b)**: limits of paths in a compact set. -/
theorem limit_paths {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {F : Set (Space d)} (hF : IsCompact F)
    (P : ℕ → ℝ → Space d) (l : ℕ → ℝ) (l₀ : ℝ) (hl : ∀ n, 0 ≤ l n) (hPF : ∀ n, MapsTo (P n) (Icc 0 (l n)) F)
    (hP : ∀ n, ∀ s ∈ Icc 0 (l n), ∀ s' ∈ Icc 0 (l n), D (P n s, P n s') ≤ ENNReal.ofReal |s - s'|)
    (hlim : Tendsto l atTop (𝓝 l₀)) : ∃ (φ : ℕ → ℕ) (Q : ℝ → Space d), StrictMono φ ∧
        TendstoUniformlyOn (fun n s => P (φ n) (min s (l (φ n)))) Q atTop (Icc 0 l₀) ∧
        (∀ s ∈ Icc 0 l₀, ∀ s' ∈ Icc 0 l₀, D (Q s, Q s') ≤ ENNReal.ofReal |s - s'|) ∧
        Tendsto (fun n => P (φ n) (l (φ n))) atTop (𝓝 (Q l₀)) ∧ D.len Q 0 l₀ ≤ ENNReal.ofReal l₀ := by
  have hl₀ : 0 ≤ l₀ := ge_of_tendsto' hlim hl
  have hmin : ∀ n, ∀ s : ℝ, 0 ≤ s → min s (l n) ∈ Icc 0 (l n) := fun n s hs => ⟨le_min hs (hl n), min_le_right _ _⟩
  have habs : ∀ (n : ℕ) (s s' : ℝ), |min s (l n) - min s' (l n)| ≤ |s - s'| := fun n s s' =>
    (abs_min_sub_min_le_max _ _ _ _).trans (by rw [sub_self, abs_zero]; exact max_le le_rfl (abs_nonneg _))
  let S := Icc (0 : ℝ) l₀
  have hcont : ∀ n, Continuous fun s : S => P n (min s (l n)) := fun n => by
    have h1 : ContinuousOn (P n) (Icc 0 (l n)) := isCurve_continuousOn hD ⟨hl n, (lip_iff.2 (hP n)).continuousOn⟩
    exact h1.comp_continuous (continuous_subtype_val.min continuous_const) fun s => hmin n s s.2.1
  let p : ℕ → BoundedContinuousFunction S (Space d) := fun n => BoundedContinuousFunction.mkOfCompact ⟨_, hcont n⟩
  have hp : ∀ n (s : S), p n s = P n (min s (l n)) := fun n s => rfl
  have hequi : Equicontinuous ((↑) : range p → S → Space d) := by
    intro s
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨m, hm, hsep⟩ := exists_sep hD hF hε
    obtain ⟨q, hq0, hq⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hm
    refine ⟨q, by exact_mod_cast hq0, fun t ht f => ?_⟩
    obtain ⟨n, hn⟩ := f.2
    rw [← hn]
    change dist (P n (min s (l n))) (P n (min t (l n))) < ε
    refine hsep _ (hPF n (hmin n t t.2.1)) _ (((hP n _ (hmin n t t.2.1) _ (hmin n s s.2.1)).trans
      (ENNReal.ofReal_le_ofReal (habs n t s))).trans_lt (lt_of_le_of_lt ?_ hq))
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ht.le
  have hcomp : IsCompact (closure (range p)) := BoundedContinuousFunction.arzela_ascoli F hF _ (by
    rintro f t ⟨n, rfl⟩
    exact hPF n (hmin n t t.2.1)) hequi
  obtain ⟨q, -, φ, hφ, hq⟩ := hcomp.tendsto_subseq fun n => subset_closure (mem_range_self n)
  let Q : ℝ → Space d := fun s => q (projIcc 0 l₀ hl₀ s)
  have hQ : ∀ s (hs : s ∈ Icc 0 l₀), Q s = q ⟨s, hs⟩ := fun s hs => by
    change q _ = _; rw [projIcc_of_mem hl₀ hs]
  have hunif : TendstoUniformlyOn (fun n s => P (φ n) (min s (l (φ n)))) Q atTop (Icc 0 l₀) := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.1 hq ε hε] with n hn s hs
    rw [hQ s hs, dist_comm]
    exact (BoundedContinuousFunction.dist_coe_le_dist (f := p (φ n)) (g := q) ⟨s, hs⟩).trans_lt hn
  have hlφ : Tendsto (fun n => l (φ n)) atTop (𝓝 l₀) := hlim.comp hφ.tendsto_atTop
  have hQF : ∀ s ∈ Icc 0 l₀, Q s ∈ F := fun s hs =>
    hF.isClosed.mem_of_tendsto (hunif.tendsto_at hs) (Eventually.of_forall fun n => hPF _ (hmin _ s hs.1))
  have hlip : ∀ s ∈ Icc 0 l₀, ∀ s' ∈ Icc 0 l₀, D (Q s, Q s') ≤ ENNReal.ofReal |s - s'| := by
    obtain ⟨r, hr, hlsc⟩ := hD.lsc_below F hF
    refine lip_of_local hr fun s hs s' hs' hss => ?_
    have h1 : liminf (fun n => D (P (φ n) (min s (l (φ n))), P (φ n) (min s' (l (φ n))))) atTop ≤
        ENNReal.ofReal |s - s'| := liminf_le_of_frequently_le' (Frequently.of_forall fun n =>
      (hP _ _ (hmin _ s hs.1) _ (hmin _ s' hs'.1)).trans (ENNReal.ofReal_le_ofReal (habs _ _ _)))
    exact (hlsc _ _ _ _ (fun n => hPF _ (hmin _ s hs.1)) (fun n => hPF _ (hmin _ s' hs'.1)) (hQF s hs) (hQF s' hs')
      (hunif.tendsto_at hs) (hunif.tendsto_at hs') (h1.trans_lt hss)).trans h1
  refine ⟨φ, Q, hφ, hunif, hlip, ?_, ?_⟩
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨m, hm, hsep⟩ := exists_sep hD hF (half_pos hε)
    have h1 : Tendsto (fun n => ENNReal.ofReal |min l₀ (l (φ n)) - l (φ n)|) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n => |min l₀ (l (φ n)) - l (φ n)|) atTop (𝓝 |min l₀ l₀ - l₀|) :=
        ((tendsto_const_nhds.min hlφ).sub hlφ).abs
      rw [min_self, sub_self, abs_zero] at h2
      simpa using ENNReal.tendsto_ofReal h2
    filter_upwards [h1.eventually (gt_mem_nhds hm),
      Metric.tendsto_nhds.1 (hunif.tendsto_at (right_mem_Icc.2 hl₀)) (ε / 2) (half_pos hε)] with n hn1 hn2
    have h3 := hsep _ (hPF _ (hmin (φ n) l₀ hl₀)) _ ((hP _ _ (hmin _ l₀ hl₀) _ (right_mem_Icc.2 (hl _))).trans_lt hn1)
    linarith [dist_triangle (P (φ n) (l (φ n))) (P (φ n) (min l₀ (l (φ n)))) (Q l₀)]
  · have h1 := len_le_of_lip (lip_iff.2 hlip)
    rwa [sub_zero] at h1

end NonposCharge.Proofs
