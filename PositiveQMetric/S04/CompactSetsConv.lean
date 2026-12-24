import PositiveQMetric.S04.CompactSets
import PositiveQMetric.S04.Discharges

/-!
# SV-04.11 for compact sets in the convolution model

Proposition 4.4, paper p. 21, source text lines 1084–1112
("cutoff invariance": Lemma 2.6 only on bounded shell/competitor domains).

* `setDistQuantile_upper_in`: the sharp upper bound of `setDistQuantile_upper` holds for the
  distance restricted to any open connected `V` containing `K₁ ∪ K₂` and the fixed ball
  `B̄(p₁, 4√d|p₂-p₁|)` (which contains every mapped competitor domain of the proof).
* `stationary_setDistQuantile_annularQ_limit`: for disjoint compact `K₁, K₂` with nonempty
  interiors, every fixed lower quantile of the unrestricted convolution distance
  `D_n(K₁,K₂)` is `2^{-(1-ξQ_a)n+o(n)}`, with no named input. Lower bound: shells around a
  cover of `K₁` (localized crossings, convolution annuli of SV-04.11). Upper bound: the
  unrestricted distance is at most the distance restricted to a large open cube `V`, a
  `|ξ|`-log-Lipschitz functional of the field on `V̄`, whose convolution quantile is within
  `e^{O(√(n+1))}` of the sharp one (Lemma 2.6 on `V̄`), bounded by `setDistQuantile_upper_in`.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open HigherDimLFPP HigherDimLFPP.Conc HigherDimLQGMetric HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (cbox obox obox_subset_cbox isOpen_obox isClosed_cbox convex_obox)

namespace PositiveQMetric

/-- Lower quantile of the distance between two sets restricted to `V`. -/
def setDistQuantileIn {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ξ : ℝ)
    (Y : ℕ → Space d → Ω → ℝ) (V K₁ K₂ : Set (Space d)) (u : ℝ) (n : ℕ) : ℝ :=
  LQGMetric.lowerQuantile (P.map fun ω => lfppSetDist ξ (fun z => Y n z ω) V K₁ K₂)
    (ENNReal.ofReal u)

/-- Domination by a similar bounded-domain distance, inside a domain `V`. -/
theorem setDist_le_sim_in {d : ℕ} {ξ : ℝ} {φ : Space d → ℝ} (hφ : Continuous φ)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (x₀ : Space d) {r : ℝ} (hr : 0 < r)
    {K₁ K₂ A B V : Set (Space d)} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hA3 : A ⊆ obox 0 3) (hB3 : B ⊆ obox 0 3)
    (hAK : (fun z => x₀ + r • O z) '' A ⊆ K₁) (hBK : (fun z => x₀ + r • O z) '' B ⊆ K₂)
    (hV : (fun z => x₀ + r • O z) '' obox 0 3 ⊆ V) :
    lfppSetDist ξ φ V K₁ K₂ ≤
      r * lfppSetDist ξ (fun z => φ (x₀ + r • O z)) (obox 0 3) A B := by
  rw [← lfppSetDist_sim O x₀ ξ φ hr (obox 0 3) A B]
  have hconv := convex_sim_image O x₀ r (convex_obox (0 : Space d) 3)
  apply le_lfppSetDist (hAne.image _) (hBne.image _)
  intro x hx y hy
  have hxV : x ∈ (fun z => x₀ + r • O z) '' obox 0 3 := image_mono hA3 hx
  have hyV : y ∈ (fun z => x₀ + r • O z) '' obox 0 3 := image_mono hB3 hy
  exact (lfppSetDist_le (V := V) (hAK hx) (hBK hy)).trans
    (lfppDistOn_mono hV (PcwJoined.of_convex hconv hxV hyV))

/-- The upper half of SV-04.11 for compact sets, for the distance restricted to `V`. -/
theorem setDistQuantile_upper_in {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ)
    {K₁ K₂ : Set (Space d)} (hK₁ : IsCompact K₁) (hK₂ : IsClosed K₂) (hdisj : Disjoint K₁ K₂)
    {p₁ p₂ : Space d} {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hK₁i : cbox p₁ ε₁ ⊆ K₁) (hK₂i : cbox p₂ ε₂ ⊆ K₂)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    {Y : ℕ → Space d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y)
    {V : Set (Space d)} (hVo : IsOpen V) (hVc : IsPreconnected V) (hK₁V : K₁ ⊆ V)
    (hK₂V : K₂ ⊆ V)
    (hVball : Metric.closedBall p₁ (4 * Real.sqrt d * ‖p₂ - p₁‖) ⊆ V) :
    ∃ up : ℕ → ℝ, Tendsto (fun n : ℕ => up n / Real.log 2 / n) atTop
        (𝓝 (-(1 - ξ * annularQ K ξ))) ∧
      ∀ n : ℕ, 1 ≤ n → Real.log (setDistQuantileIn P ξ Y V K₁ K₂ u n) ≤ up n := by
  have hd0 : 0 < d := by omega
  haveI : NeZero d := ⟨by omega⟩
  have hW := hY.whiteNoise
  haveI : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hp₁ : p₁ ∈ K₁ := hK₁i (fun i => by simp [hε₁.le])
  have hp₂ : p₂ ∈ K₂ := hK₂i (fun i => by simp [hε₂.le])
  have hne : p₁ ≠ p₂ := fun h => hdisj.ne_of_mem hp₁ hp₂ h
  set Dp := ‖p₂ - p₁‖ with hDpdef
  have hDp : 0 < Dp := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  set ε : ℝ := min (1 / 4 : ℝ) (min ε₁ ε₂ / (Real.sqrt d * Dp + 1)) with hεdef
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε14 : ε ≤ 1 / 4 := min_le_left _ _
  have hεm : Real.sqrt d * Dp * ε ≤ min ε₁ ε₂ := by
    have h1 : ε ≤ min ε₁ ε₂ / (Real.sqrt d * Dp + 1) := min_le_right _ _
    have h2 : (Real.sqrt d * Dp + 1) * ε ≤ min ε₁ ε₂ := by
      rw [le_div_iff₀ (by positivity)] at h1; linarith
    nlinarith
  -- finite covers of the two reference spheres
  have hL1 : IsCompact (lsph (0 : Space d) 1) := (isCompact_cbox 0 1).diff (isOpen_obox 0 1)
  have hL2 : IsCompact (lsph (0 : Space d) 2) := (isCompact_cbox 0 2).diff (isOpen_obox 0 2)
  obtain ⟨t₁, ht₁K, hcov₁⟩ := hL1.elim_nhds_subcover (fun a => obox a ε)
    (fun a _ => (isOpen_obox a ε).mem_nhds (fun i => by simp [hε]))
  obtain ⟨t₂, ht₂K, hcov₂⟩ := hL2.elim_nhds_subcover (fun a => obox a ε)
    (fun a _ => (isOpen_obox a ε).mem_nhds (fun i => by simp [hε]))
  let pairs : Finset (Space d × Space d) := t₁ ×ˢ t₂
  have ht₁ : t₁.Nonempty := by
    obtain ⟨x, hx⟩ := lsph_nonempty hd0 (0 : Space d) zero_le_one
    obtain ⟨w, hw, -⟩ := mem_iUnion₂.mp (hcov₁ hx); exact ⟨w, hw⟩
  have ht₂ : t₂.Nonempty := by
    obtain ⟨x, hx⟩ := lsph_nonempty hd0 (0 : Space d) (by norm_num : (0 : ℝ) ≤ 2)
    obtain ⟨w, hw, -⟩ := mem_iUnion₂.mp (hcov₂ hx); exact ⟨w, hw⟩
  have hpne : pairs.Nonempty := ht₁.product ht₂
  set J : ℕ := pairs.card with hJdef
  have hJ : 0 < J := Finset.card_pos.mpr hpne
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  -- per pair data
  let lam : Space d × Space d → ℝ := fun pr => Dp / ‖pr.2 - pr.1‖
  let vv : Space d × Space d → Space d := fun pr => lam pr • (pr.2 - pr.1)
  let O : Space d × Space d → (Space d ≃ₗᵢ[ℝ] Space d) := fun pr =>
    Submodule.reflection (ℝ ∙ (vv pr - (p₂ - p₁)))ᗮ
  let x₀ : Space d × Space d → Space d := fun pr => p₁ - lam pr • O pr pr.1
  let Φ : Space d × Space d → (Space d → ℝ) → ℝ := fun pr φ =>
    lfppSetDist ξ φ (obox 0 3) (cbox pr.1 ε) (cbox pr.2 ε)
  have hfacts : ∀ pr ∈ pairs, 1 ≤ ‖pr.2 - pr.1‖ ∧ (∃ i, 1 ≤ |pr.2 i - pr.1 i|) ∧
      pr.1 ∈ lsph (0 : Space d) 1 ∧ pr.2 ∈ lsph (0 : Space d) 2 := by
    intro pr hpr
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpr
    have ha := ht₁K _ h1
    have hb := ht₂K _ h2
    obtain ⟨i, hi⟩ := pair_separation ha hb
    refine ⟨hi.trans ?_, ⟨i, hi⟩, ha, hb⟩
    simpa using PiLp.norm_apply_le (pr.2 - pr.1) i
  have hlam : ∀ pr ∈ pairs, 0 < lam pr ∧ lam pr ≤ Dp := by
    intro pr hpr
    have h1 := (hfacts pr hpr).1
    refine ⟨div_pos hDp (by linarith), ?_⟩
    exact div_le_self hDp.le h1
  have hO : ∀ pr ∈ pairs, O pr (vv pr) = p₂ - p₁ := by
    intro pr hpr
    apply Submodule.reflection_sub
    have h1 := (hfacts pr hpr).1
    simp only [vv, lam, norm_smul, Real.norm_eq_abs, abs_div, abs_norm, ← hDpdef]
    rw [abs_of_pos hDp]
    field_simp
  -- the similarity maps the small cubes into `K₁, K₂`
  have hS1 : ∀ pr ∈ pairs, ∀ z, (x₀ pr + lam pr • O pr z) - p₁ = lam pr • O pr (z - pr.1) := by
    intro pr _ z
    simp only [x₀, map_sub, smul_sub]; abel
  have hS2 : ∀ pr ∈ pairs, ∀ z, (x₀ pr + lam pr • O pr z) - p₂ = lam pr • O pr (z - pr.2) := by
    intro pr hpr z
    have h := hO pr hpr
    simp only [vv, map_smul] at h
    have h' : p₂ = p₁ + (lam pr • O pr pr.2 - lam pr • O pr pr.1) := by
      rw [← smul_sub, ← map_sub, h]; abel
    simp only [x₀, map_sub, smul_sub]
    rw [h']; abel
  have himg : ∀ pr ∈ pairs, ∀ (c : Space d) (z : Space d), z ∈ cbox c ε →
      ‖lam pr • O pr (z - c)‖ ≤ min ε₁ ε₂ := by
    intro pr hpr c z hz
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hlam pr hpr).1, LinearIsometryEquiv.norm_map]
    have hn := HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le (x := z) (y := c) (s := ε)
      (fun i => hz i)
    calc lam pr * ‖z - c‖ ≤ Dp * (Real.sqrt d * ε) :=
          mul_le_mul (hlam pr hpr).2 hn (norm_nonneg _) hDp.le
      _ = Real.sqrt d * Dp * ε := by ring
      _ ≤ min ε₁ ε₂ := hεm
  have hK1 : ∀ pr ∈ pairs, (fun z => x₀ pr + lam pr • O pr z) '' cbox pr.1 ε ⊆ K₁ := by
    rintro pr hpr _ ⟨z, hz, rfl⟩
    apply hK₁i
    intro i
    have h := himg pr hpr pr.1 z hz
    rw [← hS1 pr hpr z] at h
    have := PiLp.norm_apply_le (x₀ pr + lam pr • O pr z - p₁) i
    simp only [Real.norm_eq_abs, PiLp.sub_apply] at this
    exact this.trans (h.trans (min_le_left _ _))
  have hK2 : ∀ pr ∈ pairs, (fun z => x₀ pr + lam pr • O pr z) '' cbox pr.2 ε ⊆ K₂ := by
    rintro pr hpr _ ⟨z, hz, rfl⟩
    apply hK₂i
    intro i
    have h := himg pr hpr pr.2 z hz
    rw [← hS2 pr hpr z] at h
    have := PiLp.norm_apply_le (x₀ pr + lam pr • O pr z - p₂) i
    simp only [Real.norm_eq_abs, PiLp.sub_apply] at this
    exact this.trans (h.trans (min_le_right _ _))
  have hsub3 : ∀ pr ∈ pairs, cbox pr.1 ε ⊆ obox (0 : Space d) 3 ∧ cbox pr.2 ε ⊆ obox 0 3 := by
    intro pr hpr
    obtain ⟨-, -, ha, hb⟩ := hfacts pr hpr
    constructor
    · intro z hz i
      have h1 := abs_le.mp (hz i)
      have h2 : |pr.1 i| ≤ 1 := by simpa using ha.1 i
      have h3 := abs_le.mp h2
      simp only [PiLp.zero_apply, sub_zero]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · intro z hz i
      have h1 := abs_le.mp (hz i)
      have h2 : |pr.2 i| ≤ 2 := by simpa using hb.1 i
      have h3 := abs_le.mp h2
      simp only [PiLp.zero_apply, sub_zero]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hdisjab : ∀ pr ∈ pairs, Disjoint (cbox pr.1 ε) (cbox pr.2 ε) := by
    intro pr hpr
    obtain ⟨-, ⟨i, hi⟩, -, -⟩ := hfacts pr hpr
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have h1 := abs_le.mp (hz1 i)
    have h2 := abs_le.mp (hz2 i)
    have h3 : |pr.2 i - pr.1 i| ≤ 2 * ε := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hposΦ : ∀ pr ∈ pairs, ∀ φ : Space d → ℝ, Continuous φ → 0 < Φ pr φ := by
    intro pr hpr φ hφ
    exact lfppSetDist_pos hφ (isCompact_cbox pr.1 ε) ⟨pr.1, fun i => by simp [hε.le]⟩
      (isClosed_cbox pr.2 ε) ⟨pr.2, fun i => by simp [hε.le]⟩ (hdisjab pr hpr)
      (fun x hx y hy => PcwJoined.of_convex (convex_obox 0 3) ((hsub3 pr hpr).1 hx)
        ((hsub3 pr hpr).2 hy))
  have hLipΦ : ∀ pr : Space d × Space d,
      IsSupLipschitzOn (cbox (0 : Space d) 3) |ξ| fun φ => Real.log (Φ pr φ) := fun pr =>
    isSupLipschitzOn_log_lfppSetDist ξ (obox_subset_cbox 0 3) _ _
  -- similarity windows, one constant per pair
  have hwin : ∀ pr ∈ pairs, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      |Real.log (LQGMetric.lowerQuantile
          (P.map fun ω => Φ pr fun z => Y n (x₀ pr + lam pr • O pr z) ω) (ENNReal.ofReal u)) -
        Real.log (LQGMetric.lowerQuantile
          (P.map fun ω => Φ pr fun z => Y n z ω) (ENNReal.ofReal u))| ≤
        C * Real.sqrt ((n : ℝ) + 1) := by
    intro pr hpr
    obtain ⟨C, hC, h⟩ := sim_functional_log_window hd K hξ (O pr) (hlam pr hpr).1
      (by norm_num : (0 : ℝ) < 3) (Φ pr) (hLipΦ pr) (hposΦ pr hpr) hu0 hu1
    exact ⟨C, hC, fun n hn => h (x₀ pr) hY n hn⟩
  choose! Cw hCw hCwb using hwin
  set Cmax := pairs.sup' hpne Cw with hCmax
  have hCmax0 : 0 ≤ Cmax := (hCw _ hpne.choose_spec).le.trans (Finset.le_sup' Cw hpne.choose_spec)
  -- the level change constant
  let v : ℝ := 1 / (4 * J)
  have hv0 : 0 < v := by dsimp [v]; positivity
  have hv1 : v < 1 := by
    dsimp [v]; rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    linarith
  let Clev : ℝ := (quantileConst u + quantileConst v) * ξ * Real.sqrt (Real.log 2)
  have hClev : 0 ≤ Clev := by
    have := quantileConst_nonneg u
    have := quantileConst_nonneg v
    dsimp [Clev]; positivity
  let Ctot : ℝ := Cmax + Clev
  have hCtot : 0 ≤ Ctot := add_nonneg hCmax0 hClev
  refine ⟨fun n => Real.log (crossingMedian P ξ Y n) + Real.log 2 + Real.log Dp +
    Ctot * Real.sqrt ((n : ℝ) + 1), ?_, ?_⟩
  · refine normalized_limit_of_sqrt_log_error (a := fun n => Real.log (crossingMedian P ξ Y n))
      (C := |Real.log 2| + |Real.log Dp| + Ctot) (fun n => ?_) ?_
    · have hs1 : 1 ≤ Real.sqrt ((n : ℝ) + 1) := by
        simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (n : ℝ) + 1 by
          have := Nat.cast_nonneg (α := ℝ) n; linarith)
      have he : Real.log (crossingMedian P ξ Y n) + Real.log 2 + Real.log Dp +
          Ctot * Real.sqrt ((n : ℝ) + 1) - Real.log (crossingMedian P ξ Y n) =
          Real.log 2 + Real.log Dp + Ctot * Real.sqrt ((n : ℝ) + 1) := by ring
      change |Real.log (crossingMedian P ξ Y n) + Real.log 2 + Real.log Dp +
          Ctot * Real.sqrt ((n : ℝ) + 1) - Real.log (crossingMedian P ξ Y n)| ≤ _
      rw [he]
      refine (abs_add_le _ _).trans ?_
      refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ Ctot * Real.sqrt ((n : ℝ) + 1))]
      nlinarith [abs_nonneg (Real.log 2), abs_nonneg (Real.log Dp)]
    · exact crossingQuantile_annularQ_limit hd K hξ (by norm_num) (by norm_num) hY
  · intro n hn
    have hc : ∀ ω, Continuous fun x => Y n x ω := (hY.band n).continuous
    have hmT : Measurable fun ω => lfppSetDist ξ (fun x => Y n x ω) V K₁ K₂ :=
      measurable_lfppSetDist (hY.band n).continuous (hY.band n).measurable hVo
        hVc hK₁V hK₂V ξ
    have hDpos : ∀ ω, 0 < lfppSetDist ξ (fun x => Y n x ω) V K₁ K₂ := fun ω =>
      lfppSetDist_pos (hc ω) hK₁ ⟨p₁, hp₁⟩ hK₂ ⟨p₂, hp₂⟩ hdisj
        (fun x hx y hy => pcwJoined_of_isPreconnected hVo hVc (hK₁V hx) (hK₂V hy))
    set ĉ := crossingMedian P ξ Y n with hĉdef
    have hĉ : 0 < ĉ := crossingQuantile_pos hd P ξ Y n (hY.band n).continuous
      (hY.band n).measurable (by norm_num) (by norm_num)
    have hmC := measurable_crossingDistance ξ Y n (hY.band n).continuous (hY.band n).measurable
    have hhalf : ENNReal.ofReal (1 / 2) ≤ P {ω | crossingDistance ξ Y n ω ≤ ĉ} := by
      have h := (LQGMetric.le_measure_Iic_iff_lowerQuantile_le
        (μ := P.map (crossingDistance ξ Y n)) (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2))
        (ENNReal.ofReal_lt_one.mpr (by norm_num : (1 / 2 : ℝ) < 1))).2 le_rfl
      rw [Measure.map_apply hmC measurableSet_Iic] at h
      exact h
    have hsubE : {ω | crossingDistance ξ Y n ω ≤ ĉ} ⊆
        ⋃ pr ∈ pairs, {ω | Φ pr (fun z => Y n z ω) < 2 * ĉ} := by
      intro ω hω
      have hlt : lfppSetDist ξ (fun z => Y n z ω) (obox 0 3) (lsph 0 1) (lsph 0 2) < 2 * ĉ :=
        lt_of_le_of_lt (shell_setDist_le_crossing hd0 ξ (hc ω))
          (lt_of_le_of_lt hω (by linarith))
      obtain ⟨x, hx, y, hy, hxy⟩ := exists_lfppDistOn_lt (lsph_nonempty hd0 0 zero_le_one)
        (lsph_nonempty hd0 0 (by norm_num)) hlt
      obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (hcov₁ hx)
      obtain ⟨b, hb, hyb⟩ := mem_iUnion₂.mp (hcov₂ hy)
      refine mem_iUnion₂.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩
      exact lt_of_le_of_lt (lfppSetDist_le (obox_subset_cbox a ε hxa)
        (obox_subset_cbox b ε hyb)) hxy
    have hmΦ : ∀ pr ∈ pairs, Measurable fun ω => Φ pr (fun z => Y n z ω) := fun pr hpr =>
      measurable_lfppSetDist (hY.band n).continuous (hY.band n).measurable (isOpen_obox 0 3)
        (convex_obox 0 3).isPreconnected (hsub3 pr hpr).1 (hsub3 pr hpr).2 ξ
    obtain ⟨pr, hpr, hgood⟩ : ∃ pr ∈ pairs, ENNReal.ofReal (1 / (2 * (J : ℝ))) ≤
        P {ω | Φ pr (fun z => Y n z ω) < 2 * ĉ} := by
      by_contra hcon
      push Not at hcon
      have hsum : P {ω | crossingDistance ξ Y n ω ≤ ĉ} ≤
          ∑ pr ∈ pairs, P {ω | Φ pr (fun z => Y n z ω) < 2 * ĉ} :=
        (measure_mono hsubE).trans (measure_biUnion_finset_le pairs _)
      have hlt : ∑ pr ∈ pairs, P {ω | Φ pr (fun z => Y n z ω) < 2 * ĉ} <
          ∑ _pr ∈ pairs, ENNReal.ofReal (1 / (2 * (J : ℝ))) :=
        ENNReal.sum_lt_sum_of_nonempty hpne hcon
      have heq : ∑ _pr ∈ pairs, ENNReal.ofReal (1 / (2 * (J : ℝ))) = ENNReal.ofReal (1 / 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← hJdef, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1; field_simp
      rw [heq] at hlt
      exact absurd (hhalf.trans hsum) (not_le.mpr hlt)
    have hqv : LQGMetric.lowerQuantile (P.map fun ω => Φ pr fun z => Y n z ω)
        (ENNReal.ofReal v) ≤ 2 * ĉ := by
      apply HigherDimLFPP.L33.lowerQuantile_le_of_le_on (hmΦ pr hpr)
        (ENNReal.ofReal_pos.mpr hv0) (ENNReal.ofReal_lt_one.mpr hv1)
        (G := {ω | Φ pr (fun z => Y n z ω) < 2 * ĉ}) (fun ω hω => le_of_lt hω)
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) hgood
      dsimp only [v]
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    -- level change for the selected pair
    let a : ℝ := (2 : ℝ)⁻¹ ^ n
    have ha : 0 < a := by positivity
    have ha1 : a < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have hband : IsBandVersion P W K.1 a 1 (Y n) := hY.band n
    have hlog : Real.log (1 / a) = (n : ℝ) * Real.log 2 := by
      dsimp only [a]; rw [one_div, ← inv_pow, inv_inv, Real.log_pow]
    have hsq : Real.sqrt ((n : ℝ) * Real.log 2) ≤
        Real.sqrt (Real.log 2) * Real.sqrt ((n : ℝ) + 1) := by
      rw [← Real.sqrt_mul (Real.log_nonneg (by norm_num))]
      apply Real.sqrt_le_sqrt
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
      nlinarith
    have hu' := abs_log_lowerQuantile_sub_integral_le_of_logLipschitz K.2 hW ha ha1 hband
      (isCompact_cbox (0 : Space d) 3) hξ.ne' (hLipΦ pr) (hposΦ pr hpr)
      (ENNReal.ofReal_pos.mpr hu0) (ENNReal.ofReal_lt_one.mpr hu1)
    have hv' := abs_log_lowerQuantile_sub_integral_le_of_logLipschitz K.2 hW ha ha1 hband
      (isCompact_cbox (0 : Space d) 3) hξ.ne' (hLipΦ pr) (hposΦ pr hpr)
      (ENNReal.ofReal_pos.mpr hv0) (ENNReal.ofReal_lt_one.mpr hv1)
    rw [hlog, ENNReal.toReal_ofReal hu0.le, abs_of_pos hξ] at hu'
    rw [hlog, ENNReal.toReal_ofReal hv0.le, abs_of_pos hξ] at hv'
    have hlev : Real.log (LQGMetric.lowerQuantile (P.map fun ω => Φ pr fun z => Y n z ω)
        (ENNReal.ofReal u)) ≤ Real.log (LQGMetric.lowerQuantile
          (P.map fun ω => Φ pr fun z => Y n z ω) (ENNReal.ofReal v)) +
          Clev * Real.sqrt ((n : ℝ) + 1) := by
      have h1 := (abs_le.mp hu').2
      have h2 := (abs_le.mp hv').1
      have hK : 0 ≤ (quantileConst u + quantileConst v) * ξ := by
        have := quantileConst_nonneg u
        have := quantileConst_nonneg v
        positivity
      have h3 : (quantileConst u + quantileConst v) * ξ * Real.sqrt ((n : ℝ) * Real.log 2) ≤
          Clev * Real.sqrt ((n : ℝ) + 1) := by
        calc (quantileConst u + quantileConst v) * ξ * Real.sqrt ((n : ℝ) * Real.log 2)
            ≤ (quantileConst u + quantileConst v) * ξ *
              (Real.sqrt (Real.log 2) * Real.sqrt ((n : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hsq hK
          _ = Clev * Real.sqrt ((n : ℝ) + 1) := by dsimp only [Clev]; ring
      nlinarith
    -- similarity window and domination
    have hsim := hCwb pr hpr n hn
    have hCwle : Cw pr ≤ Cmax := Finset.le_sup' Cw hpr
    have hcS : ∀ ω, Continuous fun z => Y n (x₀ pr + lam pr • O pr z) ω := fun ω =>
      (hc ω).comp (by
        have hO' : Continuous fun z => O pr z := (O pr).continuous
        fun_prop)
    have hmS : Measurable fun ω => Φ pr fun z => Y n (x₀ pr + lam pr • O pr z) ω :=
      measurable_lfppSetDist hcS (fun z => (hY.band n).measurable _) (isOpen_obox 0 3)
        (convex_obox 0 3).isPreconnected (hsub3 pr hpr).1 (hsub3 pr hpr).2 ξ
    have himV : (fun z => x₀ pr + lam pr • O pr z) '' obox 0 3 ⊆ V := by
      rintro _ ⟨z, hz, rfl⟩
      apply hVball
      rw [Metric.mem_closedBall, dist_eq_norm, hS1 pr hpr z, norm_smul, Real.norm_eq_abs,
        abs_of_pos (hlam pr hpr).1, LinearIsometryEquiv.norm_map]
      have hz3 : ‖z - 0‖ ≤ Real.sqrt d * 3 :=
        HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le (fun i => (abs_lt.mpr
          (by have := hz i; simp only [sub_zero] at this ⊢; exact abs_lt.mp this)).le)
      have ha1 : ‖pr.1 - 0‖ ≤ Real.sqrt d * 1 :=
        HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le (fun i => by
          have := ((hfacts pr hpr).2.2.1).1 i
          simpa using this)
      rw [sub_zero] at hz3 ha1
      have htri : ‖z - pr.1‖ ≤ 4 * Real.sqrt d := by
        have := norm_sub_le z pr.1
        linarith
      calc lam pr * ‖z - pr.1‖ ≤ ‖p₂ - p₁‖ * (4 * Real.sqrt d) :=
            mul_le_mul (hlam pr hpr).2 htri (norm_nonneg _) (norm_nonneg _)
        _ = 4 * Real.sqrt d * ‖p₂ - p₁‖ := by ring
    have hdom : ∀ ω, lfppSetDist ξ (fun x => Y n x ω) V K₁ K₂ ≤
        lam pr * Φ pr (fun z => Y n (x₀ pr + lam pr • O pr z) ω) := fun ω =>
      setDist_le_sim_in (hc ω) (O pr) (x₀ pr) (hlam pr hpr).1
        ⟨pr.1, fun i => by simp [hε.le]⟩ ⟨pr.2, fun i => by simp [hε.le]⟩
        (hsub3 pr hpr).1 (hsub3 pr hpr).2 (hK1 pr hpr) (hK2 pr hpr) himV
    have hq := lowerQuantile_le_mul_of_le (P := P) hmT hmS (hlam pr hpr).1 hdom
      (ENNReal.ofReal_pos.mpr hu0) (ENNReal.ofReal_lt_one.mpr hu1)
    have hqD : 0 < setDistQuantileIn P ξ Y V K₁ K₂ u n :=
      lowerQuantile_map_pos hmT.aemeasurable (ae_of_all _ hDpos)
        (ENNReal.ofReal_pos.mpr hu0) (ENNReal.ofReal_lt_one.mpr hu1)
    have hqS : 0 < LQGMetric.lowerQuantile
        (P.map fun ω => Φ pr fun z => Y n (x₀ pr + lam pr • O pr z) ω) (ENNReal.ofReal u) :=
      lowerQuantile_map_pos hmS.aemeasurable (ae_of_all _ fun ω => hposΦ pr hpr _ (hcS ω))
        (ENNReal.ofReal_pos.mpr hu0) (ENNReal.ofReal_lt_one.mpr hu1)
    have hqv0 : 0 < LQGMetric.lowerQuantile (P.map fun ω => Φ pr fun z => Y n z ω)
        (ENNReal.ofReal v) :=
      lowerQuantile_map_pos (hmΦ pr hpr).aemeasurable (ae_of_all _ fun ω => hposΦ pr hpr _ (hc ω))
        (ENNReal.ofReal_pos.mpr hv0) (ENNReal.ofReal_lt_one.mpr hv1)
    have hl1 := Real.log_le_log hqD hq
    rw [Real.log_mul (hlam pr hpr).1.ne' hqS.ne'] at hl1
    have hl2 := Real.log_le_log (hlam pr hpr).1 (hlam pr hpr).2
    have hl3 := Real.log_le_log hqv0 hqv
    rw [Real.log_mul (by norm_num) hĉ.ne'] at hl3
    have hsim' := (abs_le.mp hsim).2
    have hs0 : 0 ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_nonneg _
    have hCw' : Cw pr * Real.sqrt ((n : ℝ) + 1) ≤ Cmax * Real.sqrt ((n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hCwle hs0
    have hexp : (Cmax + Clev) * Real.sqrt ((n : ℝ) + 1) =
        Cmax * Real.sqrt ((n : ℝ) + 1) + Clev * Real.sqrt ((n : ℝ) + 1) := by ring
    have hfinal : Real.log (setDistQuantileIn P ξ Y V K₁ K₂ u n) ≤
        Real.log ĉ + Real.log 2 + Real.log Dp + (Cmax + Clev) * Real.sqrt ((n : ℝ) + 1) := by
      rw [hexp]
      linarith
    exact hfinal

section Conv

variable {d : ℕ} [NeZero d]

/-- A finite minimum of sequences with a common limit has that limit. -/
theorem tendsto_finset_inf'_of_tendsto {ι : Type*} (t : Finset ι) (ht : t.Nonempty)
    (f : ι → ℕ → ℝ) {L : ℝ} (hf : ∀ w ∈ t, Tendsto (f w) atTop (𝓝 L)) :
    Tendsto (fun n => t.inf' ht (fun w => f w n)) atTop (𝓝 L) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have h : ∀ᶠ n in atTop, ∀ w ∈ t, a < f w n :=
      (Filter.eventually_all_finset t).2 fun w hw => (tendsto_order.1 (hf w hw)).1 a ha
    filter_upwards [h] with n hn
    exact (Finset.lt_inf'_iff ht).2 hn
  · intro b hb
    obtain ⟨w₁, hw₁⟩ := ht
    filter_upwards [(tendsto_order.1 (hf w₁ hw₁)).2 b hb] with n hn
    exact lt_of_le_of_lt (Finset.inf'_le _ hw₁) hn

/-- **SV-04.11 for disjoint compact sets with nonempty interiors, in the stationary
convolution model, with no named input**: every fixed lower quantile of the unrestricted
distance `D_n(K₁,K₂)` of `X_n` is `2^{-(1-ξQ_a)n+o(n)}`. The dyadic realization `Y` of the
sharp model is auxiliary (it carries `Q_a` and Lemma 2.6). -/
theorem stationary_setDistQuantile_annularQ_limit (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ}
    (hξ : 0 < ξ) (ρ : Mollifier d) {K₁ K₂ : Set (Space d)} (hK₁ : IsCompact K₁)
    (hK₂ : IsCompact K₂) (hdisj : Disjoint K₁ K₂) {p₁ p₂ : Space d} {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hK₁i : cbox p₁ ε₁ ⊆ K₁) (hK₂i : cbox p₂ ε₂ ⊆ K₂)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    {Y : ℕ → Space d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y)
    {Hfine : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Hfine) :
    Tendsto (fun n : ℕ => Real.log (setDistQuantile P ξ
      (fun n z ω => stationaryField ρ (n : ℝ≥0) (Hfine ω) z) K₁ K₂ u n) / Real.log 2 / n)
      atTop (𝓝 (-(1 - ξ * annularQ K ξ))) := by
  have hd0 : 0 < d := by omega
  have hW := hY.whiteNoise
  haveI : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hsharp := isSharpVersion_of_dyadicRealization hY
  set Z : ℕ → Space d → Ω → ℝ := fun n z ω => stationaryField ρ (n : ℝ≥0) (Hfine ω) z
    with hZdef
  have hZc : ∀ n ω, Continuous fun z => Z n z ω := fun n ω =>
    continuous_stationaryField ρ _ _
  have hZm : ∀ n z, Measurable (Z n z) := fun n z =>
    (measurable_stationaryField ρ _).comp (hF.measurable.prodMk measurable_const)
  have hp₁ : p₁ ∈ K₁ := hK₁i (fun i => by simp [hε₁.le])
  have hp₂ : p₂ ∈ K₂ := hK₂i (fun i => by simp [hε₂.le])
  have hK₁ne : K₁.Nonempty := ⟨p₁, hp₁⟩
  have hK₂ne : K₂.Nonempty := ⟨p₂, hp₂⟩
  have hL2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- the lower bound: shells around a cover of `K₁`
  obtain ⟨δ, hδ, hsep⟩ := hdisj.exists_cthickenings hK₁ hK₂.isClosed
  let s : ℝ := δ / (2 * (Real.sqrt d + 1))
  have hs : 0 < s := by dsimp [s]; positivity
  obtain ⟨t, htK, hcov⟩ := hK₁.elim_nhds_subcover (fun w => obox w s)
    (fun w _ => (isOpen_obox w s).mem_nhds (fun i => by simp [hs]))
  have hcover : K₁ ⊆ ⋃ w ∈ t, cbox w s := fun x hx => by
    obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.mp (hcov hx)
    exact mem_iUnion₂.mpr ⟨w, hw, obox_subset_cbox w s hxw⟩
  have ht : t.Nonempty := by
    obtain ⟨x, hx⟩ := hK₁ne
    obtain ⟨w, hw, -⟩ := mem_iUnion₂.mp (hcov hx)
    exact ⟨w, hw⟩
  have hfar : ∀ w ∈ t, Disjoint (cbox w (2 * s)) K₂ := by
    intro w hw
    rw [Set.disjoint_left]
    intro z hz hzK
    have hnorm : ‖z - w‖ ≤ δ := by
      have h1 := HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le (x := z) (y := w)
        (s := 2 * s) (fun i => hz i)
      have h2 : Real.sqrt d * (2 * s) ≤ δ := by
        dsimp [s]
        rw [show Real.sqrt d * (2 * (δ / (2 * (Real.sqrt d + 1)))) =
          δ * (Real.sqrt d / (Real.sqrt d + 1)) by field_simp]
        have : Real.sqrt d / (Real.sqrt d + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        nlinarith
      linarith
    have hz1 : z ∈ Metric.cthickening δ K₁ :=
      Metric.closedBall_subset_cthickening (htK w hw) δ
        (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hnorm)
    exact hsep.ne_of_mem hz1 (Metric.self_subset_cthickening K₂ hzK) rfl
  let J : ℕ := t.card
  have hJ : 0 < J := Finset.card_pos.mpr ht
  let u' : ℝ := u / (2 * J)
  have hu'0 : 0 < u' := by dsimp [u']; positivity
  have hu'1 : u' < 1 := by
    dsimp [u']
    rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    linarith
  let qw : Space d → ℕ → ℝ := fun w n =>
    stationaryGeneralAnnulusQuantile P ξ ρ Hfine w s (2 * s) u' n
  have hlim : ∀ w ∈ t, Tendsto (fun n => Real.log (qw w n) / Real.log 2 / n) atTop
      (𝓝 (-(1 - ξ * annularQ K ξ))) := fun w _ =>
    stationaryGeneralAnnulusQuantile_annularQ_limit_source hd K hξ ρ w hs (by linarith)
      hu'0 hu'1 hY hF
  have hlowT := tendsto_finset_inf'_of_tendsto t ht
    (fun w n => Real.log (qw w n) / Real.log 2 / n) hlim
  have hmT : ∀ n, Measurable fun ω => lfppSetDist ξ (fun x => Z n x ω) univ K₁ K₂ := fun n =>
    measurable_lfppSetDist (hZc n) (hZm n) isOpen_univ isPreconnected_univ
      (subset_univ _) (subset_univ _) ξ
  have hDpos : ∀ n ω, 0 < lfppSetDist ξ (fun x => Z n x ω) univ K₁ K₂ := fun n ω =>
    lfppSetDist_pos (hZc n ω) hK₁ hK₁ne hK₂.isClosed hK₂ne hdisj
      (fun x _ y _ => pcwJoined_univ x y)
  have hqD : ∀ n, 0 < setDistQuantile P ξ Z K₁ K₂ u n := fun n =>
    lowerQuantile_map_pos (hmT n).aemeasurable (ae_of_all _ (hDpos n))
      (ENNReal.ofReal_pos.mpr hu0) (ENNReal.ofReal_lt_one.mpr hu1)
  have hlow : ∀ n : ℕ, ∃ w ∈ t, Real.log (qw w n) ≤
      Real.log (setDistQuantile P ξ Z K₁ K₂ u n) := by
    intro n
    obtain ⟨w₀, hw₀, hmin⟩ := Finset.exists_min_image t (fun w => qw w n) ht
    refine ⟨w₀, hw₀, ?_⟩
    have hsmall : P {ω | lfppSetDist ξ (fun x => Z n x ω) univ K₁ K₂ < qw w₀ n} <
        ENNReal.ofReal u := by
      have hsub : {ω | lfppSetDist ξ (fun x => Z n x ω) univ K₁ K₂ < qw w₀ n} ⊆
          ⋃ w ∈ t, {ω | acrossDist ξ (fun x => Z n x ω) w (2 * s) s < qw w n} := by
        intro ω hω
        obtain ⟨w₁, hw₁, heq⟩ := Finset.exists_mem_eq_inf' ht
          (fun w => acrossDist ξ (fun x => Z n x ω) w (2 * s) s)
        have hle := setDist_lower_cover (ξ := ξ) hd0 (hZc n ω) hK₁ne hK₂ne hs t ht hcover hfar
        rw [heq] at hle
        exact mem_iUnion₂.mpr ⟨w₁, hw₁, lt_of_le_of_lt hle (lt_of_lt_of_le hω (hmin w₁ hw₁))⟩
      have heach : ∀ w ∈ t, P {ω | acrossDist ξ (fun x => Z n x ω) w (2 * s) s < qw w n} ≤
          ENNReal.ofReal u' := fun w _ =>
        measure_lt_lowerQuantile_le
          (measurable_acrossDist (hZc n) (hZm n) ξ w _ _)
          (ENNReal.ofReal_pos.mpr hu'0) (ENNReal.ofReal_lt_one.mpr hu'1)
      calc P {ω | lfppSetDist ξ (fun x => Z n x ω) univ K₁ K₂ < qw w₀ n}
          ≤ ∑ w ∈ t, P {ω | acrossDist ξ (fun x => Z n x ω) w (2 * s) s < qw w n} :=
            (measure_mono hsub).trans (measure_biUnion_finset_le t _)
        _ ≤ ∑ _w ∈ t, ENNReal.ofReal u' := Finset.sum_le_sum heach
        _ = ENNReal.ofReal (J * u') := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ENNReal.ofReal_natCast]
        _ < ENNReal.ofReal u := by
            rw [ENNReal.ofReal_lt_ofReal_iff hu0]
            dsimp [u']
            have : (J : ℝ) * (u / (2 * J)) = u / 2 := by field_simp
            rw [this]; linarith
    have hmed : qw w₀ n ≤ setDistQuantile P ξ Z K₁ K₂ u n :=
      le_lowerQuantile_of_measure_lt (hmT n).aemeasurable (ENNReal.ofReal_pos.mpr hu0)
        (ENNReal.ofReal_lt_one.mpr hu1) hsmall
    have hqpos : 0 < qw w₀ n := by
      have hmX := measurable_acrossDist (hZc n) (hZm n) ξ w₀ (2 * s) s
      exact lowerQuantile_map_pos hmX.aemeasurable
        (ae_of_all _ fun ω => acrossDist_pos hd0 (hZc n ω) hs.le (by linarith))
        (ENNReal.ofReal_pos.mpr hu'0) (ENNReal.ofReal_lt_one.mpr hu'1)
    exact Real.log_le_log hqpos hmed
  -- the upper bound: a large open cube `V`
  obtain ⟨Rv0, hRv0, hRvb⟩ := (hK₁.union hK₂).isBounded.exists_pos_norm_le
  set Rv : ℝ := Rv0 + ‖p₁‖ + 4 * Real.sqrt d * ‖p₂ - p₁‖ + 1 with hRvdef
  have hRv : 0 < Rv := by positivity
  let V : Set (Space d) := obox 0 Rv
  have hVo : IsOpen V := isOpen_obox 0 Rv
  have hVc : IsPreconnected V := (convex_obox (0 : Space d) Rv).isPreconnected
  have hnormV : ∀ x : Space d, ‖x‖ < Rv → x ∈ V := fun x hx i => by
    have h := lt_of_le_of_lt (HigherDimLFPP.DGZ.abs_apply_le_norm x i) hx
    simpa using h
  have hK₁V : K₁ ⊆ V := fun x hx => hnormV x (by
    have := hRvb x (Or.inl hx)
    have : 0 ≤ ‖p₁‖ + 4 * Real.sqrt d * ‖p₂ - p₁‖ := by positivity
    linarith)
  have hK₂V : K₂ ⊆ V := fun x hx => hnormV x (by
    have := hRvb x (Or.inr hx)
    have : 0 ≤ ‖p₁‖ + 4 * Real.sqrt d * ‖p₂ - p₁‖ := by positivity
    linarith)
  have hVball : Metric.closedBall p₁ (4 * Real.sqrt d * ‖p₂ - p₁‖) ⊆ V := fun x hx =>
    hnormV x (by
      rw [Metric.mem_closedBall, dist_eq_norm] at hx
      have := norm_le_insert' x p₁
      have : ‖x‖ ≤ ‖p₁‖ + ‖x - p₁‖ := by
        have h := norm_add_le p₁ (x - p₁)
        simpa using h
      linarith)
  obtain ⟨up, hupL, hup⟩ := setDistQuantile_upper_in hd K hξ hK₁ hK₂.isClosed hdisj hε₁ hε₂
    hK₁i hK₂i hu0 hu1 hY hVo hVc hK₁V hK₂V hVball
  have hjV : ∀ x ∈ K₁, ∀ y ∈ K₂, PcwJoined V x y := fun x hx y hy =>
    pcwJoined_of_isPreconnected hVo hVc (hK₁V hx) (hK₂V hy)
  -- Lemma 2.6 on the compact closure of `V`
  have hVR : cbox (0 : Space d) Rv ⊆ Osc.box (0 : Space d) Rv := fun x hx i => by
    have := hx i
    simpa using this
  have happ := stationary_bounded_shift_approximation hW K ρ hsharp
    (stationary_sharp_coupling K ρ hW hF hsharp) hRv.le
  have hc : ∀ (v : Icc (0 : ℝ≥0) 1) (n : ℕ) ω,
      Continuous fun x => stationaryField ρ ((n : ℝ≥0) + v) (Hfine ω) x :=
    fun v n ω => continuous_stationaryField ρ _ _
  have hm : ∀ (v : Icc (0 : ℝ≥0) 1) (n : ℕ) x,
      Measurable fun ω => stationaryField ρ ((n : ℝ≥0) + v) (Hfine ω) x :=
    fun v n x => (measurable_stationaryField ρ _).comp (hF.measurable.prodMk measurable_const)
  have hposV : ∀ φ : Space d → ℝ, Continuous φ → 0 < lfppSetDist ξ φ V K₁ K₂ := fun φ hφ =>
    lfppSetDist_pos hφ hK₁ hK₁ne hK₂.isClosed hK₂ne hdisj hjV
  obtain ⟨C, hC, hcmp⟩ := approximated_functional_quantile_comparison hW K hsharp _ hc hm happ
    (isCompact_cbox 0 Rv) hVR hξ (fun φ => lfppSetDist ξ φ V K₁ K₂)
    (isSupLipschitzOn_log_lfppSetDist (ξ := ξ) (obox_subset_cbox 0 Rv) K₁ K₂) hposV hu0 hu1
  let u₀ : Icc (0 : ℝ≥0) 1 := ⟨0, by simp⟩
  have hupper : ∀ n : ℕ, Real.log (setDistQuantile P ξ Z K₁ K₂ u n) ≤
      up (n + 1) + C * Real.sqrt ((n : ℝ) + 1) := by
    intro n
    have hmV : Measurable fun ω => lfppSetDist ξ (fun x => Z n x ω) V K₁ K₂ :=
      measurable_lfppSetDist (hZc n) (hZm n) hVo hVc hK₁V hK₂V ξ
    have hdom : ∀ ω, lfppSetDist ξ (fun x => Z n x ω) univ K₁ K₂ ≤
        1 * lfppSetDist ξ (fun x => Z n x ω) V K₁ K₂ := fun ω => by
      rw [one_mul]
      exact lfppSetDist_mono_domain hK₁ne hK₂ne (subset_univ _) hjV
    have hq1 := lowerQuantile_le_mul_of_le (P := P) (hmT n) hmV one_pos hdom
      (ENNReal.ofReal_pos.mpr hu0) (ENNReal.ofReal_lt_one.mpr hu1)
    rw [one_mul] at hq1
    have hqV : 0 < setDistQuantileIn P ξ Z V K₁ K₂ u n :=
      lowerQuantile_map_pos hmV.aemeasurable (ae_of_all _ fun ω => hposV _ (hZc n ω))
        (ENNReal.ofReal_pos.mpr hu0) (ENNReal.ofReal_lt_one.mpr hu1)
    have hl1 : Real.log (setDistQuantile P ξ Z K₁ K₂ u n) ≤
        Real.log (setDistQuantileIn P ξ Z V K₁ K₂ u n) :=
      Real.log_le_log (hqD n) hq1
    have h := hcmp u₀ n
    simp only [u₀, add_zero] at h
    have h2 : Real.log (setDistQuantileIn P ξ Z V K₁ K₂ u n) ≤
        Real.log (setDistQuantileIn P ξ Y V K₁ K₂ u (n + 1)) + C * Real.sqrt ((n : ℝ) + 1) := by
      have := (abs_le.mp h).2
      change Real.log (setDistQuantileIn P ξ Z V K₁ K₂ u n) -
        Real.log (setDistQuantileIn P ξ Y V K₁ K₂ u (n + 1)) ≤ _ at this
      linarith
    have h3 := hup (n + 1) (by omega)
    linarith
  have hupT : Tendsto (fun n : ℕ => (up (n + 1) + C * Real.sqrt ((n : ℝ) + 1)) /
      Real.log 2 / n) atTop (𝓝 (-(1 - ξ * annularQ K ξ))) := by
    have h1 : Tendsto (fun n : ℕ => (up (n + 1) / Real.log 2) / (((n + 1 : ℕ) : ℝ))) atTop
        (𝓝 (-(1 - ξ * annularQ K ξ))) := hupL.comp (tendsto_add_atTop_nat 1)
    have h2 := tendsto_div_of_tendsto_succ (f := fun n => up n / Real.log 2) h1
    refine normalized_limit_of_sqrt_log_error (a := fun n => up (n + 1)) (C := C)
      (fun n => ?_) h2
    simp only [add_sub_cancel_left]
    rw [abs_of_nonneg (by positivity)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlowT hupT ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨w, hw, hle⟩ := hlow n
    refine (Finset.inf'_le _ hw).trans ?_
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    exact div_le_div_of_nonneg_right hle hL2.le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    exact div_le_div_of_nonneg_right (hupper n) hL2.le

end Conv

end PositiveQMetric

#print axioms PositiveQMetric.setDistQuantile_upper_in
#print axioms PositiveQMetric.stationary_setDistQuantile_annularQ_limit
