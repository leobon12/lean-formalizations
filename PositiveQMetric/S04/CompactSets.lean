import PositiveQMetric.S04.SimilarityGeneral
import PositiveQMetric.S04.GeneralAnnuli

/-!
# SV-04.11: disjoint compact sets with nonempty interiors, and all fixed annuli

Proposition 4.4, paper p. 21, source text lines 1084–1103.

* `setDistQuantile_annularQ_limit`: for disjoint compact `K₁, K₂` containing
  cubes `B̄_{ε₁}(p₁)`, `B̄_{ε₂}(p₂)`, every fixed lower quantile of the
  unrestricted distance `D_n(K₁,K₂)` is `2^{-(1-ξQ_a)n+o(n)}`.
  Lower bound: finitely many `(s,2s)` shells around a cover of `K₁`, as in
  `GeneralAnnuli`. Upper bound (the paper's argument): cover the two boundaries
  of the reference annulus by small cubes; on `{T_n ≤ ĉ_n}` some pair of cubes
  is joined in `B₃` at cost `< 2ĉ_n`, so a deterministic pair (depending on `n`)
  has this with probability `≥ 1/(2J)`; a similarity maps its two centers to
  `p₁, p₂` and the small cubes into `K₁, K₂`; SV-04.10
  (`sim_functional_log_window`) and SV-04.3 (level change) give the upper median
  bound `ĉ_n e^{C√(n+1)}`, uniformly over the finitely many pairs.
* `annulusMedian_annularQ_limit_all`: every cube annulus `B̄_R(z) \ B_r(z)`,
  `0 < r < R`: ratios `≤ 2` by `GeneralAnnuli`, ratios `> 2` by the lower bound
  `D(S_r,S_R) ≥ D(S_r,S_{2r})` and the upper bound by the distance between a cube
  inside `B_r(z)` and a cube outside `B̄_R(z)`.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open HigherDimLFPP HigherDimLFPP.Conc HigherDimLQGMetric HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (cbox obox obox_subset_cbox isOpen_obox isClosed_cbox convex_obox)

namespace PositiveQMetric

/-- Lower quantile of the unrestricted distance between two sets. -/
def setDistQuantile {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ξ : ℝ)
    (Y : ℕ → Space d → Ω → ℝ) (K₁ K₂ : Set (Space d)) (u : ℝ) (n : ℕ) : ℝ :=
  LQGMetric.lowerQuantile (P.map fun ω => lfppSetDist ξ (fun z => Y n z ω) univ K₁ K₂)
    (ENNReal.ofReal u)

/-- The reference crossing is attained, up to equality, inside `B₃`. -/
theorem shell_setDist_le_crossing {d : ℕ} (hd : 0 < d) (ξ : ℝ) {φ : Space d → ℝ}
    (hφ : Continuous φ) :
    lfppSetDist ξ φ (obox 0 3) (lsph (0 : Space d) 1) (lsph 0 2) ≤ acrossDist ξ φ 0 2 1 := by
  have hA : (lsph (0 : Space d) 1).Nonempty := lsph_nonempty hd 0 zero_le_one
  have hB : (lsph (0 : Space d) 2).Nonempty := lsph_nonempty hd 0 (by norm_num)
  have hsub : ∀ x ∈ lsph (0 : Space d) 2, x ∈ obox (0 : Space d) 3 := fun x hx i =>
    lt_of_le_of_lt (hx.1 i) (by norm_num)
  have hsub1 : ∀ x ∈ lsph (0 : Space d) 1, x ∈ obox (0 : Space d) 3 := fun x hx i =>
    lt_of_le_of_lt (hx.1 i) (by norm_num)
  have h1 := closed_crossing_eq_ofReal_acrossDist hd ξ hφ 0 (r := 1) (R := 2) zero_le_one
    (by norm_num)
  rw [closed_crossing_eq_shell ξ hφ 0 (by norm_num : (1 : ℝ) < 2)] at h1
  have h2 := weightedSetDistanceIn_anti ξ φ (U := cbox (0 : Space d) 2 \ obox 0 1)
    (V := obox 0 3) (A := lsph 0 1) (B := lsph 0 2) (A' := lsph 0 1) (B' := lsph 0 2)
    (fun x hx i => lt_of_le_of_lt (hx.1 i) (by norm_num)) le_rfl le_rfl
  have h3 := weightedSetDistanceIn_eq_ofReal ξ hφ (U := obox (0 : Space d) 3) hA hB
    (fun x hx y hy => PcwJoined.of_convex (convex_obox 0 3) (hsub1 x hx) (hsub y hy))
  rw [h1, h3] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (acrossDist_nonneg _ _ _ _ _)).mp h2

/-- Finite shell cover lower bound for disjoint sets. -/
theorem setDist_lower_cover {d : ℕ} (hd : 0 < d) {ξ : ℝ} {φ : Space d → ℝ}
    (hφ : Continuous φ) {K₁ K₂ : Set (Space d)} (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty)
    {s : ℝ} (hs : 0 < s) (t : Finset (Space d)) (ht : t.Nonempty)
    (hcover : K₁ ⊆ ⋃ w ∈ t, cbox w s) (hfar : ∀ w ∈ t, Disjoint (cbox w (2 * s)) K₂) :
    t.inf' ht (fun w => acrossDist ξ φ w (2 * s) s) ≤ lfppSetDist ξ φ univ K₁ K₂ := by
  apply le_lfppSetDist hK₁ hK₂
  intro x hx y hy
  obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.mp (hcover hx)
  refine (Finset.inf'_le _ hw).trans (acrossDist_le_lfppDistOn hφ (by linarith) hxw ?_
    (pcwJoined_univ x y))
  intro hyo
  exact (hfar w hw).ne_of_mem (obox_subset_cbox w (2 * s) hyo) hy rfl

/-- A similar copy of two small cubes inside `K₁, K₂` bounds the distance. -/
theorem setDist_le_sim {d : ℕ} {ξ : ℝ} {φ : Space d → ℝ} (hφ : Continuous φ)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (x₀ : Space d) {r : ℝ} (hr : 0 < r)
    {K₁ K₂ A B : Set (Space d)} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hA3 : A ⊆ obox 0 3) (hB3 : B ⊆ obox 0 3)
    (hAK : (fun z => x₀ + r • O z) '' A ⊆ K₁) (hBK : (fun z => x₀ + r • O z) '' B ⊆ K₂) :
    lfppSetDist ξ φ univ K₁ K₂ ≤
      r * lfppSetDist ξ (fun z => φ (x₀ + r • O z)) (obox 0 3) A B := by
  rw [← lfppSetDist_sim O x₀ ξ φ hr (obox 0 3) A B]
  have hconv := convex_sim_image O x₀ r (convex_obox (0 : Space d) 3)
  apply le_lfppSetDist (hAne.image _) (hBne.image _)
  intro x hx y hy
  have hxV : x ∈ (fun z => x₀ + r • O z) '' obox 0 3 := image_mono hA3 hx
  have hyV : y ∈ (fun z => x₀ + r • O z) '' obox 0 3 := image_mono hB3 hy
  exact (lfppSetDist_le (V := univ) (hAK hx) (hBK hy)).trans
    (lfppDistOn_mono (subset_univ _) (PcwJoined.of_convex hconv hxV hyV))

/-- The domination step: if `D ≤ r Z` pointwise then `q_u(D) ≤ r q_u(Z)`. -/
theorem lowerQuantile_le_mul_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {D Z : Ω → ℝ} (hD : Measurable D) (hZ : Measurable Z) {r : ℝ}
    (hr : 0 < r) (hle : ∀ ω, D ω ≤ r * Z ω) {p : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1) :
    LQGMetric.lowerQuantile (P.map D) p ≤ r * LQGMetric.lowerQuantile (P.map Z) p := by
  rw [← lowerQuantile_map_const_mul hZ hr hp0 hp1]
  set x := LQGMetric.lowerQuantile (P.map fun ω => r * Z ω) p
  have hrZ : Measurable fun ω => r * Z ω := hZ.const_mul r
  have hp : p ≤ (P.map fun ω => r * Z ω) (Iic x) :=
    (LQGMetric.le_measure_Iic_iff_lowerQuantile_le hp0 hp1).2 le_rfl
  rw [Measure.map_apply hrZ measurableSet_Iic] at hp
  exact HigherDimLFPP.L33.lowerQuantile_le_of_le_on hD hp0 hp1
    (G := (fun ω => r * Z ω) ⁻¹' Iic x) (fun ω hω => (hle ω).trans hω) hp

/-- Lower half of SV-04.11 for compact sets: a sequence with the annular
normalized limit bounding `log q_u(D_n(K₁,K₂))` from below for `n ≥ 1`. -/
theorem setDistQuantile_lower {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ)
    {K₁ K₂ : Set (Space d)} (hK₁ : IsCompact K₁) (hK₂ : IsClosed K₂) (hK₁ne : K₁.Nonempty)
    (hK₂ne : K₂.Nonempty) (hdisj : Disjoint K₁ K₂) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    {Y : ℕ → Space d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y) :
    ∃ low : ℕ → ℝ, Tendsto (fun n : ℕ => low n / Real.log 2 / n) atTop
        (𝓝 (-(1 - ξ * annularQ K ξ))) ∧
      ∀ n : ℕ, 1 ≤ n → low n ≤ Real.log (setDistQuantile P ξ Y K₁ K₂ u n) := by
  have hd0 : 0 < d := by omega
  have hW := hY.whiteNoise
  haveI : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨δ, hδ, hsep⟩ := hdisj.exists_cthickenings hK₁ hK₂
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
  obtain ⟨C, hC, hwin⟩ := annulusQuantile_log_window hd K hξ hs hu'0 hu'1
  refine ⟨fun n => Real.log (crossingQuantile P ξ Y u' n) + Real.log s -
    C * Real.sqrt ((n : ℝ) + 1), ?_, ?_⟩
  · refine normalized_limit_of_sqrt_log_error (a := fun n => Real.log (crossingQuantile P ξ Y u' n))
      (C := |Real.log s| + C) (fun n => ?_) (crossingQuantile_annularQ_limit hd K hξ hu'0 hu'1 hY)
    have hs1 : 1 ≤ Real.sqrt ((n : ℝ) + 1) := by
      simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (n : ℝ) + 1 by
        have := Nat.cast_nonneg (α := ℝ) n; linarith)
    have he : Real.log (crossingQuantile P ξ Y u' n) + Real.log s - C * Real.sqrt ((n : ℝ) + 1) -
        Real.log (crossingQuantile P ξ Y u' n) = Real.log s - C * Real.sqrt ((n : ℝ) + 1) := by ring
    change |Real.log (crossingQuantile P ξ Y u' n) + Real.log s - C * Real.sqrt ((n : ℝ) + 1) -
      Real.log (crossingQuantile P ξ Y u' n)| ≤ _
    rw [he]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ C * Real.sqrt ((n : ℝ) + 1))]
    nlinarith [abs_nonneg (Real.log s)]
  · intro n hn
    have hc : ∀ ω, Continuous fun x => Y n x ω := (hY.band n).continuous
    have hmT : Measurable fun ω => lfppSetDist ξ (fun x => Y n x ω) univ K₁ K₂ :=
      measurable_lfppSetDist (hY.band n).continuous (hY.band n).measurable isOpen_univ
        isPreconnected_univ (subset_univ _) (subset_univ _) ξ
    let q : Space d → ℝ := fun w => annulusQuantile P ξ Y w s u' n
    obtain ⟨w₀, hw₀, hmin⟩ := Finset.exists_min_image t q ht
    have hsmall : P {ω | lfppSetDist ξ (fun x => Y n x ω) univ K₁ K₂ < q w₀} <
        ENNReal.ofReal u := by
      have hsub : {ω | lfppSetDist ξ (fun x => Y n x ω) univ K₁ K₂ < q w₀} ⊆
          ⋃ w ∈ t, {ω | acrossDist ξ (fun x => Y n x ω) w (2 * s) s < q w} := by
        intro ω hω
        obtain ⟨w₁, hw₁, heq⟩ := Finset.exists_mem_eq_inf' ht
          (fun w => acrossDist ξ (fun x => Y n x ω) w (2 * s) s)
        have hle := setDist_lower_cover (ξ := ξ) hd0 (hc ω) hK₁ne hK₂ne hs t ht hcover hfar
        rw [heq] at hle
        exact mem_iUnion₂.mpr ⟨w₁, hw₁, lt_of_le_of_lt hle (lt_of_lt_of_le hω (hmin w₁ hw₁))⟩
      have heach : ∀ w ∈ t, P {ω | acrossDist ξ (fun x => Y n x ω) w (2 * s) s < q w} ≤
          ENNReal.ofReal u' := fun w _ =>
        measure_lt_lowerQuantile_le
          (measurable_acrossDist (hY.band n).continuous (hY.band n).measurable ξ w _ _)
          (ENNReal.ofReal_pos.mpr hu'0) (ENNReal.ofReal_lt_one.mpr hu'1)
      calc P {ω | lfppSetDist ξ (fun x => Y n x ω) univ K₁ K₂ < q w₀}
          ≤ ∑ w ∈ t, P {ω | acrossDist ξ (fun x => Y n x ω) w (2 * s) s < q w} :=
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
    have hmed : q w₀ ≤ setDistQuantile P ξ Y K₁ K₂ u n :=
      le_lowerQuantile_of_measure_lt hmT.aemeasurable (ENNReal.ofReal_pos.mpr hu0)
        (ENNReal.ofReal_lt_one.mpr hu1) hsmall
    have hqpos : 0 < q w₀ := by
      have hmX := measurable_acrossDist (hY.band n).continuous (hY.band n).measurable ξ w₀
        (2 * s) s
      exact lowerQuantile_map_pos hmX.aemeasurable
        (ae_of_all _ fun ω => acrossDist_pos hd0 (hc ω) hs.le (by linarith))
        (ENNReal.ofReal_pos.mpr hu'0) (ENNReal.ofReal_lt_one.mpr hu'1)
    have hl := Real.log_le_log hqpos hmed
    have h := (abs_le.mp (hwin w₀ hY n hn)).1
    change -(C * Real.sqrt ((n : ℝ) + 1)) ≤ Real.log (q w₀) - Real.log s -
      Real.log (crossingQuantile P ξ Y u' n) at h
    change Real.log (crossingQuantile P ξ Y u' n) + Real.log s - C * Real.sqrt ((n : ℝ) + 1) ≤ _
    linarith

/-- Geometric facts for a pair of reference boundary points. -/
theorem pair_separation {d : ℕ} {a b : Space d} (ha : a ∈ lsph (0 : Space d) 1)
    (hb : b ∈ lsph (0 : Space d) 2) : ∃ i, 1 ≤ |b i - a i| := by
  have hb2 : ¬ ∀ i, |b i| < 2 := fun h => hb.2 (fun i => by simpa using h i)
  push Not at hb2
  obtain ⟨i, hi⟩ := hb2
  refine ⟨i, ?_⟩
  have hai : |a i| ≤ 1 := by simpa using ha.1 i
  have := abs_sub_abs_le_abs_sub (b i) (a i)
  linarith

/-- Upper half of SV-04.11 for compact sets with interior cubes. -/
theorem setDistQuantile_upper {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ)
    {K₁ K₂ : Set (Space d)} (hK₁ : IsCompact K₁) (hK₂ : IsClosed K₂) (hdisj : Disjoint K₁ K₂)
    {p₁ p₂ : Space d} {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hK₁i : cbox p₁ ε₁ ⊆ K₁) (hK₂i : cbox p₂ ε₂ ⊆ K₂)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    {Y : ℕ → Space d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y) :
    ∃ up : ℕ → ℝ, Tendsto (fun n : ℕ => up n / Real.log 2 / n) atTop
        (𝓝 (-(1 - ξ * annularQ K ξ))) ∧
      ∀ n : ℕ, 1 ≤ n → Real.log (setDistQuantile P ξ Y K₁ K₂ u n) ≤ up n := by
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
    have hmT : Measurable fun ω => lfppSetDist ξ (fun x => Y n x ω) univ K₁ K₂ :=
      measurable_lfppSetDist (hY.band n).continuous (hY.band n).measurable isOpen_univ
        isPreconnected_univ (subset_univ _) (subset_univ _) ξ
    have hDpos : ∀ ω, 0 < lfppSetDist ξ (fun x => Y n x ω) univ K₁ K₂ := fun ω =>
      lfppSetDist_pos (hc ω) hK₁ ⟨p₁, hp₁⟩ hK₂ ⟨p₂, hp₂⟩ hdisj
        (fun x _ y _ => pcwJoined_univ x y)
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
    have hdom : ∀ ω, lfppSetDist ξ (fun x => Y n x ω) univ K₁ K₂ ≤
        lam pr * Φ pr (fun z => Y n (x₀ pr + lam pr • O pr z) ω) := fun ω =>
      setDist_le_sim (hc ω) (O pr) (x₀ pr) (hlam pr hpr).1
        ⟨pr.1, fun i => by simp [hε.le]⟩ ⟨pr.2, fun i => by simp [hε.le]⟩
        (hsub3 pr hpr).1 (hsub3 pr hpr).2 (hK1 pr hpr) (hK2 pr hpr)
    have hq := lowerQuantile_le_mul_of_le (P := P) hmT hmS (hlam pr hpr).1 hdom
      (ENNReal.ofReal_pos.mpr hu0) (ENNReal.ofReal_lt_one.mpr hu1)
    have hqD : 0 < setDistQuantile P ξ Y K₁ K₂ u n :=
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
    have hfinal : Real.log (setDistQuantile P ξ Y K₁ K₂ u n) ≤
        Real.log ĉ + Real.log 2 + Real.log Dp + (Cmax + Clev) * Real.sqrt ((n : ℝ) + 1) := by
      rw [hexp]
      linarith
    exact hfinal

/-- SV-04.11: disjoint compact sets with nonempty interiors (containing cubes
`B̄_{ε₁}(p₁)`, `B̄_{ε₂}(p₂)`): every fixed quantile of the unrestricted distance has
the annular exponent. -/
theorem setDistQuantile_annularQ_limit {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ}
    (hξ : 0 < ξ) {K₁ K₂ : Set (Space d)} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hdisj : Disjoint K₁ K₂) {p₁ p₂ : Space d} {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hK₁i : cbox p₁ ε₁ ⊆ K₁) (hK₂i : cbox p₂ ε₂ ⊆ K₂) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    {Y : ℕ → Space d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y) :
    Tendsto (fun n : ℕ => Real.log (setDistQuantile P ξ Y K₁ K₂ u n) / Real.log 2 / n)
      atTop (𝓝 (-(1 - ξ * annularQ K ξ))) := by
  have hp₁ : p₁ ∈ K₁ := hK₁i (fun i => by simp [hε₁.le])
  have hp₂ : p₂ ∈ K₂ := hK₂i (fun i => by simp [hε₂.le])
  obtain ⟨low, hlowL, hlow⟩ := setDistQuantile_lower hd K hξ hK₁ hK₂.isClosed ⟨p₁, hp₁⟩
    ⟨p₂, hp₂⟩ hdisj hu0 hu1 hY
  obtain ⟨up, hupL, hup⟩ := setDistQuantile_upper hd K hξ hK₁ hK₂.isClosed hdisj hε₁ hε₂
    hK₁i hK₂i hu0 hu1 hY
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlowL hupL ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    exact div_le_div_of_nonneg_right (hlow n hn) (Real.log_pos one_lt_two).le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    exact div_le_div_of_nonneg_right (hup n hn) (Real.log_pos one_lt_two).le

/-- Lower quantile of the crossing of a general cube annulus `B̄_R(z) \ B_r(z)`. -/
def generalAnnulusQuantile {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ξ : ℝ)
    (Y : ℕ → Space d → Ω → ℝ) (z : Space d) (r R u : ℝ) (n : ℕ) : ℝ :=
  LQGMetric.lowerQuantile (P.map fun ω => acrossDist ξ (fun x => Y n x ω) z R r)
    (ENNReal.ofReal u)

/-- SV-04.11: every fixed cube annulus `B̄_R(z) \ B_r(z)`, `0 < r < R`, has the annular
exponent `Q_a` at every fixed level. -/
theorem generalAnnulusQuantile_annularQ_limit {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d)
    {ξ : ℝ} (hξ : 0 < ξ) (z : Space d) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    {Y : ℕ → Space d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y) :
    Tendsto (fun n : ℕ => Real.log (generalAnnulusQuantile P ξ Y z r R u n) / Real.log 2 / n)
      atTop (𝓝 (-(1 - ξ * annularQ K ξ))) := by
  have hd0 : 0 < d := by omega
  have hW := hY.whiteNoise
  haveI : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hR : 0 < R := hr.trans hrR
  -- lower comparison set: `D(B̄_r(z), S_R(z))`
  have hSR : IsClosed (lsph z R) := (isClosed_cbox z R).sdiff (isOpen_obox z R)
  have hdisj₁ : Disjoint (cbox z r) (lsph z R) := by
    rw [Set.disjoint_left]
    intro x hx hxR
    exact hxR.2 (fun i => lt_of_le_of_lt (hx i) hrR)
  obtain ⟨low, hlowL, hlow⟩ := setDistQuantile_lower hd K hξ (isCompact_cbox z r) hSR
    ⟨z, fun i => by simp [hr.le]⟩ (lsph_nonempty hd0 z hR.le) hdisj₁ hu0 hu1 hY
  -- upper comparison sets: a cube inside `B_r(z)` and one outside `B̄_R(z)`
  set y₀ := z + (2 * R) • HigherDimLFPP.e₁ d with hy₀
  have hy₀s : y₀ ∈ lsph z (2 * R) := add_smul_e₁_mem_lsph hd0 z (by positivity)
  obtain ⟨i₀, hi₀⟩ : ∃ i, 2 * R ≤ |y₀ i - z i| := by
    by_contra h
    push Not at h
    exact hy₀s.2 h
  have hfar : ∀ y ∈ cbox y₀ (R / 2), 3 * R / 2 ≤ |y i₀ - z i₀| := by
    intro y hy
    have h1 := hy i₀
    have := abs_sub_abs_le_abs_sub (y₀ i₀ - z i₀) (y i₀ - z i₀)
    have h2 : |y₀ i₀ - z i₀ - (y i₀ - z i₀)| = |y i₀ - y₀ i₀| := by
      rw [abs_sub_comm]; congr 1; ring
    linarith
  have hdisj₂ : Disjoint (cbox z (r / 2)) (cbox y₀ (R / 2)) := by
    rw [Set.disjoint_left]
    intro x hx hxy
    have h1 := hfar x hxy
    have h2 := hx i₀
    linarith
  obtain ⟨up, hupL, hup⟩ := setDistQuantile_upper hd K hξ (isCompact_cbox z (r / 2))
    (isClosed_cbox y₀ (R / 2)) hdisj₂ (by positivity : 0 < r / 2) (by positivity : 0 < R / 2)
    le_rfl le_rfl hu0 hu1 hY
  -- pathwise comparisons and the squeeze
  have hbounds : ∀ n : ℕ, 1 ≤ n →
      low n ≤ Real.log (generalAnnulusQuantile P ξ Y z r R u n) ∧
      Real.log (generalAnnulusQuantile P ξ Y z r R u n) ≤ up n := by
    intro n hn
    have hc : ∀ ω, Continuous fun x => Y n x ω := (hY.band n).continuous
    have hmT : Measurable fun ω => acrossDist ξ (fun x => Y n x ω) z R r :=
      measurable_acrossDist (hY.band n).continuous (hY.band n).measurable ξ z R r
    have hm₁ : Measurable fun ω => lfppSetDist ξ (fun x => Y n x ω) univ (cbox z r) (lsph z R) :=
      measurable_lfppSetDist (hY.band n).continuous (hY.band n).measurable isOpen_univ
        isPreconnected_univ (subset_univ _) (subset_univ _) ξ
    have hm₂ : Measurable fun ω =>
        lfppSetDist ξ (fun x => Y n x ω) univ (cbox z (r / 2)) (cbox y₀ (R / 2)) :=
      measurable_lfppSetDist (hY.band n).continuous (hY.band n).measurable isOpen_univ
        isPreconnected_univ (subset_univ _) (subset_univ _) ξ
    have hle₁ : ∀ ω, lfppSetDist ξ (fun x => Y n x ω) univ (cbox z r) (lsph z R) ≤
        1 * acrossDist ξ (fun x => Y n x ω) z R r := by
      intro ω
      rw [one_mul]
      exact le_lfppSetDist (lsph_nonempty hd0 z hr.le) (lsph_nonempty hd0 z hR.le)
        (fun x hx y hy => lfppSetDist_le hx.1 hy)
    have hle₂ : ∀ ω, acrossDist ξ (fun x => Y n x ω) z R r ≤
        1 * lfppSetDist ξ (fun x => Y n x ω) univ (cbox z (r / 2)) (cbox y₀ (R / 2)) := by
      intro ω
      rw [one_mul]
      apply le_lfppSetDist ⟨z, fun i => by simp; positivity⟩ ⟨y₀, fun i => by simp; positivity⟩
      intro x hx y hy
      refine acrossDist_le_lfppDistOn (hc ω) hrR (fun i => (hx i).trans (by linarith)) ?_
        (pcwJoined_univ x y)
      intro hyo
      have h1 := hfar y hy
      have h2 := hyo i₀
      linarith
    have hq₁ := lowerQuantile_le_mul_of_le (P := P) hm₁ hmT one_pos hle₁
      (ENNReal.ofReal_pos.mpr hu0) (ENNReal.ofReal_lt_one.mpr hu1)
    have hq₂ := lowerQuantile_le_mul_of_le (P := P) hmT hm₂ one_pos hle₂
      (ENNReal.ofReal_pos.mpr hu0) (ENNReal.ofReal_lt_one.mpr hu1)
    rw [one_mul] at hq₁ hq₂
    have hpos₁ : 0 < setDistQuantile P ξ Y (cbox z r) (lsph z R) u n :=
      lowerQuantile_map_pos hm₁.aemeasurable
        (ae_of_all _ fun ω => lfppSetDist_pos (hc ω) (isCompact_cbox z r)
          ⟨z, fun i => by simp [hr.le]⟩ hSR (lsph_nonempty hd0 z hR.le) hdisj₁
          (fun x _ y _ => pcwJoined_univ x y))
        (ENNReal.ofReal_pos.mpr hu0) (ENNReal.ofReal_lt_one.mpr hu1)
    have hposT : 0 < generalAnnulusQuantile P ξ Y z r R u n :=
      lowerQuantile_map_pos hmT.aemeasurable
        (ae_of_all _ fun ω => acrossDist_pos hd0 (hc ω) hr.le hrR)
        (ENNReal.ofReal_pos.mpr hu0) (ENNReal.ofReal_lt_one.mpr hu1)
    constructor
    · exact (hlow n hn).trans (Real.log_le_log hpos₁ hq₁)
    · exact (Real.log_le_log hposT hq₂).trans (hup n hn)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlowL hupL ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    exact div_le_div_of_nonneg_right (hbounds n hn).1 (Real.log_pos one_lt_two).le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    exact div_le_div_of_nonneg_right (hbounds n hn).2 (Real.log_pos one_lt_two).le

end PositiveQMetric

#print axioms PositiveQMetric.setDistQuantile_annularQ_limit
#print axioms PositiveQMetric.generalAnnulusQuantile_annularQ_limit
