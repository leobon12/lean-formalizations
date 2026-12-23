import NonposCharge.Proofs.S15ExpLow
import PositiveQMetric.S04.CompactSets

/-!
# Lemma 15.4 (`lem:exp2`), integer times: quantiles of a distance confined to a cube

`setDistQuantile_upper_box` is the library's theorem `PositiveQMetric.setDistQuantile_upper` with paths in a fixed cube `C°_M(0)` in place of `ℝ^d`; the proof is the
library's, with this change. It contains the choice of the pair `(i,j)` of the text; the comparison of the bands is `sim_functional_log_window`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open HigherDimLFPP HigherDimLFPP.Conc HigherDimLQGMetric HigherDimLQGMetric.DGZ PositiveQMetric
open HigherDimLFPP.DGZ (cbox obox obox_subset_cbox isOpen_obox isClosed_cbox convex_obox)

namespace NonposCharge.Proofs

/-- The library's `setDist_le_sim` with paths in a set `U` which contains the image of `C°_3`. -/
theorem setDist_le_sim_box {d : ℕ} {ξ : ℝ} {φ : Space d → ℝ} (O : Space d ≃ₗᵢ[ℝ] Space d) (x₀ : Space d) {r : ℝ} {U : Set (Space d)}
    (hU : (fun z => x₀ + r • O z) '' obox 0 3 ⊆ U) (hr : 0 < r) {K₁ K₂ A B : Set (Space d)} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hA3 : A ⊆ obox 0 3) (hB3 : B ⊆ obox 0 3) (hAK : (fun z => x₀ + r • O z) '' A ⊆ K₁) (hBK : (fun z => x₀ + r • O z) '' B ⊆ K₂) :
    lfppSetDist ξ φ U K₁ K₂ ≤ r * lfppSetDist ξ (fun z => φ (x₀ + r • O z)) (obox 0 3) A B := by
  rw [← lfppSetDist_sim O x₀ ξ φ hr (obox 0 3) A B]
  have hconv := convex_sim_image O x₀ r (convex_obox (0 : Space d) 3)
  apply le_lfppSetDist (hAne.image _) (hBne.image _)
  intro x hx y hy
  have hxV : x ∈ (fun z => x₀ + r • O z) '' obox 0 3 := image_mono hA3 hx
  have hyV : y ∈ (fun z => x₀ + r • O z) '' obox 0 3 := image_mono hB3 hy
  exact (lfppSetDist_le (V := U) (hAK hx) (hBK hy)).trans
    (lfppDistOn_mono hU (PcwJoined.of_convex hconv hxV hyV))

/-- Step 1 of the text: finitely many pairs of cubes cover `∂C_1 × ∂C_2`, and for each pair a similarity with ratio `≤ |p₂ - p₁|` maps its cubes into two given
disjoint cubes. All images of `C°_3` are in one cube `C°_M(0)`. -/
theorem exists_similarities {d : ℕ} {p₁ p₂ : Space d} {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hdisj : Disjoint (cbox p₁ ε₁) (cbox p₂ ε₂)) :
    ∃ (ε : ℝ) (pairs : Finset (Space d × Space d)) (lam : Space d × Space d → ℝ) (O : Space d × Space d → (Space d ≃ₗᵢ[ℝ] Space d))
      (x₀ : Space d × Space d → Space d) (M : ℕ), 0 < ε ∧
      (∀ x ∈ lsph (0 : Space d) 1, ∀ y ∈ lsph (0 : Space d) 2, ∃ pr ∈ pairs, x ∈ cbox pr.1 ε ∧ y ∈ cbox pr.2 ε) ∧
      1 ≤ M ∧ cbox p₁ ε₁ ⊆ obox (0 : Space d) M ∧ cbox p₂ ε₂ ⊆ obox (0 : Space d) M ∧
      ∀ pr ∈ pairs, 0 < lam pr ∧ (cbox pr.1 ε ⊆ obox (0 : Space d) 3 ∧ cbox pr.2 ε ⊆ obox 0 3) ∧ Disjoint (cbox pr.1 ε) (cbox pr.2 ε) ∧
        (fun z => x₀ pr + lam pr • O pr z) '' cbox pr.1 ε ⊆ cbox p₁ ε₁ ∧ (fun z => x₀ pr + lam pr • O pr z) '' cbox pr.2 ε ⊆ cbox p₂ ε₂ ∧
        (fun z => x₀ pr + lam pr • O pr z) '' obox (0 : Space d) 3 ⊆ obox (0 : Space d) M := by
  have hp₁ : p₁ ∈ (cbox p₁ ε₁) := fun i => by simp [hε₁.le]
  have hp₂ : p₂ ∈ (cbox p₂ ε₂) := fun i => by simp [hε₂.le]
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
  -- per pair data
  let lam : Space d × Space d → ℝ := fun pr => Dp / ‖pr.2 - pr.1‖
  let vv : Space d × Space d → Space d := fun pr => lam pr • (pr.2 - pr.1)
  let O : Space d × Space d → (Space d ≃ₗᵢ[ℝ] Space d) := fun pr =>
    Submodule.reflection (ℝ ∙ (vv pr - (p₂ - p₁)))ᗮ
  let x₀ : Space d × Space d → Space d := fun pr => p₁ - lam pr • O pr pr.1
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
  -- the similarity maps the small cubes into `(cbox p₁ ε₁), (cbox p₂ ε₂)`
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
  have hK1 : ∀ pr ∈ pairs, (fun z => x₀ pr + lam pr • O pr z) '' cbox pr.1 ε ⊆ (cbox p₁ ε₁) := by
    rintro pr hpr _ ⟨z, hz, rfl⟩
    intro i
    have h := himg pr hpr pr.1 z hz
    rw [← hS1 pr hpr z] at h
    have := PiLp.norm_apply_le (x₀ pr + lam pr • O pr z - p₁) i
    simp only [Real.norm_eq_abs, PiLp.sub_apply] at this
    exact this.trans (h.trans (min_le_left _ _))
  have hK2 : ∀ pr ∈ pairs, (fun z => x₀ pr + lam pr • O pr z) '' cbox pr.2 ε ⊆ (cbox p₂ ε₂) := by
    rintro pr hpr _ ⟨z, hz, rfl⟩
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
  -- the cube to which all paths are confined
  have hSc : ∀ pr : Space d × Space d, Continuous fun z => x₀ pr + lam pr • O pr z := fun pr => by
    have hO' : Continuous fun z => O pr z := (O pr).continuous
    fun_prop
  have hVb : Bornology.IsBounded ((cbox p₁ ε₁ ∪ cbox p₂ ε₂) ∪ ⋃ pr ∈ pairs, (fun z => x₀ pr + lam pr • O pr z) '' cbox (0 : Space d) 3) :=
    (((isCompact_cbox p₁ ε₁).union (isCompact_cbox p₂ ε₂)).union
      (pairs.isCompact_biUnion fun pr _ => (isCompact_cbox (0 : Space d) 3).image (hSc pr))).isBounded
  obtain ⟨M, hM1, hM⟩ := exists_box hVb 1
  have hM' : ∀ x ∈ (cbox p₁ ε₁ ∪ cbox p₂ ε₂) ∪ ⋃ pr ∈ pairs, (fun z => x₀ pr + lam pr • O pr z) '' cbox (0 : Space d) 3, x ∈ obox (0 : Space d) M :=
    fun x hx => hM x hx fun i => by simp
  have hB₁ : cbox p₁ ε₁ ⊆ obox (0 : Space d) M := fun x hx => hM' x (Or.inl (Or.inl hx))
  have hB₂ : cbox p₂ ε₂ ⊆ obox (0 : Space d) M := fun x hx => hM' x (Or.inl (Or.inr hx))
  have hBS : ∀ pr ∈ pairs, (fun z => x₀ pr + lam pr • O pr z) '' obox (0 : Space d) 3 ⊆ obox (0 : Space d) M := fun pr hpr x hx =>
    hM' x (Or.inr (mem_iUnion₂.2 ⟨pr, hpr, image_mono (obox_subset_cbox 0 3) hx⟩))
  refine ⟨ε, pairs, lam, O, x₀, M, hε, fun x hx y hy => ?_, hM1, hB₁, hB₂, fun pr hpr => ⟨(hlam pr hpr).1, hsub3 pr hpr, hdisjab pr hpr, hK1 pr hpr, hK2 pr hpr, hBS pr hpr⟩⟩
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (hcov₁ hx)
  obtain ⟨b, hb, hyb⟩ := mem_iUnion₂.mp (hcov₂ hy)
  exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, obox_subset_cbox a ε hxa, obox_subset_cbox b ε hyb⟩

/-- One pair: if the crossing between the two small cubes is `≤ x` with probability `≥ v`, then every quantile of the distance of the images is `≤ x e^{C√(n+1)}`. The
comparison of `H_n` with the rescaled field is the library's `sim_functional_log_window`, the change of the level is concentration. -/
theorem one_pair_window {d : ℕ} [NeZero d] (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) {p₁ p₂ a b x₀ : Space d} {ε₁ ε₂ ε lam : ℝ}
    {O : Space d ≃ₗᵢ[ℝ] Space d} {M : ℕ} (hε : 0 < ε) (hdisj : Disjoint (cbox p₁ ε₁) (cbox p₂ ε₂)) (hB₁ : cbox p₁ ε₁ ⊆ obox (0 : Space d) M)
    (hB₂ : cbox p₂ ε₂ ⊆ obox (0 : Space d) M) (hlam : 0 < lam) (hsub3 : cbox a ε ⊆ obox (0 : Space d) 3 ∧ cbox b ε ⊆ obox 0 3)
    (hab : Disjoint (cbox a ε) (cbox b ε)) (hK1 : (fun z => x₀ + lam • O z) '' cbox a ε ⊆ cbox p₁ ε₁)
    (hK2 : (fun z => x₀ + lam • O z) '' cbox b ε ⊆ cbox p₂ ε₂) (hBS : (fun z => x₀ + lam • O z) '' obox (0 : Space d) 3 ⊆ obox (0 : Space d) M)
    {u v : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {Y : ℕ → Space d → Ω → ℝ},
      IsDyadicRealization K.1 P W Y → ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 < x →
        ENNReal.ofReal v ≤ P {ω | lfppSetDist ξ (fun z => Y n z ω) (obox 0 3) (cbox a ε) (cbox b ε) ≤ x} →
        Real.log (LQGMetric.lowerQuantile (P.map fun ω => lfppSetDist ξ (fun z => Y n z ω) (obox 0 M) (cbox p₁ ε₁) (cbox p₂ ε₂)) (ENNReal.ofReal u)) ≤
          Real.log x + C * Real.sqrt ((n : ℝ) + 1) := by
  let Φ : (Space d → ℝ) → ℝ := fun φ => lfppSetDist ξ φ (obox 0 3) (cbox a ε) (cbox b ε)
  have ha' : (cbox a ε).Nonempty := ⟨a, fun i => by simp [hε.le]⟩
  have hb' : (cbox b ε).Nonempty := ⟨b, fun i => by simp [hε.le]⟩
  have hposΦ : ∀ φ : Space d → ℝ, Continuous φ → 0 < Φ φ := fun φ hφ =>
    lfppSetDist_pos hφ (isCompact_cbox a ε) ha' (isClosed_cbox b ε) hb' hab
      (fun x hx y hy => PcwJoined.of_convex (convex_obox 0 3) (hsub3.1 hx) (hsub3.2 hy))
  have hLipΦ : IsSupLipschitzOn (cbox (0 : Space d) 3) |ξ| fun φ => Real.log (Φ φ) := isSupLipschitzOn_log_lfppSetDist ξ (obox_subset_cbox 0 3) _ _
  obtain ⟨C, hC, hwin⟩ := sim_functional_log_window hd K hξ O hlam (by norm_num : (0 : ℝ) < 3) Φ hLipΦ hposΦ hu0 hu1
  set Clev : ℝ := (quantileConst u + quantileConst v) * ξ * Real.sqrt (Real.log 2) with hClevdef
  have hqc : 0 ≤ (quantileConst u + quantileConst v) * ξ := by
    have := quantileConst_nonneg u
    have := quantileConst_nonneg v
    positivity
  have hClev : 0 ≤ Clev := by positivity
  refine ⟨C + Clev + |Real.log lam|, by positivity, fun {Ω} _ {P} {W} {Y} hY n hn x hx hgood => ?_⟩
  have hW := hY.whiteNoise
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hc : ∀ ω, Continuous fun x => Y n x ω := (hY.band n).continuous
  have hmT : Measurable fun ω => lfppSetDist ξ (fun x => Y n x ω) (obox 0 M) (cbox p₁ ε₁) (cbox p₂ ε₂) :=
    measurable_lfppSetDist (hY.band n).continuous (hY.band n).measurable (isOpen_obox 0 M) (convex_obox 0 M).isPreconnected hB₁ hB₂ ξ
  have hA₁ : (cbox p₁ ε₁).Nonempty := (ha'.image _).mono hK1
  have hA₂ : (cbox p₂ ε₂).Nonempty := (hb'.image _).mono hK2
  have hDpos : ∀ ω, 0 < lfppSetDist ξ (fun x => Y n x ω) (obox 0 M) (cbox p₁ ε₁) (cbox p₂ ε₂) := fun ω =>
    lfppSetDist_pos (hc ω) (isCompact_cbox p₁ ε₁) hA₁ (isClosed_cbox p₂ ε₂) hA₂ hdisj
      (fun x hx y hy => PcwJoined.of_convex (convex_obox 0 M) (hB₁ hx) (hB₂ hy))
  have hmΦ : Measurable fun ω => Φ (fun z => Y n z ω) :=
    measurable_lfppSetDist (hY.band n).continuous (hY.band n).measurable (isOpen_obox 0 3) (convex_obox 0 3).isPreconnected hsub3.1 hsub3.2 ξ
  have hou := ENNReal.ofReal_pos.mpr hu0
  have hou1 := ENNReal.ofReal_lt_one.mpr hu1
  have hov := ENNReal.ofReal_pos.mpr hv0
  have hov1 := ENNReal.ofReal_lt_one.mpr hv1
  set qu := LQGMetric.lowerQuantile (P.map fun ω => Φ fun z => Y n z ω) (ENNReal.ofReal u) with hqu
  set qv := LQGMetric.lowerQuantile (P.map fun ω => Φ fun z => Y n z ω) (ENNReal.ofReal v) with hqvdef
  have hqv : qv ≤ x := HigherDimLFPP.L33.lowerQuantile_le_of_le_on hmΦ hov hov1 (G := {ω | Φ (fun z => Y n z ω) ≤ x}) (fun ω hω => hω) hgood
  have hqv0 : 0 < qv := lowerQuantile_map_pos hmΦ.aemeasurable (ae_of_all _ fun ω => hposΦ _ (hc ω)) hov hov1
  -- change of the level
  let a' : ℝ := (2 : ℝ)⁻¹ ^ n
  have ha0 : 0 < a' := by positivity
  have ha1 : a' < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hband : IsBandVersion P W K.1 a' 1 (Y n) := hY.band n
  have hlog : Real.log (1 / a') = (n : ℝ) * Real.log 2 := by
    dsimp only [a']; rw [one_div, ← inv_pow, inv_inv, Real.log_pow]
  have hsq : Real.sqrt ((n : ℝ) * Real.log 2) ≤ Real.sqrt (Real.log 2) * Real.sqrt ((n : ℝ) + 1) := by
    rw [← Real.sqrt_mul (Real.log_nonneg (by norm_num))]
    refine Real.sqrt_le_sqrt ?_
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    linarith
  have hu' := abs_log_lowerQuantile_sub_integral_le_of_logLipschitz K.2 hW ha0 ha1 hband (isCompact_cbox (0 : Space d) 3) hξ.ne' hLipΦ hposΦ hou hou1
  have hv' := abs_log_lowerQuantile_sub_integral_le_of_logLipschitz K.2 hW ha0 ha1 hband (isCompact_cbox (0 : Space d) 3) hξ.ne' hLipΦ hposΦ hov hov1
  rw [hlog, ENNReal.toReal_ofReal hu0.le, abs_of_pos hξ] at hu'
  rw [hlog, ENNReal.toReal_ofReal hv0.le, abs_of_pos hξ] at hv'
  have hlev : Real.log qu ≤ Real.log qv + Clev * Real.sqrt ((n : ℝ) + 1) := by
    have h1 := (abs_le.mp hu').2
    have h2 := (abs_le.mp hv').1
    have h3 := mul_le_mul_of_nonneg_left hsq hqc
    rw [← mul_assoc, ← hClevdef] at h3
    linarith
  -- the similarity
  have hcS : ∀ ω, Continuous fun z => Y n (x₀ + lam • O z) ω := fun ω => (hc ω).comp (by
    have hO' : Continuous fun z => O z := O.continuous
    fun_prop)
  have hmS : Measurable fun ω => Φ fun z => Y n (x₀ + lam • O z) ω :=
    measurable_lfppSetDist hcS (fun z => (hY.band n).measurable _) (isOpen_obox 0 3) (convex_obox 0 3).isPreconnected hsub3.1 hsub3.2 ξ
  have hdom : ∀ ω, lfppSetDist ξ (fun x => Y n x ω) (obox 0 M) (cbox p₁ ε₁) (cbox p₂ ε₂) ≤ lam * Φ (fun z => Y n (x₀ + lam • O z) ω) := fun ω =>
    setDist_le_sim_box O x₀ hBS hlam ha' hb' hsub3.1 hsub3.2 hK1 hK2
  have hq := lowerQuantile_le_mul_of_le (P := P) hmT hmS hlam hdom hou hou1
  have hqD := lowerQuantile_map_pos (P := P) hmT.aemeasurable (ae_of_all _ hDpos) hou hou1
  have hqS := lowerQuantile_map_pos (P := P) hmS.aemeasurable (ae_of_all _ fun ω => hposΦ _ (hcS ω)) hou hou1
  have hl1 := Real.log_le_log hqD hq
  rw [Real.log_mul hlam.ne' hqS.ne'] at hl1
  have hl3 := Real.log_le_log hqv0 hqv
  have hsim := (abs_le.mp (hwin x₀ hY n hn)).2
  have hs1 : 1 ≤ Real.sqrt ((n : ℝ) + 1) := Real.one_le_sqrt.2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hl2 : Real.log lam ≤ |Real.log lam| * Real.sqrt ((n : ℝ) + 1) :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hs1)
  have e : (C + Clev + |Real.log lam|) * Real.sqrt ((n : ℝ) + 1) =
      C * Real.sqrt ((n : ℝ) + 1) + Clev * Real.sqrt ((n : ℝ) + 1) + |Real.log lam| * Real.sqrt ((n : ℝ) + 1) := by ring
  rw [e]
  linarith

/-- For disjoint cubes there is a cube `C°_M(0)` such that every fixed quantile of their distance in `C°_M(0)` has at most the annular exponent. The pair depends on `n`; its
constant is bounded because there are finitely many pairs. -/
theorem setDistQuantile_upper_box {d : ℕ} [NeZero d] (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) {p₁ p₂ : Space d} {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hdisj : Disjoint (cbox p₁ ε₁) (cbox p₂ ε₂)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} {Y : ℕ → Space d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y) :
    ∃ M : ℕ, 1 ≤ M ∧ cbox p₁ ε₁ ⊆ obox (0 : Space d) M ∧ cbox p₂ ε₂ ⊆ obox (0 : Space d) M ∧ ∀ u : ℝ, 0 < u → u < 1 →
      ∃ up : ℕ → ℝ, Tendsto (fun n : ℕ => up n / Real.log 2 / n) atTop (𝓝 (-(1 - ξ * annularQ K ξ))) ∧ ∀ n : ℕ, 1 ≤ n →
        Real.log (LQGMetric.lowerQuantile (P.map fun ω => lfppSetDist ξ (fun x => Y n x ω) (obox 0 M) (cbox p₁ ε₁) (cbox p₂ ε₂)) (ENNReal.ofReal u)) ≤ up n := by
  have hd0 : 0 < d := by omega
  have hW := hY.whiteNoise
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨ε, pairs, lam, O, x₀, M, hε, hcov, hM1, hB₁, hB₂, hpairs⟩ := exists_similarities hε₁ hε₂ hdisj
  refine ⟨M, hM1, hB₁, hB₂, fun u hu0 hu1 => ?_⟩
  have hpne : pairs.Nonempty := by
    obtain ⟨x, hx⟩ := HigherDimLQGMetric.DGZ.lsph_nonempty hd0 (0 : Space d) zero_le_one
    obtain ⟨y, hy⟩ := HigherDimLQGMetric.DGZ.lsph_nonempty hd0 (0 : Space d) zero_le_two
    obtain ⟨pr, hpr, -⟩ := hcov x hx y hy
    exact ⟨pr, hpr⟩
  set J : ℕ := pairs.card with hJdef
  have hJ : (1 : ℝ) ≤ J := by exact_mod_cast Finset.card_pos.mpr hpne
  have hv0 : 0 < 1 / (2 * (J : ℝ)) := by positivity
  have hv1 : 1 / (2 * (J : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hwin := fun (pr : Space d × Space d) (hpr : pr ∈ pairs) =>
    one_pair_window.{u_1} hd K hξ hε hdisj hB₁ hB₂ (hpairs pr hpr).1 (hpairs pr hpr).2.1 (hpairs pr hpr).2.2.1 (hpairs pr hpr).2.2.2.1
      (hpairs pr hpr).2.2.2.2.1 (hpairs pr hpr).2.2.2.2.2 hu0 hu1 hv0 hv1
  choose! Cw hCw hCwb using hwin
  set Cmax := pairs.sup' hpne Cw with hCmax
  have hCmax0 : 0 ≤ Cmax := (hCw _ hpne.choose_spec).trans (Finset.le_sup' Cw hpne.choose_spec)
  refine ⟨fun n => Real.log (crossingMedian P ξ Y n) + Real.log 2 + Cmax * Real.sqrt ((n : ℝ) + 1), ?_, fun n hn => ?_⟩
  · refine normalized_limit_of_sqrt_log_error (a := fun n => Real.log (crossingMedian P ξ Y n)) (C := Real.log 2 + Cmax) (fun n => ?_)
      (crossingQuantile_annularQ_limit hd K hξ (by norm_num) (by norm_num) hY)
    have hs1 : 1 ≤ Real.sqrt ((n : ℝ) + 1) := Real.one_le_sqrt.2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    rw [add_assoc, add_sub_cancel_left, abs_of_nonneg (by positivity), add_mul]
    linarith [le_mul_of_one_le_right hl2 hs1]
  · have hc : ∀ ω, Continuous fun x => Y n x ω := (hY.band n).continuous
    set ĉ := crossingMedian P ξ Y n with hĉdef
    have hĉ : 0 < ĉ := crossingQuantile_pos hd P ξ Y n (hY.band n).continuous (hY.band n).measurable (by norm_num) (by norm_num)
    have hmC := measurable_crossingDistance ξ Y n (hY.band n).continuous (hY.band n).measurable
    have hhalf : ENNReal.ofReal (1 / 2) ≤ P {ω | crossingDistance ξ Y n ω ≤ ĉ} := by
      have h := (LQGMetric.le_measure_Iic_iff_lowerQuantile_le (μ := P.map (crossingDistance ξ Y n))
        (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)) (ENNReal.ofReal_lt_one.mpr (by norm_num : (1 / 2 : ℝ) < 1))).2 le_rfl
      rw [Measure.map_apply hmC measurableSet_Iic] at h
      exact h
    have hsubE : {ω | crossingDistance ξ Y n ω ≤ ĉ} ⊆
        ⋃ pr ∈ pairs, {ω | lfppSetDist ξ (fun z => Y n z ω) (obox 0 3) (cbox pr.1 ε) (cbox pr.2 ε) ≤ 2 * ĉ} := by
      intro ω hω
      have hlt : lfppSetDist ξ (fun z => Y n z ω) (obox 0 3) (lsph 0 1) (lsph 0 2) < 2 * ĉ :=
        lt_of_le_of_lt (shell_setDist_le_crossing hd0 ξ (hc ω)) (lt_of_le_of_lt hω (by linarith))
      obtain ⟨x, hx, y, hy, hxy⟩ := exists_lfppDistOn_lt (HigherDimLQGMetric.DGZ.lsph_nonempty hd0 0 zero_le_one)
        (HigherDimLQGMetric.DGZ.lsph_nonempty hd0 0 (by norm_num)) hlt
      obtain ⟨pr, hpr, hxa, hyb⟩ := hcov x hx y hy
      exact mem_iUnion₂.mpr ⟨pr, hpr, ((lfppSetDist_le hxa hyb).trans_lt hxy).le⟩
    obtain ⟨pr, hpr, hgood⟩ : ∃ pr ∈ pairs, ENNReal.ofReal (1 / (2 * (J : ℝ))) ≤
        P {ω | lfppSetDist ξ (fun z => Y n z ω) (obox 0 3) (cbox pr.1 ε) (cbox pr.2 ε) ≤ 2 * ĉ} := by
      by_contra hcon
      push Not at hcon
      have hlt := ENNReal.sum_lt_sum_of_nonempty hpne hcon
      have heq : ∑ _pr ∈ pairs, ENNReal.ofReal (1 / (2 * (J : ℝ))) = ENNReal.ofReal (1 / 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← hJdef, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1; field_simp
      rw [heq] at hlt
      exact absurd (hhalf.trans ((measure_mono hsubE).trans (measure_biUnion_finset_le pairs _))) (not_le.mpr hlt)
    have h := hCwb pr hpr hY n hn (2 * ĉ) (by positivity) hgood
    rw [Real.log_mul two_ne_zero hĉ.ne'] at h
    have h2 := mul_le_mul_of_nonneg_right (Finset.le_sup' Cw hpr) (Real.sqrt_nonneg ((n : ℝ) + 1))
    linarith

end NonposCharge.Proofs
