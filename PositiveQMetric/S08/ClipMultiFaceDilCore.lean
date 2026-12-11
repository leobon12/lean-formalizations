import PositiveQMetric.S08.ClipOneFaceCore
import PositiveQMetric.S08.ClipOneFaceGeom
import PositiveQMetric.S08.ClipOneFaceLaw
import PositiveQMetric.S08.Prop82CubeExteriorGeom
import PositiveQMetric.S21.T131MBridgeQDefs

/-!
# P2c-MultiFace, helper: the template inputs and monotonicity for a general template

* `s08mf_core_le_template`: S15's core excess of a working set `Kr` is at most that of any template
  `s08BandK r₀ r₁ η ∩ G` with `T ⊆ Kr`, `Kr ∩ s08TestBand r₀ r₁ ⊆ G`, arms starting in `cbox 0 r₀` and
  ending outside `obox 0 r₁` (P2a's `s08_core_le_orth` with the orthant replaced by any set `G`; same
  proof). `s08mf_core_le_cubeExt` is the cube-exterior case.
* **`S08CubeExtTemplateInput p`**: Proposition 8.2's core bound on the cube-exterior templates
  `s08BandK r₀ r₁ η ∩ s08Orthant S sg ∩ s08CubeExterior z' ρ'` in the shape of P1-OffFace's
  `S11.s08od_regionCore_srcPinned` (source model, pinned units, depth `L` explicit, `ε` quantified
  last); `L₀ C c C_q` are fixed before the cube, the cube ranges over QAUDIT-9 §F1.2(3)'s
  configurations (`S08CubeFaceConfig (r₁ + η) z' ρ'`) with a nonempty test region.
* `S08OrthTemplateInput p`: the same for the orthant templates (no cube); it is exactly the
  conclusion shape of P2a2's `S11.s08ofd_orthCore_srcPinned`, and it follows from the cube-exterior
  input with an empty cube (`s08mf_orthTemplate_of_cubeExt`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Pointwise

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15 S11 Interfaces
open Metric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)

variable {d : ℕ}

/-! ### Monotonicity for a general template -/

/-- **The clipped core is at most the template core, for any template `s08BandK r₀ r₁ η ∩ G`
(deterministic).** P2a's `s08_core_le_orth` with the orthant replaced by an arbitrary set `G`. -/
theorem s08mf_core_le_template (D : ExtMetric (Space d)) {Kr hole outer G : Set (Space d)}
    {r₀ r₁ η : ℝ} (hr : r₀ < r₁) (hη : 0 < η) (ε : ℝ)
    (hT : s08BandK r₀ r₁ η ∩ G ⊆ Kr)
    (hband : ∀ x ∈ Kr, x ∈ s08TestBand r₀ r₁ → x ∈ G)
    (hhole : ∀ x ∈ Kr, x ∈ hole → x ∈ cbox (0 : Space d) r₀)
    (houter : ∀ x ∈ Kr, x ∉ outer → x ∉ obox (0 : Space d) r₁) :
    localCoreExcess (localRho D Kr) Kr hole outer ε 1 ≤
      localCoreExcess (localRho D (s08BandK r₀ r₁ η ∩ G))
        (s08BandK r₀ r₁ η ∩ G) (cbox (0 : Space d) r₀) (obox (0 : Space d) r₁) ε 1 := by
  set T := s08BandK r₀ r₁ η ∩ G with hTdef
  have hρ : ∀ x y, localRho D Kr x y ≤ localRho D T x y := fun x y =>
    internalEDist_anti (image_mono hT) _ _
  have htrim : ∀ (P : CurveCode d) (M : ℕ), IsArmCode Kr hole outer P →
      IsLipCode (localRho D Kr) M P →
      ∃ P' : CurveCode d, IsArmCode T (cbox (0 : Space d) r₀) (obox (0 : Space d) r₁) P' ∧
        IsLipCode (localRho D T) M P' ∧ (∀ t, ∃ t', P' t = P t') ∧
        codeLen (localRho D T) P' ≤ codeLen (localRho D Kr) P := by
    intro P M hP hlip
    obtain ⟨Parm, hcurve, -, hcont, hbandP, hstart, hend, hpts, hlenle, hlipP⟩ :=
      s08_trim_code_lip D hr (hhole _ (hP.1 code0) hP.2.1) (houter _ (hP.1 code1) hP.2.2) hlip
    have hmapsT : MapsTo Parm (Icc 0 1) T := by
      intro s hs
      refine ⟨s08TestBand_subset_BandK hη (hbandP hs), ?_⟩
      obtain ⟨t, ht⟩ := hpts s hs
      exact hband _ (by rw [ht]; exact hP.1 t) (hbandP hs)
    let P' : CurveCode d := ⟨fun t => Parm t, hcont.comp_continuous continuous_subtype_val
      fun t => t.2⟩
    refine ⟨P', ⟨fun t => hmapsT t.2, ?_, ?_⟩, ?_, ?_, ?_⟩
    · show Parm 0 ∈ cbox (0 : Space d) r₀
      intro i
      simpa using hstart i
    · show Parm 1 ∉ obox (0 : Space d) r₁
      intro h
      obtain ⟨i, hi⟩ := hend
      have := h i
      simp only [PiLp.zero_apply, sub_zero] at this
      change |Parm 1 i| < r₁ at this
      linarith
    · have key : ∀ s t : Icc (0 : ℝ) 1, (s : ℝ) ≤ t →
          localRho D T (P' s) (P' t) ≤ (M : ℝ≥0∞) * edist s t := by
        intro s t hst
        have h := internalEDist_le_of_lipschitzOn (Y := D.pt '' T) hst
          (hlipP.mono (Icc_subset_Icc s.2.1 t.2.2))
          (fun u hu => ⟨Parm u, hmapsT ⟨s.2.1.trans hu.1, hu.2.trans t.2.2⟩, rfl⟩)
        have he : edist s t = ENNReal.ofReal ((t : ℝ) - s) := by
          rw [Subtype.edist_eq, edist_dist, Real.dist_eq, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr hst)]
        rw [he]
        exact h
      intro s t
      rcases le_total (s : ℝ) t with hst | hts
      · exact key s t hst
      · rw [edist_comm s t]
        change internalEDist (D.pt '' T) (D.pt (P' s)) (D.pt (P' t)) ≤ _
        rw [internalEDist_comm]
        exact key t s hts
    · intro t
      obtain ⟨t', ht'⟩ := hpts t t.2
      exact ⟨t', ht'⟩
    · unfold codeLen
      have hcongr : curveLengthWith (localRho D T) (IccExtend zero_le_one P') 0 1 =
          curveLengthWith (localRho D T) Parm 0 1 := by
        unfold curveLengthWith
        refine partitionSup_congr fun u v hu huv hv => ?_
        rw [IccExtend_of_mem zero_le_one P' ⟨hu, huv.trans hv⟩,
          IccExtend_of_mem zero_le_one P' ⟨hu.trans huv, hv⟩]
        rfl
      rw [hcongr]
      exact (s08_curveLengthWith_localRho_le_len D hcurve hmapsT).trans hlenle
  unfold localCoreExcess
  refine iSup₂_le fun x hx => ?_
  obtain ⟨hP, hQ, hPl, hQl⟩ := hx
  obtain ⟨P', hP'a, hP'l, hP'pts, hP'len⟩ := htrim _ _ hP hPl
  obtain ⟨Q', hQ'a, hQ'l, hQ'pts, hQ'len⟩ := htrim _ _ hQ hQl
  refine le_trans ?_ (le_iSup₂ (f := fun (y : (CurveCode d × CurveCode d) × ℕ)
    (_ : AdmissiblePair (localRho D T) T (cbox (0 : Space d) r₀) (obox (0 : Space d) r₁) y) =>
      coreExcessValue (localRho D T) T ε 1 y.1.1 y.1.2) ((P', Q'), x.2)
    ⟨hP'a, hQ'a, hP'l, hQ'l⟩)
  unfold coreExcessValue
  refine ENNReal.div_le_div_right (tsub_le_tsub ?_ ?_) _
  · unfold codeSetDist
    refine le_iInf fun uv => ?_
    obtain ⟨u, hu⟩ := hP'pts uv.1
    obtain ⟨v, hv⟩ := hQ'pts uv.2
    refine iInf_le_of_le (u, v) ?_
    rw [hu, hv]
    exact s08_csi_mono hT hρ _ _
  · exact mul_le_mul' le_rfl (add_le_add hP'len hQ'len)

/-- **Monotonicity for a cube-exterior template** `s08BandK r₀ r₁ η ∩ s08Orthant S sg ∩
s08CubeExterior z' ρ'` (margin `0`: every point of `Kr` in the test band lies in the orthant and in the
closed exterior). -/
theorem s08mf_core_le_cubeExt (D : ExtMetric (Space d)) {Kr hole outer : Set (Space d)}
    {r₀ r₁ η : ℝ} (hr : r₀ < r₁) (hη : 0 < η) {S : Finset (Fin d)} {sg : Fin d → ℤ}
    {z' : Space d} {ρ' : ℝ} (ε : ℝ)
    (hT : s08BandK r₀ r₁ η ∩ s08Orthant S sg ∩ s08CubeExterior z' ρ' ⊆ Kr)
    (hband : ∀ x ∈ Kr, x ∈ s08TestBand r₀ r₁ → x ∈ s08Orthant S sg ∧ x ∈ s08CubeExterior z' ρ')
    (hhole : ∀ x ∈ Kr, x ∈ hole → x ∈ cbox (0 : Space d) r₀)
    (houter : ∀ x ∈ Kr, x ∉ outer → x ∉ obox (0 : Space d) r₁) :
    localCoreExcess (localRho D Kr) Kr hole outer ε 1 ≤
      localCoreExcess (localRho D (s08BandK r₀ r₁ η ∩ s08Orthant S sg ∩ s08CubeExterior z' ρ'))
        (s08BandK r₀ r₁ η ∩ s08Orthant S sg ∩ s08CubeExterior z' ρ') (cbox (0 : Space d) r₀)
        (obox (0 : Space d) r₁) ε 1 := by
  have h := s08mf_core_le_template D (G := s08Orthant S sg ∩ s08CubeExterior z' ρ') hr hη ε
    (by rw [← inter_assoc]; exact hT) hband hhole houter
  rwa [← inter_assoc] at h

/-! ### The template inputs -/

/-- **The cube-exterior template input (Proposition 8.2 on `band ∩ orthant ∩ exterior of a cube`,
QAUDIT-9 §F1.4 item 4), in the shape of `S11.s08od_regionCore_srcPinned`.** For every template
`(r₀, r₁, η, S, sg)`: constants `L₀ C c` and one exponent function `C_q`; then for every cube
`obox z' ρ'` with no two opposite faces inside the band's box (`S08CubeFaceConfig (r₁ + η) z' ρ'`) and
a nonempty test region `s08TestBand r₀ r₁ ∩ s08Orthant S sg ∩ s08CubeExterior z' ρ'`, a measurable
family `Y_{N,L}` with `E Y_{N,L}^q ≤ e^{C_q L}` (`L ≥ L₀`) dominating, in pinned units, the source-model
core excess of the template (arms from `cbox 0 r₀` to the complement of `obox 0 r₁`, inside the template)
at every relative coefficient `ε ≥ C 2^{-cL}`. The test region has margin `0` in the cube (see the
report: the landed `proposition_8_2_cubeExterior_actual` has margin `η`). -/
def S08CubeExtTemplateInput (p : Parameters) : Prop :=
  ∀ (r₀ r₁ η : ℝ), 0 < r₀ → r₀ < r₁ → 0 < η → η ≤ r₀ →
  ∀ (S : Finset (Fin p.d)) (sg : Fin p.d → ℤ), IsSignVec S sg →
  ∃ (L₀ : ℕ) (C c : ℝ), 1 ≤ L₀ ∧ 0 < C ∧ 0 < c ∧ ∃ Cq : ℝ → ℝ,
    ∀ (z' : Space p.d) (ρ' : ℝ), S08CubeFaceConfig (r₁ + η) z' ρ' →
      (s08TestBand r₀ r₁ ∩ s08Orthant S sg ∩ s08CubeExterior z' ρ').Nonempty →
    ∃ Y : ℕ → ℕ → SrcΩ → ℝ≥0∞, (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 0 < q → ∀ N L : ℕ, L₀ ≤ L →
        ∫⁻ ω, Y N L ω ^ q ∂srcP ≤ ENNReal.ofReal (Real.exp (Cq q * L))) ∧
      ∀ (N L : ℕ) (ε : ℝ) (ω : SrcΩ), L₀ ≤ L → C * Real.exp (-(c * Real.log 2) * L) ≤ ε →
        localCoreExcess (localRho (s08PrelimitMetric p.ξ.1 p.ρ (srcFineAt p.d stdUnit) N ω)
              (s08BandK r₀ r₁ η ∩ s08Orthant S sg ∩ s08CubeExterior z' ρ'))
            (s08BandK r₀ r₁ η ∩ s08Orthant S sg ∩ s08CubeExterior z' ρ') (cbox (0 : Space p.d) r₀)
            (obox (0 : Space p.d) r₁) ε 1 ≤
          ENNReal.ofReal (i07cNormalizer p N) * Y N L ω

/-- **The orthant template input** (the conclusion shape of P2a2's `S11.s08ofd_orthCore_srcPinned`). -/
def S08OrthTemplateInput (p : Parameters) : Prop :=
  ∀ (r₀ r₁ η : ℝ), 0 < r₀ → r₀ < r₁ → 0 < η → η ≤ r₀ →
  ∀ (S : Finset (Fin p.d)) (sg : Fin p.d → ℤ), IsSignVec S sg →
  ∃ (L₀ : ℕ) (C c : ℝ), 1 ≤ L₀ ∧ 0 < C ∧ 0 < c ∧ ∃ Cq : ℝ → ℝ,
    ∃ Y : ℕ → ℕ → SrcΩ → ℝ≥0∞, (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 0 < q → ∀ N L : ℕ, L₀ ≤ L →
        ∫⁻ ω, Y N L ω ^ q ∂srcP ≤ ENNReal.ofReal (Real.exp (Cq q * L))) ∧
      ∀ (N L : ℕ) (ε : ℝ) (ω : SrcΩ), L₀ ≤ L → C * Real.exp (-(c * Real.log 2) * L) ≤ ε →
        localCoreExcess (localRho (s08PrelimitMetric p.ξ.1 p.ρ (srcFineAt p.d stdUnit) N ω)
              (s08BandK r₀ r₁ η ∩ s08Orthant S sg))
            (s08BandK r₀ r₁ η ∩ s08Orthant S sg) (cbox (0 : Space p.d) r₀)
            (obox (0 : Space p.d) r₁) ε 1 ≤
          ENNReal.ofReal (i07cNormalizer p N) * Y N L ω

/-- The exterior of a cube of radius `0` is everything (`d ≥ 1`). -/
theorem s08mf_cubeExterior_zero [NeZero d] (z' : Space d) : s08CubeExterior z' 0 = univ := by
  ext x
  simp only [mem_univ, iff_true]
  exact mem_s08CubeExterior.mpr ⟨0, abs_nonneg _⟩

/-- **The orthant templates are the cube-exterior templates with an empty cube.** -/
theorem s08mf_orthTemplate_of_cubeExt (p : Parameters) (h : S08CubeExtTemplateInput p) :
    S08OrthTemplateInput p := by
  have : NeZero p.d := ⟨by have := p.dimension; omega⟩
  intro r₀ r₁ η hr₀ hr hη hηr S sg hsg
  obtain ⟨L₀, C, c, hL₀, hC, hc, Cq, hY⟩ := h r₀ r₁ η hr₀ hr hη hηr S sg hsg
  -- the cube `obox z' 0` with `z' = (r₁ + η, …)` is empty and in configuration
  set z' : Space p.d := WithLp.toLp 2 (fun _ => r₁ + η) with hz'
  have hcfg : S08CubeFaceConfig (r₁ + η) z' 0 := fun i => Or.inr (by simp [hz'])
  -- a point of the test region: every coordinate `r₀` times the sign
  set x : Space p.d := WithLp.toLp 2 (fun k => if k ∈ S then (sg k : ℝ) * r₀ else r₀) with hx
  have hxk : ∀ k, |x k| = r₀ := fun k => by
    rw [hx]
    show |(if k ∈ S then (sg k : ℝ) * r₀ else r₀)| = r₀
    split_ifs with hk
    · rcases hsg k hk with h1 | h1 <;> rw [h1] <;> simp [abs_of_pos hr₀]
    · exact abs_of_pos hr₀
  have hne : (s08TestBand r₀ r₁ ∩ s08Orthant S sg ∩ s08CubeExterior z' 0).Nonempty := by
    refine ⟨x, ⟨⟨fun k => by rw [hxk]; exact hr.le, 0, by rw [hxk]⟩, fun k hk => ?_⟩, ?_⟩
    · show 0 ≤ (sg k : ℝ) * x k
      have : x k = (sg k : ℝ) * r₀ := by
        rw [hx]; show (if k ∈ S then (sg k : ℝ) * r₀ else r₀) = _; rw [if_pos hk]
      rw [this, ← mul_assoc]
      rcases hsg k hk with h1 | h1 <;> rw [h1] <;> norm_num <;> exact hr₀.le
    · rw [s08mf_cubeExterior_zero]; exact mem_univ _
  obtain ⟨Y, hYm, hYmom, hYb⟩ := hY z' 0 hcfg hne
  refine ⟨L₀, C, c, hL₀, hC, hc, Cq, Y, hYm, hYmom, fun N L ε ω hL hε => ?_⟩
  have := hYb N L ε ω hL hε
  rwa [s08mf_cubeExterior_zero, inter_univ] at this

end PositiveQMetric

#print axioms PositiveQMetric.s08mf_core_le_template
#print axioms PositiveQMetric.s08mf_core_le_cubeExt
#print axioms PositiveQMetric.s08mf_orthTemplate_of_cubeExt
