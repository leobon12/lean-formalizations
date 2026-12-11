import PositiveQMetric.S08.ClipMultiFaceDilOGeom

/-!
# P2c-MultiFace, helper: the type-(O) near-face clips (outer cube near the hole, any number of faces)

From the orthant template input `S08OrthTemplateInput p` (the explicit-depth, `ε`-last, pinned form
of Proposition 8.2 on `s08BandK r₀ r₁ η ∩ s08Orthant S sg`; P2a2's `S11.s08ofd_orthCore_srcPinned`
has exactly this conclusion, and it also follows from `S08CubeExtTemplateInput p` with an empty cube,
`s08mf_orthTemplate_of_cubeExt`): the type-(O) clips in the form field 2's bridge consumes.

Route (P2a2-OneFaceDil's, with the orthant `{i}` replaced by the set `S` of near outer faces):
the finite template family `s08BandK (17 m_k/4) (19 m_k/4) (m_k/16) ∩ s08Orthant S (s08mfSg b)`
(`k < 21`, `S ⊆ Fin d`, `b : Fin d → Bool`), uniform constants over the family; for each clip the
corner centre `s08mfCentreO` (`s08mf_O_geom1`); for each `λ` a grid scale (`s08mf_grid`) and the
deterministic chain `s08mf_dilCore_le_code`; the dominating variable is a measurable envelope of the
translated template core at `ε_L = C 2^{-cL}` (the core is antitone in `ε`), divided by `a_{2^{-N}}`;
its moments by exact translation invariance in law of the white-noise fine field
(`Bridges.FieldTranslationInput_holds`).

Main result: `s08_outerNear_srcDilatedCorePC`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15 S11 Interfaces
open Metric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)

/-- **The type-(O) near-face clips (outer cube near the hole: one face, edges and corners), in the
form field 2's bridge consumes, from the orthant template input.** -/
theorem s08_outerNear_srcDilatedCorePC (p : Parameters) (horth : S08OrthTemplateInput p) :
    T131MSrcDilatedCoreOnPC p fun z R => s08OuterNearClip z R := by
  classical
  -- the template bound for every member of the finite family
  have htmpl : ∀ τ : Fin 21 × Finset (Fin p.d) × (Fin p.d → Bool), ∃ (L₀ : ℕ) (C c : ℝ),
      1 ≤ L₀ ∧ 0 < C ∧ 0 < c ∧
      ∃ Cq : ℝ → ℝ, ∃ Y : ℕ → ℕ → SrcΩ → ℝ≥0∞, (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 0 < q → ∀ N L : ℕ, L₀ ≤ L →
        ∫⁻ ω, Y N L ω ^ q ∂srcP ≤ ENNReal.ofReal (Real.exp (Cq q * L))) ∧
      ∀ (N L : ℕ) (ε : ℝ) (ω : SrcΩ), L₀ ≤ L → C * Real.exp (-(c * Real.log 2) * L) ≤ ε →
        localCoreExcess (localRho (s08PrelimitMetric p.ξ.1 p.ρ (srcFineAt p.d stdUnit) N ω)
              (s08BandK (17 * s08mfM τ.1 / 4) (19 * s08mfM τ.1 / 4) (s08mfM τ.1 / 16) ∩
                s08Orthant τ.2.1 (s08mfSg τ.2.2)))
            (s08BandK (17 * s08mfM τ.1 / 4) (19 * s08mfM τ.1 / 4) (s08mfM τ.1 / 16) ∩
                s08Orthant τ.2.1 (s08mfSg τ.2.2))
            (cbox (0 : Space p.d) (17 * s08mfM τ.1 / 4))
            (obox (0 : Space p.d) (19 * s08mfM τ.1 / 4)) ε 1 ≤
          ENNReal.ofReal (i07cNormalizer p N) * Y N L ω := fun τ => by
    have hm := s08mfM_pos τ.1
    exact horth _ _ _ (by positivity) (by linarith) (by positivity) (by linarith) τ.2.1
      (s08mfSg τ.2.2) (s08mfSg_isSignVec _ _)
  choose L₀t Ct ct hL₀t hCt hct Cqt Yt hYtm hYtmom hYt using htmpl
  -- constants uniform over the family
  set L₀ : ℕ := Finset.univ.sup L₀t with hL₀def
  set C : ℝ := ∑ τ, Ct τ with hCdef
  set c : ℝ := Finset.univ.inf' Finset.univ_nonempty ct with hcdef
  set Cq : ℝ → ℝ := fun q => ∑ τ, |Cqt τ q| with hCqdef
  have hCpos : 0 < C := Finset.sum_pos (fun τ _ => hCt τ) Finset.univ_nonempty
  have hcpos : 0 < c := (Finset.lt_inf'_iff _).mpr fun τ _ => hct τ
  have hL₀le : ∀ τ, L₀t τ ≤ L₀ := fun τ => Finset.le_sup (Finset.mem_univ τ)
  have hCle : ∀ τ, Ct τ ≤ C := fun τ =>
    Finset.single_le_sum (fun τ _ => (hCt τ).le) (Finset.mem_univ τ)
  have hcle : ∀ τ, c ≤ ct τ := fun τ => Finset.inf'_le _ (Finset.mem_univ τ)
  have hCqle : ∀ τ q, Cqt τ q ≤ Cq q := fun τ q => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun τ => |Cqt τ q|) (fun τ _ => abs_nonneg _) (Finset.mem_univ τ))
  have hcoef : ∀ τ (L : ℕ), Ct τ * Real.exp (-(ct τ * Real.log 2) * L) ≤
      C * Real.exp (-(c * Real.log 2) * L) := by
    intro τ L
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine mul_le_mul (hCle τ) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hCpos.le
    have : c * Real.log 2 * L ≤ ct τ * Real.log 2 * L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hcle τ) hlog2.le) (Nat.cast_nonneg L)
    linarith
  -- the fine field and its translation invariance in law
  have hF : IsFineVersion srcP (srcW p.d) (srcKernel p.d) ⟨1, zero_lt_one⟩
      (srcFineAt p.d stdUnit) := by
    have h := S11UnitProp112Small.srcFine_isFine (p := p) stdUnit
    rw [stdUnit_eq] at h ⊢
    exact h
  have hFT := Bridges.FieldTranslationInput_holds (srcW_spec p.d) (srcKernel p.d) hF p.ρ
  set X := Bridges.natStationary p.ρ (srcFineAt p.d stdUnit) with hXdef
  have hE : ∀ (N : ℕ) (ω : SrcΩ) (x y : Space p.d),
      s08PrelimitMetric p.ξ.1 p.ρ (srcFineAt p.d stdUnit) N ω (x, y) =
        weightedDistanceIn p.ξ.1 (X N ω) univ x y := fun _ _ _ _ => rfl
  have han : ∀ n : ℕ, 0 < i07cNormalizer p n := fun n => (i01_holds p).1 _
  refine ⟨L₀, C, c, hCpos, hcpos, Cq, fun z R h8 hface => ?_⟩
  obtain ⟨hO1', hO2'⟩ := hface
  have hzO : ∀ k, |z k| ≤ 4 * R + 1 := fun k => (s08_abs_le_cubicalRadius z k).trans hO2'
  have hR4 : 0 < 4 * R - 11 / 4 := by linarith
  obtain ⟨i, hi⟩ := s08mf_exists_abs_ge (z := z) (a := (4 * R - 11 / 4 + cubicalRadius z) / 2)
    (by linarith) (by linarith)
  have hi' : 4 * R - 11 / 4 < |z i| := by linarith
  filter_upwards [eventually_ge_atTop 7] with j hj
  have hδ0 : 0 < t131mBuf j := t131mBuf_pos j
  have hδ8 : t131mBuf j ≤ 1 / 8 := by
    refine (t131mBuf_anti hj).trans (le_of_eq ?_)
    unfold t131mBuf; norm_num
  set S := s08mfNearO z R with hSdef
  set b : Fin p.d → Bool := fun k => decide (0 ≤ z k) with hbdef
  set c0 := s08mfCentreO z R (t131mBuf j) with hc0def
  have hc0 : ∀ k, |c0 k| ≤ 23 / 8 := s08mf_O_centre_abs hzO hδ0.le hδ8
  obtain ⟨hT1, hB1'⟩ := s08mf_O_geom1 h8 hδ0 hzO hi'
  have hB1 : ∀ y, c0 + y ∈ cubThick (t131mBuf j) (t21r4UnitRegion z R) →
      y ∈ s08TestBand (4 : ℝ) 5 → y ∈ s08Orthant S (s08mfSg b) := fun y hy _ => hB1' y hy
  have hH1 : ∀ y, c0 + y ∈ cubThick (t131mBuf j) (cbox (0 : Space p.d) 1) →
      y ∈ cbox (0 : Space p.d) 4 := fun y hy => s08mf_hole1 hc0 hδ0.le hδ8 hy
  have hOut1 : ∀ y, c0 + y ∉ (cubThick (t131mBuf j) (obox (0 : Space p.d) 64)ᶜ)ᶜ →
      ∃ k, 5 ≤ |y k| := fun y hy => s08mf_outer1 hc0 hδ0.le hδ8 hy
  -- a grid scale for every dilation
  have hgrid : ∀ lam : ℝ, ∃ k : Fin 21, lam ∈ Icc (1 / 2 : ℝ) 1 →
      19 / 20 ≤ s08mfM k * lam ∧ s08mfM k * lam ≤ 1 := by
    intro lam
    by_cases hl : lam ∈ Icc (1 / 2 : ℝ) 1
    · obtain ⟨k, hk⟩ := s08mf_grid hl
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => absurd h hl⟩
  choose kk hkk using hgrid
  -- the template core at depth `L` as a functional of the field
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ → ℝ → C(Space p.d, ℝ) → ℝ≥0∞, ∀ L lam Yf, Φ L lam Yf =
      s08OrthCoreCode (17 * s08mfM (kk lam) / 4) (19 * s08mfM (kk lam) / 4)
        (s08mfM (kk lam) / 16) S (s08mfSg b) (C * Real.exp (-(c * Real.log 2) * L))
        (s08FieldDistEpi p.ξ.1 Yf) := ⟨_, fun _ _ _ => rfl⟩
  have hΦae : ∀ (L : ℕ) (lam : ℝ) (μ : Measure C(Space p.d, ℝ)) [IsFiniteMeasure μ],
      AEMeasurable (Φ L lam) μ := by
    intro L lam μ _
    have hfun : Φ L lam = fun Yf => s08OrthCoreCode (17 * s08mfM (kk lam) / 4)
        (19 * s08mfM (kk lam) / 4) (s08mfM (kk lam) / 16) S (s08mfSg b)
        (C * Real.exp (-(c * Real.log 2) * L)) (s08FieldDistEpi p.ξ.1 Yf) := funext (hΦ L lam)
    rw [hfun]
    exact s08OrthCoreField_aemeasurable p.ξ.1 _ _ _ S (s08mfSg b) _ μ
  have hGae : ∀ (N L : ℕ) (lam : ℝ),
      AEMeasurable (fun ω => Φ L lam (s08ShiftField (lam⁻¹ • c0) (X N ω))) srcP :=
    fun N L lam =>
      (hΦae L lam (srcP.map fun ω => s08ShiftField (lam⁻¹ • c0) (X N ω))).comp_aemeasurable
        (hFT N (lam⁻¹ • c0)).aemeasurable_fst
  choose G hGm hGge hGae' using fun N L lam => s08_exists_measurable_ge (hGae N L lam)
  refine ⟨fun N L lam ω => (ENNReal.ofReal (i07cNormalizer p N))⁻¹ * G N L lam ω,
    fun N L lam => (hGm N L lam).const_mul _, fun q hq N L lam hlam hL => ?_,
    Filter.Eventually.of_forall fun N L lam ε ω hlam hL hε => ?_⟩
  · -- moments: translation in law, then the template bound at `ε_L`
    set τ : Fin 21 × Finset (Fin p.d) × (Fin p.d → Bool) := (kk lam, S, b) with hτdef
    have hLτ : L₀t τ ≤ L := (hL₀le τ).trans hL
    have ha0 : ENNReal.ofReal (i07cNormalizer p N) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (han N)).ne'
    have hat : ENNReal.ofReal (i07cNormalizer p N) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hmomT : ∫⁻ ω, Φ L lam (X N ω) ^ q ∂srcP ≤
        ENNReal.ofReal (i07cNormalizer p N) ^ q * ENNReal.ofReal (Real.exp (Cqt τ q * L)) := by
      calc ∫⁻ ω, Φ L lam (X N ω) ^ q ∂srcP
          ≤ ∫⁻ ω, (ENNReal.ofReal (i07cNormalizer p N) * Yt τ N L ω) ^ q ∂srcP := by
            refine lintegral_mono fun ω => ENNReal.rpow_le_rpow ?_ hq.le
            rw [hΦ, ← s08_orthCore_eq_code _ (X N ω) (hE N ω)]
            exact hYt τ N L _ ω hLτ (hcoef τ L)
        _ = ENNReal.ofReal (i07cNormalizer p N) ^ q * ∫⁻ ω, Yt τ N L ω ^ q ∂srcP := by
            simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
            exact lintegral_const_mul _ ((hYtm τ N L).pow_const q)
        _ ≤ ENNReal.ofReal (i07cNormalizer p N) ^ q *
              ENNReal.ofReal (Real.exp (Cqt τ q * L)) := by
            gcongr
            exact hYtmom τ q hq N L hLτ
    have hlaw : ∫⁻ ω, Φ L lam (s08ShiftField (lam⁻¹ • c0) (X N ω)) ^ q ∂srcP =
        ∫⁻ ω, Φ L lam (X N ω) ^ q ∂srcP :=
      s08_lintegral_translate_eq (lam⁻¹ • c0) (hFT N (lam⁻¹ • c0))
        ((hΦae L lam (srcP.map (X N))).pow_const q)
    have hGq : ∫⁻ ω, G N L lam ω ^ q ∂srcP =
        ∫⁻ ω, Φ L lam (s08ShiftField (lam⁻¹ • c0) (X N ω)) ^ q ∂srcP :=
      lintegral_congr_ae ((hGae' N L lam).mono fun ω h => by simp only; rw [h])
    calc ∫⁻ ω, ((ENNReal.ofReal (i07cNormalizer p N))⁻¹ * G N L lam ω) ^ q ∂srcP
        = (ENNReal.ofReal (i07cNormalizer p N))⁻¹ ^ q * ∫⁻ ω, G N L lam ω ^ q ∂srcP := by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
          exact lintegral_const_mul _ ((hGm N L lam).pow_const q)
      _ ≤ (ENNReal.ofReal (i07cNormalizer p N))⁻¹ ^ q *
            (ENNReal.ofReal (i07cNormalizer p N) ^ q *
              ENNReal.ofReal (Real.exp (Cqt τ q * L))) := by
          rw [hGq, hlaw]
          gcongr
      _ = ENNReal.ofReal (Real.exp (Cqt τ q * L)) := by
          rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hq.le,
            ENNReal.inv_mul_cancel ha0 hat, ENNReal.one_rpow, one_mul]
      _ ≤ ENNReal.ofReal (Real.exp (Cq q * L)) :=
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (hCqle τ q) (Nat.cast_nonneg L)))
  · -- pathwise: dilated core ≤ template core of the translated field at `ε` ≤ at `ε_L` ≤ envelope
    have ha0 : ENNReal.ofReal (i07cNormalizer p N) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (han N)).ne'
    have hat : ENNReal.ofReal (i07cNormalizer p N) ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [← mul_assoc, ENNReal.mul_inv_cancel ha0 hat, one_mul]
    obtain ⟨hμ1, hμ2⟩ := hkk lam hlam
    have hlam0 : 0 < lam := lt_of_lt_of_le (by norm_num) hlam.1
    refine le_trans ?_ (hGge N L lam ω)
    rw [hΦ]
    unfold t131mSrcDilCoreQ
    refine (s08mf_dilCore_le_code _ (X N ω) (hE N ω) hlam0 hμ1 hμ2 hT1 hB1 hH1 hOut1 ε).trans ?_
    unfold s08OrthCoreCode
    exact s08mf_localCoreExcess_anti _ _ _ _ hε 1

end PositiveQMetric

#print axioms PositiveQMetric.s08_outerNear_srcDilatedCorePC
