import PositiveQMetric.S08.Prop82CubeExteriorGood
import PositiveQMetric.S08.Prop82CubeExteriorFallback
import PositiveQMetric.S08.Prop82CubeExteriorPC
import PositiveQMetric.S08.Prop82Actual

/-!
# P2b-Corner: Proposition 8.2 in the clipped exterior of a cube (field 2's two-face clips)

QAUDIT-9 F1.2 / ruling Q38: field 2's clipped region near an edge or corner of a cube is
`s08BandK r₀ r₁ η ∩ s08Orthant clipped sg ∩ s08CubeExterior z' ρ'`, where `s08CubeExterior z' ρ' = (obox z' ρ')ᶜ`
is the closed exterior of the cube. This file proves Proposition 8.2 there, with every constant, the
budget `Y` and its moments independent of the cube (uniform over every cube with no two opposite faces
inside the band's box, `S08CubeFaceConfig (r₁ + η) z' ρ'`, whose test region is nonempty):

* `proposition_8_2_cubeExterior` — the abstract form (inputs as in `proposition_8_2_orthant`, the metric
  comparison for every set `W`);
* `proposition_8_2_cubeExterior_actual` — the actual source model (every input discharged as in
  `proposition_8_2_orthant_actual`).

The branches are `s08_cubeExt_good_branch` (the orthant good branch run in the exterior) and
`s08_cubeExt_fallback_branch` (a route-based fallback core); the records, their tail, the envelopes,
the budget and its moments are the orthant ones. The one geometric input, `S08CubeExtPathConnected d`
(the open region `band ∩ (κ-enlarged orthant) ∩ (cbox z' ρ)ᶜ` is path-connected whenever it is nonempty and
no two opposite faces of the cube lie inside the band's box), is proved for `d ≥ 3`
(`s08CubeExtPathConnected_holds`, `Prop82CubeExteriorPC`).

The test region is `s08TestBand r₀ r₁ ∩ s08Orthant clipped sg ∩ s08CubeExterior z' (ρ' + η)` (margin `η`, as
asked); it is assumed nonempty (for an empty test region no connected core exists, so the statement
would be false).
-/

noncomputable section
open Set MeasureTheory HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open ProbabilityTheory
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

set_option maxHeartbeats 1600000 in
/-- **Proposition 8.2 in the clipped exterior of a cube (abstract form).** Constants first, then
the budget `Y` (measurable, `E Y^q ≤ e^{C_q L}`), all independent of the cube; then, for every cube
`(z', ρ')` with no two opposite faces inside the band's box and a nonempty test region, one connected
core per outcome inside `s08BandK r₀ r₁ η ∩ orthant ∩ exterior` with mass at most `B_N Y_{N,L}`,
`η/2`-dense in the test region `testBand ∩ orthant ∩ exterior(ρ' + η)`, and every crossing arm of the
test region (one or `k` of them) attached inside the region at relative cost `C R_N 2^{-cL}`. -/
theorem proposition_8_2_cubeExterior (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    {ρ : Mollifier d} {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F) (hsym : ConvolutionSymmetryInput P X)
    (hX : ∀ t, Measurable (X t)) (hHm : ∀ t, Measurable (H t)) (hFm : ∀ p, Measurable (F p))
    {R_K Rρ : ℝ} (hloc : FineRestrictionInput P W F R_K Rρ) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    (Am Cn : ℕ → ℝ) (hCn : ∀ n, 0 < Cn n) {χ η₇ : ℝ}
    (h73 : S08EnvelopeRatiosInput (combinedEnvelope Am Cn) Cn χ η₇)
    {p : ℝ} (hp : 0 < p)
    (h74 : S08ReferenceUpperMomentInput P (fun k => X k) ξ p (combinedEnvelope Am Cn))
    (h55 : S08InverseCrossingTailInput P (fun n => X n) ξ Cn)
    (h214H : E21PolynomialOscillationInput P (fun m x ω => H m ω x))
    (h214X : E21PolynomialOscillationInput P (fun m x ω => X m ω x))
    (h25H : S08AbsoluteSupMomentInput P (fun m => H m))
    (h25X : S08AbsoluteSupMomentInput P (fun m => X m))
    {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η) (hηr : η ≤ r₀)
    {clipped : Finset (Fin d)} {sg : Fin d → ℤ} (hsg : IsSignVec clipped sg)
    (D : ℕ → Ω → ExtMetric (Space d))
    (hDup : ∀ (N : ℕ) (ω : Ω) (V : Set (Space d)) (x y : Space d) (hx : x ∈ V) (hy : y ∈ V),
      (D N ω).internal V (⟨x, hx⟩, ⟨y, hy⟩) ≤ weightedDistanceIn ξ (X N ω) V x y)
    (hDlow : ∀ (N : ℕ) (ω : Ω) (x y : Space d),
      ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric ξ (X N ω) x y) ≤ D N ω (x, y)) :
    ∃ (L₀ : ℕ) (C c : ℝ), 1 ≤ L₀ ∧ 0 < C ∧ 0 < c ∧
    ∃ Y : ℕ → ℕ → Ω → ℝ≥0∞, (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ N L : ℕ, L₀ ≤ L →
        ∫⁻ ω, Y N L ω ^ q ∂P ≤ ENNReal.ofReal (Real.exp (Cq * L))) ∧
    ∀ (z' : Space d) (ρ' : ℝ), S08CubeFaceConfig (r₁ + η) z' ρ' →
      (s08TestBand (d := d) r₀ r₁ ∩ s08Orthant clipped sg ∩ s08CubeExterior z' (ρ' + η)).Nonempty →
    ∃ core : ℕ → ℕ → Ω → PolygonalTrace (Space d), ∀ N L ω, L₀ ≤ L →
      IsConnected (core N L ω).trace ∧
      (core N L ω).trace ⊆ s08BandK r₀ r₁ η ∩ s08Orthant clipped sg ∩ s08CubeExterior z' ρ' ∧
      (core N L ω).mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z))) ≤
        ENNReal.ofReal (combinedEnvelope Am Cn N) * Y N L ω ∧
      (∀ x ∈ s08TestBand (d := d) r₀ r₁ ∩ s08Orthant clipped sg ∩ s08CubeExterior z' (ρ' + η),
        ∃ y ∈ (core N L ω).trace, y ∈ cbox x (η / 2)) ∧
      (∀ Parm : ℝ → Space d, (D N ω).IsCurve Parm 0 1 → (D N ω).len Parm 0 1 ≠ ⊤ →
        ContinuousOn Parm (Icc 0 1) →
        MapsTo Parm (Icc 0 1)
          (s08TestBand r₀ r₁ ∩ s08Orthant clipped sg ∩ s08CubeExterior z' (ρ' + η)) →
        (∀ i, |Parm 0 i| ≤ r₀) → (∃ i, r₁ ≤ |Parm 1 i|) →
        (D N ω).internalSetDist (s08BandK r₀ r₁ η ∩ s08Orthant clipped sg ∩ s08CubeExterior z' ρ')
            {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = Parm s}
            {y | (y : Space d) ∈ (core N L ω).trace} ≤
          ENNReal.ofReal (C * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * L)) *
            (D N ω).len Parm 0 1) ∧
      ∀ (k : ℕ) (Parms : Fin k → ℝ → Space d), (∀ j, (D N ω).IsCurve (Parms j) 0 1 ∧
          0 < (D N ω).len (Parms j) 0 1 ∧ (D N ω).len (Parms j) 0 1 ≠ ⊤ ∧
          ContinuousOn (Parms j) (Icc 0 1) ∧
          MapsTo (Parms j) (Icc 0 1)
            (s08TestBand r₀ r₁ ∩ s08Orthant clipped sg ∩ s08CubeExterior z' (ρ' + η)) ∧
          (∀ i, |Parms j 0 i| ≤ r₀) ∧ (∃ i, r₁ ≤ |Parms j 1 i|)) →
        ∃ (Q : Fin k → ℝ → Space d) (a b : Fin k → ℝ),
          (∀ j, (D N ω).IsCurve (Q j) (a j) (b j) ∧
            MapsTo (Q j) (Icc (a j) (b j))
              (s08BandK r₀ r₁ η ∩ s08Orthant clipped sg ∩ s08CubeExterior z' ρ') ∧
            (∃ s ∈ Icc (0 : ℝ) 1, Q j (a j) = Parms j s) ∧ Q j (b j) ∈ (core N L ω).trace) ∧
          ∑ j, (D N ω).len (Q j) (a j) (b j) ≤
            2 * ENNReal.ofReal (C * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * L)) *
              ∑ j, (D N ω).len (Parms j) 0 1 := by
  have hPC : S08CubeExtPathConnected d := s08CubeExtPathConnected_holds hd
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- fixed parameters
  set ε : ℝ := min 1 (Real.log 2 / 4) with hεdef
  set δ : ℝ := Real.log 2 / (4 * ξ) with hδdef
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hδ0 : 0 < δ := by positivity
  have hθ : ε + ξ * δ < Real.log 2 := by
    have h1 : ε ≤ Real.log 2 / 4 := min_le_right _ _
    have h2 : ξ * δ = Real.log 2 / 4 := by rw [hδdef]; field_simp
    linarith
  set Aosc := s08OscConst d (Rρ + 29) 1 with hAosc
  have hAosc0 : 0 < Aosc := by
    rw [hAosc]; unfold s08OscConst chainTubeConstant
    have : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
    push_cast
    have : (0 : ℝ) ≤ Rρ := hRρ
    positivity
  have hRw0 : (0 : ℝ) < r₁ + 2 * η := by linarith
  -- the records' tail and measurability, at a quantile level `q`
  obtain ⟨q₀, hq₀, hq₀1, htailq⟩ := s08Success_tail hd P hW h210 hsym hX hloc 0 (r₁ + η + 1) ξ Cn
    hCn h55 h214H h214X 1 one_pos hRw0 hε0 hε1 hδ0 hAosc0 hFm
  set q := (q₀ + 1) / 2 with hqdef
  have hq0 : 0 < q := by rw [hqdef]; linarith
  have hqq : q₀ < q := by rw [hqdef]; linarith
  have hq1 : q < 1 := by rw [hqdef]; linarith
  obtain ⟨Ct, ct, Lt, hCt, hct, htail⟩ := htailq q hqq hq1
  -- the record-outcome theorem
  obtain ⟨Crel, cg, hCrel, hcg, hgood⟩ := s08_cubeExt_good_branch hd P ρ H X F hX hξ hq0 hq1 hRρ
    hρ Am Cn hCn hp h74 hr₀ hr hη hηr (Rw := r₁ + 2 * η) le_rfl 1 one_pos hε0 hδ0 hθ hsg hPC
  -- smallness of the good depths and the fallback mesh
  have hΛ0 : 0 ≤ s08Lambda (Rρ + 29) 1 := by
    unfold s08Lambda chainTubeConstant; push_cast; linarith
  obtain ⟨Ls, hLs2, hLs⟩ := exists_small_depth hΛ0
    (lt_min (by positivity : (0 : ℝ) < η / 4) (by linarith : (0 : ℝ) < (r₁ - r₀) / 64))
  obtain ⟨J₀, hJ₀η⟩ := exists_rscale_le (by positivity : (0 : ℝ) < η / 128)
  -- envelopes
  set B := combinedEnvelope Am Cn with hBdef
  have hB : ∀ n, 0 < B n := fun n => combinedEnvelope_pos hCn n
  obtain ⟨K73, hK73, h73'⟩ := h73 1 one_pos
  obtain ⟨Kq0, hKq0, hquant⟩ := pointQuantile_le_envelope hd P (fun k => X k) (fun k => hX k) hp
    hB h74
  set Kq : ℝ := Kq0 ^ (1 / p) * (1 - q) ^ (-1 / p) with hKqdef
  have hKq : 0 < Kq := mul_pos (Real.rpow_pos_of_pos hKq0 _) (Real.rpow_pos_of_pos (by linarith) _)
  have hbq0 : ∀ n, 0 ≤ pointQuantile P (fun k => X k) ξ q n := fun n =>
    (point_quantile_pos hd P (fun k => X k) (fun k => hX k) ξ q hq0 hq1 n).le
  obtain ⟨Ag, hAg, hgm⟩ := orth_mass_normalize d B hB hK73 (fun N m hmN => (h73' N m hmN).2.2)
    hKq.le (pointQuantile P (fun k => X k) ξ q) (fun n => hquant q hq0 hq1 n) hbq0
    (R := r₁ + η / 2) (by linarith) hξ.le
  obtain ⟨Kb, κb, hKb, hκb, hBinv⟩ := envelope_inv_le_exp h73 hB
  have hTfb : IsCompact (cbox (0 : Space d) (r₁ + η)) := isCompact_cbox _ _
  have hTfbne : (cbox (0 : Space d) (r₁ + η)).Nonempty := ⟨0, fun i => by simp; linarith⟩
  have hTfbfit : cbox (0 : Space d) (r₁ + η) ⊆ HigherDimLFPP.Osc.box (0 : Space d) (r₁ + η) :=
    fun x hx => hx
  obtain ⟨A₀, hA₀, hfbenv⟩ := fallback_budget_le_envelope (by omega : 1 ≤ d)
    (Cf := s08CubeFallbackCf d r₁ η) (b := 1)
    (s08CubeFallbackCf_nonneg d (by linarith)) zero_le_one
    hξ.le hB hKb hκb hBinv J₀ hTfb hTfbne hTfbfit
  let Gfb : ℕ → ℕ → Ω → ℝ≥0∞ := fun N L ω => ENNReal.ofReal (Real.exp (A₀ * ((N : ℝ) + L + 1) +
    ξ * (2 * (d : ℝ) - 1) * ConformalDimension.Field.supAbs
      (HigherDimLFPP.Osc.box (0 : Space d) (r₁ + η)) (X N ω)))
  have hGfbm : ∀ N L, Measurable (Gfb N L) := fun N L => by
    apply ENNReal.measurable_ofReal.comp
    apply Measurable.exp
    apply measurable_const.add
    apply Measurable.const_mul
    exact (ConformalDimension.Field.measurable_supAbs
      (HigherDimLFPP.Osc.isCompact_box (0 : Space d) (r₁ + η))).comp (hX N)
  have hTg : IsCompact (cbox (0 : Space d) (r₁ + η + Rρ)) := isCompact_cbox _ _
  have hTgne : (cbox (0 : Space d) (r₁ + η + Rρ)).Nonempty := ⟨0, fun i => by simp; linarith⟩
  let Z : ℕ → Ω → ℝ≥0∞ := fun m ω =>
    armGoodDepthEnvelope Ag ξ (cbox (0 : Space d) (r₁ + η + Rρ)) (fun m => H m) m ω
  have hZm : ∀ m, Measurable (Z m) := fun m =>
    measurable_armGoodDepthEnvelope Ag ξ hTg (fun m => H m) (fun m => hHm m) m
  -- the first successful depth
  set L₀ := max (max Lt Ls) 1 with hL₀
  let E : ℕ → ℕ → Set Ω := fun N j => if L₀ ≤ j ∧ j < N then
    s08Success P ρ H X F ξ q (cbox 0 (r₁ + η + 1)) ε δ Aosc Cn 1 (r₁ + 2 * η) N j else ∅
  have hEm : ∀ N j, MeasurableSet (E N j) := by
    intro N j
    by_cases h : L₀ ≤ j ∧ j < N
    · simp only [E, h, and_self, if_true]
      exact (htail N j ((le_max_left _ _).trans ((le_max_left _ _).trans h.1)) h.2).1
    · simp only [E, h, if_false]; exact MeasurableSet.empty
  let M : ℕ → ℕ → Ω → ℕ := fun N L => firstGoodDepth L (N - 1) (E N)
  have hMm : ∀ N L, Measurable (M N L) := fun N L => measurable_firstGoodDepth L (N - 1) (hEm N)
  let Y : ℕ → ℕ → Ω → ℝ≥0∞ := fun N L => commonCoreBudget (N - 1) L (M N L) Z (Gfb N L)
  have hYm : ∀ N L, Measurable (Y N L) := by
    intro N L
    by_cases hNL : N - 1 < L
    · have : Y N L = Gfb N L := funext fun ω => by simp [Y, commonCoreBudget, hNL]
      rw [this]; exact hGfbm N L
    · have : Y N L = fun ω => if M N L ω ≤ N - 1 then Z (M N L ω) ω else Gfb N L ω :=
        funext fun ω => by simp [Y, commonCoreBudget, hNL]
      rw [this]
      exact Measurable.ite (measurableSet_le (hMm N L) measurable_const)
        (measurable_eval_index hZm (hMm N L)) (hGfbm N L)
  -- the constants
  set C := max Crel (Real.sqrt d * 17 / (r₁ - r₀)) + 1 with hCdef
  set c := min cg 1 with hcdef
  have hC : 0 < C := by have := le_max_left Crel (Real.sqrt d * 17 / (r₁ - r₀)); linarith
  have hc : 0 < c := lt_min hcg one_pos
  refine ⟨L₀, C, c, le_max_right _ _, hC, hc, Y, hYm, ?_, fun z' ρ' hcfg hne => ?_⟩
  · -- the moments of the budget, branch by branch (independent of the cube)
    intro q' hq'
    obtain ⟨CZ, hCZ, hZmom⟩ := goodDepth_envelope_moment P (fun m => H m) h25H Ag ξ hξ
      (buffer := cbox (0 : Space d) (r₁ + η + Rρ)) (R := r₁ + η + Rρ) (by linarith)
      (fun x hx => hx) (2 * q') (by positivity)
    obtain ⟨AF, hAF, hFmom⟩ := fallback_envelope_moment (by omega : 1 ≤ d) P (fun m => X m) h25X hξ
      (R := r₁ + η) (by linarith) hA₀ (2 * q') (by positivity)
    obtain ⟨Cq, hCq, hbm⟩ := commonCore_budget_moment P (A := CZ) (AF := 2 * AF)
      (D := Real.log Ct) (c := ct) hCZ.le (by positivity) hct hq'
    refine ⟨Cq, hCq, fun N L hL => ?_⟩
    have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
    refine hbm (N - 1) L hL1 (M N L) Z (Gfb N L) (hMm N L) (fun m => (hZm m).aemeasurable)
      (hGfbm N L).aemeasurable ?_ ?_ ?_ ?_ ?_
    · intro ω hLN
      by_cases h : M N L ω ≤ N - 1
      · exact (firstGoodDepth_good h).1
      · omega
    · intro ω; exact firstGoodDepth_le_succ _ _ _ _
    · intro m _; exact hZmom m
    · intro m hLm
      by_cases hmN : m < N
      · refine (measure_mono (fun ω hω => firstGoodDepth_tail_subset (E := E N) hLm
          (by omega : m ≤ N - 1) hω)).trans ?_
        have hL₀m : L₀ ≤ m := hL.trans hLm
        have hcond : L₀ ≤ m ∧ m < N := ⟨hL₀m, hmN⟩
        have hEeq : E N m = s08Success P ρ H X F ξ q (cbox 0 (r₁ + η + 1)) ε δ Aosc Cn 1
            (r₁ + 2 * η) N m := by simp only [E, hcond, and_self, if_true]
        rw [hEeq]
        refine (htail N m ((le_max_left _ _).trans ((le_max_left _ _).trans hL₀m)) hmN).2.trans
          (le_of_eq ?_)
        congr 1
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hCt, neg_mul]
      · have hempty : {ω | m < M N L ω} = ∅ := by
          ext ω
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
          show firstGoodDepth L (N - 1) (E N) ω ≤ m
          have h1 := firstGoodDepth_le_succ L (N - 1) (E N) ω
          have h2 : L ≤ m := hLm
          omega
        rw [hempty, measure_empty]; exact bot_le
    · refine (hFmom N L).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
      have hNc : (N : ℝ) ≤ ((N - 1 : ℕ) : ℝ) + 1 := by
        have : N ≤ (N - 1) + 1 := by omega
        exact_mod_cast this
      have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
      have hN0 : (0 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith

  -- the cores, for one cube
  set UK : Set (Space d) := s08BandK r₀ r₁ η ∩ s08Orthant clipped sg ∩ s08CubeExterior z' ρ'
    with hUK
  set U : Set (Space d) := s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg ∩
    s08CubeExterior z' ρ' with hU
  set TR : Set (Space d) := s08TestBand (d := d) r₀ r₁ ∩ s08Orthant clipped sg ∩
    s08CubeExterior z' (ρ' + η) with hTR
  have hUUK : U ⊆ UK := fun x hx => ⟨⟨s08Band_subset_BandK r₀ r₁ η hx.1.1, hx.1.2⟩, hx.2⟩
  have hcore : ∀ (N L : ℕ) (ω : Ω), ∃ G : PolygonalTrace (Space d), L₀ ≤ L →
      IsConnected G.trace ∧ G.trace ⊆ U ∧
      G.mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z))) ≤
        ENNReal.ofReal (B N) * Y N L ω ∧
      (∀ x ∈ TR, ∃ y ∈ G.trace, y ∈ cbox x (η / 2)) ∧
      ∀ Parm : ℝ → Space d, (D N ω).IsCurve Parm 0 1 → (D N ω).len Parm 0 1 ≠ ⊤ →
        ContinuousOn Parm (Icc 0 1) → MapsTo Parm (Icc 0 1) TR →
        (∀ i, |Parm 0 i| ≤ r₀) → (∃ i, r₁ ≤ |Parm 1 i|) →
        (D N ω).internalSetDist U
            {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = Parm s}
            {y | (y : Space d) ∈ G.trace} ≤
          ENNReal.ofReal (C * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * L)) *
            (D N ω).len Parm 0 1 := by
    intro N L ω
    by_cases hL : L₀ ≤ L
    swap
    · exact ⟨PolygonalTrace.s08Empty, fun h => absurd h hL⟩
    have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
    have hRN : 1 ≤ recordRatio Am Cn N := one_le_recordRatio Am Cn N
    by_cases hgb : L ≤ N - 1 ∧ M N L ω ≤ N - 1
    · -- the good-depth branch at the first successful depth
      have hgood' := firstGoodDepth_good (j₀ := L) (n := N - 1) (E := E N) (ω := ω) hgb.2
      generalize hmdef : firstGoodDepth L (N - 1) (E N) ω = m at hgood'
      obtain ⟨hLm, hEω⟩ := hgood'
      have hmle : m ≤ N - 1 := by rw [← hmdef]; exact hgb.2
      have hmN : m < N := by omega
      have hL₀m : L₀ ≤ m := hL.trans hLm
      have hcond : L₀ ≤ m ∧ m < N := ⟨hL₀m, hmN⟩
      have hω : ω ∈ s08Success P ρ H X F ξ q (cbox 0 (r₁ + η + 1)) ε δ Aosc Cn 1
          (r₁ + 2 * η) N m := by
        have h' := hEω
        simp only [E] at h'
        rwa [if_pos hcond] at h'
      have hLsm : Ls ≤ m := (le_max_right _ _).trans ((le_max_left _ _).trans hL₀m)
      obtain ⟨G, hGc, hGU, hGmass, hGdense, hGarm⟩ := hgood z' ρ' hcfg hne N m ω
        (hLs2.trans hLsm) hmN (hLs m hLsm) hω (D N ω) (hDup N ω) (hDlow N ω)
      refine ⟨G, fun _ => ⟨hGc, hGU, ?_, fun x hx => ?_, ?_⟩⟩
      rotate_left
      · obtain ⟨y, hy, hyx⟩ := hGdense x hx
        exact ⟨y, hy, fun i => (hyx i).trans (by linarith)⟩
      rotate_right
      · have hY : Y N L ω = Z m ω := by
          show (if N - 1 < L then Gfb N L ω else
            if firstGoodDepth L (N - 1) (E N) ω ≤ N - 1 then
              Z (firstGoodDepth L (N - 1) (E N) ω) ω else Gfb N L ω) = Z m ω
          rw [hmdef, if_neg (not_lt.mpr hgb.1), if_pos hmle]
        rw [hY]
        refine hGmass.trans ?_
        have h1 := hgm N m (sSup ((H m ω) '' cbox 0 (r₁ + η + Rρ))) hmN.le
        have h2 := sSup_image_le_supAbs hTg hTgne (H m ω)
        simp only [Z, armGoodDepthEnvelope]
        rw [← ENNReal.ofReal_mul (hB N).le]
        apply ENNReal.ofReal_le_ofReal
        refine h1.trans ?_
        apply mul_le_mul_of_nonneg_left _ (hB N).le
        apply Real.exp_le_exp.mpr
        nlinarith
      · intro Parm hcurve hlen hcont hband hstart hend
        refine (hGarm Parm hcurve hlen hcont hband hstart hend).trans
          (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
        have hR0 := (recordRatio_pos Am Cn N).le
        have hCC : Crel ≤ C := by
          have := le_max_left Crel (Real.sqrt d * 17 / (r₁ - r₀)); linarith
        have hexp : Real.exp (-(cg * Real.log 2) * m) ≤ Real.exp (-(c * Real.log 2) * L) := by
          apply Real.exp_le_exp.mpr
          have hcc : c ≤ cg := min_le_left _ _
          have hLm' : (L : ℝ) ≤ m := by exact_mod_cast hLm
          have : c * L ≤ cg * m := mul_le_mul hcc hLm' (Nat.cast_nonneg L) hcg.le
          nlinarith
        exact mul_le_mul (mul_le_mul_of_nonneg_right hCC hR0) hexp (Real.exp_pos _).le
          (by positivity)
    · -- the smooth fallback branch
      obtain ⟨G, hGc, hGU, hGmass, hGdense, hGarm⟩ := s08_cubeExt_fallback_branch hd hsg hPC hr₀
        hr hη hηr hξ zero_le_one J₀ hJ₀η B hB hcfg hne N L (X N ω)
      refine ⟨G, fun _ => ⟨hGc, hGU, ?_, hGdense, ?_⟩⟩
      · have hY : Y N L ω = Gfb N L ω := by
          by_cases hNL : N - 1 < L
          · simp only [Y, commonCoreBudget, hNL, if_true]
          · have hM : ¬ M N L ω ≤ N - 1 := fun h => hgb ⟨not_lt.mp hNL, h⟩
            simp only [Y, commonCoreBudget, hNL, if_false, hM]
        rw [hY]
        refine hGmass.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_))
        exact (hfbenv N L (X N ω)).2
      · intro Parm hcurve _ _ hband hstart hend
        refine (hGarm (D N ω) (hDup N ω) (hDlow N ω) Parm hcurve hband hstart hend).trans
          (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
        have hR0 := (recordRatio_pos Am Cn N).le
        have hCC : Real.sqrt d * 17 / (r₁ - r₀) ≤ C := by
          have := le_max_right Crel (Real.sqrt d * 17 / (r₁ - r₀)); linarith
        have hexp : Real.exp (-(1 * L) * Real.log 2) ≤ Real.exp (-(c * Real.log 2) * L) := by
          apply Real.exp_le_exp.mpr
          have hc1 : c ≤ 1 := min_le_right _ _
          have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
          nlinarith [mul_le_mul_of_nonneg_right hc1 (mul_nonneg hL0 hlog2.le)]
        have h0 : 0 ≤ Real.sqrt d * 17 / (r₁ - r₀) := by
          have : 0 < r₁ - r₀ := by linarith
          positivity
        calc Real.sqrt d * 17 / (r₁ - r₀) * Real.exp (-(1 * L) * Real.log 2)
            ≤ C * 1 * Real.exp (-(c * Real.log 2) * L) := by
              rw [mul_one]; exact mul_le_mul hCC hexp (Real.exp_pos _).le hC.le
          _ ≤ C * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * L) := by gcongr
  choose core hcoreP using hcore
  refine ⟨core, fun N L ω hL => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hcoreP N L ω hL
  have h5' : ∀ Parm : ℝ → Space d, (D N ω).IsCurve Parm 0 1 → (D N ω).len Parm 0 1 ≠ ⊤ →
      ContinuousOn Parm (Icc 0 1) → MapsTo Parm (Icc 0 1) TR →
      (∀ i, |Parm 0 i| ≤ r₀) → (∃ i, r₁ ≤ |Parm 1 i|) →
      (D N ω).internalSetDist UK
          {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = Parm s}
          {y | (y : Space d) ∈ (core N L ω).trace} ≤
        ENNReal.ofReal (C * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * L)) *
          (D N ω).len Parm 0 1 := by
    intro Parm hcurve hlen hcont hband hstart hend
    refine le_trans ?_ (h5 Parm hcurve hlen hcont hband hstart hend)
    exact internalSetDist_mono_set (D N ω) hUUK {x | ∃ s ∈ Icc (0 : ℝ) 1, x = Parm s}
      (core N L ω).trace
  refine ⟨h1, h2.trans hUUK, h3, h4, h5', fun k Parms hP => ?_⟩
  have hK : 0 < C * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * L) := by
    have := recordRatio_pos Am Cn N; positivity
  obtain ⟨Q, a, b, hQ, hsum⟩ := attach_finite_family (D N ω) UK
    {y | (y : Space d) ∈ (core N L ω).trace}
    (fun j => {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = Parms j s})
    (fun j => (D N ω).len (Parms j) 0 1) hK (fun j => (hP j).2.1) (fun j => (hP j).2.2.1)
    (fun j => h5' (Parms j) (hP j).1 (hP j).2.2.1 (hP j).2.2.2.1 (hP j).2.2.2.2.1
      (hP j).2.2.2.2.2.1 (hP j).2.2.2.2.2.2)
  refine ⟨Q, a, b, fun j => ?_, hsum⟩
  obtain ⟨hc1, hc2, ⟨x, ⟨s, hs, hxs⟩, hx⟩, ⟨y, hy, hyb⟩⟩ := hQ j
  exact ⟨hc1, hc2, ⟨s, hs, hx.trans hxs⟩, hyb ▸ hy⟩

/-- **Proposition 8.2 in the clipped exterior of a cube, actual fields (P2b-Corner).**
`proposition_8_2_cubeExterior` instantiated with the actual objects exactly as
`proposition_8_2_orthant_actual`: `H = sourceSharp Hs _`, `X = sourceStationary ρ Fd`,
`F = sourceFine ρ Fd Hs _`, the §7 envelopes `A = s08SrcA`, `C = s08SrcC` at `Q = annularQ K ξ`, and the
prelimit metric `D = s08PrelimitMetric ξ ρ Fd` (upper comparison `approximation_internal_le_any` for every
set). Constants, the budget `Y` and its moments are independent of the cube `(z', ρ')`. No named
hypothesis: the geometric input `S08CubeExtPathConnected d` is `s08CubeExtPathConnected_holds`. -/
theorem proposition_8_2_cubeExterior_actual [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    {p : ℝ} (hp : 0 < p) (hp8 : p < 1 / 8) (hpξ : 2 * p * ξ ^ 2 < ξ * annularQ K ξ)
    {R : ℕ} (hR : 0 < R) {η₇ : ℝ} (hη₇ : 0 < η₇) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {θ : ℝ≥0∞} (hθ1 : θ ≤ 1) (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hpSmall : (7 : ℝ≥0∞) ^ d * ENNReal.ofReal p₀ ≤
      θ ^ ((⌈2 * (5 * (R : ℝ) + RK + (Rρ + 1)) / (R : ℝ)⌉₊ + 1) ^ d))
    (hsmall : ENNReal.ofReal p₀ ≤ θ ^ ((⌈2 * (2 * (R : ℝ) + (RK + (Rρ + 1)))⌉₊ + 1) ^ d))
    {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η) (hηr : η ≤ r₀)
    {clipped : Finset (Fin d)} {sg : Fin d → ℤ} (hsg : IsSignVec clipped sg) :
    ∃ (L₀ : ℕ) (C c : ℝ), 1 ≤ L₀ ∧ 0 < C ∧ 0 < c ∧
    ∃ Y : ℕ → ℕ → Ω → ℝ≥0∞, (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ N L : ℕ, L₀ ≤ L →
        ∫⁻ ω, Y N L ω ^ q ∂P ≤ ENNReal.ofReal (Real.exp (Cq * L))) ∧
    ∀ (z' : Space d) (ρ' : ℝ), S08CubeFaceConfig (r₁ + η) z' ρ' →
      (s08TestBand (d := d) r₀ r₁ ∩ s08Orthant clipped sg ∩ s08CubeExterior z' (ρ' + η)).Nonempty →
    ∃ core : ℕ → ℕ → Ω → PolygonalTrace (Space d), ∀ N L ω, L₀ ≤ L →
      IsConnected (core N L ω).trace ∧
      (core N L ω).trace ⊆ s08BandK r₀ r₁ η ∩ s08Orthant clipped sg ∩ s08CubeExterior z' ρ' ∧
      (core N L ω).mass (fun z => ENNReal.ofReal (Real.exp (ξ * (sourceStationary ρ Fd) N ω z))) ≤
        ENNReal.ofReal (combinedEnvelope (s08SrcA P ξ p ρ Fd) (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N) * Y N L ω ∧
      (∀ x ∈ s08TestBand (d := d) r₀ r₁ ∩ s08Orthant clipped sg ∩ s08CubeExterior z' (ρ' + η),
        ∃ y ∈ (core N L ω).trace, y ∈ cbox x (η / 2)) ∧
      (∀ Parm : ℝ → Space d, ((s08PrelimitMetric ξ ρ Fd) N ω).IsCurve Parm 0 1 → ((s08PrelimitMetric ξ ρ Fd) N ω).len Parm 0 1 ≠ ⊤ →
        ContinuousOn Parm (Icc 0 1) →
        MapsTo Parm (Icc 0 1)
          (s08TestBand r₀ r₁ ∩ s08Orthant clipped sg ∩ s08CubeExterior z' (ρ' + η)) →
        (∀ i, |Parm 0 i| ≤ r₀) → (∃ i, r₁ ≤ |Parm 1 i|) →
        ((s08PrelimitMetric ξ ρ Fd) N ω).internalSetDist (s08BandK r₀ r₁ η ∩ s08Orthant clipped sg ∩ s08CubeExterior z' ρ')
            {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = Parm s}
            {y | (y : Space d) ∈ (core N L ω).trace} ≤
          ENNReal.ofReal (C * recordRatio (s08SrcA P ξ p ρ Fd) (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N * Real.exp (-(c * Real.log 2) * L)) *
            ((s08PrelimitMetric ξ ρ Fd) N ω).len Parm 0 1) ∧
      ∀ (k : ℕ) (Parms : Fin k → ℝ → Space d), (∀ j, ((s08PrelimitMetric ξ ρ Fd) N ω).IsCurve (Parms j) 0 1 ∧
          0 < ((s08PrelimitMetric ξ ρ Fd) N ω).len (Parms j) 0 1 ∧ ((s08PrelimitMetric ξ ρ Fd) N ω).len (Parms j) 0 1 ≠ ⊤ ∧
          ContinuousOn (Parms j) (Icc 0 1) ∧
          MapsTo (Parms j) (Icc 0 1)
            (s08TestBand r₀ r₁ ∩ s08Orthant clipped sg ∩ s08CubeExterior z' (ρ' + η)) ∧
          (∀ i, |Parms j 0 i| ≤ r₀) ∧ (∃ i, r₁ ≤ |Parms j 1 i|)) →
        ∃ (Q : Fin k → ℝ → Space d) (a b : Fin k → ℝ),
          (∀ j, ((s08PrelimitMetric ξ ρ Fd) N ω).IsCurve (Q j) (a j) (b j) ∧
            MapsTo (Q j) (Icc (a j) (b j))
              (s08BandK r₀ r₁ η ∩ s08Orthant clipped sg ∩ s08CubeExterior z' ρ') ∧
            (∃ s ∈ Icc (0 : ℝ) 1, Q j (a j) = Parms j s) ∧ Q j (b j) ∈ (core N L ω).trace) ∧
          ∑ j, ((s08PrelimitMetric ξ ρ Fd) N ω).len (Q j) (a j) (b j) ≤
            2 * ENNReal.ofReal (C * recordRatio (s08SrcA P ξ p ρ Fd) (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N * Real.exp (-(c * Real.log 2) * L)) *
              ∑ j, ((s08PrelimitMetric ξ ρ Fd) N ω).len (Parms j) 0 1 := by
  have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hp0 : 0 < ENNReal.ofReal p₀ := ENNReal.ofReal_pos.mpr hp₀
  have hp1 : ENNReal.ofReal p₀ < 1 := ENNReal.ofReal_lt_one.mpr hp₁
  exact proposition_8_2_cubeExterior hd P hW
    (convolutionDecompositionInput_source hW K hF ρ hH)
    (convolutionSymmetryInput_source hW K hF ρ)
    (measurable_sourceStationary ρ hF.measurable)
    (Bridges.measurable_sourceSharp (fun k => (hH k).continuous) (fun k => (hH k).measurable))
    (measurable_sourceFine ρ hF.measurable (fun k => (hH k).continuous)
      (fun k => (hH k).measurable))
    (fineRestrictionInput_source hW K hF ρ hH hK hRρ hρ) hRρ hρ hξ
    (s08SrcA P ξ p ρ Fd) (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd)
    (crossingEnvelope_pos (s08SrcQuantile_pos hF ρ hRpos hp0 hp1) _)
    (s08EnvelopeRatiosInput_conv (p := p) (Q := annularQ K ξ) hd hW K hF ρ hH hK hRK hRρ hρ
      S04.B2.s04WeightedErasureInput_holds hξ hRpos hη₇ hp0 hp1 hθ1 hpSmall hθ
      (s04AnnularQuantileRateInput_source hd hW K hH hξ rfl hRpos hp0 hp1))
    hp
    (s08ReferenceUpperMomentInput_conv hd hW K hF ρ hH hK hRK hRρ hρ hξ hRpos hη₇ hp hp0 hp1
      hθ1 hpSmall hθ hp8 hpξ)
    (s08InverseCrossingTailInput_conv hW K hF ρ hH hK hRK hRρ hρ hξ hR hp₀ hp₁ hθ1 hθ hsmall
      (annularQ K ξ) η₇)
    (e21PolynomialOscillationInput_source hW K hH)
    (s08_stationary_polynomial_oscillation_pairs hW K ρ hF)
    (s08AbsoluteSupMomentInput_sharpSource hW K hH)
    (s08AbsoluteSupMomentInput_stationary K ρ hW hF)
    hr₀ hr hη hηr hsg (s08PrelimitMetric ξ ρ Fd)
    (fun N ω V x y hx hy => approximation_internal_le_any ξ ρ _ (Fd ω) V x y hx hy)
    (fun N ω x y => approximation_lfppMetric_le ξ ρ _ (Fd ω) x y)

end PositiveQMetric

#print axioms PositiveQMetric.proposition_8_2_cubeExterior
#print axioms PositiveQMetric.proposition_8_2_cubeExterior_actual
