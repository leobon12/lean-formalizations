import PositiveQMetric.S08.Prop82Prep

/-!
# Proposition 8.2 (all-outcomes common core), SV-08.13

Paper text lines 1674–1690 (PDF p. 31): "Fix an annular band and a larger buffered annular region
`V`. For `N ≥ 0` and `L ≥ L₀`, there is a finite connected random core in `V` such that every finite
collection of crossing arms can be attached to that same core at total cost at most
`C R_N 2^{-cL} ∑_j len_{D_N}(P_j) + B_N Y_{N,L}`, `sup_N ‖Y_{N,L}‖_q ≤ e^{C_q L}` (`0 < q < ∞`)."

`proposition_8_2` is the interior cubical-template form with the quantifier order of the corrected
blueprint: constants `L₀, C, c` first, then the core and budget functions of `(N, L, ω)`, then every
outcome and every arm. For every `N`, every `L ≥ L₀` and every outcome:
* the core is one exact §6 polygonal trace, connected, inside `V = {r₀-η < ‖x‖_∞ < r₁+η}`;
* its literal mass for `e^{ξ X_N}` is at most `B_N Y_{N,L}`;
* every crossing arm is within internal distance `C R_N 2^{-cL} len_{D_N}(P)` of it (an attaching
  curve of length at most twice this follows from `exists_attachment_path`, and finitely many arms are
  joined to the one core by `oneCore_network`, the core mass counted once).
`Y_{N,L}` is measurable and every positive moment is at most `e^{C_q L}`, uniformly in `N`.

The three branches are the ones of SV-08.13: the good-depth core of `s08_good_branch` at the first
successful depth `M` (SV-08.4 records), and the smooth fallback of `s08_fallback_branch` when `N ≤ L`
or at terminal failure. The budget is the measurable envelope `Z_{N,M}` (SV-08.7) or the fallback
envelope dominating `F_{N,L}` (SV-08.10).

Named inputs (other sections): `ConvolutionDecompositionInput`, `ConvolutionSymmetryInput`,
`FineRestrictionInput` (§2/F-0, as in §3), (7.3) `S08EnvelopeRatiosInput`, (7.4)
`S08ReferenceUpperMomentInput`, (5.5) `S08InverseCrossingTailInput`, (2.14)
`E21PolynomialOscillationInput` for `H` and `X`, Lemma 2.5(1) `S08AbsoluteSupMomentInput` for `H` and
`X`. The prelimit metric `D_N(ω)` is a parameter with its two LFPP comparisons (internal distances
bounded by the constrained LFPP distances of `X_N`; distances at least the whole-space LFPP distance).
-/

noncomputable section
open Set MeasureTheory HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

theorem sSup_image_le_supAbs {T : Set (Space d)} (hT : IsCompact T) (hne : T.Nonempty)
    (f : C(Space d, ℝ)) : sSup (f '' T) ≤ ConformalDimension.Field.supAbs T f := by
  apply csSup_le (hne.image f)
  rintro _ ⟨x, hx, rfl⟩
  exact (le_abs_self _).trans (ConformalDimension.Field.abs_le_supAbs hT f hx)

/-- Evaluating a family of measurable functions at a measurable natural index is measurable. -/
theorem measurable_eval_index {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℝ≥0∞}
    (hZ : ∀ m, Measurable (Z m)) {M : Ω → ℕ} (hM : Measurable M) :
    Measurable (fun ω => Z (M ω) ω) := by
  have h : Measurable (fun p : Ω × ℕ => Z p.2 p.1) :=
    measurable_from_prod_countable_left (fun m => hZ m)
  exact h.comp (measurable_id.prodMk hM)

/-- **The coordinate-crossing clause** of Proposition 8.2 (blueprint SV-08.7, SV-08.13; used by
Lemma 9.2). A connected core that comes within sup-distance `ρ` of every test-band point contains a
crossing of every fixed coordinate interval `[u,v]` whose buffered endpoints `e₁, e₂` lie in the
test band with signed coordinates below `u - τ'` and above `v + τ'`, `τ' > ρ`: every level
`t ∈ [u,v]` is attained on the core. -/
theorem core_coordinate_crossing {G : Set (Space d)} (hG : IsConnected G) {r₀ r₁ ρ : ℝ}
    (hdense : ∀ x ∈ s08TestBand (d := d) r₀ r₁, ∃ y ∈ G, y ∈ cbox x ρ) (i : Fin d) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {u v τ' : ℝ} (hτ : ρ < τ') {e₁ e₂ : Space d}
    (he₁ : e₁ ∈ s08TestBand r₀ r₁) (he₂ : e₂ ∈ s08TestBand r₀ r₁)
    (h1 : σ * e₁ i < u - τ') (h2 : v + τ' < σ * e₂ i) :
    ∀ t ∈ Icc u v, ∃ y ∈ G, σ * y i = t := by
  obtain ⟨y₁, hy₁, hy₁e⟩ := hdense e₁ he₁
  obtain ⟨y₂, hy₂, hy₂e⟩ := hdense e₂ he₂
  have hσabs : ∀ a b : ℝ, |a - b| ≤ ρ → σ * a ≤ σ * b + ρ ∧ σ * b - ρ ≤ σ * a := by
    intro a b hab
    rw [abs_le] at hab
    rcases hσ with rfl | rfl <;> constructor <;> linarith
  have e1 := hσabs (y₁ i) (e₁ i) (hy₁e i)
  have e2 := hσabs (y₂ i) (e₂ i) (hy₂e i)
  let f : Space d → ℝ := fun y => σ * y i
  have hf : Continuous f := continuous_const.mul (by fun_prop)
  have himg : IsPreconnected (f '' G) := (hG.image f hf.continuousOn).isPreconnected
  intro t ht
  have hsub := himg.Icc_subset (mem_image_of_mem f hy₁) (mem_image_of_mem f hy₂)
  obtain ⟨y, hy, hyt⟩ := hsub ⟨by change σ * y₁ i ≤ t; linarith [ht.1],
    by change t ≤ σ * y₂ i; linarith [ht.2]⟩
  exact ⟨y, hy, hyt⟩

set_option maxHeartbeats 1600000 in
/-- **Proposition 8.2** (all-outcomes common core), interior cubical template. -/
theorem proposition_8_2 (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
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
    (D : ℕ → Ω → ExtMetric (Space d))
    (hDup : ∀ (N : ℕ) (ω : Ω) (U : Set (Space d)), IsOpen U → ∀ (x y : Space d) (hx : x ∈ U) (hy : y ∈ U),
      (D N ω).internal U (⟨x, hx⟩, ⟨y, hy⟩) ≤ weightedDistanceIn ξ (X N ω) U x y)
    (hDlow : ∀ (N : ℕ) (ω : Ω) (x y : Space d),
      ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric ξ (X N ω) x y) ≤ D N ω (x, y)) :
    ∃ (L₀ : ℕ) (C c : ℝ), 1 ≤ L₀ ∧ 0 < C ∧ 0 < c ∧
    ∃ (core : ℕ → ℕ → Ω → PolygonalTrace (Space d)) (Y : ℕ → ℕ → Ω → ℝ≥0∞),
      (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ N L : ℕ, L₀ ≤ L →
        ∫⁻ ω, Y N L ω ^ q ∂P ≤ ENNReal.ofReal (Real.exp (Cq * L))) ∧
      ∀ N L ω, L₀ ≤ L →
        IsConnected (core N L ω).trace ∧ (core N L ω).trace ⊆ s08Band (r₀ - η) (r₁ + η) ∧
        (core N L ω).mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z))) ≤
          ENNReal.ofReal (combinedEnvelope Am Cn N) * Y N L ω ∧
        (∀ x ∈ s08TestBand (d := d) r₀ r₁, ∃ y ∈ (core N L ω).trace, y ∈ cbox x (η / 4)) ∧
        ∀ Parm : ℝ → Space d, (D N ω).IsCurve Parm 0 1 → (D N ω).len Parm 0 1 ≠ ⊤ →
          ContinuousOn Parm (Icc 0 1) → MapsTo Parm (Icc 0 1) (s08TestBand r₀ r₁) →
          (∀ i, |Parm 0 i| ≤ r₀) → (∃ i, r₁ ≤ |Parm 1 i|) →
          (D N ω).internalSetDist (s08Band (r₀ - η) (r₁ + η))
              {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = Parm s}
              {y | (y : Space d) ∈ (core N L ω).trace} ≤
            ENNReal.ofReal (C * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * L)) *
              (D N ω).len Parm 0 1 := by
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
  set Aosc := s08OscConst d Rρ 1 with hAosc
  have hAosc0 : 0 < Aosc := by
    rw [hAosc]; unfold s08OscConst chainTubeConstant
    have : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
    push_cast; positivity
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
  obtain ⟨Crel, cg, hCrel, hcg, hgood⟩ := s08_good_branch_dense hd P ρ H X F hX hξ hq0 hq1 hRρ hρ
    Am Cn hCn hp h74 hr₀ hr hη hηr (Rw := r₁ + 2 * η) le_rfl 1 one_pos hε0 hδ0 hθ
  -- smallness of the good depths and the fallback mesh
  have hΛ0 : 0 ≤ s08Lambda Rρ 1 := by unfold s08Lambda chainTubeConstant; push_cast; linarith
  obtain ⟨Ls, hLs2, hLs⟩ := exists_small_depth hΛ0
    (lt_min (by positivity : (0 : ℝ) < η / 4) (by linarith : (0 : ℝ) < (r₁ - r₀) / 64))
  obtain ⟨J₀, hJ₀⟩ := exists_rscale_le (lt_min (by positivity : (0 : ℝ) < η / 4)
    (by positivity : (0 : ℝ) < r₀ / 4))
  have hJ₀η : rscale J₀ ≤ η / 4 := hJ₀.trans (min_le_left _ _)
  have hJ₀r : rscale J₀ ≤ r₀ / 4 := hJ₀.trans (min_le_right _ _)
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
  obtain ⟨Ag, hAg, hgm⟩ := good_mass_normalize d B hB hK73 (fun N m hmN => (h73' N m hmN).2.2)
    hKq.le (pointQuantile P (fun k => X k) ξ q) (fun n => hquant q hq0 hq1 n) hbq0
    (R := r₁ + η / 2) (by linarith) hξ.le
  obtain ⟨Kb, κb, hKb, hκb, hBinv⟩ := envelope_inv_le_exp h73 hB
  have hTfb : IsCompact (cbox (0 : Space d) (r₁ + η)) := isCompact_cbox _ _
  have hTfbne : (cbox (0 : Space d) (r₁ + η)).Nonempty := ⟨0, fun i => by simp; linarith⟩
  have hTfbfit : cbox (0 : Space d) (r₁ + η) ⊆ HigherDimLFPP.Osc.box (0 : Space d) (r₁ + η) :=
    fun x hx => hx
  obtain ⟨A₀, hA₀, hfbenv⟩ := fallback_budget_le_envelope (by omega : 1 ≤ d)
    (Cf := s08FallbackCf d r₁ η) (b := 1)
    (by unfold s08FallbackCf; have : 0 ≤ 2 * r₁ + η + 3 := by linarith
        positivity) zero_le_one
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
  set C := max Crel (Real.sqrt d / 2 / (r₁ - r₀)) + 1 with hCdef
  set c := min cg 1 with hcdef
  have hC : 0 < C := by have := le_max_left Crel (Real.sqrt d / 2 / (r₁ - r₀)); linarith
  have hc : 0 < c := lt_min hcg one_pos
  -- one core per outcome, on the good branch or the fallback branch
  have hcore : ∀ (N L : ℕ) (ω : Ω), ∃ G : PolygonalTrace (Space d), L₀ ≤ L →
      IsConnected G.trace ∧ G.trace ⊆ s08Band (r₀ - η) (r₁ + η) ∧
      G.mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z))) ≤
        ENNReal.ofReal (B N) * Y N L ω ∧
      (∀ x ∈ s08TestBand (d := d) r₀ r₁, ∃ y ∈ G.trace, y ∈ cbox x (η / 4)) ∧
      ∀ Parm : ℝ → Space d, (D N ω).IsCurve Parm 0 1 → (D N ω).len Parm 0 1 ≠ ⊤ →
        ContinuousOn Parm (Icc 0 1) → MapsTo Parm (Icc 0 1) (s08TestBand r₀ r₁) →
        (∀ i, |Parm 0 i| ≤ r₀) → (∃ i, r₁ ≤ |Parm 1 i|) →
        (D N ω).internalSetDist (s08Band (r₀ - η) (r₁ + η))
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
      obtain ⟨G, hGc, hGU, hGmass, hGdense, hGarm⟩ := hgood N m ω (hLs2.trans hLsm) hmN
        (hLs m hLsm) hω (D N ω) (hDup N ω) (hDlow N ω)
      refine ⟨G, fun _ => ⟨hGc, hGU, ?_, hGdense, ?_⟩⟩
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
          have := le_max_left Crel (Real.sqrt d / 2 / (r₁ - r₀)); linarith
        have hexp : Real.exp (-(cg * Real.log 2) * m) ≤ Real.exp (-(c * Real.log 2) * L) := by
          apply Real.exp_le_exp.mpr
          have hcc : c ≤ cg := min_le_left _ _
          have hLm' : (L : ℝ) ≤ m := by exact_mod_cast hLm
          have : c * L ≤ cg * m := mul_le_mul hcc hLm' (Nat.cast_nonneg L) hcg.le
          nlinarith
        exact mul_le_mul (mul_le_mul_of_nonneg_right hCC hR0) hexp (Real.exp_pos _).le
          (by positivity)
    · -- the smooth fallback branch
      obtain ⟨G, hGc, hGU, hGmass, hGdense, hGarm⟩ := s08_fallback_branch_dense hd hr₀ hr hη hηr hξ
        zero_le_one J₀ hJ₀η hJ₀r B hB N L (X N ω)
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
        have hCC : Real.sqrt d / 2 / (r₁ - r₀) ≤ C := by
          have := le_max_right Crel (Real.sqrt d / 2 / (r₁ - r₀)); linarith
        have hexp : Real.exp (-(1 * L) * Real.log 2) ≤ Real.exp (-(c * Real.log 2) * L) := by
          apply Real.exp_le_exp.mpr
          have hc1 : c ≤ 1 := min_le_right _ _
          have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
          nlinarith [mul_le_mul_of_nonneg_right hc1 (mul_nonneg hL0 hlog2.le)]
        have h0 : 0 ≤ Real.sqrt d / 2 / (r₁ - r₀) := by
          have : 0 < r₁ - r₀ := by linarith
          positivity
        calc Real.sqrt d / 2 / (r₁ - r₀) * Real.exp (-(1 * L) * Real.log 2)
            ≤ C * 1 * Real.exp (-(c * Real.log 2) * L) := by
              rw [mul_one]; exact mul_le_mul hCC hexp (Real.exp_pos _).le hC.le
          _ ≤ C * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * L) := by gcongr
  choose core hcoreP using hcore
  refine ⟨L₀, C, c, le_max_right _ _, hC, hc, core, Y, hYm, ?_, fun N L ω hL => hcoreP N L ω hL⟩
  -- the moments of the budget, branch by branch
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

end PositiveQMetric

#print axioms PositiveQMetric.proposition_8_2
#print axioms PositiveQMetric.core_coordinate_crossing
