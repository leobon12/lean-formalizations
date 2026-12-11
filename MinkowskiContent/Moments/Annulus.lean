import MinkowskiContent.Moments.PointMoment
import MinkowskiContent.Coarse.Joint
import MinkowskiContent.Coarse.ScalingTilt
import HigherDimLQGMetric.Shell.Across
import HigherDimLQGMetric.Sec4.Lemma45Geom
import HigherDimLQGMetric.DGZ.Functionals

/-!
# Inverse moments of fixed crossings (blueprint A §A4.4; part B's I-A7; packet MA-3)

Source: [MC] end of §4.2 (inverse moments of `D_X(∂(2C), ∂((5/2)C); 3C)`); blueprint `blueprint/A.md` §A4.4 (route
**[CHANGED]**: ConformalDimension's across lower tail replaces the percolation argument).

* `lintegral_setDistIn_fieldX_rpow_neg_lt_top`: for a compact `A`, a set `B` at Euclidean distance `≥ δ > 0` from `A`
  and **any** domain `V`: `E[D_X(A, B; V)^{-s}] < ∞` for every `s > 0`.
  Proof: cover `A` by finitely many balls `B(y, δ'/4)` (`δ' = min(δ, 1)`); every path from `A` to `B` crosses some
  annulus `A(y, δ'/4, δ'/2)` (HDM's `l9b_acrossDist_le_internal`), so `D_X(A, B; V)⁻¹ ≤ Σ_y acr_y(D_X)⁻¹`; Weyl
  comparison on `B(y, δ')` (`acrossDist_eq_setDistIn` for length metrics) gives `acr_y(D_X)⁻¹ ≤ e^{ξM} acr_y(D_{h̄})⁻¹`;
  `acr_y(D_{h̄})⁻¹ ≤ 𝔰⁻¹ · hull(𝔰/acr_y)` (measurable hull of `MetricTails.across_lower`); three-factor AM–GM and
  Gaussian/exponential moments.
* Cubes (`HigherDimLFPP.DGZ.cbox c a` = closed `ℓ^∞` ball, `obox` = open): for every `c` and `a > 0`,
  `Z := D_X(∂ cbox c (2a), ∂ cbox c (5a/2); obox c (3a))` satisfies `Z > 0` for every `ω` (`cubeCross_pos`) and
  `E Z^{-s} < ∞` for every `s > 0` (`lintegral_cubeCross_rpow_neg_lt_top`). For the unit cube `C₀ = [0, 1]^d`
  (`c = (1/2, …, 1/2)`, `a = 1/2`; `cbox_unitCenter_half`) this is **I-A7** (`iA7_pos`, `iA7_lintegral_lt_top`).
* Law invariance (Borel version `setDistInB` of set distances on length metrics): every moment of a set distance of
  the rescaled fine field `X'` (`lintegral_setDistIn_fineShift_rpow_eq`) and of a translated geometry
  (`lintegral_setDistIn_translate_rpow_eq`) equals the one for `X`; in particular **I-A7 for `X'`**
  (`iA7_fineShift_lintegral_lt_top`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology
open scoped ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (DistRd ContMetric IsStrongExpMetric IsNormalizedLGF sNorm setDistIn acrossDist addFun)
open HigherDimLFPP.DGZ (cbox obox)
open MinkowskiContent.Field (fieldX couplingF)
open ConformalDimension.Chaos (hbar)

namespace MinkowskiContent.Moments

variable {d : ℕ}

/-- `abc ≤ a³ + b³ + c³` in `ℝ≥0∞`. -/
theorem mul_mul_le_pow_three (a b c : ℝ≥0∞) : a * b * c ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  set M := max a (max b c) with hM
  have ha : a ≤ M := le_max_left _ _
  have hb : b ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hc : c ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have h1 : a * b * c ≤ M ^ 3 := by
    calc a * b * c ≤ M * M * M := mul_le_mul' (mul_le_mul' ha hb) hc
      _ = M ^ 3 := by ring
  refine h1.trans ?_
  rcases max_choice a (max b c) with h | h
  · rw [hM, h]; exact le_add_right le_self_add
  · rcases max_choice b c with h' | h'
    · rw [hM, h, h']; exact le_add_right le_add_self
    · rw [hM, h, h']; exact le_add_self

/-- **Deterministic covering of a crossing by annuli.** If `A ⊆ ⋃_{y ∈ F} B(y, δ/4)` and every point of `B` is at
distance `≥ δ` from `A`, then `D(A, B; V)⁻¹ ≤ Σ_{y ∈ F} acrossDist(D; y, δ/4, δ/2)⁻¹` (any continuous metric, any `V`). -/
theorem setDistIn_inv_le_sum (D₀ : ContMetric d) (V : Set (Rd d)) {A B : Set (Rd d)} {δ : ℝ}
    (F : Finset (Rd d)) (hcov : A ⊆ ⋃ y ∈ F, ball y (δ / 4)) (hAB : ∀ a ∈ A, ∀ b ∈ B, δ ≤ ‖a - b‖) :
    (setDistIn D₀ V A B)⁻¹ ≤ ∑ y ∈ F, (acrossDist D₀ y (1 / 4 * δ) (1 / 2 * δ))⁻¹ := by
  have hle : ⨅ y ∈ F, acrossDist D₀ y (1 / 4 * δ) (1 / 2 * δ) ≤ setDistIn D₀ V A B := by
    refine le_iInf₂ fun a ha => le_iInf₂ fun b hb => ?_
    obtain ⟨y, hyF, hay⟩ := mem_iUnion₂.1 (hcov ha)
    rw [mem_ball, dist_eq_norm] at hay
    refine (iInf₂_le y hyF).trans ?_
    have hr : 1 / 4 * δ = δ / 2 / 2 := by ring
    have hr' : 1 / 2 * δ = δ / 2 := by ring
    rw [hr, hr']
    refine HigherDimLQGMetric.l9b_acrossDist_le_internal D₀ V (by linarith) ?_
    have h1 := hAB a ha b hb
    have h2 : ‖a - b‖ ≤ ‖a - y‖ + ‖b - y‖ := by
      calc ‖a - b‖ = ‖(a - y) - (b - y)‖ := by congr 1; abel
        _ ≤ ‖a - y‖ + ‖b - y‖ := norm_sub_le _ _
    linarith [norm_nonneg (a - y)]
  calc (setDistIn D₀ V A B)⁻¹ ≤ (⨅ y ∈ F, acrossDist D₀ y (1 / 4 * δ) (1 / 2 * δ))⁻¹ := ENNReal.inv_le_inv.2 hle
    _ = ⨆ y ∈ F, (acrossDist D₀ y (1 / 4 * δ) (1 / 2 * δ))⁻¹ := by simp only [ENNReal.inv_iInf]
    _ ≤ ∑ y ∈ F, (acrossDist D₀ y (1 / 4 * δ) (1 / 2 * δ))⁻¹ := iSup₂_le fun y hy =>
        Finset.single_le_sum (f := fun y => (acrossDist D₀ y (1 / 4 * δ) (1 / 2 * δ))⁻¹) (fun _ _ => zero_le) hy

theorem rpow_cube (x : ℝ≥0∞) (s : ℝ) : (x ^ s) ^ 3 = x ^ (3 * s) := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  congr 1
  push_cast
  ring

/-- **Inverse moments of a fixed crossing** (blueprint A4.4): for a strong metric `D` at `(ξ, Q)` (`d ≥ 2`, `ξ > 0`,
`Q ≥ 0`), the fine field `X` of a white noise, a compact `A`, a set `B` with `‖a − b‖ ≥ δ > 0` for `a ∈ A`, `b ∈ B`, and any
`V`: `E[D_X(A, B; V)^{-s}] < ∞` for every `s > 0`. -/
theorem lintegral_setDistIn_fieldX_rpow_neg_lt_top [NeZero d] (hd : 2 ≤ d) {ξ Q : ℝ} (hξ : 0 < ξ) (hQ : 0 ≤ Q)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ Q D) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) (V : Set (Rd d)) {A B : Set (Rd d)} (hA : IsCompact A) {δ : ℝ}
    (hδ : 0 < δ) (hAB : ∀ a ∈ A, ∀ b ∈ B, δ ≤ ‖a - b‖) {s : ℝ} (hs : 0 < s) :
    ∫⁻ ω, setDistIn (D (fieldX P W ω)) V A B ^ (-s) ∂P < ⊤ := by
  classical
  have hP := hW.isProbabilityMeasure
  set δ' : ℝ := min δ 1 with hδ'def
  have hδ'0 : 0 < δ' := lt_min hδ one_pos
  have hδ'1 : δ' ≤ 1 := min_le_right _ _
  have hAB' : ∀ a ∈ A, ∀ b ∈ B, δ' ≤ ‖a - b‖ := fun a ha b hb => (min_le_left _ _).trans (hAB a ha b hb)
  obtain ⟨T, -, hTfin, hcov⟩ := hA.finite_cover_balls (show 0 < δ' / 4 by positivity)
  set F : Finset (Rd d) := hTfin.toFinset with hFdef
  have hcovF : A ⊆ ⋃ y ∈ F, ball y (δ' / 4) := by
    intro a ha
    obtain ⟨y, hyT, hay⟩ := mem_iUnion₂.1 (hcov ha)
    exact mem_iUnion₂.2 ⟨y, hTfin.mem_toFinset.2 hyT, hay⟩
  set R₀ : ℝ := ∑ y ∈ F, ‖y‖ with hR₀def
  have hR₀ : ∀ y ∈ F, ‖y‖ ≤ R₀ := fun y hy =>
    Finset.single_le_sum (f := fun y : Rd d => ‖y‖) (fun _ _ => norm_nonneg _) hy
  obtain ⟨M, hMm, -, hMF, hMexp⟩ := MinkowskiContent.Field.exists_dominator_couplingF hd hW (R₀ + 1)
  have hT := ConformalDimension.strong_metricTails_of_nonneg hd hξ hQ hD
  have hhb : IsNormalizedLGF (hbar P W) P := ConformalDimension.Chaos.isNormalizedLGF_hbar hd hW
  obtain ⟨C₀, hC₀⟩ := hT.across_lower (1 / 4) (1 / 2) (by norm_num) (by norm_num) (3 * s + 1) (by positivity)
  set S : Rd d → Ω → ℝ≥0∞ := fun y ω => ENNReal.ofReal (sNorm ξ Q (hbar P W ω) δ' y) with hSdef
  set Y : Rd d → Ω → ℝ≥0∞ := fun y ω => S y ω / acrossDist (D (hbar P W ω)) y (1 / 4 * δ') (1 / 2 * δ')
    with hYdef
  set c : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (ξ * M ω)) with hcdef
  have hSm : ∀ y, Measurable (S y) := fun y =>
    ENNReal.measurable_ofReal.comp (measurable_sNorm hhb.1.measurable ξ Q δ' y)
  have hcm : Measurable c := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hMm))
  have hS0 : ∀ y ω, S y ω ≠ 0 := fun y ω =>
    (ENNReal.ofReal_pos.2 (HigherDimLQGMetric.sNorm_pos ξ Q (hbar P W ω) hδ'0 y)).ne'
  have hc0 : ∀ ω, c ω ≠ 0 := fun ω => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  -- a.s. domination of `D_X(A, B; V)⁻¹`
  have hdom : ∀ᵐ ω ∂P, (setDistIn (D (fieldX P W ω)) V A B)⁻¹ ≤
      ∑ y ∈ F, c ω * (S y ω)⁻¹ * tailHull P (Y y) ω := by
    filter_upwards [MinkowskiContent.Field.ae_isLength_fieldX hD hW, hD.length P (hbar P W) hhb.1.isLGFPlusCont,
      hD.ae_internal_mem_Icc hhb.1.isLGFPlusCont] with ω hLX hLh hω
    refine (setDistIn_inv_le_sum _ V F hcovF hAB').trans (Finset.sum_le_sum fun y hy => ?_)
    have hsub : HigherDimLQGMetric.annCl y (1 / 4 * δ') (1 / 2 * δ') ⊆ ball y δ' := fun x hx => by
      rw [mem_ball, dist_eq_norm]; linarith [hx.2]
    have hab : 1 / 4 * δ' < 1 / 2 * δ' := by linarith
    have hX : fieldX P W ω = addFun (hbar P W ω) (-couplingF P W ω) :=
      MinkowskiContent.Field.fieldX_eq_addFun_hbar ω
    -- (i) `acr(D_{h̄}) ≤ e^{ξM} acr(D_X)`
    have hcmp : ∀ x z, (D (hbar P W ω)).internal (ball y δ') x z ≤ c ω * (D (fieldX P W ω)).internal (ball y δ') x z := by
      intro x z
      have hFw : ∀ w ∈ ball y δ', |couplingF P W ω w| ≤ M ω := fun w hw => by
        refine hMF ω w ?_
        rw [mem_ball, dist_eq_norm] at hw
        calc ‖w‖ = ‖(w - y) + y‖ := by rw [sub_add_cancel]
          _ ≤ ‖w - y‖ + ‖y‖ := norm_add_le _ _
          _ ≤ R₀ + 1 := by linarith [hR₀ y hy]
      have h1 := (hω (-couplingF P W ω) (ball y δ') (-(ξ * M ω)) (ξ * M ω) isOpen_ball (fun w hw => by
          rw [ContinuousMap.neg_apply, mul_neg, neg_le_neg_iff]
          exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hFw w hw)) hξ.le)
        (fun w hw => by
          rw [ContinuousMap.neg_apply]
          exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (hFw w hw)) hξ.le) x z).1
      rw [← hX] at h1
      calc (D (hbar P W ω)).internal (ball y δ') x z
          = c ω * (ENNReal.ofReal (Real.exp (-(ξ * M ω))) * (D (hbar P W ω)).internal (ball y δ') x z) := by
            rw [← mul_assoc, hcdef, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
              Real.exp_zero, ENNReal.ofReal_one, one_mul]
        _ ≤ c ω * (D (fieldX P W ω)).internal (ball y δ') x z := mul_le_mul_right h1 _
    have hacr : acrossDist (D (hbar P W ω)) y (1 / 4 * δ') (1 / 2 * δ') ≤
        c ω * acrossDist (D (fieldX P W ω)) y (1 / 4 * δ') (1 / 2 * δ') := by
      rw [HigherDimLQGMetric.acrossDist_eq_setDistIn _ hLh isOpen_ball hab hsub,
        HigherDimLQGMetric.acrossDist_eq_setDistIn _ hLX isOpen_ball hab hsub]
      exact setDistIn_le_mul (hc0 ω) ENNReal.ofReal_ne_top hcmp
    -- (ii) invert
    set aX := acrossDist (D (fieldX P W ω)) y (1 / 4 * δ') (1 / 2 * δ') with haX
    set ah := acrossDist (D (hbar P W ω)) y (1 / 4 * δ') (1 / 2 * δ') with hah
    have hinv : aX⁻¹ ≤ c ω * ah⁻¹ := by
      have h1 : (c ω)⁻¹ * aX⁻¹ ≤ ah⁻¹ := by
        rw [← ENNReal.mul_inv (Or.inl (hc0 ω)) (Or.inl ENNReal.ofReal_ne_top)]
        exact ENNReal.inv_le_inv.2 hacr
      calc aX⁻¹ = c ω * ((c ω)⁻¹ * aX⁻¹) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel (hc0 ω) ENNReal.ofReal_ne_top, one_mul]
        _ ≤ c ω * ah⁻¹ := mul_le_mul_right h1 _
    -- (iii) the normalizer and the hull
    have hY : ah⁻¹ = (S y ω)⁻¹ * Y y ω := by
      show ah⁻¹ = (S y ω)⁻¹ * (S y ω / ah)
      rw [div_eq_mul_inv, ← mul_assoc, ENNReal.inv_mul_cancel (hS0 y ω) ENNReal.ofReal_ne_top, one_mul]
    calc aX⁻¹ ≤ c ω * ah⁻¹ := hinv
      _ = c ω * ((S y ω)⁻¹ * Y y ω) := by rw [hY]
      _ ≤ c ω * ((S y ω)⁻¹ * tailHull P (Y y) ω) := by gcongr; exact le_tailHull P _ ω
      _ = c ω * (S y ω)⁻¹ * tailHull P (Y y) ω := by ring
  -- moments of the three factors
  have hfin1 : ∫⁻ ω, c ω ^ (3 * s) ∂P < ⊤ := by
    have e : ∀ ω, c ω ^ (3 * s) = ENNReal.ofReal (Real.exp (3 * s * ξ * M ω)) := fun ω => by
      rw [hcdef, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by positivity), ← Real.exp_mul]
      congr 2; ring
    simp_rw [e]
    exact (hMexp (3 * s * ξ)).lintegral_lt_top
  have hfin2 : ∀ y, ∫⁻ ω, S y ω ^ (-(3 * s)) ∂P < ⊤ := fun y =>
    (lintegral_ofReal_sNorm_rpow_le hd hhb ξ Q hδ'0 hδ'1 y (-(3 * s))).trans_lt ENNReal.ofReal_lt_top
  have hfin3 : ∀ y, ∫⁻ ω, tailHull P (Y y) ω ^ (3 * s) ∂P < ⊤ := by
    intro y
    refine (lintegral_tailHull_rpow_le P (Y y) (by positivity) (le_max_right C₀ 0) fun t ht => ?_).trans_lt
      ENNReal.ofReal_lt_top
    refine le_trans (measure_mono fun ω hω => ?_) ((hC₀ P (hbar P W) hhb.1 δ' hδ'0 y t ht).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _))))
    exact ConformalDimension.lt_ofReal_inv_mul_of_lt_div (by linarith)
      (HigherDimLQGMetric.sNorm_pos ξ Q (hbar P W ω) hδ'0 y) hω
  -- integrate
  have hpt : ∀ᵐ ω ∂P, setDistIn (D (fieldX P W ω)) V A B ^ (-s) ≤
      (F.card : ℝ≥0∞) ^ s * ∑ y ∈ F, (c ω ^ (3 * s) + S y ω ^ (-(3 * s)) + tailHull P (Y y) ω ^ (3 * s)) := by
    filter_upwards [hdom] with ω hω
    rw [ENNReal.rpow_neg, ← ENNReal.inv_rpow]
    calc (setDistIn (D (fieldX P W ω)) V A B)⁻¹ ^ s
        ≤ (∑ y ∈ F, c ω * (S y ω)⁻¹ * tailHull P (Y y) ω) ^ s := ENNReal.rpow_le_rpow hω hs.le
      _ ≤ (F.card : ℝ≥0∞) ^ s * ∑ y ∈ F, (c ω * (S y ω)⁻¹ * tailHull P (Y y) ω) ^ s := finset_sum_rpow_le F _ hs
      _ ≤ _ := by
          gcongr with y hy
          rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le, ENNReal.mul_rpow_of_nonneg _ _ hs.le]
          refine (mul_mul_le_pow_three _ _ _).trans (le_of_eq ?_)
          rw [rpow_cube, rpow_cube, rpow_cube, ENNReal.inv_rpow, ← ENNReal.rpow_neg]
  have hmeas : ∀ y ∈ F, AEMeasurable (fun ω => c ω ^ (3 * s) + S y ω ^ (-(3 * s)) +
      tailHull P (Y y) ω ^ (3 * s)) P := fun y _ =>
    (((hcm.pow_const _).add ((hSm y).pow_const _)).add ((measurable_tailHull P _).pow_const _)).aemeasurable
  calc ∫⁻ ω, setDistIn (D (fieldX P W ω)) V A B ^ (-s) ∂P
      ≤ ∫⁻ ω, (F.card : ℝ≥0∞) ^ s * ∑ y ∈ F, (c ω ^ (3 * s) + S y ω ^ (-(3 * s)) +
          tailHull P (Y y) ω ^ (3 * s)) ∂P := lintegral_mono_ae hpt
    _ = (F.card : ℝ≥0∞) ^ s * ∑ y ∈ F, (∫⁻ ω, c ω ^ (3 * s) ∂P + ∫⁻ ω, S y ω ^ (-(3 * s)) ∂P +
          ∫⁻ ω, tailHull P (Y y) ω ^ (3 * s) ∂P) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hs.le (ENNReal.natCast_ne_top _)),
          lintegral_finsetSum' F hmeas]
        congr 1
        refine Finset.sum_congr rfl fun y _ => ?_
        have hm1 : Measurable fun ω => c ω ^ (3 * s) + S y ω ^ (-(3 * s)) :=
          (hcm.pow_const _).add ((hSm y).pow_const _)
        rw [lintegral_add_left hm1, lintegral_add_left (hcm.pow_const _)]
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hs.le (ENNReal.natCast_ne_top _))
        (ENNReal.sum_lt_top.2 fun y _ => ENNReal.add_lt_top.2
          ⟨ENNReal.add_lt_top.2 ⟨hfin1, hfin2 y⟩, hfin3 y⟩)

/-! ## Cubes and part B's I-A7 -/

theorem isCompact_frontier_cbox (c : Rd d) (a : ℝ) : IsCompact (frontier (cbox c a)) :=
  (HigherDimLQGMetric.DGZ.isCompact_cbox c a).of_isClosed_subset isClosed_frontier
    (HigherDimLFPP.DGZ.isClosed_cbox c a).frontier_subset

theorem exists_le_abs_of_mem_frontier_cbox {c x : Rd d} {a : ℝ} (hx : x ∈ frontier (cbox c a)) :
    ∃ i, a ≤ |x i - c i| := by
  by_contra h
  push Not at h
  exact hx.2 (interior_maximal (HigherDimLFPP.DGZ.obox_subset_cbox c a) (HigherDimLFPP.DGZ.isOpen_obox c a) h)

/-- The boundaries of `2C` and `(5/2)C` (`C = cbox c a`) are at Euclidean distance `≥ a/2`. -/
theorem half_le_norm_sub_of_frontier {c x y : Rd d} {a : ℝ} (hx : x ∈ frontier (cbox c (2 * a)))
    (hy : y ∈ frontier (cbox c (5 / 2 * a))) : a / 2 ≤ ‖x - y‖ := by
  obtain ⟨i, hi⟩ := exists_le_abs_of_mem_frontier_cbox hy
  have hxi : |x i - c i| ≤ 2 * a := (HigherDimLFPP.DGZ.isClosed_cbox c _).frontier_subset hx i
  have h1 : |x i - y i| ≤ ‖x - y‖ := by
    simpa only [PiLp.sub_apply] using HigherDimLFPP.DGZ.abs_apply_le_norm (x - y) i
  have h2 : |y i - c i| ≤ |x i - y i| + |x i - c i| := by
    rw [abs_sub_comm (x i) (y i)]
    calc |y i - c i| ≤ |y i - x i| + |x i - c i| := abs_sub_le _ _ _
      _ = _ := rfl
  linarith

/-- **Inverse moments of the cube crossing** (blueprint A4.4): for every centre `c` and half-side `a > 0`,
`Z = D_X(∂(2C), ∂((5/2)C); 3C)` with `C = cbox c a` (so `2C = cbox c (2a)`, `(5/2)C = cbox c (5a/2)`, `3C = obox c (3a)`)
has `E Z^{-s} < ∞` for every `s > 0`. -/
theorem lintegral_cubeCross_rpow_neg_lt_top [NeZero d] (hd : 2 ≤ d) {ξ Q : ℝ} (hξ : 0 < ξ) (hQ : 0 ≤ Q)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ Q D) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) (c : Rd d) {a : ℝ} (ha : 0 < a) {s : ℝ} (hs : 0 < s) :
    ∫⁻ ω, setDistIn (D (fieldX P W ω)) (obox c (3 * a)) (frontier (cbox c (2 * a)))
      (frontier (cbox c (5 / 2 * a))) ^ (-s) ∂P < ⊤ :=
  lintegral_setDistIn_fieldX_rpow_neg_lt_top hd hξ hQ hD hW _ (isCompact_frontier_cbox c _) (half_pos ha)
    (fun _ hx _ hy => half_le_norm_sub_of_frontier hx hy) hs

/-- The cube crossing is positive for every continuous metric. -/
theorem cubeCross_pos (D₀ : ContMetric d) (c : Rd d) {a : ℝ} (ha : 0 < a) :
    0 < setDistIn D₀ (obox c (3 * a)) (frontier (cbox c (2 * a))) (frontier (cbox c (5 / 2 * a))) :=
  MinkowskiContent.Coarse.setDistIn_pos D₀ _ (isCompact_frontier_cbox c _) (isCompact_frontier_cbox c _)
    (Set.disjoint_left.2 fun x hx hx' => by
      have := half_le_norm_sub_of_frontier hx hx'
      rw [sub_self, norm_zero] at this
      linarith)

/-- The centre `(1/2, …, 1/2)` of the unit cube `C₀ = [0, 1]^d`. -/
def unitCenter (d : ℕ) : Rd d := WithLp.toLp 2 fun _ => (1 / 2 : ℝ)

/-- `C₀ = cbox (unitCenter d) (1/2) = [0, 1]^d`. -/
theorem cbox_unitCenter_half : cbox (unitCenter d) (1 / 2) = {x : Rd d | ∀ i, 0 ≤ x i ∧ x i ≤ 1} := by
  ext x
  simp only [cbox, unitCenter, mem_ofPred_eq, PiLp.toLp_apply]
  refine forall_congr' fun i => ?_
  rw [abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- **I-A7, positivity**: `Z₀ = D(∂(2C₀), ∂((5/2)C₀); 3C₀) > 0` for every continuous metric (`C₀ = [0, 1]^d`). -/
theorem iA7_pos (D₀ : ContMetric d) :
    0 < setDistIn D₀ (obox (unitCenter d) (3 / 2)) (frontier (cbox (unitCenter d) 1))
      (frontier (cbox (unitCenter d) (5 / 4))) := by
  have h := cubeCross_pos D₀ (unitCenter d) (show (0 : ℝ) < 1 / 2 by norm_num)
  rwa [show (3 : ℝ) * (1 / 2) = 3 / 2 by norm_num, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    show (5 / 2 : ℝ) * (1 / 2) = 5 / 4 by norm_num] at h

/-- **I-A7, inverse moments** (part B's interface): `E Z₀^{-s} < ∞` for every `s > 0`, `Z₀ = D_X(∂(2C₀), ∂((5/2)C₀); 3C₀)`. -/
theorem iA7_lintegral_lt_top [NeZero d] (hd : 2 ≤ d) {ξ Q : ℝ} (hξ : 0 < ξ) (hQ : 0 ≤ Q)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ Q D) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) {s : ℝ} (hs : 0 < s) :
    ∫⁻ ω, setDistIn (D (fieldX P W ω)) (obox (unitCenter d) (3 / 2)) (frontier (cbox (unitCenter d) 1))
      (frontier (cbox (unitCenter d) (5 / 4))) ^ (-s) ∂P < ⊤ := by
  have h := lintegral_cubeCross_rpow_neg_lt_top hd hξ hQ hD hW (unitCenter d) (show (0 : ℝ) < 1 / 2 by norm_num) hs
  rwa [show (3 : ℝ) * (1 / 2) = 3 / 2 by norm_num, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    show (5 / 2 : ℝ) * (1 / 2) = 5 / 4 by norm_num] at h

theorem frontier_cbox_subset_obox {c : Rd d} {a b : ℝ} (hab : a < b) : frontier (cbox c a) ⊆ obox c b :=
  fun _ hx i => ((HigherDimLFPP.DGZ.isClosed_cbox c a).frontier_subset hx i).trans_lt hab

theorem frontier_cbox_nonempty [NeZero d] (c : Rd d) {a : ℝ} (ha : 0 ≤ a) : (frontier (cbox c a)).Nonempty := by
  rw [nonempty_frontier_iff]
  refine ⟨⟨c, fun i => by rw [sub_self, abs_zero]; exact ha⟩, fun h => ?_⟩
  have hx : c + (a + 1) • EuclideanSpace.single (0 : Fin d) (1 : ℝ) ∈ cbox c a := h ▸ mem_univ _
  have h0 := hx 0
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ite_true, smul_eq_mul, mul_one,
    add_sub_cancel_left] at h0
  rw [abs_of_pos (by linarith)] at h0
  linarith

/-! ## Law invariance: the rescaled fine field and translations -/

/-- A Borel function of the metric equal to `D(A, B; V)` on length metrics (`V` open, `A, B ⊆ V` nonempty). -/
def setDistInB (V A B : Set (Rd d)) (D₀ : ContMetric d) : ℝ≥0∞ :=
  ⨅ p : ℕ × ℕ, D₀.chainInf V (MinkowskiContent.Coarse.cseq A p.1) (MinkowskiContent.Coarse.cseq B p.2)

theorem measurable_setDistInB (V A B : Set (Rd d)) : Measurable (setDistInB (d := d) V A B) :=
  Measurable.iInf fun p => (HigherDimLQGMetric.ContMetric.measurable_chainInf V).comp
    (f := fun D₀ : ContMetric d => (D₀, MinkowskiContent.Coarse.cseq A p.1, MinkowskiContent.Coarse.cseq B p.2))
    (measurable_id.prodMk measurable_const)

theorem setDistIn_eq_setDistInB {D₀ : ContMetric d} (hL : D₀.IsLength) {V A B : Set (Rd d)} (hV : IsOpen V)
    (hAV : A ⊆ V) (hBV : B ⊆ V) (hA : A.Nonempty) (hB : B.Nonempty) :
    setDistIn D₀ V A B = setDistInB V A B D₀ := by
  rw [HigherDimLQGMetric.setDistIn_eq_iInf_dense D₀ hL hV hAV hBV (MinkowskiContent.Coarse.cseq_mem hA)
    (MinkowskiContent.Coarse.cseq_mem hB) (MinkowskiContent.Coarse.subset_closure_cseq A)
    (MinkowskiContent.Coarse.subset_closure_cseq B)]
  exact iInf_congr fun p => D₀.internal_eq_chainInf hL hV _ _

section Law

variable [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : WN d → Ω → ℝ}

/-- **The rescaled fine field** `X' = X^{<e^{-t}}(e^{-t} · + z)` (part B's I-A7 "for `X′`"): every moment of a set distance
of `D_{X'}` equals that of `D_X` (`V` open, `A, B ⊆ V` nonempty, any real exponent). -/
theorem lintegral_setDistIn_fineShift_rpow_eq (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) {t : ℝ}
    (ht : 0 ≤ t) (z : Rd d) {V A B : Set (Rd d)} (hV : IsOpen V) (hAV : A ⊆ V) (hBV : B ⊆ V) (hA : A.Nonempty)
    (hB : B.Nonempty) (s : ℝ) :
    ∫⁻ ω, setDistIn (D (MinkowskiContent.Field.fineShift P W t z ω)) V A B ^ s ∂P =
      ∫⁻ ω, setDistIn (D (fieldX P W ω)) V A B ^ s ∂P := by
  have hP := hW.isProbabilityMeasure
  calc ∫⁻ ω, setDistIn (D (MinkowskiContent.Field.fineShift P W t z ω)) V A B ^ s ∂P
      = ∫⁻ ω, setDistInB V A B (D (MinkowskiContent.Field.fineShift P W t z ω)) ^ s ∂P :=
        lintegral_congr_ae ((hD.length P _ (MinkowskiContent.Field.isLGFPlusCont_fineShift hW t z)).mono
          fun ω hω => by dsimp only; rw [setDistIn_eq_setDistInB hω hV hAV hBV hA hB])
    _ = ∫⁻ ω, setDistInB V A B (D (fieldX P W ω)) ^ s ∂P :=
        MinkowskiContent.Coarse.lintegral_fineShift_eq hD hW ht z (measurable_setDistInB V A B) s
    _ = ∫⁻ ω, setDistIn (D (fieldX P W ω)) V A B ^ s ∂P :=
        lintegral_congr_ae ((MinkowskiContent.Field.ae_isLength_fieldX hD hW).mono
          fun ω hω => by dsimp only; rw [setDistIn_eq_setDistInB hω hV hAV hBV hA hB])

/-- **Translations** (blueprint A4.4, "uniformly over translations"): every moment of `D_X(A + z, B + z; V + z)` equals
that of `D_X(A, B; V)` (`V` open, `A, B ⊆ V` nonempty, any real exponent). -/
theorem lintegral_setDistIn_translate_rpow_eq (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) (z : Rd d)
    {V A B : Set (Rd d)} (hV : IsOpen V) (hAV : A ⊆ V) (hBV : B ⊆ V) (hA : A.Nonempty) (hB : B.Nonempty) (s : ℝ) :
    ∫⁻ ω, setDistIn (D (fieldX P W ω)) ((fun x => x + z) '' V) ((fun x => x + z) '' A)
        ((fun x => x + z) '' B) ^ s ∂P = ∫⁻ ω, setDistIn (D (fieldX P W ω)) V A B ^ s ∂P := by
  have hP := hW.isProbabilityMeasure
  have hT : (fun x : Rd d => x + z) = fun x => (1 : ℝ) • x + z := funext fun x => by rw [one_smul]
  have hmA : Measurable fun D₀ : ContMetric d => D₀.affine 1 one_ne_zero z := by
    have h := MinkowskiContent.Coarse.measurable_affineMetric.comp
      (f := fun D₀ : ContMetric d => (D₀, z, (1 : ℝ))) (measurable_id.prodMk measurable_const)
    have e : (fun D₀ : ContMetric d => D₀.affine 1 one_ne_zero z) =
        fun D₀ => MinkowskiContent.Coarse.affineMetric z 1 D₀ :=
      funext fun D₀ => (MinkowskiContent.Coarse.affineMetric_of_ne one_ne_zero z D₀).symm
    rw [e]
    exact h
  have hXm : Measurable fun ω => D (fieldX P W ω) := hD.measurable.comp (MinkowskiContent.Field.measurable_fieldX hW)
  calc ∫⁻ ω, setDistIn (D (fieldX P W ω)) ((fun x => x + z) '' V) ((fun x => x + z) '' A)
          ((fun x => x + z) '' B) ^ s ∂P
      = ∫⁻ ω, setDistInB V A B ((D (fieldX P W ω)).affine 1 one_ne_zero z) ^ s ∂P := by
        refine lintegral_congr_ae ((MinkowskiContent.Field.ae_isLength_fieldX hD hW).mono fun ω hω => ?_)
        dsimp only
        rw [hT, ← HigherDimLQGMetric.setDistIn_affine one_ne_zero z,
          setDistIn_eq_setDistInB (HigherDimLQGMetric.ContMetric.isLength_affine one_ne_zero z hω) hV hAV hBV hA hB]
    _ = ∫⁻ D₀, setDistInB V A B D₀ ^ s ∂(P.map fun ω => (D (fieldX P W ω)).affine 1 one_ne_zero z) :=
        (lintegral_map ((measurable_setDistInB V A B).pow_const s) (hmA.comp hXm)).symm
    _ = ∫⁻ D₀, setDistInB V A B D₀ ^ s ∂(P.map fun ω => D (fieldX P W ω)) := by
        rw [MinkowskiContent.Field.map_affine_fieldX hD hW z]
    _ = ∫⁻ ω, setDistInB V A B (D (fieldX P W ω)) ^ s ∂P :=
        lintegral_map ((measurable_setDistInB V A B).pow_const s) hXm
    _ = ∫⁻ ω, setDistIn (D (fieldX P W ω)) V A B ^ s ∂P :=
        lintegral_congr_ae ((MinkowskiContent.Field.ae_isLength_fieldX hD hW).mono
          fun ω hω => by dsimp only; rw [setDistIn_eq_setDistInB hω hV hAV hBV hA hB])

/-- **I-A7 for the rescaled fine field** `X' = X^{<e^{-t}}(e^{-t} · + z)` (the form used by part B): `E Z₀(X')^{-s} < ∞`. -/
theorem iA7_fineShift_lintegral_lt_top (hd : 2 ≤ d) (hξ : 0 < ξ) (hQ : 0 ≤ Q) (hD : IsStrongExpMetric d ξ Q D)
    (hW : IsWhiteNoise P W) {t : ℝ} (ht : 0 ≤ t) (z : Rd d) {s : ℝ} (hs : 0 < s) :
    ∫⁻ ω, setDistIn (D (MinkowskiContent.Field.fineShift P W t z ω)) (obox (unitCenter d) (3 / 2))
      (frontier (cbox (unitCenter d) 1)) (frontier (cbox (unitCenter d) (5 / 4))) ^ (-s) ∂P < ⊤ := by
  rw [lintegral_setDistIn_fineShift_rpow_eq hD hW ht z (HigherDimLFPP.DGZ.isOpen_obox _ _)
    (frontier_cbox_subset_obox (by norm_num)) (frontier_cbox_subset_obox (by norm_num))
    (frontier_cbox_nonempty _ (by norm_num)) (frontier_cbox_nonempty _ (by norm_num))]
  exact iA7_lintegral_lt_top hd hξ hQ hD hW hs

end Law

end MinkowskiContent.Moments
