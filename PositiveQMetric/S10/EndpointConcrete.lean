import PositiveQMetric.S10.InverseGeneral
import PositiveQMetric.S10.BoundedComparison
import HigherDimLFPP.Upper.LocalMeanShells

/-!
# SV-10.12: endpoint moments and the short-bridge estimate (11.2) at every real cutoff

Paper Theorem 11.1(3), (11.2), text lines 2088–2092, with the real-cutoff part of
its proof; blueprint step SV-10.12 ("For `t = n+θ`, split at θ … Dilated
endpoint/domain families retain a common buffer; the Euclidean separation is
multiplied by `2^θ ∈ [1,2]`. The integer estimate therefore gives the same Hölder
power up to a constant, and `b_t` is comparable to `b_n`.").

For the reference domain `B₂ = (-2,2)^d` and deterministic endpoints in
`V₀ = [-1/2,1/2]^d`: the split bound `D_{n+θ}(x,y;B₂) ≤ e^{3ξ sup|H_θ|}
D^{fine}(2^θx, 2^θy; B₂)` (`s10_point_split_dilate`; the dilated domain contains
`B₂` and the dilated endpoints stay in `[-1,1]^d`), the law of the fine field
((2.10)), the integer short-bridge estimate (7.7) at order `2p` on `[-1,1]^d`
(`S07ShortBridgeInput`), the lower point bridge `b_{n+θ} ≥ k_f b_n` and
`B_n ≤ K₁ b_n`, and Cauchy–Schwarz against Lemma 2.5(1) give
`E[(D_t(x,y;B₂)/b_t)^p] ≤ C ‖x-y‖^{β/2}` for all real `t ≥ 0`.

General domains (`s10_bridge_general`, `s10_holder_general`): on a compact `K` in an
open `U`, nearby endpoints lie in a cube `B_{2s}(x) ⊂ U` with `s = 2^{-k}`; (2.10) at
depth `k` maps it to `B₂` at cutoff `t-k`, and `b_{t-k} ≤ C_k b_t` by (11.1); bounded
cutoffs `t < k` use the straight segment. Result: `E[(D_t(x,y;U)/b_t)^p] ≤ C‖x-y‖^γ`,
`γ = min(β/4, p)`, which is (11.2). Compact families (`s10_family_moments_real`):
uniform `2p` moments in `b_t` units from (7.4) at order `4p` on the family and its
dilates (`S07DilatedFamilyMomentInput`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLFPP
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped ENNReal NNReal

namespace PositiveQMetric

open S07

variable {d : ℕ}

/-- **Deterministic split bound for point distances in `B₂`, with dilation.** -/
theorem s10_point_split_dilate {ξ : ℝ} (hξ : 0 < ξ) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (X F : Space d → ℝ) (hX : Continuous X) (hF : Continuous F) {M : ℝ}
    (hM : ∀ z ∈ obox (0 : Rd d) 2, |X z - F z| ≤ M) {x y : Rd d}
    (hx' : ((2 : ℝ) ^ θ) • x ∈ obox (0 : Rd d) 2) (hy' : ((2 : ℝ) ^ θ) • y ∈ obox (0 : Rd d) 2) :
    lfppDistOn ξ X (obox 0 2) x y ≤ Real.exp (ξ * M) *
      lfppDistOn ξ (fun z => F ((2 : ℝ) ^ (-θ) • z)) (obox (0 : Rd d) 2)
        (((2 : ℝ) ^ θ) • x) (((2 : ℝ) ^ θ) • y) := by
  set r : ℝ := (2 : ℝ) ^ (-θ) with hr
  have hrpos : 0 < r := by positivity
  have hrinv : r⁻¹ = (2 : ℝ) ^ θ := by rw [hr, Real.rpow_neg (by norm_num), inv_inv]
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have h2θ : 1 ≤ (2 : ℝ) ^ θ := Real.one_le_rpow (by norm_num) hθ0
  have h1 := lfppDistOn_le_exp_mul (ζ := ξ) (x := x) (y := y) hX hF hM
  rw [abs_of_pos hξ] at h1
  have hsim := lfppDistOn_sim_image (LinearIsometryEquiv.refl ℝ (Rd d)) (0 : Rd d) hrpos ξ F
    (obox (0 : Rd d) (2 * (2 : ℝ) ^ θ)) (((2 : ℝ) ^ θ) • x) (((2 : ℝ) ^ θ) • y)
  simp only [LinearIsometryEquiv.coe_refl, id, zero_add] at hsim
  have himg : (fun z : Rd d => r • z) '' obox (0 : Rd d) (2 * (2 : ℝ) ^ θ) = obox 0 2 := by
    have := image_obox_smul_add (x₀ := (0 : Rd d)) (c := (0 : Rd d)) hrpos (2 * (2 : ℝ) ^ θ)
    simp only [zero_add, smul_zero] at this
    rw [this, ← hrinv, show r * (2 * r⁻¹) = 2 by field_simp]
  have hpt : ∀ w : Rd d, r • (((2 : ℝ) ^ θ) • w) = w := fun w => by
    rw [smul_smul, ← hrinv, mul_inv_cancel₀ hrpos.ne', one_smul]
  rw [himg, hpt, hpt] at hsim
  have hsub : obox (0 : Rd d) 2 ⊆ obox (0 : Rd d) (2 * (2 : ℝ) ^ θ) := fun z hz i => by
    have := hz i; nlinarith
  have hmono := lfppDistOn_mono (ζ := ξ) (φ := fun z => F (r • z)) hsub
    (PcwJoined.of_convex (HigherDimLFPP.DGZ.convex_obox 0 2) hx' hy')
  have hnn := lfppDistOn_nonneg ξ (fun z => F (r • z)) (obox (0 : Rd d) (2 * (2 : ℝ) ^ θ))
    (((2 : ℝ) ^ θ) • x) (((2 : ℝ) ^ θ) • y)
  calc lfppDistOn ξ X (obox 0 2) x y ≤ Real.exp (ξ * M) * lfppDistOn ξ F (obox 0 2) x y := h1
    _ = Real.exp (ξ * M) * (r * lfppDistOn ξ (fun z => F (r • z))
          (obox (0 : Rd d) (2 * (2 : ℝ) ^ θ)) (((2 : ℝ) ^ θ) • x) (((2 : ℝ) ^ θ) • y)) := by
        rw [hsim]
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        calc r * lfppDistOn ξ (fun z => F (r • z)) (obox (0 : Rd d) (2 * (2 : ℝ) ^ θ))
              (((2 : ℝ) ^ θ) • x) (((2 : ℝ) ^ θ) • y)
            ≤ 1 * lfppDistOn ξ (fun z => F (r • z)) (obox (0 : Rd d) (2 * (2 : ℝ) ^ θ))
              (((2 : ℝ) ^ θ) • x) (((2 : ℝ) ^ θ) • y) := mul_le_mul_of_nonneg_right hr1 hnn
          _ ≤ _ := by rw [one_mul]; exact hmono

/-- **SV-10.12, real-cutoff short bridges in the reference domain.** -/
theorem s10_ref_bridge_real {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ρ : Mollifier d}
    {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F)
    {Rρ : ℝ} (hRρ : 0 < Rρ) (hSupport : ∀ z, Rρ ≤ ‖z‖ → ρ.1 z = 0)
    (hXm : ∀ t : ℝ≥0, ∀ x, Measurable (fun ω => X t ω x))
    (hHm : ∀ t : ℝ≥0, ∀ x, Measurable (fun ω => H t ω x))
    (hFm : ∀ q : CutoffPair, ∀ x, Measurable (fun ω => F q ω x))
    (hE21 : E21RealDepthSupMomentInput P H)
    {ξ : ℝ} (hξ : 0 < ξ) (B : ℕ → ℝ) (hB : ∀ n, 0 < B n) {p : ℝ} (hp : 0 < p)
    (hbridge : S07ShortBridgeInput P (fun n ω x y => lfppDistOn ξ (X n ω) (obox 0 2) x y) B
      (obox (0 : Rd d) 2) (2 * p))
    (b : ℝ≥0 → ℝ) (hb : ∀ t, 0 < b t) {kf K₁ : ℝ} (hkf : 0 < kf) (hK₁ : 0 < K₁)
    (hlow : ∀ (n : ℕ) (θ : ℝ≥0), θ ≤ 1 → kf * b n ≤ b ((n : ℝ≥0) + θ))
    (hBb : ∀ n : ℕ, B n ≤ K₁ * b n) :
    ∃ (Kc : ℝ≥0∞) (M β : ℝ), Kc < ⊤ ∧ 0 ≤ M ∧ 0 < β ∧ ∀ t : ℝ≥0,
      ∀ x ∈ cbox (0 : Rd d) (1 / 2), ∀ y ∈ cbox (0 : Rd d) (1 / 2),
        (∫⁻ ω, ENNReal.ofReal (lfppDistOn ξ (X t ω) (obox 0 2) x y / b t) ^ p ∂P) ≤
          Kc * ENNReal.ofReal (M * 2 ^ β * ‖x - y‖ ^ β) ^ (1 / (2 : ℝ)) := by
  classical
  -- the integer short bridges on `[-1,1]^d`
  obtain ⟨M, β, hM, hβ, hbr⟩ := hbridge (cbox (0 : Rd d) 1) (isCompact_cbox _ _)
    (fun z hz i => by have := hz i; linarith)
  -- the coarse exponential moment
  obtain ⟨C₁, hC₁, hmomH⟩ := hE21 (2 * p * (3 * ξ)) (2 + Rρ) (by positivity) (by positivity)
  set T : Set (Space d) := cbox (0 : Space d) (2 + Rρ) with hT
  have hTc : IsCompact T := isCompact_cbox _ _
  have hTne : T.Nonempty := ⟨0, fun i => by simp only [PiLp.zero_apply, sub_zero, abs_zero]; positivity⟩
  have : CompactSpace T := isCompact_iff_compactSpace.mp hTc
  have : Nonempty T := hTne.to_subtype
  set Sup : ℝ≥0 → Ω → ℝ := fun t ω => ⨆ x : T, |H t ω x| with hSup
  have hSupm : ∀ t, Measurable (Sup t) := fun t => LQGMetric.DDDF.measurable_iSup_of_continuous
    (X := fun (x : T) ω => |H t ω x|)
    (fun ω => ((H t ω).continuous.comp continuous_subtype_val).abs) (fun x => (hHm t x).abs)
  have hSupbd : ∀ t ω, ∀ x ∈ T, |H t ω x| ≤ Sup t ω := by
    intro t ω x hx
    have hbdd : BddAbove (Set.range fun y : T => |H t ω y|) :=
      (isCompact_range ((H t ω).continuous.comp continuous_subtype_val).abs).bddAbove
    exact le_ciSup hbdd ⟨x, hx⟩
  set A := K₁ / kf with hA
  have hApos : 0 < A := by positivity
  set KW : ℝ≥0∞ := ENNReal.ofReal (A ^ (2 * p)) * ENNReal.ofReal (Real.exp (C₁ * 2)) with hKW
  refine ⟨KW ^ (1 / (2 : ℝ)), M, β, ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (by simp [hKW, ENNReal.mul_eq_top]), hM, hβ, fun t x hx y hy => ?_⟩
  set n := ⌊(t : ℝ)⌋₊ with hn
  set θ : ℝ≥0 := t - (n : ℝ≥0) with hθ
  have hnt : (n : ℝ≥0) ≤ t := by
    have h : ((n : ℝ)) ≤ (t : ℝ) := Nat.floor_le t.2
    exact_mod_cast h
  have htn : t = (n : ℝ≥0) + θ := by rw [hθ, add_tsub_cancel_of_le hnt]
  have hθ1 : θ ≤ 1 := by
    have h1 : (t : ℝ) < (n : ℝ) + 1 := Nat.lt_floor_add_one (t : ℝ)
    have : (θ : ℝ) = (t : ℝ) - n := by rw [hθ, NNReal.coe_sub hnt]; simp
    have h2 : (θ : ℝ) ≤ 1 := by rw [this]; linarith
    exact_mod_cast h2
  set pp : CutoffPair := ⟨((θ : ℝ≥0), (n : ℝ≥0) + θ), le_add_self⟩ with hpp
  set Good : Set Ω := {ω | X pp.1.2 ω = coarseConvolution ρ (fun t => H t ω) pp.1.1 pp.1.2 +
    F pp ω} with hGood
  have hGood1 : ∀ᵐ ω ∂P, ω ∈ Good := (h210 pp).1
  set r : ℝ := (2 : ℝ) ^ (-(θ : ℝ)) with hr
  set s2 : ℝ := (2 : ℝ) ^ (θ : ℝ) with hs2
  have hs2le : s2 ≤ 2 := by
    calc s2 ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by exact_mod_cast hθ1)
      _ = 2 := Real.rpow_one 2
  have hs2pos : 0 < s2 := by positivity
  have hdil : ∀ w ∈ cbox (0 : Rd d) (1 / 2), s2 • w ∈ cbox (0 : Rd d) 1 := fun w hw i => by
    have := hw i
    simp only [PiLp.zero_apply, sub_zero, PiLp.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos hs2pos] at this ⊢
    nlinarith
  have hdilo : ∀ w ∈ cbox (0 : Rd d) (1 / 2), s2 • w ∈ obox (0 : Rd d) 2 := fun w hw i => by
    have := hdil w hw i; linarith
  set Dp : Ω → ℝ := fun ω => lfppDistOn ξ (fun z => F pp ω (r • z)) (obox (0 : Rd d) 2)
    (s2 • x) (s2 • y) with hDp
  -- the pointwise product bound
  set W : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (A * Real.exp (3 * ξ * Sup θ ω)) with hW
  set Fz : Ω → ℝ≥0∞ := fun ω => if ω ∈ Good then ENNReal.ofReal (Dp ω / B n) else ⊤ with hFz
  have hZ : ∀ ω, ENNReal.ofReal (lfppDistOn ξ (X t ω) (obox 0 2) x y / b t) ≤ W ω * Fz ω := by
    intro ω
    by_cases hω : ω ∈ Good
    · simp only [hFz, if_pos hω, hW]
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hsplit' : X pp.1.2 ω = coarseConvolution ρ (fun t => H t ω) pp.1.1 pp.1.2 + F pp ω :=
        hω
      have hco : ∀ z ∈ obox (0 : Rd d) 2, |X t ω z - F pp ω z| ≤ 3 * Sup θ ω := by
        intro z hz
        have hzT : z ∈ T := fun i => by have := hz i; linarith
        have hHz : |H θ ω z| ≤ Sup θ ω := hSupbd θ ω z hzT
        have hdev := mollified_ofCont_deviation_le ρ (dyadicScale ((n : ℝ≥0) + θ)) (H θ ω) z
          (b := 2 * Sup θ ω) (fun y' hy' => by
            have hdist := norm_sub_lt_of_mollifierTest_ne_zero ρ (dyadicScale ((n : ℝ≥0) + θ))
              hSupport hy'
            have hscale : (dyadicScale ((n : ℝ≥0) + θ)).1 ≤ 1 := by
              change (2 : ℝ) ^ (-(((n : ℝ≥0) + θ : ℝ≥0) : ℝ)) ≤ 1
              exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
                have := ((n : ℝ≥0) + θ).2; linarith)
            have hd' : ‖z - y'‖ ≤ Rρ := hdist.le.trans (mul_le_of_le_one_right hRρ.le hscale)
            have hyT : y' ∈ T := by
              intro i
              have hi := HigherDimLFPP.DGZ.abs_apply_le_norm (z - y') i
              rw [PiLp.sub_apply] at hi
              have hzi := hz i
              simp only [PiLp.zero_apply, sub_zero] at hzi ⊢
              have := abs_sub_abs_le_abs_sub (y' i) (z i)
              rw [abs_sub_comm] at hi
              linarith
            have hHy : |H θ ω y'| ≤ Sup θ ω := hSupbd θ ω y' hyT
            calc |H θ ω y' - H θ ω z| ≤ |H θ ω y'| + |H θ ω z| := abs_sub _ _
              _ ≤ 2 * Sup θ ω := by linarith)
        have hX : X t ω z = coarseConvolution ρ (fun t => H t ω) θ ((n : ℝ≥0) + θ) z + F pp ω z := by
          have := congrArg (fun f : C(Space d, ℝ) => f z) hsplit'
          rw [htn]
          simpa only [hpp, ContinuousMap.add_apply] using this
        rw [hX, add_sub_cancel_right]
        have hc' : coarseConvolution ρ (fun t => H t ω) θ ((n : ℝ≥0) + θ) z =
            mollifiedField ρ (dyadicScale ((n : ℝ≥0) + θ)) (HigherDimLQGMetric.ofCont (H θ ω)) z := rfl
        rw [hc']
        have := abs_sub_abs_le_abs_sub
          (mollifiedField ρ (dyadicScale ((n : ℝ≥0) + θ)) (HigherDimLQGMetric.ofCont (H θ ω)) z)
          (H θ ω z)
        linarith
      have hsp := s10_point_split_dilate hξ θ.2 (X t ω) (F pp ω) (X t ω).continuous
        (F pp ω).continuous hco (hdilo x hx) (hdilo y hy)
      have hbt : kf * B n / K₁ ≤ b t := by
        rw [htn]
        have h1 := hlow n θ hθ1
        have h2 := hBb n
        rw [div_le_iff₀ hK₁]
        nlinarith [hkf]
      have hbtpos : 0 < kf * B n / K₁ := by have := hB n; positivity
      have hDnn : 0 ≤ lfppDistOn ξ (X t ω) (obox 0 2) x y := lfppDistOn_nonneg _ _ _ _ _
      have hDpnn : 0 ≤ Dp ω := lfppDistOn_nonneg _ _ _ _ _
      calc lfppDistOn ξ (X t ω) (obox 0 2) x y / b t
          ≤ lfppDistOn ξ (X t ω) (obox 0 2) x y / (kf * B n / K₁) :=
            div_le_div_of_nonneg_left hDnn hbtpos hbt
        _ ≤ Real.exp (ξ * (3 * Sup θ ω)) * Dp ω / (kf * B n / K₁) :=
            div_le_div_of_nonneg_right hsp hbtpos.le
        _ = A * Real.exp (3 * ξ * Sup θ ω) * (Dp ω / B n) := by
            rw [hA]; field_simp
    · simp only [hFz, if_neg hω, hW]
      rw [ENNReal.mul_top (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)]
      exact le_top
  -- measurability
  have hWm : Measurable W :=
    (((Real.measurable_exp.comp (measurable_const.mul (hSupm θ))).const_mul A)).ennreal_ofReal
  have hDpm : Measurable Dp := measurable_lfppDistOn (H := fun z ω => F pp ω (r • z))
    (fun ω => (F pp ω).continuous.comp (continuous_const_smul r)) (fun z => hFm pp _)
    (HigherDimLFPP.DGZ.isOpen_obox _ _) ξ _ _
  have hFz_ae : Fz =ᵐ[P] fun ω => ENNReal.ofReal (Dp ω / B n) := by
    filter_upwards [hGood1] with ω hω
    simp only [hFz, if_pos hω]
  have hFzm : AEMeasurable Fz P :=
    ((hDpm.div_const _).ennreal_ofReal).aemeasurable.congr hFz_ae.symm
  have hcs := s10_split_lintegral_moment P hWm.aemeasurable hFzm hZ hp
  -- the coarse moment
  have hW2 : (∫⁻ ω, W ω ^ (2 * p) ∂P) ≤ KW := by
    have hθr : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ1
    have hpt : ∀ ω, W ω ^ (2 * p) = ENNReal.ofReal (A ^ (2 * p)) *
        ENNReal.ofReal (Real.exp (2 * p * (3 * ξ) * Sup θ ω)) := by
      intro ω
      simp only [hW]
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        Real.mul_rpow hApos.le (Real.exp_pos _).le, ← Real.exp_mul,
        ENNReal.ofReal_mul (by positivity)]
      congr 2; ring
    simp_rw [hpt]
    have hmeasE : Measurable fun ω => ENNReal.ofReal (Real.exp (2 * p * (3 * ξ) * Sup θ ω)) :=
      (Real.measurable_exp.comp ((hSupm θ).const_mul _)).ennreal_ofReal
    rw [lintegral_const_mul _ hmeasE, hKW]
    gcongr
    have hint := (hmomH θ).1
    have hle := (hmomH θ).2
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => (Real.exp_pos _).le)]
    apply ENNReal.ofReal_le_ofReal
    refine hle.trans (Real.exp_le_exp.mpr ?_)
    nlinarith
  -- the fine moment, through the law of the fine field and (7.7)
  have hF2 : (∫⁻ ω, Fz ω ^ (2 * p) ∂P) ≤ ENNReal.ofReal (M * 2 ^ β * ‖x - y‖ ^ β) := by
    rw [lintegral_congr_ae (hFz_ae.mono fun ω hω => by rw [hω])]
    have hpt : ∀ ω, ENNReal.ofReal (Dp ω / B n) ^ (2 * p) =
        ENNReal.ofReal ((Dp ω / B n) ^ (2 * p)) := fun ω =>
      ENNReal.ofReal_rpow_of_nonneg (div_nonneg (lfppDistOn_nonneg _ _ _ _ _) (hB n).le)
        (by positivity)
    simp_rw [hpt]
    have hid := (h210 pp).2.2 0
    have he : pp.1.2 - pp.1.1 = (n : ℝ≥0) := by simp [hpp]
    rw [he] at hid
    set u : C(Space d, ℝ) → ℝ≥0∞ := fun g => ENNReal.ofReal ((lfppDistOn ξ g (obox (0 : Rd d) 2)
      (s2 • x) (s2 • y) / B n) ^ (2 * p)) with hu
    have hum : Measurable u :=
      (((measurable_lfppDistOn_continuousMap (HigherDimLFPP.DGZ.isOpen_obox _ _) ξ _ _).div_const
        _).pow_const _).ennreal_ofReal
    have hlaw := (hid.comp hum).lintegral_eq
    have hpull : ∀ ω, u (fieldPullback (dyadicScale pp.1.1).1 0 (F pp ω)) =
        ENNReal.ofReal ((Dp ω / B n) ^ (2 * p)) := by
      intro ω
      have hf : (⇑(fieldPullback (dyadicScale pp.1.1).1 0 (F pp ω)) : Space d → ℝ) =
          fun z => F pp ω (r • z) := by
        funext z
        simp only [fieldPullback, ContinuousMap.coe_mk, zero_add, dyadicScale, hpp, hr]
      simp only [hu, hf, hDp]
    simp only [Function.comp_apply, hpull] at hlaw
    rw [hlaw]
    show (∫⁻ ω, u (X (n : ℝ≥0) ω) ∂P) ≤ _
    simp only [hu]
    obtain ⟨hint, hle⟩ := hbr n (s2 • x) (hdil x hx) (s2 • y) (hdil y hy)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => by
      apply Real.rpow_nonneg
      exact div_nonneg (lfppDistOn_nonneg _ _ _ _ _) (hB n).le)]
    apply ENNReal.ofReal_le_ofReal
    refine hle.trans ?_
    have hnorm : ‖s2 • x - s2 • y‖ = s2 * ‖x - y‖ := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hs2pos]
    rw [hnorm, Real.mul_rpow hs2pos.le (norm_nonneg _)]
    have : s2 ^ β ≤ 2 ^ β := Real.rpow_le_rpow hs2pos.le hs2le hβ.le
    have h0 : 0 ≤ ‖x - y‖ ^ β := Real.rpow_nonneg (norm_nonneg _) _
    nlinarith [mul_le_mul_of_nonneg_left this hM]
  calc (∫⁻ ω, ENNReal.ofReal (lfppDistOn ξ (X t ω) (obox 0 2) x y / b t) ^ p ∂P)
      ≤ (∫⁻ ω, W ω ^ (2 * p) ∂P) ^ (1 / (2 : ℝ)) * (∫⁻ ω, Fz ω ^ (2 * p) ∂P) ^ (1 / (2 : ℝ)) :=
        hcs
    _ ≤ KW ^ (1 / (2 : ℝ)) * ENNReal.ofReal (M * 2 ^ β * ‖x - y‖ ^ β) ^ (1 / (2 : ℝ)) := by
        gcongr

/-- Coordinate boxes of a fixed dyadic radius around a compact subset stay in an open set. -/
theorem s10_box_in_open {K U : Set (Rd d)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ k : ℕ, ∀ x ∈ K, obox x (2 * (2 : ℝ) ^ (-(k : ℝ))) ⊆ U := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  have hlim : Tendsto (fun k : ℕ => 2 * (2 : ℝ) ^ (-(k : ℝ)) * Real.sqrt d) atTop (𝓝 0) := by
    have h : Tendsto (fun k : ℕ => (2 : ℝ) ^ (-(k : ℝ))) atTop (𝓝 0) := by
      have := tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 by norm_num)
      simpa [Real.rpow_natCast, Real.rpow_neg, inv_pow] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
          (show (1 / 2 : ℝ) < 1 by norm_num))
    simpa using (h.const_mul 2).mul_const (Real.sqrt d)
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hδ))
  refine ⟨k, fun x hx z hz => hsub ?_⟩
  apply Metric.mem_cthickening_of_dist_le z x δ K hx
  rw [dist_eq_norm]
  have hb : ∀ i, |(z - x) i| ≤ 2 * (2 : ℝ) ^ (-(k : ℝ)) := fun i => by
    rw [PiLp.sub_apply]; exact (hz i).le
  have h1 := HigherDimLFPP.Upper.norm_le_sqrt_mul_sup (z - x)
  have h2 : ‖WithLp.ofLp (z - x)‖ ≤ 2 * (2 : ℝ) ^ (-(k : ℝ)) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      rw [Real.norm_eq_abs]; exact hb i
  have h3 := hk k le_rfl
  nlinarith [Real.sqrt_nonneg (d : ℝ)]

/-- **Deterministic scaled split bound** around a center `x` at scale `s`. -/
theorem s10_scaled_split {ξ : ℝ} (hξ : 0 < ξ) {s : ℝ} (hs : 0 < s) (x y : Rd d)
    (X F : Space d → ℝ) (hX : Continuous X) (hF : Continuous F) {M : ℝ}
    (hM : ∀ z ∈ obox x (2 * s), |X z - F z| ≤ M) :
    lfppDistOn ξ X (obox x (2 * s)) x y ≤ Real.exp (ξ * M) *
      (s * lfppDistOn ξ (fun z => F (x + s • z)) (obox (0 : Rd d) 2) 0 (s⁻¹ • (y - x))) := by
  have h1 := lfppDistOn_le_exp_mul (ζ := ξ) (x := x) (y := y) hX hF hM
  rw [abs_of_pos hξ] at h1
  have hsim := lfppDistOn_sim_image (LinearIsometryEquiv.refl ℝ (Rd d)) x hs ξ F
    (obox (0 : Rd d) 2) 0 (s⁻¹ • (y - x))
  simp only [LinearIsometryEquiv.coe_refl, id, smul_zero, add_zero] at hsim
  have himg : (fun z : Rd d => x + s • z) '' obox (0 : Rd d) 2 = obox x (2 * s) := by
    have := image_obox_smul_add (x₀ := x) (c := (0 : Rd d)) hs 2
    simp only [smul_zero, add_zero] at this
    rw [this, mul_comm]
  have hpt : x + s • (s⁻¹ • (y - x)) = y := by
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]; abel
  rw [himg, hpt] at hsim
  rw [← hsim]
  exact h1

/-- Lower bound of the normalizer on bounded cutoffs, from the lower bridge. -/
theorem s10_b_lower_nat (b : ℝ≥0 → ℝ) (hb : ∀ t, 0 < b t) {kf : ℝ} (hkf : 0 < kf)
    (hlow : ∀ (n : ℕ) (θ : ℝ≥0), θ ≤ 1 → kf * b n ≤ b ((n : ℝ≥0) + θ)) :
    ∀ n : ℕ, (min kf 1) ^ n * b 0 ≤ b n := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    have h1 := hlow m 1 le_rfl
    have hcast : ((m : ℝ≥0) + 1) = ((m + 1 : ℕ) : ℝ≥0) := by push_cast; ring
    rw [hcast] at h1
    have hm1 : min kf 1 ≤ kf := min_le_left _ _
    have hm0 : 0 ≤ min kf 1 := le_min hkf.le zero_le_one
    calc (min kf 1) ^ (m + 1) * b 0 = min kf 1 * ((min kf 1) ^ m * b 0) := by ring
      _ ≤ min kf 1 * b m := mul_le_mul_of_nonneg_left ih hm0
      _ ≤ kf * b m := mul_le_mul_of_nonneg_right hm1 (hb _).le
      _ ≤ _ := h1

/-- **SV-10.12(b), general domains** (Theorem 11.1(3), (11.2)): for every compact
`K` inside an open `U` there are `r₀ > 0` and constants such that, for all
deterministic `x, y ∈ K` with `‖x-y‖ ≤ r₀` and every real `t ≥ 0`,
`E[(D_t(x,y;U)/b_t)^p] ≤ K_c (M'‖x-y‖^β)^{1/4} + K_s ‖x-y‖^p`, a Hölder bound
(for `‖x-y‖ ≤ 1` it is `≤ C‖x-y‖^{min(β/4,p)}`). For `t ≥ k` (`k` the fixed dyadic
depth with `B_{2·2^{-k}}(x) ⊂ U` on `K`) the local cube is scaled to `B₂` at cutoff
`t-k` ((2.10) at depth `k`, law transfer, `s10_ref_bridge_real` at order `2p`, and
`b_{t-k} ≤ C_k b_t` from the all-real ratios (11.1)); for `t < k` the straight
segment and Lemma 2.5(1) for `X` at bounded cutoffs suffice. This core form takes the
reference real-cutoff bridge (the conclusion of `s10_ref_bridge_real` at order `2p`) as data,
so the Hölder exponent `β` is that of the reference bridge, the same for every `(U, K)`. -/
theorem s10_bridge_general_of_ref {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ρ : Mollifier d}
    {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F)
    {Rρ : ℝ} (hRρ : 0 < Rρ) (hSupport : ∀ z, Rρ ≤ ‖z‖ → ρ.1 z = 0)
    (hXm : ∀ t : ℝ≥0, ∀ x, Measurable (fun ω => X t ω x))
    (hHm : ∀ t : ℝ≥0, ∀ x, Measurable (fun ω => H t ω x))
    (hFm : ∀ q : CutoffPair, ∀ x, Measurable (fun ω => F q ω x))
    (hE21 : E21RealDepthSupMomentInput P H) (hE21X : E21RealDepthSupMomentInput P X)
    {ξ : ℝ} (hξ : 0 < ξ) {p : ℝ} (hp : 0 < p)
    (b : ℝ≥0 → ℝ) (hb : ∀ t, 0 < b t) {kf : ℝ} (hkf : 0 < kf)
    (hlow : ∀ (n : ℕ) (θ : ℝ≥0), θ ≤ 1 → kf * b n ≤ b ((n : ℝ≥0) + θ))
    {Kc₀ : ℝ≥0∞} {M β : ℝ} (hKc₀ : Kc₀ < ⊤) (hM : 0 ≤ M) (hβ : 0 < β)
    (href : ∀ t : ℝ≥0, ∀ x ∈ cbox (0 : Rd d) (1 / 2), ∀ y ∈ cbox (0 : Rd d) (1 / 2),
      (∫⁻ ω, ENNReal.ofReal (lfppDistOn ξ (X t ω) (obox 0 2) x y / b t) ^ (2 * p) ∂P) ≤
        Kc₀ * ENNReal.ofReal (M * 2 ^ β * ‖x - y‖ ^ β) ^ (1 / (2 : ℝ)))
    (hratio : ∀ k : ℕ, ∃ Ck : ℝ, 0 < Ck ∧ ∀ t : ℝ≥0, (k : ℝ≥0) ≤ t → b (t - k) ≤ Ck * b t)
    {U K : Set (Rd d)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (Kc Ks : ℝ≥0∞) (M' r₀ : ℝ), Kc < ⊤ ∧ Ks < ⊤ ∧ 0 ≤ M' ∧ 0 < r₀ ∧
      ∀ t : ℝ≥0, ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ r₀ →
        (∫⁻ ω, ENNReal.ofReal (lfppDistOn ξ (X t ω) U x y / b t) ^ p ∂P) ≤
          Kc * ENNReal.ofReal (M' * ‖x - y‖ ^ β) ^ (1 / (4 : ℝ)) +
            Ks * ENNReal.ofReal (‖x - y‖ ^ p) := by
  classical
  -- the fixed dyadic depth and scale
  obtain ⟨k, hk⟩ := s10_box_in_open hK hU hKU
  set s : ℝ := (2 : ℝ) ^ (-(k : ℝ)) with hsdef
  have hs : 0 < s := by positivity
  have hs1 : s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
  obtain ⟨ρ₀, hρ₀⟩ := hK.isBounded.exists_norm_le
  set ρK := max ρ₀ 0 with hρK
  have hρK0 : 0 ≤ ρK := le_max_right _ _
  have hKρ : ∀ x ∈ K, ∀ i, |x i| ≤ ρK := fun x hx i =>
    (HigherDimLFPP.DGZ.abs_apply_le_norm x i).trans ((hρ₀ x hx).trans (le_max_left _ _))
  obtain ⟨Ck, hCk, hCkb⟩ := hratio k
  -- the coarse moment at depth `k`
  obtain ⟨C₁, hC₁, hmomH⟩ := hE21 (2 * p * (3 * ξ)) (ρK + 2 + Rρ) (by positivity) (by positivity)
  -- the bounded-cutoff supremum moment of `X`
  obtain ⟨C₂, hC₂, hmomX⟩ := hE21X (p * ξ) (ρK + 2) (by positivity) (by positivity)
  set bmin := (min kf 1) ^ k * b 0 with hbmin
  have hbminpos : 0 < bmin := by
    have := hb 0; have : 0 < min kf 1 := lt_min hkf one_pos; positivity
  set KW : ℝ≥0∞ := ENNReal.ofReal ((s * Ck) ^ (2 * p)) * ENNReal.ofReal (Real.exp (C₁ * (k + 1)))
    with hKW
  set Kc : ℝ≥0∞ := KW ^ (1 / (2 : ℝ)) * Kc₀ ^ (1 / (2 : ℝ)) with hKc
  set Ks : ℝ≥0∞ := ENNReal.ofReal (bmin⁻¹ ^ p * Real.exp (C₂ * (k + 1))) with hKs
  refine ⟨Kc, Ks, M * 2 ^ β * s⁻¹ ^ β, s / 2,
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by simp [hKW,
      ENNReal.mul_eq_top])) (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hKc₀.ne),
    ENNReal.ofReal_lt_top, by positivity, by positivity, fun t x hx y hy hxy => ?_⟩
  have hbox : obox x (2 * s) ⊆ U := hk x hx
  have hyx : ∀ i, |y i - x i| < 2 * s := fun i => by
    have := HigherDimLFPP.DGZ.abs_apply_le_norm (y - x) i
    rw [PiLp.sub_apply] at this
    rw [norm_sub_rev] at hxy
    linarith
  have hyb : y ∈ obox x (2 * s) := fun i => hyx i
  have hxb : x ∈ obox x (2 * s) := fun i => by simp only [sub_self, abs_zero]; positivity
  have hDmono : ∀ ω, lfppDistOn ξ (X t ω) U x y ≤ lfppDistOn ξ (X t ω) (obox x (2 * s)) x y :=
    fun ω => lfppDistOn_mono hbox (PcwJoined.of_convex (HigherDimLFPP.DGZ.convex_obox _ _) hxb hyb)
  rcases lt_or_ge (t : ℝ) k with htk | htk
  · -- bounded cutoffs: the straight segment
    have hbt : bmin ≤ b t := by
      set n := ⌊(t : ℝ)⌋₊ with hn
      set θ : ℝ≥0 := t - (n : ℝ≥0) with hθ
      have hnt : (n : ℝ≥0) ≤ t := by
        have h : ((n : ℝ)) ≤ (t : ℝ) := Nat.floor_le t.2
        exact_mod_cast h
      have htn : t = (n : ℝ≥0) + θ := by rw [hθ, add_tsub_cancel_of_le hnt]
      have hθ1 : θ ≤ 1 := by
        have h1 : (t : ℝ) < (n : ℝ) + 1 := Nat.lt_floor_add_one (t : ℝ)
        have : (θ : ℝ) = (t : ℝ) - n := by rw [hθ, NNReal.coe_sub hnt]; simp
        have h2 : (θ : ℝ) ≤ 1 := by rw [this]; linarith
        exact_mod_cast h2
      have hnk : n + 1 ≤ k := by
        have : (n : ℝ) < k := lt_of_le_of_lt (Nat.floor_le t.2) htk
        exact_mod_cast this
      have hm0 : 0 ≤ min kf 1 := le_min hkf.le zero_le_one
      have hm1 : min kf 1 ≤ 1 := min_le_right _ _
      have h1 := hlow n θ hθ1
      have h2 := s10_b_lower_nat b hb hkf hlow n
      rw [htn]
      calc bmin = (min kf 1) ^ k * b 0 := rfl
        _ ≤ (min kf 1) ^ (n + 1) * b 0 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hm0 hm1 hnk) (hb 0).le
        _ = min kf 1 * ((min kf 1) ^ n * b 0) := by ring
        _ ≤ kf * b n := mul_le_mul (min_le_left _ _) h2
            (mul_nonneg (pow_nonneg hm0 n) (hb 0).le) hkf.le
        _ ≤ _ := h1
    set T₂ : Set (Space d) := cbox (0 : Space d) (ρK + 2) with hT₂
    have hT₂c : IsCompact T₂ := isCompact_cbox _ _
    have : CompactSpace T₂ := isCompact_iff_compactSpace.mp hT₂c
    have : Nonempty T₂ := ⟨⟨0, fun i => by simp only [PiLp.zero_apply, sub_zero, abs_zero]; positivity⟩⟩
    set SupX : Ω → ℝ := fun ω => ⨆ z : T₂, |X t ω z| with hSupX
    have hSupXbd : ∀ ω, ∀ z ∈ T₂, |X t ω z| ≤ SupX ω := by
      intro ω z hz
      have hbdd : BddAbove (Set.range fun w : T₂ => |X t ω w|) :=
        (isCompact_range ((X t ω).continuous.comp continuous_subtype_val).abs).bddAbove
      exact le_ciSup hbdd ⟨z, hz⟩
    have hSupXm : Measurable SupX := LQGMetric.DDDF.measurable_iSup_of_continuous
      (X := fun (z : T₂) ω => |X t ω z|)
      (fun ω => ((X t ω).continuous.comp continuous_subtype_val).abs) (fun z => (hXm t z).abs)
    have hpt : ∀ ω, ENNReal.ofReal (lfppDistOn ξ (X t ω) U x y / b t) ^ p ≤
        ENNReal.ofReal (bmin⁻¹ ^ p * ‖x - y‖ ^ p) *
          ENNReal.ofReal (Real.exp (p * ξ * SupX ω)) := by
      intro ω
      have hseg : lfppDistOn ξ (X t ω) (obox x (2 * s)) x y ≤
          Real.exp (ξ * SupX ω) * ‖y - x‖ := by
        refine (lfppDistOn_le_lfppLength (isPcwC1Path_segPath x y)
          (mapsTo_segPath (HigherDimLFPP.DGZ.convex_obox _ _) hxb hyb)).trans ?_
        apply lfppLength_segPath_le (X t ω).continuous
        intro u hu
        apply Real.exp_le_exp.mpr
        have hmem : segPath x y u ∈ obox x (2 * s) :=
          mapsTo_segPath (HigherDimLFPP.DGZ.convex_obox _ _) hxb hyb hu
        have hT : segPath x y u ∈ T₂ := fun i => by
          have h1 := hmem i
          have h2 := hKρ x hx i
          simp only [PiLp.zero_apply, sub_zero]
          have h3 : |segPath x y u i| ≤ |segPath x y u i - x i| + |x i| := by
            have := abs_add_le (segPath x y u i - x i) (x i); simpa using this
          linarith
        have := (le_abs_self _).trans (hSupXbd ω _ hT)
        nlinarith
      have hD := (hDmono ω).trans hseg
      have hDnn : 0 ≤ lfppDistOn ξ (X t ω) U x y := lfppDistOn_nonneg _ _ _ _ _
      have hbtp := hb t
      rw [ENNReal.ofReal_rpow_of_nonneg (div_nonneg hDnn hbtp.le) hp.le,
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc (lfppDistOn ξ (X t ω) U x y / b t) ^ p
          ≤ (Real.exp (ξ * SupX ω) * ‖y - x‖ / bmin) ^ p := by
            apply Real.rpow_le_rpow (div_nonneg hDnn hbtp.le) _ hp.le
            calc lfppDistOn ξ (X t ω) U x y / b t
                ≤ lfppDistOn ξ (X t ω) U x y / bmin := div_le_div_of_nonneg_left hDnn hbminpos hbt
              _ ≤ _ := div_le_div_of_nonneg_right hD hbminpos.le
        _ = bmin⁻¹ ^ p * ‖x - y‖ ^ p * Real.exp (p * ξ * SupX ω) := by
            rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul, norm_sub_rev]
            ring_nf
    have hlin : (∫⁻ ω, ENNReal.ofReal (lfppDistOn ξ (X t ω) U x y / b t) ^ p ∂P) ≤
        Ks * ENNReal.ofReal (‖x - y‖ ^ p) := by
      refine (lintegral_mono hpt).trans ?_
      have hmE : Measurable fun ω => ENNReal.ofReal (Real.exp (p * ξ * SupX ω)) :=
        (Real.measurable_exp.comp (hSupXm.const_mul _)).ennreal_ofReal
      rw [lintegral_const_mul _ hmE]
      have hint := (hmomX t).1
      have hle := (hmomX t).2
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => (Real.exp_pos _).le)]
      rw [hKs, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hexp : (∫ ω, Real.exp (p * ξ * ⨆ x : cbox (0 : Space d) (ρK + 2), |X t ω x|) ∂P) ≤
          Real.exp (C₂ * (k + 1)) :=
        hle.trans (Real.exp_le_exp.mpr (by nlinarith))
      have h0 : 0 ≤ bmin⁻¹ ^ p * ‖x - y‖ ^ p := by positivity
      calc bmin⁻¹ ^ p * ‖x - y‖ ^ p * (∫ ω, Real.exp (p * ξ * SupX ω) ∂P)
          ≤ bmin⁻¹ ^ p * ‖x - y‖ ^ p * Real.exp (C₂ * (k + 1)) :=
            mul_le_mul_of_nonneg_left hexp h0
        _ = _ := by ring
    exact hlin.trans le_add_self
  · -- `t ≥ k`: scale the local cube to `B₂` at cutoff `t - k`
    have hkt : (k : ℝ≥0) ≤ t := by exact_mod_cast htk
    set pp : CutoffPair := ⟨((k : ℝ≥0), t), hkt⟩ with hpp
    set Good : Set Ω := {ω | X pp.1.2 ω = coarseConvolution ρ (fun t => H t ω) pp.1.1 pp.1.2 +
      F pp ω} with hGood
    have hGood1 : ∀ᵐ ω ∂P, ω ∈ Good := (h210 pp).1
    set T₁ : Set (Space d) := cbox (0 : Space d) (ρK + 2 + Rρ) with hT₁
    have hT₁c : IsCompact T₁ := isCompact_cbox _ _
    have : CompactSpace T₁ := isCompact_iff_compactSpace.mp hT₁c
    have : Nonempty T₁ := ⟨⟨0, fun i => by simp only [PiLp.zero_apply, sub_zero, abs_zero]; positivity⟩⟩
    set Sup : Ω → ℝ := fun ω => ⨆ z : T₁, |H k ω z| with hSup
    have hSupm : Measurable Sup := LQGMetric.DDDF.measurable_iSup_of_continuous
      (X := fun (z : T₁) ω => |H k ω z|)
      (fun ω => ((H k ω).continuous.comp continuous_subtype_val).abs) (fun z => (hHm k z).abs)
    have hSupbd : ∀ ω, ∀ z ∈ T₁, |H k ω z| ≤ Sup ω := by
      intro ω z hz
      have hbdd : BddAbove (Set.range fun v : T₁ => |H k ω v|) :=
        (isCompact_range ((H k ω).continuous.comp continuous_subtype_val).abs).bddAbove
      exact le_ciSup hbdd ⟨z, hz⟩
    set w : Rd d := s⁻¹ • (y - x) with hw
    have hwn : ‖w‖ ≤ 1 / 2 := by
      rw [hw, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs, norm_sub_rev,
        inv_mul_le_iff₀ hs]
      linarith
    have hwb : w ∈ cbox (0 : Rd d) (1 / 2) := fun i => by
      have := HigherDimLFPP.DGZ.abs_apply_le_norm w i
      simp only [PiLp.zero_apply, sub_zero]; linarith
    have h0b : (0 : Rd d) ∈ cbox (0 : Rd d) (1 / 2) := fun i => by
      simp only [PiLp.zero_apply, sub_zero, abs_zero]; norm_num
    set Dp : Ω → ℝ := fun ω => lfppDistOn ξ (fun z => F pp ω (x + s • z)) (obox (0 : Rd d) 2) 0 w
      with hDp
    set W : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (s * Ck * Real.exp (3 * ξ * Sup ω)) with hW
    set Fz : Ω → ℝ≥0∞ := fun ω => if ω ∈ Good then ENNReal.ofReal (Dp ω / b (t - k)) else ⊤
      with hFz
    have hbtk := hb (t - k)
    have hZ : ∀ ω, ENNReal.ofReal (lfppDistOn ξ (X t ω) U x y / b t) ≤ W ω * Fz ω := by
      intro ω
      by_cases hω : ω ∈ Good
      · simp only [hFz, if_pos hω, hW]
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hsplit' : X pp.1.2 ω = coarseConvolution ρ (fun t => H t ω) pp.1.1 pp.1.2 +
            F pp ω := hω
        have hco : ∀ z ∈ obox x (2 * s), |X t ω z - F pp ω z| ≤ 3 * Sup ω := by
          intro z hz
          have hzT : z ∈ T₁ := fun i => by
            have h1 := hz i
            have h2 := hKρ x hx i
            simp only [PiLp.zero_apply, sub_zero]
            have h3 : |z i| ≤ |z i - x i| + |x i| := by
              have := abs_add_le (z i - x i) (x i); simpa using this
            nlinarith
          have hHz : |H k ω z| ≤ Sup ω := hSupbd ω z hzT
          have hdev := mollified_ofCont_deviation_le ρ (dyadicScale t) (H k ω) z
            (b := 2 * Sup ω) (fun y' hy' => by
              have hdist := norm_sub_lt_of_mollifierTest_ne_zero ρ (dyadicScale t) hSupport hy'
              have hscale : (dyadicScale t).1 ≤ 1 := by
                change (2 : ℝ) ^ (-((t : ℝ))) ≤ 1
                exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
                  have := t.2; linarith)
              have hd' : ‖z - y'‖ ≤ Rρ := hdist.le.trans (mul_le_of_le_one_right hRρ.le hscale)
              have hyT : y' ∈ T₁ := by
                intro i
                have hi := HigherDimLFPP.DGZ.abs_apply_le_norm (z - y') i
                rw [PiLp.sub_apply, abs_sub_comm] at hi
                have h1 := hz i
                have h2 := hKρ x hx i
                simp only [PiLp.zero_apply, sub_zero]
                have h3 : |y' i| ≤ |y' i - z i| + |z i - x i| + |x i| := by
                  calc |y' i| = |(y' i - z i) + (z i - x i) + x i| := by ring_nf
                    _ ≤ |(y' i - z i) + (z i - x i)| + |x i| := abs_add_le _ _
                    _ ≤ |y' i - z i| + |z i - x i| + |x i| := by
                        gcongr; exact abs_add_le _ _
                nlinarith
              have hHy : |H k ω y'| ≤ Sup ω := hSupbd ω y' hyT
              calc |H k ω y' - H k ω z| ≤ |H k ω y'| + |H k ω z| := abs_sub _ _
                _ ≤ 2 * Sup ω := by linarith)
          have hX : X t ω z = coarseConvolution ρ (fun t => H t ω) (k : ℝ≥0) t z + F pp ω z := by
            have := congrArg (fun f : C(Space d, ℝ) => f z) hsplit'
            simpa only [hpp, ContinuousMap.add_apply] using this
          rw [hX, add_sub_cancel_right]
          have hc' : coarseConvolution ρ (fun t => H t ω) (k : ℝ≥0) t z =
              mollifiedField ρ (dyadicScale t) (HigherDimLQGMetric.ofCont (H k ω)) z := rfl
          rw [hc']
          have := abs_sub_abs_le_abs_sub
            (mollifiedField ρ (dyadicScale t) (HigherDimLQGMetric.ofCont (H k ω)) z) (H k ω z)
          linarith
        have hsc := s10_scaled_split hξ hs x y (X t ω) (F pp ω) (X t ω).continuous
          (F pp ω).continuous hco
        have hD := (hDmono ω).trans hsc
        have hDnn : 0 ≤ lfppDistOn ξ (X t ω) U x y := lfppDistOn_nonneg _ _ _ _ _
        have hDpnn : 0 ≤ Dp ω := lfppDistOn_nonneg _ _ _ _ _
        have hbt : b (t - k) / Ck ≤ b t := by
          rw [div_le_iff₀ hCk]; have := hCkb t hkt; linarith
        have hbtpos : 0 < b (t - k) / Ck := by positivity
        calc lfppDistOn ξ (X t ω) U x y / b t
            ≤ lfppDistOn ξ (X t ω) U x y / (b (t - k) / Ck) :=
              div_le_div_of_nonneg_left hDnn hbtpos hbt
          _ ≤ Real.exp (ξ * (3 * Sup ω)) * (s * Dp ω) / (b (t - k) / Ck) :=
              div_le_div_of_nonneg_right hD hbtpos.le
          _ = s * Ck * Real.exp (3 * ξ * Sup ω) * (Dp ω / b (t - k)) := by
              field_simp
      · simp only [hFz, if_neg hω, hW]
        rw [ENNReal.mul_top (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)]
        exact le_top
    -- measurability
    have hWm : Measurable W :=
      (((Real.measurable_exp.comp (measurable_const.mul hSupm)).const_mul _)).ennreal_ofReal
    have hDpm : Measurable Dp := measurable_lfppDistOn (H := fun z ω => F pp ω (x + s • z))
      (fun ω => (F pp ω).continuous.comp (continuous_const.add (continuous_const_smul s)))
      (fun z => hFm pp _) (HigherDimLFPP.DGZ.isOpen_obox _ _) ξ _ _
    have hFz_ae : Fz =ᵐ[P] fun ω => ENNReal.ofReal (Dp ω / b (t - k)) := by
      filter_upwards [hGood1] with ω hω
      simp only [hFz, if_pos hω]
    have hFzm : AEMeasurable Fz P :=
      ((hDpm.div_const _).ennreal_ofReal).aemeasurable.congr hFz_ae.symm
    have hcs := s10_split_lintegral_moment P hWm.aemeasurable hFzm hZ hp
    -- the coarse moment
    have hW2 : (∫⁻ ω, W ω ^ (2 * p) ∂P) ≤ KW := by
      have hpt : ∀ ω, W ω ^ (2 * p) = ENNReal.ofReal ((s * Ck) ^ (2 * p)) *
          ENNReal.ofReal (Real.exp (2 * p * (3 * ξ) * Sup ω)) := by
        intro ω
        simp only [hW]
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul,
          ENNReal.ofReal_mul (by positivity)]
        congr 2; ring
      simp_rw [hpt]
      have hmeasE : Measurable fun ω => ENNReal.ofReal (Real.exp (2 * p * (3 * ξ) * Sup ω)) :=
        (Real.measurable_exp.comp (hSupm.const_mul _)).ennreal_ofReal
      rw [lintegral_const_mul _ hmeasE, hKW]
      gcongr
      have hint := (hmomH k).1
      have hle := (hmomH k).2
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => (Real.exp_pos _).le)]
      apply ENNReal.ofReal_le_ofReal
      simpa using hle
    -- the fine moment through the law of the fine field and the reference estimate
    have hF2 : (∫⁻ ω, Fz ω ^ (2 * p) ∂P) ≤
        Kc₀ * ENNReal.ofReal (M * 2 ^ β * ‖(0 : Rd d) - w‖ ^ β) ^ (1 / (2 : ℝ)) := by
      rw [lintegral_congr_ae (hFz_ae.mono fun ω hω => by rw [hω])]
      have hid := (h210 pp).2.2 x
      set u : C(Space d, ℝ) → ℝ≥0∞ := fun g => ENNReal.ofReal (lfppDistOn ξ g (obox (0 : Rd d) 2)
        0 w / b (t - k)) ^ (2 * p) with hu
      have hum : Measurable u :=
        (((measurable_lfppDistOn_continuousMap (HigherDimLFPP.DGZ.isOpen_obox _ _) ξ _ _).div_const
          _).ennreal_ofReal).pow_const _
      have hlaw := (hid.comp hum).lintegral_eq
      have hpull : ∀ ω, u (fieldPullback (dyadicScale pp.1.1).1 x (F pp ω)) =
          ENNReal.ofReal (Dp ω / b (t - k)) ^ (2 * p) := by
        intro ω
        have hf : (⇑(fieldPullback (dyadicScale pp.1.1).1 x (F pp ω)) : Space d → ℝ) =
            fun z => F pp ω (x + s • z) := by
          funext z
          simp only [fieldPullback, ContinuousMap.coe_mk, dyadicScale, hpp, hsdef,
            NNReal.coe_natCast]
        simp only [hu, hf, hDp]
      simp only [Function.comp_apply, hpull] at hlaw
      rw [hlaw]
      have he : pp.1.2 - pp.1.1 = t - k := rfl
      rw [he]
      exact href (t - k) 0 h0b w hwb
    have hfinal := hcs.trans (mul_le_mul' (ENNReal.rpow_le_rpow hW2 (by norm_num))
      (ENNReal.rpow_le_rpow hF2 (by norm_num)))
    have hwnorm : ‖(0 : Rd d) - w‖ ^ β = s⁻¹ ^ β * ‖x - y‖ ^ β := by
      rw [zero_sub, norm_neg, hw, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs,
        norm_sub_rev, Real.mul_rpow (by positivity) (norm_nonneg _)]
    rw [hwnorm] at hfinal
    refine le_trans ?_ le_self_add
    refine hfinal.trans (le_of_eq ?_)
    have e1 : ∀ (a c : ℝ≥0∞), (a * c ^ (1 / (2 : ℝ))) ^ (1 / (2 : ℝ)) =
        a ^ (1 / (2 : ℝ)) * c ^ (1 / (4 : ℝ)) := fun a c => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]; norm_num
    have e2 : M * 2 ^ β * (s⁻¹ ^ β * ‖x - y‖ ^ β) = M * 2 ^ β * s⁻¹ ^ β * ‖x - y‖ ^ β := by ring
    rw [e2, e1, hKc, ← mul_assoc]

/-- **SV-10.12(b), general domains** (Theorem 11.1(3), (11.2)): for every compact
`K` inside an open `U` there are `r₀ > 0` and constants such that, for all
deterministic `x, y ∈ K` with `‖x-y‖ ≤ r₀` and every real `t ≥ 0`,
`E[(D_t(x,y;U)/b_t)^p] ≤ K_c (M'‖x-y‖^β)^{1/4} + K_s ‖x-y‖^p`
(`s10_bridge_general_of_ref` with the reference bridge `s10_ref_bridge_real` at order `2p`). -/
theorem s10_bridge_general {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ρ : Mollifier d}
    {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F)
    {Rρ : ℝ} (hRρ : 0 < Rρ) (hSupport : ∀ z, Rρ ≤ ‖z‖ → ρ.1 z = 0)
    (hXm : ∀ t : ℝ≥0, ∀ x, Measurable (fun ω => X t ω x))
    (hHm : ∀ t : ℝ≥0, ∀ x, Measurable (fun ω => H t ω x))
    (hFm : ∀ q : CutoffPair, ∀ x, Measurable (fun ω => F q ω x))
    (hE21 : E21RealDepthSupMomentInput P H) (hE21X : E21RealDepthSupMomentInput P X)
    {ξ : ℝ} (hξ : 0 < ξ) (B : ℕ → ℝ) (hB : ∀ n, 0 < B n) {p : ℝ} (hp : 0 < p)
    (hbridge : S07ShortBridgeInput P (fun n ω x y => lfppDistOn ξ (X n ω) (obox 0 2) x y) B
      (obox (0 : Rd d) 2) (2 * (2 * p)))
    (b : ℝ≥0 → ℝ) (hb : ∀ t, 0 < b t) {kf K₁ : ℝ} (hkf : 0 < kf) (hK₁ : 0 < K₁)
    (hlow : ∀ (n : ℕ) (θ : ℝ≥0), θ ≤ 1 → kf * b n ≤ b ((n : ℝ≥0) + θ))
    (hBb : ∀ n : ℕ, B n ≤ K₁ * b n)
    (hratio : ∀ k : ℕ, ∃ Ck : ℝ, 0 < Ck ∧ ∀ t : ℝ≥0, (k : ℝ≥0) ≤ t → b (t - k) ≤ Ck * b t)
    {U K : Set (Rd d)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (Kc Ks : ℝ≥0∞) (M' β r₀ : ℝ), Kc < ⊤ ∧ Ks < ⊤ ∧ 0 ≤ M' ∧ 0 < β ∧ 0 < r₀ ∧
      ∀ t : ℝ≥0, ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ r₀ →
        (∫⁻ ω, ENNReal.ofReal (lfppDistOn ξ (X t ω) U x y / b t) ^ p ∂P) ≤
          Kc * ENNReal.ofReal (M' * ‖x - y‖ ^ β) ^ (1 / (4 : ℝ)) +
            Ks * ENNReal.ofReal (‖x - y‖ ^ p) := by
  obtain ⟨Kc₀, M, β, hKc₀, hM, hβ, href⟩ := s10_ref_bridge_real h210 hRρ hSupport hXm hHm hFm
    hE21 hξ B hB (show 0 < 2 * p by positivity) hbridge b hb hkf hK₁ hlow hBb
  obtain ⟨Kc, Ks, M', r₀, hKc, hKs, hM', hr₀, h⟩ := s10_bridge_general_of_ref h210 hRρ hSupport
    hXm hHm hFm hE21 hE21X hξ hp b hb hkf hlow hKc₀ hM hβ href hratio hU hK hKU
  exact ⟨Kc, Ks, M', β, r₀, hKc, hKs, hM', hβ, hr₀, h⟩

/-- **SV-10.12(a)**: every compact family of buffered deterministic point
geometries (`V_g` open, inside the fixed cube `cbox(0,ρ)`) has uniformly bounded
normalized `2p` moments at every real cutoff. -/
theorem s10_family_moments_real {Ω Γ : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ρ : Mollifier d}
    {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F)
    {Rρ : ℝ} (hRρ : 0 < Rρ) (hSupport : ∀ z, Rρ ≤ ‖z‖ → ρ.1 z = 0)
    (hHm : ∀ t : ℝ≥0, ∀ x, Measurable (fun ω => H t ω x))
    (hFm : ∀ q : CutoffPair, ∀ x, Measurable (fun ω => F q ω x))
    (hE21 : E21RealDepthSupMomentInput P H)
    {ξ : ℝ} (hξ : 0 < ξ) (B : ℕ → ℝ) (hB : ∀ n, 0 < B n) {p : ℝ} (hp : 0 < p)
    (x y : Γ → Rd d) (V : Γ → Set (Rd d)) (hVo : ∀ g, IsOpen (V g)) {ρV : ℝ} (hρV : 0 ≤ ρV)
    (hVb : ∀ g, V g ⊆ cbox (0 : Rd d) ρV)
    (hmom : S07DilatedFamilyMomentInput P X ξ B p x y V)
    (b : ℝ≥0 → ℝ) (hb : ∀ t, 0 < b t) {kf K₁ : ℝ} (hkf : 0 < kf) (hK₁ : 0 < K₁)
    (hlow : ∀ (n : ℕ) (θ : ℝ≥0), θ ≤ 1 → kf * b n ≤ b ((n : ℝ≥0) + θ))
    (hBb : ∀ n : ℕ, B n ≤ K₁ * b n) :
    ∃ Kf : ℝ≥0∞, Kf < ⊤ ∧ ∀ (t : ℝ≥0) (g : Γ),
      (∫⁻ ω, ENNReal.ofReal (lfppDistOn ξ (X t ω) (V g) (x g) (y g) / b t) ^ (2 * p) ∂P) ≤ Kf := by
  classical
  obtain ⟨Km, hKm⟩ := hmom
  obtain ⟨C₁, hC₁, hmomH⟩ := hE21 (2 * (2 * p) * (3 * ξ)) (ρV + Rρ) (by positivity) (by positivity)
  set T : Set (Space d) := cbox (0 : Space d) (ρV + Rρ) with hT
  have hTc : IsCompact T := isCompact_cbox _ _
  have : CompactSpace T := isCompact_iff_compactSpace.mp hTc
  have : Nonempty T := ⟨⟨0, fun i => by simp only [PiLp.zero_apply, sub_zero, abs_zero]; positivity⟩⟩
  set Sup : ℝ≥0 → Ω → ℝ := fun t ω => ⨆ z : T, |H t ω z| with hSup
  have hSupm : ∀ t, Measurable (Sup t) := fun t => LQGMetric.DDDF.measurable_iSup_of_continuous
    (X := fun (z : T) ω => |H t ω z|)
    (fun ω => ((H t ω).continuous.comp continuous_subtype_val).abs) (fun z => (hHm t z).abs)
  have hSupbd : ∀ t ω, ∀ z ∈ T, |H t ω z| ≤ Sup t ω := by
    intro t ω z hz
    have hbdd : BddAbove (Set.range fun v : T => |H t ω v|) :=
      (isCompact_range ((H t ω).continuous.comp continuous_subtype_val).abs).bddAbove
    exact le_ciSup hbdd ⟨z, hz⟩
  set A := K₁ / kf with hA
  have hApos : 0 < A := by positivity
  set KW : ℝ≥0∞ := ENNReal.ofReal (A ^ (2 * (2 * p))) * ENNReal.ofReal (Real.exp (C₁ * 2))
    with hKW
  set KF : ℝ≥0∞ := ENNReal.ofReal (max Km 0) with hKF
  refine ⟨KW ^ (1 / (2 : ℝ)) * KF ^ (1 / (2 : ℝ)), by
    apply ENNReal.mul_lt_top <;> apply ENNReal.rpow_lt_top_of_nonneg (by norm_num) <;>
      simp [hKW, hKF, ENNReal.mul_eq_top], fun t g => ?_⟩
  set n := ⌊(t : ℝ)⌋₊ with hn
  set θ : ℝ≥0 := t - (n : ℝ≥0) with hθ
  have hnt : (n : ℝ≥0) ≤ t := by
    have h : ((n : ℝ)) ≤ (t : ℝ) := Nat.floor_le t.2
    exact_mod_cast h
  have htn : t = (n : ℝ≥0) + θ := by rw [hθ, add_tsub_cancel_of_le hnt]
  have hθ1 : θ ≤ 1 := by
    have h1 : (t : ℝ) < (n : ℝ) + 1 := Nat.lt_floor_add_one (t : ℝ)
    have : (θ : ℝ) = (t : ℝ) - n := by rw [hθ, NNReal.coe_sub hnt]; simp
    have h2 : (θ : ℝ) ≤ 1 := by rw [this]; linarith
    exact_mod_cast h2
  set pp : CutoffPair := ⟨((θ : ℝ≥0), (n : ℝ≥0) + θ), le_add_self⟩ with hpp
  set Good : Set Ω := {ω | X pp.1.2 ω = coarseConvolution ρ (fun t => H t ω) pp.1.1 pp.1.2 +
    F pp ω} with hGood
  have hGood1 : ∀ᵐ ω ∂P, ω ∈ Good := (h210 pp).1
  set r : ℝ := (2 : ℝ) ^ (-(θ : ℝ)) with hr
  set s2 : ℝ := (2 : ℝ) ^ (θ : ℝ) with hs2
  have hrpos : 0 < r := by positivity
  have hs2pos : 0 < s2 := by positivity
  have hrs : r * s2 = 1 := by
    rw [hr, hs2, ← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
    have := θ.2; linarith)
  set V' : Set (Rd d) := (fun z => s2 • z) '' V g with hV'
  set Dp : Ω → ℝ := fun ω => lfppDistOn ξ (fun z => F pp ω (r • z)) V' (s2 • x g) (s2 • y g)
    with hDp
  set W : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (A * Real.exp (3 * ξ * Sup θ ω)) with hW
  set Fz : Ω → ℝ≥0∞ := fun ω => if ω ∈ Good then ENNReal.ofReal (Dp ω / B n) else ⊤ with hFz
  have hZ : ∀ ω, ENNReal.ofReal (lfppDistOn ξ (X t ω) (V g) (x g) (y g) / b t) ≤ W ω * Fz ω := by
    intro ω
    by_cases hω : ω ∈ Good
    · simp only [hFz, if_pos hω, hW]
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hsplit' : X pp.1.2 ω = coarseConvolution ρ (fun t => H t ω) pp.1.1 pp.1.2 + F pp ω :=
        hω
      have hco : ∀ z ∈ V g, |X t ω z - F pp ω z| ≤ 3 * Sup θ ω := by
        intro z hz
        have hzV := hVb g hz
        have hzT : z ∈ T := fun i => by have := hzV i; linarith
        have hHz : |H θ ω z| ≤ Sup θ ω := hSupbd θ ω z hzT
        have hdev := mollified_ofCont_deviation_le ρ (dyadicScale ((n : ℝ≥0) + θ)) (H θ ω) z
          (b := 2 * Sup θ ω) (fun y' hy' => by
            have hdist := norm_sub_lt_of_mollifierTest_ne_zero ρ (dyadicScale ((n : ℝ≥0) + θ))
              hSupport hy'
            have hscale : (dyadicScale ((n : ℝ≥0) + θ)).1 ≤ 1 := by
              change (2 : ℝ) ^ (-(((n : ℝ≥0) + θ : ℝ≥0) : ℝ)) ≤ 1
              exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
                have := ((n : ℝ≥0) + θ).2; linarith)
            have hd' : ‖z - y'‖ ≤ Rρ := hdist.le.trans (mul_le_of_le_one_right hRρ.le hscale)
            have hyT : y' ∈ T := by
              intro i
              have hi := HigherDimLFPP.DGZ.abs_apply_le_norm (z - y') i
              rw [PiLp.sub_apply] at hi
              have hzi := hzV i
              simp only [PiLp.zero_apply, sub_zero] at hzi ⊢
              have := abs_sub_abs_le_abs_sub (y' i) (z i)
              rw [abs_sub_comm] at hi
              linarith
            have hHy : |H θ ω y'| ≤ Sup θ ω := hSupbd θ ω y' hyT
            calc |H θ ω y' - H θ ω z| ≤ |H θ ω y'| + |H θ ω z| := abs_sub _ _
              _ ≤ 2 * Sup θ ω := by linarith)
        have hX : X t ω z = coarseConvolution ρ (fun t => H t ω) θ ((n : ℝ≥0) + θ) z + F pp ω z := by
          have := congrArg (fun f : C(Space d, ℝ) => f z) hsplit'
          rw [htn]
          simpa only [hpp, ContinuousMap.add_apply] using this
        rw [hX, add_sub_cancel_right]
        have hc' : coarseConvolution ρ (fun t => H t ω) θ ((n : ℝ≥0) + θ) z =
            mollifiedField ρ (dyadicScale ((n : ℝ≥0) + θ)) (HigherDimLQGMetric.ofCont (H θ ω)) z := rfl
        rw [hc']
        have := abs_sub_abs_le_abs_sub
          (mollifiedField ρ (dyadicScale ((n : ℝ≥0) + θ)) (HigherDimLQGMetric.ofCont (H θ ω)) z)
          (H θ ω z)
        linarith
      have h1 := lfppDistOn_le_exp_mul (ζ := ξ) (x := x g) (y := y g) (X t ω).continuous
        (F pp ω).continuous hco
      rw [abs_of_pos hξ] at h1
      have hsim := lfppDistOn_sim_image (LinearIsometryEquiv.refl ℝ (Rd d)) (0 : Rd d) hrpos ξ
        (F pp ω) V' (s2 • x g) (s2 • y g)
      simp only [LinearIsometryEquiv.coe_refl, id, zero_add] at hsim
      have himg : (fun z : Rd d => r • z) '' V' = V g := by
        rw [hV', Set.image_image]
        have : (fun z : Rd d => r • s2 • z) = id := by
          funext z; simp only [id, smul_smul, hrs, one_smul]
        rw [this, Set.image_id]
      have hpt : ∀ w : Rd d, r • (s2 • w) = w := fun w => by rw [smul_smul, hrs, one_smul]
      rw [himg, hpt, hpt] at hsim
      have hbt : kf * B n / K₁ ≤ b t := by
        rw [htn]
        have h1 := hlow n θ hθ1
        have h2 := hBb n
        rw [div_le_iff₀ hK₁]
        nlinarith [hkf]
      have hbtpos : 0 < kf * B n / K₁ := by have := hB n; positivity
      have hDnn : 0 ≤ lfppDistOn ξ (X t ω) (V g) (x g) (y g) := lfppDistOn_nonneg _ _ _ _ _
      have hDpnn : 0 ≤ Dp ω := lfppDistOn_nonneg _ _ _ _ _
      have hD : lfppDistOn ξ (X t ω) (V g) (x g) (y g) ≤ Real.exp (ξ * (3 * Sup θ ω)) * Dp ω := by
        refine h1.trans ?_
        rw [hsim]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        calc r * Dp ω ≤ 1 * Dp ω := mul_le_mul_of_nonneg_right hr1 hDpnn
          _ = Dp ω := one_mul _
      calc lfppDistOn ξ (X t ω) (V g) (x g) (y g) / b t
          ≤ lfppDistOn ξ (X t ω) (V g) (x g) (y g) / (kf * B n / K₁) :=
            div_le_div_of_nonneg_left hDnn hbtpos hbt
        _ ≤ Real.exp (ξ * (3 * Sup θ ω)) * Dp ω / (kf * B n / K₁) :=
            div_le_div_of_nonneg_right hD hbtpos.le
        _ = A * Real.exp (3 * ξ * Sup θ ω) * (Dp ω / B n) := by
            rw [hA]; field_simp
    · simp only [hFz, if_neg hω, hW]
      rw [ENNReal.mul_top (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)]
      exact le_top
  have hWm : Measurable W :=
    (((Real.measurable_exp.comp (measurable_const.mul (hSupm θ))).const_mul A)).ennreal_ofReal
  have hDpm : Measurable Dp := measurable_lfppDistOn (H := fun z ω => F pp ω (r • z))
    (fun ω => (F pp ω).continuous.comp (continuous_const_smul r)) (fun z => hFm pp _)
    ((hVo g).smul₀ hs2pos.ne') ξ _ _
  have hFz_ae : Fz =ᵐ[P] fun ω => ENNReal.ofReal (Dp ω / B n) := by
    filter_upwards [hGood1] with ω hω
    simp only [hFz, if_pos hω]
  have hFzm : AEMeasurable Fz P :=
    ((hDpm.div_const _).ennreal_ofReal).aemeasurable.congr hFz_ae.symm
  have hcs := s10_split_lintegral_moment P hWm.aemeasurable hFzm hZ (show 0 < 2 * p by positivity)
  have hW2 : (∫⁻ ω, W ω ^ (2 * (2 * p)) ∂P) ≤ KW := by
    have hθr : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ1
    have hpt : ∀ ω, W ω ^ (2 * (2 * p)) = ENNReal.ofReal (A ^ (2 * (2 * p))) *
        ENNReal.ofReal (Real.exp (2 * (2 * p) * (3 * ξ) * Sup θ ω)) := by
      intro ω
      simp only [hW]
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        Real.mul_rpow hApos.le (Real.exp_pos _).le, ← Real.exp_mul,
        ENNReal.ofReal_mul (by positivity)]
      congr 2; ring
    simp_rw [hpt]
    have hmeasE : Measurable fun ω =>
        ENNReal.ofReal (Real.exp (2 * (2 * p) * (3 * ξ) * Sup θ ω)) :=
      (Real.measurable_exp.comp ((hSupm θ).const_mul _)).ennreal_ofReal
    rw [lintegral_const_mul _ hmeasE, hKW]
    gcongr
    have hint := (hmomH θ).1
    have hle := (hmomH θ).2
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => (Real.exp_pos _).le)]
    apply ENNReal.ofReal_le_ofReal
    refine hle.trans (Real.exp_le_exp.mpr ?_)
    nlinarith
  have hF2 : (∫⁻ ω, Fz ω ^ (2 * (2 * p)) ∂P) ≤ KF := by
    rw [lintegral_congr_ae (hFz_ae.mono fun ω hω => by rw [hω])]
    have hpt : ∀ ω, ENNReal.ofReal (Dp ω / B n) ^ (2 * (2 * p)) =
        ENNReal.ofReal ((Dp ω / B n) ^ (2 * (2 * p))) := fun ω =>
      ENNReal.ofReal_rpow_of_nonneg (div_nonneg (lfppDistOn_nonneg _ _ _ _ _) (hB n).le)
        (by positivity)
    simp_rw [hpt]
    have hid := (h210 pp).2.2 0
    have he : pp.1.2 - pp.1.1 = (n : ℝ≥0) := by simp [hpp]
    rw [he] at hid
    set u : C(Space d, ℝ) → ℝ≥0∞ := fun f => ENNReal.ofReal ((lfppDistOn ξ f V'
      (s2 • x g) (s2 • y g) / B n) ^ (2 * (2 * p))) with hu
    have hum : Measurable u :=
      (((measurable_lfppDistOn_continuousMap ((hVo g).smul₀ hs2pos.ne') ξ _ _).div_const
        _).pow_const _).ennreal_ofReal
    have hlaw := (hid.comp hum).lintegral_eq
    have hpull : ∀ ω, u (fieldPullback (dyadicScale pp.1.1).1 0 (F pp ω)) =
        ENNReal.ofReal ((Dp ω / B n) ^ (2 * (2 * p))) := by
      intro ω
      have hf : (⇑(fieldPullback (dyadicScale pp.1.1).1 0 (F pp ω)) : Space d → ℝ) =
          fun z => F pp ω (r • z) := by
        funext z
        simp only [fieldPullback, ContinuousMap.coe_mk, zero_add, dyadicScale, hpp, hr]
      simp only [hu, hf, hDp]
    simp only [Function.comp_apply, hpull] at hlaw
    rw [hlaw]
    show (∫⁻ ω, u (X (n : ℝ≥0) ω) ∂P) ≤ KF
    simp only [hu]
    obtain ⟨hint, hle⟩ := hKm n θ hθ1 g
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => by
      apply Real.rpow_nonneg
      exact div_nonneg (lfppDistOn_nonneg _ _ _ _ _) (hB n).le)]
    exact ENNReal.ofReal_le_ofReal (hle.trans (le_max_left _ _))
  calc (∫⁻ ω, ENNReal.ofReal (lfppDistOn ξ (X t ω) (V g) (x g) (y g) / b t) ^ (2 * p) ∂P)
      ≤ (∫⁻ ω, W ω ^ (2 * (2 * p)) ∂P) ^ (1 / (2 : ℝ)) *
          (∫⁻ ω, Fz ω ^ (2 * (2 * p)) ∂P) ^ (1 / (2 : ℝ)) := hcs
    _ ≤ KW ^ (1 / (2 : ℝ)) * KF ^ (1 / (2 : ℝ)) :=
        mul_le_mul' (ENNReal.rpow_le_rpow hW2 (by norm_num)) (ENNReal.rpow_le_rpow hF2 (by norm_num))

/-- Conversion of the two-term bound of `s10_bridge_general` to one power of the
distance, for separations `a ∈ [0,1]`, with exponent `γ = min(β/4, p)`. -/
theorem s10_holder_of_two_terms {Kc Ks : ℝ≥0∞} {M' β p : ℝ} (hKc : Kc < ⊤) (hKs : Ks < ⊤)
    (hM' : 0 ≤ M') (hβ : 0 < β) (hp : 0 < p) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      Kc * ENNReal.ofReal (M' * a ^ β) ^ (1 / (4 : ℝ)) + Ks * ENNReal.ofReal (a ^ p) ≤
        ENNReal.ofReal (C * a ^ γ) := by
  set γ := min (β / 4) p with hγ
  have hγ0 : 0 < γ := lt_min (by positivity) hp
  refine ⟨Kc.toReal * M' ^ (1 / (4 : ℝ)) + Ks.toReal, γ, by positivity, hγ0, fun a ha ha1 => ?_⟩
  have h1 : a ^ (β / 4) ≤ a ^ γ :=
    Real.rpow_le_rpow_of_exponent_ge' ha ha1 hγ0.le (min_le_left _ _)
  have h2 : a ^ p ≤ a ^ γ := Real.rpow_le_rpow_of_exponent_ge' ha ha1 hγ0.le (min_le_right _ _)
  have e1 : ENNReal.ofReal (M' * a ^ β) ^ (1 / (4 : ℝ)) =
      ENNReal.ofReal (M' ^ (1 / (4 : ℝ)) * a ^ (β / 4)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      Real.mul_rpow hM' (by positivity), ← Real.rpow_mul ha]
    congr 2; ring
  rw [e1, ← ENNReal.ofReal_toReal hKc.ne, ← ENNReal.ofReal_toReal hKs.ne,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hK1 : 0 ≤ Kc.toReal * M' ^ (1 / (4 : ℝ)) := by positivity
  calc Kc.toReal * (M' ^ (1 / (4 : ℝ)) * a ^ (β / 4)) + Ks.toReal * a ^ p
      = (Kc.toReal * M' ^ (1 / (4 : ℝ))) * a ^ (β / 4) + Ks.toReal * a ^ p := by ring
    _ ≤ (Kc.toReal * M' ^ (1 / (4 : ℝ))) * a ^ γ + Ks.toReal * a ^ γ := by
        gcongr
    _ = _ := by
        rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
        ring

/-- **SV-10.12(b), the displayed form of (11.2)** (Theorem 11.1(3), text lines
2088–2092): on each compact `K` inside an open `U` there are `C, γ, r > 0` with
`E[(D_t(x,y;U)/b_t)^p] ≤ C ‖x-y‖^γ` for every real `t ≥ 0` and all deterministic
`x, y ∈ K` with `‖x-y‖ ≤ r`. -/
theorem s10_holder_general {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ρ : Mollifier d}
    {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F)
    {Rρ : ℝ} (hRρ : 0 < Rρ) (hSupport : ∀ z, Rρ ≤ ‖z‖ → ρ.1 z = 0)
    (hXm : ∀ t : ℝ≥0, ∀ x, Measurable (fun ω => X t ω x))
    (hHm : ∀ t : ℝ≥0, ∀ x, Measurable (fun ω => H t ω x))
    (hFm : ∀ q : CutoffPair, ∀ x, Measurable (fun ω => F q ω x))
    (hE21 : E21RealDepthSupMomentInput P H) (hE21X : E21RealDepthSupMomentInput P X)
    {ξ : ℝ} (hξ : 0 < ξ) (B : ℕ → ℝ) (hB : ∀ n, 0 < B n) {p : ℝ} (hp : 0 < p)
    (hbridge : S07ShortBridgeInput P (fun n ω x y => lfppDistOn ξ (X n ω) (obox 0 2) x y) B
      (obox (0 : Rd d) 2) (2 * (2 * p)))
    (b : ℝ≥0 → ℝ) (hb : ∀ t, 0 < b t) {kf K₁ : ℝ} (hkf : 0 < kf) (hK₁ : 0 < K₁)
    (hlow : ∀ (n : ℕ) (θ : ℝ≥0), θ ≤ 1 → kf * b n ≤ b ((n : ℝ≥0) + θ))
    (hBb : ∀ n : ℕ, B n ≤ K₁ * b n)
    (hratio : ∀ k : ℕ, ∃ Ck : ℝ, 0 < Ck ∧ ∀ t : ℝ≥0, (k : ℝ≥0) ≤ t → b (t - k) ≤ Ck * b t)
    {U K : Set (Rd d)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C γ r : ℝ, 0 ≤ C ∧ 0 < γ ∧ 0 < r ∧
      ∀ t : ℝ≥0, ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ r →
        (∫⁻ ω, ENNReal.ofReal (lfppDistOn ξ (X t ω) U x y / b t) ^ p ∂P) ≤
          ENNReal.ofReal (C * ‖x - y‖ ^ γ) := by
  obtain ⟨Kc, Ks, M', β, r₀, hKc, hKs, hM', hβ, hr₀, hbd⟩ := s10_bridge_general h210 hRρ
    hSupport hXm hHm hFm hE21 hE21X hξ B hB hp hbridge b hb hkf hK₁ hlow hBb hratio hU hK hKU
  obtain ⟨C, γ, hC, hγ, hconv⟩ := s10_holder_of_two_terms hKc hKs hM' hβ hp
  refine ⟨C, γ, min r₀ 1, hC, hγ, lt_min hr₀ one_pos, fun t x hx y hy hxy => ?_⟩
  exact (hbd t x hx y hy (hxy.trans (min_le_left _ _))).trans
    (hconv _ (norm_nonneg _) (hxy.trans (min_le_right _ _)))

end PositiveQMetric

#print axioms PositiveQMetric.s10_point_split_dilate
#print axioms PositiveQMetric.s10_ref_bridge_real
#print axioms PositiveQMetric.s10_box_in_open
#print axioms PositiveQMetric.s10_scaled_split
#print axioms PositiveQMetric.s10_b_lower_nat
#print axioms PositiveQMetric.s10_bridge_general_of_ref
#print axioms PositiveQMetric.s10_bridge_general
#print axioms PositiveQMetric.s10_family_moments_real
#print axioms PositiveQMetric.s10_holder_of_two_terms
#print axioms PositiveQMetric.s10_holder_general
