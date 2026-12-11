import MinkowskiContent.Profile.Star
import MinkowskiContent.Profile.Measurability
import LBMHigherDim.GMC.L1Phase.Tilt

/-!
# The law of the tilted window (blueprint C §C.12.G (G*3); packet MC-5)

* `lintegral_tilt_refPair` (**Cameron–Martin on the reference window**): for every white noise, `L ≥ 0`, real `λ` and
  measurable `Ψ ≥ 0` on `ℝ × C(U)`:
  `E[Ψ(B⁰_L, Ỹ_L) e^{λB⁰_L − λ²L/2}] = E[Ψ(B⁰_L + λL, λ m_L + Ỹ_L)]`
  (`Var B⁰_L = L`, `Cov(Ỹ_L(z), B⁰_L) = m_L(z)`, computed through the similarity isometry: `k_{1,e^L,z}` is the image of
  `bandT L (e^{-L} z)`, `simL2_bandVec_one`).
* `map_winPair_eq` (**the window has a fixed law**): for `s, L ≥ 0` and every `x`, the pair
  `(B_L(s+L, x), g^{[L]}_{s+L,x})` of the coarse field has the law of `(B⁰_L, Ỹ_L)` (both are versions of the same
  white-noise family up to the similarity isometry `V_T`, `T z = x + e^{-(s+L)} z`: HigherDimLFPP `bandVec_sim`,
  `IsWhiteNoise.comp_simL2`); hence `map_winPair : … = refPairLaw d ρ L`.
* **(G*3)** `lintegral_tilt_winPair`: `E[Ψ(B_L, g^{[L]}_{s+L,x}) e^{λB_L − λ²L/2}] = E[Ψ(B⁰_L + λL, λ m_L + Ỹ_L)]`;
  under the tilt the window has the law `winLaw d ρ λ L` of `g^{[L]}_*` (`lintegral_tilt_winProf`); at `s = 0` the tilted
  profile `g_{L,x}` has this law (`lintegral_tilt_prof_eq_winLaw`, blueprint A §A13.8 (j)); the tilted pair law is
  `tiltPairLaw d ρ λ L` (`lintegral_tilt_refPairLaw`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace
open HigherDimLFPP (Rd WN IsWhiteNoise bandVec simL2)
open HigherDimLQGMetric (kappa0)
open ConformalDimension.Chaos (bandField bandT bandG)

namespace MinkowskiContent.Profile

variable {d : ℕ}

/-! ## Inner products of the reference vectors -/

/-- The reference band at scale `1`: `k_{1,e^L,z}` is the image of `bandT L (e^{-L} z)` under a similarity isometry. -/
theorem simL2_bandVec_one (L : ℝ) (z : Rd d) :
    simL2 (LinearIsometryEquiv.refl ℝ (Rd d)) 0 (Real.exp_pos (-L)) (bandVec (kappa0 d) 1 (Real.exp L) z) =
      bandT L (Real.exp (-L) • z) := by
  have h : bandVec (kappa0 d) (Real.exp (-L)) 1 (0 + Real.exp (-L) • z) =
      simL2 (LinearIsometryEquiv.refl ℝ (Rd d)) 0 (Real.exp_pos (-L))
        (bandVec (kappa0 d) (Real.exp (-L) / Real.exp (-L)) (1 / Real.exp (-L)) z) :=
    HigherDimLFPP.bandVec_sim ConformalDimension.Field.isLFPPKernel_kappa0
      (LinearIsometryEquiv.refl ℝ (Rd d)) 0 (Real.exp_pos (-L)) (Real.exp_pos (-L)) 1 z
  have e1 : Real.exp (-L) / Real.exp (-L) = 1 := div_self (Real.exp_pos _).ne'
  have e2 : 1 / Real.exp (-L) = Real.exp L := by rw [one_div, Real.exp_neg, inv_inv]
  rw [e1, e2, zero_add] at h
  rw [← h, bandT]

theorem inner_refVec_none {L : ℝ} (hL : 0 ≤ L) :
    ⟪bandVec (kappa0 d) 1 (Real.exp L) 0, bandVec (kappa0 d) 1 (Real.exp L) 0⟫ = L := by
  rw [real_inner_self_eq_norm_sq, HigherDimLFPP.norm_bandVec_sq ConformalDimension.Field.isLFPPKernel_kappa0
    one_pos (Real.one_le_exp hL), div_one, Real.log_exp]

/-- `⟪k_{1,e^L,z} − k_{1,e^L,0}, k_{1,e^L,0}⟫ = m_L(z)` (`L ≥ 0`). -/
theorem inner_refVec_some {L : ℝ} (hL : 0 ≤ L) (z : Rd d) :
    ⟪bandVec (kappa0 d) 1 (Real.exp L) z - bandVec (kappa0 d) 1 (Real.exp L) 0,
      bandVec (kappa0 d) 1 (Real.exp L) 0⟫ = meanT L z := by
  rw [← LinearIsometryEquiv.inner_map_map (simL2 (LinearIsometryEquiv.refl ℝ (Rd d)) 0 (Real.exp_pos (-L))),
    map_sub, simL2_bandVec_one, simL2_bandVec_one, smul_zero, inner_sub_left,
    ConformalDimension.Chaos.inner_bandT, ConformalDimension.Chaos.inner_bandT, min_self, sub_zero, sub_zero,
    ConformalDimension.Chaos.bandG_self hL, meanT]

/-- `B⁰_L = W(k_{1,e^L,0})` is `N(0, L)` (`L ≥ 0`). -/
theorem hasLaw_refIncr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W)
    {L : ℝ} (hL : 0 ≤ L) : HasLaw (refIncr W L) (gaussianReal 0 L.toNNReal) P := by
  have h := hW.hasLaw_single (bandVec (kappa0 d) 1 (Real.exp L) 0)
  rwa [← real_inner_self_eq_norm_sq, inner_refVec_none hL] at h

/-- **The law of `g^{[L]}_*`** (covariance of the reference window, the band `(1, e^L)`):
`Cov(Ỹ_L(z), Ỹ_L(z')) = ∫_{(1, e^L)} [k((z−z')/r) − k(z/r) − k(z'/r) + 1] dr/r`
(`= ∫_{−L}^0 [k(e^s(z−z')) − k(e^s z) − k(e^s z') + 1] ds`, `r = e^{-s}`). -/
theorem covariance_refWin_eq_integral [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) (ρ : ℝ) {L : ℝ} (hL : 0 ≤ L) (z z' : PBall d ρ) :
    cov[fun ω => refWin P W ρ L ω z, fun ω => refWin P W ρ L ω z'; P] =
      ∫ r in Ioo 1 (Real.exp L), (ConformalDimension.Field.kk d (r⁻¹ • ((z : Rd d) - z')) -
        ConformalDimension.Field.kk d (r⁻¹ • (z : Rd d)) - ConformalDimension.Field.kk d (r⁻¹ • (z' : Rd d)) + 1) / r := by
  have hκ := ConformalDimension.Field.isLFPPKernel_kappa0 (d := d)
  have hi : ∀ v : Rd d, IntegrableOn (fun r : ℝ => HigherDimLFPP.autoCorr (kappa0 d) (r⁻¹ • v) / r)
      (Ioo 1 (Real.exp L)) := fun v => HigherDimLFPP.integrableOn_autoCorr_div hκ one_pos _ v
  rw [HigherDimLFPP.covariance_congr_ae (refWin_ae hW ρ hL z) (refWin_ae hW ρ hL z'), hW.cov_eq,
    inner_sub_left, inner_sub_right, inner_sub_right, HigherDimLFPP.inner_bandVec hκ one_pos one_pos,
    HigherDimLFPP.inner_bandVec hκ one_pos one_pos, HigherDimLFPP.inner_bandVec hκ one_pos one_pos,
    HigherDimLFPP.inner_bandVec hκ one_pos one_pos, max_self, min_self]
  have e : ∀ r : ℝ, (ConformalDimension.Field.kk d (r⁻¹ • ((z : Rd d) - z')) -
      ConformalDimension.Field.kk d (r⁻¹ • (z : Rd d)) - ConformalDimension.Field.kk d (r⁻¹ • (z' : Rd d)) + 1) / r =
      HigherDimLFPP.autoCorr (kappa0 d) (r⁻¹ • ((z : Rd d) - z')) / r -
        HigherDimLFPP.autoCorr (kappa0 d) (r⁻¹ • ((z : Rd d) - 0)) / r -
        (HigherDimLFPP.autoCorr (kappa0 d) (r⁻¹ • ((0 : Rd d) - z')) / r -
          HigherDimLFPP.autoCorr (kappa0 d) (r⁻¹ • ((0 : Rd d) - 0)) / r) := by
    intro r
    simp only [sub_zero, zero_sub, smul_neg, HigherDimLFPP.autoCorr_neg, smul_zero, HigherDimLFPP.autoCorr_zero hκ,
      ConformalDimension.Field.kk]
    ring
  simp_rw [e]
  have hAB : IntegrableOn (fun r : ℝ => HigherDimLFPP.autoCorr (kappa0 d) (r⁻¹ • ((z : Rd d) - z')) / r -
      HigherDimLFPP.autoCorr (kappa0 d) (r⁻¹ • ((z : Rd d) - 0)) / r) (Ioo 1 (Real.exp L)) := (hi _).sub (hi _)
  have hCD : IntegrableOn (fun r : ℝ => HigherDimLFPP.autoCorr (kappa0 d) (r⁻¹ • ((0 : Rd d) - z')) / r -
      HigherDimLFPP.autoCorr (kappa0 d) (r⁻¹ • ((0 : Rd d) - 0)) / r) (Ioo 1 (Real.exp L)) := (hi _).sub (hi _)
  rw [integral_sub hAB hCD, integral_sub (hi _) (hi _), integral_sub (hi _) (hi _)]

/-! ## The reference family -/

section Ref

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- The reference family indexed by `Option U`: `none ↦ B⁰_L`, `some z ↦ Ỹ_L(z)`. -/
def refFam (P : Measure Ω) (W : WN d → Ω → ℝ) (ρ L : ℝ) (i : Option (PBall d ρ)) (ω : Ω) : ℝ :=
  Option.elim i (refIncr W L ω) fun z => refWin P W ρ L ω z

/-- The white-noise vectors of the reference family. -/
def refVec (d : ℕ) (ρ L : ℝ) (i : Option (PBall d ρ)) : WN d :=
  Option.elim i (bandVec (kappa0 d) 1 (Real.exp L) 0) fun z =>
    bandVec (kappa0 d) 1 (Real.exp L) (z : Rd d) - bandVec (kappa0 d) 1 (Real.exp L) 0

theorem refFam_ae [NeZero d] (hW : IsWhiteNoise P W) (ρ : ℝ) {L : ℝ} (hL : 0 ≤ L) (i : Option (PBall d ρ)) :
    refFam P W ρ L i =ᵐ[P] W (refVec d ρ L i) := by
  cases i with
  | none => exact EventuallyEq.rfl
  | some z => exact refWin_ae hW ρ hL z

theorem measurable_refFam (hW : IsWhiteNoise P W) (ρ L : ℝ) (i : Option (PBall d ρ)) :
    Measurable (refFam P W ρ L i) := by
  cases i with
  | none => exact measurable_refIncr hW L
  | some z => exact (ContinuousMap.measurable_eval z).comp (measurable_refWin ρ L)

/-- **Cameron–Martin on the reference window**: `E[Ψ(B⁰_L, Ỹ_L) e^{λB⁰_L − λ²L/2}] = E[Ψ(B⁰_L + λL, λ m_L + Ỹ_L)]`. -/
theorem lintegral_tilt_refPair [NeZero d] (hW : IsWhiteNoise P W) (ρ : ℝ) {L : ℝ} (hL : 0 ≤ L) (lam : ℝ)
    {Ψ : ℝ × C(PBall d ρ, ℝ) → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ ω, Ψ (refIncr W L ω, refWin P W ρ L ω) *
        ENNReal.ofReal (Real.exp (lam * refIncr W L ω - lam ^ 2 * L / 2)) ∂P =
      ∫⁻ ω, Ψ (refIncr W L ω + lam * L, lam • meanTC ρ L + refWin P W ρ L ω) ∂P := by
  have hZae := refFam_ae (P := P) hW ρ hL
  have hZ : IsGaussianProcess (refFam P W ρ L) P :=
    (hW.isGaussianProcess_comp (refVec d ρ L)).congr fun i => (hZae i).symm
  have hZm := measurable_refFam (P := P) hW ρ L
  have hZc : ∀ i, P[refFam P W ρ L i] = 0 := fun i => by
    rw [integral_congr_ae (hZae i), hW.integral_eq_zero]
  have hcov : ∀ i, cov[refFam P W ρ L i, refFam P W ρ L none; P] = ⟪refVec d ρ L i, refVec d ρ L none⟫ :=
    fun i => by rw [HigherDimLFPP.covariance_congr_ae (hZae i) (hZae none), hW.cov_eq]
  have e3 : cov[refFam P W ρ L none, refFam P W ρ L none; P] = L := by
    rw [hcov]
    exact inner_refVec_none hL
  have hc : Continuous fun g : C(PBall d ρ, ℝ) => lam • meanTC ρ L + g := continuous_const.add continuous_id
  have hV' : Measurable fun ω => (refIncr W L ω + lam * L, lam • meanTC ρ L + refWin P W ρ L ω) :=
    ((measurable_refIncr hW L).add_const _).prodMk (hc.measurable.comp (measurable_refWin ρ L))
  have hι : Measurable (Prod.map (id : ℝ → ℝ) fun f : C(PBall d ρ, ℝ) => (f : PBall d ρ → ℝ)) :=
    measurable_id.prodMap measurable_coe_continuousMap
  refine lintegral_mul_eq_of_indicator prod_measurableSpace_eq_comap
    ((measurable_refIncr hW L).prodMk (measurable_refWin ρ L)) hV'
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.mul (measurable_refIncr hW L)).sub_const _))) (fun B hB => ?_) hΨ
  have hΦ : Measurable fun f : Option (PBall d ρ) → ℝ =>
      B.indicator (1 : ℝ × (PBall d ρ → ℝ) → ℝ≥0∞) (optProj f) :=
    (measurable_one.indicator hB).comp measurable_optProj
  have h := LBMHigherDim.lintegral_mul_wick_one hZ hZm hZc none lam hΦ
  have e2 : ∀ ω, optProj (fun k => refFam P W ρ L k ω + lam * cov[refFam P W ρ L k, refFam P W ρ L none; P]) =
      Prod.map (id : ℝ → ℝ) (fun f : C(PBall d ρ, ℝ) => (f : PBall d ρ → ℝ))
        (refIncr W L ω + lam * L, lam • meanTC ρ L + refWin P W ρ L ω) := by
    intro ω
    simp only [hcov]
    refine Prod.ext ?_ ?_
    · simp only [optProj, refFam, refVec, Option.elim, Prod.map_fst, id]
      rw [inner_refVec_none hL]
    · funext z
      simp only [optProj, refFam, refVec, Option.elim, Prod.map_snd, ContinuousMap.add_apply,
        ContinuousMap.smul_apply, meanTC_apply, smul_eq_mul]
      rw [inner_refVec_some hL]
      ring
  refine Eq.trans (lintegral_congr fun ω => ?_) (Eq.trans h ?_)
  · rw [e3]
    rfl
  · rw [← lintegral_indicator_one (hV' (hι hB))]
    refine lintegral_congr fun ω => ?_
    rw [e2 ω]
    rfl

end Ref

/-! ## The window of the coarse field has the law of the reference window -/

section Field

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- The window bands are images of the reference bands under the similarity `T z = x + e^{-(s+L)} z`. -/
theorem bandVec_window_sim (x : Rd d) (s L : ℝ) (y : Rd d) :
    bandVec (kappa0 d) (Real.exp (-(s + L))) (Real.exp (-s)) (x + Real.exp (-(s + L)) • y) =
      simL2 (LinearIsometryEquiv.refl ℝ (Rd d)) x (Real.exp_pos (-(s + L)))
        (bandVec (kappa0 d) 1 (Real.exp L) y) := by
  have h : bandVec (kappa0 d) (Real.exp (-(s + L))) (Real.exp (-s)) (x + Real.exp (-(s + L)) • y) =
      simL2 (LinearIsometryEquiv.refl ℝ (Rd d)) x (Real.exp_pos (-(s + L)))
        (bandVec (kappa0 d) (Real.exp (-(s + L)) / Real.exp (-(s + L))) (Real.exp (-s) / Real.exp (-(s + L))) y) :=
    HigherDimLFPP.bandVec_sim ConformalDimension.Field.isLFPPKernel_kappa0
      (LinearIsometryEquiv.refl ℝ (Rd d)) x (Real.exp_pos (-(s + L))) (Real.exp_pos (-(s + L))) (Real.exp (-s)) y
  have e1 : Real.exp (-(s + L)) / Real.exp (-(s + L)) = 1 := div_self (Real.exp_pos _).ne'
  have e2 : Real.exp (-s) / Real.exp (-(s + L)) = Real.exp L := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [e1, e2] at h
  exact h

theorem winIncr_ae (hW : IsWhiteNoise P W) {s L : ℝ} (hs : 0 ≤ s) (hL : 0 ≤ L) (y : Rd d) :
    winIncr P W L (s + L) y =ᵐ[P] W (bandVec (kappa0 d) (Real.exp (-(s + L))) (Real.exp (-s)) y) := by
  have hH := ConformalDimension.Chaos.isBandField_bandField hW
  filter_upwards [hH.ae_eq (s + L) y, hH.ae_eq s y, hW.sub_ae (bandT (s + L) y) (bandT s y)] with ω h1 h2 h3
  rw [winIncr, add_sub_cancel_right, h1, h2, ← h3, ConformalDimension.Chaos.bandT_sub_bandT hs (by linarith)]

/-- **The window has the law of the reference window**: `(B_L(s+L,x), g^{[L]}_{s+L,x}) =ᵈ (B⁰_L, Ỹ_L)` (`s, L ≥ 0`). -/
theorem map_winPair_eq [NeZero d] (hW : IsWhiteNoise P W) (ρ : ℝ) {s L : ℝ} (hs : 0 ≤ s) (hL : 0 ≤ L) (x : Rd d) :
    P.map (fun ω => (winIncr P W L (s + L) x ω, winProf P W ρ L (s + L) x ω)) =
      P.map (fun ω => (refIncr W L ω, refWin P W ρ L ω)) := by
  have hr : 0 < Real.exp (-(s + L)) := Real.exp_pos _
  have hW₁ : IsWhiteNoise P (fun f => W (simL2 (LinearIsometryEquiv.refl ℝ (Rd d)) x hr f)) :=
    hW.comp_simL2 _ x hr
  refine map_pair_eq_of_ae_eq hW₁ hW (bandVec (kappa0 d) 1 (Real.exp L) 0)
    (fun z => bandVec (kappa0 d) 1 (Real.exp L) (z : Rd d) - bandVec (kappa0 d) 1 (Real.exp L) 0)
    (measurable_winIncr L (s + L) x) (measurable_winProf ρ L (s + L) x) (measurable_refIncr hW L)
    (measurable_refWin ρ L) ?_ (fun z => ?_) EventuallyEq.rfl (refWin_ae hW ρ hL)
  · have h := bandVec_window_sim (d := d) x s L 0
    rw [smul_zero, add_zero] at h
    show winIncr P W L (s + L) x =ᵐ[P] fun ω =>
      W (simL2 (LinearIsometryEquiv.refl ℝ (Rd d)) x hr (bandVec (kappa0 d) 1 (Real.exp L) 0)) ω
    rw [← h]
    exact winIncr_ae hW hs hL x
  · filter_upwards [winIncr_ae hW hs hL (x + Real.exp (-(s + L)) • (z : Rd d)), winIncr_ae hW hs hL x,
      hW.sub_ae (bandVec (kappa0 d) (Real.exp (-(s + L))) (Real.exp (-s)) (x + Real.exp (-(s + L)) • (z : Rd d)))
        (bandVec (kappa0 d) (Real.exp (-(s + L))) (Real.exp (-s)) x)] with ω h1 h2 h3
    have h0 := bandVec_window_sim (d := d) x s L 0
    rw [smul_zero, add_zero] at h0
    show winProf P W ρ L (s + L) x ω z = W (simL2 (LinearIsometryEquiv.refl ℝ (Rd d)) x hr
      (bandVec (kappa0 d) 1 (Real.exp L) (z : Rd d) - bandVec (kappa0 d) 1 (Real.exp L) 0)) ω
    rw [map_sub, ← bandVec_window_sim, ← h0, h3, winProf_apply, h1, h2]

theorem measurable_winPair (ρ L t : ℝ) (x : Rd d) :
    Measurable fun ω => (winIncr P W L t x ω, winProf P W ρ L t x ω) :=
  (measurable_winIncr L t x).prodMk (measurable_winProf ρ L t x)

/-- The window pair has the law `refPairLaw d ρ L` (independent of `s`, `x` and the white noise). -/
theorem map_winPair [NeZero d] (hW : IsWhiteNoise P W) (ρ : ℝ) {s L : ℝ} (hs : 0 ≤ s) (hL : 0 ≤ L) (x : Rd d) :
    P.map (fun ω => (winIncr P W L (s + L) x ω, winProf P W ρ L (s + L) x ω)) = refPairLaw d ρ L :=
  (map_winPair_eq hW ρ hs hL x).trans (map_refPair hW ρ hL)

/-- **(G*3)**, the tilted window: `E[Ψ(B_L, g^{[L]}_{s+L,x}) e^{λB_L − λ²L/2}] = E[Ψ(B⁰_L + λL, λ m_L + Ỹ_L)]`. -/
theorem lintegral_tilt_winPair [NeZero d] (hW : IsWhiteNoise P W) (ρ : ℝ) {s L : ℝ} (hs : 0 ≤ s) (hL : 0 ≤ L)
    (x : Rd d) (lam : ℝ) {Ψ : ℝ × C(PBall d ρ, ℝ) → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ ω, Ψ (winIncr P W L (s + L) x ω, winProf P W ρ L (s + L) x ω) *
        ENNReal.ofReal (Real.exp (lam * winIncr P W L (s + L) x ω - lam ^ 2 * L / 2)) ∂P =
      ∫⁻ ω, Ψ (refIncr W L ω + lam * L, lam • meanTC ρ L + refWin P W ρ L ω) ∂P := by
  have hF : Measurable fun q : ℝ × C(PBall d ρ, ℝ) =>
      Ψ q * ENNReal.ofReal (Real.exp (lam * q.1 - lam ^ 2 * L / 2)) :=
    hΨ.mul (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.mul measurable_fst).sub_const _)))
  have h1 := lintegral_map (μ := P) hF (measurable_winPair (P := P) (W := W) ρ L (s + L) x)
  have h2 := lintegral_map (μ := P) hF ((measurable_refIncr hW L).prodMk (measurable_refWin (P := P) (W := W) ρ L))
  rw [map_winPair_eq hW ρ hs hL x] at h1
  exact (h1.symm.trans h2).trans (lintegral_tilt_refPair hW ρ hL lam hΨ)

/-- **(G*3)**: under the tilt `e^{λB_L − λ²L/2}` the window `g^{[L]}_{s+L,x}` has the law of `g^{[L]}_*` (with mean
`λ m_L`): `E[Ψ(g^{[L]}_{s+L,x}) e^{λB_L − λ²L/2}] = ∫ Ψ d(winLaw d ρ λ L)`. -/
theorem lintegral_tilt_winProf [NeZero d] (hW : IsWhiteNoise P W) (ρ : ℝ) {s L : ℝ} (hs : 0 ≤ s) (hL : 0 ≤ L)
    (x : Rd d) (lam : ℝ) {Ψ : C(PBall d ρ, ℝ) → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ ω, Ψ (winProf P W ρ L (s + L) x ω) *
        ENNReal.ofReal (Real.exp (lam * winIncr P W L (s + L) x ω - lam ^ 2 * L / 2)) ∂P =
      ∫⁻ g, Ψ g ∂(winLaw d ρ lam L) := by
  rw [lintegral_tilt_winPair (Ψ := fun q => Ψ q.2) hW ρ hs hL x lam (hΨ.comp measurable_snd),
    ← map_gWin hW ρ lam hL, lintegral_map hΨ (measurable_gWin ρ lam L)]
  rfl

/-- At `s = 0`: the tilted profile `g_{L,x}` (tilt `e^{λX_L(x) − λ²L/2}`) has the law `winLaw d ρ λ L`
(blueprint A §A13.8 (j)). -/
theorem lintegral_tilt_prof_eq_winLaw [NeZero d] (hW : IsWhiteNoise P W) (ρ : ℝ) {L : ℝ} (hL : 0 ≤ L) (x : Rd d)
    (lam : ℝ) {Ψ : C(PBall d ρ, ℝ) → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ ω, Ψ (prof P W ρ L x ω) * ENNReal.ofReal (Real.exp (lam * bandField P W L x ω - lam ^ 2 * L / 2)) ∂P =
      ∫⁻ g, Ψ g ∂(winLaw d ρ lam L) := by
  have h := lintegral_tilt_winProf hW ρ le_rfl hL x lam hΨ
  simp only [zero_add, winProf_self, winIncr_self] at h
  exact h

end Field

/-- **The tilted reference pair law**: the law of `(B⁰_L + λL, λ m_L + Ỹ_L)`. -/
def tiltPairLaw (d : ℕ) [NeZero d] (ρ lam L : ℝ) : Measure (ℝ × C(PBall d ρ, ℝ)) :=
  stdP.map fun ω => (refIncr (ConformalDimension.Field.stdWN d) L ω + lam * L,
    lam • meanTC ρ L + refWin stdP (ConformalDimension.Field.stdWN d) ρ L ω)

instance [NeZero d] (ρ lam L : ℝ) : IsProbabilityMeasure (tiltPairLaw d ρ lam L) := by
  unfold tiltPairLaw
  infer_instance

theorem measurable_tiltPair [NeZero d] (ρ lam L : ℝ) :
    Measurable fun ω => (refIncr (ConformalDimension.Field.stdWN d) L ω + lam * L,
      lam • meanTC ρ L + refWin stdP (ConformalDimension.Field.stdWN d) ρ L ω) :=
  ((measurable_refIncr ConformalDimension.Field.isWhiteNoise_stdWN L).add_const _).prodMk
    (((continuous_const.add continuous_id : Continuous fun g : C(PBall d ρ, ℝ) => lam • meanTC ρ L + g)).measurable.comp
      (measurable_refWin ρ L))

/-- `∫ Ψ(q) e^{λ q₁ − λ²L/2} d(refPairLaw) = ∫ Ψ d(tiltPairLaw)` (`L ≥ 0`). -/
theorem lintegral_tilt_refPairLaw [NeZero d] (ρ : ℝ) {L : ℝ} (hL : 0 ≤ L) (lam : ℝ)
    {Ψ : ℝ × C(PBall d ρ, ℝ) → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ q, Ψ q * ENNReal.ofReal (Real.exp (lam * q.1 - lam ^ 2 * L / 2)) ∂(refPairLaw d ρ L) =
      ∫⁻ q, Ψ q ∂(tiltPairLaw d ρ lam L) := by
  have hF : Measurable fun q : ℝ × C(PBall d ρ, ℝ) =>
      Ψ q * ENNReal.ofReal (Real.exp (lam * q.1 - lam ^ 2 * L / 2)) :=
    hΨ.mul (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.mul measurable_fst).sub_const _)))
  rw [refPairLaw, tiltPairLaw, lintegral_map hF ((measurable_refIncr ConformalDimension.Field.isWhiteNoise_stdWN
    L).prodMk (measurable_refWin ρ L)), lintegral_map hΨ (measurable_tiltPair ρ lam L)]
  exact lintegral_tilt_refPair ConformalDimension.Field.isWhiteNoise_stdWN ρ hL lam hΨ

/-- The window marginal of the tilted pair law is `winLaw`. -/
theorem map_snd_tiltPairLaw [NeZero d] (ρ lam L : ℝ) :
    (tiltPairLaw d ρ lam L).map Prod.snd = winLaw d ρ lam L := by
  rw [tiltPairLaw, Measure.map_map measurable_snd (measurable_tiltPair ρ lam L), winLaw]
  rfl

end MinkowskiContent.Profile
