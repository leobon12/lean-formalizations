import MinkowskiContent.Profile.Law
import MinkowskiContent.Profile.GaussSup
import MinkowskiContent.Field.Filtration
import HigherDimLFPP.Field.SymmetryLaw

/-!
# The limiting profile `g_*`, the reference windows and pasts (blueprint C §C.12.G (G*1), (G*2); packet MC-5)

All objects are realized on an arbitrary white noise `W` (any probability space) at the **unit scale**, with the coarse
point fields `c_b = MinkowskiContent.Field.coarsePt P W b` of MA-1 (continuous versions of `x ↦ W(wnsPt b x)`, the noise
of scales `≥ b`):

* `refInf P W ρ = Ỹ_∞ = c₁(·) − c₁(0)` (scales `[1, ∞)`), `refPast P W ρ L = c_{e^L}(·) − c_{e^L}(0)` (scales
  `[e^L, ∞)`), `refWin P W ρ L = Ỹ_L = Ỹ_∞ − refPast L` (scales `(1, e^L)`: a version of
  `z ↦ W(k_{1,e^L,z} − k_{1,e^L,0})`, `refWin_ae`), `refIncr W L = B⁰_L = W(k_{1,e^L,0})` (variance `L`);
* **`gStar P W ρ γ = g_* = γ m_* + Ỹ_∞`**, **`gWin P W ρ γ L = g^{[L]}_* = γ m_L + Ỹ_L`**; the past
  `gStar − gWin = γ (m_* − m_L) + refPast L` (`gStar_sub_gWin`);
* their laws do not depend on the white noise (`map_gStar`, `map_gWin`, `map_refPair`); `profLaw d ρ γ`,
  `winLaw d ρ γ L`, `refPairLaw d ρ L` are these laws (realized on ConformalDimension's standard white noise);
* (G*1) `isGaussianProcess_refInf`, `covariance_refInf` (centred Gaussian, covariance `⟪u_∞(z), u_∞(z')⟫`, mean of `g_*`
  is `γ m_*`), exponential moments of `‖g_*‖` (`lintegral_exp_norm_gStar_le`) and of `‖g^{[L]}_*‖` uniformly in `L`;
* (G*2) **the past is independent of the window** (`indepFun_refWin_refPast`, and in general
  `indepFun_refPast_sub_refPast`: the bands `[e^L, e^N)` and `[e^N, ∞)`), and **`E e^{l e^L ‖refPast L‖} ≤ C`
  uniformly in `L`** (`lintegral_exp_norm_refPast_le`).

Vector identity used (new): `wnsPt r x − wnsPt R x = k_{r,R,x}` for `0 < r ≤ R` (`wnsPt_sub_wnsPt_eq`; MA-1 has
`R = 1`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace
open HigherDimLFPP (Rd WN IsWhiteNoise bandVec bandKernel)
open HigherDimLQGMetric (wnsPt wnsPtRep wnsFn kappa0 wnsNoiseSpace)
open MinkowskiContent.Field (coarsePt coarsePt_ae measurable_coarsePt continuous_coarsePt coarseNoiseSpace)

namespace MinkowskiContent.Profile

variable {d : ℕ}

/-! ## Vector identities -/

/-- Representatives: off `{t = r}`, `wnsPtRep r x − wnsPtRep R x = k_{r,R,x}` (`0 < r ≤ R`). -/
theorem wnsPtRep_sub_wnsPtRep' {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (x : Rd d) {p : ℝ × Rd d} (hp : p.1 ≠ r) :
    wnsPtRep r x p - wnsPtRep R x p = bandKernel (kappa0 d) r R x p := by
  obtain ⟨t, y⟩ := p
  simp only at hp
  simp only [wnsPtRep, wnsFn, bandKernel]
  rcases le_or_gt t 0 with ht0 | ht0
  · have h1 : t ∉ Ici r := fun h => absurd (lt_of_lt_of_le hr h) (not_lt.2 ht0)
    have h2 : t ∉ Ici R := fun h => absurd (lt_of_lt_of_le (lt_of_lt_of_le hr hrR) h) (not_lt.2 ht0)
    have h3 : t ∉ Ioo 0 r := fun h => absurd h.1 (not_lt.2 ht0)
    have h4 : t ∉ Ioo 0 R := fun h => absurd h.1 (not_lt.2 ht0)
    have h5 : t ∉ Ioo r R := fun h => absurd (lt_trans hr h.1) (not_lt.2 ht0)
    simp only [indicator_of_notMem h1, indicator_of_notMem h2, indicator_of_notMem h3,
      indicator_of_notMem h4, indicator_of_notMem h5]
    ring
  rcases lt_or_gt_of_ne hp with htr | htr
  · have h1 : t ∉ Ici r := fun h => absurd (mem_Ici.1 h) (not_le.2 htr)
    have h2 : t ∉ Ici R := fun h => absurd (mem_Ici.1 h) (not_le.2 (lt_of_lt_of_le htr hrR))
    have h3 : t ∈ Ioo 0 r := ⟨ht0, htr⟩
    have h4 : t ∈ Ioo 0 R := ⟨ht0, lt_of_lt_of_le htr hrR⟩
    have h5 : t ∉ Ioo r R := fun h => absurd h.1 (not_lt.2 htr.le)
    simp only [indicator_of_notMem h1, indicator_of_notMem h2, indicator_of_mem h3,
      indicator_of_mem h4, indicator_of_notMem h5]
    ring
  rcases lt_or_ge t R with htR | htR
  · have h1 : t ∈ Ici r := mem_Ici.2 htr.le
    have h2 : t ∉ Ici R := fun h => absurd (mem_Ici.1 h) (not_le.2 htR)
    have h3 : t ∉ Ioo 0 r := fun h => absurd h.2 (not_lt.2 htr.le)
    have h4 : t ∈ Ioo 0 R := ⟨ht0, htR⟩
    have h5 : t ∈ Ioo r R := ⟨htr, htR⟩
    simp only [indicator_of_mem h1, indicator_of_notMem h2, indicator_of_notMem h3,
      indicator_of_mem h4, indicator_of_mem h5]
    ring
  · have h1 : t ∈ Ici r := mem_Ici.2 htr.le
    have h2 : t ∈ Ici R := mem_Ici.2 htR
    have h3 : t ∉ Ioo 0 r := fun h => absurd h.2 (not_lt.2 htr.le)
    have h4 : t ∉ Ioo 0 R := fun h => absurd h.2 (not_lt.2 htR)
    have h5 : t ∉ Ioo r R := fun h => absurd h.2 (not_lt.2 htR)
    simp only [indicator_of_mem h1, indicator_of_mem h2, indicator_of_notMem h3,
      indicator_of_notMem h4, indicator_of_notMem h5]
    ring

/-- **`wnsPt r x − wnsPt R x = k_{r,R,x}`** for `0 < r ≤ R` (the coarse point vectors at two cutoffs differ by a band). -/
theorem wnsPt_sub_wnsPt_eq [NeZero d] {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (x : Rd d) :
    wnsPt r x - wnsPt R x = bandVec (kappa0 d) r R x := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (wnsPt r x) (wnsPt R x), HigherDimLQGMetric.coeFn_wnsPt hr x,
    HigherDimLQGMetric.coeFn_wnsPt (lt_of_lt_of_le hr hrR) x,
    HigherDimLFPP.coeFn_bandVec ConformalDimension.Field.isLFPPKernel_kappa0 hr R x,
    MinkowskiContent.Field.ae_fst_ne (d := d) r] with p h1 h2 h3 h4 h5
  rw [h1, Pi.sub_apply, h2, h3, h4]
  exact wnsPtRep_sub_wnsPtRep' hr hrR x h5

/-- `wnsPt b z − wnsPt b 0` vanishes on the scales `(0, b)`. -/
theorem wnsPt_sub_mem_coarseNoiseSpace' [NeZero d] {b : ℝ} (hb : 0 < b) (z : Rd d) :
    wnsPt b z - wnsPt b 0 ∈ coarseNoiseSpace (d := d) b := by
  filter_upwards [Lp.coeFn_sub (wnsPt b z) (wnsPt b 0), HigherDimLQGMetric.coeFn_wnsPt hb z,
    HigherDimLQGMetric.coeFn_wnsPt hb 0] with p h1 h2 h3 hp
  rw [h1, Pi.sub_apply, h2, h3]
  have h4 : p.1 ∉ Ici b := fun h => absurd hp.2 (not_lt.2 (mem_Ici.1 h))
  simp only [wnsPtRep, indicator_of_notMem h4]
  ring

/-- A band `k_{a,R,z}` (`0 < a`) is supported in the scales `(0, R)`. -/
theorem bandVec_mem_wnsNoiseSpace {a R : ℝ} (ha : 0 < a) (z : Rd d) :
    bandVec (kappa0 d) a R z ∈ wnsNoiseSpace (univ : Set (Rd d)) R := by
  filter_upwards [HigherDimLFPP.coeFn_bandVec ConformalDimension.Field.isLFPPKernel_kappa0 ha R z] with p hp hpn
  rw [hp]
  have h : p.1 ∉ Ioo a R := fun h => hpn (mem_prod.2 ⟨⟨lt_trans ha h.1, h.2⟩, mem_univ _⟩)
  simp only [bandKernel, indicator_of_notMem h]

/-- The band `(e^L, e^N)` is orthogonal to the coarse increments at cutoff `e^N`. -/
theorem inner_bandVec_wnsPt_sub_eq_zero [NeZero d] {a N : ℝ} (ha : 0 < a) (z w : Rd d) :
    ⟪bandVec (kappa0 d) a (Real.exp N) z, wnsPt (Real.exp N) w - wnsPt (Real.exp N) 0⟫ = 0 :=
  MinkowskiContent.Field.inner_eq_zero_of_mem_coarseNoiseSpace (bandVec_mem_wnsNoiseSpace ha z)
    (wnsPt_sub_mem_coarseNoiseSpace' (Real.exp_pos N) w)

/-! ## The reference objects -/

section Ref

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- `B⁰_L = W(k_{1,e^L,0})` (variance `L`). -/
def refIncr (W : WN d → Ω → ℝ) (L : ℝ) (ω : Ω) : ℝ := W (bandVec (kappa0 d) 1 (Real.exp L) 0) ω

/-- The coarse increments `c_b(·) − c_b(0)` on `U` (scales `≥ b`). -/
def refCoarse (P : Measure Ω) (W : WN d → Ω → ℝ) (ρ b : ℝ) (ω : Ω) : C(PBall d ρ, ℝ) :=
  ⟨fun z => coarsePt P W b (z : Rd d) ω - coarsePt P W b 0 ω,
    ((continuous_coarsePt b ω).comp continuous_subtype_val).sub continuous_const⟩

@[simp]
theorem refCoarse_apply (P : Measure Ω) (W : WN d → Ω → ℝ) (ρ b : ℝ) (ω : Ω) (z : PBall d ρ) :
    refCoarse P W ρ b ω z = coarsePt P W b (z : Rd d) ω - coarsePt P W b 0 ω := rfl

/-- **`Ỹ_∞ = c₁(·) − c₁(0)`** (scales `[1, ∞)`). -/
def refInf (P : Measure Ω) (W : WN d → Ω → ℝ) (ρ : ℝ) : Ω → C(PBall d ρ, ℝ) := refCoarse P W ρ 1

/-- **The reference past** `c_{e^L}(·) − c_{e^L}(0)` (scales `[e^L, ∞)`). -/
def refPast (P : Measure Ω) (W : WN d → Ω → ℝ) (ρ L : ℝ) : Ω → C(PBall d ρ, ℝ) := refCoarse P W ρ (Real.exp L)

/-- **The reference window** `Ỹ_L = Ỹ_∞ − refPast L` (scales `(1, e^L)`). -/
def refWin (P : Measure Ω) (W : WN d → Ω → ℝ) (ρ L : ℝ) (ω : Ω) : C(PBall d ρ, ℝ) :=
  refInf P W ρ ω - refPast P W ρ L ω

/-- **`g_* = γ m_* + Ỹ_∞`**. -/
def gStar (P : Measure Ω) (W : WN d → Ω → ℝ) (ρ γ : ℝ) (ω : Ω) : C(PBall d ρ, ℝ) :=
  γ • meanStarC ρ + refInf P W ρ ω

/-- **`g^{[L]}_* = γ m_L + Ỹ_L`**. -/
def gWin (P : Measure Ω) (W : WN d → Ω → ℝ) (ρ γ L : ℝ) (ω : Ω) : C(PBall d ρ, ℝ) :=
  γ • meanTC ρ L + refWin P W ρ L ω

theorem refPast_zero (P : Measure Ω) (W : WN d → Ω → ℝ) (ρ : ℝ) : refPast P W ρ 0 = refInf P W ρ := by
  rw [refPast, Real.exp_zero, refInf]

/-- **The past of `g_*`**: `g_* − g^{[L]}_* = γ (m_* − m_L) + refPast L`. -/
theorem gStar_sub_gWin (P : Measure Ω) (W : WN d → Ω → ℝ) (ρ γ L : ℝ) (ω : Ω) :
    gStar P W ρ γ ω - gWin P W ρ γ L ω = γ • (meanStarC ρ - meanTC ρ L) + refPast P W ρ L ω := by
  rw [gStar, gWin, refWin, smul_sub]
  abel

theorem measurable_refIncr (hW : IsWhiteNoise P W) (L : ℝ) : Measurable (refIncr W L) := hW.measurable _

theorem measurable_refCoarse (ρ b : ℝ) : Measurable (refCoarse P W ρ b) :=
  ContinuousMap.measurable_iff_eval.2 fun _ => (measurable_coarsePt b _).sub (measurable_coarsePt b 0)

theorem measurable_refInf (ρ : ℝ) : Measurable (refInf P W ρ) := measurable_refCoarse ρ 1

theorem measurable_refPast (ρ L : ℝ) : Measurable (refPast P W ρ L) := measurable_refCoarse ρ _

theorem measurable_refWin (ρ L : ℝ) : Measurable (refWin P W ρ L) :=
  ContinuousMap.measurable_iff_eval.2 fun z =>
    ((ContinuousMap.measurable_eval z).comp (measurable_refInf ρ)).sub
      ((ContinuousMap.measurable_eval z).comp (measurable_refPast ρ L))

theorem measurable_gStar (ρ γ : ℝ) : Measurable (gStar P W ρ γ) :=
  ((continuous_const.add continuous_id : Continuous fun g : C(PBall d ρ, ℝ) => γ • meanStarC ρ + g)).measurable.comp
    (measurable_refInf ρ)

theorem measurable_gWin (ρ γ L : ℝ) : Measurable (gWin P W ρ γ L) :=
  ((continuous_const.add continuous_id : Continuous fun g : C(PBall d ρ, ℝ) => γ • meanTC ρ L + g)).measurable.comp
    (measurable_refWin ρ L)

theorem refCoarse_ae [NeZero d] (hW : IsWhiteNoise P W) (ρ : ℝ) {b : ℝ} (hb : 0 < b) (z : PBall d ρ) :
    (fun ω => refCoarse P W ρ b ω z) =ᵐ[P] W (wnsPt b (z : Rd d) - wnsPt b 0) := by
  filter_upwards [coarsePt_ae hW hb (z : Rd d), coarsePt_ae hW hb 0,
    hW.sub_ae (wnsPt b (z : Rd d)) (wnsPt b 0)] with ω h1 h2 h3
  rw [refCoarse_apply, h1, h2, h3]

/-- `Ỹ_L(z) = W(k_{1,e^L,z} − k_{1,e^L,0})` a.s. (`L ≥ 0`). -/
theorem refWin_ae [NeZero d] (hW : IsWhiteNoise P W) (ρ : ℝ) {L : ℝ} (hL : 0 ≤ L) (z : PBall d ρ) :
    (fun ω => refWin P W ρ L ω z) =ᵐ[P]
      W (bandVec (kappa0 d) 1 (Real.exp L) (z : Rd d) - bandVec (kappa0 d) 1 (Real.exp L) 0) := by
  have h1L : (1 : ℝ) ≤ Real.exp L := Real.one_le_exp hL
  filter_upwards [refCoarse_ae hW ρ one_pos z, refCoarse_ae hW ρ (Real.exp_pos L) z,
    hW.sub_ae (wnsPt 1 (z : Rd d) - wnsPt 1 0) (wnsPt (Real.exp L) (z : Rd d) - wnsPt (Real.exp L) 0)]
    with ω h1 h2 h3
  have e : bandVec (kappa0 d) 1 (Real.exp L) (z : Rd d) - bandVec (kappa0 d) 1 (Real.exp L) 0 =
      (wnsPt 1 (z : Rd d) - wnsPt 1 0) - (wnsPt (Real.exp L) (z : Rd d) - wnsPt (Real.exp L) 0) := by
    rw [← wnsPt_sub_wnsPt_eq one_pos h1L, ← wnsPt_sub_wnsPt_eq one_pos h1L]
    abel
  rw [e, h3]
  simp only [refWin, ContinuousMap.sub_apply, refInf, refPast]
  rw [h1, h2]

theorem isGaussianProcess_refInf [NeZero d] (hW : IsWhiteNoise P W) (ρ : ℝ) :
    IsGaussianProcess (fun z : PBall d ρ => fun ω => refInf P W ρ ω z) P :=
  (hW.isGaussianProcess_comp fun z : PBall d ρ => wnsPt 1 (z : Rd d) - wnsPt 1 0).congr fun z =>
    (refCoarse_ae hW ρ one_pos z).symm

/-- **(G*1)**: `Ỹ_∞` is centred with covariance `⟪u_∞(z), u_∞(z')⟫`, `u_∞(z) = wnsPt 1 z − wnsPt 1 0`. -/
theorem integral_refInf [NeZero d] (hW : IsWhiteNoise P W) (ρ : ℝ) (z : PBall d ρ) :
    ∫ ω, refInf P W ρ ω z ∂P = 0 := by
  rw [show refInf P W ρ = refCoarse P W ρ 1 from rfl, integral_congr_ae (refCoarse_ae hW ρ one_pos z),
    hW.integral_eq_zero]

theorem covariance_refInf [NeZero d] (hW : IsWhiteNoise P W) (ρ : ℝ) (z z' : PBall d ρ) :
    cov[fun ω => refInf P W ρ ω z, fun ω => refInf P W ρ ω z'; P] =
      ⟪wnsPt 1 (z : Rd d) - wnsPt 1 0, wnsPt 1 (z' : Rd d) - wnsPt 1 0⟫ := by
  rw [show refInf P W ρ = refCoarse P W ρ 1 from rfl,
    HigherDimLFPP.covariance_congr_ae (refCoarse_ae hW ρ one_pos z) (refCoarse_ae hW ρ one_pos z'), hW.cov_eq]

/-- `wnsPt b x − wnsPt b x' = bandVecM κ₀ [b, ∞) δ_x δ_{x'}` (the `θ`-normalizations cancel). -/
theorem wnsPt_sub_eq_bandVecM {b : ℝ} (hb : 0 < b) (x x' : Rd d) :
    wnsPt b x - wnsPt b x' =
      HigherDimLFPP.bandVecM (kappa0 d) (Ici b) (Measure.dirac x) (Measure.dirac x') := by
  have hκ := HigherDimLQGMetric.wns_isLFPPKernel (d := d)
  obtain ⟨Mθ, hθ⟩ := HigherDimLQGMetric.wns_exists_isBddSupp_theta (d := d)
  have := HigherDimLQGMetric.isFiniteMeasure_posM hθ
  rw [wnsPt, wnsPt, sub_sub_sub_cancel_right,
    HigherDimLFPP.bandVecM_sub_bandVecM hκ (HigherDimLQGMetric.wns_isPairable_pt hb x)
      (HigherDimLQGMetric.wns_isPairable_pt hb x'),
    add_comm (HigherDimLQGMetric.posM (HigherDimLQGMetric.theta d)) (Measure.dirac x'),
    HigherDimLFPP.bandVecM_add_right hκ]

theorem scalePair_dirac_zero (t : ℝ) (z z' : Rd d) :
    HigherDimLFPP.scalePair (kappa0 d) t (Measure.dirac z) (Measure.dirac 0) (Measure.dirac z')
        (Measure.dirac 0) =
      (ConformalDimension.Field.kk d (t⁻¹ • (z - z')) - ConformalDimension.Field.kk d (t⁻¹ • z) -
        ConformalDimension.Field.kk d (t⁻¹ • z') + 1) / t := by
  have hκ := ConformalDimension.Field.isLFPPKernel_kappa0 (d := d)
  simp only [HigherDimLFPP.scalePair, HigherDimLFPP.mixInt, Measure.dirac_prod_dirac, integral_dirac, sub_zero,
    zero_sub, smul_neg, HigherDimLFPP.autoCorr_neg, smul_zero, HigherDimLFPP.autoCorr_zero hκ,
    ConformalDimension.Field.kk]
  ring

/-- **(G*1), the covariance of `g_*`** (the paper's (12.3) law, in the scale variable `r = e^{-s}`):
`Cov(Ỹ_∞(z), Ỹ_∞(z')) = ∫_{[1,∞)} [k((z−z')/r) − k(z/r) − k(z'/r) + 1] dr/r`. -/
theorem covariance_refInf_eq_integral [NeZero d] (hW : IsWhiteNoise P W) (ρ : ℝ) (z z' : PBall d ρ) :
    cov[fun ω => refInf P W ρ ω z, fun ω => refInf P W ρ ω z'; P] =
      ∫ r in Ici (1 : ℝ), (ConformalDimension.Field.kk d (r⁻¹ • ((z : Rd d) - z')) -
        ConformalDimension.Field.kk d (r⁻¹ • (z : Rd d)) - ConformalDimension.Field.kk d (r⁻¹ • (z' : Rd d)) + 1) / r := by
  have hκ := HigherDimLQGMetric.wns_isLFPPKernel (d := d)
  have hp : ∀ x : Rd d, HigherDimLFPP.IsPairable (kappa0 d) (Ici 1) (Measure.dirac x) (Measure.dirac 0) :=
    fun x => HigherDimLFPP.isPairable_of_subset_Ici hκ measurableSet_Ici one_pos subset_rfl _ _
      (by rw [probReal_univ, probReal_univ]) (D := ‖x‖)
      ((ae_dirac_iff (measurableSet_le continuous_norm.measurable measurable_const)).2 le_rfl)
      ((ae_dirac_iff (measurableSet_le continuous_norm.measurable measurable_const)).2
        (by rw [norm_zero]; exact norm_nonneg x))
  rw [covariance_refInf hW ρ z z', wnsPt_sub_eq_bandVecM one_pos, wnsPt_sub_eq_bandVecM one_pos]
  change HigherDimLFPP.scaleCov (kappa0 d) (Ici 1) _ _ _ _ = _
  rw [HigherDimLFPP.scaleCov_eq_integral hκ measurableSet_Ici (fun t (ht : t ∈ Ici (1 : ℝ)) =>
      Set.mem_Ioi.2 (lt_of_lt_of_le one_pos (Set.mem_Ici.1 ht)))
    (hp _) (hp _)]
  simp_rw [scalePair_dirac_zero]

end Ref

/-! ## Laws do not depend on the white noise -/

section Laws

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
  {W : WN d → Ω → ℝ} {W' : WN d → Ω' → ℝ}

/-- Continuous fields on `U` that are versions of the same white-noise family (for two white noises) have the same
law on `C(U, ℝ)`. -/
theorem map_eq_of_ae_eq_pball (hW : IsWhiteNoise P W) (hW' : IsWhiteNoise P' W') {ρ : ℝ} (F : PBall d ρ → WN d)
    {X : Ω → C(PBall d ρ, ℝ)} {X' : Ω' → C(PBall d ρ, ℝ)} (hX : Measurable X) (hX' : Measurable X')
    (hXW : ∀ z, (fun ω => X ω z) =ᵐ[P] W (F z)) (hXW' : ∀ z, (fun ω => X' ω z) =ᵐ[P'] W' (F z)) :
    P.map X = P'.map X' := by
  refine measure_ext_of_comap measurableSpace_continuousMap_eq_comap ?_
  rw [Measure.map_map measurable_coe_continuousMap hX, Measure.map_map measurable_coe_continuousMap hX']
  exact hW.map_eq_of_ae_eq hW' F (fun z => (ContinuousMap.measurable_eval z).comp hX)
    (fun z => (ContinuousMap.measurable_eval z).comp hX') hXW hXW'

/-- The projection `(Option U → ℝ) → ℝ × (U → ℝ)`. -/
def optProj {X : Type*} (f : Option X → ℝ) : ℝ × (X → ℝ) := (f none, fun z => f (some z))

theorem measurable_optProj {X : Type*} : Measurable (optProj (X := X)) :=
  (measurable_pi_apply none).prodMk (measurable_pi_iff.2 fun z => measurable_pi_apply (some z))

/-- Pairs `(B, X)` that are versions of the same white-noise family (`B ≈ W(f₀)`, `X(z) ≈ W(F z)`) for two white noises
have the same law on `ℝ × C(U, ℝ)`. -/
theorem map_pair_eq_of_ae_eq (hW : IsWhiteNoise P W) (hW' : IsWhiteNoise P' W') {ρ : ℝ} (f₀ : WN d)
    (F : PBall d ρ → WN d) {B : Ω → ℝ} {X : Ω → C(PBall d ρ, ℝ)} {B' : Ω' → ℝ} {X' : Ω' → C(PBall d ρ, ℝ)}
    (hB : Measurable B) (hX : Measurable X) (hB' : Measurable B') (hX' : Measurable X')
    (hBW : B =ᵐ[P] W f₀) (hXW : ∀ z, (fun ω => X ω z) =ᵐ[P] W (F z))
    (hBW' : B' =ᵐ[P'] W' f₀) (hXW' : ∀ z, (fun ω => X' ω z) =ᵐ[P'] W' (F z)) :
    P.map (fun ω => (B ω, X ω)) = P'.map (fun ω => (B' ω, X' ω)) := by
  refine measure_ext_of_comap prod_measurableSpace_eq_comap ?_
  have hι : Measurable (Prod.map (id : ℝ → ℝ) fun f : C(PBall d ρ, ℝ) => (f : PBall d ρ → ℝ)) :=
    measurable_id.prodMap measurable_coe_continuousMap
  set G : Option (PBall d ρ) → WN d := fun i => Option.elim i f₀ F with hG
  set V : Option (PBall d ρ) → Ω → ℝ := fun i ω => Option.elim i (B ω) fun z => X ω z with hV
  set V' : Option (PBall d ρ) → Ω' → ℝ := fun i ω => Option.elim i (B' ω) fun z => X' ω z with hV'
  have hVm : ∀ i, Measurable (V i) := fun i => by
    cases i with
    | none => exact hB
    | some z => exact (ContinuousMap.measurable_eval z).comp hX
  have hV'm : ∀ i, Measurable (V' i) := fun i => by
    cases i with
    | none => exact hB'
    | some z => exact (ContinuousMap.measurable_eval z).comp hX'
  have hVW : ∀ i, V i =ᵐ[P] W (G i) := fun i => by
    cases i with
    | none => exact hBW
    | some z => exact hXW z
  have hV'W : ∀ i, V' i =ᵐ[P'] W' (G i) := fun i => by
    cases i with
    | none => exact hBW'
    | some z => exact hXW' z
  have h := hW.map_eq_of_ae_eq hW' G hVm hV'm hVW hV'W
  have e1 : (Prod.map (id : ℝ → ℝ) fun f : C(PBall d ρ, ℝ) => (f : PBall d ρ → ℝ)) ∘ (fun ω => (B ω, X ω)) =
      optProj ∘ fun ω i => V i ω := by
    funext ω; rfl
  have e2 : (Prod.map (id : ℝ → ℝ) fun f : C(PBall d ρ, ℝ) => (f : PBall d ρ → ℝ)) ∘ (fun ω => (B' ω, X' ω)) =
      optProj ∘ fun ω i => V' i ω := by
    funext ω; rfl
  rw [Measure.map_map hι (hB.prodMk hX), Measure.map_map hι (hB'.prodMk hX'), e1, e2,
    ← Measure.map_map measurable_optProj (measurable_pi_iff.2 hVm),
    ← Measure.map_map measurable_optProj (measurable_pi_iff.2 hV'm), h]

theorem map_refInf_eq [NeZero d] (hW : IsWhiteNoise P W) (hW' : IsWhiteNoise P' W') (ρ : ℝ) :
    P.map (refInf P W ρ) = P'.map (refInf P' W' ρ) :=
  map_eq_of_ae_eq_pball hW hW' _ (measurable_refInf ρ) (measurable_refInf ρ) (refCoarse_ae hW ρ one_pos)
    (refCoarse_ae hW' ρ one_pos)

theorem map_refPair_eq [NeZero d] (hW : IsWhiteNoise P W) (hW' : IsWhiteNoise P' W') (ρ : ℝ) {L : ℝ}
    (hL : 0 ≤ L) :
    P.map (fun ω => (refIncr W L ω, refWin P W ρ L ω)) = P'.map (fun ω => (refIncr W' L ω, refWin P' W' ρ L ω)) :=
  map_pair_eq_of_ae_eq hW hW' _ _ (measurable_refIncr hW L) (measurable_refWin ρ L) (measurable_refIncr hW' L)
    (measurable_refWin ρ L) EventuallyEq.rfl (refWin_ae hW ρ hL) EventuallyEq.rfl (refWin_ae hW' ρ hL)

theorem map_refWin_eq [NeZero d] (hW : IsWhiteNoise P W) (hW' : IsWhiteNoise P' W') (ρ : ℝ) {L : ℝ}
    (hL : 0 ≤ L) : P.map (refWin P W ρ L) = P'.map (refWin P' W' ρ L) :=
  map_eq_of_ae_eq_pball hW hW' _ (measurable_refWin ρ L) (measurable_refWin ρ L) (refWin_ae hW ρ hL)
    (refWin_ae hW' ρ hL)

end Laws

/-- The standard white noise (ConformalDimension's `stdWN` on `(ℕ → ℝ, stdP)`), used to name the laws. -/
abbrev stdP : Measure (ℕ → ℝ) := LQGDimension.ExistAsm.stdP

/-- **The law of `g_*`** (on `C(U, ℝ)`). -/
def profLaw (d : ℕ) [NeZero d] (ρ γ : ℝ) : Measure C(PBall d ρ, ℝ) :=
  stdP.map (gStar stdP (ConformalDimension.Field.stdWN d) ρ γ)

/-- **The law of `g^{[L]}_*`**. -/
def winLaw (d : ℕ) [NeZero d] (ρ γ L : ℝ) : Measure C(PBall d ρ, ℝ) :=
  stdP.map (gWin stdP (ConformalDimension.Field.stdWN d) ρ γ L)

/-- The law of the reference pair `(B⁰_L, Ỹ_L)`. -/
def refPairLaw (d : ℕ) [NeZero d] (ρ L : ℝ) : Measure (ℝ × C(PBall d ρ, ℝ)) :=
  stdP.map fun ω => (refIncr (ConformalDimension.Field.stdWN d) L ω,
    refWin stdP (ConformalDimension.Field.stdWN d) ρ L ω)

section LawsStd

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

instance isProbabilityMeasure_stdP : IsProbabilityMeasure stdP :=
  (ConformalDimension.Field.isWhiteNoise_stdWN (d := 1)).isProbabilityMeasure

instance [NeZero d] (ρ γ : ℝ) : IsProbabilityMeasure (profLaw d ρ γ) := by
  unfold profLaw
  infer_instance

instance [NeZero d] (ρ γ L : ℝ) : IsProbabilityMeasure (winLaw d ρ γ L) := by
  unfold winLaw
  infer_instance

instance [NeZero d] (ρ L : ℝ) : IsProbabilityMeasure (refPairLaw d ρ L) := by
  unfold refPairLaw
  infer_instance

/-- **The law of `g_*` does not depend on the white noise**: `P.map (gStar P W ρ γ) = profLaw d ρ γ`. -/
theorem map_gStar [NeZero d] (hW : IsWhiteNoise P W) (ρ γ : ℝ) : P.map (gStar P W ρ γ) = profLaw d ρ γ := by
  have hc : Measurable fun g : C(PBall d ρ, ℝ) => γ • meanStarC ρ + g :=
    (continuous_const.add continuous_id).measurable
  rw [profLaw, show gStar P W ρ γ = (fun g => γ • meanStarC ρ + g) ∘ refInf P W ρ from rfl,
    show gStar stdP (ConformalDimension.Field.stdWN d) ρ γ =
      (fun g => γ • meanStarC ρ + g) ∘ refInf stdP (ConformalDimension.Field.stdWN d) ρ from rfl,
    ← Measure.map_map hc (measurable_refInf ρ), ← Measure.map_map hc (measurable_refInf ρ),
    map_refInf_eq hW ConformalDimension.Field.isWhiteNoise_stdWN ρ]

/-- **The law of `g^{[L]}_*` does not depend on the white noise** (`L ≥ 0`). -/
theorem map_gWin [NeZero d] (hW : IsWhiteNoise P W) (ρ γ : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    P.map (gWin P W ρ γ L) = winLaw d ρ γ L := by
  have hc : Measurable fun g : C(PBall d ρ, ℝ) => γ • meanTC ρ L + g :=
    (continuous_const.add continuous_id).measurable
  rw [winLaw, show gWin P W ρ γ L = (fun g => γ • meanTC ρ L + g) ∘ refWin P W ρ L from rfl,
    show gWin stdP (ConformalDimension.Field.stdWN d) ρ γ L =
      (fun g => γ • meanTC ρ L + g) ∘ refWin stdP (ConformalDimension.Field.stdWN d) ρ L from rfl,
    ← Measure.map_map hc (measurable_refWin ρ L), ← Measure.map_map hc (measurable_refWin ρ L),
    map_refWin_eq hW ConformalDimension.Field.isWhiteNoise_stdWN ρ hL]

theorem map_refPair [NeZero d] (hW : IsWhiteNoise P W) (ρ : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    P.map (fun ω => (refIncr W L ω, refWin P W ρ L ω)) = refPairLaw d ρ L :=
  map_refPair_eq hW ConformalDimension.Field.isWhiteNoise_stdWN ρ hL

end LawsStd

/-! ## Exponential moments (G*1), (G*2) -/

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- The constant `L` of `‖wnsPt b z − wnsPt b w‖² ≤ L ‖z − w‖²/b²`. -/
def wnsL (d : ℕ) : ℝ := Classical.choose (HigherDimLQGMetric.exists_norm_wnsPt_sub_sq_le (d := d))

theorem wnsL_nonneg : 0 ≤ wnsL d := (Classical.choose_spec (HigherDimLQGMetric.exists_norm_wnsPt_sub_sq_le (d := d))).1

theorem norm_wnsPt_sub_sq_le {b : ℝ} (hb : 0 < b) (z w : Rd d) :
    ‖wnsPt b z - wnsPt b w‖ ^ 2 ≤ wnsL d * ‖z - w‖ ^ 2 / b ^ 2 :=
  (Classical.choose_spec (HigherDimLQGMetric.exists_norm_wnsPt_sub_sq_le (d := d))).2 b hb z w

/-- On a nonempty ball, the sup norm is attained. -/
theorem exists_norm_eq_abs {ρ : ℝ} (hρ : 0 ≤ ρ) (g : C(PBall d ρ, ℝ)) : ∃ z : PBall d ρ, ‖g‖ = |g z| := by
  have hne : (univ : Set (PBall d ρ)).Nonempty := ⟨⟨0, mem_closedBall_self hρ⟩, mem_univ _⟩
  obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMaxOn hne (continuous_abs.comp g.continuous).continuousOn
  refine ⟨z, le_antisymm ((ContinuousMap.norm_le _ (abs_nonneg _)).2 fun w => ?_) ?_⟩
  · rw [Real.norm_eq_abs]
    exact hz (mem_univ w)
  · rw [← Real.norm_eq_abs]
    exact ContinuousMap.norm_coe_le_norm g z

/-- `E e^{l ‖c_b − c_b(0)‖_U · b/ρ} ≤ gsupConst` (uniform in `b`). -/
theorem lintegral_exp_norm_refCoarse_le [NeZero d] (hW : IsWhiteNoise P W) {ρ : ℝ} (hρ : 0 < ρ) {b : ℝ}
    (hb : 0 < b) {l : ℝ} (hl : 0 ≤ l) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (l * (b * ‖refCoarse P W ρ b ω‖))) ∂P ≤
      ENNReal.ofReal (gsupConst d (wnsL d) (l * ρ)) := by
  have h := lintegral_iSup_exp_le hW (u := wnsPt b) (Y := coarsePt P W b) (continuous_coarsePt b)
    (measurable_coarsePt b) (coarsePt_ae hW hb) hb (norm_wnsPt_sub_sq_le hb)
    (div_pos hρ hb) (mul_nonneg hl hρ.le)
  refine le_trans (lintegral_mono fun ω => ?_) h
  obtain ⟨z, hz⟩ := exists_norm_eq_abs hρ.le (refCoarse P W ρ b ω)
  have hzb : (z : Rd d) ∈ closedBall (0 : Rd d) (ρ / b * b) := by
    rw [div_mul_cancel₀ _ hb.ne']
    exact z.2
  refine le_iSup₂_of_le (f := fun z (_ : z ∈ closedBall (0 : Rd d) (ρ / b * b)) =>
    ENNReal.ofReal (Real.exp (l * ρ * (|coarsePt P W b z ω - coarsePt P W b 0 ω| / (ρ / b)))))
    (z : Rd d) hzb (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_of_eq ?_)))
  rw [hz, refCoarse_apply]
  field_simp

/-- **(G*2)**: `E exp(l e^L ‖refPast L‖) ≤ gsupConst d (wnsL d) (l ρ)`, uniformly in `L`. -/
theorem lintegral_exp_norm_refPast_le [NeZero d] (hW : IsWhiteNoise P W) {ρ : ℝ} (hρ : 0 < ρ) {l : ℝ}
    (hl : 0 ≤ l) (L : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (l * (Real.exp L * ‖refPast P W ρ L ω‖))) ∂P ≤
      ENNReal.ofReal (gsupConst d (wnsL d) (l * ρ)) :=
  lintegral_exp_norm_refCoarse_le hW hρ (Real.exp_pos L) hl

/-- **(G*1)**: `E exp(l ‖Ỹ_∞‖) ≤ gsupConst d (wnsL d) (l ρ)`. -/
theorem lintegral_exp_norm_refInf_le [NeZero d] (hW : IsWhiteNoise P W) {ρ : ℝ} (hρ : 0 < ρ) {l : ℝ}
    (hl : 0 ≤ l) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (l * ‖refInf P W ρ ω‖)) ∂P ≤ ENNReal.ofReal (gsupConst d (wnsL d) (l * ρ)) := by
  have h := lintegral_exp_norm_refCoarse_le (P := P) (W := W) hW hρ one_pos hl
  simp only [one_mul] at h
  exact h

/-- `e^{a + b} ≤ e^{2a} + e^{2b}`. -/
theorem exp_add_le_exp_two_mul_add (a b : ℝ) : Real.exp (a + b) ≤ Real.exp (2 * a) + Real.exp (2 * b) := by
  rcases le_total a b with h | h
  · have : Real.exp (a + b) ≤ Real.exp (2 * b) := Real.exp_le_exp.2 (by linarith)
    linarith [Real.exp_pos (2 * a)]
  · have : Real.exp (a + b) ≤ Real.exp (2 * a) := Real.exp_le_exp.2 (by linarith)
    linarith [Real.exp_pos (2 * b)]

theorem norm_refWin_le (P : Measure Ω) (W : WN d → Ω → ℝ) (ρ : ℝ) {L : ℝ} (hL : 0 ≤ L) (ω : Ω) :
    ‖refWin P W ρ L ω‖ ≤ ‖refInf P W ρ ω‖ + Real.exp L * ‖refPast P W ρ L ω‖ := by
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖refPast P W ρ L ω‖ ≤ Real.exp L * ‖refPast P W ρ L ω‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp hL)
  linarith

/-- **(G*1) for the windows**: `E exp(l ‖Ỹ_L‖) ≤ 2 gsupConst d (wnsL d) (2 l ρ)`, uniformly in `L ≥ 0`. -/
theorem lintegral_exp_norm_refWin_le [NeZero d] (hW : IsWhiteNoise P W) {ρ : ℝ} (hρ : 0 < ρ) {l : ℝ}
    (hl : 0 ≤ l) {L : ℝ} (hL : 0 ≤ L) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (l * ‖refWin P W ρ L ω‖)) ∂P ≤
      ENNReal.ofReal (2 * gsupConst d (wnsL d) (2 * l * ρ)) := by
  have h1 := lintegral_exp_norm_refInf_le (P := P) (W := W) hW hρ (mul_nonneg two_pos.le hl)
  have h2 := lintegral_exp_norm_refPast_le (P := P) (W := W) hW hρ (mul_nonneg two_pos.le hl) L
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (l * ‖refWin P W ρ L ω‖)) ≤
      ENNReal.ofReal (Real.exp (2 * l * ‖refInf P W ρ ω‖)) +
        ENNReal.ofReal (Real.exp (2 * l * (Real.exp L * ‖refPast P W ρ L ω‖))) := by
    intro ω
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (norm_refWin_le P W ρ hL ω) hl)).trans ?_)
    have := exp_add_le_exp_two_mul_add (l * ‖refInf P W ρ ω‖) (l * (Real.exp L * ‖refPast P W ρ L ω‖))
    have e1 : 2 * l * ‖refInf P W ρ ω‖ = 2 * (l * ‖refInf P W ρ ω‖) := by ring
    have e2 : 2 * l * (Real.exp L * ‖refPast P W ρ L ω‖) = 2 * (l * (Real.exp L * ‖refPast P W ρ L ω‖)) := by
      ring
    rw [mul_add, e1, e2]
    exact this
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (l * ‖refWin P W ρ L ω‖)) ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp (2 * l * ‖refInf P W ρ ω‖)) +
          ENNReal.ofReal (Real.exp (2 * l * (Real.exp L * ‖refPast P W ρ L ω‖)))) ∂P := lintegral_mono hpt
    _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * l * ‖refInf P W ρ ω‖)) ∂P +
          ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * l * (Real.exp L * ‖refPast P W ρ L ω‖))) ∂P :=
        lintegral_add_left (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul (continuous_norm.measurable.comp (measurable_refInf ρ))))) _
    _ ≤ ENNReal.ofReal (gsupConst d (wnsL d) (2 * l * ρ)) + ENNReal.ofReal (gsupConst d (wnsL d) (2 * l * ρ)) :=
        add_le_add h1 h2
    _ = ENNReal.ofReal (2 * gsupConst d (wnsL d) (2 * l * ρ)) := by
        rw [← ENNReal.ofReal_add (gsupConst_nonneg _ _ _) (gsupConst_nonneg _ _ _)]
        congr 1
        ring

theorem norm_gStar_le (P : Measure Ω) (W : WN d → Ω → ℝ) (ρ γ : ℝ) (ω : Ω) :
    ‖gStar P W ρ γ ω‖ ≤ |γ| * (kkC d * ρ ^ 2 / 2) + ‖refInf P W ρ ω‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  gcongr
  exact norm_meanStarC_le ρ

theorem norm_gWin_le (P : Measure Ω) (W : WN d → Ω → ℝ) (ρ γ : ℝ) {L : ℝ} (hL : 0 ≤ L) (ω : Ω) : ‖gWin P W ρ γ L ω‖ ≤ |γ| * (kkC d * ρ ^ 2 / 2) + ‖refWin P W ρ L ω‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  gcongr
  exact norm_meanTC_le hL

/-- **(G*2), the past**: `‖g_* − g^{[L]}_*‖ ≤ e^{-L} (|γ| C ρ²/2 + e^L ‖refPast L‖)`. -/
theorem norm_gStar_sub_gWin_le (P : Measure Ω) (W : WN d → Ω → ℝ) (ρ γ : ℝ) {L : ℝ} (hL : 0 ≤ L) (ω : Ω) :
    ‖gStar P W ρ γ ω - gWin P W ρ γ L ω‖ ≤
      Real.exp (-L) * (|γ| * (kkC d * ρ ^ 2 / 2) + Real.exp L * ‖refPast P W ρ L ω‖) := by
  rw [gStar_sub_gWin]
  have h1 : ‖(meanStarC ρ - meanTC ρ L : C(PBall d ρ, ℝ))‖ ≤ Real.exp (-L) * (kkC d * ρ ^ 2 / 2) := by
    refine (norm_meanStarC_sub_meanTC_le hL).trans ?_
    have h2 : Real.exp (-2 * L) ≤ Real.exp (-L) := Real.exp_le_exp.2 (by linarith)
    have h0 : 0 ≤ kkC d * ρ ^ 2 := mul_nonneg kkC_nonneg (sq_nonneg _)
    calc kkC d * ρ ^ 2 * Real.exp (-2 * L) / 2 ≤ kkC d * ρ ^ 2 * Real.exp (-L) / 2 := by gcongr
      _ = Real.exp (-L) * (kkC d * ρ ^ 2 / 2) := by ring
  have e : Real.exp (-L) * (Real.exp L * ‖refPast P W ρ L ω‖) = ‖refPast P W ρ L ω‖ := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  calc ‖γ • (meanStarC ρ - meanTC ρ L) + refPast P W ρ L ω‖
      ≤ ‖γ • (meanStarC ρ - meanTC ρ L)‖ + ‖refPast P W ρ L ω‖ := norm_add_le _ _
    _ = |γ| * ‖(meanStarC ρ - meanTC ρ L : C(PBall d ρ, ℝ))‖ + ‖refPast P W ρ L ω‖ := by
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |γ| * (Real.exp (-L) * (kkC d * ρ ^ 2 / 2)) + ‖refPast P W ρ L ω‖ := by gcongr
    _ = Real.exp (-L) * (|γ| * (kkC d * ρ ^ 2 / 2) + Real.exp L * ‖refPast P W ρ L ω‖) := by
        rw [mul_add, e]
        ring

/-- **(G*1)**: `E exp(l ‖g_*‖) < ∞` (explicit bound). -/
theorem lintegral_exp_norm_gStar_le [NeZero d] (hW : IsWhiteNoise P W) {ρ : ℝ} (hρ : 0 < ρ) (γ : ℝ) {l : ℝ}
    (hl : 0 ≤ l) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (l * ‖gStar P W ρ γ ω‖)) ∂P ≤
      ENNReal.ofReal (Real.exp (l * (|γ| * (kkC d * ρ ^ 2 / 2))) * gsupConst d (wnsL d) (l * ρ)) := by
  have h := lintegral_exp_norm_refInf_le (P := P) (W := W) hW hρ hl
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (l * ‖gStar P W ρ γ ω‖)) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (l * (|γ| * (kkC d * ρ ^ 2 / 2)))) *
          ENNReal.ofReal (Real.exp (l * ‖refInf P W ρ ω‖)) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← mul_add]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
          (norm_gStar_le P W ρ γ ω) hl))
    _ = ENNReal.ofReal (Real.exp (l * (|γ| * (kkC d * ρ ^ 2 / 2)))) *
          ∫⁻ ω, ENNReal.ofReal (Real.exp (l * ‖refInf P W ρ ω‖)) ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (l * (|γ| * (kkC d * ρ ^ 2 / 2)))) *
          ENNReal.ofReal (gsupConst d (wnsL d) (l * ρ)) := by gcongr
    _ = _ := (ENNReal.ofReal_mul (Real.exp_pos _).le).symm

/-- **(G*1) for `g^{[L]}_*`**, uniformly in `L ≥ 0`. -/
theorem lintegral_exp_norm_gWin_le [NeZero d] (hW : IsWhiteNoise P W) {ρ : ℝ} (hρ : 0 < ρ) (γ : ℝ) {l : ℝ}
    (hl : 0 ≤ l) {L : ℝ} (hL : 0 ≤ L) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (l * ‖gWin P W ρ γ L ω‖)) ∂P ≤
      ENNReal.ofReal (Real.exp (l * (|γ| * (kkC d * ρ ^ 2 / 2))) * (2 * gsupConst d (wnsL d) (2 * l * ρ))) := by
  have h := lintegral_exp_norm_refWin_le (P := P) (W := W) hW hρ hl hL
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (l * ‖gWin P W ρ γ L ω‖)) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (l * (|γ| * (kkC d * ρ ^ 2 / 2)))) *
          ENNReal.ofReal (Real.exp (l * ‖refWin P W ρ L ω‖)) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← mul_add]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
          (norm_gWin_le P W ρ γ hL ω) hl))
    _ = ENNReal.ofReal (Real.exp (l * (|γ| * (kkC d * ρ ^ 2 / 2)))) *
          ∫⁻ ω, ENNReal.ofReal (Real.exp (l * ‖refWin P W ρ L ω‖)) ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (l * (|γ| * (kkC d * ρ ^ 2 / 2)))) *
          ENNReal.ofReal (2 * gsupConst d (wnsL d) (2 * l * ρ)) := by gcongr
    _ = _ := (ENNReal.ofReal_mul (Real.exp_pos _).le).symm

/-- **(G*2), the remote past** (`B-PROFILE`): `E ‖g_* − g^{[L]}_*‖ ≤ e^{−L} (|γ| C ρ²/2 + gsupConst d (wnsL d) ρ)`. -/
theorem lintegral_norm_gStar_sub_gWin_le [NeZero d] (hW : IsWhiteNoise P W) {ρ : ℝ} (hρ : 0 < ρ) (γ : ℝ) {L : ℝ}
    (hL : 0 ≤ L) :
    ∫⁻ ω, ENNReal.ofReal ‖gStar P W ρ γ ω - gWin P W ρ γ L ω‖ ∂P ≤
      ENNReal.ofReal (Real.exp (-L) * (|γ| * (kkC d * ρ ^ 2 / 2) + gsupConst d (wnsL d) ρ)) := by
  have hP := hW.isProbabilityMeasure
  have h1 := lintegral_exp_norm_refPast_le (P := P) (W := W) hW hρ zero_le_one L
  simp only [one_mul] at h1
  have ha : 0 ≤ |γ| * (kkC d * ρ ^ 2 / 2) := by have := kkC_nonneg (d := d); positivity
  have hpt : ∀ ω, ENNReal.ofReal ‖gStar P W ρ γ ω - gWin P W ρ γ L ω‖ ≤
      ENNReal.ofReal (Real.exp (-L)) * (ENNReal.ofReal (|γ| * (kkC d * ρ ^ 2 / 2)) +
        ENNReal.ofReal (Real.exp (Real.exp L * ‖refPast P W ρ L ω‖))) := by
    intro ω
    rw [← ENNReal.ofReal_add ha (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ((norm_gStar_sub_gWin_le P W ρ γ hL ω).trans ?_)
    gcongr
    have := Real.add_one_le_exp (Real.exp L * ‖refPast P W ρ L ω‖)
    linarith
  calc ∫⁻ ω, ENNReal.ofReal ‖gStar P W ρ γ ω - gWin P W ρ γ L ω‖ ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (-L)) * (ENNReal.ofReal (|γ| * (kkC d * ρ ^ 2 / 2)) +
        ENNReal.ofReal (Real.exp (Real.exp L * ‖refPast P W ρ L ω‖))) ∂P := lintegral_mono hpt
    _ = ENNReal.ofReal (Real.exp (-L)) * (ENNReal.ofReal (|γ| * (kkC d * ρ ^ 2 / 2)) +
        ∫⁻ ω, ENNReal.ofReal (Real.exp (Real.exp L * ‖refPast P W ρ L ω‖)) ∂P) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
          lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (Real.exp (-L)) * (ENNReal.ofReal (|γ| * (kkC d * ρ ^ 2 / 2)) +
        ENNReal.ofReal (gsupConst d (wnsL d) ρ)) := by gcongr
    _ = ENNReal.ofReal (Real.exp (-L) * (|γ| * (kkC d * ρ ^ 2 / 2) + gsupConst d (wnsL d) ρ)) := by
        rw [← ENNReal.ofReal_add ha (gsupConst_nonneg _ _ _), ← ENNReal.ofReal_mul (Real.exp_pos _).le]

end Moments

/-! ## Independence of the past (G*2) -/

section Indep

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- Independence of `C(U, ℝ)`-valued maps follows from independence of their coordinate families. -/
theorem indepFun_of_coe {ρ : ℝ} {X Y : Ω → C(PBall d ρ, ℝ)}
    (h : IndepFun (fun ω z => X ω z) (fun ω z => Y ω z) P) : IndepFun X Y P := by
  rw [IndepFun_iff_Indep] at h ⊢
  have e : ∀ Z : Ω → C(PBall d ρ, ℝ), MeasurableSpace.comap Z (inferInstance : MeasurableSpace C(PBall d ρ, ℝ)) =
      MeasurableSpace.comap (fun ω z => Z ω z) MeasurableSpace.pi := fun Z => by
    rw [measurableSpace_continuousMap_eq_comap, MeasurableSpace.comap_comp]
    rfl
  rw [e X, e Y]
  exact h

/-- **The bands `[e^L, e^N)` and `[e^N, ∞)` are independent**: `refPast L − refPast N ⊥ refPast N` (`0 ≤ L ≤ N`). -/
theorem indepFun_refPast_sub_refPast [NeZero d] (hW : IsWhiteNoise P W) (ρ : ℝ) {L N : ℝ} (hLN : L ≤ N) :
    IndepFun (fun ω => refPast P W ρ L ω - refPast P W ρ N ω) (refPast P W ρ N) P := by
  refine indepFun_of_coe ?_
  have hLN' : Real.exp L ≤ Real.exp N := Real.exp_le_exp.2 hLN
  refine hW.indepFun_of_ae_eq
    (fun z : PBall d ρ => bandVec (kappa0 d) (Real.exp L) (Real.exp N) (z : Rd d) -
      bandVec (kappa0 d) (Real.exp L) (Real.exp N) 0)
    (fun z : PBall d ρ => wnsPt (Real.exp N) (z : Rd d) - wnsPt (Real.exp N) 0) (fun z w => ?_)
    (fun z => ?_) (fun z => refCoarse_ae hW ρ (Real.exp_pos N) z)
  · rw [inner_sub_left, inner_bandVec_wnsPt_sub_eq_zero (Real.exp_pos L),
      inner_bandVec_wnsPt_sub_eq_zero (Real.exp_pos L), sub_zero]
  · filter_upwards [refCoarse_ae hW ρ (Real.exp_pos L) z, refCoarse_ae hW ρ (Real.exp_pos N) z,
      hW.sub_ae (wnsPt (Real.exp L) (z : Rd d) - wnsPt (Real.exp L) 0)
        (wnsPt (Real.exp N) (z : Rd d) - wnsPt (Real.exp N) 0)] with ω h1 h2 h3
    have e : bandVec (kappa0 d) (Real.exp L) (Real.exp N) (z : Rd d) -
        bandVec (kappa0 d) (Real.exp L) (Real.exp N) 0 =
        (wnsPt (Real.exp L) (z : Rd d) - wnsPt (Real.exp L) 0) -
          (wnsPt (Real.exp N) (z : Rd d) - wnsPt (Real.exp N) 0) := by
      rw [← wnsPt_sub_wnsPt_eq (Real.exp_pos L) hLN', ← wnsPt_sub_wnsPt_eq (Real.exp_pos L) hLN']
      abel
    simp only [ContinuousMap.sub_apply]
    rw [e, h3]
    simp only [refPast]
    rw [h1, h2]

/-- **(G*2): the past is independent of the window**: `Ỹ_L ⊥ refPast L` (`L ≥ 0`). -/
theorem indepFun_refWin_refPast [NeZero d] (hW : IsWhiteNoise P W) (ρ : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    IndepFun (refWin P W ρ L) (refPast P W ρ L) P := by
  have h := indepFun_refPast_sub_refPast (P := P) hW ρ hL
  have e : (fun ω => refPast P W ρ 0 ω - refPast P W ρ L ω) = refWin P W ρ L := by
    funext ω
    rw [refPast_zero, refWin]
  rwa [e] at h

/-- **(G*2)**: `g^{[L]}_*` is independent of the past `g_* − g^{[L]}_*` (`L ≥ 0`): `law(g_*) = law(g^{[L]}_*) ∗ law(past)`. -/
theorem indepFun_gWin_past [NeZero d] (hW : IsWhiteNoise P W) (ρ γ : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    IndepFun (gWin P W ρ γ L) (fun ω => gStar P W ρ γ ω - gWin P W ρ γ L ω) P := by
  have h := indepFun_refWin_refPast (P := P) hW ρ hL
  have e : (fun ω => gStar P W ρ γ ω - gWin P W ρ γ L ω) =
      (fun g => γ • (meanStarC ρ - meanTC ρ L) + g) ∘ refPast P W ρ L := by
    funext ω
    rw [Function.comp_apply, gStar_sub_gWin]
  rw [e, show gWin P W ρ γ L = (fun g => γ • meanTC ρ L + g) ∘ refWin P W ρ L from rfl]
  exact h.comp (continuous_const.add continuous_id).measurable (continuous_const.add continuous_id).measurable

end Indep

end MinkowskiContent.Profile
