import LBMHigherDim.GMC.Path.Rooted
import LBMHigherDim.GMC.Path.Scheffe
import LBMHigherDim.PCAF.ClockMeasure
import GMCTilings.Rerooting.PathCampbell
import GMCTilings.Clock.RevuzApprox

/-!
# The rooted measure along a fixed path, at a fixed mollification (blueprint L1, proof of Props L1.13, L1.14)

For a fixed path `b`, `ε > 0` and the approximating clock `A^ε_g(t) = ∫_0^t (µ_g * ρ_ε)(b_s) ds` of `µ_g = Ψ_α(g)`
(GMCTilings' `clockApprox`, whose dyadic limit is the LBM clock `pcafClock`):
**`lintegral_mul_clockApprox`**: `E[G(g) ∫ c dA^ε_g] = ∫_{t>0} c(t) ∫ ρ_ε(b_t − y) Ψ_G(y) dy dt`, with
`Ψ_G(y) = w_α(y) E G(g + αK(y,·))` (`rootDens`), for every Borel `G, c ≥ 0`: the rooted measure
(`lintegral_canonGMC_rooted`) integrated against the mollifier along the path.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The density of the rooted measure: `Ψ_G(y) = w_α(y) E G(g + αK(y,·))`. -/
noncomputable def rootDens (α : ℝ) (G : DistRd d → ℝ≥0∞) (y : Rd d) : ℝ≥0∞ :=
  ENNReal.ofReal (gmcWeight d α y) * ∫⁻ g, G (g + GMCTilings.Normalizer.insF α y) ∂(normLGFLaw d)

theorem measurable_rootDens (hd : 2 ≤ d) (α : ℝ) {G : DistRd d → ℝ≥0∞} (hG : Measurable G) :
    Measurable (rootDens α G) := by
  have := (normLGFLaw_spec d hd).1
  have hsh : Measurable fun q : Rd d × DistRd d => G (q.2 + GMCTilings.Normalizer.insF α q.1) :=
    hG.comp (GMCTilings.Normalizer.measurable_add_insF hd α measurable_snd measurable_fst)
  exact (measurable_gmcWeight d α).ennreal_ofReal.mul hsh.lintegral_prod_right'

variable {α : ℝ}

/-- `(g, t) ↦ ∫ H(g, t, y) Ψ_α(g)(dy)` is measurable for a measurable `H`. -/
theorem measurable_lintegral_canonGMC_param (hd : 2 ≤ d) (α : ℝ) {T : Type*} [MeasurableSpace T]
    {H : (DistRd d × T) × Rd d → ℝ≥0∞} (hH : Measurable H) :
    Measurable fun p : DistRd d × T => ∫⁻ y, H (p, y) ∂(canonGMC α p.1) := by
  have hk := hH.lintegral_kernel_prod_right' (κ := (canonKer (d := d) α).prodMkRight T)
  simpa only [Kernel.prodMkRight_apply, canonKer_apply hd] using hk

/-- The mollifier along the path, `(y, t) ↦ ρ_ε(b_t − y)`. -/
noncomputable def pathMoll (ε : ℝ) (b : BrownianPath d) (y : Rd d) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (GMCTilings.mollTest ε y (b t.toNNReal))

theorem continuous_pathMoll {ε : ℝ} (hε : 0 < ε) (b : BrownianPath d) :
    Continuous fun q : Rd d × ℝ => GMCTilings.mollTest ε q.1 (b q.2.toNNReal) := by
  have e : (fun q : Rd d × ℝ => GMCTilings.mollTest ε q.1 (b q.2.toNNReal)) =
      fun q => (ε ^ d)⁻¹ * GMCTilings.rhoM d (ε⁻¹ • (b q.2.toNNReal - q.1)) :=
    funext fun q => GMCTilings.mollTest_apply_eq hε _ _
  rw [e]
  have h : Continuous fun q : Rd d × ℝ => b q.2.toNNReal := b.continuous.comp (continuous_real_toNNReal.comp continuous_snd)
  exact continuous_const.mul (GMCTilings.continuous_rhoM.comp ((h.sub continuous_fst).const_smul ε⁻¹))

theorem measurable_pathMoll {ε : ℝ} (hε : 0 < ε) (b : BrownianPath d) :
    Measurable fun q : Rd d × ℝ => pathMoll ε b q.1 q.2 :=
  (continuous_pathMoll hε b).measurable.ennreal_ofReal

theorem measurable_pathMoll_left {ε : ℝ} (hε : 0 < ε) (b : BrownianPath d) (t : ℝ) :
    Measurable fun y : Rd d => pathMoll ε b y t :=
  ((continuous_pathMoll hε b).comp (continuous_id.prodMk continuous_const)).measurable.ennreal_ofReal

/-- The approximating clock as a double integral: `∫ c dA^ε = ∫_{t>0} ∫ ρ_ε(b_t − y) c(t) µ(dy) dt`. -/
theorem lintegral_clockMeasure_clockApprox_eq (μ : Measure (Rd d)) [IsLocallyFiniteMeasure μ] {ε : ℝ} (hε : 0 < ε)
    (b : BrownianPath d) {c : ℝ → ℝ≥0∞} (hc : Measurable c) :
    ∫⁻ t, c t ∂clockMeasure (fun u => ENNReal.ofReal (GMCTilings.clockApprox μ ε b u)) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y, pathMoll ε b y t * c t ∂μ := by
  rw [PCAF.lintegral_clockMeasure_clockApprox hε b hc]
  refine lintegral_congr fun t => ?_
  rw [GMCTilings.ofReal_mollDens _ hε]
  exact (lintegral_mul_const _ (measurable_pathMoll_left hε b t)).symm

/-- The rooted measure at a fixed time `t` of the mollified path clock. -/
theorem lintegral_canonGMC_pathMoll (hd : 2 ≤ d) (hin : CanonIsGMCOfInput.{0} d α) (hfm : CanonFirstMoment d α)
    {ε : ℝ} (hε : 0 < ε) (b : BrownianPath d) {G : DistRd d → ℝ≥0∞} (hG : Measurable G) {c : ℝ → ℝ≥0∞} (t : ℝ) :
    ∫⁻ g, ∫⁻ y, G g * (pathMoll ε b y t * c t) ∂(canonGMC α g) ∂(normLGFLaw d) =
      c t * ∫⁻ y, pathMoll ε b y t * rootDens α G y := by
  have hm := measurable_pathMoll_left hε b t
  have hF : Measurable fun q : DistRd d × Rd d => G q.1 * (pathMoll ε b q.2 t * c t) :=
    (hG.comp measurable_fst).mul ((hm.comp measurable_snd).mul_const _)
  have hR : Measurable fun y => pathMoll ε b y t * rootDens α G y := hm.mul (measurable_rootDens hd α hG)
  rw [lintegral_canonGMC_rooted hd hin hfm hF, ← lintegral_const_mul _ hR]
  refine lintegral_congr fun y => ?_
  have hGy : Measurable fun g : DistRd d => G (g + GMCTilings.Normalizer.insF α y) :=
    hG.comp (GMCTilings.Normalizer.measurable_add_insF hd α measurable_id measurable_const)
  simp only
  rw [lintegral_mul_const _ hGy, rootDens]
  ring

/-- **The rooted measure along the path at level `ε`.** -/
theorem lintegral_mul_clockApprox (hd : 2 ≤ d) (hin : CanonIsGMCOfInput.{0} d α) (hfm : CanonFirstMoment d α)
    (b : BrownianPath d) {ε : ℝ} (hε : 0 < ε) {G : DistRd d → ℝ≥0∞} (hG : Measurable G) {c : ℝ → ℝ≥0∞}
    (hc : Measurable c) :
    ∫⁻ g, G g * ∫⁻ t, c t ∂clockMeasure (fun u => ENNReal.ofReal (GMCTilings.clockApprox (canonGMC α g) ε b u))
        ∂(normLGFLaw d) =
      ∫⁻ t in Ioi (0 : ℝ), c t * ∫⁻ y, pathMoll ε b y t * rootDens α G y := by
  have := (normLGFLaw_spec d hd).1
  have hm := measurable_pathMoll hε b
  have hmc : Measurable fun q : Rd d × ℝ => pathMoll ε b q.1 q.2 * c q.2 := hm.mul (hc.comp measurable_snd)
  have h1 : ∀ g, G g * ∫⁻ t, c t ∂clockMeasure
      (fun u => ENNReal.ofReal (GMCTilings.clockApprox (canonGMC α g) ε b u)) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y, G g * (pathMoll ε b y t * c t) ∂(canonGMC α g) := by
    intro g
    have := isLocallyFiniteMeasure_canonGMC hd α g
    have hin1 : Measurable fun t : ℝ => ∫⁻ y, pathMoll ε b y t * c t ∂(canonGMC α g) :=
      (hmc.comp measurable_swap).lintegral_prod_right'
    rw [lintegral_clockMeasure_clockApprox_eq _ hε b hc, ← lintegral_const_mul _ hin1]
    refine lintegral_congr fun t => ?_
    have hin2 : Measurable fun y : Rd d => pathMoll ε b y t * c t :=
      (measurable_pathMoll_left hε b t).mul_const _
    exact (lintegral_const_mul _ hin2).symm
  have hK : Measurable fun p : DistRd d × ℝ => ∫⁻ y, G p.1 * (pathMoll ε b y p.2 * c p.2) ∂(canonGMC α p.1) :=
    measurable_lintegral_canonGMC_param hd α ((hG.comp (measurable_fst.comp measurable_fst)).mul
      (hmc.comp ((measurable_snd.prodMk (measurable_snd.comp measurable_fst)))))
  calc ∫⁻ g, G g * ∫⁻ t, c t ∂clockMeasure
        (fun u => ENNReal.ofReal (GMCTilings.clockApprox (canonGMC α g) ε b u)) ∂(normLGFLaw d)
      = ∫⁻ g, (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y, G g * (pathMoll ε b y t * c t) ∂(canonGMC α g)) ∂(normLGFLaw d) :=
        lintegral_congr h1
    _ = ∫⁻ t in Ioi (0 : ℝ), (∫⁻ g, ∫⁻ y, G g * (pathMoll ε b y t * c t) ∂(canonGMC α g) ∂(normLGFLaw d)) :=
        lintegral_lintegral_swap hK.aemeasurable
    _ = _ := lintegral_congr fun t => lintegral_canonGMC_pathMoll hd hin hfm hε b hG t

end LBMHigherDim
