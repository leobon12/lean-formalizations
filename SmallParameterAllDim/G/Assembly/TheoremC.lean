import SmallParameterAllDim.G.Remainder.GoodEvent
import SmallParameterAllDim.G.Assembly.GeodesicAeUnique
import SmallParameterAllDim.G.Assembly.Scalar
import SmallParameterAllDim.Frozen.G.Defs.RescaledPath
import SmallParameterAllDim.Frozen.G.Defs.LongDev
import SmallParameterAllDim.Frozen.G.Defs.IsSubseqLawLimit
import SmallParameterAllDim.Frozen.G.Defs.MaxDev
import HigherDimLQGContinuity.Concentration.Shift
import HigherDimLQGContinuity.Endpoint.Events
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# G: the Theorem-C family of frozen targets (packet PG-A4 of `planning/PLAN-G.md`)

G = `source/transverse-geodesics-every-dimension-2026-10-26.pdf`: Theorem C (p. 4, txt l. 188–205), tightness and (1.13)
(proof §8.2, pp. 25–26, l. 1439–1448), the endpoint / first-coordinate / upper-tail clauses of every subsequential path
limit (proof p. 31, l. 1657–1672).

One theorem per frozen anchor, each with the anchor's statement word for word (same `open`s; text from `∀ (d : ℕ)` to
`:=`), preceded by hypotheses for the inputs still open:

| here (`SmallParameterAllDim.G.Assembly.`) | frozen anchor (`SmallParameterAllDim.STG.`) | open input (hypothesis) | route |
|---|---|---|---|
| `longitudinal_vanishing` | `longitudinal_vanishing` | **none** | PG-L42 `euclid_good_event` (K = 1) + PG-AG (8.2) `ApproxGeodRd.abs_inner_sub_le` |
| `path_tightness` | `path_tightness` | `hPT : ∀ d, 2 ≤ d → PathTightStmt d` (G2-P8e's continuum tightness) | AEMeasurable from PG-A2; sequence tightness from the continuum form + tightness of single laws (Polish space) |
| `path_limit_laws_upper` | `path_limit_laws_upper` | `hUT : ∀ d, 2 ≤ d → UpperTailStmt d` (= T-UTu, PG-A3 / G2-P7h) | Portmanteau (G2-P10a) + (1.13) above + `‖X‖ ≤ longDev + M/ξ^{2/3}` |

`PathTightStmt d` (defined below) is the planned output of G2-P8e (PLAN-G §3 Layer E: "(8.3), continuum tightness"; shape
of `blueprint/G2.md` §8.2 (c)–(d), copied from `SmallGammaGeodesics.functional_tightness`): for every ε > 0 there is a
compact `K ⊆ C([0,1], ℝ^d)` with `P[X_ξ ∉ K] ≤ ε` for all small ξ > 0.
`UpperTailStmt d` is, for each `d`, the body of the frozen anchor `SmallParameterAllDim.STG.upper_tail_limsup` (T-UTu), so
`STG.upper_tail_limsup` (once sealed) or PG-A3's provider discharges `hUT` with no glue.

(1.13) needs neither G2-P8e nor anything else still open: on PG-L42's good event `{Δ ≤ C ξ log(e/ξ)}` (probability
`≥ 1 − C ξ`), PG-AG's (8.2) gives `|⟪η t, e₁⟫ − t| ≤ 2Δ`, hence `longDev ≤ 2 C ξ^{1/3} log(e/ξ) → 0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace SmallParameterAllDim.G.Assembly

open HigherDimLFPP (Rd e₁)
open HigherDimLQGMetric
open SmallParameterAllDim.STG (rescaledPath longDev maxDev IsSubseqLawLimit)
open HigherDimLQGContinuity (supDistLU rho euclidDistC)

/-! ## The named open inputs -/

/-- **G2-P8e's planned continuum tightness** (G §8.2, (8.3) + Arzelà–Ascoli; `blueprint/G2.md` §8.2 (c)–(d)): for every
strong family `D` on `(0, ξ₀)`, every probability space carrying the pinned field and every a.s. constant-speed geodesic
family `η`, for every `ε > 0` there is a compact set `K` of paths with `P[X_ξ ∉ K] ≤ ε` for all small `ξ > 0`
(`X_ξ = rescaledPath d (ξ^{2/3}) (η ξ)`). Shape of `SmallGammaGeodesics.functional_tightness`, second conjunct. -/
def PathTightStmt (d : ℕ) : Prop :=
  ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
    (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
    IsNormalizedLGF h P →
  ∀ η : ℝ → Ω → C(unitInterval, Rd d),
    (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
  ∀ ε : ℝ, 0 < ε → ∃ K : Set C(unitInterval, Rd d), IsCompact K ∧ ∀ᶠ ξ in 𝓝[>] (0 : ℝ),
    P {ω | rescaledPath d (ξ ^ (2 / 3 : ℝ)) (η ξ ω) ∉ K} ≤ ENNReal.ofReal ε

/-- **T-UTu for one `d`** (G (7.11) = (1.9) upper bound): the body of the frozen anchor
`SmallParameterAllDim.STG.upper_tail_limsup` after `∀ (d : ℕ), 2 ≤ d →`, word for word. Provider: PG-A3 (from G2-P7h). -/
def UpperTailStmt (d : ℕ) : Prop :=
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ A : ℝ, 1 ≤ A →
      limsup (fun ξ : ℝ => P {ω | A * ξ ^ (2 / 3 : ℝ) < maxDev d (η ξ ω)}) (𝓝[>] (0 : ℝ)) ≤
        ENNReal.ofReal (C * Real.exp (-c * A ^ 3))

namespace TheoremC

variable {d : ℕ}

/-! ## Deterministic facts about `rescaledPath`, `longDev`, `maxDev` -/

theorem inner_e₁_self (hd : 1 ≤ d) : inner ℝ (e₁ d) (e₁ d) = 1 := by
  rw [real_inner_self_eq_norm_sq, SmallParameterAllDim.G.norm_e₁_eq hd]; norm_num

theorem rescaledPath_apply (s : ℝ) (η : C(unitInterval, Rd d)) (t : unitInterval) :
    rescaledPath d s η t = s⁻¹ • (η t - (t : ℝ) • e₁ d) := rfl

theorem inner_rescaledPath (hd : 1 ≤ d) (s : ℝ) (η : C(unitInterval, Rd d)) (t : unitInterval) :
    inner ℝ (rescaledPath d s η t) (e₁ d) = s⁻¹ * (inner ℝ (η t) (e₁ d) - t) := by
  rw [rescaledPath_apply, real_inner_smul_left, inner_sub_left, real_inner_smul_left, inner_e₁_self hd, mul_one]

/-- The straight path `t ↦ t e₁`, as a continuous path. -/
def linePath (d : ℕ) : C(unitInterval, Rd d) := ⟨fun t => (t : ℝ) • e₁ d, by fun_prop⟩

theorem rescaledPath_eq (s : ℝ) (η : C(unitInterval, Rd d)) :
    rescaledPath d s η = s⁻¹ • (η - linePath d) := ContinuousMap.ext fun _ => rfl

theorem continuous_rescaledPath (s : ℝ) : Continuous (rescaledPath d s) := by
  have : rescaledPath d s = fun η => s⁻¹ • (η - linePath d) := funext (rescaledPath_eq s)
  rw [this]
  exact (continuous_id.sub continuous_const).const_smul s⁻¹

theorem abs_inner_le_norm (hd : 1 ≤ d) (x : C(unitInterval, Rd d)) (t : unitInterval) :
    |inner ℝ (x t) (e₁ d)| ≤ ‖x‖ := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [SmallParameterAllDim.G.norm_e₁_eq hd, mul_one]
  exact ContinuousMap.norm_coe_le_norm x t

theorem abs_inner_le_longDev (hd : 1 ≤ d) (s : ℝ) (η : C(unitInterval, Rd d)) (t : unitInterval) :
    |inner ℝ (rescaledPath d s η t) (e₁ d)| ≤ longDev d s η := by
  refine le_ciSup (f := fun t => |inner ℝ (rescaledPath d s η t) (e₁ d)|) ⟨‖rescaledPath d s η‖, ?_⟩ t
  rintro _ ⟨u, rfl⟩
  exact abs_inner_le_norm hd _ u

theorem longDev_nonneg (s : ℝ) (η : C(unitInterval, Rd d)) : 0 ≤ longDev d s η :=
  Real.iSup_nonneg fun _ => abs_nonneg _

/-- On PG-AG's standing hypotheses, `longDev ≤ s⁻¹ · 2Δ` (G (8.2)). -/
theorem longDev_le_of_approx (hd : 1 ≤ d) {D : Rd d × Rd d → ℝ} {η : C(unitInterval, Rd d)} {Δ s : ℝ}
    (h : SmallParameterAllDim.G.ApproxGeodRd d D η Δ) (hs : 0 < s) :
    longDev d s η ≤ s⁻¹ * (2 * Δ) := by
  refine ciSup_le fun t => ?_
  rw [inner_rescaledPath hd, abs_mul, abs_inv, abs_of_pos hs]
  exact mul_le_mul_of_nonneg_left (h.abs_inner_sub_le hd t) (inv_nonneg.2 hs.le)

/-- The distance to `[0, e₁]` dominates the transverse part. -/
theorem norm_transv_le_infDist (hd : 1 ≤ d) (z : Rd d) :
    ‖HigherDimLFPP.Lower.transv z‖ ≤ Metric.infDist z (segment ℝ (0 : Rd d) (e₁ d)) := by
  refine (Metric.le_infDist ⟨0, left_mem_segment ℝ _ _⟩).2 fun w hw => ?_
  rw [segment_eq_image] at hw
  obtain ⟨b, -, rfl⟩ := hw
  simp only [smul_zero, zero_add]
  rw [dist_eq_norm]
  have : HigherDimLFPP.Lower.transv (z - b • e₁ d) = HigherDimLFPP.Lower.transv z := by
    rw [HigherDimLFPP.Lower.transv_sub, HigherDimLFPP.Lower.transv_smul_e₁ hd, sub_zero]
  calc ‖HigherDimLFPP.Lower.transv z‖ = ‖HigherDimLFPP.Lower.transv (z - b • e₁ d)‖ := by rw [this]
    _ ≤ ‖z - b • e₁ d‖ := HigherDimLFPP.Lower.norm_transv_le hd _

theorem infDist_le_maxDev (η : C(unitInterval, Rd d)) (t : unitInterval) :
    Metric.infDist (η t) (segment ℝ (0 : Rd d) (e₁ d)) ≤ maxDev d η := by
  refine le_ciSup (f := fun t => Metric.infDist (η t) (segment ℝ (0 : Rd d) (e₁ d))) ⟨‖η‖, ?_⟩ t
  rintro _ ⟨u, rfl⟩
  exact (Metric.infDist_le_dist_of_mem (left_mem_segment ℝ _ _)).trans
    (by rw [dist_zero_right]; exact ContinuousMap.norm_coe_le_norm η u)

/-- `‖X‖_∞ ≤ longDev + M/s` (G p. 31, F10.5: the sup norm of the rescaled path versus the deviation). -/
theorem norm_rescaledPath_le (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) (η : C(unitInterval, Rd d)) :
    ‖rescaledPath d s η‖ ≤ longDev d s η + s⁻¹ * maxDev d η := by
  have hM0 : 0 ≤ maxDev d η := SmallParameterAllDim.G.GoodEvent.maxDev_nonneg η
  refine (ContinuousMap.norm_le _ (add_nonneg (longDev_nonneg s η)
    (mul_nonneg (inv_nonneg.2 hs.le) hM0))).2 fun t => ?_
  set z := η t
  have hdec : z - (t : ℝ) • e₁ d = (inner ℝ z (e₁ d) - t) • e₁ d + HigherDimLFPP.Lower.transv z := by
    have h1 := HigherDimLFPP.Lower.horiz_add_transv z
    rw [SmallParameterAllDim.G.horiz_eq_inner] at h1
    rw [sub_smul]
    nth_rewrite 1 [← h1]
    abel
  have hn : ‖z - (t : ℝ) • e₁ d‖ ≤ |inner ℝ z (e₁ d) - t| + maxDev d η := by
    rw [hdec]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_transv_le_infDist hd z).trans (infDist_le_maxDev η t)))
    rw [norm_smul, Real.norm_eq_abs, SmallParameterAllDim.G.norm_e₁_eq hd, mul_one]
  have hl := abs_inner_le_longDev hd s η t
  rw [inner_rescaledPath hd, abs_mul, abs_inv, abs_of_pos hs] at hl
  rw [rescaledPath_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs]
  calc s⁻¹ * ‖z - (t : ℝ) • e₁ d‖ ≤ s⁻¹ * (|inner ℝ z (e₁ d) - t| + maxDev d η) :=
        mul_le_mul_of_nonneg_left hn (inv_nonneg.2 hs.le)
    _ = s⁻¹ * |inner ℝ z (e₁ d) - t| + s⁻¹ * maxDev d η := mul_add _ _ _
    _ ≤ longDev d s η + s⁻¹ * maxDev d η := by gcongr

/-! ## Real limits -/

/-- `ξ^r log(e/ξ) → 0` as `ξ → 0⁺`, `r > 0`. -/
theorem tendsto_rpow_mul_logE {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ξ : ℝ => ξ ^ r * Real.log (Real.exp 1 / ξ)) (𝓝[>] 0) (𝓝 0) := by
  have h1 := tendsto_log_mul_rpow_nhdsGT_zero hr
  have h2 : Tendsto (fun ξ : ℝ => ξ ^ r) (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuous_rpow_const hr.le).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [Real.zero_rpow hr.ne'] using this
  have h3 := h2.sub h1
  rw [sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ξ hξ
  have hξ' : (0 : ℝ) < ξ := hξ
  rw [Real.log_div (Real.exp_pos 1).ne' hξ'.ne', Real.log_exp]
  ring

/-- `limsup (f + g) ≤ B` if `limsup f ≤ B` and `g → 0` (ENNReal, along `𝓝[>] 0`). -/
theorem limsup_add_le_of_tendsto_zero {f g : ℝ → ℝ≥0∞} {B : ℝ≥0∞}
    (hf : limsup f (𝓝[>] (0 : ℝ)) ≤ B) (hg : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    limsup (fun ξ => f ξ + g ξ) (𝓝[>] (0 : ℝ)) ≤ B := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hev : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), g ξ ≤ (ε : ℝ≥0∞) :=
    hg.eventually (Iic_mem_nhds (by exact_mod_cast hε))
  calc limsup (fun ξ => f ξ + g ξ) (𝓝[>] (0 : ℝ)) ≤ limsup (fun ξ => f ξ + (ε : ℝ≥0∞)) (𝓝[>] (0 : ℝ)) :=
        limsup_le_limsup (hev.mono fun ξ hξ => add_le_add le_rfl hξ)
    _ = limsup f (𝓝[>] (0 : ℝ)) + ε :=
        limsup_add_const _ f _ (by isBoundedDefault) (by isBoundedDefault)
    _ ≤ B + ε := add_le_add hf le_rfl

end TheoremC

open TheoremC

/-! ## (1.13): proved outright -/

/-- **(1.13)** (the longitudinal component vanishes), with no open input: PG-L42's good event at `K = 1` and PG-AG's
(8.2). Statement of the frozen anchor `SmallParameterAllDim.STG.longitudinal_vanishing`, word for word. -/
theorem longitudinal_vanishing :
    ∀ (d : ℕ), 2 ≤ d →
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    TendstoInMeasure P (fun ξ ω => longDev d (ξ ^ (2 / 3 : ℝ)) (η ξ ω)) (𝓝[>] (0 : ℝ)) (fun _ => 0) := by
  intro d hd ξ₀ hξ₀ D hD Ω _ P _ h hh η hη
  have hd1 : 1 ≤ d := by omega
  obtain ⟨ξg, Cg, hξg, hCg, hgood⟩ := SmallParameterAllDim.G.euclid_good_event hd 1 one_pos
  set L : ℝ → ℝ := fun ξ => Real.log (Real.exp 1 / ξ) with hLdef
  -- `δ(ξ) = Cg ξ L → 0` and `s⁻¹ · 2δ = 2 Cg ξ^{1/3} L → 0`
  have hlimA : Tendsto (fun ξ => Cg * ξ * L ξ) (𝓝[>] 0) (𝓝 0) := by
    have := (tendsto_rpow_mul_logE (r := 1) one_pos).const_mul Cg
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ξ hξ
    simp only [hLdef, Real.rpow_one]; ring
  have hlimB : Tendsto (fun ξ => (ξ ^ (2 / 3 : ℝ))⁻¹ * (2 * (Cg * ξ * L ξ))) (𝓝[>] 0) (𝓝 0) := by
    have := (tendsto_rpow_mul_logE (r := 1 / 3) (by norm_num)).const_mul (2 * Cg)
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ξ hξ
    have hξ' : (0 : ℝ) < ξ := hξ
    have hsplit : ξ = ξ ^ (1 / 3 : ℝ) * ξ ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add hξ']; norm_num
    have hs0 : ξ ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hξ' _).ne'
    simp only [hLdef]
    rw [eq_inv_mul_iff_mul_eq₀ hs0]
    have e : Cg * ξ * Real.log (Real.exp 1 / ξ) =
        Cg * (ξ ^ (1 / 3 : ℝ) * ξ ^ (2 / 3 : ℝ)) * Real.log (Real.exp 1 / ξ) := by rw [← hsplit]
    rw [e]; ring
  have hlaw : P.map h = normLGFLaw d := (normLGFLaw_spec_holds d hd).2.2 _ inferInstance hh.map_id
  have hhm : Measurable h := hh.1.measurable
  refine tendstoInMeasure_of_ne_top fun ε hε hεtop => ?_
  have hε' : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
  have hup : Tendsto (fun ξ : ℝ => ENNReal.ofReal (Cg * ξ ^ (1 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ξ : ℝ => Cg * ξ ^ (1 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      simp only [Real.rpow_one]
      have : Tendsto (fun ξ : ℝ => Cg * ξ) (𝓝 0) (𝓝 (Cg * 0)) := tendsto_id.const_mul Cg
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    simpa using ENNReal.tendsto_ofReal h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_min hξ₀ hξg) one_pos),
    hlimA.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 / 100 by norm_num)),
    hlimB.eventually (Iio_mem_nhds hε')] with ξ hξ hA hB
  obtain ⟨hξ0, hξm⟩ := hξ
  have hξ0' : ξ ∈ Ioo (0 : ℝ) ξ₀ := ⟨hξ0, hξm.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hξg' : ξ ≤ ξg := hξm.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hξ1 : ξ ≤ 1 := hξm.le.trans (min_le_right _ _)
  have hDξ := hD ξ hξ0'
  have hL1 : 1 ≤ L ξ := SmallParameterAllDim.G.GoodEvent.one_le_logE hξ0 hξ1
  have hδ0 : 0 ≤ Cg * ξ * L ξ := by positivity
  have hs : 0 < ξ ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hξ0 _
  set B : Set (DistRd d) :=
    {g | ENNReal.ofReal (Cg * ξ * L ξ) < supDistLU d 3 (rho (D ξ) g).1 (euclidDistC d)} with hBdef
  have hBm : MeasurableSet B :=
    measurableSet_lt measurable_const
      (HigherDimLQGContinuity.endpt_measurable_supDistLU_rho hDξ.measurable 3)
  calc P {ω | ε ≤ edist (longDev d (ξ ^ (2 / 3 : ℝ)) (η ξ ω)) 0} ≤ P (h ⁻¹' B) := by
        refine measure_mono_ae ?_
        filter_upwards [hη ξ hξ0'] with ω hω hmem
        by_contra hnot
        have hΔ : supDistLU d 3 (rho (D ξ) (h ω)).1 (euclidDistC d) ≤ ENNReal.ofReal (Cg * ξ * L ξ) :=
          not_lt.1 hnot
        have hgeo : IsConstSpeedGeod (rho (D ξ) (h ω)) 0 (e₁ d) (η ξ ω) :=
          (HigherDimLQGContinuity.isConstSpeedGeod_rho_iff (D ξ) (h ω) 0 (e₁ d) (η ξ ω)).2 hω
        have hap := SmallParameterAllDim.G.GoodEvent.approxGeodRd_of_supDistLU hgeo hδ0 hA hΔ
        have hld := longDev_le_of_approx hd1 hap hs
        have hmem' : ε ≤ edist (longDev d (ξ ^ (2 / 3 : ℝ)) (η ξ ω)) 0 := hmem
        rw [edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg (longDev_nonneg _ _)] at hmem'
        have hlt : ENNReal.ofReal (longDev d (ξ ^ (2 / 3 : ℝ)) (η ξ ω)) < ε :=
          (ENNReal.ofReal_lt_iff_lt_toReal (longDev_nonneg _ _) hεtop).2 (hld.trans_lt hB)
        exact absurd hmem' (not_le.2 hlt)
    _ = normLGFLaw d B := by rw [← hlaw, Measure.map_apply hhm hBm]
    _ ≤ ENNReal.ofReal (Cg * ξ ^ (1 : ℝ)) := hgood ξ ⟨hξ0, hξg'⟩ (D ξ) hDξ

/-! ## Theorem C tightness, from G2-P8e's continuum tightness -/

/-- **Theorem C** (tightness of the rescaled paths), from G2-P8e's continuum tightness `PathTightStmt`.
The AEMeasurable clause needs no open input (a.s. uniqueness and a measurable choice, PG-A2).
Statement of the frozen anchor `SmallParameterAllDim.STG.path_tightness` after the hypothesis. -/
theorem path_tightness (hPT : ∀ d : ℕ, 2 ≤ d → PathTightStmt d) :
    ∀ (d : ℕ), 2 ≤ d →
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∃ ξ₁ : ℝ, 0 < ξ₁ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₁, AEMeasurable (fun ω => rescaledPath d (ξ ^ (2 / 3 : ℝ)) (η ξ ω)) P) ∧
      ∀ ξs : ℕ → ℝ, (∀ n, 0 < ξs n) → Tendsto ξs atTop (𝓝 0) →
        IsTightMeasureSet (range fun n =>
          P.map (fun ω => rescaledPath d (ξs n ^ (2 / 3 : ℝ)) (η (ξs n) ω))) := by
  intro d hd ξ₀ hξ₀ D hD
  obtain ⟨ξ₂, hξ₂, HU⟩ := geodesic_ae_unique d hd ξ₀ hξ₀ D hD
  refine ⟨min ξ₀ ξ₂, lt_min hξ₀ hξ₂, ?_⟩
  intro Ω _ P _ h hh η hη
  have hmeas : ∀ ξ ∈ Ioo (0 : ℝ) (min ξ₀ ξ₂),
      AEMeasurable (fun ω => rescaledPath d (ξ ^ (2 / 3 : ℝ)) (η ξ ω)) P := by
    intro ξ hξ
    have hξ0 : ξ ∈ Ioo (0 : ℝ) ξ₀ := ⟨hξ.1, hξ.2.trans_le (min_le_left _ _)⟩
    have hξ2 : ξ ∈ Ioo (0 : ℝ) ξ₂ := ⟨hξ.1, hξ.2.trans_le (min_le_right _ _)⟩
    exact (continuous_rescaledPath _).measurable.comp_aemeasurable ((HU P h hh).2.2 η ξ hξ2 (hη ξ hξ0))
  refine ⟨hmeas, fun ξs hpos hto => ?_⟩
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨r, hr0, hrε⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | hne
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' hne, by rw [ENNReal.ofReal_toReal hne]⟩
  obtain ⟨K, hK, hev⟩ := hPT d hd ξ₀ hξ₀ D hD P h hh η hη r hr0
  have hu : Tendsto ξs atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hto, Eventually.of_forall hpos⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hu.eventually hev).and (hu.eventually (Ioo_mem_nhdsGT (lt_min hξ₀ hξ₂))))
  -- each single law is tight (Polish path space)
  have hsing : ∀ n : ℕ, ∃ Kn : Set C(unitInterval, Rd d), IsCompact Kn ∧
      P.map (fun ω => rescaledPath d (ξs n ^ (2 / 3 : ℝ)) (η (ξs n) ω)) Knᶜ ≤ ε := by
    intro n
    obtain ⟨Kn, hKn, hle⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      (isTightMeasureSet_singleton (μ := P.map (fun ω => rescaledPath d (ξs n ^ (2 / 3 : ℝ)) (η (ξs n) ω))))
      ε hε
    exact ⟨Kn, hKn, hle _ rfl⟩
  choose Kn hKn hKnε using hsing
  refine ⟨K ∪ ⋃ n ∈ Finset.range N, Kn n, hK.union ((Finset.range N).isCompact_biUnion fun n _ => hKn n), ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases lt_or_ge n N with hn | hn
  · refine (measure_mono (compl_subset_compl.2 (subset_union_of_subset_right
      (subset_biUnion_of_mem (u := fun n => Kn n) (Finset.mem_coe.2 (Finset.mem_range.2 hn))) _))).trans
      (hKnε n)
  · obtain ⟨hbound, hsmall⟩ := hN n hn
    refine (measure_mono (compl_subset_compl.2 subset_union_left)).trans ?_
    rw [Measure.map_apply_of_aemeasurable (hmeas _ hsmall) hK.isClosed.measurableSet.compl]
    exact hbound.trans hrε

/-! ## Endpoints, first coordinate and upper tail of every subsequential path limit -/

/-- **Theorem C: endpoints, vanishing first coordinate and tail upper bound** of every subsequential path limit, from
T-UTu (`UpperTailStmt`, provider PG-A3 from G2-P7h). (1.13) is `longitudinal_vanishing` above (no open input).
Statement of the frozen anchor `SmallParameterAllDim.STG.path_limit_laws_upper` after the hypothesis. -/
theorem path_limit_laws_upper (hUT : ∀ d : ℕ, 2 ≤ d → UpperTailStmt d) :
    ∀ (d : ℕ), 2 ≤ d → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ μ : Measure C(unitInterval, Rd d), IsProbabilityMeasure μ →
      IsSubseqLawLimit P (fun ξ ω => rescaledPath d (ξ ^ (2 / 3 : ℝ)) (η ξ ω)) μ →
      (∀ᵐ x ∂μ, x 0 = 0 ∧ x 1 = 0 ∧ ∀ t : unitInterval, inner ℝ (x t) (e₁ d) = 0) ∧
      ∀ A : ℝ, 1 ≤ A → μ {x | A < ‖x‖} ≤ ENNReal.ofReal (C * Real.exp (-c * A ^ 3)) := by
  intro d hd
  obtain ⟨c, C, hc, hC, hUTd⟩ := hUT d hd
  refine ⟨c, C, hc, hC, ?_⟩
  intro ξ₀ hξ₀ D hD Ω _ P _ h hh η hη μ hμ hlim
  have hd1 : 1 ≤ d := by omega
  obtain ⟨ξ₂, hξ₂, HU⟩ := geodesic_ae_unique d hd ξ₀ hξ₀ D hD
  have hξ₁ : 0 < min ξ₀ ξ₂ := lt_min hξ₀ hξ₂
  set Y : ℝ → Ω → C(unitInterval, Rd d) := fun ξ ω => rescaledPath d (ξ ^ (2 / 3 : ℝ)) (η ξ ω) with hYdef
  have hmeas : ∀ ξ ∈ Ioo (0 : ℝ) (min ξ₀ ξ₂), AEMeasurable (Y ξ) P := by
    intro ξ hξ
    have hξ0 : ξ ∈ Ioo (0 : ℝ) ξ₀ := ⟨hξ.1, hξ.2.trans_le (min_le_left _ _)⟩
    have hξ2 : ξ ∈ Ioo (0 : ℝ) ξ₂ := ⟨hξ.1, hξ.2.trans_le (min_le_right _ _)⟩
    exact (continuous_rescaledPath _).measurable.comp_aemeasurable ((HU P h hh).2.2 η ξ hξ2 (hη ξ hξ0))
  have hLV := longitudinal_vanishing d hd ξ₀ hξ₀ D hD P h hh η hη
  have hLV' : ∀ a : ℝ, 0 < a →
      Tendsto (fun ξ => P {ω | a ≤ longDev d (ξ ^ (2 / 3 : ℝ)) (η ξ ω)}) (𝓝[>] 0) (𝓝 0) := by
    intro a ha
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hLV (ENNReal.ofReal a) (ENNReal.ofReal_pos.2 ha)) (fun _ => zero_le) (fun ξ => measure_mono fun ω hω => ?_)
    have hω' : a ≤ longDev d (ξ ^ (2 / 3 : ℝ)) (η ξ ω) := hω
    show ENNReal.ofReal a ≤ edist (longDev d (ξ ^ (2 / 3 : ℝ)) (η ξ ω)) 0
    rw [edist_dist, Real.dist_eq, sub_zero]
    exact ENNReal.ofReal_le_ofReal (hω'.trans (le_abs_self _))
  have hev0 : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), ξ ∈ Ioo (0 : ℝ) ξ₀ := Ioo_mem_nhdsGT hξ₀
  refine ⟨?_, ?_⟩
  · -- endpoints and first coordinate: the open sets `U k` are null
    set U : ℕ → Set C(unitInterval, Rd d) := fun k =>
      {x | 1 / ((k : ℝ) + 1) < ‖x 0‖} ∪ {x | 1 / ((k : ℝ) + 1) < ‖x 1‖} ∪
        ⋃ t : unitInterval, {x | 1 / ((k : ℝ) + 1) < |inner ℝ (x t) (e₁ d)|} with hUdef
    have hUo : ∀ k, IsOpen (U k) := by
      intro k
      refine ((isOpen_lt continuous_const ?_).union (isOpen_lt continuous_const ?_)).union
        (isOpen_iUnion fun t => isOpen_lt continuous_const ?_)
      · exact continuous_norm.comp (continuous_eval_const 0)
      · exact continuous_norm.comp (continuous_eval_const 1)
      · exact continuous_abs.comp ((continuous_eval_const t).inner continuous_const)
    have hUμ : ∀ k, μ (U k) = 0 := by
      intro k
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      refine le_antisymm ?_ zero_le
      calc μ (U k) ≤ limsup (fun ξ => P (Y ξ ⁻¹' U k)) (𝓝[>] (0 : ℝ)) :=
            SmallParameterAllDim.G.Scalar.measure_open_le_limsup (Y := Y) hlim hξ₁ hmeas (hUo k)
        _ ≤ limsup (fun ξ => P {ω | 1 / ((k : ℝ) + 1) ≤ longDev d (ξ ^ (2 / 3 : ℝ)) (η ξ ω)})
              (𝓝[>] (0 : ℝ)) := by
            refine limsup_le_limsup ?_
            filter_upwards [hev0] with ξ hξ
            refine measure_mono_ae ?_
            filter_upwards [hη ξ hξ] with ω hω hmem
            have hY0 : Y ξ ω 0 = 0 := by
              simp only [hYdef, rescaledPath_apply, hω.1, Set.Icc.coe_zero, zero_smul, sub_zero, smul_zero]
            have hY1 : Y ξ ω 1 = 0 := by
              simp only [hYdef, rescaledPath_apply, hω.2.1, Set.Icc.coe_one, one_smul, sub_self, smul_zero]
            have hmem' : Y ξ ω ∈ U k := hmem
            simp only [hUdef, mem_union, mem_ofPred_eq, mem_iUnion, hY0, hY1, norm_zero] at hmem'
            show 1 / ((k : ℝ) + 1) ≤ longDev d (ξ ^ (2 / 3 : ℝ)) (η ξ ω)
            rcases hmem' with (h0 | h0) | ⟨t, ht⟩
            · exact absurd h0 (not_lt.2 hk.le)
            · exact absurd h0 (not_lt.2 hk.le)
            · exact ht.le.trans (abs_inner_le_longDev hd1 _ _ t)
        _ = 0 := (hLV' _ hk).limsup_eq
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) (measure_iUnion_null hUμ)
    simp only [mem_ofPred_eq] at hx
    have hpos : ∀ a : ℝ, 0 < a → ∃ k : ℕ, 1 / ((k : ℝ) + 1) < a := fun a ha => exists_nat_one_div_lt ha
    simp only [mem_iUnion, hUdef, mem_union, mem_ofPred_eq]
    by_cases h0 : x 0 = 0
    · by_cases h1 : x 1 = 0
      · have : ∃ t : unitInterval, inner ℝ (x t) (e₁ d) ≠ 0 := by
          by_contra hne
          simp only [not_exists, not_not] at hne
          exact hx ⟨h0, h1, hne⟩
        obtain ⟨t, ht⟩ := this
        obtain ⟨k, hk⟩ := hpos _ (abs_pos.2 ht)
        exact ⟨k, Or.inr ⟨t, hk⟩⟩
      · obtain ⟨k, hk⟩ := hpos _ (norm_pos_iff.2 h1)
        exact ⟨k, Or.inl (Or.inr hk)⟩
    · obtain ⟨k, hk⟩ := hpos _ (norm_pos_iff.2 h0)
      exact ⟨k, Or.inl (Or.inl hk)⟩
  · -- upper tail of `‖X‖_∞`
    intro A hA
    have hstep : ∀ A' : ℝ, A < A' → μ {x | A' < ‖x‖} ≤ ENNReal.ofReal (C * Real.exp (-c * A ^ 3)) := by
      intro A' hAA'
      refine SmallParameterAllDim.G.Scalar.measure_lt_le_of_limsup (Y := Y) (F := fun x => ‖x‖) hlim hξ₁ hmeas
        continuous_norm ?_
      calc limsup (fun ξ => P {ω | A' < ‖Y ξ ω‖}) (𝓝[>] (0 : ℝ))
          ≤ limsup (fun ξ => P {ω | A * ξ ^ (2 / 3 : ℝ) < maxDev d (η ξ ω)} +
              P {ω | A' - A ≤ longDev d (ξ ^ (2 / 3 : ℝ)) (η ξ ω)}) (𝓝[>] (0 : ℝ)) := by
            refine limsup_le_limsup ?_
            filter_upwards [hev0] with ξ hξ
            refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
            have hs : 0 < ξ ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hξ.1 _
            have hω' : A' < ‖Y ξ ω‖ := hω
            have hn := norm_rescaledPath_le hd1 hs (η ξ ω)
            by_contra hnot
            simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_le] at hnot
            obtain ⟨hM, hL⟩ := hnot
            have hM' : (ξ ^ (2 / 3 : ℝ))⁻¹ * maxDev d (η ξ ω) ≤ A := by
              rw [inv_mul_le_iff₀ hs]; linarith
            have : ‖Y ξ ω‖ < A' := by
              calc ‖Y ξ ω‖ ≤ longDev d (ξ ^ (2 / 3 : ℝ)) (η ξ ω) + (ξ ^ (2 / 3 : ℝ))⁻¹ * maxDev d (η ξ ω) := hn
                _ < (A' - A) + A := add_lt_add_of_lt_of_le hL hM'
                _ = A' := by ring
            linarith
        _ ≤ ENNReal.ofReal (C * Real.exp (-c * A ^ 3)) :=
            limsup_add_le_of_tendsto_zero (hUTd ξ₀ hξ₀ D hD P h hh η hη A hA) (hLV' _ (sub_pos.2 hAA'))
    have hU : {x : C(unitInterval, Rd d) | A < ‖x‖} = ⋃ n : ℕ, {x | A + 1 / ((n : ℝ) + 1) < ‖x‖} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    have hmono : Monotone fun n : ℕ => {x : C(unitInterval, Rd d) | A + 1 / ((n : ℝ) + 1) < ‖x‖} := by
      intro m n hmn x hx
      have hx' : A + 1 / ((m : ℝ) + 1) < ‖x‖ := hx
      show A + 1 / ((n : ℝ) + 1) < ‖x‖
      have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := Nat.one_div_le_one_div hmn
      linarith
    rw [hU, hmono.measure_iUnion]
    exact iSup_le fun n => hstep _ (lt_add_of_pos_right A (by positivity))

/-! ## Checks -/

#print axioms longitudinal_vanishing
#print axioms path_tightness
#print axioms path_limit_laws_upper

end SmallParameterAllDim.G.Assembly
