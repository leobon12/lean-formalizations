import AlmostSureLFPP.NzrCharge
import SupercriticalLQGUniqueness.B2.Final.Assembly7
import SupercriticalLQGUniqueness.B2.PfeAxioms.R68IdBSite
import SupercriticalLQGUniqueness.B2.PfeAxioms.Section4InternalFinite
import SupercriticalLQGUniqueness.B2.PfeWeyl.S1Decompose
import SupercriticalLQGUniqueness.B2.PfeAxioms.HeatVersionBdd
import PositiveQMetric.StatementProvider.Theorem12

/-!
# At positive charge two deterministic points have a finite distance

* `ae_intDist_lt_top_higher`: `d ≥ 3`, `0 < setCharge K ψ`: for every strong metric and deterministic `x, y` in a connected open `U`, `D_h(x,y;U) < ∞` almost surely. From Theorem 1.2 of `PositiveQMetric`, last clause, and uniqueness.
* `ae_intDist_lt_top_plane`: the same for the planar metrics, every `ψ > 0`. The library has it for subsequential limits (`ae_internal_lt_top_of_section4`); such a limit exists (`pfeThm17`), is a weak metric of the same charge, and weak metrics are unique up to a factor.
-/

set_option autoImplicit false
open MeasureTheory Filter Topology Set TopologicalSpace
open PositiveQMetric NonposCharge AllChargeCovariance
open HigherDimLQGMetric (normLGFLaw IsNormalizedLGF)
open scoped ENNReal

namespace AlmostSureLFPP.Nzr

variable {d : ℕ}

/-! ### `d ≥ 3` -/

theorem ae_intDist_lt_top_higher (hd : 3 ≤ d) (K : NoiseKernel d) {ψ : ℝ} (hψ : 0 < ψ) (hq : 0 < setCharge K ψ) {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongMetric ψ (setCharge K ψ) D)
    {U : Opens (Space d)} (hU : IsConnected (U : Set (Space d))) {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d)
    (hh : IsNormalizedLGF h P) : ∀ᵐ ω ∂P, AllChargeCovariance.intDist (D (h ω)).toExtMetric U x y < ∞ := by
  obtain ⟨ϱ⟩ := ST.nonempty_mollifier (d := d) (by omega)
  let p : Assembly.Parameters := ⟨d, hd, ⟨ψ, hψ⟩, ϱ⟩
  have hQ : setCharge K ψ = Assembly.Q p := AllChargeCovariance.ST.setCharge_eq_Q p K hq
  have hu : STMTREC.upperExponent p = ((Assembly.Q p : ℝ) : EReal) := StatementProvider.upperExponentBody_eq p
  have hu0 : 0 < STMTREC.upperExponent p := by rw [hu]; exact_mod_cast hQ ▸ hq
  obtain ⟨q, hq1, -, -, D₀, hD₀, -, -, -, -, -, hG⟩ := StatementProvider.theorem12 hu0
  have hqQ : q.1 = setCharge K ψ := (EReal.coe_injective (hq1.symm.trans hu)).trans hQ.symm
  have hs : IsStrongMetric ψ (setCharge K ψ) D₀ := by
    have hS : Assembly.Strong p D₀ := ⟨hQ ▸ hq, hD₀.1, by unfold Assembly.ExactCovariance; rw [← hQ, ← hqQ]; exact hD₀.2⟩
    have h1 := (S01.strong_iff_isStrongAssignment p D₀).1 hS
    rw [← hQ] at h1
    exact (AllChargeCovariance.ST.isStrongMetric_iff_of_pos hd K hψ hq D₀).2 h1
  obtain ⟨c, hc, H⟩ := AllChargeCovariance.ST.isStrongMetric_unique hd K hψ hs hD
  filter_upwards [H P h (ST.isLGFPlusCont_of_normalized hh), (hG P h hh).2 U hU x y hx hy] with ω h1 h2
  rw [intDist_of_eq (D := (D₀ (h ω)).toExtMetric) hc h1]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h2

/-! ### The plane -/

section Plane
open SupercriticalLQGUniqueness SupercriticalLQGUniqueness.B2
open LQGMetric (DistC IsGFFPlusCont)

/-- `D(x,y;U) < ∞` almost surely, for the whole-plane field normalized on the unit circle. -/
theorem ae_internal_lt_top_normalized {ξ : Ioi (0 : ℝ)} {Q : ℝ} (hQ : IsLFPPExponent ξ Q) {D : DistC → SupercriticalLQGUniqueness.LSCMetric} (hD : IsStrongLQGMetric ξ Q D) {U : Opens ℂ} (hU : IsConnected (U : Set ℂ))
    (x y : U) (hxy : (x : ℂ) ≠ y) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC) (hh : IsNormalizedWholePlaneGFF h P) :
    ∀ᵐ ω ∂P, (D (h ω)).internal U (x, y) < ∞ := by
  have hI := Final.dg20Interfaces_proved
  have hPfe : Iface.PfeThm17 := Final.iface_pfeThm17_of_3bnew hI ⟨PfeAxioms.s2IdentificationSite_proved, PfeLocal.s2LocalitySite_proved⟩
  choose m hm _ using fun ε => existsUnique_isLFPPNormalizer ξ ε
  let ε : ℕ → Ioo (0 : ℝ) 1 := fun n => ⟨1 / ((n : ℝ) + 2), by positivity, by rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩
  have hε : Tendsto (fun n => ((⟨(ε n : ℝ), (ε n).2.1⟩ : Ioi (0 : ℝ)) : ℝ)) atTop (𝓝 0) := by
    have h1 := (tendsto_add_atTop_iff_nat (f := fun n : ℕ => 1 / ((n : ℝ) + 1)) 1).2 tendsto_one_div_add_atTop_nhds_zero_nat
    refine h1.congr fun n => ?_
    change 1 / (((n + 1 : ℕ) : ℝ) + 1) = 1 / ((n : ℝ) + 2)
    push_cast; ring_nf
  obtain ⟨φ, hφ, D', c', h1, h2, -⟩ := hPfe ξ m hm _ hε
  have hw : IsWeakLQGMetric ξ Q D' := (Final.iface_plThm19Limit_of_dg20Interfaces hI ξ Q hQ m hm _ (hε.comp hφ.tendsto_atTop) D' h2 c' h1).2
  obtain ⟨C, hC, H⟩ := weakLQGMetric_unique ξ Q hQ D D' (Strong.isWeakLQGMetric_of_isStrongLQGMetric hD) hw
  choose X _ hX using fun t : Ioi (0 : ℝ) => exists_heatVersion hh t t.2
  have hc : IsGFFPlusCont h P := by
    refine ⟨hh.1.measurable, 0, measurable_const, ?_⟩
    have e : (fun ω => h ω - LQGMetric.ofCont ((0 : Ω → C(ℂ, ℝ)) ω)) = h := funext fun ω => by
      change h ω - Distribution.ofFun ⊤ (0 : ℂ → ℝ) volume ⊤ = h ω
      rw [Distribution.ofFun_zero, sub_zero]
    exact (congrArg (fun k => LQGMetric.IsWholePlaneGFF k P) e).mpr hh.1
  filter_upwards [H P h hc, PfeAxioms.ae_internal_lt_top_of_section4 hI.1 ξ Q hQ m hm (fun n => ε (φ n)) D' h2 P h hh X hX U hU x y hxy] with ω h3 h4
  have e : (LSCMetric.ofPlanar (D (h ω))).toExtMetric = (LSCMetric.ofPlanar (D' (h ω))).toExtMetric.scale C hC := ExtMetric.ext fun p => h3 p.1 p.2
  rw [← LSCMetric.ofPlanar_internal] at h4 ⊢
  rw [e]
  refine lt_of_eq_of_lt (AllChargeCovariance.Glu.intDist_scale (LSCMetric.ofPlanar (D' (h ω))).toExtMetric hC (U : Set ℂ) x y) ?_
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h4

/-- **`D(x,y;U) < ∞` almost surely**, for every whole-plane field. -/
theorem ae_internal_lt_top_plane {ξ : Ioi (0 : ℝ)} {Q : ℝ} (hQ : IsLFPPExponent ξ Q) {D : DistC → SupercriticalLQGUniqueness.LSCMetric} (hD : IsStrongLQGMetric ξ Q D) {U : Opens ℂ} (hU : IsConnected (U : Set ℂ))
    (x y : U) (hxy : (x : ℂ) ≠ y) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC) (hh : LQGMetric.IsWholePlaneGFF h P) :
    ∀ᵐ ω ∂P, (D (h ω)).internal U (x, y) < ∞ := by
  -- the field normalized on the circle is `k = h - a`, and `D_h = e^{ξa} D_k`
  let a : Ω → ℝ := fun ω => LQGMetric.circleAvg (h ω) 1 0
  have ha : Measurable a := (LQGMetric.measurable_circleAvg_left 1 0).comp hh.measurable
  let k : Ω → DistC := fun ω => LQGMetric.addConst (h ω) (-(a ω))
  have hk0 : LQGMetric.IsWholePlaneGFF k P := hh.addConst ha.neg
  have hk : IsNormalizedWholePlaneGFF k P := by
    refine isNormalizedWholePlaneGFF_iff_old.mpr ⟨hk0, ?_⟩
    filter_upwards [LQGMetric.CircleAvg.ae_circleAvg_addConst_one_zero hh] with ω hω
    change LQGMetric.circleAvg (LQGMetric.addConst (h ω) (-(a ω))) 1 0 = 0
    rw [hω (-(a ω))]
    exact add_neg_cancel _
  have hc : IsGFFPlusCont k P := by
    refine ⟨hk0.measurable, 0, measurable_const, ?_⟩
    have e : (fun ω => k ω - LQGMetric.ofCont ((0 : Ω → C(ℂ, ℝ)) ω)) = k := funext fun ω => by
      change k ω - Distribution.ofFun ⊤ (0 : ℂ → ℝ) volume ⊤ = k ω
      rw [Distribution.ofFun_zero, sub_zero]
    exact (congrArg (fun k => LQGMetric.IsWholePlaneGFF k P) e).mpr hk0
  filter_upwards [ae_internal_lt_top_normalized hQ hD hU x y hxy P k hk, hD.2.1 P k hc, hD.2.2.2.1 P k hc] with ω h1 h2 h3
  have e0 : LQGMetric.addFun (k ω) (ContinuousMap.const ℂ (a ω)) = h ω := by
    change LQGMetric.addFun (LQGMetric.addConst (h ω) (-(a ω))) _ = _
    rw [Strong.addFun_addConst_const, neg_add_cancel, Strong.addConst_zero]
  have e : (LSCMetric.ofPlanar (D (h ω))).toExtMetric = (LSCMetric.ofPlanar (D (k ω))).toExtMetric.scale _ (Real.exp_pos ((ξ : ℝ) * a ω)) := ExtMetric.ext fun p => by
    have h4 := congrFun (h3 (ContinuousMap.const ℂ (a ω))) p
    rw [weylScale_const _ _ _ h2, e0] at h4
    exact h4.symm
  rw [← LSCMetric.ofPlanar_internal] at h1 ⊢
  rw [e]
  refine lt_of_eq_of_lt (AllChargeCovariance.Glu.intDist_scale (LSCMetric.ofPlanar (D (k ω))).toExtMetric (Real.exp_pos _) (U : Set ℂ) x y) ?_
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1

end Plane

end AlmostSureLFPP.Nzr
