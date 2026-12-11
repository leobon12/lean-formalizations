import PositiveQMetric.S12.BridgedRealization
import PositiveQMetric.S12.IntrinsicConnections
import PositiveQMetric.S12.IntrinsicBuffered
import PositiveQMetric.S12.RationalReconstruction
import PositiveQMetric.S12.FiniteVariation
import PositiveQMetric.S12.WeightedCalculus
import PositiveQMetric.S12.WeightedRecovery
import PositiveQMetric.S12.WeightedReconstruction
import PositiveQMetric.S12.WeightedConvergence

/-!
# SV-12.2–SV-12.4 and SV-12.9–SV-12.14 on the landed §§12.1–12.4 realization

Restatements of PR-SV-12's deterministic main results (Proposition 12.11, Lemma 12.15,
Proposition 12.16) for one realization `ρ : S11.S11Realization d` of the enhanced
coupling (PR-SV-11, `S11/Realization.lean`): `D = ρ.metric hd` (the boundary envelope
(12.3)) and `D_n = ρ.Dext n`. All §§12.1–12.4 inputs are discharged through
`BridgedRealization.lean`. The original theorems and their signatures are unchanged.

Remaining named input: only SV-12.2 keeps `FiniteRationalCubeCoordinateInput ρ.Dext`
(finite limits of the internal rational-cube coordinates, retained by SV-11.2 with
tightness from Theorem 11.1(3)); `S11Realization` does not retain those coordinates.
SV-12.14 no longer needs it: finiteness of the rational evaluations is (12.4) of the
realization (`prop_12_3`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

open S11

/-- SV-12.2 on the realization (Proposition 12.11, last assertion). -/
theorem bridged_intrinsic_lt_top_of_nonsingular (hd : 0 < d) (ρ : S11Realization d)
    (hcoordinate : FiniteRationalCubeCoordinateInput ρ.Dext)
    {U : Set (Space d)} (hU : IsOpen U) (hUc : IsConnected U)
    (x y : U) (hx : (ρ.limit hd).Nonsingular x) (hy : (ρ.limit hd).Nonsingular y) :
    (ρ.limit hd).internal U (x, y) < ⊤ :=
  intrinsic_lt_top_of_nonsingular ρ.Dext (ρ.limit hd) hcoordinate
    (ρ.compactPathExtractionInput hd) (ρ.localIntrinsicRationalDensityInput hd) hU hUc x y hx hy

/-- SV-12.3 on the realization: relative lower semicontinuity, no remaining input. -/
theorem bridged_lowerSemicontinuous_intrinsic (hd : 3 ≤ d) (ρ : S11Realization d)
    {U : Set (Space d)} (hU : IsOpen U) :
    LowerSemicontinuous ((ρ.limit (by omega)).internal U) :=
  lowerSemicontinuous_intrinsic (ρ.metric (by omega)) (ρ.metricBallsBoundedInput _)
    (ρ.boundedPathGermAccessInput hd) hU

/-- SV-12.4, (12.6), on the realization: no remaining input. -/
theorem bridged_intrinsic_eq_rationalEnvelope (hd : 3 ≤ d) (ρ : S11Realization d)
    {U : Set (Space d)} (hU : IsOpen U) (z : U × U) :
    (ρ.limit (by omega)).internal U z =
      rationalEnvelope U ((ρ.limit (by omega)).internal U) z :=
  intrinsic_eq_rationalEnvelope (ρ.metric (by omega)) (ρ.metricBallsBoundedInput _)
    (ρ.boundedPathGermAccessInput hd) (ρ.localIntrinsicRationalDensityInput _) hU z

/-- SV-12.4, (12.7) liminf form, on the realization: no remaining input. -/
theorem bridged_intrinsic_eq_iInf_liminf_buffer (hd : 0 < d) (ρ : S11Realization d)
    {U : Set (Space d)} (hU : IsOpen U) (p q : Fin d → ℚ)
    (hp : HigherDimLFPP.ratPt p ∈ U) (hq : HigherDimLFPP.ratPt q ∈ U) :
    (ρ.limit hd).internal U (⟨HigherDimLFPP.ratPt p, hp⟩, ⟨HigherDimLFPP.ratPt q, hq⟩) =
      ⨅ V : BufferPolycube U (HigherDimLFPP.ratPt p) (HigherDimLFPP.ratPt q),
        liminf (bufferedIntrinsicCoordinate ρ.Dext U _ _ V) atTop :=
  intrinsic_eq_iInf_liminf_buffer ρ.Dext (ρ.metric hd) (ρ.metricBallsBoundedInput hd)
    (ρ.compactPathExtractionInput hd) (ρ.finitePathRecoveryInput hd) hU p q hp hq

/-- SV-12.4, (12.7) limsup form, on the realization: no remaining input. -/
theorem bridged_intrinsic_eq_iInf_limsup_buffer (hd : 0 < d) (ρ : S11Realization d)
    {U : Set (Space d)} (hU : IsOpen U) (p q : Fin d → ℚ)
    (hp : HigherDimLFPP.ratPt p ∈ U) (hq : HigherDimLFPP.ratPt q ∈ U) :
    (ρ.limit hd).internal U (⟨HigherDimLFPP.ratPt p, hp⟩, ⟨HigherDimLFPP.ratPt q, hq⟩) =
      ⨅ V : BufferPolycube U (HigherDimLFPP.ratPt p) (HigherDimLFPP.ratPt q),
        limsup (bufferedIntrinsicCoordinate ρ.Dext U _ _ V) atTop :=
  intrinsic_eq_iInf_limsup_buffer ρ.Dext (ρ.metric hd) (ρ.metricBallsBoundedInput hd)
    (ρ.compactPathExtractionInput hd) (ρ.finitePathRecoveryInput hd) hU p q hp hq

/-- SV-12.9 on the realization: every positive continuous weighting is a length
metric (Lemma 12.15). -/
theorem bridged_weighted_isLength (hd : 0 < d) (ρ : S11Realization d) (w : Space d → ℝ)
    (hw : Continuous w) (hpos : ∀ x, 0 < w x) :
    ((ρ.limit hd).weighted w (hw.comp (sv12_continuous_val (ρ.metric hd)
      (ρ.metricBallsBoundedInput hd))) hpos).IsLength :=
  sv12_weighted_isLength (ρ.metric hd) (ρ.metricBallsBoundedInput hd) w hw hpos

/-- SV-12.10 on the realization: composition of positive continuous weights. -/
theorem bridged_weighted_comp (hd : 0 < d) (ρ : S11Realization d) (v w : Space d → ℝ)
    (hv : Continuous v) (hw : Continuous w) (hvpos : ∀ x, 0 < v x) (hwpos : ∀ x, 0 < w x) :
    ((ρ.limit hd).weighted w (hw.comp (sv12_continuous_val (ρ.metric hd)
        (ρ.metricBallsBoundedInput hd))) hwpos).weighted v
        ((hv.comp (sv12_continuous_val (ρ.metric hd) (ρ.metricBallsBoundedInput hd))).comp
          ((ρ.limit hd).continuous_from_weighted w
            (hw.comp (sv12_continuous_val (ρ.metric hd) (ρ.metricBallsBoundedInput hd))) hwpos))
        hvpos =
      (ρ.limit hd).weighted (fun z => v z * w z)
        ((hv.mul hw).comp (sv12_continuous_val (ρ.metric hd) (ρ.metricBallsBoundedInput hd)))
        (fun z => mul_pos (hvpos z) (hwpos z)) :=
  sv12_weighted_comp (ρ.metric hd) (ρ.lengthMetricInput hd) (ρ.metricBallsBoundedInput hd)
    v w hv hw hvpos hwpos

/-- SV-12.10 on the realization: singular points of `w·D` are those of `D`. -/
theorem bridged_nonsingular_weighted_iff (hd : 0 < d) (ρ : S11Realization d)
    (w : Space d → ℝ) (hw : Continuous (w ∘ (ρ.limit hd).val)) (hwpos : ∀ x, 0 < w x)
    (x : Space d) :
    ((ρ.limit hd).weighted w hw hwpos).Nonsingular x ↔ (ρ.limit hd).Nonsingular x :=
  ExtMetric.sv12_nonsingular_weighted_iff (ρ.limit hd) (ρ.lengthMetricInput hd) w hw hwpos x

/-- SV-12.11 on the realization: finite-variation Euclidean-continuous paths are
metric-continuous. -/
theorem bridged_metricContinuous_of_finiteVariation (hd : 0 < d) (ρ : S11Realization d)
    {P : ℝ → Space d} {a b : ℝ} (hP : ContinuousOn P (Icc a b))
    (hvar : (ρ.limit hd).len P a b < ⊤) :
    ContinuousOn ((ρ.limit hd).pt ∘ P) (Icc a b) :=
  metricContinuous_of_euclideanContinuous_of_finiteVariation (ρ.metric hd)
    (ρ.finiteComponentCompleteInput hd) (ρ.metricBallsBoundedInput hd) hP hvar

/-- SV-12.12, compact lower bound, on the realization. -/
theorem bridged_weighted_length_le_liminf_of_uniformly (hd : 0 < d) (ρ : S11Realization d)
    {w : Space d → ℝ} {wn : ℕ → Space d → ℝ}
    (hw : Continuous w) (hwn : ∀ n, Continuous (wn n))
    (hpos : ∀ x, 0 < w x) (hposn : ∀ n x, 0 < wn n x)
    {P : ℝ → Space d} {Pn : ℕ → ℝ → Space d} {a b : ℝ}
    (hab : a ≤ b) (hPn : ∀ n, (ρ.Dext n).IsCurve (Pn n) a b)
    {K : Set (Space d)} (hK : IsCompact K)
    (hPnK : ∀ n, MapsTo (Pn n) (Icc a b) K)
    (hlimP : TendstoUniformlyOn Pn P atTop (Icc a b))
    (hlimw : TendstoUniformlyOn wn w atTop K)
    (hfinite : liminf (fun n => ((ρ.Dext n).weighted (wn n)
      ((hwn n).comp (ρ.continuous_Dext_val n)) (hposn n)).len (Pn n) a b) atTop < ⊤) :
    (ρ.limit hd).IsCurve P a b ∧
      ((ρ.limit hd).weighted w (hw.comp (sv12_continuous_val (ρ.metric hd)
        (ρ.metricBallsBoundedInput hd))) hpos).len P a b ≤
        liminf (fun n => ((ρ.Dext n).weighted (wn n)
          ((hwn n).comp (ρ.continuous_Dext_val n)) (hposn n)).len (Pn n) a b) atTop :=
  weighted_length_le_liminf_of_uniformly (ρ.metric hd) ρ.Dext
    (ρ.finiteComponentCompleteInput hd) (ρ.metricBallsBoundedInput hd) ρ.continuous_Dext_val
    (ρ.epigraphConvergenceInput hd) hw hwn hpos hposn hab hPn hK hPnK hlimP hlimw hfinite

/-- SV-12.12, weighted recovery, on the realization. -/
theorem bridged_exists_weighted_recovery (hd : 0 < d) (ρ : S11Realization d)
    {w : Space d → ℝ} {wn : ℕ → Space d → ℝ}
    (hw : Continuous w) (hwn : ∀ n, Continuous (wn n))
    (hpos : ∀ x, 0 < w x) (hposn : ∀ n x, 0 < wn n x)
    (hlimw : ∀ K : Set (Space d), IsCompact K → TendstoUniformlyOn wn w atTop K)
    {P : ℝ → Space d} {a b : ℝ}
    (hP : (ρ.limit hd).IsCurve P a b) (hfin : (ρ.limit hd).len P a b < ⊤)
    {O : Set (Space d)} (hO : IsOpen O) (hPO : MapsTo P (Icc a b) O) :
    ∃ Qn : ℕ → ℝ → Space d,
      (∀ n, (ρ.Dext n).IsCurve (Qn n) a b ∧ MapsTo (Qn n) (Icc a b) O) ∧
      TendstoUniformlyOn Qn P atTop (Icc a b) ∧
      Tendsto (fun n => ((ρ.Dext n).weighted (wn n)
        ((hwn n).comp (ρ.continuous_Dext_val n)) (hposn n)).len (Qn n) a b) atTop
        (𝓝 (((ρ.limit hd).weighted w (hw.comp (sv12_continuous_val (ρ.metric hd)
          (ρ.metricBallsBoundedInput hd))) hpos).len P a b)) ∧
      (∀ p : Fin d → ℚ, P a = HigherDimLFPP.ratPt p → ∀ n, Qn n a = P a) ∧
      (∀ q : Fin d → ℚ, P b = HigherDimLFPP.ratPt q → ∀ n, Qn n b = P b) :=
  exists_weighted_recovery (ρ.metric hd) ρ.Dext (ρ.metricBallsBoundedInput hd)
    ρ.continuous_Dext_val (ρ.epigraphConvergenceInput hd) (ρ.finitePathRecoveryInput hd)
    hw hwn hpos hposn hlimw hP hfin hO hPO

/-- SV-12.13 on the realization: weighted intrinsic lower semicontinuity. -/
theorem bridged_lowerSemicontinuous_weighted_intrinsic (hd : 3 ≤ d) (ρ : S11Realization d)
    (w : Space d → ℝ) (hw : Continuous w) (hpos : ∀ x, 0 < w x)
    {U : Set (Space d)} (hU : IsOpen U) :
    LowerSemicontinuous (((ρ.limit (by omega)).weighted w
      (hw.comp (sv12_continuous_val (ρ.metric (by omega))
        (ρ.metricBallsBoundedInput _))) hpos).internal U) :=
  lowerSemicontinuous_weighted_intrinsic (ρ.metric (by omega)) (ρ.lengthMetricInput _)
    (ρ.metricBallsBoundedInput _) (ρ.boundedPathGermAccessInput hd) w hw hpos hU

/-- SV-12.13 on the realization: weighted rational envelope. -/
theorem bridged_weighted_intrinsic_eq_rationalEnvelope (hd : 3 ≤ d) (ρ : S11Realization d)
    (w : Space d → ℝ) (hw : Continuous w) (hpos : ∀ x, 0 < w x)
    {U : Set (Space d)} (hU : IsOpen U) (z : U × U) :
    ((ρ.limit (by omega)).weighted w (hw.comp (sv12_continuous_val (ρ.metric (by omega))
        (ρ.metricBallsBoundedInput _))) hpos).internal U z =
      rationalEnvelope U (((ρ.limit (by omega)).weighted w
        (hw.comp (sv12_continuous_val (ρ.metric (by omega))
          (ρ.metricBallsBoundedInput _))) hpos).internal U) z :=
  weighted_intrinsic_eq_rationalEnvelope (ρ.metric (by omega)) (ρ.lengthMetricInput _)
    (ρ.metricBallsBoundedInput _) (ρ.boundedPathGermAccessInput hd)
    (ρ.localIntrinsicRationalDensityInput _) w hw hpos hU z

/-- SV-12.13 on the realization: both weighted buffered formulas (12.7). -/
theorem bridged_weighted_intrinsic_eq_buffered_limits (hd : 0 < d) (ρ : S11Realization d)
    (w : Space d → ℝ) (wn : ℕ → Space d → ℝ)
    (hw : Continuous w) (hwn : ∀ n, Continuous (wn n))
    (hpos : ∀ x, 0 < w x) (hposn : ∀ n x, 0 < wn n x)
    (hlimw : ∀ K : Set (Space d), IsCompact K → TendstoUniformlyOn wn w atTop K)
    {U : Set (Space d)} (hU : IsOpen U) (p q : Fin d → ℚ)
    (hp : HigherDimLFPP.ratPt p ∈ U) (hq : HigherDimLFPP.ratPt q ∈ U) :
    let W := (ρ.limit hd).weighted w (hw.comp (sv12_continuous_val (ρ.metric hd)
      (ρ.metricBallsBoundedInput hd))) hpos
    let Wn := fun n => (ρ.Dext n).weighted (wn n) ((hwn n).comp (ρ.continuous_Dext_val n))
      (hposn n)
    W.internal U (⟨HigherDimLFPP.ratPt p, hp⟩, ⟨HigherDimLFPP.ratPt q, hq⟩) =
      (⨅ V : BufferPolycube U (HigherDimLFPP.ratPt p) (HigherDimLFPP.ratPt q),
        liminf (bufferedIntrinsicCoordinate Wn U _ _ V) atTop) ∧
    W.internal U (⟨HigherDimLFPP.ratPt p, hp⟩, ⟨HigherDimLFPP.ratPt q, hq⟩) =
      (⨅ V : BufferPolycube U (HigherDimLFPP.ratPt p) (HigherDimLFPP.ratPt q),
        limsup (bufferedIntrinsicCoordinate Wn U _ _ V) atTop) :=
  weighted_intrinsic_eq_buffered_limits (ρ.metric hd) ρ.Dext (ρ.lengthMetricInput hd)
    (ρ.metricBallsBoundedInput hd) ρ.continuous_Dext_val ρ.Dext_isLength
    (ρ.epigraphConvergenceInput hd) (ρ.compactPathExtractionInput hd)
    (ρ.finitePathRecoveryInput hd) w wn hw hwn hpos hposn hlimw hU p q hp hq

/-- SV-12.14 on the realization: global weighted epigraph and rational convergence
under common two-sided weight bounds. No remaining input (the cube-coordinate input of
`weighted_epigraph_tendsto` is replaced by (12.4) of the realization). -/
theorem bridged_weighted_epigraph_tendsto (hd : 0 < d) (ρ : S11Realization d)
    (w : Space d → ℝ) (wn : ℕ → Space d → ℝ)
    (hw : Continuous w) (hwn : ∀ n, Continuous (wn n))
    (hlimw : ∀ K : Set (Space d), IsCompact K → TendstoUniformlyOn wn w atTop K)
    (m M : ℝ) (hm : 0 < m)
    (hwnbounds : ∀ n x, m ≤ wn n x ∧ wn n x ≤ M)
    (hwbounds : ∀ x, m ≤ w x ∧ w x ≤ M) :
    let hpos := fun x => hm.trans_le (hwbounds x).1
    let hposn := fun n x => hm.trans_le (hwnbounds n x).1
    let W := (ρ.limit hd).weighted w (hw.comp (sv12_continuous_val (ρ.metric hd)
      (ρ.metricBallsBoundedInput hd))) hpos
    let Wn := fun n => (ρ.Dext n).weighted (wn n) ((hwn n).comp (ρ.continuous_Dext_val n))
      (hposn n)
    EpigraphConvergenceInput Wn W ∧
      ∀ p q : Fin d → ℚ,
        Tendsto (fun n => Wn n (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q)) atTop
          (𝓝 (W (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q))) ∧
        W (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q) < ⊤ := by
  let D := ρ.metric hd
  let hpos := fun x => hm.trans_le (hwbounds x).1
  let hposn := fun n x => hm.trans_le (hwnbounds n x).1
  have hb := ρ.metricBallsBoundedInput hd
  have hval := sv12_continuous_val D hb
  have hvaln := ρ.continuous_Dext_val
  let W := D.toExtMetric.weighted w (hw.comp hval) hpos
  let Wn := fun n => (ρ.Dext n).weighted (wn n) ((hwn n).comp (hvaln n)) (hposn n)
  have hW : LengthMetricInput W := D.toExtMetric.weighted_isLength w (hw.comp hval) hpos
  have hWn (n : ℕ) : LengthMetricInput (Wn n) :=
    (ρ.Dext n).weighted_isLength (wn n) ((hwn n).comp (hvaln n)) (hposn n)
  have hWextract : CompactPathExtractionInput Wn W :=
    weighted_compactPathExtraction D ρ.Dext (ρ.lengthMetricInput hd) hb hvaln
      (ρ.epigraphConvergenceInput hd) (ρ.compactPathExtractionInput hd) w wn hw hwn hpos
      hposn hlimw
  have hWrec : FinitePathRecoveryInput Wn W :=
    weighted_finitePathRecovery D ρ.Dext hb hvaln ρ.Dext_isLength
      (ρ.epigraphConvergenceInput hd) (ρ.finitePathRecoveryInput hd) w wn hw hwn hpos hposn
      hlimw
  have hWconf : BoundedCostConfinementInput Wn := weighted_boundedCostConfinement ρ.Dext hvaln
    ρ.boundedCostConfinementInput wn hwn hposn hm (fun n x => (hwnbounds n x).1)
  refine ⟨epigraphConvergenceInput_of_path_limits Wn W hW hWn hWextract hWconf hWrec, ?_⟩
  intro p q
  refine ⟨rational_evaluation_tendsto_of_path_limits Wn W hW hWn hWextract hWconf hWrec p q, ?_⟩
  have hDfin : D.toExtMetric.FiniteDist (HigherDimLFPP.ratPt p) (HigherDimLFPP.ratPt q) :=
    (ρ.rational_pairs hd p q).1
  exact (D.toExtMetric.finiteDist_weighted_iff (ρ.lengthMetricInput hd) w (hw.comp hval)
    hpos _ _).mpr hDfin

end PositiveQMetric

#print axioms PositiveQMetric.bridged_intrinsic_lt_top_of_nonsingular
#print axioms PositiveQMetric.bridged_lowerSemicontinuous_intrinsic
#print axioms PositiveQMetric.bridged_intrinsic_eq_rationalEnvelope
#print axioms PositiveQMetric.bridged_intrinsic_eq_iInf_liminf_buffer
#print axioms PositiveQMetric.bridged_intrinsic_eq_iInf_limsup_buffer
#print axioms PositiveQMetric.bridged_weighted_isLength
#print axioms PositiveQMetric.bridged_weighted_comp
#print axioms PositiveQMetric.bridged_nonsingular_weighted_iff
#print axioms PositiveQMetric.bridged_metricContinuous_of_finiteVariation
#print axioms PositiveQMetric.bridged_weighted_length_le_liminf_of_uniformly
#print axioms PositiveQMetric.bridged_exists_weighted_recovery
#print axioms PositiveQMetric.bridged_lowerSemicontinuous_weighted_intrinsic
#print axioms PositiveQMetric.bridged_weighted_intrinsic_eq_rationalEnvelope
#print axioms PositiveQMetric.bridged_weighted_intrinsic_eq_buffered_limits
#print axioms PositiveQMetric.bridged_weighted_epigraph_tendsto
