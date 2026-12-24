import StrongConfluence.LocMain
import StrongConfluence.LemUse
import StrongConfluence.RecUse

/-!
# Locality of the normalised metric, corollaries

* `setDist_local`: `e^{-ξ(h,ρ_U)}(wD)^{[F]}(A,B)`, `A, B ⊆ F` compact, is almost surely a function of the field on `U` modulo constants; `cross_local`: the crossing cost of a closed shell in `U`.
* `isLocal_shSucc`: success of a shell is an event of the field on every open `U` which contains the closed shell. The null-measurability of the event is a hypothesis (`SucProb` supplies it).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric hiding Test
open NonposCharge
open AllChargeCovariance hiding intDist
open StrongConfluence.Nrm StrongConfluence.Lfp StrongConfluence.Lem
open scoped ENNReal

namespace StrongConfluence.Loc

variable {d : ℕ} {ξ q : ℝ} {ρ ρU : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Dist (Space d)}

theorem setDist_local (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {U F A B : Set (Space d)} (hU : IsOpen U) (hF : IsCompact F) (hFU : F ⊆ U) (hA : IsCompact A) (hB : IsCompact B) (hAF : A ⊆ F) (hBF : B ⊆ F)
    (hρ : tsupport ρU.toFun ⊆ U) {w : Space d → ℝ} (hw : Continuous w) (hpos : ∀ x, 0 < w x) (hh : IsWholeSpaceField h P) :
    ∃ G : Ω → ℝ≥0∞, Measurable[restrictionSigma h U] G ∧ ∀ᵐ ω ∂P, intSetDist (weylMet (cmet ξ ρ D ρU (h ω)).toExtMetric w) F A B = G ω := by
  let F' : Closeds (Space d) := ⟨F, hF.isClosed⟩
  obtain ⟨G, h1, h2⟩ := code_local (F := F') hd hD hU hF hFU hρ hw hpos hh
  refine ⟨_, (measurable_infOn (isCompact_pair F' hA hB)).comp h1, ?_⟩
  filter_upwards [h2, (as_good hD).field inv_good P h hh] with ω h3 h4
  have h5 : Good (cmet ξ ρ D ρU (h ω)) := (inv_good.repin _ _).2 h4
  change _ = ⨅ x ∈ _, G ω x
  rw [← h3]
  refine setDist_code (F := F') hAF hBF fun x => ?_
  have h6 := code_apply_exp (F := F') hF h5.regular (lg hw hpos) x
  rwa [show (fun x => Real.exp (lg hw hpos x)) = w from funext fun x => Real.exp_log (hpos x)] at h6

/-- the crossing cost of the closed shell `z + rA(a,b) ⊆ U`, normalised in `U` -/
theorem cross_local (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {U : Set (Space d)} (hU : IsOpen U) (z : Space d) {r a b : ℝ} (hr : 0 < r) (hab : a ≤ b) (hsub : cshl z r a b ⊆ U)
    (hρ : tsupport ρU.toFun ⊆ U) (hh : IsWholeSpaceField h P) :
    ∃ G : Ω → ℝ≥0∞, Measurable[restrictionSigma h U] G ∧ ∀ᵐ ω ∂P, Tkt.shCross (cmet ξ ρ D ρU (h ω)).toExtMetric z r a b = G ω := by
  have hC := fun a b => isCompact_cshl z r a b
  obtain ⟨G, h2, h3⟩ := setDist_local hd hD hU (hC a b) hsub (hC a a) (hC b b) (cshl_mono z hr.le le_rfl hab) (cshl_mono z hr.le hab le_rfl) hρ (w := fun _ => 1) continuous_const (fun _ => one_pos) hh
  refine ⟨G, h2, ?_⟩
  filter_upwards [h3, (as_good hD).field inv_good P h hh] with ω h4 h5
  have h6 : Good (cmet ξ ρ D ρU (h ω)) := (inv_good.repin _ _).2 h5
  rw [← h4]
  exact iInf_congr fun x => iInf_congr fun _ => iInf_congr fun y => iInf_congr fun _ => (intDist_congr (Tkt.inMet_weylMet_of_eq_one h6.regular continuous_const (fun _ => one_pos) fun _ _ => rfl) x y).symm

/-- **Success of a shell is an event of the field on every open `U` which contains the closed shell** (the successful shells, part (a)). -/
theorem isLocal_shSucc (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {U : Set (Space d)} (hU : IsOpen U) (z : Space d) (r a b C : ℝ) (hsub : cshl z r a b ⊆ U)
    (hm : NullMeasurableSet {g | Tkt.ShSucc (nrm ξ ρ D g).toExtMetric z r a b C} (law ρ)) (hh : IsWholeSpaceField h P) :
    Mny.IsLocal P h U {ω | Tkt.ShSucc (nrm ξ ρ D (h ω)).toExtMetric z r a b C} := by
  refine isLocal_nrm (Q := fun M => Tkt.ShSucc M.toExtMetric z r a b C) hd hD (isCompact_cshl z r a b) hU hsub Subset.rfl (fun M M' _ _ e h => ?_) (fun M M' c hc h1 h2 => ?_) hm hh
  · have h1 := (Tkt.succ_inMet_iff (D := M.toExtMetric) (C := C) (Subset.rfl : cshl z r a b ⊆ cshl z r a b) (shl_subset_cshl z r a b)).2 h
    rw [e] at h1
    exact (Tkt.succ_inMet_iff Subset.rfl (shl_subset_cshl z r a b)).1 h1
  · have e : M'.toExtMetric = smulMet ⟨c, hc⟩ M.toExtMetric := ExtMetric.ext fun p => (h1 p).trans (smulMet_apply ⟨c, hc⟩ M.toExtMetric p.1 p.2).symm
    change Tkt.ShSucc M'.toExtMetric z r a b C
    rw [e]; exact Tkt.succ_smulMet_iff.2 h2

end StrongConfluence.Loc
