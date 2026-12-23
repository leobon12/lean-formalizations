import NonposCharge.Proofs.S09Loc
import PositiveQMetric.S04.PathApproximation
import PositiveQMetric.S11.FlatEvents

/-!
# Lemma 9.3 (`lem:pathmetric`), parts (a) and (c)

`D_f` is the Euclidean metric with the weight `e^{ξf}` (`pathMet_eq_weylMet`), so both parts follow from Lemma 9.2(d) for the Euclidean metric.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- The weight `e^{ξf}`. -/
def expW (ξ : ℝ) (f : C(Space d, ℝ)) (x : Space d) : ℝ := Real.exp (ξ * f x)

theorem continuous_expW (ξ : ℝ) (f : C(Space d, ℝ)) : Continuous (expW ξ f) :=
  Real.continuous_exp.comp (continuous_const.mul f.continuous)

theorem expW_pos (ξ : ℝ) (f : C(Space d, ℝ)) (x : Space d) : 0 < expW ξ f x := Real.exp_pos _

theorem eucl_isLocallyRegular : IsLocallyRegular (S04.euclideanExtMetric d) where
  isLength := by
    have h : S04.euclideanExtMetric d = pathMet 0 0 := by
      refine ExtMetric.ext fun p => ?_
      have h1 : pathMet 0 0 p = ENNReal.ofReal ‖p.2 - p.1‖ := by
        rw [← S11.fieldLfpp_zero 0 p.1 p.2]; rfl
      rw [h1, ← dist_eq_norm, dist_comm]
      exact edist_dist p.1 p.2
    rw [h]
    exact pathMet_isLength 0 0
  escape_pos V _ ϱ hϱ := by
    refine (ENNReal.ofReal_pos.2 hϱ).trans_le (le_iInf₂ fun x _ => le_iInf₂ fun y hy => ?_)
    change _ ≤ edist x y
    rw [edist_comm, edist_dist]
    exact ENNReal.ofReal_le_ofReal (le_dist_of_notMem_obox hy)
  lsc_below V _ := ⟨⊤, ENNReal.zero_lt_top, fun x y x₀ y₀ _ _ _ _ hx hy _ =>
    ((continuous_edist.tendsto (x₀, y₀)).comp (hx.prodMk_nhds hy)).liminf_eq.ge⟩

theorem pathMet_eq_weylMet (ξ : ℝ) (f : C(Space d, ℝ)) : pathMet ξ f = weylMet (S04.euclideanExtMetric d) (expW ξ f) := by
  rw [weylMet_eq ((continuous_expW ξ f).comp S04.continuous_euclidean_val) (expW_pos ξ f)]
  refine ExtMetric.ext fun p => ?_
  rw [ExtMetric.weighted_apply, pathMet_apply ξ f p.1 p.2]
  exact S04.weightedDistanceIn_eq_euclidean_weightedDistOn ξ f isOpen_univ p.1 p.2

theorem pathMet_isLocallyRegular (ξ : ℝ) (f : C(Space d, ℝ)) : IsLocallyRegular (pathMet ξ f) := by
  rw [pathMet_eq_weylMet]
  exact weylMet_isLocallyRegular eucl_isLocallyRegular (continuous_expW ξ f) (expW_pos ξ f)

theorem pathMet_continuous (ξ : ℝ) (f : C(Space d, ℝ)) : Continuous fun p : Space d × Space d => pathMet ξ f p := by
  have h := continuous_weightedDistanceIn_univ ξ f.continuous
  exact (funext fun p => (pathMet_apply ξ f p.1 p.2).symm : _ = fun p : Space d × Space d => pathMet ξ f p) ▸ h

theorem pathMet_lt_top (ξ : ℝ) (f : C(Space d, ℝ)) (p : Space d × Space d) : pathMet ξ f p < ∞ := ENNReal.ofReal_lt_top

theorem pathMet_isCurve_iff (ξ : ℝ) (f : C(Space d, ℝ)) (P : ℝ → Space d) (a b : ℝ) :
    (pathMet ξ f).IsCurve P a b ↔ a ≤ b ∧ ContinuousOn P (Icc a b) := by
  refine ⟨fun h => ⟨h.1, isCurve_continuousOn (pathMet_isLocallyRegular ξ f) h⟩, fun h => ⟨h.1, ?_⟩⟩
  have hc : Continuous (pathMet ξ f).pt := by
    refine continuous_iff_continuousAt.2 fun x => EMetric.tendsto_nhds.2 fun ε hε => ?_
    have h1 : Tendsto (fun y => pathMet ξ f (y, x)) (𝓝 x) (𝓝 (pathMet ξ f (x, x))) :=
      ((pathMet_continuous ξ f).comp (continuous_id.prodMk continuous_const)).tendsto x
    rw [ExtMetric.self] at h1
    exact h1.eventually (gt_mem_nhds hε)
  exact hc.comp_continuousOn h.2

/-- The `D_f`-length of a continuous path is its Euclidean weighted length. -/
theorem pathMet_len (ξ : ℝ) (f : C(Space d, ℝ)) {P : ℝ → Space d} {a b : ℝ} (hP : ContinuousOn P (Icc a b)) :
    (pathMet ξ f).len P a b = HigherDimLQGMetric.weightedLength (expW ξ f) P a b := by
  rw [pathMet_eq_weylMet, weylMet_eq ((continuous_expW ξ f).comp S04.continuous_euclidean_val) (expW_pos ξ f),
    ExtMetric.len_weighted _ _ _ _ (S04.continuous_euclidean_pt.comp_continuousOn hP)]
  exact S04.euclidean_weightedLen _ _ _ _

theorem pathMet_len_ne_top (ξ : ℝ) (f : C(Space d, ℝ)) {P : ℝ → Space d} {a b : ℝ} (hab : a ≤ b)
    (hP : ContinuousOn P (Icc a b)) : (pathMet ξ f).len P a b ≠ ∞ ↔ curveLength P a b ≠ ∞ := by
  rw [pathMet_len ξ f hP]
  have hc := (continuous_expW ξ f).comp_continuousOn hP
  constructor
  · intro h hL
    obtain ⟨s₀, -, hs₀⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) hc
    exact h (weightedLength_eq_top (expW_pos ξ f _) hab (fun s hs => hs₀ hs) hL)
  · intro hL
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
    exact weightedLength_ne_top (fun s hs => hM ⟨s, hs, rfl⟩) hL

theorem pathMet_add (ξ : ℝ) (f g : C(Space d, ℝ)) :
    pathMet ξ (f + g) = weylMet (pathMet ξ f) fun x => Real.exp (ξ * g x) := by
  have h := weylMet_weylMet (D := S04.euclideanExtMetric d) eucl_isLocallyRegular (continuous_expW ξ f) (expW_pos ξ f)
    (continuous_expW ξ g) (expW_pos ξ g)
  rw [← pathMet_eq_weylMet] at h
  refine Eq.trans ?_ h.symm
  rw [pathMet_eq_weylMet]
  congr 1
  funext x
  simp only [expW, ContinuousMap.add_apply]
  rw [← Real.exp_add]; congr 1; ring

end NonposCharge.Proofs
