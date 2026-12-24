import AlmostSureLFPP.RulObs
import AlmostSureLFPP.DirShift
import AlmostSureLFPP.DirWeyl
import AlmostSureLFPP.NzrMetric
import StrongConfluence.PlaneCoord
import StrongConfluence.LfpAlg
import LQGMetric.Papers.DFGPS.L2_17CoreB
import LQGMetric.Papers.DFGPS.T12P6B
import HigherDimLQGMetric.WNSplit.LawUnique
import SupercriticalLQGUniqueness.Frozen.TranslateDist

/-!
# Step C12, fifth part: the fields on `ℂ` and on `ℝ²`

* `back`: the inverse of `toPlane`; `decomp`: a whole-plane GFF plus a continuous function is `toPlane (h₀ + f)` with `h₀` the normalized field on `ℝ²`.
* `pert`: the approximations of `g + f` are those of `g` plus `f` up to errors which tend to `0` locally uniformly; `fl_local`: on compact subsets of `U` they depend only on `g|_U`, for `n` large; `fl_translate`.
* `obs_translate`: the lower limits of internal distances under translations.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs LQGMetric.MetricGeometry
open HigherDimLQGMetric (IsNormalizedLGF IsWholeSpaceLGF ofCont addFun)
open scoped ENNReal

namespace AlmostSureLFPP.Rul
open Skel

/-! ### The field on `ℝ²` of a field on `ℂ` -/

def back (g : LQGMetric.DistC) : Distribution 2 := g.comp ST.pullTest

theorem toPlane_back (g : LQGMetric.DistC) : toPlane (back g) = g := by
  ext χ; exact congrArg g (ST.pullTest_pushTest χ)

theorem back_toPlane (g : Distribution 2) : back (toPlane g) = g := ST.toPlane_bijective.1 (toPlane_back _)

theorem measurable_back : Measurable back :=
  HigherDimLQGMetric.measurable_distOn_iff.2 fun φ => LQGMetric.measurable_distOn_apply (ST.pullTest φ)

/-- the function on `ℝ²` of a function on `ℂ` -/
def bk (f : C(ℂ, ℝ)) : C(Space 2, ℝ) := f.comp ⟨planeIso.symm, planeIso.symm.continuous⟩

theorem bk_comp (f : C(ℂ, ℝ)) : (bk f).comp ⟨planeIso, planeIso.continuous⟩ = f := by
  ext z; change f (planeIso.symm (planeIso z)) = f z; rw [planeIso.symm_apply_apply]

theorem back_addFun (g : LQGMetric.DistC) (f : C(ℂ, ℝ)) : back (LQGMetric.addFun g f) = addFun (back g) (bk f) := by
  refine ST.toPlane_bijective.1 ?_
  rw [Dir.toPlane_addFun, toPlane_back, toPlane_back, bk_comp]

/-- **decomposition of a field on `ℂ`** -/
theorem decomp {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → LQGMetric.DistC} (hh : LQGMetric.IsGFFPlusCont h P) :
    ∃ (h₀ : Ω → Distribution 2) (f : Ω → C(Space 2, ℝ)), IsNormalizedLGF h₀ P ∧ ∀ ω, back (h ω) = addFun (h₀ ω) (f ω) := by
  obtain ⟨k, g, hk, -, hg⟩ := LQGMetric.DFGPS.T12.isGFFPlusCont_decomp hh
  have h1 : AllChargeCovariance.IsWholeSpaceField k P := (AllChargeCovariance.ST.isWholeSpaceField_iff_GFF _ _).2 hk.1
  have h2 := StrongConfluence.Plane.isWholeSpaceField_rot StrongConfluence.Plane.measurePreserving_toSpace_symm h1
  have e : ∀ ω, StrongConfluence.Plane.rot StrongConfluence.Plane.toSpace.symm (k ω) = back (k ω) := fun ω => by
    ext χ
    exact congrArg (k ω) (by ext y; rfl)
  simp only [e] at h2
  have h3 : IsWholeSpaceLGF (fun ω => back (k ω)) P := (AllChargeCovariance.ST.isWholeSpaceField_iff_LGF _ _).1 h2
  have h4 := (h3.wns_normalize le_rfl).1
  refine ⟨_, fun ω => ContinuousMap.const _ (HigherDimLQGMetric.sphereAvg (back (k ω)) 1 0) + bk (g ω), h4, fun ω => ?_⟩
  rw [hg ω, back_addFun, HigherDimLQGMetric.addConst, Dir.addFun_add]
  congr 1
  ext x
  simp

/-! ### The approximations -/

/-- the normalized mollified fields -/
def fl (ψ : ℝ) (κ : ℕ → Mollifier 2) (v b : ℕ → ℝ) (n : ℕ) (g : Distribution 2) : C(Space 2, ℝ) := nfld ψ (b n) (mollifiedField (κ n) (dep (v n)) g)

variable {ψ : ℝ} {κ : ℕ → Mollifier 2} {ρ v b : ℕ → ℝ}

theorem measurable_fl (n : ℕ) : Measurable (fl ψ κ v b n) := (measurable_mollifiedField (κ n) (dep (v n))).sub_const _

theorem pert (hκ : ∀ n, tsupport (κ n).1 ⊆ Metric.closedBall 0 (ρ n)) (hρ : Tendsto (fun n => ρ n * (2 : ℝ) ^ (-v n)) atTop (𝓝 0)) (g : Distribution 2) (f : C(Space 2, ℝ)) :
    Pert (fun n => fl ψ κ v b n g) (fun n => fl ψ κ v b n (addFun g f)) f := by
  intro K hK η hη
  have hK' : IsCompact (Metric.cthickening 1 K) := hK.cthickening
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 (hK'.uniformContinuousOn_of_continuous f.continuous.continuousOn) η hη
  filter_upwards [hρ.eventually (gt_mem_nhds (lt_min hδ one_pos))] with n hn x hx
  have h1 : fl ψ κ v b n (addFun g f) x - fl ψ κ v b n g x - f x = mollify (κ n) (dep (v n)) (ofCont f) x - f x := by
    change (mollify (κ n) (dep (v n)) (addFun g f) x - _) - (mollify (κ n) (dep (v n)) g x - _) - f x = _
    rw [mollify_addFun]; ring
  change |fl ψ κ v b n (addFun g f) x - fl ψ κ v b n g x - f x| ≤ η
  rw [h1]
  refine Dir.abs_mollify_sub_le' _ _ f x fun w hw => ?_
  have h2 : ‖w‖ ≤ ρ n := by simpa using hκ n hw
  have h3 : dist (x - (dep (v n)).1 • w) x < min δ 1 := by
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (dep (v n)).2.le]
    refine lt_of_le_of_lt ?_ hn
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h2 (dep (v n)).2.le
  exact (h _ (Metric.mem_cthickening_of_dist_le _ x 1 K hx (h3.le.trans (min_le_right _ _))) x (Metric.self_subset_cthickening _ hx) (h3.trans_le (min_le_left _ _))).le

/-- **locality** -/
theorem fl_local (hκ : ∀ n, tsupport (κ n).1 ⊆ Metric.closedBall 0 (ρ n)) (hρ : Tendsto (fun n => ρ n * (2 : ℝ) ^ (-v n)) atTop (𝓝 0)) {U : Opens ℂ} {g g' : LQGMetric.DistC} (h : LQGMetric.restrictTo U g = LQGMetric.restrictTo U g')
    {K : Set (Space 2)} (hK : IsCompact K) (hKU : K ⊆ planeIso '' (U : Set ℂ)) : ∀ᶠ n in atTop, ∀ x ∈ K, fl ψ κ v b n (back g) x = fl ψ κ v b n (back g') x := by
  have hU : IsOpen (planeIso '' (U : Set ℂ)) := planeIso.toHomeomorph.isOpenMap _ U.isOpen
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  filter_upwards [hρ.eventually (gt_mem_nhds hδ)] with n hn x hx
  have h1 : g (ST.pullTest (mollifierTest (κ n) (dep (v n)) x)) = g' (ST.pullTest (mollifierTest (κ n) (dep (v n)) x)) := by
    refine LQGMetric.DFGPS.L217.apply_eq_of_restrictTo_eq h _ ?_
    have hc : IsClosed (planeIso.symm '' Metric.closedBall x δ) := planeIso.symm.toHomeomorph.isClosedMap _ Metric.isClosed_closedBall
    have hs : Function.support (ST.pullTest (mollifierTest (κ n) (dep (v n)) x) : ℂ → ℝ) ⊆ planeIso.symm '' Metric.closedBall x δ := fun y hy => by
      refine ⟨planeIso y, ?_, planeIso.symm_apply_apply y⟩
      have h2 : (mollifierTest (κ n) (dep (v n)) x) (planeIso y) ≠ 0 := hy
      rw [mollifierTest_apply] at h2
      have h3 := hκ n (subset_tsupport _ (right_ne_zero_of_mul h2))
      have hp := (dep (v n)).2
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (dep (v n)).2.le, inv_mul_le_iff₀ hp] at h3
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
      refine h3.trans ((le_of_eq (mul_comm _ _)).trans hn.le)
    refine (closure_minimal hs hc).trans ?_
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨u, hu, hu'⟩ := hδU (Metric.mem_cthickening_of_dist_le y x δ K hx hy)
      rw [← hu', planeIso.symm_apply_apply]; exact hu
  change mollify _ _ (back g) x - _ = mollify _ _ (back g') x - _
  exact congrArg (· - _) h1

theorem fl_translate (n : ℕ) (z : ℂ) (g : LQGMetric.DistC) (x : Space 2) : fl ψ κ v b n (back (SupercriticalLQGUniqueness.translateDist z g)) x = fl ψ κ v b n (back g) (x + planeIso z) := by
  have h1 : SupercriticalLQGUniqueness.testTranslate z (ST.pullTest (mollifierTest (κ n) (dep (v n)) x)) = ST.pullTest (mollifierTest (κ n) (dep (v n)) (x + planeIso z)) := by
    ext y
    change mollifierTest (κ n) (dep (v n)) x (planeIso (y - z)) = mollifierTest (κ n) (dep (v n)) (x + planeIso z) (planeIso y)
    rw [mollifierTest_apply, mollifierTest_apply, map_sub]
    congr 3; abel
  exact congrArg (fun t => g t - _) h1

/-! ### Translations of path metrics -/

section
variable {d : ℕ}

theorem lfpp_translate_le (ψ : ℝ) (w : Space d) {φ φ' : C(Space d, ℝ)} (h : ∀ x, φ' x = φ (x + w)) (x y : Space d) : StrongConfluence.lfpp ψ φ (x + w, y + w) ≤ StrongConfluence.lfpp ψ φ' (x, y) := by
  refine NonposCharge.le_weyl fun Q a b hP hL ha hb => ?_
  let e : (StrongConfluence.eucl (Space d)).Space → (StrongConfluence.eucl (Space d)).Space := fun u => (StrongConfluence.eucl (Space d)).pt ((StrongConfluence.eucl (Space d)).val u + w)
  have he : Isometry e := fun u u' => edist_add_right _ _ w
  have hP' : (StrongConfluence.eucl (Space d)).IsCurve (fun t => Q t + w) a b := ⟨hP.1, he.continuous.comp_continuousOn hP.2⟩
  have hL0 : (StrongConfluence.eucl (Space d)).len (fun t => Q t + w) a b = (StrongConfluence.eucl (Space d)).len Q a b := by
    unfold ExtMetric.len curveLength
    simp only [eVariationOn]
    exact iSup_congr fun p => Finset.sum_congr rfl fun i _ => he.edist_eq _ _
  have hL' : (StrongConfluence.eucl (Space d)).len (fun t => Q t + w) a b ≠ ∞ := hL0 ▸ hL
  have h1 := NonposCharge.weyl_le (StrongConfluence.eucl (Space d)) (fun x => Real.exp (ψ * φ x)) hP' hL'
  simp only at ha hb
  rw [ha, hb] at h1
  refine h1.trans (le_of_eq ?_)
  unfold arcIntegral
  rw [show curveArclengthMeasure ((StrongConfluence.eucl (Space d)).pt ∘ fun t => Q t + w) hP'.1 hP'.2 hL' = curveArclengthMeasure ((StrongConfluence.eucl (Space d)).pt ∘ Q) hP.1 hP.2 hL from
    StrongConfluence.Plane.arclengthMeasure_comp he _ hP.1 hP.2 hL hP'.2 hL']
  refine lintegral_congr fun t => ?_
  simp only [h]

theorem pathMet_translate (ψ : ℝ) (w : Space d) {φ φ' : C(Space d, ℝ)} (h : ∀ x, φ' x = φ (x + w)) (x y : Space d) : pathMet ψ φ' (x, y) = pathMet ψ φ (x + w, y + w) := by
  have e : ∀ (φ : C(Space d, ℝ)) x y, pathMet ψ φ (x, y) = StrongConfluence.lfpp ψ φ (x, y) := fun φ x y => (pathMet_apply ψ φ x y).trans (StrongConfluence.Lfp.lfpp_eq_lib ψ φ x y).symm
  rw [e, e]
  refine le_antisymm ?_ (lfpp_translate_le ψ w h x y)
  have h1 := lfpp_translate_le ψ (-w) (φ := φ') (φ' := φ) (fun x => by rw [h, neg_add_cancel_right]) (x + w) (y + w)
  rwa [add_neg_cancel_right, add_neg_cancel_right] at h1

theorem intDist_translate {T T' : ExtMetric (Space d)} (w : Space d) (h : ∀ x y, T' (x, y) = T (x + w, y + w)) (V : Set (Space d)) (x y : Space d) : intDist T' V x y = intDist T ((· + w) '' V) (x + w) (y + w) := by
  let e : T'.Space ≃ T.Space := (Equiv.addRight w : Space d ≃ Space d)
  have h1 := internalEDist_image_of_edist_eq e one_ne_zero ENNReal.one_ne_top (fun a b => by rw [one_mul]; exact (h a b).symm) (T'.pt '' V) (T'.pt x) (T'.pt y)
  rw [one_mul] at h1
  unfold intDist
  rw [← h1]
  congr 1
  rw [image_image, image_image]
  rfl

theorem obs_translate {T T' : ℕ → ExtMetric (Space d)} (w : Space d) (h : ∀ n x y, T' n (x, y) = T n (x + w, y + w)) (V : Set (Space d)) (p : Space d × Space d) : obs T' V p = obs T ((· + w) '' V) (p.1 + w, p.2 + w) := by
  unfold obs
  refine iSup_congr fun k => ?_
  congr 1; funext n
  simp only [intDist_translate w (h n)]
  have hb : ∀ q : Space d × Space d, (q.1 + w, q.2 + w) ∈ Metric.ball (p.1 + w, p.2 + w) (1 / ((k : ℝ) + 1)) ↔ q ∈ Metric.ball p (1 / ((k : ℝ) + 1)) := fun q => by
    rw [Metric.mem_ball, Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]; simp only [dist_add_right]
  refine le_antisymm (le_iInf₂ fun q hq => ?_) (le_iInf₂ fun q hq => iInf₂_le_of_le (q.1 + w, q.2 + w) ((hb q).2 hq) le_rfl)
  refine iInf₂_le_of_le (q.1 - w, q.2 - w) ((hb _).1 (by simpa using hq)) ?_
  simp only [sub_add_cancel, le_refl]

theorem Exh.translate {V : ℕ → Set (Space d)} (hV : Exh univ V) (w : Space d) : Exh univ fun k => (· + w) '' V k where
  op k := (Homeomorph.addRight w).isOpenMap _ (hV.op k)
  cpt k := let ⟨S, h1, h2, _⟩ := hV.cpt k; ⟨(· + w) '' S, h1.image (by fun_prop), image_mono h2, subset_univ _⟩
  exh K hK _ := by
    obtain ⟨k, hk⟩ := hV.exh ((· - w) '' K) (hK.image (by fun_prop)) (subset_univ _)
    exact ⟨k, fun x hx => ⟨x - w, hk ⟨x, hx, rfl⟩, sub_add_cancel x w⟩⟩
end

end AlmostSureLFPP.Rul
