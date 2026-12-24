import AlmostSureLFPP.NzrPoint
import AllChargeCovariance.PlaneInternal
import NonposCharge.Proofs.S14Ax
import NonposCharge.Proofs.S16Crs
import NonposCharge.Proofs.S15EpiCross
import SupercriticalConformalCovariance.Domain.Sample
import SupercriticalLQGUniqueness.Uniqueness.Measurability.ClauseEvents.CompactSetDist

/-!
# The LQG metric `D_h` in every dimension `d ≥ 2`: the facts behind the medians

For `IsLQGMetric ψ q D`, `d ≥ 2`, every sign of `q`:
* `measurable_setDist`: `g ↦ D_g(A,B)` is Borel for compact `A`, `B`.
* `ae_continuous_val`: almost surely every `D_h`-continuous path is Euclidean continuous.
* `ae_exists_balls`: two disjoint balls in a connected open `U` contain points `x`, `y` with `D_h(x,y;U) < ∞`.
* `ae_intDist_lt_top`: if `q > 0` is the charge of page 1, then `D_h(x,y;U) < ∞` almost surely for deterministic `x ≠ y` in `U`.
* `exists_crossing`: a finite path from `{f ≤ s}` to `{f ≥ t}` contains a finite path from `{f = s}` to `{f = t}` in `{s ≤ f ≤ t}`.
-/

set_option autoImplicit false
open MeasureTheory Filter Topology Set TopologicalSpace
open PositiveQMetric NonposCharge AllChargeCovariance LQGMetric.MetricGeometry
open HigherDimLQGMetric (normLGFLaw IsNormalizedLGF)
open scoped ENNReal

namespace AlmostSureLFPP.Nzr

variable {d : ℕ}

/-! ### Paths between two levels of a function -/

theorem exists_crossing {D : ExtMetric (Space d)} (hD : Continuous D.val) {f : Space d → ℝ} (hf : Continuous f) {s t : ℝ} (hst : s < t) {U : Set (Space d)} {x y : Space d} (hx : f x ≤ s) (hy : t ≤ f y)
    (h : AllChargeCovariance.intDist D U x y < ∞) : ∃ x' y', f x' = s ∧ f y' = t ∧ AllChargeCovariance.intDist D (U ∩ f ⁻¹' Icc s t) x' y' < ∞ := by
  obtain ⟨γ, hγ⟩ := iInf_lt_iff.1 h
  set Q : ℝ → Space d := D.val ∘ γ.1.extend with hQd
  have hQ : Continuous Q := hD.comp γ.1.continuous_extend
  have hQ0 : Q 0 = x := by simp [hQd]
  have hQ1 : Q 1 = y := by simp [hQd]
  have hQU : ∀ r ∈ Icc (0 : ℝ) 1, Q r ∈ U := fun r hr => by
    obtain ⟨z, hz, he⟩ := γ.2 ⟨r, hr⟩
    have h1 : Q r = z := by simp only [hQd, Function.comp_apply, Path.extend_apply γ.1 hr, ← he]; rfl
    rw [h1]; exact hz
  have hφ : Continuous fun r => f (Q r) := hf.comp hQ
  -- the first time at the level `t`
  obtain ⟨b, ⟨hb, hbt⟩, hbm⟩ := (isCompact_Icc.inter_right (isClosed_le continuous_const hφ)).exists_isLeast ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa [hQ1] using hy⟩
  have hb' : f (Q b) = t := by
    obtain ⟨r, hr, hrt⟩ := intermediate_value_Icc hb.1 hφ.continuousOn ⟨by simpa only [hQ0] using hx.trans hst.le, hbt⟩
    have h1 : b ≤ r := hbm ⟨⟨hr.1, hr.2.trans hb.2⟩, hrt.ge⟩
    rw [le_antisymm h1 hr.2]; exact hrt
  -- the last time before `b` at the level `s`
  obtain ⟨a, ⟨ha, has⟩, ham⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := b)).inter_right (isClosed_le hφ continuous_const)).exists_isGreatest ⟨0, ⟨le_rfl, hb.1⟩, by simpa [hQ0] using hx⟩
  have ha' : f (Q a) = s := by
    obtain ⟨r, hr, hrs⟩ := intermediate_value_Icc ha.2 hφ.continuousOn ⟨has, by rw [hb']; exact hst.le⟩
    have h1 : r ≤ a := ham ⟨⟨ha.1.trans hr.1, hr.2⟩, hrs.le⟩
    rw [le_antisymm hr.1 h1]; exact hrs
  have hm : MapsTo Q (Icc a b) (U ∩ f ⁻¹' Icc s t) := fun r hr => by
    have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hr.1, hr.2.trans hb.2⟩
    refine ⟨hQU r hr1, ?_, ?_⟩
    · rcases hr.1.eq_or_lt with h1 | h1
      · rw [← h1]; exact ha'.ge
      · exact (not_le.1 fun h2 => h1.not_ge (ham ⟨⟨hr1.1, hr.2⟩, h2⟩)).le
    · rcases hr.2.eq_or_lt with h1 | h1
      · rw [h1]; exact hb'.le
      · exact (not_le.1 fun h2 => h1.not_ge (hbm ⟨hr1, h2⟩)).le
  refine ⟨Q a, Q b, ha', hb', ?_⟩
  refine (AllChargeCovariance.Plane.intDist_le_len D (P := Q) ⟨ha.2, γ.1.continuous_extend.continuousOn⟩ hm).trans_lt ?_
  exact (curveLength_mono (P := γ.1.extend) ha.1 hb.2).trans_lt hγ

/-! ### From `ℂ` to `ℝ²` -/

section Plane
open SupercriticalLQGUniqueness (IsStrongLQGMetric)

variable {D : LQGMetric.DistC → SupercriticalLQGUniqueness.LSCMetric}

/-- The image of an open set under `A⁻¹`, `A = planeIso`. -/
def pullOpen (U : Opens (Space 2)) : Opens ℂ := ⟨planeIso.symm '' U, planeIso.symm.toHomeomorph.isOpenMap _ U.isOpen⟩

theorem intDist_ofPlane (g : Distribution 2) (U : Set (Space 2)) (x y : Space 2) :
    AllChargeCovariance.intDist (ofPlane D g).toExtMetric U x y = AllChargeCovariance.intDist (LSCMetric.ofPlanar (D (toPlane g))).toExtMetric (planeIso.symm '' U) (planeIso.symm x) (planeIso.symm y) := by
  let e : (ofPlane D g).toExtMetric.Space ≃ (LSCMetric.ofPlanar (D (toPlane g))).toExtMetric.Space := planeIso.symm.toEquiv
  have h1 := internalEDist_image_of_edist_eq e one_ne_zero ENNReal.one_ne_top (fun a b => by rw [one_mul]; rfl) ((ofPlane D g).toExtMetric.pt '' U) ((ofPlane D g).toExtMetric.pt x) ((ofPlane D g).toExtMetric.pt y)
  rw [one_mul] at h1
  unfold AllChargeCovariance.intDist
  rw [← h1]
  congr 1
  rw [image_image, image_image]
  rfl

theorem setDist_ofPlane (g : Distribution 2) (A B : Set (Space 2)) :
    setDist (ofPlane D g) A B = SupercriticalLQGUniqueness.Uniqueness.OptimalConstants.Ratios.setDist (D (toPlane g)) (planeIso.symm '' A) (planeIso.symm '' B) := by
  unfold setDist SupercriticalLQGUniqueness.Uniqueness.OptimalConstants.Ratios.setDist
  simp only [iInf_image]
  rfl

theorem measurable_toPlane : Measurable toPlane :=
  LQGMetric.measurable_distOn_iff.2 fun φ => HigherDimLQGMetric.measurable_distOn_apply (pushTest φ)

theorem continuous_val_ofPlane {g : Distribution 2} (h : Continuous (SupercriticalConformalCovariance.Domain.forget (D (toPlane g)))) : Continuous (ofPlane D g).toExtMetric.val := by
  let e : (ofPlane D g).toExtMetric.Space → (D (toPlane g)).Space := planeIso.symm
  have he : Isometry e := fun a b => rfl
  have h1 : (ofPlane D g).toExtMetric.val = planeIso ∘ SupercriticalConformalCovariance.Domain.forget (D (toPlane g)) ∘ e := funext fun z => (planeIso.apply_symm_apply _).symm
  rw [h1]
  exact planeIso.continuous.comp (h.comp he.continuous)

end Plane

/-! ### The metric -/

variable {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)}

/-- `g ↦ D_g(A,B)` is Borel for compact sets. -/
theorem measurable_setDist (hD : IsLQGMetric ψ q D) {A B : Set (Space d)} (hA : IsCompact A) (hB : IsCompact B) : Measurable fun g => setDist (D g) A B := by
  cases hD with
  | plane _ hD =>
    simp only [setDist_ofPlane]
    exact (SupercriticalLQGUniqueness.Uniqueness.Measurability.ClauseEvents.measurable_setDist_compact _ _ (hA.image planeIso.symm.continuous) (hB.image planeIso.symm.continuous)).comp (hD.1.comp measurable_toPlane)
  | higher _ _ hD => exact (NonposCharge.Proofs.measurable_setDist hA hB).comp hD.strong.measurable

section AE
variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d)

/-- `D_h`-continuous paths are Euclidean continuous. -/
theorem ae_continuous_val (hD : IsLQGMetric ψ q D) (hh : IsNormalizedLGF h P) : ∀ᵐ ω ∂P, Continuous (D (h ω)).toExtMetric.val := by
  cases hD with
  | plane _ hD => exact (SupercriticalConformalCovariance.Domain.ae_sample_of_isGFFPlusCont hD P _ (ST.isGFFPlusCont_toPlane hh)).mono fun ω hω => continuous_val_ofPlane hω.1
  | higher hψ hd hD => exact (NonposCharge.Proofs.axioms_locallyRegular hd hψ hD.strong P h (ST.isLGFPlusCont_of_normalized hh)).mono fun _ h => h.continuous_val

/-- Two disjoint balls in a connected open set `U` contain points at finite distance in `U`, for every sign of the charge. -/
theorem ae_exists_balls (hD : IsLQGMetric ψ q D) (hh : IsNormalizedLGF h P) {U : Opens (Space d)} (hU : IsConnected (U : Set (Space d))) {z₁ z₂ : Space d} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h1 : Metric.closedBall z₁ r₁ ⊆ U) (h2 : Metric.closedBall z₂ r₂ ⊆ U) (h12 : Disjoint (Metric.closedBall z₁ r₁) (Metric.closedBall z₂ r₂)) :
    ∀ᵐ ω ∂P, ∃ x ∈ Metric.closedBall z₁ r₁, ∃ y ∈ Metric.closedBall z₂ r₂, AllChargeCovariance.intDist (D (h ω)).toExtMetric U x y < ∞ := by
  cases hD with
  | plane _ hD =>
    have hb : ∀ (z : Space 2) (r : ℝ), planeIso.symm '' Metric.closedBall z r = Metric.closedBall (planeIso.symm z) r := fun z r => planeIso.symm.image_closedBall z r
    have hc : ∀ (z : ℂ) {r : ℝ}, 0 < r → IsConnected (Metric.closedBall z r) ∧ (Metric.closedBall z r).Nontrivial := fun z r hr => by
      refine ⟨(convex_closedBall z r).isConnected ⟨z, Metric.mem_closedBall_self hr.le⟩, z, Metric.mem_closedBall_self hr.le, z + (r : ℂ), ?_, fun he => ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr.le]
      · have := left_eq_add.1 he; rw [Complex.ofReal_eq_zero] at this; exact hr.ne' this
    have h3 := hD.2.2.2.2.2 P _ (ST.isGFFPlusCont_toPlane hh) (pullOpen U) (hU.image _ planeIso.symm.continuous.continuousOn) _ _ (isCompact_closedBall (planeIso.symm z₁) r₁) (isCompact_closedBall (planeIso.symm z₂) r₂)
      (hc _ hr₁).1 (hc _ hr₂).1 (hc _ hr₁).2 (hc _ hr₂).2 (by rw [← hb]; exact image_mono h1) (by rw [← hb]; exact image_mono h2) (by rw [← hb, ← hb]; exact (disjoint_image_iff planeIso.symm.injective).2 h12)
    filter_upwards [h3] with ω hω
    unfold SupercriticalLQGUniqueness.LSCMetric.internalSetDist at hω
    simp only [iInf_lt_iff] at hω
    obtain ⟨u, hu, v, hv, huv⟩ := hω
    have hu' : (u : ℂ) ∈ Metric.closedBall (planeIso.symm z₁) r₁ := hu
    have hv' : (v : ℂ) ∈ Metric.closedBall (planeIso.symm z₂) r₂ := hv
    rw [← hb] at hu' hv'
    obtain ⟨x, hx, hxu⟩ := hu'
    obtain ⟨y, hy, hyv⟩ := hv'
    refine ⟨x, hx, y, hy, ?_⟩
    rw [intDist_ofPlane, hxu, hyv]
    rw [← LSCMetric.ofPlanar_internal] at huv
    exact huv
  | higher _ hd hD =>
    filter_upwards [hD.strong.ball_finite P h (ST.isLGFPlusCont_of_normalized hh) U hU z₁ z₂ r₁ r₂ hr₁ hr₂ h1 h2 h12] with ω hω
    simp only [iInf_lt_iff] at hω
    obtain ⟨x, hx, y, hy, hxy⟩ := hω
    exact ⟨x, hx, y, hy, hxy⟩

/-- **At positive charge deterministic points have a finite distance** in each connected open set which contains them. -/
theorem ae_intDist_lt_top (h3 : ChargeEq d) (h2 : ChargePlane) (hψ : 0 < ψ) (ϱ : Mollifier d) {a : ℝ} (ha : 0 < a) (ha' : a < 1 / (100 * √d)) (hq : 0 < lfppCharge ψ ϱ a) (hD : IsLQGMetric ψ (lfppCharge ψ ϱ a) D)
    (hh : IsNormalizedLGF h P) {U : Opens (Space d)} (hU : IsConnected (U : Set (Space d))) {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) :
    ∀ᵐ ω ∂P, AllChargeCovariance.intDist (D (h ω)).toExtMetric U x y < ∞ := by
  rcases lt_or_ge d 3 with hd | hd
  · cases hD with
    | higher _ hd' _ => omega
    | plane hψ' hD =>
      have h4 := ae_internal_lt_top_plane (h2 hψ' ϱ ha ha').1 hD (U := pullOpen U) (hU.image _ planeIso.symm.continuous.continuousOn) ⟨_, mem_image_of_mem _ hx⟩ ⟨_, mem_image_of_mem _ hy⟩
        (fun he => hxy (planeIso.symm.injective he)) P _ (ST.isWholePlaneGFF_toPlane hh.1)
      filter_upwards [h4] with ω hω
      rw [← LSCMetric.ofPlanar_internal] at hω
      rw [intDist_ofPlane]
      exact hω
  · obtain ⟨K⟩ := nonempty_noiseKernel (d := d) (by omega)
    rw [h3 hd hψ ϱ ha ha' K] at hD hq
    cases hD with
    | plane _ _ => omega
    | higher _ _ hD => exact ae_intDist_lt_top_higher hd K hψ hq hD hU hx hy P h hh

end AE

end AlmostSureLFPP.Nzr
