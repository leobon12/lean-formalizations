import AlmostSureLFPP.RulVal
import AlmostSureLFPP.RulLaw
import AlmostSureLFPP.SkelC7
import AlmostSureLFPP.ShlMain
import AlmostSureLFPP.DirDense
import StrongConfluence.SucScales
import SupercriticalLQGUniqueness.B2.WeakStrong.Field

/-!
# Step C12: the rule in the plane

`small_ae`: small contact shells of `D` around all points (`StrongConfluence.Suc.enclosed`). `good_ae`: `Good` holds for almost every normalized field, on every probability space. `main : StC12`, without hypotheses.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF normLGFLaw ofCont addFun addConst)
open StrongConfluence (IsExponentialMetric PinDensity lfppEpi)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Rul
open Skel Lcz

/-- **small contact shells of `D` around all points**, one constant -/
theorem small_ae {ψ q : ℝ} {D : Distribution 2 → LSCMetric (Space 2)} (hD : IsLQGMetric ψ q D) :
    ∃ C, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution 2), IsNormalizedLGF h P → ∀ᵐ ω ∂P, Small (D (h ω)).toExtMetric C := by
  cases hD with
  | higher _ h3 => omega
  | @plane hψ D hD =>
    obtain ⟨ρ₀⟩ := StrongConfluence.Pin.nonempty_pin 2
    have hA := StrongConfluence.Plane.measurePreserving_toSpace
    have hE := StrongConfluence.Plane.isExponentialMetric_carry hA (Shl.exp_plane hD (StrongConfluence.Plane.pushPin StrongConfluence.Plane.measurePreserving_toSpace_symm ρ₀))
    rw [← Shl.ofPlane_eq_carry] at hE
    obtain ⟨ρ, hE⟩ : ∃ ρ, IsExponentialMetric ψ q ρ (ofPlane D) := ⟨_, hE⟩
    obtain ⟨K₀, h0, H⟩ := StrongConfluence.Suc.enclosed le_rfl hψ hE
    refine ⟨K₀ / 2, by positivity, fun {Ω _} P _ h hh => ?_⟩
    filter_upwards [H P h ((AllChargeCovariance.ST.isWholeSpaceField_iff_LGF _ _).2 hh.1) K₀ le_rfl, StrongConfluence.Plane.ae_const hD P (ST.isGFFPlusCont_toPlane hh)] with ω h1 hω
    have hc : ∀ (c : ℝ) (x y : Space 2), ofPlane D (addConst (h ω) c) (x, y) = ENNReal.ofReal (Real.exp (ψ * c)) * ofPlane D (h ω) (x, y) := fun c x y => by
      have h1 := hω c (planeIso.symm x) (planeIso.symm y)
      rw [← Slf.toPlane_addConst] at h1
      exact h1
    have hn : StrongConfluence.Nrm.nrm ψ ρ (ofPlane D) (h ω) = ofPlane D (h ω) := by
      refine StrongConfluence.Nrm.lsc_ext fun ⟨x, y⟩ => ?_
      have h1 : ofPlane D (StrongConfluence.Lfp.repin ρ (h ω)) (x, y) = _ := hc (-(h ω ρ.toFun)) x y
      rw [StrongConfluence.Nrm.nrm_apply, h1, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_neg, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    rw [hn] at h1
    intro x ε hε
    obtain ⟨z, r, hr, hrε, hz, hS⟩ := h1 x ε hε
    exact ⟨z, r, hr, hrε, (supD_le_iff (by positivity)).1 (hz.trans (by linarith)), Shl.contact_of_shSucc hr hS⟩

theorem eucCont_cmp {d : ℕ} {C : ℝ} {F G : ExtMetric (Space d)} (h : Cmp C F G) (hF : EucCont F) : EucCont G := fun P a b hP hL => by
  obtain ⟨h1, h2⟩ := h.symm.fin hP hL
  exact hF P a b h1 h2

/-- the limits in the form of `lim_law`, for one realization -/
theorem of_limAll {ψ C : ℝ} {D E : LSCMetric (Space 2)} {φ : ℕ → C(Space 2, ℝ)} (h : LimAll ψ C D E φ) (hc : EucCont D.toExtMetric) {dir : ℕ → C(Space 2, ℝ)} (hb : ∀ i, ∃ B, ∀ x, |dir i x| ≤ B) :
    Cmp C D.toExtMetric E.toExtMetric ∧ E.toExtMetric.IsLength ∧ Tendsto (fun n => lfppEpi ψ 1 (φ n)) atTop (𝓝 E.toEpigraph) ∧
      ∀ i, ∃ M : LSCMetric (Space 2), M.toExtMetric.IsLength ∧ Tendsto (fun n => lfppEpi ψ 1 (φ n + dir i)) atTop (𝓝 M.toEpigraph) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hC : Cmp C D.toExtMetric E.toExtMetric := fun x y => h1 (x, y)
  have hr : IsLocallyRegular E.toExtMetric := regular_of_curves E h2 (eucCont_cmp hC hc)
  refine ⟨hC, h2, ?_, fun i => ?_⟩
  · have h4 := h3 0 ⟨0, fun x => by simp⟩
    simp only [lfppEpi_one]
    refine (lsc_tendsto_iff _ _).2 ?_
    simp only [pLSC_apply]
    have e : expWeight ψ (0 : C(Space 2, ℝ)) E = E := ST.expWeight_zero ψ h2
    rw [e] at h4
    simp only [add_zero] at h4
    exact h4
  · have h4 := h3 (dir i) (hb i)
    let M : LSCMetric (Space 2) := ⟨fun p => W ψ E.toExtMetric (dir i) p, ⟨fun _ => ExtMetric.self _ _, fun _ _ h => (ExtMetric.eq_zero_iff _ _ _).1 h, fun _ _ => ExtMetric.comm _ _ _, fun _ _ _ => ExtMetric.triangle _ _ _ _⟩, by
      have h5 := lsc_of_epi h4
      have e : expWeight ψ (dir i) E = fun p => W ψ E.toExtMetric (dir i) p := funext fun p => (W_apply E hr _ p).symm
      rw [e] at h5; exact h5⟩
    refine ⟨M, (W_reg hr (dir i)).isLength, ?_⟩
    simp only [lfppEpi_one]
    refine (lsc_tendsto_iff _ _).2 ?_
    simp only [pLSC_apply]
    have e : expWeight ψ (dir i) E = fun p => M.toEpigraph.1 p := funext fun p => (W_apply E hr _ p).symm
    rw [e] at h4
    exact h4

/-- **`Good` for almost every normalized field, on every probability space** -/
theorem good_ae {ψ q C : ℝ} {D E : Distribution 2 → LSCMetric (Space 2)} (hψ : 0 < ψ) (hD : IsLQGMetric ψ q D) (hE : Measurable E) (hC : 0 < C) {κ : ℕ → Mollifier 2} {v b : ℕ → ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution 2} (hh : IsNormalizedLGF h P) (H : ∀ᵐ ω ∂P, LimAll ψ C (D (h ω)) (E (h ω)) fun n => fl ψ κ v b n (h ω)) :
    ∃ dir : ℕ → C(Space 2, ℝ), ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (h' : Ω' → Distribution 2), IsNormalizedLGF h' P' → ∀ᵐ ω ∂P', Good ψ C κ v b dir D E (h' ω) := by
  obtain ⟨dir, hd, hdir⟩ := (Dir.dns_csm (d := 2)).exists_seq
  have hb : ∀ i, ∃ B, ∀ x, |dir i x| ≤ B := fun i => (hd i).2.exists_bound_of_continuous (dir i).continuous
  have h1 : ∀ᵐ s ∂(P.map h), Set1 ψ C dir (D s) (E s) fun n => fl ψ κ v b n s := by
    refine lim_law hψ hdir hC hh.1.measurable (φ := fun n g => fl ψ κ v b n g) (fun n => measurable_fl n) hE (fun A B hA hB => Nzr.measurable_setDist hD hA hB) ?_
    filter_upwards [H, Nzr.ae_continuous_val P h hD hh] with ω h2 h3
    exact of_limAll h2 (eucCont_of h3) hb
  obtain ⟨K, hK, hS⟩ := small_ae hD
  refine ⟨dir, fun {Ω' _} P' _ h' hh' => ?_⟩
  rw [ST.map_eq_normLGFLaw le_rfl hh, ← ST.map_eq_normLGFLaw le_rfl hh'] at h1
  filter_upwards [ae_of_ae_map hh'.1.measurable.aemeasurable h1, hS P' h' hh', Nzr.ae_continuous_val P' h' hD hh', ST.ae_isLength hD P' h' hh', Dir.ae_weyl hD hh'] with ω h2 h3 h4 h5 h6
  have hr := regular_of_curves (D (h' ω)) h5 (eucCont_of h4)
  refine ⟨h2.cmp, h2.lim, hr, ⟨K, hK, h3⟩, fun f => ?_⟩
  have e : (fun p => W ψ (D (h' ω)).toExtMetric f p) = fun p => D (addFun (h' ω) f) p := funext fun p => (W_apply _ hr f p).trans (h6 f p).symm
  rw [e]
  exact (D (addFun (h' ω) f)).2.2

/-- **C12 (RULE)**, `StC12` -/
theorem main : StC12 := by
  intro ψ q C D E hψ hD hE hC κ ρ v b hκ _ hρ _ Ω _ P _ h hh H
  have hC0 : 0 < C := one_pos.trans_le hC
  have hs : Scl κ ρ v := ⟨hκ, hρ⟩
  obtain ⟨dir, hG⟩ := good_ae (κ := κ) (v := v) (b := b) hψ hD hE hC0 hh H
  refine ⟨Rl ψ κ v b, ⟨measurable_Rl hψ.le, fun {Ω _} P _ h hh => ?_, fun {Ω _} P _ h hh U => ?_, fun {Ω _} P _ h hh => ?_, fun {Ω _} P _ h hh z => ?_⟩, ?_⟩
  · obtain ⟨h₀, f, h1, h2⟩ := decomp hh
    filter_upwards [hG P h₀ h1] with ω hω
    exact length_val hC0 hs hω (h2 ω)
  · obtain ⟨F, hF, h3⟩ := exists_factor (b := b) (dir := dir) (D := D) (E := E) hψ.le hC0 hs U
    obtain ⟨h₀, f, h1, h2⟩ := decomp hh
    refine ⟨F, hF, ?_⟩
    filter_upwards [hG P h₀ h1] with ω hω
    exact h3 _ _ _ hω (h2 ω)
  · obtain ⟨h₀, f, h1, h2⟩ := decomp hh
    filter_upwards [hG P h₀ h1] with ω hω f'
    exact weyl_val hC0 hs hω (h2 ω) f'
  · obtain ⟨h₀, f, h1, h2⟩ := decomp hh
    obtain ⟨h₁, f₁, h3, h4⟩ := decomp (SupercriticalLQGUniqueness.B2.WeakStrong.isGFFPlusCont_translate hh z)
    filter_upwards [hG P h₀ h1, hG P h₁ h3] with ω hω hω' x y
    exact translate_val hC0 hs hω (h2 ω) z hω' (h4 ω) x y
  · filter_upwards [hG P h hh] with ω hω
    have e : back (toPlane (h ω)) = addFun (h ω) 0 := by
      rw [back_toPlane]; ext χ; simp [addFun, ofCont]
    have h1 := ofPlane_val hC0 hs hω e
    rw [back_toPlane, W_zero (Lcz.reg hω.lim)] at h1
    exact Subtype.ext (funext fun p => lsc_ext h1 p)

end AlmostSureLFPP.Rul
