import AlmostSureLFPP.SkelB4
import AlmostSureLFPP.NzrMetric
import NonposCharge.Proofs.S14AxPath
import NonposCharge.Proofs.S10LocC

/-!
# Step B7, first part: good realizations of the limit metric, and weights

* `Good ψ f M`: `M` is a length metric, its finite curves are Euclidean continuous, and all `e^{ψ f_i}·M` are lsc. It holds almost surely for `M = D(h)` (`ae_good`); the third clause is the Weyl axiom.
* `Conv ψ f M φ`: `e^{ψ f_i}T_n → e^{ψ f_i}·M` for every `i`. With `Good` this is the setting `Skel.Lim` of J19 with `C = 1`, and stays so after the weight `e^{ψ f_i}` is put into the metrics (`exists_shift`; the directions become `f_j - f_i`).
* `len_change`: the length of a curve under a change of the weight.

(`regular_of_curves`, `len_change`, `exists_shift`: similar tools for J19c are in `LczReg`.)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF)
open scoped ENNReal

namespace AlmostSureLFPP.Lmt
open Skel
variable {d : ℕ}

/-! ### Regularity -/

/-- A lsc separating length metric whose finite curves are Euclidean continuous is locally regular. -/
theorem regular_of_curves (D : LSCMetric (Space d)) (hlen : D.toExtMetric.IsLength) (hcurve : EucCont D.toExtMetric) : IsLocallyRegular D.toExtMetric where
  isLength := hlen
  lsc_below V _ := by
    refine ⟨1, one_pos, fun x y x₀ y₀ _ _ _ _ hx hy _ => ?_⟩
    have h1 : Tendsto (fun n => (x n, y n)) atTop (𝓝 (x₀, y₀)) := hx.prodMk_nhds hy
    exact (lowerSemicontinuousAt_iff_le_liminf.1 (D.lowerSemicontinuous (x₀, y₀))).trans (liminf_le_liminf_of_le h1)
  escape_pos V hV ϱ hϱ := by
    have hw : ∀ x y, D (x, y) = weyl D.toExtMetric (fun _ => (1 : ℝ)) (x, y) := fun x y => by
      rw [weyl_const _ hlen one_pos, ENNReal.ofReal_one, one_mul]; rfl
    let g : Space d × (Fin d → ℝ) → Space d × Space d := fun q => (q.1, q.1 + WithLp.toLp 2 q.2)
    have hg : Continuous g := continuous_fst.prodMk (continuous_fst.add ((PiLp.continuous_toLp 2 _).comp continuous_snd))
    have hS : IsCompact (g '' (V ×ˢ Metric.sphere (0 : Fin d → ℝ) ϱ)) := (hV.prod (isCompact_sphere _ _)).image hg
    refine (iInf_compact_pos D hS ?_).trans_le (le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_)
    · rintro _ ⟨⟨x, u⟩, ⟨-, hu⟩, rfl⟩ h
      have h1 : x = x + WithLp.toLp 2 u := h
      have h2 : WithLp.toLp 2 u = (0 : Space d) := by simpa using h1.symm
      have h3 : u = 0 := congrArg WithLp.ofLp h2
      rw [mem_sphere_zero_iff_norm, h3, norm_zero] at hu
      exact hϱ.ne hu
    · change _ ≤ D (x, y)
      rw [hw]
      refine le_weyl fun P a b hP hL ha hb => ?_
      simp only at ha hb
      have hc := hcurve P a b hP hL
      let r : ℝ → ℝ := fun t => ‖WithLp.ofLp (P t) - WithLp.ofLp x‖
      have hr : ContinuousOn r (Icc a b) := (((PiLp.continuous_ofLp 2 _).comp_continuousOn hc).sub continuousOn_const).norm
      have hra : r a = 0 := by simp only [r, ha, sub_self, norm_zero]
      have hrb : ϱ ≤ r b := by
        by_contra h
        refine hy fun i => ?_
        have h1 := norm_le_pi_norm (WithLp.ofLp (P b) - WithLp.ofLp x) i
        rw [hb] at h1
        exact h1.trans_lt (hb ▸ not_le.1 h)
      obtain ⟨t, ht, hrt⟩ := intermediate_value_Icc hP.1 hr ⟨hra.le.trans hϱ.le, hrb⟩
      have hmem : (x, P t) ∈ g '' (V ×ˢ Metric.sphere (0 : Fin d → ℝ) ϱ) := by
        refine ⟨(x, WithLp.ofLp (P t) - WithLp.ofLp x), ⟨hx, mem_sphere_zero_iff_norm.2 hrt⟩, Prod.ext rfl ?_⟩
        change x + WithLp.toLp 2 (WithLp.ofLp (P t) - WithLp.ofLp x) = P t
        rw [WithLp.toLp_sub]; simp
      refine (iInf₂_le (x, P t) hmem).trans ?_
      rw [hw, ← ha]
      exact weyl_le_sub D.toExtMetric _ hP hL le_rfl ht.1 ht.2

/-! ### Weights -/

/-- `e^{ψg}·E` -/
def wt (ψ : ℝ) (E : ExtMetric (Space d)) (g : C(Space d, ℝ)) : ExtMetric (Space d) := weylMet E fun x => Real.exp (ψ * g x)

variable {ψ : ℝ} {E : ExtMetric (Space d)}

theorem wt_reg (hE : IsLocallyRegular E) (g : C(Space d, ℝ)) : IsLocallyRegular (wt ψ E g) := weylMet_isLocallyRegular hE (continuous_expW ψ g) (expW_pos ψ g)

theorem wt_wt (hE : IsLocallyRegular E) (g g' : C(Space d, ℝ)) : wt ψ (wt ψ E g) (g' - g) = wt ψ E g' := by
  change weylMet (weylMet E (expW ψ g)) (expW ψ (g' - g)) = weylMet E (expW ψ g')
  rw [weylMet_weylMet hE (continuous_expW ψ g) (expW_pos ψ g) (continuous_expW ψ (g' - g)) (expW_pos ψ (g' - g))]
  congr 1
  funext x
  rw [expW, expW, expW, ContinuousMap.sub_apply, ← Real.exp_add]; congr 1; ring

/-- **change of the weight**: `len_{g'} P ≤ e^{ψη} len_g P` if `g' ≤ g + η` on the trace; and `P` is a finite curve for both or for none. -/
theorem len_change (hψ : 0 < ψ) (hE : IsLocallyRegular E) (g g' : C(Space d, ℝ)) {S : Set (Space d)} {P : ℝ → Space d} {a b η : ℝ} (hP : FinCurve (wt ψ E g) S P a b) (hη : ∀ x ∈ S, g' x - g x ≤ η) :
    FinCurve (wt ψ E g') S P a b ∧ (wt ψ E g').len P a b ≤ ENNReal.ofReal (Real.exp (ψ * η)) * (wt ψ E g).len P a b := by
  rw [← wt_wt hE g g']
  have h1 := (weylMet_curve_iff (wt_reg (ψ := ψ) hE g) (continuous_expW ψ (g' - g)) (expW_pos ψ (g' - g)) P a b).2 ⟨hP.1, hP.2⟩
  refine ⟨⟨h1.1, h1.2, hP.3⟩, ?_⟩
  change (weylMet (wt ψ E g) (expW ψ (g' - g))).len P a b ≤ _
  rw [weylMet_len_eq (wt_reg hE g) (continuous_expW ψ (g' - g)) (expW_pos ψ (g' - g)) hP.1]
  exact HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength fun t ht => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hη _ (hP.3 ht)) hψ.le)

theorem pathMet_wt (ψ : ℝ) (φ g : C(Space d, ℝ)) : pathMet ψ (φ + g) = wt ψ (pathMet ψ φ) g := pathMet_add ψ φ g

/-! ### Good realizations -/

/-- the almost sure properties of `D(h)` -/
structure Good (ψ : ℝ) (f : ℕ → C(Space d, ℝ)) (M : LSCMetric (Space d)) : Prop where
  length : M.toExtMetric.IsLength
  cont : EucCont M.toExtMetric
  lsc : ∀ i, LowerSemicontinuous (expWeight ψ (f i) M)

/-- `e^{ψ f_i}T_n → e^{ψ f_i}·M` for every `i` -/
def Conv (ψ : ℝ) (f : ℕ → C(Space d, ℝ)) (M : LSCMetric (Space d)) (φ : ℕ → C(Space d, ℝ)) : Prop := ∀ i, Tendsto (fun n => pLSC ψ (φ n + f i)) atTop (𝓝 (ewLSC ψ (f i) M))

/-- **The weight `e^{ψ f_i}` put into the metrics**: with the directions `f_j - f_i` the setting of J19 holds. -/
theorem exists_shift {f : ℕ → C(Space d, ℝ)} (hψ : 0 < ψ) (hf : IsDir f) {M : LSCMetric (Space d)} (hM : Good ψ f M) (i : ℕ) :
    ∃ M' : LSCMetric (Space d), M'.toExtMetric = wt ψ M.toExtMetric (f i) ∧ ∀ φ, Conv ψ f M φ → Lim ψ 1 (fun j => f j - f i) M' (fun n => φ n + f i) := by
  have hD := regular_of_curves M hM.length hM.cont
  have hE : ∀ j p, ewLSC ψ (f j) M p = wt ψ M.toExtMetric (f j) p := fun j p => by
    have h0 : ewLSC ψ (f j) M = ⟨expWeight ψ (f j) M, hM.lsc j⟩ := dite_eq_left (hM.lsc j)
    rw [h0]
    exact (hD.weylMet_apply (continuous_expW ψ (f j)) (expW_pos ψ (f j)) p).symm
  have hl : LowerSemicontinuous fun p => wt ψ M.toExtMetric (f i) p := by
    have h1 : (fun p => wt ψ M.toExtMetric (f i) p) = fun p => ewLSC ψ (f i) M p := funext fun p => (hE i p).symm
    rw [h1]; exact (ewLSC ψ (f i) M).2
  let M' : LSCMetric (Space d) := ⟨fun p => wt ψ M.toExtMetric (f i) p, (wt ψ M.toExtMetric (f i)).isExtMetric, hl⟩
  have hM' : M'.toExtMetric = wt ψ M.toExtMetric (f i) := ExtMetric.ext fun _ => rfl
  have hr : IsLocallyRegular M'.toExtMetric := hM' ▸ wt_reg hD _
  refine ⟨M', hM', fun φ h => ⟨hψ, le_rfl, fun g R η hη => ?_, hr.isLength, fun P a b hP _ => isCurve_continuousOn hr hP, fun j => ewLSC ψ (f j) M, fun j => ?_, fun j p => ?_⟩⟩
  · obtain ⟨j, hj⟩ := hf (g + f i) R η hη
    refine ⟨j, fun x hx => ?_⟩
    have := hj x hx
    simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply] at this ⊢
    rwa [sub_sub, add_comm (f i x)]
  · simpa only [add_assoc, add_sub_cancel] using h j
  · have h2 : expWeight ψ (f j - f i) M' p = wt ψ M'.toExtMetric (f j - f i) p := (hr.weylMet_apply (continuous_expW ψ (f j - f i)) (expW_pos ψ (f j - f i)) p).symm
    rw [inv_one, ENNReal.ofReal_one, one_mul, h2, hM', wt_wt hD, ← hE]
    exact ⟨le_rfl, le_rfl⟩

/-! ### `D(h)` is good almost surely -/

/-- `e^{ψf}·D` in the plane is the action of the planar library, carried to `ℝ²`. -/
theorem expWeight_ofPlane {D : LQGMetric.DistC → SupercriticalLQGUniqueness.LSCMetric} {g : Distribution 2} (hc : Continuous (ofPlane D g).toExtMetric.val) (f : C(Space 2, ℝ)) (p : Space 2 × Space 2) :
    expWeight ψ f (ofPlane D g) p = SupercriticalLQGUniqueness.weylScale ψ (f.comp ⟨planeIso, planeIso.continuous⟩) (D (toPlane g)) (planeIso.symm p.1, planeIso.symm p.2) := by
  have hw : Continuous ((fun z => Real.exp (ψ * f z)) ∘ (ofPlane D g).toExtMetric.val) := (continuous_expW ψ f).comp hc
  let e : (ofPlane D g).toExtMetric.Space → (D (toPlane g)).Space := planeIso.symm
  have he : Isometry e := fun a b => rfl
  let e' : (D (toPlane g)).Space → (ofPlane D g).toExtMetric.Space := planeIso
  have he' : Isometry e' := fun a b => by
    have h1 := he (e' a) (e' b)
    have h2 : ∀ c, e (e' c) = c := fun c => planeIso.symm_apply_apply c
    rw [h2, h2] at h1
    exact h1.symm
  obtain ⟨x, y⟩ := p
  rw [expWeight, NonposCharge.weyl_eq_weightedDistOn _ hw fun _ => Real.exp_pos _, ExtMetric.weightedDistOn_eq_iInf_unitSpeed _ _ _ hw.continuousOn fun _ _ => Real.exp_pos _]
  apply le_antisymm
  · unfold SupercriticalLQGUniqueness.weylScale
    refine le_iInf fun P => le_iInf fun L => le_iInf fun hc => le_iInf fun hu => le_iInf fun h0 => le_iInf fun h1 => ?_
    refine iInf_le_of_le L <| iInf_le_of_le (e' ∘ P) <| iInf_le_of_le hc.1 <| iInf_le_of_le (he'.continuous.comp_continuousOn hc.2) <| iInf_le_of_le ?_ <| iInf_le_of_le ?_ <| iInf_le_of_le ?_ <|
      iInf_le_of_le (fun t _ => ⟨e' (P t), mem_univ _, rfl⟩) le_rfl
    · exact (SupercriticalLQGUniqueness.B2.WeakStrong.hasUnitSpeedOn_comp_isometry_iff he' _ _).2 hu
    · change planeIso (P 0) = x; rw [h0]; exact planeIso.apply_symm_apply x
    · change planeIso (P L) = y; rw [h1]; exact planeIso.apply_symm_apply y
  · refine le_iInf fun L => le_iInf fun P => le_iInf fun hL => le_iInf fun hc => le_iInf fun hu => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun _ => ?_
    refine iInf_le_of_le (e ∘ P) <| iInf_le_of_le L <| iInf_le_of_le ⟨hL, he.continuous.comp_continuousOn hc⟩ <| iInf_le_of_le ?_ <| iInf_le_of_le ?_ <| iInf_le_of_le ?_ <| le_of_eq ?_
    · exact (SupercriticalLQGUniqueness.B2.WeakStrong.hasUnitSpeedOn_comp_isometry_iff he _ _).2 hu
    · exact congrArg planeIso.symm h0
    · exact congrArg planeIso.symm h1
    · refine lintegral_congr fun t => ?_
      have h2 : planeIso (e (P t)) = (ofPlane D g).toExtMetric.val (P t) := planeIso.apply_symm_apply _
      exact congrArg (fun z => ENNReal.ofReal (Real.exp (ψ * f z))) h2

/-- **Almost surely all `e^{ψf}·D(h)`, `f` continuous, are lsc** (Weyl axiom). -/
theorem ae_lsc {q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, ∀ f : C(Space d, ℝ), LowerSemicontinuous (expWeight ψ f (D (h ω))) := by
  have hv := Nzr.ae_continuous_val P h hD hh
  cases hD with
  | @plane hψ D hD =>
    filter_upwards [hv, hD.2.2.2.1 P _ (ST.isGFFPlusCont_toPlane hh)] with ω h1 h2 f
    have h3 : expWeight ψ f (ofPlane D (h ω)) = fun p => (D (LQGMetric.addFun (toPlane (h ω)) (f.comp ⟨planeIso, planeIso.continuous⟩))).1 (planeIso.symm p.1, planeIso.symm p.2) := funext fun p => by
      rw [expWeight_ofPlane h1]; exact congrFun (h2 _) _
    rw [h3]
    exact (D _).2.2.comp ((planeIso.symm.continuous.comp continuous_fst).prodMk (planeIso.symm.continuous.comp continuous_snd))
  | higher _ _ hD =>
    filter_upwards [hD.strong.weyl P h (ST.isLGFPlusCont_of_normalized hh)] with ω h1 f
    have h3 : expWeight ψ f (D (h ω)) = fun p => D (HigherDimLQGMetric.addFun (h ω) f) p := funext fun p => (h1 f p.1 p.2).symm
    rw [h3]; exact (D _).lowerSemicontinuous

theorem ae_good {q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) (f : ℕ → C(Space d, ℝ)) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, Good ψ f (D (h ω)) := by
  filter_upwards [Nzr.ae_continuous_val P h hD hh, ST.ae_isLength hD P h hh, ae_lsc hD P h hh] with ω h1 h2 h3
  exact ⟨h2, fun _ _ _ hP _ => h1.comp_continuousOn hP.2, fun i => h3 (f i)⟩

theorem psi_pos {q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) : 0 < ψ := by
  cases hD with
  | plane hψ _ => exact hψ
  | higher hψ _ _ => exact hψ

end AlmostSureLFPP.Lmt
