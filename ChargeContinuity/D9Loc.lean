import ChargeContinuity.SkelDSeam4
import ChargeContinuity.SkelDTest
import ChargeContinuity.D7Meas
import ChargeContinuity.C11Det
import ChargeContinuity.C11Law

/-!
# `StD9`, part 1: rotated fields, averages in the coordinates of a trial ball, locality of `Z`

* `rotF_eq`, `field_nf`, `field_rotF`, `field_pinF`: `g(O·)` and the pinned fields are whole-space fields.
* `rotP O φ = φ ∘ O`; `avg_rotF`, `avg_pinF`: the averages of `g` at `O(o + r y)` in terms of those of the field of the trial.
* `Zt_congr`: `Z(M)` depends only on the internal distances of `M` in the open unit ball. `loc_event`: so `{Z_s ≤ c Z_t}` for the field of a trial is an event of `g` in the trial ball modulo constants.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence StrongConfluence.Tkt
open AllChargeCovariance (IsAdmissible IsWholeSpaceField cylinder restr)
open NonposCharge (Setup intDist)
open HigherDimLQGMetric (affineComp ofCont)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.D9
variable {d : ℕ}

/-! ### Fields -/

theorem rotF_eq (O : Space d ≃ₗᵢ[ℝ] Space d) (g : Distr d) : rotF O g = Plane.rot O g := by
  ext ψ
  change g ((AllChargeCovariance.ST.isoDiffeo O).pushTest ψ) = g (Plane.push O ψ)
  congr 1; ext y
  exact AllChargeCovariance.Rot.push_iso O ψ y

section Field
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem field_rotF {g : Ω → Distr d} (hg : IsWholeSpaceField g P) (O : Space d ≃ₗᵢ[ℝ] Space d) : IsWholeSpaceField (fun ω => rotF O (g ω)) P := by
  simp only [rotF_eq]; exact Plane.isWholeSpaceField_rot O.measurePreserving hg

variable [NeZero d]

theorem pinO_refl (η : PinDensity (Space d)) (g : Distr d) (z : Space d) {r : ℝ} (hr : 0 < r) : A2.pinO η hr (LinearIsometryEquiv.refl ℝ _) z g = pinF η g z r := by
  rw [A2.pinO, A2.similarO_refl, Can.similar_eq (NeZero.pos d)]; rfl

theorem field_pinF (η : PinDensity (Space d)) {g : Ω → Distr d} (hg : IsWholeSpaceField g P) (z : Space d) {r : ℝ} (hr : 0 < r) : IsWholeSpaceField (fun ω => pinF η (g ω) z r) P := by
  have h := (A2.isPinnedField_pinO (NeZero.pos d) η hg hr (LinearIsometryEquiv.refl ℝ _) z).1.field
  simpa only [pinO_refl] using h

theorem field_nf {K : NoiseKernel d} (hd : 2 ≤ d) (S : Setup K P) (ν : Nm d) : IsWholeSpaceField (nf S ν) P := by
  have h := (A2.isSpherePinnedField_h hd S).field
  cases ν with
  | sph => exact h
  | pin η => exact field_pinF η h 0 one_pos

end Field

/-! ### Averages -/

/-- the density `φ ∘ O` -/
def rotP (O : Space d ≃ₗᵢ[ℝ] Space d) (φ : PinDensity (Space d)) : PinDensity (Space d) :=
  ⟨Plane.push O.symm φ.toFun, fun _ => φ.nonneg _, (Plane.integral_push O.symm.measurePreserving φ.toFun).trans φ.mass⟩

theorem rotP_symm (O : Space d ≃ₗᵢ[ℝ] Space d) (φ : PinDensity (Space d)) : rotP O (rotP O.symm φ) = φ := by
  cases φ with
  | mk f h1 h2 =>
    simp only [rotP]
    congr 1
    ext x
    change f (O.symm.symm.symm (O.symm.symm x)) = f x
    simp

theorem avg_rotF (φ : PinDensity (Space d)) (O : Space d ≃ₗᵢ[ℝ] Space d) (g : Distr d) (k : ℕ) (x : Space d) : smoothAvg (rotP O φ) (rotF O g) k x = smoothAvg φ g k (O x) := by
  rw [rotF_eq, smoothAvg, smoothAvg, ← Plane.rot_similar O, Plane.rot_apply]
  congr 1
  exact Plane.push_push_symm O φ.toFun

variable [NeZero d]

theorem pinM_avg (η : PinDensity (Space d)) (g : Distr d) (z : Space d) (k : ℕ) : pinM η g z (msh k) = smoothAvg η g k z := by
  rw [smoothAvg, Can.similar_eq (NeZero.pos d)]; rfl

theorem avg_pinF (η φ : PinDensity (Space d)) (g : Distr d) (z : Space d) (k i : ℕ) (y : Space d) : smoothAvg φ (pinF η g z (msh k)) i y = smoothAvg φ g (k + i) (z + msh k • y) - pinM η g z (msh k) := by
  have hd := NeZero.pos d
  have h1 : pinF η g z (msh k) = addF (affineComp (msh k) z g) fun _ => -pinM η g z (msh k) := rfl
  rw [h1, ST.smoothAvg_addConst hd, ← sub_eq_add_neg]
  congr 1
  rw [A2.smoothAvg_eq_mean, A2.mean_sim hd φ (msh_pos k)]
  rw [A2.smoothAvg_eq_mean]
  congr 1
  rw [msh, pow_add]

/-- regularity in the field of the trial `(o, 2^{-k})` in the frame `O` gives regularity for `g` -/
theorem regPt_trial {η φ : PinDensity (Space d)} {g : Distr d} {O : Space d ≃ₗᵢ[ℝ] Space d} {o y : Space d} {k : ℕ} {q q' δ δ' N F M Q : ℝ} (h : RegPt (rotP O φ) (pinF η (rotF O g) o (msh k)) q δ 0 N y) (hN : 0 ≤ N)
    (hm : |pinM η (rotF O g) o (msh k)| ≤ M) (hq : |q - δ| ≤ Q) (hqq : q - δ ≤ q' - δ') (hF : k + N ≤ F) (hF' : Q * k + M ≤ F) : RegPt φ g q' δ' F F (O (o + msh k • y)) := fun j hj => by
  have hkj : (k : ℝ) + N ≤ j := hF.trans hj
  have hk : k ≤ j := by exact_mod_cast (le_add_of_nonneg_right hN).trans hkj
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hi : N ≤ i := by push_cast at hkj; linarith
  have h1 := h i hi
  rw [avg_pinF, avg_rotF, add_zero] at h1
  have hl1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have h2 : (q - δ) * (((k + i : ℕ) : ℝ) * Real.log 2) ≤ (q' - δ') * (((k + i : ℕ) : ℝ) * Real.log 2) := mul_le_mul_of_nonneg_right hqq (by positivity)
  have h3 : -((q - δ) * (k * Real.log 2)) ≤ Q * k := by
    have h4 : -(q - δ) ≤ Q := (neg_le_abs _).trans hq
    have hQ : 0 ≤ Q := (abs_nonneg _).trans hq
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    calc -((q - δ) * (k * Real.log 2)) = -(q - δ) * (k * Real.log 2) := by ring
      _ ≤ Q * (k * Real.log 2) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ ≤ Q * k := by gcongr; nlinarith
  have h5 := (le_abs_self _).trans hm
  push_cast at h2 ⊢
  linarith

/-! ### `Z` depends on the internal distances in the ball only -/

omit [NeZero d] in
theorem dom_of_intDist {M M' : ExtMetric (Space d)} {U : Set (Space d)} (h : ∀ x ∈ U, ∀ y ∈ U, intDist M U x y = intDist M' U x y) {P : ℝ → Space d} {u v : ℝ} (hP : IsPath M P u v) (hm : MapsTo P (Icc u v) U) :
    C11.Dom M M' P P u v 1 := by
  have hle : ∀ s t, u ≤ s → s ≤ t → t ≤ v → M' (P s, P t) ≤ M.len P s t := fun s t hs hst ht =>
    (le_intDist (S := U)).trans ((h _ (hm ⟨hs, hst.trans ht⟩) _ (hm ⟨hs.trans hst, ht⟩)).ge.trans (intDist_le_len' hP.curve hm hs hst ht))
  have hlen : ∀ s t, u ≤ s → s ≤ t → t ≤ v → M'.len P s t ≤ M.len P s t := fun s t hs hst ht =>
    AllChargeCovariance.Plane.len_le_of_dist_le fun s' t' h1 h2 h3 => hle s' t' (hs.trans h1) h2 (h3.trans ht)
  have huv := hP.curve.1
  have hcurve : M'.IsCurve P u v := by
    refine ⟨huv, fun t ht => tendsto_iff_edist_tendsto_0.2 ?_⟩
    let V : ℝ → ℝ := fun s => (M.len P u s).toReal
    have hV : ContinuousOn V (Icc u v) := by
      refine (HigherDimLQGMetric.continuousOn_variationOnFromTo huv hP.curve.2 hP.finite).congr fun s hs => ?_
      rw [variationOnFromTo.eq_of_le _ _ hs.1, inter_eq_right.2 (Icc_subset_Icc_right hs.2)]
      rfl
    have h3 : Tendsto (fun s => ENNReal.ofReal |V s - V t|) (𝓝[Icc u v] t) (𝓝 0) := by
      have h5 : Tendsto (fun s => |V s - V t|) (𝓝[Icc u v] t) (𝓝 |V t - V t|) := ((hV t ht).sub (tendsto_const_nhds (x := V t))).abs
      rw [sub_self, abs_zero] at h5
      simpa using ENNReal.tendsto_ofReal h5
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rcases le_total s t with h' | h'
    · refine (hle s t hs.1 h' ht.2).trans ?_
      rw [← hP.len_sub hs.1 h' ht.2, abs_sub_comm]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    · rw [edist_comm]
      refine (hle t s ht.1 h' hs.2).trans ?_
      rw [← hP.len_sub ht.1 h' hs.2]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  exact ⟨⟨hcurve, ne_top_of_le_ne_top hP.finite (hlen u v le_rfl huv le_rfl)⟩, fun s t hs hst ht => by simpa using hlen s t hs hst ht⟩

omit [NeZero d] in
theorem wdist_le_of_intDist {M M' : ExtMetric (Space d)} {U : Set (Space d)} (h : ∀ x ∈ U, ∀ y ∈ U, intDist M U x y = intDist M' U x y) (w : Space d → ℝ) (x y : Space d) : wdist M' w U x y ≤ wdist M w U x y := by
  refine le_iInf₂ fun P u => le_iInf₂ fun v hP => le_iInf₂ fun hm h0 => le_iInf fun h1 => ?_
  have hD := dom_of_intDist h hP hm
  have h2 := C11.wlen_dom (w := w) (w' := w) zero_le_one hP hD fun s _ => (one_mul _).ge
  refine (iInf₂_le_of_le P u <| iInf₂_le_of_le v hD.path <| iInf₂_le_of_le hm h0 <| iInf_le_of_le h1 le_rfl).trans (h2.trans ?_)
  simp

theorem Zt_congr {M M' : ExtMetric (Space d)} (h : ∀ x ∈ Metric.ball (0 : Space d) 1, ∀ y ∈ Metric.ball (0 : Space d) 1, intDist M (Metric.ball 0 1) x y = intDist M' (Metric.ball 0 1) x y) (w : Space d → ℝ) (Pw : ℝ) :
    Zt M w Pw = Zt M' w Pw := by
  have e : ∀ x y, wdist M w (Metric.ball 0 1) x y = wdist M' w (Metric.ball 0 1) x y := fun x y =>
    le_antisymm (wdist_le_of_intDist (fun x hx y hy => (h x hx y hy).symm) w x y) (wdist_le_of_intDist h w x y)
  simp only [Zt, e]

/-! ### Locality -/

variable {K : NoiseKernel d}

/-- **`{Z_s ≤ c Z_t}` is a local event**: `g` admissible, `g|_B` measurable for `m`, `B` the open unit ball -/
theorem loc_of_restr {s t χs χt : ℝ} {Ds Dt : Distr d → LSCMetric (Space d)} (hs : IsMetricAssignment K s χs Ds) (ht : IsMetricAssignment K t χt Dt) {w : Space d → ℝ} (hw : ContinuousOn w (Metric.ball 0 1)) (Pw : ℝ) (c : ℝ≥0∞)
    {Ω : Type} (m : MeasurableSpace Ω) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {g : Ω → Distr d} (hg : IsAdmissible g P)
    (hm : Measurable[m, cylinder ⟨Metric.ball 0 1, Metric.isOpen_ball⟩] fun ω => restr ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ (g ω)) :
    Sep.Loc P m {ω | Zt (Ds (g ω)).toExtMetric w Pw ≤ c * Zt (Dt (g ω)).toExtMetric w Pw} := by
  set U : Opens (Space d) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ with hU
  obtain ⟨f, hf, hadm⟩ := A4.isAdmissible_fst hg
  have hπ : Measurable fun ω => (g ω, f ω) := hg.1.prodMk hf
  set Q := P.map fun ω => (g ω, f ω) with hQ
  have : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).2 inferInstance
  have : StandardBorelSpace (Distr d) := HigherDimLQGMetric.standardBorelSpace_distOn (U := ⊤)
  have : StandardBorelSpace 𝓓'(U, ℝ) := HigherDimLQGMetric.standardBorelSpace_distOn (U := U)
  have hZ : ∀ {τ x : ℝ} {D : Distr d → LSCMetric (Space d)}, IsMetricAssignment K τ x D → AEMeasurable (fun p : Distr d × C(Space d, ℝ) => Zt (D p.1).toExtMetric w Pw) Q := fun hD =>
    D7.aemeasurable_Zt hw Pw (hD.measurable.comp measurable_fst).aemeasurable (A7.ae_reg hD Q Prod.fst hadm)
  obtain ⟨Φs, -, hΦs⟩ := hs.locality Q Prod.fst hadm U
  obtain ⟨Φt, -, hΦt⟩ := ht.locality Q Prod.fst hadm U
  let Z : Distr d × C(Space d, ℝ) → ℝ≥0∞ × ℝ≥0∞ := fun p => ((hZ hs).mk _ p, (hZ ht).mk _ p)
  have hZm : Measurable Z := (hZ hs).measurable_mk.prodMk (hZ ht).measurable_mk
  set good : Set (Distr d × C(Space d, ℝ)) := {p | ((∀ x y : U, intDist (Ds p.1).toExtMetric U x y = Φs (restr U p.1) (x, y)) ∧ ∀ x y : U, intDist (Dt p.1).toExtMetric U x y = Φt (restr U p.1) (x, y)) ∧
    Zt (Ds p.1).toExtMetric w Pw = (Z p).1 ∧ Zt (Dt p.1).toExtMetric w Pw = (Z p).2} with hgd
  have hgood : ∀ᵐ p ∂Q, p ∈ good := by
    filter_upwards [hΦs, hΦt, (hZ hs).ae_eq_mk, (hZ ht).ae_eq_mk] with p h1 h2 h3 h4 using ⟨⟨h1, h2⟩, h3, h4⟩
  let N : Set (Distr d × C(Space d, ℝ)) := (toMeasurable Q goodᶜ)ᶜ
  have hN : MeasurableSet N := (measurableSet_toMeasurable _ _).compl
  have hNg : N ⊆ good := compl_subset_comm.1 (subset_toMeasurable Q goodᶜ)
  have hNae : ∀ᵐ ω ∂P, (g ω, f ω) ∈ N := by
    refine ae_of_ae_map hπ.aemeasurable (mem_ae_iff.2 ?_)
    change Q Nᶜ = 0
    rw [compl_compl, measure_toMeasurable]; exact hgood
  have hr : Measurable fun p : Distr d × C(Space d, ℝ) => restr U p.1 := AllChargeCovariance.ST.measurable_restr U measurable_fst
  have hdet : ∀ a ∈ N, ∀ b ∈ N, restr U a.1 = restr U b.1 → Z a = Z b := fun a ha b hb hab => by
    obtain ⟨⟨ha1, ha2⟩, ha3, ha4⟩ := hNg ha
    obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hNg hb
    refine Prod.ext ?_ ?_
    · rw [← ha3, ← hb3]; exact Zt_congr (fun x hx y hy => by have e1 := ha1 ⟨x, hx⟩ ⟨y, hy⟩; have e2 := hb1 ⟨x, hx⟩ ⟨y, hy⟩; rw [hab] at e1; exact e1.trans e2.symm) w Pw
    · rw [← ha4, ← hb4]; exact Zt_congr (fun x hx y hy => by have e1 := ha2 ⟨x, hx⟩ ⟨y, hy⟩; have e2 := hb2 ⟨x, hx⟩ ⟨y, hy⟩; rw [hab] at e1; exact e1.trans e2.symm) w Pw
  have hA : MeasurableSet {q : ℝ≥0∞ × ℝ≥0∞ | q.1 ≤ c * q.2} := measurableSet_le measurable_fst (measurable_snd.const_mul c)
  obtain ⟨B, hB, hBe⟩ := A4.factor hr hZm hN hdet hA
  refine ⟨(fun ω => restr U (g ω)) ⁻¹' B, hm hB, eventuallyEqSet_iff.2 ?_⟩
  filter_upwards [hNae] with ω hω
  obtain ⟨-, h3, h4⟩ := hNg hω
  rw [show Zt (Ds (g ω)).toExtMetric w Pw = _ from h3, show Zt (Dt (g ω)).toExtMetric w Pw = _ from h4]
  exact (hBe _ hω).symm

/-- the same for the field of the ball `B(o,r)` with a pin inside -/
theorem loc_event {s t χs χt : ℝ} {Ds Dt : Distr d → LSCMetric (Space d)} (hs : IsMetricAssignment K s χs Ds) (ht : IsMetricAssignment K t χt Dt) {w : Space d → ℝ} (hw : ContinuousOn w (Metric.ball 0 1)) (Pw : ℝ) (c : ℝ≥0∞)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {g : Ω → Distr d} (hg : IsAdmissible g P) {η : PinDensity (Space d)} (hη : tsupport η.toFun ⊆ Metric.ball 0 1) (o : Space d) {r : ℝ} (hr : 0 < r) :
    Sep.Loc P (restrictionSigma g (Metric.closedBall o r)) {ω | Zt (Ds (pinF η (g ω) o r)).toExtMetric w Pw ≤ c * Zt (Dt (pinF η (g ω) o r)).toExtMetric w Pw} := by
  refine loc_of_restr hs ht hw Pw c _ P (A4.isAdmissible_pinF η o hr hg) (A4.restr_pinF hr (V := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩) hη ?_ g)
  rintro _ ⟨x, hx, rfl⟩
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
  nlinarith

end ChargeContinuity.D9
