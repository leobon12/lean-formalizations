import ConformalDimension.Field.DecoupleVectors

/-!
# The fine/coarse split of the residual (blueprint B Lemma B5.1 (a), (b), packet PB6)

For a white noise `W` on `(Ω, P)` and a cutoff `b > 0` (the blueprint's `b = r₀ e^t`):

* `contVersion P W u`: a continuous version of `x ↦ W(u x)` for `u` with Lipschitz `L²` increments
  (HigherDimLQGMetric's `wns_exists_version`, chosen; `0` if the hypotheses fail);
* `coarseField P W b : Ω → C(ℝ^d, ℝ)`, the coarse residual field `G^c = H^⊥_{[b,∞)}`, a continuous version of
  `x ↦ W(1_{[b,∞)} Π^⊥ k^{δ_x})`;
* `fineField P W b = G − G^c` (a random distribution for every `ω`), so that `G = G^f + G^c` for every `ω`
  (`residual_eq_fineField_add`).

Lemma B5.1: `⟨G^f, φ⟩ = W(wnsFine b φ)` a.s. for `φ` vanishing on `{‖x‖ < 2b}` (`fineField_ae`); (a) the pairings of
`G^f` with tests supported in the closed annulus `{a₁ ≤ ‖x‖ ≤ a₂}` (`2b ≤ a₁`) are measurable for the noise σ-algebra
of `(0, b) × {a₁ − b < ‖y‖ < a₂ + b}` (`fieldSigmaOn_fineField_le`); (b) on every open `U ⊆ {‖x‖ ≥ 2b}`,
`G^f|_U = (h − g_b)|_U` a.s., with `h` HigherDimLQGMetric's realization of the whole-space LGF by `W` and `g_b` the
continuous coarse LGF field `x ↦ W(wnsPt b x)` (`ae_restrictTo_fineField`), so `G^f|_U` is the restriction of an LGF
plus a continuous function (`exists_isLGFPlusCont_restrictTo_fineField`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped RealInnerProductSpace
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (DistRd TestRd DistOn TestOn ofCont restrictTo)

namespace ConformalDimension.Field

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-! ## Continuous versions -/

/-- `u` has Lipschitz `L²` increments. -/
def HasLipIncr (u : Rd d → WN d) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ z w : Rd d, ‖u z - u w‖ ^ 2 ≤ c * ‖z - w‖ ^ 2

/-- A continuous version of `x ↦ W(u x)` (chosen by `wns_exists_version`); `0` unless `W` is a white noise and
`u` has Lipschitz increments. -/
def contVersion (P : Measure Ω) (W : WN d → Ω → ℝ) (u : Rd d → WN d) : Rd d → Ω → ℝ := by
  classical
  exact if h : IsWhiteNoise P W ∧ HasLipIncr u then
    (HigherDimLQGMetric.wns_exists_version h.1 h.2.choose_spec.1 h.2.choose_spec.2).choose
  else fun _ _ => 0

theorem contVersion_spec (hW : IsWhiteNoise P W) {u : Rd d → WN d} (hu : HasLipIncr u) :
    (∀ ω, Continuous fun x => contVersion P W u x ω) ∧ (∀ x, Measurable (contVersion P W u x)) ∧
      ∀ x, (fun ω => contVersion P W u x ω) =ᵐ[P] W (u x) := by
  classical
  have h : IsWhiteNoise P W ∧ HasLipIncr u := ⟨hW, hu⟩
  rw [contVersion, dite_eq_left h]
  exact (HigherDimLQGMetric.wns_exists_version h.1 h.2.choose_spec.1 h.2.choose_spec.2).choose_spec

theorem continuous_contVersion (P : Measure Ω) (W : WN d → Ω → ℝ) (u : Rd d → WN d) (ω : Ω) :
    Continuous fun x => contVersion P W u x ω := by
  by_cases h : IsWhiteNoise P W ∧ HasLipIncr u
  · exact (contVersion_spec h.1 h.2).1 ω
  · classical
    rw [contVersion, dite_eq_right h]
    exact continuous_const

theorem measurable_contVersion (hW : IsWhiteNoise P W) {u : Rd d → WN d} (hu : HasLipIncr u) (x : Rd d) :
    Measurable (contVersion P W u x) :=
  (contVersion_spec hW hu).2.1 x

theorem contVersion_ae (hW : IsWhiteNoise P W) {u : Rd d → WN d} (hu : HasLipIncr u) (x : Rd d) :
    (fun ω => contVersion P W u x ω) =ᵐ[P] W (u x) :=
  (contVersion_spec hW hu).2.2 x

/-- The continuous version as a random continuous function. -/
def contVersionCM (P : Measure Ω) (W : WN d → Ω → ℝ) (u : Rd d → WN d) (ω : Ω) : C(Rd d, ℝ) :=
  ⟨fun x => contVersion P W u x ω, continuous_contVersion P W u ω⟩

@[simp] theorem contVersionCM_apply (u : Rd d → WN d) (ω : Ω) (x : Rd d) :
    contVersionCM P W u ω x = contVersion P W u x ω := rfl

theorem measurable_contVersionCM (hW : IsWhiteNoise P W) {u : Rd d → WN d} (hu : HasLipIncr u) :
    Measurable (contVersionCM P W u) :=
  ContinuousMap.measurable_iff_eval.2 (measurable_contVersion hW hu)

/-- **Indistinguishability**: two processes with continuous paths that are modifications of each other agree, almost
surely, at every point. -/
theorem ae_forall_eq_of_continuous {X Y : Rd d → Ω → ℝ} (hX : ∀ ω, Continuous fun x => X x ω)
    (hY : ∀ ω, Continuous fun x => Y x ω) (hXY : ∀ x, (fun ω => X x ω) =ᵐ[P] fun ω => Y x ω) :
    ∀ᵐ ω ∂P, ∀ x, X x ω = Y x ω := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Rd d)
  have h : ∀ᵐ ω ∂P, ∀ x ∈ D, X x ω = Y x ω := by
    rw [ae_ball_iff hDc]
    exact fun x _ => hXY x
  filter_upwards [h] with ω hω x
  exact congrFun (Continuous.ext_on hDd (hX ω) (hY ω) fun z hz => hω z hz) x

/-! ## The coarse and fine residual fields -/

theorem hasLipIncr_bandResVec {S : Set ℝ} (hS : MeasurableSet S) {b : ℝ} (hb : 0 < b) (hSb : S ⊆ Ici b) :
    HasLipIncr (bandResVec (d := d) S) :=
  ⟨kQuad d / b ^ 2, by have := kQuad_nonneg (d := d); positivity, fun z w => by
    rw [div_mul_eq_mul_div]
    exact norm_bandResVec_sub_sq_le hS hb hSb z w⟩

/-- **The residual band field** `H^⊥_S` (continuous version of `x ↦ W(1_S Π^⊥ k^{δ_x})`). -/
def bandField (P : Measure Ω) (W : WN d → Ω → ℝ) (S : Set ℝ) : Ω → C(Rd d, ℝ) :=
  contVersionCM P W (bandResVec S)

/-- **The coarse residual field** `G^c = H^⊥_{[b,∞)}`. -/
def coarseField (P : Measure Ω) (W : WN d → Ω → ℝ) (b : ℝ) : Ω → C(Rd d, ℝ) := bandField P W (Ici b)

theorem bandField_ae (hW : IsWhiteNoise P W) {S : Set ℝ} (hS : MeasurableSet S) {b : ℝ} (hb : 0 < b)
    (hSb : S ⊆ Ici b) (x : Rd d) : (fun ω => bandField P W S ω x) =ᵐ[P] W (bandResVec S x) :=
  contVersion_ae hW (hasLipIncr_bandResVec hS hb hSb) x

theorem measurable_bandField (hW : IsWhiteNoise P W) {S : Set ℝ} (hS : MeasurableSet S) {b : ℝ}
    (hb : 0 < b) (hSb : S ⊆ Ici b) : Measurable (bandField P W S) :=
  measurable_contVersionCM hW (hasLipIncr_bandResVec hS hb hSb)

theorem measurable_bandField_apply (hW : IsWhiteNoise P W) {S : Set ℝ} (hS : MeasurableSet S) {b : ℝ}
    (hb : 0 < b) (hSb : S ⊆ Ici b) (x : Rd d) : Measurable fun ω => bandField P W S ω x :=
  measurable_contVersion hW (hasLipIncr_bandResVec hS hb hSb) x

/-- **Every band field vanishes at `0`**, almost surely (B4.3(d)). -/
theorem bandField_zero_ae (hW : IsWhiteNoise P W) {S : Set ℝ} (hS : MeasurableSet S) {b : ℝ} (hb : 0 < b)
    (hSb : S ⊆ Ici b) : ∀ᵐ ω ∂P, bandField P W S ω 0 = 0 := by
  filter_upwards [bandField_ae hW hS hb hSb 0, wn_ae_zero hW] with ω h1 h2
  rw [h1, bandResVec_zero, h2]
  rfl

/-- **The fine residual field** `G^f = G − G^c` (a random distribution for every `ω`). -/
def fineField [NeZero d] (P : Measure Ω) (W : WN d → Ω → ℝ) (b : ℝ) (ω : Ω) : DistRd d :=
  residual P W ω - ofCont (coarseField P W b ω)

/-- **The split `G = G^f + G^c`** (every `ω`). -/
theorem residual_eq_fineField_add [NeZero d] (b : ℝ) (ω : Ω) :
    residual P W ω = fineField P W b ω + ofCont (coarseField P W b ω) := by
  rw [fineField, sub_add_cancel]

theorem measurable_coarseField (hW : IsWhiteNoise P W) {b : ℝ} (hb : 0 < b) :
    Measurable (coarseField P W b) :=
  measurable_bandField hW measurableSet_Ici hb subset_rfl

theorem measurable_fineField [NeZero d] (hW : IsWhiteNoise P W) {b : ℝ} (hb : 0 < b) :
    Measurable (fineField (d := d) P W b) :=
  (measurable_residual hW).sub (HigherDimLQGMetric.Measurable.ofCont (measurable_coarseField hW hb))

/-- **Stochastic Fubini for the coarse field**: `∫ φ G^c = W(1_{[b,∞)} Π^⊥ k^φ)` a.s. -/
theorem integral_mul_coarseField_ae [NeZero d] (hW : IsWhiteNoise P W) {b : ℝ} (hb : 0 < b)
    (φ : TestRd d) :
    (fun ω => ∫ x, φ x * coarseField P W b ω x) =ᵐ[P] W (bandResPart (Ici b) φ) := by
  have hu := hasLipIncr_bandResVec (d := d) measurableSet_Ici hb subset_rfl
  exact HigherDimLQGMetric.wns_ae_integral_mul_eq hW (continuous_contVersion P W _)
    (measurable_contVersion hW hu) (contVersion_ae hW hu)
    (fun R => ⟨kQuad d * R ^ 2 / b ^ 2, fun x hx => by
      refine (norm_bandResVec_sq_le measurableSet_Ici hb subset_rfl x).trans ?_
      have : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
      have := kQuad_nonneg (d := d)
      gcongr⟩)
    φ.continuous φ.hasCompactSupport
    fun g => integral_mul_inner_bandResVec measurableSet_Ici hb subset_rfl φ g

/-- **The pairings of the fine field**: if `φ` vanishes on `{‖x‖ < 2b}`, `⟨G^f, φ⟩ = W(wnsFine b φ)` a.s. -/
theorem fineField_ae [NeZero d] (hW : IsWhiteNoise P W) {b : ℝ} (hb : 0 < b) (φ : TestRd d)
    (hφ : ∀ x, φ x ≠ 0 → 2 * b ≤ ‖x‖) :
    (fun ω => fineField P W b ω φ) =ᵐ[P] W (HigherDimLQGMetric.wnsFine b φ) := by
  filter_upwards [residual_ae hW φ, integral_mul_coarseField_ae hW hb φ,
    hW.sub_ae (resVec one_le_of_neZero φ) (bandResPart (Ici b) φ)] with ω h1 h2 h3
  show residual P W ω φ - ofCont (coarseField P W b ω) φ = _
  rw [HigherDimLQGMetric.ofCont_apply, h1, ← resVec_sub_bandResPart_Ici hb φ hφ, h3, ← h2]

/-! ## (a): the noise region of the fine field -/

/-- The closed annulus `{a₁ ≤ ‖x‖ ≤ a₂}`. -/
def closedAnnulus (a₁ a₂ : ℝ) : Set (Rd d) := {x | a₁ ≤ ‖x‖ ∧ ‖x‖ ≤ a₂}

/-- The open annulus `{a₁ < ‖x‖ < a₂}`. -/
def openAnnulus (a₁ a₂ : ℝ) : Set (Rd d) := {x | a₁ < ‖x‖ ∧ ‖x‖ < a₂}

theorem isOpen_openAnnulus (a₁ a₂ : ℝ) : IsOpen (openAnnulus (d := d) a₁ a₂) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem isClosed_closedAnnulus (a₁ a₂ : ℝ) : IsClosed (closedAnnulus (d := d) a₁ a₂) :=
  (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

theorem openAnnulus_subset_closedAnnulus (a₁ a₂ : ℝ) :
    openAnnulus (d := d) a₁ a₂ ⊆ closedAnnulus a₁ a₂ := fun _ hx => ⟨hx.1.le, hx.2.le⟩

theorem isCompact_closedAnnulus (a₁ a₂ : ℝ) : IsCompact (closedAnnulus (d := d) a₁ a₂) := by
  refine (isCompact_closedBall (0 : Rd d) a₂).of_isClosed_subset (isClosed_closedAnnulus a₁ a₂) fun x hx => ?_
  rw [mem_closedBall, dist_zero_right]
  exact hx.2

theorem closedAnnulus_subset_closedBall (a₁ a₂ : ℝ) :
    closedAnnulus (d := d) a₁ a₂ ⊆ closedBall 0 a₂ := fun x hx => by
  rw [mem_closedBall, dist_zero_right]; exact hx.2

/-- The noise region `{a₁ − b < ‖y‖ < a₂ + b}` of the closed annulus at cutoff `b`. -/
def noiseRegion (a₁ a₂ b : ℝ) : Set (Rd d) := openAnnulus (a₁ - b) (a₂ + b)

theorem ne_zero_mem_closedAnnulus {φ : TestRd d} {a₁ a₂ : ℝ} (hφ : tsupport (φ : Rd d → ℝ) ⊆ closedAnnulus a₁ a₂)
    (x : Rd d) (hx : φ x ≠ 0) : a₁ ≤ ‖x‖ ∧ ‖x‖ ≤ a₂ :=
  hφ (subset_tsupport _ hx)

/-- **Lemma B5.1(a)**: if `2b ≤ a₁`, the pairings of the fine field with tests supported in the closed annulus
`{a₁ ≤ ‖x‖ ≤ a₂}` are measurable for the (completed) noise σ-algebra of `(0, b) × {a₁ − b < ‖y‖ < a₂ + b}`. -/
theorem fieldSigmaOn_fineField_le [NeZero d] (hW : IsWhiteNoise P W) {b a₁ a₂ : ℝ} (hb : 0 < b)
    (ha : 2 * b ≤ a₁) :
    HigherDimLQGMetric.fieldSigmaOn (fineField P W b) (closedAnnulus a₁ a₂) ≤
      HigherDimLQGMetric.wnsSigma P W (noiseRegion a₁ a₂ b) b := by
  rw [HigherDimLQGMetric.fieldSigmaOn, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  refine iSup_le fun ψ => ?_
  rw [MeasurableSpace.comap_comp]
  refine Measurable.comap_le ?_
  have hψ : tsupport (ψ.1 : Rd d → ℝ) ⊆ closedAnnulus a₁ a₂ := ψ.2
  exact HigherDimLQGMetric.measurable_wnsSigma_of_ae_eq
    ((HigherDimLQGMetric.measurable_distOn_apply ψ.1).comp (measurable_fineField hW hb))
    (wnsFine_mem_wnsNoiseSpace hb ψ.1 (ne_zero_mem_closedAnnulus hψ))
    (fineField_ae hW hb ψ.1 fun x hx => ha.trans (ne_zero_mem_closedAnnulus hψ x hx).1)

/-! ## (b): the fine field is an LGF plus a continuous function away from `0` -/

theorem hasLipIncr_wnsPt {b : ℝ} (hb : 0 < b) : HasLipIncr (HigherDimLQGMetric.wnsPt (d := d) b) := by
  obtain ⟨L, hL0, hL⟩ := HigherDimLQGMetric.exists_norm_wnsPt_sub_sq_le (d := d)
  refine ⟨L / b ^ 2, by positivity, fun z w => ?_⟩
  rw [div_mul_eq_mul_div]
  exact hL b hb z w

/-- The continuous coarse LGF field `g_b`: a continuous version of `x ↦ W(wnsPt b x)` (HigherDimLQGMetric). -/
def lgfCoarse (P : Measure Ω) (W : WN d → Ω → ℝ) (b : ℝ) : Ω → C(Rd d, ℝ) :=
  contVersionCM P W (HigherDimLQGMetric.wnsPt b)

theorem measurable_lgfCoarse (hW : IsWhiteNoise P W) {b : ℝ} (hb : 0 < b) :
    Measurable (lgfCoarse (d := d) P W b) :=
  measurable_contVersionCM hW (hasLipIncr_wnsPt hb)

/-- **Lemma B5.1(b)**: on every open set `U ⊆ {‖x‖ ≥ 2b}`, almost surely `G^f|_U = (h − g_b)|_U`, where `h` is
HigherDimLQGMetric's realization of the whole-space LGF by `W` (`lgfReal`) and `g_b` the continuous coarse LGF field. -/
theorem ae_restrictTo_fineField [NeZero d] (hW : IsWhiteNoise P W) {b : ℝ} (hb : 0 < b)
    (U : TopologicalSpace.Opens (Rd d)) (hU : (U : Set (Rd d)) ⊆ {x | 2 * b ≤ ‖x‖}) :
    ∀ᵐ ω ∂P, restrictTo U (fineField P W b ω) =
      restrictTo U (lgfReal P W ω - ofCont (lgfCoarse P W b ω)) := by
  have hu := hasLipIncr_wnsPt (d := d) hb
  have hj : ∀ j : ℕ × ℕ, ∀ᵐ ω ∂P,
      restrictTo U (fineField P W b ω) (HigherDimLQGMetric.distGen U j) =
        restrictTo U (lgfReal P W ω - ofCont (lgfCoarse P W b ω)) (HigherDimLQGMetric.distGen U j) := by
    intro j
    set ψ : TestRd d := HigherDimLQGMetric.testIncl U (HigherDimLQGMetric.distGen U j) with hψ
    have hψs : ∀ x, ψ x ≠ 0 → 2 * b ≤ ‖x‖ := fun x hx => by
      have h1 : x ∈ tsupport (ψ : Rd d → ℝ) := subset_tsupport _ hx
      rw [hψ, HigherDimLQGMetric.coe_testIncl] at h1
      exact hU ((HigherDimLQGMetric.distGen U j).tsupport_subset h1)
    have h2 := HigherDimLQGMetric.ae_wnsFine_apply hW (lgfReal_ae hW) hb (continuous_contVersion P W _)
      (measurable_contVersion hW hu) (contVersion_ae hW hu) ψ
    filter_upwards [fineField_ae hW hb ψ hψs, h2] with ω h1 h2
    rw [HigherDimLQGMetric.restrictTo_apply, HigherDimLQGMetric.restrictTo_apply, ← hψ, h1, ← h2]
    rfl
  filter_upwards [ae_all_iff.2 hj] with ω hω
  exact HigherDimLQGMetric.injective_distOn_pairings U (funext hω)

/-- `h − g_b` is an LGF plus a continuous function (`IsLGFPlusCont`). -/
theorem isLGFPlusCont_lgfReal_sub [NeZero d] (hW : IsWhiteNoise P W) {b : ℝ} (hb : 0 < b) :
    HigherDimLQGMetric.IsLGFPlusCont (fun ω => lgfReal P W ω - ofCont (lgfCoarse (d := d) P W b ω)) P := by
  refine ⟨(measurable_lgfReal hW).sub (HigherDimLQGMetric.Measurable.ofCont (measurable_lgfCoarse hW hb)),
    fun ω => -lgfCoarse P W b ω, (measurable_lgfCoarse hW hb).neg, ?_⟩
  have e : (fun ω => lgfReal P W ω - ofCont (lgfCoarse (d := d) P W b ω) - ofCont (-lgfCoarse P W b ω)) =
      lgfReal P W := by
    funext ω
    rw [HigherDimLQGMetric.ofCont_neg, sub_neg_eq_add, sub_add_cancel]
  rw [e]
  exact isWholeSpaceLGF_lgfReal hW

/-- **Lemma B5.1(b), packaged**: away from `0`, the fine field is (the restriction of) a whole-space LGF plus a
random continuous function. -/
theorem exists_isLGFPlusCont_restrictTo_fineField [NeZero d] (hW : IsWhiteNoise P W) {b : ℝ} (hb : 0 < b)
    (U : TopologicalSpace.Opens (Rd d)) (hU : (U : Set (Rd d)) ⊆ {x | 2 * b ≤ ‖x‖}) :
    ∃ h : Ω → DistRd d, HigherDimLQGMetric.IsLGFPlusCont h P ∧
      ∀ᵐ ω ∂P, restrictTo U (fineField P W b ω) = restrictTo U (h ω) :=
  ⟨_, isLGFPlusCont_lgfReal_sub hW hb, ae_restrictTo_fineField hW hb U hU⟩

end ConformalDimension.Field
