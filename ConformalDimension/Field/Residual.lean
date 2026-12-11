import ConformalDimension.Field.RadialBM
import ConformalDimension.Field.StochFubini
import HigherDimLQGMetric.LGF.GramLaw

/-!
# The field (3.1), the radial part `P(B)` and the residual `G` on the white-noise space (blueprint B §B4.1–B4.3)

For every white noise `W` on a probability space `(Ω, P)` (e.g. that of `HigherDimLQGMetric.exists_wn_realization`):

* `lgfReal P W`: HigherDimLQGMetric's white-noise realization of the whole-space LGF (`lgfOf` of the chosen continuous
  box field), `⟨h, φ⟩ = W(gramVec (φ − (∫φ)θ))` a.s.;
* `field31 P W = h + c`, `c = −W(wnsPt 1 0)` (the paper's pinning): **the field (3.1)**, `⟨h^{(3.1)}, φ⟩ = W(k^φ)` a.s.
  (`field31_ae`), a whole-space LGF (`isWholeSpaceLGF_field31`), equal to any realization of the LGF from `W` plus the
  random constant `c` almost surely as distributions (`ae_field31_eq_addConst`);
* `radialPart P W = P(B)` (pathwise, `B = radialBM P W`), `⟨P(B), φ⟩ = W(Π k^φ)` a.s. (`radialPart_ae`, stochastic Fubini);
* `residual P W = h^{(3.1)} − P(B)` (**the residual field `G`**), so `h^{(3.1)} = P(B) + G` for every `ω` (`field31_eq`),
  `⟨G, φ⟩ = W(Π^⊥ k^φ)` a.s. (`residual_ae`): centred Gaussian (`isGaussianProcess_residual`, `integral_residual`,
  `covariance_residual`) and independent of `B` (`indepFun_radialBM_residual`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (DistRd TestRd addConst)

namespace ConformalDimension.Field

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

theorem one_le_of_neZero [NeZero d] : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (NeZero.ne d)

/-! ## The existing realization `h` and the field (3.1) -/

/-- The continuous box field `x ↦ W(gramVec (boxDens x))` of `HigherDimLQGMetric.exists_continuous_boxField` (chosen). -/
def boxFieldOf [NeZero d] (P : Measure Ω) (W : WN d → Ω → ℝ) : Rd d → Ω → ℝ := by
  classical
  exact if hW : IsWhiteNoise P W then (HigherDimLQGMetric.exists_continuous_boxField hW).choose
    else fun _ _ => 0

theorem boxFieldOf_eq [NeZero d] (hW : IsWhiteNoise P W) :
    boxFieldOf P W = (HigherDimLQGMetric.exists_continuous_boxField hW).choose := by
  simp only [boxFieldOf, hW, dite_true]

theorem continuous_boxFieldOf [NeZero d] (P : Measure Ω) (W : WN d → Ω → ℝ) (ω : Ω) :
    Continuous fun x => boxFieldOf P W x ω := by
  by_cases hW : IsWhiteNoise P W
  · rw [boxFieldOf_eq hW]; exact (HigherDimLQGMetric.exists_continuous_boxField hW).choose_spec.1 ω
  · simp only [boxFieldOf, hW, dite_false]; exact continuous_const

theorem measurable_boxFieldOf [NeZero d] (hW : IsWhiteNoise P W) (x : Rd d) :
    Measurable (boxFieldOf P W x) := by
  rw [boxFieldOf_eq hW]; exact (HigherDimLQGMetric.exists_continuous_boxField hW).choose_spec.2.1 x

theorem boxFieldOf_ae [NeZero d] (hW : IsWhiteNoise P W) (x : Rd d) :
    (fun ω => boxFieldOf P W x ω) =ᵐ[P]
      W (HigherDimLQGMetric.gramVec (HigherDimLQGMetric.boxDens x.ofLp)) := by
  rw [boxFieldOf_eq hW]; exact (HigherDimLQGMetric.exists_continuous_boxField hW).choose_spec.2.2 x

/-- **HigherDimLQGMetric's realization of the whole-space LGF** from the white noise `W`
(the construction of `exists_wn_realization`): `⟨h, φ⟩ = (−1)^d ∫ Y ∂₁⋯∂_d φ`. -/
def lgfReal [NeZero d] (P : Measure Ω) (W : WN d → Ω → ℝ) : Ω → DistRd d :=
  HigherDimLQGMetric.lgfOf (boxFieldOf P W) (continuous_boxFieldOf P W)

theorem measurable_lgfReal [NeZero d] (hW : IsWhiteNoise P W) : Measurable (lgfReal P W) :=
  HigherDimLQGMetric.measurable_lgfOf _ _ (measurable_boxFieldOf hW)

theorem isWholeSpaceLGF_lgfReal [NeZero d] (hW : IsWhiteNoise P W) :
    HigherDimLQGMetric.IsWholeSpaceLGF (lgfReal P W) P :=
  HigherDimLQGMetric.isWholeSpaceLGF_lgfOf hW _ (measurable_boxFieldOf hW) (boxFieldOf_ae hW)

theorem lgfReal_ae [NeZero d] (hW : IsWhiteNoise P W) (φ : TestRd d) :
    (fun ω => lgfReal P W ω φ) =ᵐ[P] W (HigherDimLQGMetric.gramVec (HigherDimLQGMetric.subTheta φ)) :=
  HigherDimLQGMetric.ae_lgfOf_apply hW _ (measurable_boxFieldOf hW) (boxFieldOf_ae hW) φ

/-- The random constant `c = −W(wnsPt 1 0)` relating the two pinnings (`−` the coarse field of scales `≥ 1` at `0`). -/
def pinConst (W : WN d → Ω → ℝ) (ω : Ω) : ℝ := -W (HigherDimLQGMetric.wnsPt 1 (0 : Rd d)) ω

/-- **The field (3.1)**: `h^{(3.1)} = h + c`, with `⟨h^{(3.1)}, φ⟩ = W(k^φ)` a.s. (`field31_ae`). -/
def field31 [NeZero d] (P : Measure Ω) (W : WN d → Ω → ℝ) (ω : Ω) : DistRd d :=
  addConst (lgfReal P W ω) (pinConst W ω)

theorem field31_apply [NeZero d] (ω : Ω) (φ : TestRd d) :
    field31 P W ω φ = lgfReal P W ω φ + pinConst W ω * ∫ x, φ x :=
  HigherDimLQGMetric.addConst_apply _ _ φ

theorem measurable_field31 [NeZero d] (hW : IsWhiteNoise P W) : Measurable (field31 P W) :=
  HigherDimLQGMetric.Measurable.addConst (measurable_lgfReal hW) (hW.measurable _).neg

theorem kVec_ae [NeZero d] (hW : IsWhiteNoise P W) (φ : TestRd d) :
    W (kVec φ) =ᵐ[P] fun ω => W (HigherDimLQGMetric.gramVec (HigherDimLQGMetric.subTheta φ)) ω +
      pinConst W ω * ∫ x, φ x := by
  filter_upwards [hW.sub_ae (HigherDimLQGMetric.gramVec (HigherDimLQGMetric.subTheta φ))
      ((∫ x, φ x) • HigherDimLQGMetric.wnsPt 1 (0 : Rd d)),
    hW.smul_ae (∫ x, φ x) (HigherDimLQGMetric.wnsPt 1 (0 : Rd d))] with ω h1 h2
  rw [kVec, h1, h2, pinConst]; ring

/-- **(3.1)**: `⟨h^{(3.1)}, φ⟩ = W(k^φ)` almost surely, for every test function `φ`. -/
theorem field31_ae [NeZero d] (hW : IsWhiteNoise P W) (φ : TestRd d) :
    (fun ω => field31 P W ω φ) =ᵐ[P] W (kVec φ) := by
  filter_upwards [lgfReal_ae hW φ, kVec_ae hW φ] with ω h1 h2
  rw [field31_apply, h1, h2]

/-- **`h^{(3.1)}` is a whole-space LGF.** -/
theorem isWholeSpaceLGF_field31 [NeZero d] (hW : IsWhiteNoise P W) :
    HigherDimLQGMetric.IsWholeSpaceLGF (field31 P W) P :=
  (isWholeSpaceLGF_lgfReal hW).addConst (hW.measurable _).neg

/-- **Relation to any realization of the LGF by `W`** (e.g. the `h` of `exists_wn_realization`): if
`⟨h, φ⟩ = W(gramVec (φ − (∫φ)θ))` a.s. for every `φ`, then almost surely `h^{(3.1)} = h + c` as distributions. -/
theorem ae_field31_eq_addConst [NeZero d] (hW : IsWhiteNoise P W) {h : Ω → DistRd d}
    (hh : ∀ φ : TestRd d, (fun ω => h ω φ) =ᵐ[P]
      W (HigherDimLQGMetric.gramVec (HigherDimLQGMetric.subTheta φ))) :
    ∀ᵐ ω ∂P, field31 P W ω = addConst (h ω) (pinConst W ω) := by
  have hj : ∀ j : ℕ × ℕ, ∀ᵐ ω ∂P, field31 P W ω (HigherDimLQGMetric.distGen ⊤ j) =
      addConst (h ω) (pinConst W ω) (HigherDimLQGMetric.distGen ⊤ j) := fun j => by
    filter_upwards [lgfReal_ae hW (HigherDimLQGMetric.distGen ⊤ j), hh (HigherDimLQGMetric.distGen ⊤ j)]
      with ω h1 h2
    rw [field31_apply, HigherDimLQGMetric.addConst_apply, h1, h2]
  filter_upwards [ae_all_iff.2 hj] with ω hω
  exact HigherDimLQGMetric.injective_distOn_pairings ⊤ (funext hω)

/-- **The field (3.1) on the white noise of `exists_wn_realization`**: there are a white noise `W` on
`(ℕ → ℝ, stdP)` and HigherDimLQGMetric's realization `h` of the LGF with `⟨h, φ⟩ = W(gramVec (φ − (∫φ)θ))` a.s., such
that almost surely `h^{(3.1)}(W) = h + c` as distributions. -/
theorem exists_wn_realization_field31 [NeZero d] :
    ∃ (W : WN d → (ℕ → ℝ) → ℝ) (h : (ℕ → ℝ) → DistRd d),
      IsWhiteNoise LQGDimension.ExistAsm.stdP W ∧
      HigherDimLQGMetric.IsWholeSpaceLGF h LQGDimension.ExistAsm.stdP ∧
      (∀ φ : TestRd d, (fun ω => h ω φ) =ᵐ[LQGDimension.ExistAsm.stdP]
        W (HigherDimLQGMetric.gramVec (HigherDimLQGMetric.subTheta φ))) ∧
      ∀ᵐ ω ∂LQGDimension.ExistAsm.stdP,
        field31 LQGDimension.ExistAsm.stdP W ω = addConst (h ω) (pinConst W ω) := by
  obtain ⟨W, h, hW, hh, hpair⟩ := HigherDimLQGMetric.exists_wn_realization (d := d) one_le_of_neZero
  exact ⟨W, h, hW, hh, hpair, ae_field31_eq_addConst hW hpair⟩

/-! ## The radial part `P(B)` -/

/-- **The radial part `P(B)`** (pathwise, `B = radialBM P W`). -/
def radialPart (P : Measure Ω) (W : WN d → Ω → ℝ) (ω : Ω) : DistRd d := projPDist (radialBM P W ω)

theorem measurable_radialBM_uncurry (hW : IsWhiteNoise P W) :
    Measurable fun p : Ω × ℝ => radialBM P W p.1 p.2 := by
  have h1 : ∀ t : ℝ, Measurable fun ω => radialBM P W ω t := fun t =>
    (continuous_eval_const t).measurable.comp (measurable_radialBM hW)
  have h2 : ∀ ω : Ω, Continuous fun t : ℝ => radialBM P W ω t := fun ω => (radialBM P W ω).continuous
  have h3 : Measurable (Function.uncurry fun (t : ℝ) (ω : Ω) => radialBM P W ω t) :=
    measurable_uncurry_of_continuous_of_measurable h2 h1
  have h := h3.comp (measurable_swap (α := Ω) (β := ℝ))
  have e : ((Function.uncurry fun (t : ℝ) (ω : Ω) => radialBM P W ω t) ∘ Prod.swap) =
      fun p : Ω × ℝ => radialBM P W p.1 p.2 := by
    funext ⟨ω, t⟩
    rfl
  rwa [e] at h

theorem radialPart_apply [NeZero d] (ω : Ω) (φ : TestRd d) :
    radialPart P W ω φ = ∫ t, radialBM P W ω t * psiPhi φ t :=
  projPDist_apply_eq_integral_psi one_le_of_neZero (linGrowth_radialBM P W ω)
    (radialBM P W ω).continuous.measurable φ

theorem measurable_radialPart [NeZero d] (hW : IsWhiteNoise P W) : Measurable (radialPart (d := d) P W) := by
  refine HigherDimLQGMetric.measurable_distOn_iff.2 fun φ => ?_
  simp_rw [radialPart_apply]
  exact ((measurable_radialBM_uncurry hW).mul ((continuous_psiPhi φ).measurable.comp measurable_snd)
    ).stronglyMeasurable.integral_prod_right'.measurable

theorem integrable_psiPhi_mul_norm_bmVec_sq [NeZero d] (φ : TestRd d) :
    Integrable fun t => psiPhi φ t * ‖bmVec (d := d) t‖ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_psiPhi_le (one_le_of_neZero (d := d)) φ
  refine (integrable_one_add_abs_mul_exp_neg_abs.const_mul C).mono'
    (((continuous_psiPhi φ).mul (continuous_abs)).aestronglyMeasurable.congr
      (Eventually.of_forall fun t => by simp only [Pi.mul_apply, norm_bmVec_sq]))
    (Eventually.of_forall fun t => ?_)
  rw [norm_bmVec_sq, Real.norm_eq_abs, abs_mul, abs_abs]
  calc |psiPhi φ t| * |t| ≤ (C * Real.exp (-|t|)) * (1 + |t|) :=
        mul_le_mul (hC t) (by linarith) (abs_nonneg _) (by positivity)
    _ = C * ((1 + |t|) * Real.exp (-|t|)) := by ring

/-- **`⟨P(B), φ⟩ = W(Π k^φ)` almost surely** (the pathwise integral `∫ B_t ψ_φ(t) dt` is the Wiener integral;
stochastic Fubini). -/
theorem radialPart_ae [NeZero d] (hW : IsWhiteNoise P W) (φ : TestRd d) :
    (fun ω => radialPart P W ω φ) =ᵐ[P] W (radVec one_le_of_neZero φ) := by
  have h := wn_ae_integral_mul_eq (ν := (volume : Measure ℝ)) hW (u := fun t => bmVec (d := d) t)
    (Y := fun t ω => radialBM P W ω t) (measurable_radialBM_uncurry hW) (radialBM_ae hW)
    (continuous_psiPhi φ).measurable (integrable_psiPhi one_le_of_neZero φ)
    (integrable_psiPhi_mul_norm_bmVec_sq φ)
    (fun g => (inner_radVec_eq_integral one_le_of_neZero φ g).symm)
  filter_upwards [h] with ω hω
  rw [radialPart_apply, ← hω]
  exact integral_congr_ae (Eventually.of_forall fun t => mul_comm _ _)

/-! ## The residual `G` -/

/-- **The residual field `G = h^{(3.1)} − P(B)`** (blueprint Definition B4.2(b)). -/
def residual [NeZero d] (P : Measure Ω) (W : WN d → Ω → ℝ) (ω : Ω) : DistRd d :=
  field31 P W ω - radialPart P W ω

/-- **`h^{(3.1)} = P(B) + G`**, for every `ω`. -/
theorem field31_eq [NeZero d] (ω : Ω) : field31 P W ω = radialPart P W ω + residual P W ω := by
  rw [residual]; abel

theorem measurable_residual [NeZero d] (hW : IsWhiteNoise P W) : Measurable (residual (d := d) P W) := by
  refine HigherDimLQGMetric.measurable_distOn_iff.2 fun φ => ?_
  have h1 := HigherDimLQGMetric.measurable_distOn_iff.1 (measurable_field31 hW) φ
  have h2 := HigherDimLQGMetric.measurable_distOn_iff.1 (measurable_radialPart hW) φ
  exact h1.sub h2

/-- **`⟨G, φ⟩ = W(Π^⊥ k^φ)` almost surely.** -/
theorem residual_ae [NeZero d] (hW : IsWhiteNoise P W) (φ : TestRd d) :
    (fun ω => residual P W ω φ) =ᵐ[P] W (resVec one_le_of_neZero φ) := by
  filter_upwards [field31_ae hW φ, radialPart_ae hW φ,
    hW.sub_ae (kVec φ) (radVec one_le_of_neZero φ)] with ω h1 h2 h3
  rw [residual, sub_apply, h1, h2, resVec, h3]

/-- **`G` is a centred Gaussian process** (Lemma B4.3(a)). -/
theorem isGaussianProcess_residual [NeZero d] (hW : IsWhiteNoise P W) :
    IsGaussianProcess (fun (φ : TestRd d) ω => residual P W ω φ) P :=
  (hW.isGaussianProcess_comp fun φ : TestRd d => resVec one_le_of_neZero φ).congr
    fun φ => (residual_ae hW φ).symm

theorem integral_residual [NeZero d] (hW : IsWhiteNoise P W) (φ : TestRd d) :
    ∫ ω, residual P W ω φ ∂P = 0 := by
  rw [integral_congr_ae (residual_ae hW φ), hW.integral_eq_zero]

/-- The covariance of `G`: `Cov(⟨G,φ⟩, ⟨G,ψ⟩) = ⟪Π^⊥ k^φ, Π^⊥ k^ψ⟫`. -/
theorem covariance_residual [NeZero d] (hW : IsWhiteNoise P W) (φ ψ : TestRd d) :
    cov[fun ω => residual P W ω φ, fun ω => residual P W ω ψ; P] =
      ⟪resVec (one_le_of_neZero (d := d)) φ, resVec one_le_of_neZero ψ⟫ := by
  rw [HigherDimLFPP.covariance_congr_ae (residual_ae hW φ) (residual_ae hW ψ), hW.cov_eq]

/-! ## Independence of `B` and `G` -/

theorem measurableSet_continuousMap_iff {s : Set C(ℝ, ℝ)} (hs : MeasurableSet s) :
    ∃ s' : Set (ℝ → ℝ), MeasurableSet s' ∧ (fun f : C(ℝ, ℝ) => (f : ℝ → ℝ)) ⁻¹' s' = s := by
  let c : C(ℝ, ℝ) → (ℝ → ℝ) := fun f => f
  have hc : Measurable c := measurable_pi_iff.2 fun t => (continuous_eval_const t).measurable
  have hmeas : (ContinuousMap.measurableSpace : MeasurableSpace C(ℝ, ℝ)) ≤
      MeasurableSpace.comap c MeasurableSpace.pi := by
    show borel C(ℝ, ℝ) ≤ _
    rw [ContinuousMap.borel_eq_iSup_comap_eval]
    refine iSup_le fun t => ?_
    rw [← BorelSpace.measurable_eq (α := ℝ), ← measurable_iff_comap_le]
    exact (measurable_pi_apply t).comp (comap_measurable c)
  exact hmeas s hs

/-- **`G` is independent of the radial Brownian motion `B`** (Lemma B4.3(a); orthogonality `Π^⊥ k^φ ⊥ b_t`). -/
theorem indepFun_radialBM_residual [NeZero d] (hW : IsWhiteNoise P W) :
    IndepFun (radialBM P W) (residual (d := d) P W) P := by
  have hI := hW.indepFun_of_ae_eq (fun t : ℝ => bmVec (d := d) t)
    (fun φ : TestRd d => resVec one_le_of_neZero φ)
    (fun s φ => by rw [real_inner_comm]; exact inner_resVec_bmVec one_le_of_neZero φ s)
    (X := fun t ω => radialBM P W ω t) (Y := fun φ ω => residual P W ω φ)
    (radialBM_ae hW) (residual_ae hW)
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hI ⊢
  intro s t hs ht
  obtain ⟨s', hs', rfl⟩ := measurableSet_continuousMap_iff hs
  obtain ⟨t', ht', rfl⟩ := ht
  exact hI s' t' hs' ht'

end ConformalDimension.Field
