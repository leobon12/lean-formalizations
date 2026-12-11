import PositiveQMetric.S08.B_Bridge
import PositiveQMetric.S08.B_Fallback
import PositiveQMetric.S08.FallbackBranchFull
import PositiveQMetric.S08.SupMoments

/-!
# SV-08.13 for the cubical template: Proposition 8.2 with the fallback discharged (PR-SV-08-B)

Proposition 8.2, (8.2), paper text lines 1674–1735. Template (forward prover's vocabulary): test
band `s08TestBand r₀ r₁ = {r₀ ≤ ‖x‖_∞ ≤ r₁}`, working region `V = s08Band (r₀-η) (r₁+η)`; a crossing
arm for `D_N(ω)` is a `D`-curve on `[0,1]` of finite length, Euclidean-continuous, inside the test band,
from the inner cube (`‖P 0‖_∞ ≤ r₀`) to the outer boundary (`‖P 1‖_∞ ≥ r₁`) (`S08TemplateArm`); the
attachment cost is the actual internal set distance in `V` (`s08InternalAtt`); arm length is `len_D`.
`D_N(ω)` is any metric whose internal distances are at most the LFPP distances of `X_N(ω)` and whose
distances dominate the whole-space LFPP distance (the two hypotheses of the forward prover's
SV-08.5–SV-08.9 theorems).

* `s08_template_fallbackBranchInput` — the forward prover's `s08_fallback_branch` (SV-08.9) gives
  `S08FallbackBranchInput` for the template, with `F_{N,L} = s08FallbackBudget …` on the buffer
  `cbox 0 (r₁+η)`;
* `s08_template_fallbackMomentInput` — `fallback_budget_moment` (SV-08.10) gives
  `S08FallbackMomentInput` for that `F`, from Lemma 2.5(1) and (7.3);
* `s08_prop82_template` — Proposition 8.2 / (8.2) for the template, conditional only on the
  conclusions of SV-08.4 (depth tail), SV-08.5–SV-08.7 (good branch on record outcomes, envelope
  moments) and the §2/§7 inputs of the forward prover (`S08AbsoluteSupMomentInput`,
  `S08EnvelopeRatiosInput`).
-/

noncomputable section
open Set MeasureTheory
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal

namespace PositiveQMetric

variable {d : ℕ} {Ω : Type*}

/-- A crossing arm of the template for the metric `D` (forward prover's arm hypotheses). -/
def S08TemplateArm (D : ExtMetric (Space d)) (r₀ r₁ : ℝ) (P : ℝ → Space d) : Prop :=
  D.IsCurve P 0 1 ∧ D.len P 0 1 ≠ ⊤ ∧ ContinuousOn P (Icc 0 1) ∧
    MapsTo P (Icc 0 1) (s08TestBand r₀ r₁) ∧ (∀ i, |P 0 i| ≤ r₀) ∧ ∃ i, r₁ ≤ |P 1 i|

/-- The template fallback budget on the buffer `cbox 0 (r₁+η)`. -/
def s08TemplateFbBudget (r₁ η : ℝ) (J₀ : ℕ) (b ξ : ℝ) (B : ℕ → ℝ)
    (X : ℕ → Ω → C(Space d, ℝ)) (N L : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (s08FallbackBudget (s08FallbackCf d r₁ η) B d N L J₀ b ξ
    (sSup (X N ω '' cbox 0 (r₁ + η))) (sInf (X N ω '' cbox 0 (r₁ + η))))

/-- **SV-08.9 → `S08FallbackBranchInput`** for the template (from `s08_fallback_branch`). -/
theorem s08_template_fallbackBranchInput (hd : 3 ≤ d) {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀)
    (hr : r₀ < r₁) (hη : 0 < η) (hηr : η ≤ r₀) {ξ b : ℝ} (hξ : 0 < ξ) (hb : 0 < b) (J₀ : ℕ)
    (hJ₀η : rscale J₀ ≤ η / 4) (hJ₀r : rscale J₀ ≤ r₀ / 4) (B : ℕ → ℝ) (hB : ∀ n, 0 < B n)
    (X : ℕ → Ω → C(Space d, ℝ)) (D : ℕ → Ω → ExtMetric (Space d))
    (hDup : ∀ N ω (U : Set (Space d)), IsOpen U → ∀ (x y : Space d) (hx : x ∈ U) (hy : y ∈ U),
      (D N ω).internal U (⟨x, hx⟩, ⟨y, hy⟩) ≤ weightedDistanceIn ξ (X N ω) U x y)
    (hDlow : ∀ N ω x y, ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric ξ (X N ω) x y) ≤
      D N ω (x, y)) :
    S08FallbackBranchInput (s08Band (r₀ - η) (r₁ + η)) (fun _ => True)
      (fun N ω P => S08TemplateArm (D N ω) r₀ r₁ P) (s08InternalAtt (s08Band (r₀ - η) (r₁ + η)) D)
      (fun N ω P => (D N ω).len P 0 1) (fun N ω x => ENNReal.ofReal (Real.exp (ξ * X N ω x))) B
      (s08TemplateFbBudget r₁ η J₀ b ξ B X) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hC : 0 < Real.sqrt d / 2 / (r₁ - r₀) := by
    have : 0 < r₁ - r₀ := by linarith
    have : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
    positivity
  refine ⟨Real.sqrt d / 2 / (r₁ - r₀), b, hC, hb, fun N L _ ω => ?_⟩
  obtain ⟨G, hconn, hsub, hmass, hatt⟩ := s08_fallback_branch hd hr₀ hr hη hηr hξ hb.le J₀ hJ₀η
    hJ₀r B hB N L (X N ω)
  refine ⟨G, hsub, hconn, trivial, hmass, fun P hP => ?_⟩
  obtain ⟨hcurve, -, -, hband, hstart, hend⟩ := hP
  refine (hatt (D N ω) (hDup N ω) (hDlow N ω) P hcurve hband hstart hend).trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) le_rfl)
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 2
  ring

/-- **SV-08.10 → `S08FallbackMomentInput`** for the template budget (from
`fallback_budget_moment`, conditional on Lemma 2.5(1) and (7.3)). -/
theorem s08_template_fallbackMomentInput (hd : 3 ≤ d) [MeasurableSpace Ω] (μ : Measure Ω)
    {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η) (J₀ : ℕ) {ξ b : ℝ} (hξ : 0 < ξ)
    (hb : 0 ≤ b) {B Cn : ℕ → ℝ} {χ ηe : ℝ} (hB : ∀ n, 0 < B n)
    (hratio : S08EnvelopeRatiosInput B Cn χ ηe)
    (X : ℕ → Ω → C(Space d, ℝ)) (hX : ∀ N x, Measurable fun ω => X N ω x)
    (hsup : S08AbsoluteSupMomentInput μ X) :
    S08FallbackMomentInput μ (s08TemplateFbBudget r₁ η J₀ b ξ B X) := by
  have hd1 : 1 ≤ d := by omega
  have hKc : IsCompact (cbox (0 : Space d) (r₁ + η)) := HigherDimLQGMetric.DGZ.isCompact_cbox _ _
  have hSm : ∀ N, Measurable fun ω => sSup (X N ω '' cbox (0 : Space d) (r₁ + η)) :=
    fun N => measurable_sSup_image hKc (hX N)
  have hIm : ∀ N, Measurable fun ω => sInf (X N ω '' cbox (0 : Space d) (r₁ + η)) :=
    fun N => measurable_sInf_image hKc (hX N)
  have hCf : 0 ≤ s08FallbackCf d r₁ η := by
    unfold s08FallbackCf
    exact mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
  refine ⟨fun N L => ?_, fun r hr' => ?_⟩
  · unfold s08TemplateFbBudget s08FallbackBudget
    refine ENNReal.measurable_ofReal.comp ?_
    have hJ : Measurable fun ω => armFallbackDepth N L J₀ b ξ
        (sSup (X N ω '' cbox (0 : Space d) (r₁ + η))) (sInf (X N ω '' cbox (0 : Space d) (r₁ + η))) := by
      unfold armFallbackDepth
      exact (measurable_const.add (measurable_const.add ((measurable_const.mul
        ((hSm N).sub (hIm N))).div_const _)).nat_ceil).add_const _
    have h2 : Measurable fun ω => (2 : ℝ) ^ ((d - 1) * armFallbackDepth N L J₀ b ξ
        (sSup (X N ω '' cbox (0 : Space d) (r₁ + η))) (sInf (X N ω '' cbox (0 : Space d) (r₁ + η)))) :=
      (measurable_from_nat (f := fun n : ℕ => (2 : ℝ) ^ ((d - 1) * n))).comp hJ
    exact (measurable_const.mul h2).mul (Real.measurable_exp.comp (measurable_const.mul (hSm N)))
  · obtain ⟨A, hA, hmom⟩ := fallback_budget_moment hd1 μ X hsup hratio hB hCf hb hξ J₀ hKc
      ⟨0, fun i => by simp; linarith⟩ (R := r₁ + η) (by linarith) (fun x hx => hx) (r / 2)
      (by linarith)
    refine ⟨A, hA.le, fun N L _ => ?_⟩
    have := hmom N L
    rwa [show 2 * (r / 2) = r by ring] at this

/-- **SV-08.13: Proposition 8.2 / (8.2) for the cubical template.** Conditional only on the
conclusions of SV-08.4 (`S08DepthTailInput`), SV-08.5–SV-08.7 (`S08GoodBranchInput`,
`S08EnvelopeMomentInput`) and the forward prover's §2/§7 inputs (`S08AbsoluteSupMomentInput`,
`S08EnvelopeRatiosInput`); the fallback branch (SV-08.9, SV-08.10) is proved. There are `L₁ ≥ 1`,
`C, c > 0`, cores `good`, `fb` chosen before the arms, such that for `N` and `L ≥ L₁` the three-branch
core `𝒦_{N,L}` and budget `Y_{N,L}` satisfy (8.2) on **every** outcome, for every finite family of
template crossing arms. -/
theorem s08_prop82_template (hd : 3 ≤ d) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η)
    (hηr : η ≤ r₀) {ξ : ℝ} (hξ : 0 < ξ) (J₀ : ℕ) (hJ₀η : rscale J₀ ≤ η / 4)
    (hJ₀r : rscale J₀ ≤ r₀ / 4) {B Cn R : ℕ → ℝ} {χ ηe : ℝ} (hB : ∀ n, 0 < B n)
    (hR : ∀ N, 1 ≤ R N) (hratio : S08EnvelopeRatiosInput B Cn χ ηe)
    (X : ℕ → Ω → C(Space d, ℝ)) (hX : ∀ N x, Measurable fun ω => X N ω x)
    (hsup : S08AbsoluteSupMomentInput μ X) (D : ℕ → Ω → ExtMetric (Space d))
    (hDup : ∀ N ω (U : Set (Space d)), IsOpen U → ∀ (x y : Space d) (hx : x ∈ U) (hy : y ∈ U),
      (D N ω).internal U (⟨x, hx⟩, ⟨y, hy⟩) ≤ weightedDistanceIn ξ (X N ω) U x y)
    (hDlow : ∀ N ω x y, ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric ξ (X N ω) x y) ≤
      D N ω (x, y))
    (L₀ : ℕ) (E : ℕ → ℕ → Set Ω) (hdepth : S08DepthTailInput μ E L₀)
    (Z : ℕ → ℕ → Ω → ℝ≥0∞) (hZ : S08EnvelopeMomentInput μ Z)
    (hgood : S08GoodBranchInput (s08Band (r₀ - η) (r₁ + η)) (fun _ => True)
      (fun N ω P => S08TemplateArm (D N ω) r₀ r₁ P) (s08InternalAtt (s08Band (r₀ - η) (r₁ + η)) D)
      (fun N ω P => (D N ω).len P 0 1) (fun N ω x => ENNReal.ofReal (Real.exp (ξ * X N ω x)))
      B R E L₀ Z) :
    ∃ (good : ℕ → ℕ → Ω → PolygonalTrace (Space d)) (fb : ℕ → ℕ → Ω → PolygonalTrace (Space d)),
    ∃ L₁ : ℕ, 1 ≤ L₁ ∧ L₀ ≤ L₁ ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      (∀ N L, L₁ ≤ L → Measurable (commonCoreBudget N L (armFirstGoodDepth N L (E N)) (Z N)
        (s08TemplateFbBudget r₁ η J₀ 1 ξ B X N L))) ∧
      (∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ N L : ℕ, L₁ ≤ L →
        (∫⁻ ω, commonCoreBudget N L (armFirstGoodDepth N L (E N)) (Z N)
          (s08TemplateFbBudget r₁ η J₀ 1 ξ B X N L) ω ^ q ∂μ) ≤
          ENNReal.ofReal (Real.exp (Cq * L))) ∧
      ∀ N L : ℕ, L₁ ≤ L → ∀ ω,
        let K := s08CommonCore N L (armFirstGoodDepth N L (E N)) (good N) (fb N L) ω
        let Y := commonCoreBudget N L (armFirstGoodDepth N L (E N)) (Z N)
          (s08TemplateFbBudget r₁ η J₀ 1 ξ B X N L) ω
        K.trace ⊆ s08Band (r₀ - η) (r₁ + η) ∧ IsConnected K.trace ∧
        K.mass (fun x => ENNReal.ofReal (Real.exp (ξ * X N ω x))) ≤ ENNReal.ofReal (B N) * Y ∧
        (∀ P, S08TemplateArm (D N ω) r₀ r₁ P →
          s08InternalAtt (s08Band (r₀ - η) (r₁ + η)) D N ω P K.trace ≤
            ENNReal.ofReal (C * R N * (2 : ℝ) ^ (-(c * (L : ℝ)))) * (D N ω).len P 0 1) ∧
        ∀ (k : ℕ) (P : Fin k → ℝ → Space d), (∀ j, S08TemplateArm (D N ω) r₀ r₁ (P j)) →
          ∑ j, s08InternalAtt (s08Band (r₀ - η) (r₁ + η)) D N ω (P j) K.trace +
              K.mass (fun x => ENNReal.ofReal (Real.exp (ξ * X N ω x))) ≤
            ENNReal.ofReal (C * R N * (2 : ℝ) ^ (-(c * (L : ℝ)))) *
                ∑ j, (D N ω).len (P j) 0 1 + ENNReal.ofReal (B N) * Y := by
  have hfb := s08_template_fallbackBranchInput hd hr₀ hr hη hηr hξ one_pos J₀ hJ₀η hJ₀r B hB X D
    hDup hDlow
  have hF := s08_template_fallbackMomentInput hd μ hr₀ hr hη J₀ hξ zero_le_one hB hratio X hX hsup
  obtain ⟨good, fb, L₁, hL1, hL0, C, c, hC, hc, hmeas, hmom, hmain⟩ :=
    s08_commonCore_assembly_branch μ (s08Band (r₀ - η) (r₁ + η)) (fun _ => True)
      (fun N ω P => S08TemplateArm (D N ω) r₀ r₁ P) (s08InternalAtt (s08Band (r₀ - η) (r₁ + η)) D)
      (fun N ω P S S' h => s08InternalAtt_anti _ D N ω P h) (fun N ω P => (D N ω).len P 0 1)
      (fun N ω x => ENNReal.ofReal (Real.exp (ξ * X N ω x))) B R hR L₀ E hdepth Z hZ hgood
      (s08TemplateFbBudget r₁ η J₀ 1 ξ B X) hfb hF
  refine ⟨good, fb, L₁, hL1, hL0, C, c, hC, hc, hmeas, hmom, fun N L hL ω => ?_⟩
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := hmain N L hL ω
  exact ⟨h1, h2, h4, h5, h6⟩

/-- **SV-08.7 envelope → `S08EnvelopeMomentInput`** for `Z_{N,m} = armGoodDepthEnvelope A ξ V' H m`
(the forward prover's `goodDepth_envelope_moment`, conditional on Lemma 2.5(1) for the coarse
field `H`). -/
theorem s08_envelopeMomentInput_of_sup [MeasurableSpace Ω] (μ : Measure Ω)
    (H : ℕ → Ω → C(Space d, ℝ)) (hH : ∀ m, Measurable (H m))
    (hHsup : S08AbsoluteSupMomentInput μ H) (A ξ : ℝ) (hξ : 0 < ξ) {buffer : Set (Space d)}
    (hbuf : IsCompact buffer) {Rb : ℝ} (hRb : 0 < Rb)
    (hfit : buffer ⊆ HigherDimLFPP.Osc.box (0 : Space d) Rb) :
    S08EnvelopeMomentInput μ (fun _ m => armGoodDepthEnvelope A ξ buffer H m) := by
  refine ⟨fun _ m => measurable_armGoodDepthEnvelope A ξ hbuf H hH m, fun r hr => ?_⟩
  obtain ⟨Cq, hCq, h⟩ := goodDepth_envelope_moment μ H hHsup A ξ hξ hRb hfit r hr
  exact ⟨Cq, hCq.le, fun _ m _ => h m⟩

/-- **SV-08.13: Proposition 8.2 / (8.2) for the cubical template, envelope discharged.** As
`s08_prop82_template` with `Z_{N,m} = exp(A(m+1) + ξ sup_{V'} |H_m|)` (`armGoodDepthEnvelope`); the
remaining §8 inputs are exactly the conclusions of SV-08.4 (`S08DepthTailInput`) and SV-08.5–SV-08.7
on the record outcomes (`S08GoodBranchInput` for this envelope); the others are the forward prover's
§2/§7 inputs (Lemma 2.5(1) for `X_N` and for `H_m`, and (7.3)). -/
theorem s08_prop82_template_envelope (hd : 3 ≤ d) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η)
    (hηr : η ≤ r₀) {ξ : ℝ} (hξ : 0 < ξ) (J₀ : ℕ) (hJ₀η : rscale J₀ ≤ η / 4)
    (hJ₀r : rscale J₀ ≤ r₀ / 4) {B Cn R : ℕ → ℝ} {χ ηe : ℝ} (hB : ∀ n, 0 < B n)
    (hR : ∀ N, 1 ≤ R N) (hratio : S08EnvelopeRatiosInput B Cn χ ηe)
    (X : ℕ → Ω → C(Space d, ℝ)) (hX : ∀ N x, Measurable fun ω => X N ω x)
    (hsup : S08AbsoluteSupMomentInput μ X)
    (H : ℕ → Ω → C(Space d, ℝ)) (hH : ∀ m, Measurable (H m))
    (hHsup : S08AbsoluteSupMomentInput μ H) (A : ℝ) {buffer : Set (Space d)}
    (hbuf : IsCompact buffer) {Rb : ℝ} (hRb : 0 < Rb)
    (hfit : buffer ⊆ HigherDimLFPP.Osc.box (0 : Space d) Rb)
    (D : ℕ → Ω → ExtMetric (Space d))
    (hDup : ∀ N ω (U : Set (Space d)), IsOpen U → ∀ (x y : Space d) (hx : x ∈ U) (hy : y ∈ U),
      (D N ω).internal U (⟨x, hx⟩, ⟨y, hy⟩) ≤ weightedDistanceIn ξ (X N ω) U x y)
    (hDlow : ∀ N ω x y, ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric ξ (X N ω) x y) ≤
      D N ω (x, y))
    (L₀ : ℕ) (E : ℕ → ℕ → Set Ω) (hdepth : S08DepthTailInput μ E L₀)
    (hgood : S08GoodBranchInput (s08Band (r₀ - η) (r₁ + η)) (fun _ => True)
      (fun N ω P => S08TemplateArm (D N ω) r₀ r₁ P) (s08InternalAtt (s08Band (r₀ - η) (r₁ + η)) D)
      (fun N ω P => (D N ω).len P 0 1) (fun N ω x => ENNReal.ofReal (Real.exp (ξ * X N ω x)))
      B R E L₀ (fun _ m => armGoodDepthEnvelope A ξ buffer H m)) :
    ∃ (good : ℕ → ℕ → Ω → PolygonalTrace (Space d)) (fb : ℕ → ℕ → Ω → PolygonalTrace (Space d)),
    ∃ L₁ : ℕ, 1 ≤ L₁ ∧ L₀ ≤ L₁ ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      (∀ N L, L₁ ≤ L → Measurable (commonCoreBudget N L (armFirstGoodDepth N L (E N))
        (fun m => armGoodDepthEnvelope A ξ buffer H m) (s08TemplateFbBudget r₁ η J₀ 1 ξ B X N L))) ∧
      (∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ N L : ℕ, L₁ ≤ L →
        (∫⁻ ω, commonCoreBudget N L (armFirstGoodDepth N L (E N))
          (fun m => armGoodDepthEnvelope A ξ buffer H m)
          (s08TemplateFbBudget r₁ η J₀ 1 ξ B X N L) ω ^ q ∂μ) ≤
          ENNReal.ofReal (Real.exp (Cq * L))) ∧
      ∀ N L : ℕ, L₁ ≤ L → ∀ ω,
        let K := s08CommonCore N L (armFirstGoodDepth N L (E N)) (good N) (fb N L) ω
        let Y := commonCoreBudget N L (armFirstGoodDepth N L (E N))
          (fun m => armGoodDepthEnvelope A ξ buffer H m) (s08TemplateFbBudget r₁ η J₀ 1 ξ B X N L) ω
        K.trace ⊆ s08Band (r₀ - η) (r₁ + η) ∧ IsConnected K.trace ∧
        K.mass (fun x => ENNReal.ofReal (Real.exp (ξ * X N ω x))) ≤ ENNReal.ofReal (B N) * Y ∧
        (∀ P, S08TemplateArm (D N ω) r₀ r₁ P →
          s08InternalAtt (s08Band (r₀ - η) (r₁ + η)) D N ω P K.trace ≤
            ENNReal.ofReal (C * R N * (2 : ℝ) ^ (-(c * (L : ℝ)))) * (D N ω).len P 0 1) ∧
        ∀ (k : ℕ) (P : Fin k → ℝ → Space d), (∀ j, S08TemplateArm (D N ω) r₀ r₁ (P j)) →
          ∑ j, s08InternalAtt (s08Band (r₀ - η) (r₁ + η)) D N ω (P j) K.trace +
              K.mass (fun x => ENNReal.ofReal (Real.exp (ξ * X N ω x))) ≤
            ENNReal.ofReal (C * R N * (2 : ℝ) ^ (-(c * (L : ℝ)))) *
                ∑ j, (D N ω).len (P j) 0 1 + ENNReal.ofReal (B N) * Y :=
  s08_prop82_template hd μ hr₀ hr hη hηr hξ J₀ hJ₀η hJ₀r hB hR hratio X hX hsup D hDup hDlow L₀ E
    hdepth _ (s08_envelopeMomentInput_of_sup μ H hH hHsup A ξ hξ hbuf hRb hfit) hgood

end PositiveQMetric

#print axioms PositiveQMetric.s08_template_fallbackBranchInput
#print axioms PositiveQMetric.s08_template_fallbackMomentInput
#print axioms PositiveQMetric.s08_prop82_template
#print axioms PositiveQMetric.s08_envelopeMomentInput_of_sup
#print axioms PositiveQMetric.s08_prop82_template_envelope
