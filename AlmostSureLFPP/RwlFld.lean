import AlmostSureLFPP.SkelC6
import AlmostSureLFPP.ShjMol
import NonposCharge.Proofs.S14Str
import NonposCharge.Proofs.S14StrMet
import NonposCharge.Proofs.S14TaiLab
import NonposCharge.Proofs.S10LocC
import NonposCharge.Proofs.S12Glo

/-!
# Step C6, the fields

* `cut_eq`: the cutoff field of the world is the cutoff field of the row plus the cutoff of the coarse field `S.G`.
* `T_eq`, `ae_M_eq`: the metrics of the world are the metrics of the row with the weights `e^{ψ cutF G}`, `e^{ψ G}`.
* `cutF_tendsto`: if the support of the mollifier shrinks to a point, the cutoffs of `g k → g₀` tend to `g₀`.
* `measurable_bar`, `measurable_finFam`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs NonposCharge.Proofs.S10Loc AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF normLGFLaw ofCont addFun)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Rwl
variable {d : ℕ}

/-! ### Cutoffs of functions -/

theorem mollify_const (κ : Mollifier d) (ε : Scale) (c : ℝ) (x : Space d) : mollify κ ε (ofCont (ContinuousMap.const _ c)) x = c := by
  rw [Shj.mollify_ofCont_eq]
  simp only [ContinuousMap.const_apply]
  rw [integral_mul_const, κ.2.2.2, one_mul]

theorem cutF_tendsto {o : ℕ → Option (Mollifier d)} {ε : ℕ → Scale} {r : ℕ → ℝ} (ho : ∀ k κ, o k = some κ → tsupport κ.1 ⊆ Metric.closedBall 0 (r k)) (hr : Tendsto (fun k => r k * (ε k).1) atTop (𝓝 0))
    {g : ℕ → C(Space d, ℝ)} {g₀ : C(Space d, ℝ)} (hg : Tendsto g atTop (𝓝 g₀)) : Tendsto (fun k => cutF (o k) (ε k) (g k)) atTop (𝓝 g₀) := by
  refine ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2 (Metric.tendstoLocallyUniformly_iff.2 fun η hη x₀ => ?_)
  have h1 : ∀ᶠ p : C(Space d, ℝ) × Space d in 𝓝 g₀ ×ˢ 𝓝 x₀, |p.1 p.2 - g₀ x₀| < η / 2 := by
    rw [← nhds_prod_eq]
    have h : Continuous fun p : C(Space d, ℝ) × Space d => |p.1 p.2 - g₀ x₀| := (continuous_eval.sub continuous_const).abs
    exact (h.tendsto (g₀, x₀)).eventually (gt_mem_nhds (by simpa using half_pos hη))
  obtain ⟨p, hp, q, hq, h2⟩ := eventually_prod_iff.1 h1
  obtain ⟨s, hs, hsq⟩ := Metric.eventually_nhds_iff_ball.1 hq
  refine ⟨Metric.ball x₀ (s / 2), Metric.ball_mem_nhds _ (half_pos hs), ?_⟩
  filter_upwards [hg.eventually hp, hr.eventually (gt_mem_nhds (half_pos hs))] with k h3 h4 y hy
  have h5 : |g₀ y - g₀ x₀| < η / 2 := h2 hp.self_of_nhds (hsq y (Metric.ball_subset_ball (by linarith) hy))
  have h6 : |cutF (o k) (ε k) (g k) y - g₀ x₀| ≤ η / 2 := by
    rcases hc : o k with _ | κ
    · exact (h2 h3 (hsq y (Metric.ball_subset_ball (by linarith) hy))).le
    · have h7 := Shj.abs_mollify_sub_le κ (ε k) (ε k) (g k) (ContinuousMap.const _ (g₀ x₀)) y (η := η / 2) fun w hw => by
        refine (h2 h3 (hsq _ ?_)).le
        have h8 : ‖w‖ ≤ r k := by simpa using ho k κ hc hw
        have h9 : ‖(ε k).1 • w‖ ≤ r k * (ε k).1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ε k).2, mul_comm]
          exact mul_le_mul_of_nonneg_right h8 (ε k).2.le
        rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
        calc ‖y - (ε k).1 • w - x₀‖ = ‖(y - x₀) - (ε k).1 • w‖ := by congr 1; abel
          _ ≤ ‖y - x₀‖ + ‖(ε k).1 • w‖ := norm_sub_le _ _
          _ < s := by linarith
      rw [mollify_const] at h7
      exact h7
  rw [Real.dist_eq]
  have h7 := abs_lt.1 h5; have h8 := abs_le.1 h6
  exact abs_lt.2 ⟨by linarith, by linarith⟩

theorem mollifiedField_add (κ : Mollifier d) (ε : Scale) (h : Distribution d) (f : C(Space d, ℝ)) : mollifiedField κ ε (addFun h f) = mollifiedField κ ε h + mollifiedField κ ε (ofCont f) :=
  ContinuousMap.ext fun x => mollify_addFun κ ε h f x

theorem pathMet_nfld_add (ψ a : ℝ) (φ g : C(Space d, ℝ)) : pathMet ψ (nfld ψ a (φ + g)) = weylMet (pathMet ψ (nfld ψ a φ)) (ew (ψ • g)) := by
  have h : nfld ψ a (φ + g) = nfld ψ a φ + g := by rw [nfld, nfld]; abel
  rw [h, pathMet_add]; rfl

/-! ### The world and the row -/

section
variable [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)}

theorem cut_eq (S : Setup K P) (hd : 3 ≤ d) (hS : HasJointSharpField S) {θ : Bool} {o : Option (Mollifier d)} {ρ₀ : ℝ} (ho : (wld S hd hS θ).Adm o ρ₀) (t : ℝ≥0) (ω : Ω) :
    (wld S hd hS θ).cut o (dep t) ω = finF S θ o t ω + cutF o (dep t) (S.G ω) := by
  match θ, o, ho with
  | false, none, _ => exact S.hcut_sphere t ω
  | false, some κ, _ =>
    change mollifiedField κ (dep t) (ofCont (S.hcut .sphere (dep t).1 ω)) = mollifiedField κ (dep t) (ofCont (S.sharp t ω)) + mollifiedField κ (dep t) (ofCont (S.G ω))
    rw [show S.hcut .sphere (dep t).1 ω = S.sharp t ω + S.G ω from S.hcut_sphere t ω, HigherDimLQGMetric.ofCont_add]
    exact mollifiedField_add _ _ _ _
  | true, some κ, _ => exact mollifiedField_add κ _ (S.Hfine ω) (S.G ω)

theorem T_eq (S : Setup K P) (hd : 3 ≤ d) (hS : HasJointSharpField S) {θ : Bool} {o : Option (Mollifier d)} {ρ₀ : ℝ} (ho : (wld S hd hS θ).Adm o ρ₀) (ψ : ℝ) (a : Scale → ℝ) (t : ℝ≥0) (ω : Ω) :
    (wld S hd hS θ).T o ψ a t ω = weylMet (pathMet ψ (nfld ψ (a (dep t)) (finF S θ o t ω))) (ew (ψ • cutF o (dep t) (S.G ω))) := by
  rw [World.T, World.φ, cut_eq S hd hS ho, pathMet_nfld_add]

theorem strong_of (hd : 3 ≤ d) (hD : IsLQGMetric ψ q D) : IsStrongExpMetric ψ q D := by
  cases hD with
  | plane _ _ => omega
  | higher _ _ h => exact h.strong

theorem ae_M_eq (S : Setup K P) (hd : 3 ≤ d) (hS : HasJointSharpField S) (hψ : 0 < ψ) (hD : IsLQGMetric ψ q D) (θ : Bool) : ∀ᵐ ω ∂P, (wld S hd hS θ).M D ω = weylMet (S.barMet D ω) (ew (ψ • S.G ω)) := by
  filter_upwards [ae_weylMet hd hψ (strong_of hd hD) S] with ω h
  have : (wld S hd hS θ).M D ω = (D (addFun (S.Hfine ω) (S.G ω))).toExtMetric := by cases θ <;> rfl
  rw [this, h]; rfl

/-! ### Measurability -/

omit [IsProbabilityMeasure P] in
theorem measurable_bar (S : Setup K P) (hd : 3 ≤ d) (hD : IsLQGMetric ψ q D) : Measurable fun ω => (S.barMet D ω).fam :=
  measurable_pi_iff.2 fun F => (measurable_fam_lsc F).comp ((strong_of hd hD).measurable.comp S.fine.measurable)

omit [IsProbabilityMeasure P] in
theorem measurable_finF (S : Setup K P) (θ : Bool) (o : Option (Mollifier d)) (t : ℝ≥0) : Measurable (finF S θ o t) := by
  match θ, o with
  | false, none => exact S.measurable_sharp t
  | true, none => exact S.measurable_sharp t
  | false, some κ => exact (measurable_mollifiedField κ (dep t)).comp (HigherDimLQGMetric.Measurable.ofCont (S.measurable_sharp t))
  | true, some κ => exact (measurable_mollifiedField κ (dep t)).comp S.fine.measurable

omit [IsProbabilityMeasure P] in
theorem measurable_finFam (S : Setup K P) (hψ : 0 < ψ) (θ : Bool) (o : Option (Mollifier d)) (a : ℝ) (t : ℝ≥0) : Measurable fun ω => (pathMet ψ (nfld ψ a (finF S θ o t ω))).fam := by
  have h1 : Continuous fun f : C(Space d, ℝ) => (pathMet ψ f).fam := by simpa only [Nor.smulMet_one] using continuous_dMet_fam (d := d) 1 hψ.le
  have h2 : Continuous fun f : C(Space d, ℝ) => nfld ψ a f := continuous_id.sub continuous_const
  exact (h1.comp h2).measurable.comp (measurable_finF S θ o t)

end
end AlmostSureLFPP.Rwl
