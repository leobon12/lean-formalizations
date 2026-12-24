import AllChargeCovariance.SkeAll
import AllChargeCovariance.GluSpace

/-!
# `LocalBound` for `d ≥ 3` from the certificates, `LowerWindows`, `FewFar` and the pulled-back metric

`le_pull`: for a conformal map `ϕ` near a point `b`, at a small scale `ρ`: `D_{g'}(u, v) ≤ (the metric of ϕ pulled back to b + ρ𝖶)(u, v)`; the rescaled map is a chart `ψ_p` or a similarity.
`localBound_of`: the assembly. `coordinate_change_of`: Theorem 1.1 from the same hypotheses.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox isOpen_obox obox_subset_cbox)
open scoped NNReal ENNReal Distributions

namespace AllChargeCovariance.Ske

attribute [local instance] cylinder

variable {d : ℕ}

theorem le_pull_id (W : Set (Space d)) (D : ExtMetric (Space d)) (x y : Space d) : D (x, y) ≤ Pul.pull id W D (x, y) := by
  rw [Pul.pull_apply, Pul.pullFun]
  split_ifs with h1 h2
  · change x = y at h1
    rw [h1, D.self]
  · exact Plane.le_intDist_self D _ x y
  · exact le_top

/-- The affine map `x ↦ b + ρ x`. -/
def aff (b : Space d) (ρ : ℝ) (x : Space d) : Space d := b + ρ • x

theorem continuous_aff (b : Space d) (ρ : ℝ) : Continuous (aff b ρ) := by unfold aff; fun_prop

theorem aff_injective (b : Space d) {ρ : ℝ} (hρ : 0 < ρ) : Function.Injective (aff b ρ) := fun _ _ h => smul_right_injective _ hρ.ne' (add_left_cancel h)

theorem aff_back (b : Space d) {ρ : ℝ} (hρ : 0 < ρ) (v : Space d) : aff b ρ (ρ⁻¹ • (v - b)) = v := by
  rw [aff, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, add_sub_cancel]

/-- The open set `{x | b + ρ x ∈ V}`. -/
def affO (b : Space d) (ρ : ℝ) (V : Opens (Space d)) : Opens (Space d) := ⟨aff b ρ ⁻¹' V, V.isOpen.preimage (continuous_aff b ρ)⟩

theorem isPreconnected_affO (b : Space d) (ρ : ℝ) {V : Opens (Space d)} (hV : Convex ℝ (V : Set (Space d))) : IsPreconnected (affO b ρ V : Set (Space d)) := by
  refine Convex.isPreconnected fun x hx y hy s t hs ht hst => ?_
  have h := hV hx hy hs ht hst
  have e : aff b ρ (s • x + t • y) = s • aff b ρ x + t • aff b ρ y := by
    have : b = (s + t) • b := by rw [hst, one_smul]
    unfold aff
    conv_lhs => rw [this]
    module
  change aff b ρ _ ∈ (V : Set (Space d))
  rwa [e]

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {X : Distribution d → LSCMetric (Space d)}

/-- **One scale.** -/
theorem le_pull (hd : 3 ≤ d) (hξ : 0 < ξ) (hX : IsStrongMetric ξ (setCharge K ξ) X) (T : Pul.PullTheory ξ (charge K ξ) X) {R₀ : ℝ} (h1 : LeAll K ξ X R₀ 1)
    {V U : Opens (Space d)} (ϕ : ConformalDiffeo V U) (hV : Convex ℝ (V : Set (Space d))) {b : Space d} {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (hWV : aff b ρ '' win d ⊆ V)
    (hform : (∀ x, b + ρ • x ∈ V → ϕ.toFun (b + ρ • x) = ϕ.toFun b + s • O x) ∨
      ∃ p : Space d, 64 * (d : ℝ) ≤ ‖p‖ ∧ R₀ ≤ ‖p‖ ∧ b + ρ • p ∉ V ∧ ∀ x, b + ρ • x ∈ V → ϕ.toFun (b + ρ • x) = ϕ.toFun b + s • O (Cha.psi p x))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {g : Ω → Distribution d} (hg : IsAdmissible (E := Space d) g P)
    {M : Ω → ExtMetric (Space d)} (hM : Pul.IsPullMet X (charge K ξ) ϕ (aff b ρ '' win d) P g M) :
    ∀ᵐ ω ∂P, ∀ u v : Space d, X (g ω) (aff b ρ u, aff b ρ v) ≤ M ω (aff b ρ u, aff b ρ v) := by
  have hVc : IsPreconnected (V : Set (Space d)) := hV.isPreconnected
  have hOc := isPreconnected_affO b ρ hV
  have hpre : aff b ρ ⁻¹' (aff b ρ '' win d) = win d := preimage_image_eq _ (aff_injective b hρ)
  have hWc : IsCompact (aff b ρ '' win d) := isCompact_win.image (continuous_aff b ρ)
  have hWO : win d ⊆ affO b ρ V := fun x hx => hWV ⟨x, hx, rfl⟩
  have hgL : IsLGFPlusCont g P := (ST.isAdmissible_iff_LGF _ P).1 hg
  have hη' : IsLGFPlusCont (fun ω => addConst (affineComp ρ b (g ω)) (charge K ξ * Real.log ρ)) P := hgL.affine hρ b _
  have hη := (ST.isAdmissible_iff_LGF _ P).2 hη'
  -- it is enough to compare with the rescaled metric
  suffices h : ∀ᵐ ω ∂P, ∀ u v : Space d, X (addConst (affineComp ρ b (g ω)) (charge K ξ * Real.log ρ)) (u, v) ≤ affMet 1 ⟨ρ, hρ⟩ b (M ω) (u, v) by
    filter_upwards [h, hX.strong.covariance P g hgL ρ hρ b] with ω h2 h3 u v
    have h4 := (h3 u v).trans_le (h2 u v)
    have e : affMet 1 ⟨ρ, hρ⟩ b (M ω) (u, v) = M ω (aff b ρ u, aff b ρ v) := by
      change ENNReal.ofReal (1 : ℝ) * _ = _
      rw [ENNReal.ofReal_one, one_mul]; rfl
    rw [e] at h4
    rw [aff, aff, add_comm b, add_comm b] at *
    exact h4
  rcases hform with hform | ⟨p, hp', hpR, hpV, hform⟩
  · have hz := T.zoom ϕ (ST.reflDiffeo (affO b ρ V)) b (ϕ.toFun b) ⟨ρ, hρ⟩ ⟨s, hs⟩ O hVc (fun x hx => ⟨hx, hform x hx⟩) hWc hWV (by
      change aff b ρ ⁻¹' _ ⊆ _; rw [hpre]; exact hWO) P g hg M hM
    change Pul.IsPullMet _ _ _ (aff b ρ ⁻¹' _) _ _ _ at hz
    rw [hpre] at hz
    have hr := hz (affO b ρ V) hWO le_rfl P id _ ⟨MeasurePreserving.id P, hη, Eventually.of_forall fun ω => by rw [ST.confPush_refl]; exact (ST.restr_restr (Glu.img_le _ _) le_top _).symm⟩
    filter_upwards [hr] with ω h2 u v
    refine (le_pull_id (win d) (X (addConst (affineComp ρ b (g ω)) (charge K ξ * Real.log ρ))).toExtMetric u v).trans (le_of_eq ?_)
    exact (congrArg (fun D : ExtMetric (Space d) => D (u, v)) h2).symm
  · have hp : p ≠ 0 := Cha.ne_zero_of_far (by omega) hp'
    have hOp : affO b ρ V ≤ Cha.away p := fun x hx (h : x = p) => hpV (h ▸ hx)
    have hz := T.zoom ϕ (Glu.res (Cha.chart hp) (affO b ρ V) hOp) b (ϕ.toFun b) ⟨ρ, hρ⟩ ⟨s, hs⟩ O hVc (fun x hx => ⟨hx, hform x hx⟩) hWc hWV (by
      change aff b ρ ⁻¹' _ ⊆ _; rw [hpre]; exact hWO) P g hg M hM
    change Pul.IsPullMet _ _ _ (aff b ρ ⁻¹' _) _ _ _ at hz
    rw [hpre] at hz
    have hU := Cha.isPreconnected_away (d := d) (by omega) p
    have hW := win_sub_away (d := d) (by omega) hp'
    obtain ⟨Φ, -, -, hp0⟩ := T.functional (Cha.chart hp) hU isCompact_win hW (ι := Unit) (fun _ => P) (fun _ ω => addConst (affineComp ρ b (g ω)) (charge K ξ * Real.log ρ)) fun _ => hη
    have hm := T.mono (Cha.chart hp) hU isCompact_win hW (affO b ρ V) hOp isCompact_win Subset.rfl hWO P _ hη _ (hp0 ())
    filter_upwards [le_adm hd hξ hX T h1 hp hpR hp' P hη (hp0 ()), T.unique _ hOc isCompact_win hWO P _ hη _ _ hz hm] with ω h2 h3 u v
    exact ((h2 u v).trans (le_pull_id (win d) _ u v)).trans_eq (congrArg (fun D : ExtMetric (Space d) => D (u, v)) h3).symm

/-! ### The inverse map near a point -/

omit [NeZero d]

def ballO (b : Space d) (ε : ℝ) : Opens (Space d) := ⟨Metric.ball b ε, Metric.isOpen_ball⟩

section Geo
variable {U V : Opens (Space d)} (φ : ConformalDiffeo U V) {b : Space d} {ε : ℝ}

/-- `U₀ = φ⁻¹(B_ε(b))`. -/
abbrev preB (φ : ConformalDiffeo U V) (b : Space d) (ε : ℝ) : Opens (Space d) := Glu.img φ.symm (ballO b ε)

theorem mem_preB {x : Space d} : x ∈ preB φ b ε ↔ x ∈ U ∧ φ.toFun x ∈ Metric.ball b ε := Iff.rfl

theorem inv_mem_preB (hb : Metric.ball b ε ⊆ V) {y : Space d} (hy : y ∈ Metric.ball b ε) : φ.invFun y ∈ preB φ b ε :=
  (mem_preB φ).2 ⟨φ.mapsTo_inv (hb hy), by rwa [φ.right_inv y (hb hy)]⟩

/-- `φ` on `U₀`, onto `B_ε(b)`. -/
def resB (φ : ConformalDiffeo U V) (b : Space d) (ε : ℝ) : ConformalDiffeo (preB φ b ε) (Glu.img φ (preB φ b ε)) := Glu.res φ (preB φ b ε) (Glu.img_le _ _)

/-- The inverse map on `B_ε(b)`. -/
def invB (φ : ConformalDiffeo U V) (b : Space d) (ε : ℝ) : ConformalDiffeo (Glu.img (resB φ b ε) (preB φ b ε)) (preB φ b ε) := (Glu.res (resB φ b ε) (preB φ b ε) le_rfl).symm

theorem dom_invB (hb : Metric.ball b ε ⊆ V) : ((Glu.img (resB φ b ε) (preB φ b ε) : Opens (Space d)) : Set (Space d)) = Metric.ball b ε := by
  ext y
  constructor
  · rintro ⟨⟨h2, h3⟩, -⟩
    have := ((mem_preB φ).1 h3).2
    rwa [φ.right_inv y h2] at this
  · exact fun h => ⟨⟨hb h, inv_mem_preB φ hb h⟩, inv_mem_preB φ hb h⟩

theorem isPreconnected_preB (hb : Metric.ball b ε ⊆ V) : IsPreconnected (preB φ b ε : Set (Space d)) := by
  have : (preB φ b ε : Set (Space d)) = φ.invFun '' Metric.ball b ε := by
    ext x
    exact ⟨fun h => ⟨φ.toFun x, h.2, φ.left_inv x h.1⟩, fun ⟨y, hy, e⟩ => e ▸ inv_mem_preB φ hb hy⟩
  rw [this]
  exact (convex_ball b ε).isPreconnected.image _ (φ.smooth_inv.continuousOn.mono hb)

end Geo

/-- `g'` represents `g^φ` on `B_ε(b)`. -/
theorem isRep_resB {q : ℝ} {U V : Opens (Space d)} (φ : ConformalDiffeo U V) (b : Space d) (ε : ℝ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {g g' : Ω → Distribution d}
    (hg' : IsAdmissible (E := Space d) g' P) (heq : ∀ᵐ ω ∂P, restr V (g' ω) = confPush q φ (restr U (g ω))) : Pul.IsRep q (resB φ b ε) (preB φ b ε) P g P id g' := by
  refine ⟨MeasurePreserving.id P, hg', heq.mono fun ω h => ?_⟩
  have e1 : confPush q (resB φ b ε) (restr (preB φ b ε) (g ω)) = restr (Glu.img φ (preB φ b ε)) (g' ω) := by
    have := Glu.restr_confPush q φ (Glu.img_le φ.symm (ballO b ε)) (restr U (g ω))
    rw [ST.restr_restr (Glu.img_le _ _) le_top, ← h, ST.restr_restr (Glu.img_le _ _) le_top] at this
    exact this.symm
  change _ = restr (Glu.img (resB φ b ε) (preB φ b ε)) (confPush q (resB φ b ε) (restr (preB φ b ε) (g ω)))
  rw [e1, ST.restr_restr (Glu.img_le _ _) le_top]

variable [NeZero d]

/-- **The bound on a small set**: `D_{g'}(φ x, φ z) ≤ D_g(x, z; W)` for `x, z ∈ W = φ⁻¹(b + ρ𝖶)`. -/
theorem le_on_small (hd : 3 ≤ d) (hξ : 0 < ξ) (hX : IsStrongMetric ξ (setCharge K ξ) X) (T : Pul.PullTheory ξ (charge K ξ) X) {R₀ : ℝ} (h1 : LeAll K ξ X R₀ 1)
    {U V : Opens (Space d)} (φ : ConformalDiffeo U V) {b : Space d} {ε : ℝ} (hb : Metric.ball b ε ⊆ V) {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (hW : aff b ρ '' win d ⊆ Metric.ball b ε)
    (hform : (∀ x, b + ρ • x ∈ Glu.img (resB φ b ε) (preB φ b ε) → (invB φ b ε).toFun (b + ρ • x) = (invB φ b ε).toFun b + s • O x) ∨
      ∃ p : Space d, 64 * (d : ℝ) ≤ ‖p‖ ∧ R₀ ≤ ‖p‖ ∧ b + ρ • p ∉ Glu.img (resB φ b ε) (preB φ b ε) ∧
        ∀ x, b + ρ • x ∈ Glu.img (resB φ b ε) (preB φ b ε) → (invB φ b ε).toFun (b + ρ • x) = (invB φ b ε).toFun b + s • O (Cha.psi p x))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {g g' : Ω → Distribution d} (hg : IsAdmissible (E := Space d) g P) (hg' : IsAdmissible (E := Space d) g' P)
    (heq : ∀ᵐ ω ∂P, restr V (g' ω) = confPush (charge K ξ) φ (restr U (g ω))) :
    ∀ᵐ ω ∂P, ∀ x ∈ φ.invFun '' (aff b ρ '' win d), ∀ z ∈ φ.invFun '' (aff b ρ '' win d),
      (X (g' ω)).toExtMetric (φ.toFun x, φ.toFun z) ≤ intDist (X (g ω)).toExtMetric (φ.invFun '' (aff b ρ '' win d)) x z := by
  have hdom := dom_invB φ hb
  have hW'c : IsCompact (aff b ρ '' win d) := isCompact_win.image (continuous_aff b ρ)
  have hWc : IsCompact (φ.invFun '' (aff b ρ '' win d)) := hW'c.image_of_continuousOn (φ.smooth_inv.continuousOn.mono (hW.trans hb))
  have hWU : φ.invFun '' (aff b ρ '' win d) ⊆ preB φ b ε := by rintro _ ⟨y, hy, rfl⟩; exact inv_mem_preB φ hb (hW hy)
  have hWW : φ.toFun '' (φ.invFun '' (aff b ρ '' win d)) = aff b ρ '' win d := by
    rw [image_image]
    exact (image_congr fun y hy => φ.right_inv y (hb (hW hy))).trans (image_id' _)
  have hinj : InjOn φ.invFun (aff b ρ '' win d) := fun y hy z hz e => by rw [← φ.right_inv y (hb (hW hy)), e, φ.right_inv z (hb (hW hz))]
  have hsw := T.swap (resB φ b ε) (isPreconnected_preB φ hb) hWc hWU P g hg (preB φ b ε) le_rfl hWU P id g' (isRep_resB φ b ε hg' heq)
  change Pul.IsPullMet X (charge K ξ) (invB φ b ε) (φ.toFun '' _) P g' (fun ω => Pul.pull φ.invFun (φ.toFun '' _) (X (g ω)).toExtMetric) at hsw
  rw [hWW] at hsw
  have key := le_pull hd hξ hX T h1 (invB φ b ε) (by rw [hdom]; exact convex_ball b ε) hρ hs O (by rw [hdom]; exact hW) hform P hg' hsw
  filter_upwards [key] with ω h2
  rintro _ ⟨y₁, ⟨u, hu, rfl⟩, rfl⟩ _ ⟨y₂, ⟨v, hv, rfl⟩, rfl⟩
  have m₁ : aff b ρ u ∈ aff b ρ '' win d := ⟨u, hu, rfl⟩
  have m₂ : aff b ρ v ∈ aff b ρ '' win d := ⟨v, hv, rfl⟩
  rw [φ.right_inv _ (hb (hW m₁)), φ.right_inv _ (hb (hW m₂))]
  by_cases huv : aff b ρ u = aff b ρ v
  · rw [huv, ExtMetric.self]; exact bot_le
  · refine (h2 u v).trans (le_of_eq ?_)
    rw [Pul.pull_apply, Pul.pullFun, ite_eq_right huv, ite_eq_left ⟨hinj, m₁, m₂⟩]

/-- **`LocalBound` for `d ≥ 3`** from: the theory of the pulled-back metric, the certificates of `D̄`, (C2) for the pulled-back metric, and "at most half of the labels are far". -/
theorem localBound_of (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) {X : Distribution d → LSCMetric (Space d)} (hX : IsStrongMetric ξ (setCharge K ξ) X)
    (T : Pul.PullTheory ξ (setCharge K ξ) X) (hE : Cer.CertifiedWindows K ξ X) {R₀ : ℝ} (hL : LowerWindows K ξ X R₀) (hT : FewFar K ξ X R₀) :
    Glu.LocalBound (E := Space d) X (setCharge K ξ) (Glu.normClass d) := by
  have h1 : LeAll K ξ X R₀ 1 := le_one hd hξ hX hE hL hT T
  intro U V φ x₀ hx₀ c hc
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 V.isOpen (φ.toFun x₀) (φ.mapsTo hx₀)
  generalize hb : φ.toFun x₀ = b at hball
  have hdom := dom_invB φ hball
  obtain ⟨ρ₀, hρ₀, hloc⟩ := Cha.local_form hd (by rw [hdom]; exact (convex_ball b ε).isPreconnected) (invB φ b ε) (a := b) (by rw [← SetLike.mem_coe, hdom]; exact Metric.mem_ball_self hε)
  have hR1 : 0 < |R₀| + 1 := by positivity
  obtain ⟨ρ, hρ, hρ1, hρ2⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < ρ₀ ∧ ρ * (|R₀| + 1) ≤ ε :=
    ⟨min (ρ₀ / 2) (ε / (|R₀| + 1)), lt_min (by positivity) (by positivity), (min_le_left _ _).trans_lt (by linarith), (le_div_iff₀ hR1).1 (min_le_right _ _)⟩
  obtain ⟨h4, s, O, hs, hform⟩ := hloc ρ hρ hρ1
  have hW : aff b ρ '' win d ⊆ Metric.ball b ε := by
    rw [← hdom]; rintro _ ⟨x, hx, rfl⟩; exact h4 x (cbox_mono 0 (by norm_num) hx)
  have hform' := hform.imp_right fun ⟨p, k1, k2, k3⟩ => (⟨p, k1, by
    have h5 : b + ρ • p ∉ Metric.ball b ε := fun h => k2 (by rw [← SetLike.mem_coe, hdom]; exact h)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρ, not_lt] at h5
    linarith [le_abs_self R₀, le_of_mul_le_mul_left (hρ2.trans h5) hρ], k2, k3⟩ : ∃ p : Space d, 64 * (d : ℝ) ≤ ‖p‖ ∧ R₀ ≤ ‖p‖ ∧ b + ρ • p ∉ Glu.img (resB φ b ε) (preB φ b ε) ∧
        ∀ x, b + ρ • x ∈ Glu.img (resB φ b ε) (preB φ b ε) → (invB φ b ε).toFun (b + ρ • x) = (invB φ b ε).toFun b + s • O (Cha.psi p x))
  let N : Opens (Space d) := ⟨(fun v => ρ⁻¹ • (v - b)) ⁻¹' obox 0 1, (isOpen_obox _ _).preimage (by fun_prop)⟩
  have hBW : ((Glu.img φ.symm N : Opens (Space d)) : Set (Space d)) ⊆ φ.invFun '' (aff b ρ '' win d) := by
    rintro x ⟨h2, h3⟩
    have h5 : ρ⁻¹ • (φ.toFun x - b) ∈ obox (0 : Space d) 1 := h3
    exact ⟨φ.toFun x, ⟨_, obox_subset_cbox _ _ h5, aff_back b hρ _⟩, φ.left_inv x h2⟩
  refine ⟨Glu.img φ.symm N, ⟨hx₀, ?_⟩, Glu.img_le _ _, fun {Ω} _ P _ g g' hg hg' heq => ?_⟩
  · change ρ⁻¹ • (φ.toFun x₀ - b) ∈ obox 0 1
    rw [hb, sub_self, smul_zero]
    exact fun i => by simp
  have hgA : IsAdmissible (E := Space d) g P := (ST.isAdmissible_iff_LGF _ P).2 (IsWholeSpaceLGF.isLGFPlusCont hg.1)
  filter_upwards [le_on_small hd hξ hX T h1 φ hball hρ hs O hW hform' P hgA hg' heq] with ω h3 y _ z _
  refine (Plane.intDist_le_of_intDist_le hBW φ.toFun (fun x hx => φ.mapsTo hx.1) h3 y z).trans ?_
  calc _ = 1 * intDist (X (g ω)).toExtMetric _ y z := (one_mul _).symm
    _ ≤ _ := mul_le_mul_left (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hc.le) _

/-- **Theorem 1.1 for `d ≥ 3`** from the same hypotheses. -/
theorem coordinate_change_of (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) {X : Distribution d → LSCMetric (Space d)} (hX : IsStrongMetric ξ (setCharge K ξ) X)
    (T : Pul.PullTheory ξ (setCharge K ξ) X) (hE : Cer.CertifiedWindows K ξ X) {R₀ : ℝ} (hL : LowerWindows K ξ X R₀) (hT : FewFar K ξ X R₀) :
    CoordinateChange (E := Space d) X (setCharge K ξ) :=
  Glu.coordinate_change_of_localBound hd K hξ hX (localBound_of hd K hξ hX T hE hL hT)

end AllChargeCovariance.Ske
