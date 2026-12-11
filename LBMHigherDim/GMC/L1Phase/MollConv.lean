import LBMHigherDim.GMC.L1Phase.EngineFinal

/-!
# The mollified approximations are `L¹`-Cauchy for every subcritical parameter (packet LBM-GMC1)

Instance of the good-points engine (blueprint L1, Theorem L1.7 steps 1–4) with the Gaussian process `φ ↦ (h, φ)`
(`I = TestRd d`), `A = B = ` GMCTilings' mollifier `ρ_{ε,x}`, good variables `G k x = ρ_{e^{−k},x}`, weights `n_δ`
(`nnK`), limits `κ = covLim`, `K(x,y) = −log|x−y| − ℓ(x) − ℓ(y) + κ_σ`, `w = q_α`.

* `exists_gb`: some `γ̄ ∈ (α, 2α)` has `e₀ = α² − (2α − γ̄)²/2 < d` (`α² < 2d`);
* `mollGoodVarHyp`, `mollGoodRegHyp`, `mollPairUpHyp`, `nnKGoodWeightHyp`: the engine hypotheses;
* **`GMCTilings.IsCovField.tendsto_lintegral_abs_gmcInt_sub`**: `E|µ^ε(f) − µ^δ(f)| → 0` as `(ε, δ) → (0⁺, 0⁺)`
  (`f ≥ 0` in `C_c`, `0 < α`, `α² < 2d`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `γ̄ ∈ (α, 2α)` with `e₀ = α² − (2α − γ̄)²/2 < d`, for `0 < α`, `α² < 2d`. -/
theorem exists_gb {α : ℝ} (hα : 0 < α) (hα2 : α ^ 2 < 2 * d) :
    ∃ gb : ℝ, α < gb ∧ gb < 2 * α ∧ eZero α gb < d := by
  have hc : Continuous fun t : ℝ => eZero α (α + t) := by unfold eZero; fun_prop
  have h0 : eZero α (α + 0) < d := by unfold eZero; nlinarith
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), eZero α (α + t) < d ∧ (0 < t ∧ t < α) :=
    ((hc.tendsto 0).eventually (gt_mem_nhds h0) |>.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hα)
  obtain ⟨t, ht, ht0, htα⟩ := hev.exists
  exact ⟨α + t, by linarith, by linarith, ht⟩

/-- The two-scale log bound of the mollifier in the engine's form. -/
theorem covBil_mollTest_le_log_max (hd : 2 ≤ d) {R : ℝ} {s t : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (ht : 0 < t)
    (ht1 : t ≤ 1) {x y : Rd d} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    -Real.log (max (max ‖x - y‖ s) t) - cMollLog d R ≤ covBil (mollTest s x) (mollTest t y) ∧
      covBil (mollTest s x) (mollTest t y) ≤ -Real.log (max (max ‖x - y‖ s) t) + cMollLog d R := by
  have h := abs_le.1 (abs_covBil_mollTest_add_log_le hd hs hs1 ht ht1 hx hy)
  constructor <;> linarith [h.1, h.2]

theorem neg_log_max_le_of_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : -Real.log b ≤ -Real.log a := by
  have := Real.log_le_log ha hab
  linarith

section Field

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

/-- The good variables `ρ_{e^{−k},x}`. -/
noncomputable def mollG (d : ℕ) (k : ℕ) (x : Rd d) : TestRd d := mollTest (Real.exp (-k)) x

theorem exp_neg_nat_le_one (k : ℕ) : Real.exp (-(k : ℝ)) ≤ 1 := by
  rw [Real.exp_le_one_iff]; simp

theorem mollGoodVarHyp (hd : 2 ≤ d) (hh : IsCovField h P) (R : ℝ) :
    GoodVarHyp P (fun (φ : TestRd d) ω => h ω φ) (mollG d) R (cMollLog d R) := by
  refine ⟨fun k => hh.measurable_eval_mollTest (Real.exp_pos _), fun k x hx => ?_⟩
  rw [hh.cov]
  have h1 := (covBil_mollTest_le_log_max hd (Real.exp_pos (-(k : ℝ))) (exp_neg_nat_le_one k)
    (Real.exp_pos (-(k : ℝ))) (exp_neg_nat_le_one k) hx hx).2
  have e : max (max ‖x - x‖ (Real.exp (-(k : ℝ)))) (Real.exp (-(k : ℝ))) = Real.exp (-(k : ℝ)) := by
    rw [sub_self, norm_zero, max_eq_right (Real.exp_pos _).le, max_self]
  rw [e, Real.log_exp, neg_neg] at h1
  exact h1

theorem mollGoodRegHyp (hd : 2 ≤ d) (hh : IsCovField h P) (R : ℝ) :
    GoodRegHyp P (fun (φ : TestRd d) ω => h ω φ) (mollG d) (fun ε x => mollTest ε x) covLim R (cMollLog d R) := by
  refine ⟨fun ε hε => hh.measurable_eval_mollTest hε, ?_, ?_, ?_, ?_⟩
  · intro ε hε hε1 k z x hz hx
    rw [hh.cov]
    have h1 := (covBil_mollTest_le_log_max hd (Real.exp_pos (-(k : ℝ))) (exp_neg_nat_le_one k) hε hε1 hz hx).2
    have h2 : -Real.log (max (max ‖z - x‖ (Real.exp (-(k : ℝ)))) ε) ≤ k := by
      have := neg_log_max_le_of_le (Real.exp_pos (-(k : ℝ)))
        (le_trans (le_max_right ‖z - x‖ (Real.exp (-(k : ℝ)))) (le_max_left _ ε))
      rwa [Real.log_exp, neg_neg] at this
    unfold mollG
    linarith
  · intro ε hε hε1 k z x hz hx hzx
    rw [hh.cov]
    have h1 := (covBil_mollTest_le_log_max hd (Real.exp_pos (-(k : ℝ))) (exp_neg_nat_le_one k) hε hε1 hz hx).2
    have h2 := neg_log_max_le_of_le (norm_pos_iff.2 (sub_ne_zero.2 hzx))
      (le_trans (le_max_left ‖z - x‖ (Real.exp (-(k : ℝ)))) (le_max_left _ ε))
    unfold mollG
    linarith
  · intro ε hε hε1 k z x hz hx hεk hzk
    rw [hh.cov]
    have h1 := (covBil_mollTest_le_log_max hd (Real.exp_pos (-(k : ℝ))) (exp_neg_nat_le_one k) hε hε1 hz hx).1
    have e : max (max ‖z - x‖ (Real.exp (-(k : ℝ)))) ε = Real.exp (-(k : ℝ)) := by
      rw [max_eq_right hzk, max_eq_left hεk]
    rw [e, Real.log_exp, neg_neg] at h1
    unfold mollG
    linarith
  · intro k z x
    simp only [hh.cov]
    exact tendsto_covBil_mollTest hd _ x

theorem mollPairUpHyp (hd : 2 ≤ d) (hh : IsCovField h P) (R : ℝ) :
    PairUpHyp P (fun (φ : TestRd d) ω => h ω φ) (fun ε x => mollTest ε x) (fun ε x => mollTest ε x) R
      (cMollLog d R) := by
  intro ε hε hε1 δ hδ hδ1 x y hx hy
  rw [hh.cov]
  have h1 := (covBil_mollTest_le_log_max hd hε hε1 hδ hδ1 hx hy).2
  have e : max (max ‖x - y‖ ε) δ = max (max ε δ) ‖x - y‖ := by
    rw [max_comm ‖x - y‖ ε, max_assoc, max_comm ‖x - y‖ δ, ← max_assoc]
  rwa [e] at h1

end Field

theorem nnKGoodWeightHyp (hd : 2 ≤ d) (α R : ℝ) :
    GoodWeightHyp (fun ε (x : Rd d) => nnK α ε x) (qK α) R (nnKBound d α R) := by
  refine ⟨fun ε x => (nnK_pos α ε x).le, fun ε hε => continuous_nnK hd α hε, fun ε hε hε1 x hx => ?_,
    fun x => tendsto_nnK hd α x⟩
  exact nnK_le hd α hε hε1 hx

/-- The limit kernel of the mollifier: `K(x,y) = −log|x−y| − ℓ(x) − ℓ(y) + κ_σ`. -/
noncomputable def mollK (d : ℕ) (x y : Rd d) : ℝ :=
  -Real.log ‖x - y‖ - sphPot d x - sphPot d y + kappaSphere d

theorem tendsto_covBil_mollTest_two (hd : 2 ≤ d) {x y : Rd d} (hxy : x ≠ y) :
    Tendsto (fun p : ℝ × ℝ => covBil (mollTest p.1 x) (mollTest p.2 y)) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (mollK d x y)) := by
  have hd1 : 1 ≤ d := by omega
  have h1 := tendsto_logCovRd_mollTest_two hd1 hxy
  have h2 := (tendsto_sphA_mollTest hd x).comp (tendsto_fst (f := 𝓝[>] (0 : ℝ)) (g := 𝓝[>] (0 : ℝ)))
  have h3 := (tendsto_sphA_mollTest hd y).comp (tendsto_snd (f := 𝓝[>] (0 : ℝ)) (g := 𝓝[>] (0 : ℝ)))
  have h4 := ((h1.sub h2).sub h3).add_const (kappaSphere d)
  refine h4.congr' ?_
  filter_upwards [prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
  simp only [Function.comp_apply]
  rw [covBil_mollTest hp.1 hp.2]

section Field

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

/-- The engine's mass for the mollifier is `µ^ε(f)`. -/
theorem toReal_regM_moll (hd : 2 ≤ d) (hh : IsCovField h P) (α : ℝ) {f : Rd d → ℝ} (hf : Continuous f)
    (hf0 : ∀ x, 0 ≤ f x) {ε : ℝ} (hε : 0 < ε) (ω : Ω) :
    (regM P (fun (φ : TestRd d) ω => h ω φ) α (fun ε x => mollTest ε x) (fun ε x => nnK α ε x) f ε ω).toReal =
      gmcInt α (h ω) ε f := by
  rw [gmcInt_eq_famMass hd α (h ω) hε hf hf0]
  congr 1
  unfold regM famMass wickZ
  refine lintegral_congr fun x => ?_
  rw [hh.cov, Copy.covBil_eq]
  congr 3
  ring

/-- **The mollified approximations are `L¹`-Cauchy** for every `0 < α`, `α² < 2d` (blueprint L1, Theorem L1.7 step 4
for GMCTilings' mollifier): `E|µ^ε(f) − µ^δ(f)| → 0` as `(ε, δ) → (0⁺, 0⁺)`. -/
theorem _root_.GMCTilings.IsCovField.tendsto_lintegral_abs_gmcInt_sub (hd : 2 ≤ d) (hh : IsCovField h P) {α : ℝ}
    (hα : 0 < α) (hα2 : α ^ 2 < 2 * d) {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hf0 : ∀ x, 0 ≤ f x) :
    Tendsto (fun p : ℝ × ℝ => ∫⁻ ω, ENNReal.ofReal |gmcInt α (h ω) p.1 f - gmcInt α (h ω) p.2 f| ∂P)
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
  obtain ⟨gb, hgb1, hgb2, he0⟩ := exists_gb hα hα2
  obtain ⟨R₀, hR₀⟩ := hfc.isCompact.isBounded.subset_closedBall (0 : Rd d)
  set R := max 1 R₀ with hRdef
  have hfR : ∀ x : Rd d, R < ‖x‖ → f x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun hm =>
    (not_le.2 (lt_of_le_of_lt (le_max_right 1 R₀) hx)) (by simpa using hR₀ hm)
  have h1 : Tendsto (fun p : ℝ × ℝ => p.1) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] 0) (𝓝[>] 0) := tendsto_fst
  have h2 : Tendsto (fun p : ℝ × ℝ => p.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] 0) (𝓝[>] 0) := tendsto_snd
  have hK : ∀ x y : Rd d, x ≠ y → Tendsto (fun p : ℝ × ℝ => cov[fun ω => h ω (mollTest p.1 x),
      fun ω => h ω (mollTest p.2 y); P]) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (mollK d x y)) := fun x y hxy => by
    simp only [hh.cov]
    exact tendsto_covBil_mollTest_two hd hxy
  have hE := tendsto_lintegral_abs_regM_sub (by omega : 1 ≤ d) hh.gaussian (fun φ => hh.measurable_apply φ)
    hh.centered (mollGoodVarHyp hd hh R) (mollGoodRegHyp hd hh R) (mollGoodRegHyp hd hh R)
    (nnKGoodWeightHyp hd α R) (nnKGoodWeightHyp hd α R) (le_max_left 1 R₀) hα.le hgb1 hgb2 he0
    (mollPairUpHyp hd hh R) (mollPairUpHyp hd hh R) (mollPairUpHyp hd hh R) le_rfl hK
    (fun x y hxy => (hK x y hxy).comp (h1.prodMk h1)) (fun x y hxy => (hK x y hxy).comp (h2.prodMk h2))
    hf hfc hf0 hfR
  refine hE.congr' ?_
  filter_upwards [prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
  simp only [toReal_regM_moll hd hh α hf hf0 hp.1, toReal_regM_moll hd hh α hf hf0 hp.2]

end Field

end LBMHigherDim
