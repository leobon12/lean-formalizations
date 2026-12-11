import ConformalDimension.Radial.FreshStartDuration

/-!
# Fresh start (blueprint B, §B3): the environment — local u-advance (Lemma B3.7) and transfer lemmas

* **Lemma B3.7** `uClock_add_one_sub_le` (pathwise on `Ω_good`): if `w(s) − w(k) ≤ O⁺` on `[k, k+1]` and
  `w(k) − w(s) ≤ O⁻` on `[k−1, k]`, then `u(k+1) − u(k) ≤ ξ⁻¹ log 2 + O⁺ + O⁻`.
* Identification of the fresh start inside the environment (PB12's forward structure, B1.4(e), B2.3): on `Ω_good`,
  for `ℓ ≥ 0`, `t(u₀+ℓ) − t(u₀) = τ(ℓ)` and `Y_{u₀+ℓ} = Y_ℓ` for the fresh start from `Y₀ ∘ Ψ_{u₀}` along the forward
  path of `Ψ_{u₀} ω` (`tClock_add_sub_eq_fwdTau`, `yProc_add_eq_fwdY`).
* Transfer (PB12's `lintegral_uShift_fwd`, Lemma B2.3(b)) in the forms needed by B3.5 and B3.8:
  `lintegral_uShift_fresh` (general), `lintegral_uShift_decay_le` (interval step of B3.5, with B3.3(iii)),
  `lintegral_uShift_lyapunov_le` (gap step of B3.5, with B3.4), and **Lemma B3.6 (P_* form)**
  `lintegral_exp_tClock_sub_palmLaw_le`, `exists_lintegral_exp_tClock_sub_palmLaw_le`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace ConformalDimension.Radial

open LBMHigherDim LBMHigherDim.DMS HigherDimLQGMetric GMCTilings

variable {d : ℕ} {a ξ : ℝ}

/-! ### Lemma B3.7 (local u-advance) -/

/-- **Lemma B3.7 (local u-advance; K4)**: pathwise on `Ω_good`, for every real `k`, if `w(s) − w(k) ≤ O⁺` for
`s ∈ [k, k+1]` and `w(k) − w(s) ≤ O⁻` for `s ∈ [k−1, k]`, then `u(k+1) − u(k) ≤ ξ⁻¹ log 2 + O⁺ + O⁻`. -/
theorem uClock_add_one_sub_le (hξ : 0 < ξ) (ha : 0 < a) {ω : envSpace d} (hω : ω ∈ goodSet d a) (k : ℝ)
    {Op Om : ℝ} (hOp : ∀ s ∈ Icc k (k + 1), ω.1 s - ω.1 k ≤ Op)
    (hOm : ∀ s ∈ Icc (k - 1) k, ω.1 k - ω.1 s ≤ Om) :
    uClock ξ a ω (k + 1) - uClock ξ a ω k ≤ ξ⁻¹ * Real.log 2 + Op + Om := by
  have hJk := jInt_pos hξ ha hω k
  have hJk1 := jInt_pos hξ ha hω (k + 1)
  have hJ0 := jInt_pos hξ ha hω 0
  have hOp0 : 0 ≤ Op := by have := hOp k ⟨le_rfl, by linarith⟩; simpa using this
  have hOm0 : 0 ≤ Om := by have := hOm k ⟨by linarith, le_rfl⟩; simpa using this
  have hcont : Continuous fun v => Real.exp (ξ * ω.1 v) :=
    Real.continuous_exp.comp (continuous_const.mul ω.1.continuous)
  have hup : ∫ v in k..(k + 1), Real.exp (ξ * ω.1 v) ≤ Real.exp (ξ * (ω.1 k + Op)) := by
    have h := intervalIntegral.integral_mono_on (f := fun v => Real.exp (ξ * ω.1 v))
      (g := fun _ => Real.exp (ξ * (ω.1 k + Op))) (a := k) (b := k + 1) (μ := volume) (by linarith) (hcont.intervalIntegrable _ _)
      intervalIntegrable_const
      (fun v hv => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hOp v hv]) hξ.le))
    simpa using h
  have hlow : Real.exp (ξ * (ω.1 k - Om)) ≤ jInt ξ ω k := by
    have h1 := jInt_eq_add hξ ha hω (k - 1) k
    have h2 : Real.exp (ξ * (ω.1 k - Om)) ≤ ∫ v in (k - 1)..k, Real.exp (ξ * ω.1 v) := by
      have h := intervalIntegral.integral_mono_on (f := fun _ => Real.exp (ξ * (ω.1 k - Om)))
        (g := fun v => Real.exp (ξ * ω.1 v)) (a := k - 1) (b := k) (μ := volume) (by linarith) intervalIntegrable_const
        (hcont.intervalIntegrable _ _)
        (fun v hv => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hOm v hv]) hξ.le))
      simpa using h
    have h3 := (jInt_pos hξ ha hω (k - 1)).le
    linarith
  have hJ1 := jInt_eq_add hξ ha hω k (k + 1)
  have hE : 1 ≤ Real.exp (ξ * (Op + Om)) := Real.one_le_exp (by positivity)
  have e : Real.exp (ξ * (ω.1 k + Op)) = Real.exp (ξ * (Op + Om)) * Real.exp (ξ * (ω.1 k - Om)) := by
    rw [← Real.exp_add]; ring_nf
  have hratio : jInt ξ ω (k + 1) / jInt ξ ω k ≤ 2 * Real.exp (ξ * (Op + Om)) := by
    rw [div_le_iff₀ hJk]
    have h4 : Real.exp (ξ * (Op + Om)) * Real.exp (ξ * (ω.1 k - Om)) ≤
        Real.exp (ξ * (Op + Om)) * jInt ξ ω k := mul_le_mul_of_nonneg_left hlow (by positivity)
    nlinarith
  have hlog : Real.log (jInt ξ ω (k + 1) / jInt ξ ω k) ≤ Real.log 2 + ξ * (Op + Om) := by
    calc Real.log (jInt ξ ω (k + 1) / jInt ξ ω k) ≤ Real.log (2 * Real.exp (ξ * (Op + Om))) :=
          Real.log_le_log (div_pos hJk1 hJk) hratio
      _ = Real.log 2 + ξ * (Op + Om) := by
          rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  rw [uClock_of_mem hω, uClock_of_mem hω, ← mul_sub, Real.log_div hJk1.ne' hJ0.ne',
    Real.log_div hJk.ne' hJ0.ne']
  have e2 : Real.log (jInt ξ ω (k + 1)) - Real.log (jInt ξ ω 0) - (Real.log (jInt ξ ω k) - Real.log (jInt ξ ω 0)) =
      Real.log (jInt ξ ω (k + 1) / jInt ξ ω k) := by
    rw [Real.log_div hJk1.ne' hJk.ne']; ring
  rw [e2]
  have h5 := mul_le_mul_of_nonneg_left hlog (inv_nonneg.2 hξ.le)
  have e3 : ξ⁻¹ * (Real.log 2 + ξ * (Op + Om)) = ξ⁻¹ * Real.log 2 + Op + Om := by
    field_simp
    ring
  linarith

/-! ### The fresh start inside the environment -/

/-- On `Ω_good`, for `ℓ ≥ 0`: `t(u₀ + ℓ) − t(u₀) = τ(ℓ)` of the fresh start from `Y₀(Ψ_{u₀} ω)` along the forward
path of `Ψ_{u₀} ω`. -/
theorem tClock_add_sub_eq_fwdTau (hξ : 0 < ξ) (ha : 0 < a) {ω : envSpace d} (hω : ω ∈ goodSet d a) (u₀ : ℝ)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    tClock ξ a ω (u₀ + ℓ) - tClock ξ a ω u₀ =
      fwdTau ξ (yProc ξ a (uShift ξ a u₀ ω) 0) (fwdPath (uShift ξ a u₀ ω).1) ℓ := by
  rw [← tClock_eq_fwdTau hξ ha (uShift_mem_goodSet hω u₀) hℓ, uShift, tClock_envFlow hξ ha hω,
    uClock_tClock hξ ha]

/-- On `Ω_good`, for `ℓ ≥ 0`: `Y_{u₀+ℓ} = Y_ℓ` of the fresh start from `Y₀(Ψ_{u₀} ω)` along the forward path of
`Ψ_{u₀} ω`. -/
theorem yProc_add_eq_fwdY (hξ : 0 < ξ) (ha : 0 < a) {ω : envSpace d} (hω : ω ∈ goodSet d a) (u₀ : ℝ)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    yProc ξ a ω (u₀ + ℓ) = fwdY ξ (yProc ξ a (uShift ξ a u₀ ω) 0) (fwdPath (uShift ξ a u₀ ω).1) ℓ := by
  rw [← yProc_eq_fwdY hξ ha (uShift_mem_goodSet hω u₀) hℓ, yProc_uShift hξ ha hω]

theorem yProc_uShift_zero (hξ : 0 < ξ) (ha : 0 < a) {ω : envSpace d} (hω : ω ∈ goodSet d a) (u₀ : ℝ) :
    yProc ξ a (uShift ξ a u₀ ω) 0 = yProc ξ a ω u₀ := by
  rw [yProc_uShift hξ ha hω, add_zero]

section Transfer

variable {μG : Measure (DistRd d)} [IsProbabilityMeasure μG]

/-- **Transfer (B2.3(b))**: if `G = F(Y₀ ∘ Ψ_{u₀}, w⁺ ∘ Ψ_{u₀})` on `Ω_good`, then
`E_*[X(pastMap ∘ Ψ_{u₀}) · G] = E_*[X(pastMap) · f(Y₀)]`, `f(y) = E F(y, V)`, `V ~ driftBMLaw a 0`. -/
theorem lintegral_uShift_fresh (hξ : 0 < ξ) (ha : 0 < a) (hG : IsDilationInvariant μG) (u₀ : ℝ)
    {X : envSpace d → ℝ≥0∞} (hX : Measurable X) {F : ℝ × C(ℝ≥0, ℝ) → ℝ≥0∞} (hF : Measurable F)
    {G : envSpace d → ℝ≥0∞}
    (hGF : ∀ ω ∈ goodSet d a, G ω = F (yProc ξ a (uShift ξ a u₀ ω) 0, fwdPath (uShift ξ a u₀ ω).1)) :
    ∫⁻ ω, X (pastMap (uShift ξ a u₀ ω)) * G ω ∂(palmLaw d a ξ μG) =
      ∫⁻ ω, X (pastMap ω) * ∫⁻ V, F (yProc ξ a ω 0, V) ∂(driftBMLaw a 0) ∂(palmLaw d a ξ μG) := by
  rw [← lintegral_uShift_fwd hξ ha hG u₀ hX hF]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_goodSet_palmLaw] with ω hω
  rw [hGF ω hω]

/-- Invariance: `E_*[X(pastMap) · φ(Y₀)] = E_*[X(pastMap ∘ Ψ_{u₀}) · φ(Y_{u₀})]`. -/
theorem lintegral_past_yProc_zero_eq (hξ : 0 < ξ) (ha : 0 < a) (hG : IsDilationInvariant μG) (u₀ : ℝ)
    {X : envSpace d → ℝ≥0∞} (hX : Measurable X) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ ω, X (pastMap ω) * φ (yProc ξ a ω 0) ∂(palmLaw d a ξ μG) =
      ∫⁻ ω, X (pastMap (uShift ξ a u₀ ω)) * φ (yProc ξ a ω u₀) ∂(palmLaw d a ξ μG) := by
  have hm : Measurable fun ω : envSpace d => X (pastMap ω) * φ (yProc ξ a ω 0) :=
    (hX.comp measurable_pastMap).mul (hφ.comp ((measurable_yProc_uncurry hξ ha).comp
      (measurable_const.prodMk measurable_id)))
  conv_lhs => rw [← map_uShift_palmLaw hξ ha hG u₀]
  rw [lintegral_map hm (measurable_uShift hξ ha u₀)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_goodSet_palmLaw] with ω hω
  rw [yProc_uShift_zero hξ ha hω]

theorem measurable_fwdTau_snd (ξ ℓ : ℝ) : Measurable fun q : ℝ × C(ℝ≥0, ℝ) => fwdTau ξ q.1 q.2 ℓ := by
  have hf : Measurable fun q : ℝ × C(ℝ≥0, ℝ) => ((q.1, q.2, ℓ) : ℝ × C(ℝ≥0, ℝ) × ℝ) :=
    measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  exact (measurable_fwdTau_uncurry ξ).comp (f := fun q : ℝ × C(ℝ≥0, ℝ) => ((q.1, q.2, ℓ) : ℝ × C(ℝ≥0, ℝ) × ℝ)) hf

theorem measurable_fwdY_snd (ξ ℓ : ℝ) : Measurable fun q : ℝ × C(ℝ≥0, ℝ) => fwdY ξ q.1 q.2 ℓ := by
  have hf : Measurable fun q : ℝ × C(ℝ≥0, ℝ) => ((q.1, q.2, ℓ) : ℝ × C(ℝ≥0, ℝ) × ℝ) :=
    measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  exact (measurable_fwdY_uncurry ξ).comp (f := fun q : ℝ × C(ℝ≥0, ℝ) => ((q.1, q.2, ℓ) : ℝ × C(ℝ≥0, ℝ) × ℝ)) hf

/-- **Transfer, interval form** (for B3.5): for `ℓ ≥ 0`, `p ∈ ℝ`, measurable `φ ≥ 0` and `X ≥ 0`,
`E_*[X(pastMap ∘ Ψ_{u₀}) e^{−p (t(u₀+ℓ) − t(u₀))} φ(Y_{u₀+ℓ})] = E_*[X(pastMap) f(Y₀)]`,
`f(y) = E[e^{−p τ(ℓ)} φ(Y_ℓ)]` (fresh start from `y`). -/
theorem lintegral_uShift_exp_tClock_mul_eq (hξ : 0 < ξ) (ha : 0 < a) (hG : IsDilationInvariant μG) (u₀ : ℝ)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (p : ℝ) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) {X : envSpace d → ℝ≥0∞}
    (hX : Measurable X) :
    ∫⁻ ω, X (pastMap (uShift ξ a u₀ ω)) * (ENNReal.ofReal (Real.exp (-p * (tClock ξ a ω (u₀ + ℓ) -
        tClock ξ a ω u₀))) * φ (yProc ξ a ω (u₀ + ℓ))) ∂(palmLaw d a ξ μG) =
      ∫⁻ ω, X (pastMap ω) * ∫⁻ V, ENNReal.ofReal (Real.exp (-p * fwdTau ξ (yProc ξ a ω 0) V ℓ)) *
        φ (fwdY ξ (yProc ξ a ω 0) V ℓ) ∂(driftBMLaw a 0) ∂(palmLaw d a ξ μG) := by
  have hF : Measurable fun q : ℝ × C(ℝ≥0, ℝ) =>
      ENNReal.ofReal (Real.exp (-p * fwdTau ξ q.1 q.2 ℓ)) * φ (fwdY ξ q.1 q.2 ℓ) :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
      (measurable_fwdTau_snd ξ ℓ)))).mul (hφ.comp (measurable_fwdY_snd ξ ℓ))
  exact lintegral_uShift_fresh hξ ha hG u₀ hX hF (fun ω hω => by
    rw [tClock_add_sub_eq_fwdTau hξ ha hω u₀ hℓ, yProc_add_eq_fwdY hξ ha hω u₀ hℓ])

/-- **Transfer, gap form** (for B3.5): for `g ≥ 0`, measurable `ψ ≥ 0` and `X ≥ 0`,
`E_*[X(pastMap ∘ Ψ_{u₀}) ψ(Y_{u₀+g})] = E_*[X(pastMap) f(Y₀)]`, `f(y) = E ψ(Y_g)` (fresh start from `y`). -/
theorem lintegral_uShift_yProc_eq (hξ : 0 < ξ) (ha : 0 < a) (hG : IsDilationInvariant μG) (u₀ : ℝ) {g : ℝ}
    (hg : 0 ≤ g) {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) {X : envSpace d → ℝ≥0∞} (hX : Measurable X) :
    ∫⁻ ω, X (pastMap (uShift ξ a u₀ ω)) * ψ (yProc ξ a ω (u₀ + g)) ∂(palmLaw d a ξ μG) =
      ∫⁻ ω, X (pastMap ω) * ∫⁻ V, ψ (fwdY ξ (yProc ξ a ω 0) V g) ∂(driftBMLaw a 0) ∂(palmLaw d a ξ μG) :=
  lintegral_uShift_fresh hξ ha hG u₀ hX (F := fun q : ℝ × C(ℝ≥0, ℝ) => ψ (fwdY ξ q.1 q.2 g))
    (hψ.comp (measurable_fwdY_snd ξ g)) (fun ω hω => by rw [yProc_add_eq_fwdY hξ ha hω u₀ hg])

theorem measurable_decayF (ξ p ν ℓ : ℝ) :
    Measurable fun q : ℝ × C(ℝ≥0, ℝ) =>
      ENNReal.ofReal (Real.exp (-p * fwdTau ξ q.1 q.2 ℓ) * (1 + fwdY ξ q.1 q.2 ℓ ^ ν)) := by
  have hf : Measurable fun q : ℝ × C(ℝ≥0, ℝ) => ((q.1, q.2, ℓ) : ℝ × C(ℝ≥0, ℝ) × ℝ) :=
    measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  have h1 : Measurable fun q : ℝ × C(ℝ≥0, ℝ) => fwdTau ξ q.1 q.2 ℓ :=
    (measurable_fwdTau_uncurry ξ).comp (f := fun q : ℝ × C(ℝ≥0, ℝ) => ((q.1, q.2, ℓ) : ℝ × C(ℝ≥0, ℝ) × ℝ)) hf
  have h2 : Measurable fun q : ℝ × C(ℝ≥0, ℝ) => fwdY ξ q.1 q.2 ℓ :=
    (measurable_fwdY_uncurry ξ).comp (f := fun q : ℝ × C(ℝ≥0, ℝ) => ((q.1, q.2, ℓ) : ℝ × C(ℝ≥0, ℝ) × ℝ)) hf
  exact ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp (measurable_const.mul h1)).mul
    (measurable_const.add (h2.pow_const ν)))

/-- **Interval step of Proposition B3.5** (B2.3(b) + B3.3(iii)): for `0 < p' < p`, `ℓ ≥ 1`, `ν' = λ_a(p')/ξ` and
measurable `X ≥ 0`,
`E_*[X(pastMap ∘ Ψ_{u₀}) e^{−p (t(u₀+ℓ) − t(u₀))} (1 + Y_{u₀+ℓ}^{ν'})] ≤ K₁ e^{−λ'ℓ} E_*[X(pastMap ∘ Ψ_{u₀}) Y_{u₀}^{ν'}]`. -/
theorem lintegral_uShift_decay_le (hξ : 0 < ξ) (ha : 0 < a) (hG : IsDilationInvariant μG) (u₀ : ℝ) {ℓ : ℝ}
    (hℓ : 1 ≤ ℓ) {p p' : ℝ} (hp' : 0 < p') (hpp : p' < p) {X : envSpace d → ℝ≥0∞} (hX : Measurable X) :
    ∫⁻ ω, X (pastMap (uShift ξ a u₀ ω)) *
        ENNReal.ofReal (Real.exp (-p * (tClock ξ a ω (u₀ + ℓ) - tClock ξ a ω u₀)) *
          (1 + yProc ξ a ω (u₀ + ℓ) ^ (lamA a p' / ξ))) ∂(palmLaw d a ξ μG) ≤
      ENNReal.ofReal (decayK1 a ξ p p' * Real.exp (-(lamA a p' * ℓ))) *
        ∫⁻ ω, X (pastMap (uShift ξ a u₀ ω)) * ENNReal.ofReal (yProc ξ a ω u₀ ^ (lamA a p' / ξ))
          ∂(palmLaw d a ξ μG) := by
  set ν := lamA a p' / ξ
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hK1 : 0 ≤ decayK1 a ξ p p' := by
    unfold decayK1
    have := decayK0_nonneg ha.le hξ hp' hpp
    have h1 : 0 ≤ ξ ^ (2 * (lamA a p' / ξ)) := Real.rpow_nonneg hξ.le _
    have h2 : 0 ≤ (1 - Real.exp (-ξ)) ^ (-(lamA a p' / ξ)) := by
      refine Real.rpow_nonneg ?_ _
      have : Real.exp (-ξ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      linarith
    positivity
  have hc : 0 ≤ decayK1 a ξ p p' * Real.exp (-(lamA a p' * ℓ)) := mul_nonneg hK1 (Real.exp_pos _).le
  rw [lintegral_uShift_fresh hξ ha hG u₀ hX (measurable_decayF ξ p ν ℓ) (fun ω hω => by
    rw [tClock_add_sub_eq_fwdTau hξ ha hω u₀ hℓ0, yProc_add_eq_fwdY hξ ha hω u₀ hℓ0])]
  have hφ : Measurable fun y : ℝ => ENNReal.ofReal (y ^ ν) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const ν)
  rw [← lintegral_past_yProc_zero_eq hξ ha hG u₀ hX hφ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_goodSet_palmLaw] with ω hω
  have hY := yProc_pos hξ ha hω 0
  rw [mul_left_comm]
  gcongr
  refine (lintegral_decay_le ha hξ hY hp' hpp hℓ).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul hc]

/-- **Gap step of Proposition B3.5** (B2.3(b) + B3.4): if `E Y_g^κ ≤ K (1 + y^κ)` for the fresh start (all `y > 0`,
`g ≥ 0`), then `E_*[X(pastMap ∘ Ψ_{u₀}) Y_{u₀+g}^κ] ≤ K E_*[X(pastMap ∘ Ψ_{u₀}) (1 + Y_{u₀}^κ)]`. -/
theorem lintegral_uShift_lyapunov_le (hξ : 0 < ξ) (ha : 0 < a) (hG : IsDilationInvariant μG) (u₀ : ℝ) {g : ℝ}
    (hg : 0 ≤ g) {κ K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ y : ℝ, 0 < y → ∀ g : ℝ, 0 ≤ g →
      ∫⁻ V, ENNReal.ofReal (fwdY ξ y V g ^ κ) ∂(driftBMLaw a 0) ≤ ENNReal.ofReal (K * (1 + y ^ κ)))
    {X : envSpace d → ℝ≥0∞} (hX : Measurable X) :
    ∫⁻ ω, X (pastMap (uShift ξ a u₀ ω)) * ENNReal.ofReal (yProc ξ a ω (u₀ + g) ^ κ) ∂(palmLaw d a ξ μG) ≤
      ENNReal.ofReal K *
        ∫⁻ ω, X (pastMap (uShift ξ a u₀ ω)) * ENNReal.ofReal (1 + yProc ξ a ω u₀ ^ κ) ∂(palmLaw d a ξ μG) := by
  have hF : Measurable fun q : ℝ × C(ℝ≥0, ℝ) => ENNReal.ofReal (fwdY ξ q.1 q.2 g ^ κ) := by
    have hf : Measurable fun q : ℝ × C(ℝ≥0, ℝ) => ((q.1, q.2, g) : ℝ × C(ℝ≥0, ℝ) × ℝ) :=
      measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
    exact ENNReal.measurable_ofReal.comp (((measurable_fwdY_uncurry ξ).comp
      (f := fun q : ℝ × C(ℝ≥0, ℝ) => ((q.1, q.2, g) : ℝ × C(ℝ≥0, ℝ) × ℝ)) hf).pow_const κ)
  rw [lintegral_uShift_fresh hξ ha hG u₀ hX hF (fun ω hω => by rw [yProc_add_eq_fwdY hξ ha hω u₀ hg])]
  have hφ : Measurable fun y : ℝ => ENNReal.ofReal (1 + y ^ κ) :=
    ENNReal.measurable_ofReal.comp (measurable_const.add (measurable_id.pow_const κ))
  rw [← lintegral_past_yProc_zero_eq hξ ha hG u₀ hX hφ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_goodSet_palmLaw] with ω hω
  have hY := yProc_pos hξ ha hω 0
  rw [mul_left_comm]
  gcongr
  refine (hK _ hY g hg).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul hK0]

/-- **Lemma B3.6 (P_* form)**: for `0 < c ≤ a²/16`, `u₀ ∈ ℝ`, `U ≥ 0`, with `β = 2c/(ξa)`:
`E_* e^{c [t(u₀+U) − t(u₀)]} ≤ K₃ e^{2cU/a} (1 + (ξ²)^{−β} E_* Y₀^{−β})`. -/
theorem lintegral_exp_tClock_sub_palmLaw_le (hξ : 0 < ξ) (ha : 0 < a) (hG : IsDilationInvariant μG) {c : ℝ}
    (hc0 : 0 < c) (hc : c ≤ a ^ 2 / 16) (u₀ : ℝ) {U : ℝ} (hU : 0 ≤ U) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (c * (tClock ξ a ω (u₀ + U) - tClock ξ a ω u₀))) ∂(palmLaw d a ξ μG) ≤
      ENNReal.ofReal (durK3 a c * Real.exp (2 * c * U / a)) *
        (1 + ENNReal.ofReal ((ξ ^ 2) ^ (-(2 * c / (ξ * a)))) *
          ∫⁻ ω, ENNReal.ofReal (yProc ξ a ω 0 ^ (-(2 * c / (ξ * a)))) ∂(palmLaw d a ξ μG)) := by
  set β := 2 * c / (ξ * a)
  have hK3 : 0 ≤ durK3 a c * Real.exp (2 * c * U / a) :=
    mul_nonneg (le_trans zero_le_one (one_le_durK3 a hc0.le)) (Real.exp_pos _).le
  have hF : Measurable fun q : ℝ × C(ℝ≥0, ℝ) => ENNReal.ofReal (Real.exp (c * fwdTau ξ q.1 q.2 U)) := by
    have hf : Measurable fun q : ℝ × C(ℝ≥0, ℝ) => ((q.1, q.2, U) : ℝ × C(ℝ≥0, ℝ) × ℝ) :=
      measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
      ((measurable_fwdTau_uncurry ξ).comp
        (f := fun q : ℝ × C(ℝ≥0, ℝ) => ((q.1, q.2, U) : ℝ × C(ℝ≥0, ℝ) × ℝ)) hf)))
  have h1 := lintegral_uShift_fresh hξ ha hG u₀ (X := fun _ => 1) measurable_const hF
    (G := fun ω => ENNReal.ofReal (Real.exp (c * (tClock ξ a ω (u₀ + U) - tClock ξ a ω u₀))))
    (fun ω hω => by simp only; rw [tClock_add_sub_eq_fwdTau hξ ha hω u₀ hU])
  simp only [one_mul] at h1
  rw [h1]
  have hm : Measurable fun ω : envSpace d => ENNReal.ofReal (yProc ξ a ω 0 ^ (-β)) :=
    ENNReal.measurable_ofReal.comp (((measurable_yProc_uncurry hξ ha).comp
      (measurable_const.prodMk measurable_id)).pow_const _)
  calc ∫⁻ ω, ∫⁻ V, ENNReal.ofReal (Real.exp (c * fwdTau ξ (yProc ξ a ω 0) V U)) ∂(driftBMLaw a 0)
        ∂(palmLaw d a ξ μG)
      ≤ ∫⁻ ω, ENNReal.ofReal (durK3 a c * Real.exp (2 * c * U / a)) *
          (1 + ENNReal.ofReal ((ξ ^ 2) ^ (-β)) * ENNReal.ofReal (yProc ξ a ω 0 ^ (-β))) ∂(palmLaw d a ξ μG) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_goodSet_palmLaw] with ω hω
        have hY := yProc_pos hξ ha hω 0
        refine (lintegral_exp_fwdTau_le ha hξ hY hc0 hc hU).trans (le_of_eq ?_)
        rw [Real.mul_rpow (by positivity) hY.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
          ← ENNReal.ofReal_mul hK3]
    _ = ENNReal.ofReal (durK3 a c * Real.exp (2 * c * U / a)) *
          (1 + ENNReal.ofReal ((ξ ^ 2) ^ (-β)) *
            ∫⁻ ω, ENNReal.ofReal (yProc ξ a ω 0 ^ (-β)) ∂(palmLaw d a ξ μG)) := by
        have := isProbabilityMeasure_palmLaw (μG := μG) hξ ha
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
          lintegral_const, measure_univ, mul_one, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- **Lemma B3.6 (P_* form), constant version**: for `0 < c ≤ a²/16` there is `K₃' < ∞` with
`E_* e^{c [t(u₀+U) − t(u₀)]} ≤ K₃' e^{2cU/a}` for all `u₀ ∈ ℝ`, `U ≥ 0` (finite by Lemma B2.4). -/
theorem exists_lintegral_exp_tClock_sub_palmLaw_le (hξ : 0 < ξ) (ha : 0 < a) (hG : IsDilationInvariant μG)
    {c : ℝ} (hc0 : 0 < c) (hc : c ≤ a ^ 2 / 16) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u₀ U : ℝ, 0 ≤ U →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (c * (tClock ξ a ω (u₀ + U) - tClock ξ a ω u₀))) ∂(palmLaw d a ξ μG) ≤
        ENNReal.ofReal (K * Real.exp (2 * c * U / a)) := by
  set β := 2 * c / (ξ * a)
  have hβ : -1 - 2 * a / ξ < -β := by
    have h1 : β ≤ a / (8 * ξ) := by
      simp only [β]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2 : a / (8 * ξ) < 1 + 2 * a / ξ := by
      rw [div_lt_iff₀ (by positivity)]
      field_simp
      nlinarith
    linarith
  set I := ∫⁻ ω, ENNReal.ofReal (yProc ξ a ω 0 ^ (-β)) ∂(palmLaw d a ξ μG)
  have hI : I < ∞ := lintegral_yProc_zero_rpow_palmLaw_lt_top hξ ha hβ
  refine ⟨durK3 a c * (1 + (ξ ^ 2) ^ (-β) * I.toReal), ?_, fun u₀ U hU => ?_⟩
  · have := one_le_durK3 a hc0.le
    have : 0 ≤ (ξ ^ 2) ^ (-β) := Real.rpow_nonneg (by positivity) _
    positivity
  refine (lintegral_exp_tClock_sub_palmLaw_le hξ ha hG hc0 hc u₀ hU).trans (le_of_eq ?_)
  have hK3 : 0 ≤ durK3 a c * Real.exp (2 * c * U / a) :=
    mul_nonneg (le_trans zero_le_one (one_le_durK3 a hc0.le)) (Real.exp_pos _).le
  have hq : 0 ≤ (ξ ^ 2) ^ (-β) := Real.rpow_nonneg (by positivity) _
  set J := I.toReal with hJ
  have hIJ : I = ENNReal.ofReal J := (ENNReal.ofReal_toReal hI.ne).symm
  change ENNReal.ofReal (durK3 a c * Real.exp (2 * c * U / a)) * (1 + ENNReal.ofReal ((ξ ^ 2) ^ (-β)) * I) =
    ENNReal.ofReal (durK3 a c * (1 + (ξ ^ 2) ^ (-β) * J) * Real.exp (2 * c * U / a))
  rw [hIJ, ← ENNReal.ofReal_mul hq, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (mul_nonneg hq ENNReal.toReal_nonneg), ← ENNReal.ofReal_mul hK3]
  congr 1
  ring

end Transfer

end ConformalDimension.Radial
