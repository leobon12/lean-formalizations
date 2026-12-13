import CriticalCase.CD.Radial.CritLaw
import CriticalCase.CD.Radial.StationaryPlug
import ConformalDimension.Radial.Interfaces
import ConformalDimension.Marks.EnvMoments

/-!
# R12a: the Brownian-part map, the critical environment field and metric (packet P-CD-R12a)

Source: CD = `source/conformal-dimension-2026-11-23.txt`, §4 marks (l. 520–600); blueprint `blueprint/CD-R.md` §R12
(R12.1–R12.4, R12.6); plan `planning/PACKETS-CD.md`, card R12a.

* **Definitions** (verbatim from `planning/drafts/PLAN-CD/ProbeR.lean`): `brownianPart` (R12.1, `β(ω) = (w − 2u⁻, g, ϑ)`),
  `radCorr` (R12.2, `P(2u⁻)`), `critCutW` (the critical cut-off weight), `envMetricCrit` (the critical environment metric)
  and `Prop51InputCrit` (the critical Proposition 5.1 input).
* **Headline** `map_brownianPart_critLaw`: `(critLaw d ξ μG).map (brownianPart ξ) = envLaw₀ d 0 μG` exactly. On R1's good
  inputs `(B⁺, (q, B⁻), g, ϑ)` the path `w − 2u⁻` of the glued environment is `twoSidedPath (B⁺, B⁻)` (CD-R R1.2 (d),
  `bpPath_glue`), and `(B⁺, B⁻, g, ϑ)` has law `W ⊗ W ⊗ μG ⊗ Haar`. The map `β` is measurable because the dependent `if` in
  its definition always takes its first branch (`continuous_bpFun`: `u` is continuous for every environment).
* **Transfer** `ae_brownianPart_of_ae`: every `envLaw₀ d 0 μG`-almost-sure property of the environment holds for `β(ω)`,
  `critLaw`-almost surely.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric ProbabilityTheory
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.CD.Radial

open ConformalDimension ConformalDimension.Radial ConformalDimension.Graph HigherDimLQGMetric

variable {d : ℕ}

/-! ### Definitions (verbatim from `ProbeR.lean`; owner R12a) -/

open Classical in
/-- R12.1: `β(ω) = (w − 2u⁻, g, ϑ)` (junk branch off continuity). -/
def brownianPart (ξ : ℝ) (ω : envSpace d) : envSpace d :=
  if h : Continuous (fun t => ω.1 t - 2 * min (uClock ξ 0 ω t) 0) then (⟨_, h⟩, ω.2) else ω

section NeZeroDefs

variable [NeZero d]

/-- R12.2: the radial correction `P(2u⁻)`. -/
def radCorr (ξ : ℝ) (ω : envSpace d) (x : Rd d) : ℝ := Field.projP (fun t => 2 * min (uClock ξ 0 ω t) 0) x

open Classical in
/-- R12.2: the critical cut-off weight (junk branch off continuity). -/
def critCutW (γ ξ : ℝ) (n : ℕ) (ω : envSpace d) : C(Rd d, ℝ) :=
  let F : Rd d → ℝ := fun z =>
    (if z = 0 then γ * Real.log (n + 1) else min (-γ * Real.log ‖z‖ + radCorr ξ ω z) (γ * Real.log (n + 1))) -
      ξ⁻¹ * Real.log (jInt ξ ω 0)
  if h : Continuous F then ⟨F, h⟩ else 0

/-- R12.2: the critical environment metric (monotone limit of the cut-offs). -/
def envMetricCrit (D : DistRd d → ContMetric d) (γ ξ : ℝ) (ω : envSpace d) (f : C(Rd d, ℝ)) : ContMetric d :=
  limMetric fun n => D (addFun (Field.envField 0 (brownianPart ξ ω)) (critCutW γ ξ n ω + f))

/-- The critical Proposition 5.1 input (twin of `ConformalDimension.Prop51Input` with `critLaw`, `envMetricCrit`). -/
def Prop51InputCrit (d : ℕ) [NeZero d] (ξ : ℝ) (D : DistRd d → ContMetric d) (p : ℝ) : Prop :=
  (∀ f : C(Rd d, ℝ), (∀ z, |f z| ≤ 1) →
    ∀ᵐ e ∂(critLaw d ξ (Field.residualLaw d)), ProperSpace (envMetricCrit D (Real.sqrt (2 * d)) ξ e f).Space) ∧
  ∃ ζ : ℝ, 0 < ζ ∧ ζ < 1 ∧ ∀ α₀ : ℝ, 0 < α₀ → ∃ α : ℝ, 0 < α ∧ α ≤ α₀ ∧ ∃ η : ℝ, 0 < η ∧ η < α ∧
    ∃ q : ℝ, Real.sqrt (2 * d) / ξ < q ∧ ∃ C : ℝ, ∃ b : ℝ, 1 < b ∧
      ∀ n : ℕ, 1 ≤ n → ∀ R₀ : ℝ, 0 < R₀ → ∀ f : C(Rd d, ℝ), (∀ z, |f z| ≤ 1) →
        ∫⁻ e, ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n,
            vWeight (envMetricCrit D (Real.sqrt (2 * d)) ξ e f) α ζ η R₀ b (j : ℤ) 0) ^ p)
          ∂(critLaw d ξ (Field.residualLaw d)) ≤ ENNReal.ofReal (C * α ^ (q * n))

end NeZeroDefs

/-! ### The clock `u` is continuous for every environment; `β` is measurable -/

section Measurable

/-- An integrable tail on `(−∞, 0]` of a continuous function gives integrability on every `(−∞, t]`. -/
theorem integrableOn_Iic_of_Iic_zero {f : ℝ → ℝ} (hf : Continuous f) (h0 : IntegrableOn f (Iic 0)) (t : ℝ) :
    IntegrableOn f (Iic t) := by
  rcases le_or_gt t 0 with ht | ht
  · exact h0.mono_set (Iic_subset_Iic.2 ht)
  · have h1 : IntegrableOn f (Icc 0 t) := hf.continuousOn.integrableOn_Icc
    refine (h0.union h1).mono_set fun v (hv : v ≤ t) => ?_
    rcases le_or_gt v 0 with hv0 | hv0
    · exact Or.inl hv0
    · exact Or.inr ⟨hv0.le, hv⟩

/-- Integrability on some `(−∞, t]` gives integrability on `(−∞, 0]`. -/
theorem integrableOn_Iic_zero_of_Iic {f : ℝ → ℝ} (hf : Continuous f) {t : ℝ} (ht : IntegrableOn f (Iic t)) :
    IntegrableOn f (Iic 0) := by
  rcases le_or_gt 0 t with h | h
  · exact ht.mono_set (Iic_subset_Iic.2 h)
  · have h1 : IntegrableOn f (Icc t 0) := hf.continuousOn.integrableOn_Icc
    refine (ht.union h1).mono_set fun v (hv : v ≤ 0) => ?_
    rcases le_or_gt v t with hvt | hvt
    · exact Or.inl hvt
    · exact Or.inr ⟨hvt.le, hv⟩

theorem continuous_expPath' (ξ : ℝ) (ω : envSpace d) : Continuous fun v => Real.exp (ξ * ω.1 v) :=
  Real.continuous_exp.comp (continuous_const.mul ω.1.continuous)

/-- **`u` is continuous for every environment** (at `a = 0`): off `goodSet` it is the identity; on `goodSet` either the
exponential is integrable at `−∞` (then `J` is continuous and positive) or `J ≡ 0` (then `u ≡ 0`). -/
theorem continuous_uClock_zero (ξ : ℝ) (ω : envSpace d) : Continuous (uClock ξ 0 ω) := by
  by_cases hg : ω ∈ goodSet d 0
  · have e : uClock ξ 0 ω = fun t => ξ⁻¹ * Real.log (jInt ξ ω t / jInt ξ ω 0) := funext (uClock_of_mem hg)
    rw [e]
    have hc := continuous_expPath' ξ ω
    by_cases hI : IntegrableOn (fun v => Real.exp (ξ * ω.1 v)) (Iic 0)
    · have hIt := integrableOn_Iic_of_Iic_zero hc hI
      have hpos : ∀ t, 0 < jInt ξ ω t := fun t => by
        rw [jInt, setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun v => (Real.exp_pos _).le) (hIt t)]
        have hs : Function.support (fun v => Real.exp (ξ * ω.1 v)) = univ :=
          Function.support_eq_univ fun v => (Real.exp_pos _).ne'
        rw [hs, univ_inter, Real.volume_Iic]
        exact ENNReal.zero_lt_top
      have hJ : ∀ t, jInt ξ ω t = jInt ξ ω 0 + ∫ v in (0 : ℝ)..t, Real.exp (ξ * ω.1 v) := fun t => by
        rw [← intervalIntegral.integral_Iic_sub_Iic (hIt 0) (hIt t), jInt, jInt]
        ring
      have hJc : Continuous fun t => jInt ξ ω t := by
        have h := intervalIntegral.continuous_primitive (μ := volume)
          (fun a b => hc.intervalIntegrable a b) 0
        exact (continuous_const.add h).congr fun t => (hJ t).symm
      refine continuous_const.mul ((hJc.div_const _).log fun t => ?_)
      exact (div_pos (hpos t) (hpos 0)).ne'
    · have h0 : ∀ t, jInt ξ ω t = 0 := fun t => by
        rw [jInt]
        refine integral_undef fun hit => hI ?_
        exact integrableOn_Iic_zero_of_Iic hc hit
      simp only [h0, div_zero, Real.log_zero, mul_zero]
      exact continuous_const
  · have e : uClock ξ 0 ω = fun t => t := funext (uClock_of_not_mem hg)
    rw [e]
    exact continuous_id

theorem continuous_bpFun (ξ : ℝ) (ω : envSpace d) :
    Continuous fun t => ω.1 t - 2 * min (uClock ξ 0 ω t) 0 :=
  ω.1.continuous.sub (continuous_const.mul ((continuous_uClock_zero ξ ω).min continuous_const))

/-- The path `w − 2u⁻` of an environment (always continuous). -/
def bpPath (ξ : ℝ) (ω : envSpace d) : C(ℝ, ℝ) := ⟨fun t => ω.1 t - 2 * min (uClock ξ 0 ω t) 0, continuous_bpFun ξ ω⟩

theorem bpPath_apply (ξ : ℝ) (ω : envSpace d) (t : ℝ) : bpPath ξ ω t = ω.1 t - 2 * min (uClock ξ 0 ω t) 0 := rfl

/-- The dependent `if` of `brownianPart` always takes its first branch. -/
theorem brownianPart_eq (ξ : ℝ) (ω : envSpace d) : brownianPart ξ ω = (bpPath ξ ω, ω.2) := by
  unfold brownianPart
  split_ifs with h
  · rfl
  · exact absurd (continuous_bpFun ξ ω) h

@[simp] theorem brownianPart_snd (ξ : ℝ) (ω : envSpace d) : (brownianPart ξ ω).2 = ω.2 := by
  rw [brownianPart_eq]

theorem brownianPart_fst (ξ : ℝ) (ω : envSpace d) : (brownianPart ξ ω).1 = bpPath ξ ω := by
  rw [brownianPart_eq]

theorem measurable_bpPath (ξ : ℝ) : Measurable (bpPath (d := d) ξ) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have h1 : Measurable fun ω : envSpace d => ω.1 t := (continuous_eval_const t).measurable.comp measurable_fst
  exact h1.sub (measurable_const.mul ((measurable_uClock ξ 0 t).min measurable_const))

theorem measurable_brownianPart (ξ : ℝ) : Measurable (brownianPart (d := d) ξ) := by
  have e : brownianPart (d := d) ξ = fun ω => (bpPath ξ ω, ω.2) := funext (brownianPart_eq ξ)
  rw [e]
  exact (measurable_bpPath ξ).prodMk measurable_snd

end Measurable

/-! ### The pathwise identity `w − 2u⁻ = twoSidedPath (B⁺, B⁻)` under (7.4) (CD-R R1.2 (d)) -/

section Glue

variable {ξ q : ℝ} {B₁ B₂ : C(ℝ≥0, ℝ)}

/-- `u(t) ≥ 0` for `t ≥ 0` on the glued environment. -/
theorem uClock_glue_nonneg (hξ : 0 < ξ) (hq : 0 < q) (h₁ : IsGoodPath ξ B₁) (h₂ : IsGoodPath ξ B₂)
    (x : DistRd d × UnitAddCircle) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ uClock ξ 0 (glueEnv ((B₁, critPast ξ q B₂), x)) t := by
  have hω := glue_mem_critGood hξ hq h₁ h₂ x
  rw [uClock_of_mem hω.1.1, jInt_glue_pos hξ hq h₁ h₂ x ht, jInt_glue_zero hξ hq h₁ h₂ x]
  refine mul_nonneg (inv_nonneg.2 hξ.le) (Real.log_nonneg ?_)
  rw [le_div_iff₀ (by positivity)]
  have := fwdA_nonneg ξ B₁ ht
  linarith

/-- `u(−s) = −ξ⁻¹ log(1 + q A_s(B⁻))` for `s ≥ 0` on the glued environment (CD-R R1.2 (c)). -/
theorem uClock_glue_neg (hξ : 0 < ξ) (hq : 0 < q) (h₁ : IsGoodPath ξ B₁) (h₂ : IsGoodPath ξ B₂)
    (x : DistRd d × UnitAddCircle) {s : ℝ} (hs : 0 ≤ s) :
    uClock ξ 0 (glueEnv ((B₁, critPast ξ q B₂), x)) (-s) = -(ξ⁻¹ * Real.log (1 + q * fwdA ξ B₂ s)) := by
  have hω := glue_mem_critGood hξ hq h₁ h₂ x
  have hp := one_add_mul_fwdA_pos (ξ := ξ) hq.le B₂ hs
  rw [uClock_of_mem hω.1.1, jInt_glue_neg hξ hq h₁ h₂ x hs, jInt_glue_zero hξ hq h₁ h₂ x]
  have e : 1 / (q * (1 + q * fwdA ξ B₂ s)) / (1 / q) = (1 + q * fwdA ξ B₂ s)⁻¹ := by
    field_simp
  rw [e, Real.log_inv]
  ring

/-- **R1.2 (d)**: on the glued environment, `w − 2u⁻ = twoSidedPath (B⁺, B⁻)`. -/
theorem bpPath_glue (hξ : 0 < ξ) (hq : 0 < q) (h₁ : IsGoodPath ξ B₁) (h₂ : IsGoodPath ξ B₂)
    (x : DistRd d × UnitAddCircle) :
    bpPath ξ (glueEnv ((B₁, critPast ξ q B₂), x)) = LBMHigherDim.Copy.twoSidedPath (B₁, B₂) := by
  ext t
  rw [bpPath_apply]
  rcases le_total 0 t with ht | ht
  · rw [min_eq_right (uClock_glue_nonneg hξ hq h₁ h₂ x ht), mul_zero, sub_zero]
    show LBMHigherDim.Copy.twoSidedPath (B₁, critPast ξ q B₂) t = _
    rw [twoSidedPath_of_nonneg _ ht, twoSidedPath_of_nonneg _ ht]
  · have hs : 0 ≤ -t := by linarith
    have hu := uClock_glue_neg hξ hq h₁ h₂ x hs
    rw [neg_neg] at hu
    have hlog : 0 ≤ Real.log (1 + q * fwdA ξ B₂ (-t)) :=
      Real.log_nonneg (by have := mul_nonneg hq.le (fwdA_nonneg ξ B₂ hs); linarith)
    have hle : uClock ξ 0 (glueEnv ((B₁, critPast ξ q B₂), x)) t ≤ 0 := by
      rw [hu]; have := mul_nonneg (inv_nonneg.2 hξ.le) hlog; linarith
    rw [min_eq_left hle, hu]
    show LBMHigherDim.Copy.twoSidedPath (B₁, critPast ξ q B₂) t - _ = _
    rw [twoSidedPath_of_nonpos _ ht, twoSidedPath_of_nonpos _ ht, critPast_zero, h₂.zero,
      critPast_apply_of_nonneg hq.le, Real.coe_toNNReal _ hs]
    field_simp
    ring

end Glue

/-! ### The headline (R12.1) -/

section Headline

variable {ξ : ℝ} {μG : Measure (DistRd d)}

/-- **R12a headline (the Brownian-part map, CD-R R12.1)**: `β` pushes the critical law `P_*` exactly onto
`P₀ = envLaw₀ d 0 μG`. -/
theorem map_brownianPart_critLaw (hξ : 0 < ξ) [IsProbabilityMeasure μG] :
    (critLaw d ξ μG).map (brownianPart ξ) = envLaw₀ d 0 μG := by
  have := isProbabilityMeasure_qLaw hξ
  rw [critLaw_eq_map hξ μG, Measure.map_map (measurable_brownianPart ξ) (measurable_critGlue ξ)]
  have hae : brownianPart ξ ∘ critGlue d ξ =ᵐ[critInput d ξ μG]
      fun p => (LBMHigherDim.Copy.twoSidedPath (p.1.1, p.1.2.2), p.2) := by
    filter_upwards [ae_critInput hξ μG] with p hp
    show brownianPart ξ (glueEnv ((p.1.1, critPast ξ p.1.2.1 p.1.2.2), p.2)) = _
    rw [brownianPart_eq, bpPath_glue hξ hp.1 hp.2.1 hp.2.2]
    rfl
  rw [Measure.map_congr hae]
  have e : (fun p : (C(ℝ≥0, ℝ) × ℝ × C(ℝ≥0, ℝ)) × (DistRd d × UnitAddCircle) =>
      (LBMHigherDim.Copy.twoSidedPath (p.1.1, p.1.2.2), p.2)) =
      Prod.map LBMHigherDim.Copy.twoSidedPath id ∘ Prod.map (Prod.map id Prod.snd) id := rfl
  have hm1 : Measurable (Prod.map (Prod.map (id : C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ)) (Prod.snd : ℝ × C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ)))
      (id : DistRd d × UnitAddCircle → DistRd d × UnitAddCircle)) :=
    (measurable_id.prodMap measurable_snd).prodMap measurable_id
  rw [e, ← Measure.map_map (continuous_twoSidedPath.measurable.prodMap measurable_id) hm1, critInput,
    ← Measure.map_prod_map _ _ (measurable_id.prodMap measurable_snd) measurable_id,
    ← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id, Measure.map_id,
    Measure.map_snd_prod, measure_univ, one_smul,
    ← Measure.map_prod_map _ _ continuous_twoSidedPath.measurable measurable_id, Measure.map_id,
    envLaw₀, wienerDriftLaw]
  have h0 : driftAdd 0 = id := funext fun w => by ext t; simp
  rw [h0, Measure.map_id]
  rfl

/-- **Transfer through `β`**: an `envLaw₀ d 0 μG`-almost-sure property of the environment holds for `β(ω)`,
`critLaw`-almost surely. -/
theorem ae_brownianPart_of_ae (hξ : 0 < ξ) [IsProbabilityMeasure μG] {p : envSpace d → Prop}
    (h : ∀ᵐ ω ∂(envLaw₀ d 0 μG), p ω) : ∀ᵐ ω ∂(critLaw d ξ μG), p (brownianPart ξ ω) := by
  rw [← map_brownianPart_critLaw hξ] at h
  exact ae_of_ae_map (measurable_brownianPart ξ).aemeasurable h

end Headline

/-! ### The fixed enlarged annulus and the smooth radial component `R_t` (4.3) -/

section Annulus

open Marks

/-- The fixed enlarged annulus `A = {ρ/20 ≤ |x| ≤ 3ρe⁴}` (`ρ = e⁴`) carrying every mark domain (CD l. 526-530). -/
def markAnn (d : ℕ) : Set (Rd d) := {x | 2 * cutR ≤ ‖x‖ ∧ ‖x‖ ≤ 3 * shellR 4}

/-- Every mark domain lies in the fixed annulus `A`. -/
theorem isMarkDomain_subset_markAnn {V : Set (Rd d)} (hV : IsMarkDomain V) : V ⊆ markAnn d :=
  fun _ hx => hV.norm_bounds hx

theorem two_le_norm_of_mem_markAnn {x : Rd d} (hx : x ∈ markAnn d) : 2 ≤ ‖x‖ :=
  two_le_two_mul_cutR.trans hx.1

/-- `R_t(x) = P(W_{t+·} − W_t)(x)`: the smooth radial component (CD (4.3)) of the path `w` at time `t`. -/
def envRadComp (w : C(ℝ, ℝ)) (t : ℝ) (x : Rd d) : ℝ := Field.projP (fun r => w (t + r) - w t) x

end Annulus

/-! ### The repaired local mark (GCR-R12a-1)

`envMark L 0 γ ξ t ω` applies `L` to the raw critical field, which is singular at `0` and not `LGF + continuous`; there
`L` is unconstrained. `critMark` reads the same costs through the locality functionals of `L` on the six mark domains
(pattern of CDL `resMark`), so it is pathwise defined; it equals `envMark` almost surely under `P₀`
(`ae_critMark_eq_envMark`) and, on forward times, equals `envMark` at `β(ω)` almost surely under `P_*`
(`ae_critMark_eq_envMark_brownianPart`). -/

section CritMark

open Marks
open GMCTilings (pathShift)

variable [NeZero d] {ξ Q : ℝ} {D L : DistRd d → ContMetric d}

/-- The locality functional of `L` on `U` for the unit field `h + weightCut` under `μ₂ = envLaw2 d 0` (a choice). -/
def unitLocFun (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D) (γ : ℝ)
    (U : TopologicalSpace.Opens (Rd d)) : DistOn U → (Rd d → Rd d → ℝ≥0∞) :=
  (hL.locality hD (envLaw2 d 0) (isLGFPlusCont_unitField 0 γ) U).choose

theorem measurable_unitLocFun (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D)
    (γ : ℝ) (U : TopologicalSpace.Opens (Rd d)) : Measurable (unitLocFun hL hD γ U) :=
  (hL.locality hD (envLaw2 d 0) (isLGFPlusCont_unitField 0 γ) U).choose_spec.1

theorem ae_internal_eq_unitLocFun (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D)
    (γ : ℝ) (U : TopologicalSpace.Opens (Rd d)) :
    ∀ᵐ p ∂(envLaw2 d 0), ∀ z ∈ U, ∀ w ∈ U,
      (L (unitField 0 γ p)).internal U z w = unitLocFun hL hD γ U (restrictTo U (unitField 0 γ p)) z w :=
  (hL.locality hD (envLaw2 d 0) (isLGFPlusCont_unitField 0 γ) U).choose_spec.2

open Classical in
/-- The internal-metric data on `V` read off a field `φ` through the locality functional of `L`. -/
def unitData (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D) (γ : ℝ)
    (φ : DistRd d) (V : Set (Rd d)) : Rd d → Rd d → ℝ≥0∞ :=
  if hV : IsOpen V then maskIn V (unitLocFun hL hD γ ⟨V, hV⟩ (restrictTo ⟨V, hV⟩ φ)) else fun _ _ => ⊤

/-- **The repaired local mark** `M(t)(ω)` (`cd.def.local-mark`): the unit mark of the anchor's unit field
`h(θ_s ω) + weightCut` (`s = cellAnchor t ω ∈ [t, t + 1)`), read through the locality functionals of `L` on the mark
domains, renormalized by `e^{ξ(W_s − W_t)}` (from `e^{ξ W_s}` to the current radial value `e^{ξ W_t}`). -/
def critMark (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D) (γ : ℝ) (t : ℝ)
    (ω : envSpace d) : ℝ≥0∞ :=
  markRaw fun V u v => ENNReal.ofReal (Real.exp (ξ * (ω.1 (cellAnchor t ω) - ω.1 t))) *
    unitData hL hD γ (unitField 0 γ (shift2 (cellAnchor t ω) (env2 ω))) V u v

theorem unitData_congr (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D) (γ : ℝ)
    {φ φ' : DistRd d} {V : Set (Rd d)} (hV : IsOpen V) (h : restrictTo ⟨V, hV⟩ φ = restrictTo ⟨V, hV⟩ φ') :
    unitData hL hD γ φ V = unitData hL hD γ φ' V := by
  rw [unitData, unitData, dite_eq_left hV, dite_eq_left hV, h]

/-- **Joint measurability** of `(t, ω) ↦ M(t)(ω)`. -/
theorem measurable_critMark (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D)
    (γ : ℝ) : Measurable fun q : ℝ × envSpace d => critMark hL hD γ q.1 q.2 := by
  have hs : Measurable fun q : ℝ × envSpace d => shift2 (cellAnchor q.1 q.2) (env2 q.2) :=
    measurable_shift2_uncurry.comp (measurable_cellAnchor.prodMk (measurable_env2.comp measurable_snd))
  have hw : Measurable fun q : ℝ × envSpace d => q.2.1 (cellAnchor q.1 q.2) - q.2.1 q.1 := by
    have he : Measurable fun q : envSpace d × ℝ => q.1.1 q.2 := Field.measurable_path_uncurry
    exact (he.comp ((measurable_snd).prodMk measurable_cellAnchor)).sub (he.comp (measurable_snd.prodMk measurable_fst))
  have hc : Measurable fun q : ℝ × envSpace d =>
      ENNReal.ofReal (Real.exp (ξ * (q.2.1 (cellAnchor q.1 q.2) - q.2.1 q.1))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hw))
  refine measurable_markRaw fun V u v => hc.mul ?_
  classical
  by_cases hV : IsOpen V
  · simp only [unitData, dite_eq_left hV, maskIn]
    split_ifs
    · have h1 : Measurable fun q : ℝ × envSpace d =>
          restrictTo ⟨V, hV⟩ (unitField 0 γ (shift2 (cellAnchor q.1 q.2) (env2 q.2))) :=
        (measurable_restrictTo _).comp ((measurable_unitField 0 γ).comp hs)
      exact (measurable_pi_apply v).comp ((measurable_pi_apply u).comp
        ((measurable_unitLocFun hL hD γ ⟨V, hV⟩).comp h1))
    · exact measurable_const
  · simp only [unitData, dite_eq_right hV]; exact measurable_const

/-- `μ₂`-a.s.: the metric of the unit field is a length metric and its internal metrics on every mark domain are the
locality data. -/
theorem ae_unit_internal_eq (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D)
    (γ : ℝ) :
    ∀ᵐ p ∂(envLaw2 d 0), (L (unitField 0 γ p)).IsLength ∧
      ∀ V, IsMarkDomain V → (L (unitField 0 γ p)).internal V = unitData hL hD γ (unitField 0 γ p) V := by
  have hdom : ∀ V : Set (Rd d), IsMarkDomain V → ∀ᵐ p ∂(envLaw2 d 0),
      (L (unitField 0 γ p)).internal V = unitData hL hD γ (unitField 0 γ p) V := by
    intro V hV
    have hVo := hV.isOpen
    filter_upwards [ae_internal_eq_unitLocFun hL hD γ ⟨V, hVo⟩] with p hp
    rw [unitData, dite_eq_left hVo]
    exact internal_eq_maskIn _ hp
  have hE : ∀ᵐ p ∂(envLaw2 d 0), ∀ f ∈ coverF d,
      (L (unitField 0 γ p)).internal (annE f) = unitData hL hD γ (unitField 0 γ p) (annE f) :=
    (coverF d).eventually_all.2 fun f hf => hdom _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨f, hf, rfl⟩)))))
  filter_upwards [hL.ae_isLength hD (envLaw2 d 0) (isLGFPlusCont_unitField 0 γ),
    hdom _ (Or.inl rfl), hdom _ (Or.inr (Or.inl rfl)), hdom _ (Or.inr (Or.inr (Or.inl rfl))),
    hdom _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hdom _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), hE]
    with p hlen hA hB1 hB2 hC1 hC2 hEp
  refine ⟨hlen, fun V hV => ?_⟩
  rcases hV with rfl | rfl | rfl | rfl | rfl | ⟨f, hf, rfl⟩
  exacts [hA, hB1, hB2, hC1, hC2, hEp f hf]

/-- Pathwise: if the anchor's unit field has a length metric whose internal metrics on the mark domains are the
locality data, then `critMark = envMark`. -/
theorem critMark_eq_envMark_of (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D)
    (γ t : ℝ) (ω : envSpace d)
    (hlen : (L (unitField 0 γ (shift2 (cellAnchor t ω) (env2 ω)))).IsLength)
    (hint : ∀ V, IsMarkDomain V → (L (unitField 0 γ (shift2 (cellAnchor t ω) (env2 ω)))).internal V =
      unitData hL hD γ (unitField 0 γ (shift2 (cellAnchor t ω) (env2 ω))) V) :
    critMark hL hD γ t ω = envMark L 0 γ ξ t ω := by
  rw [envMark, markOf_eq_markInt (ContMetric.isLength_smul (Real.exp_pos _) hlen), markInt, critMark]
  refine markRaw_congr fun V hV => ?_
  funext u v
  rw [ContMetric.internal_smul, hint V hV]

/-- **Identification under `P₀`**: `envLaw₀ d 0 (residualLaw d)`-a.s., for every `t`, `critMark t = envMark L 0 γ ξ t`. -/
theorem ae_critMark_eq_envMark (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D)
    (γ : ℝ) :
    ∀ᵐ ω ∂(envLaw₀ d 0 (Field.residualLaw d)), ∀ t : ℝ, critMark hL hD γ t ω = envMark L 0 γ ξ t ω := by
  filter_upwards [ae_forall_shift_cell 0 (ae_unit_internal_eq hL hD γ)] with ω hω t
  obtain ⟨hlen, hint⟩ := hω ⌈t - envPhase ω⌉
  exact critMark_eq_envMark_of hL hD γ t ω hlen hint

/-! #### Forward cells under `P_*` -/

omit [NeZero d] in
/-- On `critGood`, `u(t) ≥ 0` for `t ≥ 0`. -/
theorem uClock_nonneg_of_critGood (hξ : 0 < ξ) {ω : envSpace d} (hω : ω ∈ critGood d ξ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ uClock ξ 0 ω t := by
  rw [uClock_of_mem hω.1.1]
  have h0 := jInt_pos_crit hω 0
  have hle : jInt ξ ω 0 ≤ jInt ξ ω t := (strictMono_jInt_crit hω).monotone ht
  exact mul_nonneg (inv_nonneg.2 hξ.le) (Real.log_nonneg ((one_le_div h0).2 hle))

omit [NeZero d] in
/-- On `critGood`, `β(ω)` and `ω` have the same path on `[0, ∞)`. -/
theorem bpPath_of_nonneg (hξ : 0 < ξ) {ω : envSpace d} (hω : ω ∈ critGood d ξ) {t : ℝ} (ht : 0 ≤ t) :
    bpPath ξ ω t = ω.1 t := by
  rw [bpPath_apply, min_eq_right (uClock_nonneg_of_critGood hξ hω ht), mul_zero, sub_zero]

omit [NeZero d] in
theorem ofEnv2_shift2_mem_goodSet {a : ℝ} {ω : envSpace d} (hω : ω ∈ goodSet d a) (s : ℝ) :
    ofEnv2 (shift2 s (env2 ω)) ∈ goodSet d a := by
  have h := envFlow_mem_goodSet hω s
  exact ⟨h.1, h.2⟩

omit [NeZero d] in
/-- For `|x| ≥ 2`, `P(v)(x)` depends only on `v` on `[0, ∞)` (the kernel vanishes at negative times). -/
theorem projP_eq_of_eqOn_Ici {v v' : ℝ → ℝ} (hv : Field.LinGrowth v) (hv' : Field.LinGrowth v') (hvm : Measurable v)
    (hvm' : Measurable v') (h : ∀ r, 0 ≤ r → v r = v' r) {x : Rd d} (hx : 2 ≤ ‖x‖) :
    Field.projP v x = Field.projP v' x := by
  have e1 := Field.projP_sub_eq_integral_Ioi hv hvm (kk_exp_neg_smul_eq_zero hx)
  have e2 := Field.projP_sub_eq_integral_Ioi hv' hvm' (kk_exp_neg_smul_eq_zero hx)
  have h0 := h 0 le_rfl
  have hI : ∫ r in Ioi 0, Field.kdot x r * (v r - v 0) = ∫ r in Ioi 0, Field.kdot x r * (v' r - v' 0) :=
    setIntegral_congr_fun measurableSet_Ioi fun r hr => by rw [h r (le_of_lt hr), h0]
  linarith

/-- On open `U ⊆ {|x| ≥ 2}`, the unit field of `(w, g)` depends only on `g` and on `w` on `[0, ∞)`. -/
theorem restrictTo_unitField_congr (γ : ℝ) {p p' : Env2 d} (hp : ofEnv2 p ∈ goodSet d 0)
    (hp' : ofEnv2 p' ∈ goodSet d 0) (hg : p.2 = p'.2) (h : ∀ r, 0 ≤ r → p.1 r = p'.1 r)
    (U : TopologicalSpace.Opens (Rd d)) (hU : ∀ x ∈ U, 2 ≤ ‖x‖) :
    restrictTo U (unitField 0 γ p) = restrictTo U (unitField 0 γ p') := by
  have hd : 1 ≤ d := Field.one_le_of_neZero
  have h0 : ∀ w : C(ℝ, ℝ), driftAdd (-0) w = w := fun w => by ext t; simp
  have key : ∀ q : Env2 d, ofEnv2 q ∈ goodSet d 0 → ∀ φ : TestOn U,
      Field.envField 0 (ofEnv2 q) (testIncl U φ) =
        (∫ x, testIncl U φ x * Field.projP q.1 x) + q.2 (testIncl U φ) := by
    intro q hq φ
    have hv := Field.linGrowth_of_mem_goodSet hq
    have hvm : Measurable (driftAdd (-0 : ℝ) q.1 : ℝ → ℝ) := (driftAdd (-0) q.1).continuous.measurable
    rw [Field.envField, Field.envRadial, indicator_of_mem hq, add_apply, Field.projPDist_apply hd hv hvm, h0]
    rfl
  ext φ
  rw [restrictTo_apply, restrictTo_apply, unitField, unitField, addFun_apply, addFun_apply, key p hp, key p' hp', hg]
  have hI : (∫ x, testIncl U φ x * Field.projP p.1 x) = ∫ x, testIncl U φ x * Field.projP p'.1 x := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hφx : testIncl U φ x = 0
    · simp [hφx]
    have hxU : x ∈ U := by
      have h1 : x ∈ tsupport (testIncl U φ : Rd d → ℝ) := subset_tsupport _ hφx
      rw [coe_testIncl] at h1
      exact (φ.tsupport_subset h1 : _)
    show testIncl U φ x * Field.projP p.1 x = testIncl U φ x * Field.projP p'.1 x
    have hl : Field.LinGrowth p.1 := Field.linGrowth_fst_of_mem_goodSet hp
    have hl' : Field.LinGrowth p'.1 := Field.linGrowth_fst_of_mem_goodSet hp'
    rw [projP_eq_of_eqOn_Ici hl hl' p.1.continuous.measurable p'.1.continuous.measurable h (hU x hxU)]
  rw [hI]

/-- **Pathwise forward identity**: for `ω ∈ critGood` with `β(ω) ∈ Ω_good` and `t ≥ 0`, the repaired marks of `ω`
and of `β(ω)` agree (the mark at a forward time reads only the forward path, where `β` is the identity). -/
theorem critMark_brownianPart_of (hξ : 0 < ξ) (hL : Covariant.IsCovariantVersion d ξ Q D L)
    (hD : IsStrongExpMetric d ξ Q D) (γ : ℝ) {ω : envSpace d} (hω : ω ∈ critGood d ξ)
    (hβ : brownianPart ξ ω ∈ goodSet d 0) {t : ℝ} (ht : 0 ≤ t) :
    critMark hL hD γ t (brownianPart ξ ω) = critMark hL hD γ t ω := by
  have hs0 : 0 ≤ cellAnchor t ω := ht.trans (le_cellAnchor t ω)
  have hc : cellAnchor t (brownianPart ξ ω) = cellAnchor t ω := by rw [brownianPart_eq]; rfl
  have hb : ∀ r, 0 ≤ r → (brownianPart ξ ω).1 r = ω.1 r := fun r hr => by
    rw [brownianPart_fst]; exact bpPath_of_nonneg hξ hω hr
  unfold critMark
  rw [hc, hb _ hs0, hb _ ht]
  refine markRaw_congr fun V hV => ?_
  funext u v
  congr 1
  have hVo : IsOpen V := IsMarkDomain.isOpen hV
  refine congrFun (congrFun (unitData_congr hL hD γ hVo ?_) u) v
  refine restrictTo_unitField_congr γ (ofEnv2_shift2_mem_goodSet hβ _) (ofEnv2_shift2_mem_goodSet hω.1.1 _) ?_ ?_ _ ?_
  · rw [brownianPart_eq]; rfl
  · intro r hr
    show (brownianPart ξ ω).1 (cellAnchor t ω + r) - (brownianPart ξ ω).1 (cellAnchor t ω) =
      ω.1 (cellAnchor t ω + r) - ω.1 (cellAnchor t ω)
    rw [hb _ (by linarith), hb _ hs0]
  · intro x hx
    exact two_le_norm_of_mem_markAnn (isMarkDomain_subset_markAnn hV hx)

/-- **Forward identification under `P_*`** (`μG = residualLaw d`): `critLaw`-a.s., for every `t ≥ 0`,
`critMark t ω = envMark L 0 γ ξ t (β ω)`. -/
theorem ae_critMark_eq_envMark_brownianPart (hξ : 0 < ξ) (hL : Covariant.IsCovariantVersion d ξ Q D L)
    (hD : IsStrongExpMetric d ξ Q D) (γ : ℝ) :
    ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∀ t : ℝ, 0 ≤ t →
      critMark hL hD γ t ω = envMark L 0 γ ξ t (brownianPart ξ ω) := by
  filter_upwards [(ae_critGood_critLaw hξ).2,
    ae_brownianPart_of_ae hξ (Radial.ae_goodSet (d := d) 0 (Field.residualLaw d)),
    ae_brownianPart_of_ae hξ (ae_critMark_eq_envMark hL hD γ)] with ω hω hβ hE t ht
  rw [← critMark_brownianPart_of hξ hL hD γ hω hβ ht, hE t]

omit [NeZero d] in
/-- `Ξ_T(w)` reads only `w` on `[T, ∞)`. -/
theorem radialXi_congr {w w' : C(ℝ, ℝ)} {T : ℝ} (h : ∀ s, T ≤ s → w s = w' s) :
    radialXi w T = radialXi w' T := by
  unfold radialXi
  refine tsum_congr fun l => ?_
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  rw [oscR_congr fun s hs => h s (by linarith [hs.1])]

/-- **(4.5), window form at `a = 0` under `P_*`** (the form consumed by R8b, `T₀ = 0`, `c₃ = |ξ| C₃`):
`critLaw`-a.s., for every `T ≥ 0` and `t ∈ [T, T + 1]`, `M(t) ≤ exp(|ξ| C₃ Ξ_T(W)) · M^⊥(G(e^s ·))` with
`s = cellAnchor t ω`. -/
theorem ae_critMark_le_window (hξ : 0 < ξ) (hL : Covariant.IsCovariantVersion d ξ Q D L)
    (hD : IsStrongExpMetric d ξ Q D) (γ : ℝ) :
    ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∀ T : ℝ, 0 ≤ T → ∀ t ∈ Icc T (T + 1),
      critMark hL hD γ t ω ≤ ENNReal.ofReal (Real.exp (|ξ| * markWindowConst d * radialXi ω.1 T)) *
        resMark hL hD 0 γ (distDilate (cellAnchor t ω) ω.2.1) := by
  filter_upwards [ae_critMark_eq_envMark_brownianPart hξ hL hD γ, (ae_critGood_critLaw hξ).2,
    ae_brownianPart_of_ae hξ (ae_envMark_le_window hL hD 0 γ)] with ω hE hω hW T hT t ht
  have hc : cellAnchor t (brownianPart ξ ω) = cellAnchor t ω := by rw [brownianPart_eq]; rfl
  have hX : radialXi (brownianPart ξ ω).1 T = radialXi ω.1 T :=
    radialXi_congr fun s hs => by rw [brownianPart_fst]; exact bpPath_of_nonneg hξ hω (hT.trans hs)
  have h := hW T t ht
  rw [hc, hX, brownianPart_snd] at h
  rw [hE t (hT.trans ht.1)]
  exact h

end CritMark

/-! ### The residual mark `M_S^⊥`, the unit-cell bound (4.5) and the node theorems -/

section Nodes

open Marks
open GMCTilings (pathShift)

variable [NeZero d] {ξ Q : ℝ} {D L : DistRd d → ContMetric d}

/-- **The residual mark at `S`** `M_S^⊥` (`cd.def.residual-mark`): the residual marks `resMark` (the mark of
`G(e^{s} ·) − Q log|·|` on the mark domains, through the locality functionals of `L`) at the two anchors
`s ∈ {cellAnchor S ω, cellAnchor S ω + 1}` of the unit cell `[S, S + 1]`, maximized. -/
def resMarkCrit (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D) (γ S : ℝ)
    (ω : envSpace d) : ℝ≥0∞ :=
  max (resMark hL hD 0 γ (distDilate (cellAnchor S ω) ω.2.1))
    (resMark hL hD 0 γ (distDilate (cellAnchor S ω + 1) ω.2.1))

theorem resMark_le_resMarkCrit (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D)
    (γ : ℝ) (ω : envSpace d) {S t : ℝ} (ht : t ∈ Icc S (S + 1)) :
    resMark hL hD 0 γ (distDilate (cellAnchor t ω) ω.2.1) ≤ resMarkCrit hL hD γ S ω := by
  rcases cellAnchor_eq_or ω ht with h | h <;> rw [h]
  exacts [le_max_left _ _, le_max_right _ _]

/-- The renormalized metric data of the mark at `t` (`critMark t ω = markRaw (critData t ω)`). -/
def critData (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D) (γ t : ℝ)
    (ω : envSpace d) : Set (Rd d) → Rd d → Rd d → ℝ≥0∞ :=
  fun V u v => ENNReal.ofReal (Real.exp (ξ * (ω.1 (cellAnchor t ω) - ω.1 t))) *
    unitData hL hD γ (unitField 0 γ (shift2 (cellAnchor t ω) (env2 ω))) V u v

omit [NeZero d] in
/-- The unit mark dominates `1` and each cost of its fixed finite collection. -/
theorem markRaw_dominates (I : Set (Rd d) → Rd d → Rd d → ℝ≥0∞) :
    1 ≤ markRaw I ∧ (sphInf (I (annA d)) 0 (shellR (-1)) (shellR 0))⁻¹ ≤ markRaw I ∧
    2 * sphInf (I (annB2 d)) 0 (shellR 2) (shellR 4) + 2 * aroundRaw (I (annC2 d)) 0 (shellR 2) (shellR 3) ≤
      markRaw I ∧
    2 * sphInf (I (annB1 d)) 0 (shellR 0) (shellR 2) + 2 * aroundRaw (I (annC1 d)) 0 (shellR 1) (shellR 2) ≤
      markRaw I ∧
    ∀ f ∈ coverF d, (sphInf (I (annE f)) (markA • f) (markA / 4) (markA / 2))⁻¹ ≤ markRaw I := by
  unfold markRaw
  refine ⟨le_max_left _ _, le_max_of_le_right (le_max_left _ _),
    le_max_of_le_right (le_max_of_le_right (le_max_left _ _)),
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))), fun f hf => ?_⟩
  exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
    (le_iSup (fun f : coverF d => (sphInf (I (annE f.1)) (markA • f.1) (markA / 4) (markA / 2))⁻¹) ⟨f, hf⟩))))

omit [NeZero d] in
/-- On `A`, the radial correction of the shifted path is `R_s`. -/
theorem radialCorr_pathShift {w : C(ℝ, ℝ)} (hw : Field.LinGrowth w) (s : ℝ) {x : Rd d} (hx : x ∈ markAnn d) :
    radialCorr (d := d) (pathShift s w) x = envRadComp w s x := by
  have hl : Field.LinGrowth (pathShift s w) := hw.comp_add s
  rw [radialCorr_apply hl, chiCut_of_ge hx.1, one_mul]
  rfl

/-- **Weyl at scale `1` with a radial bound** (`μ₂`-a.s.): if `|χ P(w)| ≤ c` on `A`, then
`𝔐(p) ≤ e^{|ξ| c} M^⊥(g)`. -/
theorem ae_unitMark_le_of_bound (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D)
    (γ : ℝ) :
    ∀ᵐ p ∂(envLaw2 d 0), ∀ c : ℝ, 0 ≤ c → (∀ x ∈ markAnn d, |radialCorr (d := d) p.1 x| ≤ c) →
      unitMark L 0 γ p ≤ ENNReal.ofReal (Real.exp (|ξ| * c)) * resMark hL hD 0 γ p.2 := by
  have hf : Measurable fun p : Env2 d => (radialCorr p.1 : C(Rd d, ℝ)) := measurable_radialCorr.comp measurable_fst
  filter_upwards [hL.ae_weylScale hD (envLaw2 d 0) (isLGFPlusCont_resField 0 γ) hf,
    hL.ae_isLength hD (envLaw2 d 0) (isLGFPlusCont_resField 0 γ),
    hL.ae_isLength hD (envLaw2 d 0) (isLGFPlusCont_unitField 0 γ), ae_resMarkEnv_eq hL hD 0 γ]
    with p hw hl1 hl2 hres c hc0 hR
  rw [← hres]
  set c' : ℝ := |ξ| * c with hc'
  have hc'0 : 0 ≤ c' := mul_nonneg (abs_nonneg _) hc0
  have hD' : ∀ x y, ENNReal.ofReal ((L (unitField 0 γ p)).1 (x, y)) =
      weylScale ξ (radialCorr p.1) (L (resField 0 γ p)) x y := by
    intro x y; rw [hw x y, unitField_eq_addFun]
  have hbound : ∀ V, IsMarkDomain V → ∀ x ∈ V, |ξ * radialCorr (d := d) p.1 x| ≤ c' := by
    intro V hV x hx
    rw [abs_mul, hc']
    exact mul_le_mul_of_nonneg_left (hR x (hV.norm_bounds hx)) (abs_nonneg _)
  rw [unitMark, resMarkEnv, markOf_eq_markInt hl2, markOf_eq_markInt hl1, markInt, markInt]
  have hc1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp c') := ENNReal.one_le_ofReal.2 (Real.one_le_exp hc'0)
  refine markRaw_le_mul_dom hc1 ENNReal.ofReal_ne_top (fun V hV u v => ?_) (fun V hV u v => ?_)
  · exact (internal_mem_Icc_of_le (L (unitField 0 γ p)) hD' hV.isOpen
      (fun x hx => (abs_le.1 (hbound V hV x hx)).1) (fun x hx => (abs_le.1 (hbound V hV x hx)).2) u v).2
  · have h := (internal_mem_Icc_of_le (L (unitField 0 γ p)) hD' hV.isOpen
      (fun x hx => (abs_le.1 (hbound V hV x hx)).1) (fun x hx => (abs_le.1 (hbound V hV x hx)).2) u v).1
    calc (L (resField 0 γ p)).internal V u v
        = ENNReal.ofReal (Real.exp c') * (ENNReal.ofReal (Real.exp (-c')) * (L (resField 0 γ p)).internal V u v) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
            Real.exp_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (Real.exp c') * (L (unitField 0 γ p)).internal V u v := mul_le_mul_right h _

omit [NeZero d] in
/-- On `A`, `R_s` of `β(ω)` and of `ω` agree for `s ≥ 0` (`ω ∈ critGood`). -/
theorem envRadComp_brownianPart (hξ : 0 < ξ) {ω : envSpace d} (hω : ω ∈ critGood d ξ)
    (hβ : brownianPart ξ ω ∈ goodSet d 0) {s : ℝ} (hs : 0 ≤ s) {x : Rd d} (hx : x ∈ markAnn d) :
    envRadComp (brownianPart ξ ω).1 s x = envRadComp ω.1 s x := by
  have hwl : Field.LinGrowth ω.1 := Field.linGrowth_fst_of_mem_goodSet hω.1.1
  have hwl' : Field.LinGrowth (brownianPart ξ ω).1 := Field.linGrowth_fst_of_mem_goodSet hβ
  have hb : ∀ r, 0 ≤ r → (brownianPart ξ ω).1 r = ω.1 r := fun r hr => by
    rw [brownianPart_fst]; exact bpPath_of_nonneg hξ hω hr
  unfold envRadComp
  refine projP_eq_of_eqOn_Ici (hwl'.comp_add s) (hwl.comp_add s) ?_ ?_ (fun r hr => ?_)
    (two_le_norm_of_mem_markAnn hx)
  · exact ((brownianPart ξ ω).1.continuous.comp (continuous_const.add continuous_id)).measurable.sub measurable_const
  · exact (ω.1.continuous.comp (continuous_const.add continuous_id)).measurable.sub measurable_const
  · show (brownianPart ξ ω).1 (s + r) - (brownianPart ξ ω).1 s = ω.1 (s + r) - ω.1 s
    rw [hb _ (by linarith), hb _ hs]

/-- **Node `cd.s4.residual-mark#eq4.5`** (contract `cd.s4.residual-mark#eq4.5@crit-1`; CD l. 577-583, (4.5)):
`P_*`-a.s., for every forward cell start `S ≥ 0` (in particular every forward radial stopping time) and every bound
`c ≥ 0` of the smooth radial components on the anchor window (`|R_{S+v}(x)| ≤ c` for `v ∈ [0, 2]`, `x ∈ A`):
`M(S + v) ≤ exp(|ξ| c + |ξ| osc_{[S, S+2]} W) · M_S^⊥` for all `v ∈ [0, 1]`. The window `[S, S + 2]` is where the
anchors `cellAnchor (S + v) ∈ [S + v, S + v + 1)` of the unit cell lie (see the report). -/
theorem cd_s4_residual_mark_eq4_5 (hξ : 0 < ξ) (hL : Covariant.IsCovariantVersion d ξ Q D L)
    (hD : IsStrongExpMetric d ξ Q D) (γ : ℝ) :
    ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∀ S : ℝ, 0 ≤ S → ∀ c : ℝ, 0 ≤ c →
      (∀ v ∈ Icc (0 : ℝ) 2, ∀ x ∈ markAnn d, |envRadComp ω.1 (S + v) x| ≤ c) →
      ∀ v ∈ Icc (0 : ℝ) 1, critMark hL hD γ (S + v) ω ≤
        ENNReal.ofReal (Real.exp (|ξ| * c + |ξ| * oscR ω.1 S (S + 2))) * resMarkCrit hL hD γ S ω := by
  have hcell := ae_forall_shift_cell (d := d) 0 (P := fun p => (L (unitField 0 γ p)).IsLength ∧
      ∀ c : ℝ, 0 ≤ c → (∀ x ∈ markAnn d, |radialCorr (d := d) p.1 x| ≤ c) →
        unitMark L 0 γ p ≤ ENNReal.ofReal (Real.exp (|ξ| * c)) * resMark hL hD 0 γ p.2)
    (by filter_upwards [hL.ae_isLength hD (envLaw2 d 0) (isLGFPlusCont_unitField 0 γ),
      ae_unitMark_le_of_bound hL hD γ] with p h1 h2 using ⟨h1, h2⟩)
  filter_upwards [ae_critMark_eq_envMark_brownianPart hξ hL hD γ, (ae_critGood_critLaw hξ).2,
    ae_brownianPart_of_ae hξ (Radial.ae_goodSet (d := d) 0 (Field.residualLaw d)),
    ae_brownianPart_of_ae hξ hcell] with ω hE hω hβ hC S hS c hc hR v hv
  have ht0 : 0 ≤ S + v := by linarith [hv.1]
  have htS : S + v ∈ Icc S (S + 1) := ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hca : cellAnchor (S + v) (brownianPart ξ ω) = cellAnchor (S + v) ω := by rw [brownianPart_eq]; rfl
  have hsI : cellAnchor (S + v) ω ∈ Icc S (S + 2) := cellAnchor_mem_Icc ω htS
  have hs0 : 0 ≤ cellAnchor (S + v) ω := hS.trans hsI.1
  have hb : ∀ r, 0 ≤ r → (brownianPart ξ ω).1 r = ω.1 r := fun r hr => by
    rw [brownianPart_fst]; exact bpPath_of_nonneg hξ hω hr
  obtain ⟨hlen, hub⟩ := hC ⌈S + v - envPhase (brownianPart ξ ω)⌉
  have hk : ((⌈S + v - envPhase (brownianPart ξ ω)⌉ : ℤ) : ℝ) + envPhase (brownianPart ξ ω) =
      cellAnchor (S + v) ω := hca
  rw [hk] at hlen hub
  have hbound : ∀ x ∈ markAnn d,
      |radialCorr (d := d) (shift2 (cellAnchor (S + v) ω) (env2 (brownianPart ξ ω))).1 x| ≤ c := by
    intro x hx
    have e1 : radialCorr (d := d) (shift2 (cellAnchor (S + v) ω) (env2 (brownianPart ξ ω))).1 x =
        envRadComp (brownianPart ξ ω).1 (cellAnchor (S + v) ω) x :=
      radialCorr_pathShift (Field.linGrowth_fst_of_mem_goodSet hβ) _ hx
    have hv' : cellAnchor (S + v) ω - S ∈ Icc (0 : ℝ) 2 := ⟨by linarith [hsI.1], by linarith [hsI.2]⟩
    have h := hR _ hv' x hx
    rw [show S + (cellAnchor (S + v) ω - S) = cellAnchor (S + v) ω by ring] at h
    rw [e1, envRadComp_brownianPart hξ hω hβ hs0 hx]
    exact h
  have h1 := envMark_le_unitMark 0 γ ξ (S + v) (brownianPart ξ ω) (by rw [hca]; exact hlen)
  rw [hca] at h1
  have h2 := hub c hc hbound
  have h3 : (shift2 (cellAnchor (S + v) ω) (env2 (brownianPart ξ ω))).2 = distDilate (cellAnchor (S + v) ω) ω.2.1 := by
    rw [brownianPart_eq]; rfl
  rw [h3] at h2
  have h4 : |(brownianPart ξ ω).1 (S + v) - (brownianPart ξ ω).1 (cellAnchor (S + v) ω)| ≤ oscR ω.1 S (S + 2) := by
    rw [hb _ ht0, hb _ hs0]
    exact abs_sub_le_oscR ω.1 ⟨htS.1, by linarith [htS.2]⟩ hsI
  have h5 := resMark_le_resMarkCrit hL hD γ ω htS
  rw [hE (S + v) ht0]
  calc envMark L 0 γ ξ (S + v) (brownianPart ξ ω)
      ≤ ENNReal.ofReal (Real.exp (|ξ| * |(brownianPart ξ ω).1 (S + v) -
          (brownianPart ξ ω).1 (cellAnchor (S + v) ω)|)) *
        unitMark L 0 γ (shift2 (cellAnchor (S + v) ω) (env2 (brownianPart ξ ω))) := h1
    _ ≤ ENNReal.ofReal (Real.exp (|ξ| * oscR ω.1 S (S + 2))) *
        (ENNReal.ofReal (Real.exp (|ξ| * c)) * resMarkCrit hL hD γ S ω) := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_left h4 (abs_nonneg _)))) ?_
        exact h2.trans (mul_le_mul_right h5 _)
    _ = ENNReal.ofReal (Real.exp (|ξ| * c + |ξ| * oscR ω.1 S (S + 2))) * resMarkCrit hL hD γ S ω := by
        rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]; ring

/-- **Node `cd.def.residual-mark`** (contract `cd.def.residual-mark@crit-1`; CD l. 577-579): `M_S^⊥ = resMarkCrit S`
is `≥ 1`; it dominates the residual marks of all anchors of the unit cell `[S, S + 1]` (the fixed-width suprema); it
depends on `ω` only through `(G, Θ)` (the phase fixes the anchors); each residual mark depends only on
`G(e^s ·) − Q log|·|` restricted to the mark domains, all inside the fixed annulus `A`; it is measurable; and it is
the mark of the residual-normalized unit field (radial projection removed), `μ₂`-a.s. -/
theorem cd_def_residual_mark (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D)
    (γ : ℝ) :
    (∀ (S : ℝ) (ω : envSpace d), 1 ≤ resMarkCrit hL hD γ S ω) ∧
    (∀ (S : ℝ) (ω : envSpace d), ∀ t ∈ Icc S (S + 1),
      resMark hL hD 0 γ (distDilate (cellAnchor t ω) ω.2.1) ≤ resMarkCrit hL hD γ S ω) ∧
    (∀ (S : ℝ) (ω ω' : envSpace d), ω.2 = ω'.2 → resMarkCrit hL hD γ S ω = resMarkCrit hL hD γ S ω') ∧
    (∀ g g' : DistRd d, (∀ (V : Set (Rd d)) (hV : IsOpen V), IsMarkDomain V →
        restrictTo ⟨V, hV⟩ (addFun g (psiQ d (0 + γ))) = restrictTo ⟨V, hV⟩ (addFun g' (psiQ d (0 + γ)))) →
        resMark hL hD 0 γ g = resMark hL hD 0 γ g') ∧
    (∀ V, IsMarkDomain V → V ⊆ markAnn d) ∧
    Measurable (resMark hL hD 0 γ) ∧
    (∀ᵐ p ∂(envLaw2 d 0), resMarkEnv L 0 γ p = resMark hL hD 0 γ p.2) := by
  refine ⟨fun S ω => le_max_of_le_left (one_le_markRaw _), fun S ω t ht => resMark_le_resMarkCrit hL hD γ ω ht,
    fun S ω ω' h => ?_, fun g g' h => ?_, fun V hV => isMarkDomain_subset_markAnn hV, measurable_resMark hL hD 0 γ,
    ae_resMarkEnv_eq hL hD 0 γ⟩
  · have hc : ∀ t, cellAnchor t ω = cellAnchor t ω' := fun t => by
      unfold cellAnchor envPhase; rw [h]
    rw [resMarkCrit, resMarkCrit, hc, h]
  · refine markRaw_congr fun V hV => ?_
    have hVo : IsOpen V := IsMarkDomain.isOpen hV
    rw [resData, resData, dite_eq_left hVo, dite_eq_left hVo, h V hVo hV]

/-- **Node `cd.s4.residual-mark#residual-moments`** (contract `cd.s4.residual-mark#residual-moments@crit-1`;
CD l. 577-580): for every `q > 0` there is `C_q < ∞` with `E_*[(M_S^⊥)^q] ≤ C_q` for every random time `S` that is a
measurable function of the radial path and the phase (in particular every stopping time of the forward radial
filtration); `C_q` does not depend on `S`. -/
theorem cd_s4_residual_mark_residual_moments (hd : 2 ≤ d) (hξ : 0 < ξ) (hQ : 0 ≤ Q)
    (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D) (γ : ℝ) (q : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ S : C(ℝ, ℝ) × UnitAddCircle → ℝ, Measurable S →
      ∫⁻ ω, resMarkCrit hL hD γ (S (ω.1, ω.2.2)) ω ^ q ∂(critLaw d ξ (Field.residualLaw d)) ≤ C := by
  have := Stationary.isProbabilityMeasure_pathLaw hξ
  have hq1 : 1 ≤ max q 1 := le_max_right _ _
  have hqq : q ≤ max q 1 := le_max_left _ _
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ≥0∞, K = ∫⁻ g, resMark hL hD 0 γ g ^ max q 1 ∂(Field.residualLaw d) := ⟨_, rfl⟩
  have hK : K < ⊤ := hKdef ▸ lintegral_resMark_rpow_lt_top hd hξ hQ hL hD le_rfl γ hq1
  refine ⟨K + K, (ENNReal.add_lt_top.2 ⟨hK, hK⟩).ne, fun S hS => ?_⟩
  have hdil := Radial.measurable_distDilate_uncurry (d := d)
  have hR := measurable_resMark hL hD 0 γ
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ → DistRd d → ℝ≥0∞, F = fun b g =>
      resMark hL hD 0 γ (distDilate b g) ^ max q 1 + resMark hL hD 0 γ (distDilate (b + 1) g) ^ max q 1 :=
    ⟨_, rfl⟩
  have hFm : Measurable fun z : ℝ × DistRd d => F z.1 z.2 := by
    rw [hFdef]
    refine Measurable.add ((hR.comp hdil).pow_const _) ((hR.comp ?_).pow_const _)
    exact hdil.comp ((measurable_fst.add measurable_const).prodMk measurable_snd)
  have hF : ∀ b, ∫⁻ g, F b g ∂(Field.residualLaw d) = K + K := by
    intro b
    have h1 : ∀ c : ℝ, ∫⁻ g, resMark hL hD 0 γ (distDilate c g) ^ max q 1 ∂(Field.residualLaw d) = K := by
      intro c
      rw [hKdef, ← lintegral_map (hR.pow_const _) (measurable_distDilate c),
        Field.isDilationInvariant_residualLaw c]
    rw [hFdef]
    show ∫⁻ g, (resMark hL hD 0 γ (distDilate b g) ^ max q 1 + resMark hL hD 0 γ (distDilate (b + 1) g) ^ max q 1)
      ∂(Field.residualLaw d) = K + K
    rw [lintegral_add_left (f := fun g => resMark hL hD 0 γ (distDilate b g) ^ max q 1)
      ((hR.comp (measurable_distDilate b)).pow_const _), h1, h1]
  obtain ⟨τ, hτdef⟩ : ∃ τ : C(ℝ, ℝ) × UnitAddCircle → ℝ,
      τ = fun p => (⌈S p - circPhase p.2⌉ : ℝ) + circPhase p.2 := ⟨_, rfl⟩
  have hτm : Measurable τ := by
    have h1 : Measurable fun p : C(ℝ, ℝ) × UnitAddCircle => S p - circPhase p.2 :=
      hS.sub (measurable_circPhase.comp measurable_snd)
    rw [hτdef]
    exact ((measurable_of_countable (fun n : ℤ => (n : ℝ))).comp (Int.measurable_ceil.comp h1)).add
      (measurable_circPhase.comp measurable_snd)
  have hpt : ∀ ω : envSpace d, resMarkCrit hL hD γ (S (ω.1, ω.2.2)) ω ^ q ≤ F (τ (ω.1, ω.2.2)) ω.2.1 := by
    intro ω
    have e : cellAnchor (S (ω.1, ω.2.2)) ω = τ (ω.1, ω.2.2) := by rw [hτdef]; rfl
    rw [resMarkCrit, e, hFdef]
    have h1 : 1 ≤ max (resMark hL hD 0 γ (distDilate (τ (ω.1, ω.2.2)) ω.2.1))
        (resMark hL hD 0 γ (distDilate (τ (ω.1, ω.2.2) + 1) ω.2.1)) := le_max_of_le_left (one_le_markRaw _)
    refine (ENNReal.rpow_le_rpow_of_exponent_le h1 hqq).trans ?_
    rcases le_total (resMark hL hD 0 γ (distDilate (τ (ω.1, ω.2.2)) ω.2.1))
      (resMark hL hD 0 γ (distDilate (τ (ω.1, ω.2.2) + 1) ω.2.1)) with h | h
    · rw [max_eq_right h]; exact le_add_self
    · rw [max_eq_left h]; exact le_self_add
  have hGm : Measurable fun ω : envSpace d => F (τ (ω.1, ω.2.2)) ω.2.1 :=
    hFm.comp ((hτm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).prodMk
      (measurable_fst.comp measurable_snd))
  have hP : critLaw d ξ (Field.residualLaw d) = (Stationary.pathLaw ξ).prod ((Field.residualLaw d).prod circleLaw) :=
    Stationary.critLaw_eq_prod hξ _
  have hI : ∀ w : C(ℝ, ℝ), ∫⁻ y, F (τ (w, y.2)) y.1 ∂((Field.residualLaw d).prod circleLaw) = K + K := by
    intro w
    rw [lintegral_prod_symm (fun y : DistRd d × UnitAddCircle => F (τ (w, y.2)) y.1)
      (hFm.comp ((hτm.comp ((measurable_const (a := w)).prodMk measurable_snd)).prodMk
        measurable_fst)).aemeasurable]
    simp only [hF, lintegral_const, measure_univ, mul_one]
  calc ∫⁻ ω, resMarkCrit hL hD γ (S (ω.1, ω.2.2)) ω ^ q ∂(critLaw d ξ (Field.residualLaw d))
      ≤ ∫⁻ ω, F (τ (ω.1, ω.2.2)) ω.2.1 ∂(critLaw d ξ (Field.residualLaw d)) := lintegral_mono hpt
    _ = ∫⁻ w, ∫⁻ y, F (τ (w, y.2)) y.1 ∂((Field.residualLaw d).prod circleLaw) ∂(Stationary.pathLaw ξ) := by
        rw [hP]; exact lintegral_prod _ hGm.aemeasurable
    _ = K + K := by simp only [hI, lintegral_const, measure_univ, mul_one]

/-- **Node `cd.def.local-mark`** (contract `cd.def.local-mark@crit-1`; CD l. 526-530): the local mark
`M(t) = critMark t` is `≥ 1` and dominates the fixed finite collection of normalized costs of the field at the anchor
(inverse crossing cost on `annA`, path and around costs on `annB1, annC1, annB2, annC2`, inverse lower-mark costs on
the `annE f`), normalized by the current radial value (`critData`); every supporting domain lies in the fixed
enlarged annulus `A` and the data on a domain depend only on the field there (locality); `(t, ω) ↦ M(t)` is
measurable; and `M` is CDL's `envMark` `P₀`-a.s. for all `t` and, on forward times, at `β(ω)` `P_*`-a.s. -/
theorem cd_def_local_mark (hξ : 0 < ξ) (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D)
    (γ : ℝ) :
    (∀ (t : ℝ) (ω : envSpace d), critMark hL hD γ t ω = markRaw (critData hL hD γ t ω) ∧
      1 ≤ critMark hL hD γ t ω ∧
      (sphInf (critData hL hD γ t ω (annA d)) 0 (shellR (-1)) (shellR 0))⁻¹ ≤ critMark hL hD γ t ω ∧
      2 * sphInf (critData hL hD γ t ω (annB2 d)) 0 (shellR 2) (shellR 4) +
        2 * aroundRaw (critData hL hD γ t ω (annC2 d)) 0 (shellR 2) (shellR 3) ≤ critMark hL hD γ t ω ∧
      2 * sphInf (critData hL hD γ t ω (annB1 d)) 0 (shellR 0) (shellR 2) +
        2 * aroundRaw (critData hL hD γ t ω (annC1 d)) 0 (shellR 1) (shellR 2) ≤ critMark hL hD γ t ω ∧
      ∀ f ∈ coverF d, (sphInf (critData hL hD γ t ω (annE f)) (markA • f) (markA / 4) (markA / 2))⁻¹ ≤
        critMark hL hD γ t ω) ∧
    (∀ (t : ℝ) (ω : envSpace d) (V : Set (Rd d)) (u v : Rd d), critData hL hD γ t ω V u v =
      ENNReal.ofReal (Real.exp (ξ * (ω.1 (cellAnchor t ω) - ω.1 t))) *
        unitData hL hD γ (unitField 0 γ (shift2 (cellAnchor t ω) (env2 ω))) V u v) ∧
    (∀ V, IsMarkDomain V → V ⊆ markAnn d) ∧
    (∀ (φ φ' : DistRd d) (V : Set (Rd d)) (hV : IsOpen V), restrictTo ⟨V, hV⟩ φ = restrictTo ⟨V, hV⟩ φ' →
      unitData hL hD γ φ V = unitData hL hD γ φ' V) ∧
    Measurable (fun q : ℝ × envSpace d => critMark hL hD γ q.1 q.2) ∧
    (∀ᵐ ω ∂(envLaw₀ d 0 (Field.residualLaw d)), ∀ t, critMark hL hD γ t ω = envMark L 0 γ ξ t ω) ∧
    (∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∀ t, 0 ≤ t →
      critMark hL hD γ t ω = envMark L 0 γ ξ t (brownianPart ξ ω)) := by
  refine ⟨fun t ω => ?_, fun _ _ _ _ _ => rfl, fun V hV => isMarkDomain_subset_markAnn hV,
    fun φ φ' V hV h => unitData_congr hL hD γ hV h, measurable_critMark hL hD γ, ae_critMark_eq_envMark hL hD γ,
    ae_critMark_eq_envMark_brownianPart hξ hL hD γ⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := markRaw_dominates (critData hL hD γ t ω)
  exact ⟨rfl, h1, h2, h3, h4, h5⟩

omit [NeZero d] in
/-- **Node `cd.def.4.3`** (contract `cd.def.4.3@crit-1`; CD l. 529-533): `P_*`-a.s., for every physical time `t` and
`x ∈ A`, `R_t(x) = ∫_0^∞ k̇(x, v)(W_{t+v} − W_t) dv`, which is (4.3) `∫_0^∞ [1 − k(e^{−v}x)] dW_{t+v}` after the
pathwise integration by parts justified by the kernel facts: `∂_v[1 − k(e^{−v}x)] = −k̇(x, v)`, `1 − k(x) = 1` on `A`
(the boundary term at `v = 0`), and `supp k ⊆ B(0, 2)` with `2 ≤ ρ/20` = the inner radius of `A`. -/
theorem cd_def_4_3 {μG : Measure (DistRd d)} (hξ : 0 < ξ) [IsProbabilityMeasure μG] :
    (∀ᵐ ω ∂(critLaw d ξ μG), ∀ t : ℝ, ∀ x ∈ markAnn d,
      envRadComp ω.1 t x = ∫ r in Ioi 0, Field.kdot x r * (ω.1 (t + r) - ω.1 t)) ∧
    (∀ (x : Rd d) (r : ℝ), HasDerivAt (fun v => 1 - Field.kk d (Real.exp (-v) • x)) (-Field.kdot x r) r) ∧
    (∀ x ∈ markAnn d, 1 - Field.kk d (Real.exp (-0) • x) = 1) ∧
    tsupport (Field.kk d) ⊆ closedBall 0 2 ∧ (2 : ℝ) ≤ 2 * cutR := by
  refine ⟨?_, fun x r => (Field.hasDerivAt_kk_exp x r).const_sub 1, fun x hx => ?_, Field.tsupport_kk_subset,
    two_le_two_mul_cutR⟩
  · filter_upwards [(ae_critGood_critLaw hξ).2] with ω hω t x hx
    exact radial_eq_integral (Field.linGrowth_fst_of_mem_goodSet hω.1.1) t (two_le_norm_of_mem_markAnn hx)
  · simp [Field.kk_eq_zero (two_le_norm_of_mem_markAnn hx)]

omit [NeZero d] in
theorem restrictTo_addFun_congr {X Y : DistRd d} (f : C(Rd d, ℝ)) (U : TopologicalSpace.Opens (Rd d))
    (h : restrictTo U X = restrictTo U Y) : restrictTo U (addFun X f) = restrictTo U (addFun Y f) := by
  ext φ
  rw [restrictTo_apply, restrictTo_apply, addFun_apply, addFun_apply]
  have h1 := congrArg (fun T => T φ) h
  simp only [restrictTo_apply] at h1
  rw [h1]

omit [NeZero d] in
/-- The kernel `1 − k(e^{−v}x)` and all its spatial derivatives decay like `e^{−v}`, uniformly on `A`. -/
theorem kernel_decay (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ, 0 ≤ v → ∀ x ∈ markAnn d,
    ‖iteratedFDeriv ℝ n (fun y : Rd d => 1 - Field.kk d (Real.exp (-v) • y)) x‖ ≤ C * Real.exp (-v) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport Field.hasCompactSupport_kk
      (Field.contDiff_kk (d := d)) (by simp)
    have hS : 0 ≤ 3 * shellR 4 := by have := shellR_pos 4; linarith
    refine ⟨K * (3 * shellR 4), mul_nonneg K.coe_nonneg hS, fun v hv x hx => ?_⟩
    have h := hK.dist_le_mul (Real.exp (-v) • x) 0
    rw [Field.kk_zero, Real.dist_eq, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] at h
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_sub_comm]
    have hx2 : ‖x‖ ≤ 3 * shellR 4 := hx.2
    have he := (Real.exp_pos (-v)).le
    calc |Field.kk d (Real.exp (-v) • x) - 1| ≤ K * (Real.exp (-v) * ‖x‖) := h
      _ ≤ K * (Real.exp (-v) * (3 * shellR 4)) := by gcongr
      _ = K * (3 * shellR 4) * Real.exp (-v) := by ring
  · have hle : ((n : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)
    obtain ⟨B, hB⟩ := ((Field.contDiff_kk (d := d)).continuous_iteratedFDeriv hle).bounded_above_of_compact_support
      (Field.hasCompactSupport_kk.iteratedFDeriv n)
    refine ⟨max B 0, le_max_right _ _, fun v hv x hx => ?_⟩
    have he0 : 0 < Real.exp (-v) := Real.exp_pos _
    have he1 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    set g : Rd d →L[ℝ] Rd d := Real.exp (-v) • ContinuousLinearMap.id ℝ (Rd d) with hg
    have hfun : (fun y : Rd d => 1 - Field.kk d (Real.exp (-v) • y)) =
        (fun _ : Rd d => (1 : ℝ)) - Field.kk d ∘ g := by
      funext y; simp [hg]
    have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Field.kk d ∘ g) := Field.contDiff_kk.comp g.contDiff
    rw [hfun, iteratedFDeriv_sub_apply contDiffAt_const (hcd.contDiffAt.of_le hle),
      iteratedFDeriv_const_of_ne hn.ne' (1 : ℝ), Pi.zero_apply, zero_sub, norm_neg,
      ContinuousLinearMap.iteratedFDeriv_comp_right g Field.contDiff_kk x hle]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hgn : ‖g‖ ≤ Real.exp (-v) := by
      rw [hg]
      refine (norm_smul_le (Real.exp (-v)) (ContinuousLinearMap.id ℝ (Rd d))).trans ?_
      rw [Real.norm_eq_abs, abs_of_pos he0]
      exact mul_le_of_le_one_right he0.le ContinuousLinearMap.norm_id_le
    have hprod : ∏ _i : Fin n, ‖g‖ ≤ Real.exp (-v) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact (pow_le_pow_left₀ (norm_nonneg _) hgn n).trans (pow_le_of_le_one he0.le he1 hn.ne')
    exact mul_le_mul ((hB _).trans (le_max_left _ _)) hprod (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (le_max_right _ _)

/-- **Node `cd.def.4.3#radial-component`** (contract `cd.def.4.3#radial-component@crit-1`; CD l. 529-536):
`P_*`-a.s. there is no drift term (`h = P(W) + G` at `a = 0`); on `A`, the radial projection of the field normalized
at physical time `t` is `R_t` (`P(W)(e^t x) − W_t = R_t(x)`, and the radial correction of the shifted path is `R_t`),
and the normalized unit field on any open `U ⊆ A` is the residual field `G(e^t ·) − Q log|·|` plus `R_t`. The
negative-time part vanishes (`k(e^{−r}x) = 0` for `r ≤ 0`, `k̇(x, r) = 0` for `r < 0`, `x ∈ A`), and the kernel
`1 − k(e^{−v}x)` and all its spatial derivatives decay exponentially as `v → ∞`, uniformly on `A`. -/
theorem cd_def_4_3_radial_component {μG : Measure (DistRd d)} (hξ : 0 < ξ) [IsProbabilityMeasure μG] (γ : ℝ) :
    (∀ᵐ ω ∂(critLaw d ξ μG),
      Field.envField 0 ω = Field.projPDist ω.1 + ω.2.1 ∧
      (∀ t : ℝ, ∀ x ∈ markAnn d, Field.projP ω.1 (Real.exp t • x) - ω.1 t = envRadComp ω.1 t x) ∧
      (∀ t : ℝ, ∀ x ∈ markAnn d, radialCorr (d := d) (pathShift t ω.1) x = envRadComp ω.1 t x) ∧
      (∀ (t : ℝ) (U : TopologicalSpace.Opens (Rd d)), (∀ x ∈ U, x ∈ markAnn d) →
        restrictTo U (unitField 0 γ (shift2 t (env2 ω))) =
          restrictTo U (addFun (addFun (distDilate t ω.2.1) (psiQ d (0 + γ))) (radialCorr (pathShift t ω.1))))) ∧
    (∀ x ∈ markAnn d, ∀ r ≤ 0, Field.kk d (Real.exp (-r) • x) = 0) ∧
    (∀ x ∈ markAnn d, ∀ r < 0, Field.kdot x r = 0) ∧
    (∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ, 0 ≤ v → ∀ x ∈ markAnn d,
      ‖iteratedFDeriv ℝ n (fun y : Rd d => 1 - Field.kk d (Real.exp (-v) • y)) x‖ ≤ C * Real.exp (-v)) := by
  refine ⟨?_, fun x hx => kk_exp_neg_smul_eq_zero (two_le_norm_of_mem_markAnn hx),
    fun x hx r hr => Field.kdot_eq_zero_of_kk_eq_zero (kk_exp_neg_smul_eq_zero (two_le_norm_of_mem_markAnn hx)) hr,
    kernel_decay⟩
  filter_upwards [(ae_critGood_critLaw hξ).2] with ω hω
  have hg : ω ∈ goodSet d 0 := hω.1.1
  have hw : Field.LinGrowth ω.1 := Field.linGrowth_fst_of_mem_goodSet hg
  have h0 : driftAdd (-0) ω.1 = ω.1 := by ext t; simp
  refine ⟨?_, fun t x hx => ?_, fun t x hx => radialCorr_pathShift hw t hx, fun t U hU => ?_⟩
  · rw [Field.envField, Field.envRadial, indicator_of_mem hg, h0]
  · have hx0 : x ≠ 0 := by
      intro h; have := two_le_norm_of_mem_markAnn hx; rw [h, norm_zero] at this; linarith
    exact radial_eq_shift hw t hx0
  · rw [unitField_eq_addFun]
    exact restrictTo_addFun_congr _ U (restrictTo_resField 0 γ (ofEnv2_shift2_mem_goodSet hg t) U
      fun x hx => (hU x hx).1)

end Nodes

/-! ### Stationarity of the marks (`cd.prop.3.2#mark-stationarity`) -/

section MarkStationarity

open Marks

variable [NeZero d] {ξ Q : ℝ} {D L : DistRd d → ContMetric d}

/-- **Flow covariance**: `M(0)(θ_t ω) = M(t)(ω)` for every `t` and `ω` (twin of CDL `envMark_envFlow`). -/
theorem critMark_envFlow (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D)
    (γ t : ℝ) (ω : envSpace d) : critMark hL hD γ 0 (envFlow t ω) = critMark hL hD γ t ω := by
  have hc := cellAnchor_envFlow t ω
  have hs : (envFlow t ω).1 (cellAnchor 0 (envFlow t ω)) - (envFlow t ω).1 0 = ω.1 (cellAnchor t ω) - ω.1 t := by
    rw [Radial.envFlow_fst_apply, Radial.envFlow_fst_apply, add_zero, hc]; ring
  unfold critMark
  rw [hs, env2_envFlow, ← shift2_add, add_comm (cellAnchor 0 (envFlow t ω)) t, hc]

/-- `M(s)(θ_T ω) = M(T + s)(ω)` for all real `T, s` and every `ω`. -/
theorem critMark_envFlow_add (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D)
    (γ T s : ℝ) (ω : envSpace d) : critMark hL hD γ s (envFlow T ω) = critMark hL hD γ (T + s) ω := by
  rw [← critMark_envFlow hL hD γ s, ← Radial.envFlow_add, ← critMark_envFlow hL hD γ (T + s), add_comm s T]

/-- The mark at physical time `s` of `θ_{u₀} = Ψ_{u₀}` is `M(t(u₀) + s)`, for every `ω` and every real `s`. -/
theorem critMark_uShift (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D)
    (γ u₀ s : ℝ) (ω : envSpace d) :
    critMark hL hD γ s (uShift ξ 0 u₀ ω) = critMark hL hD γ (tClock ξ 0 ω u₀ + s) ω :=
  critMark_envFlow_add hL hD γ _ s ω

/-- `ω ↦ M(t_C(u))(ω)` (measurable clock) is measurable. -/
theorem measurable_critMark_tC (hξ : 0 < ξ) (hL : Covariant.IsCovariantVersion d ξ Q D L)
    (hD : IsStrongExpMetric d ξ Q D) (γ u : ℝ) :
    Measurable fun ω : envSpace d => critMark hL hD γ (Stationary.tC ξ (u, ω)) ω := by
  have h0 : Measurable fun ω : envSpace d => Stationary.tC ξ (u, ω) :=
    (Stationary.measurable_tC hξ).comp (measurable_const.prodMk measurable_id)
  have h1 : Measurable fun ω : envSpace d => (Stationary.tC ξ (u, ω), ω) := h0.prodMk measurable_id
  exact Measurable.comp (g := fun q : ℝ × envSpace d => critMark hL hD γ q.1 q.2)
    (f := fun ω : envSpace d => (Stationary.tC ξ (u, ω), ω)) (measurable_critMark hL hD γ) h1

/-- The measurable version of `((Y_u)_u, (M(t(u)))_u, Θ)`. -/
theorem measurable_markTriple (hξ : 0 < ξ) (hL : Covariant.IsCovariantVersion d ξ Q D L)
    (hD : IsStrongExpMetric d ξ Q D) (γ : ℝ) :
    Measurable fun ω : envSpace d => ((fun u => Stationary.yC ξ (u, ω)),
      (fun u => critMark hL hD γ (Stationary.tC ξ (u, ω)) ω), ω.2.2) := by
  have hY : Measurable fun ω : envSpace d => fun u => Stationary.yC ξ (u, ω) :=
    measurable_pi_iff.2 fun u => (Stationary.measurable_yC hξ).comp (measurable_const.prodMk measurable_id)
  have hM : Measurable fun ω : envSpace d => fun u => critMark hL hD γ (Stationary.tC ξ (u, ω)) ω :=
    measurable_pi_iff.2 fun u => measurable_critMark_tC hξ hL hD γ u
  exact hY.prodMk (hM.prodMk (measurable_snd.comp measurable_snd))

/-- **Node `cd.prop.3.2#mark-stationarity`** (contract `cd.prop.3.2#mark-stationarity@crit-1`; CD l. 586, used at
l. 593 and 628; record text as reviewed by GRAPH-CD-Q2): for every deterministic `u₀`, for every `ω` and all real `s`
at once, `M(t(u₀) + s)` is the mark at physical time `s` of `θ_{u₀} ω = Ψ_{u₀} ω`; hence, `P_*` being
`θ_{u₀}`-invariant, `((Y_{u₀+u})_u, (M(t(u₀+u)))_u, (Θ − t(u₀)) mod 1)` has under `P_*` the law of
`((Y_u)_u, (M(t(u)))_u, Θ)`; in particular neither the law of the two-sided mark process `u ↦ M(t(u₀ + u))` nor the
one-time law of `M(t(u₀))` depends on `u₀`. -/
theorem cd_prop_3_2_mark_stationarity (hξ : 0 < ξ) {μG : Measure (DistRd d)} [IsProbabilityMeasure μG]
    (hG : IsDilationInvariant μG) (hL : Covariant.IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D)
    (γ u₀ : ℝ) :
    (∀ (ω : envSpace d) (s : ℝ),
      critMark hL hD γ (tClock ξ 0 ω u₀ + s) ω = critMark hL hD γ s (uShift ξ 0 u₀ ω)) ∧
    (critLaw d ξ μG).map (fun ω => ((fun u => yProc ξ 0 ω (u₀ + u)),
        (fun u => critMark hL hD γ (tClock ξ 0 ω (u₀ + u)) ω), ω.2.2 - (tClock ξ 0 ω u₀ : UnitAddCircle))) =
      (critLaw d ξ μG).map (fun ω => ((fun u => yProc ξ 0 ω u),
        (fun u => critMark hL hD γ (tClock ξ 0 ω u) ω), ω.2.2)) ∧
    (critLaw d ξ μG).map (fun ω (u : ℝ) => critMark hL hD γ (tClock ξ 0 ω (u₀ + u)) ω) =
      (critLaw d ξ μG).map (fun ω (u : ℝ) => critMark hL hD γ (tClock ξ 0 ω u) ω) ∧
    (critLaw d ξ μG).map (fun ω => critMark hL hD γ (tClock ξ 0 ω u₀) ω) =
      (critLaw d ξ μG).map (fun ω => critMark hL hD γ (tClock ξ 0 ω 0) ω) := by
  have hgood := (ae_critGood_critLaw (μG := μG) hξ).2
  have key : ∀ {β : Type} [MeasurableSpace β] {Φ : envSpace d → β} (F₀ F₁ : envSpace d → β), Measurable Φ →
      (∀ ω ∈ critGood d ξ, F₀ ω = Φ ω) → (∀ ω ∈ critGood d ξ, F₁ ω = Φ (uShift ξ 0 u₀ ω)) →
      (critLaw d ξ μG).map F₁ = (critLaw d ξ μG).map F₀ := by
    intro β _ Φ F₀ F₁ hΦ h0 h1
    rw [Measure.map_congr (show F₁ =ᵐ[critLaw d ξ μG] fun ω => Φ (uShift ξ 0 u₀ ω) from
        hgood.mono fun ω hω => h1 ω hω),
      Measure.map_congr (show F₀ =ᵐ[critLaw d ξ μG] Φ from hgood.mono fun ω hω => h0 ω hω)]
    exact Stationary.map_comp_uShift hξ hG u₀ hΦ
  have hM : ∀ ω ∈ critGood d ξ, ∀ u, critMark hL hD γ (Stationary.tC ξ (u, uShift ξ 0 u₀ ω)) (uShift ξ 0 u₀ ω) =
      critMark hL hD γ (tClock ξ 0 ω (u₀ + u)) ω := by
    intro ω hω u
    rw [Stationary.tC_of_mem (Stationary.uShift_mem_critGood hω u₀), Stationary.tClock_uShift hξ hω,
      critMark_uShift, add_sub_cancel]
  have hMm : ∀ u : ℝ, Measurable fun ω : envSpace d => critMark hL hD γ (Stationary.tC ξ (u, ω)) ω :=
    measurable_critMark_tC hξ hL hD γ
  refine ⟨fun ω s => (critMark_uShift hL hD γ u₀ s ω).symm, ?_, ?_, ?_⟩
  · refine key _ _ (measurable_markTriple hξ hL hD γ) (fun ω hω => ?_) (fun ω hω => ?_)
    · refine Prod.ext (funext fun u => (Stationary.yC_of_mem hω).symm) (Prod.ext (funext fun u => ?_) rfl)
      show critMark hL hD γ (tClock ξ 0 ω u) ω = critMark hL hD γ (Stationary.tC ξ (u, ω)) ω
      rw [Stationary.tC_of_mem hω]
    · refine Prod.ext (funext fun u => ?_) (Prod.ext (funext fun u => (hM ω hω u).symm) rfl)
      show yProc ξ 0 ω (u₀ + u) = Stationary.yC ξ (u, uShift ξ 0 u₀ ω)
      rw [Stationary.yC_of_mem (Stationary.uShift_mem_critGood hω u₀), Stationary.yProc_uShift hξ hω]
  · refine key _ _ (Φ := fun ω (u : ℝ) => critMark hL hD γ (Stationary.tC ξ (u, ω)) ω)
      (measurable_pi_iff.2 hMm) (fun ω hω => funext fun u => ?_) (fun ω hω => funext fun u => (hM ω hω u).symm)
    show critMark hL hD γ (tClock ξ 0 ω u) ω = critMark hL hD γ (Stationary.tC ξ (u, ω)) ω
    rw [Stationary.tC_of_mem hω]
  · refine key _ _ (Φ := fun ω => critMark hL hD γ (Stationary.tC ξ (0, ω)) ω) (hMm 0) (fun ω hω => ?_)
      (fun ω hω => ?_)
    · show critMark hL hD γ (tClock ξ 0 ω 0) ω = critMark hL hD γ (Stationary.tC ξ (0, ω)) ω
      rw [Stationary.tC_of_mem hω]
    · show critMark hL hD γ (tClock ξ 0 ω u₀) ω = critMark hL hD γ (Stationary.tC ξ (0, uShift ξ 0 u₀ ω)) (uShift ξ 0 u₀ ω)
      rw [hM ω hω 0, add_zero]

end MarkStationarity

end CriticalCase.CD.Radial
