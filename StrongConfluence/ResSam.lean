import StrongConfluence.ResFib
import GaussianLQG.Probability.Gaussian

/-!
# The resampling, part 1: resampling and clipping

`H : Coef P h g Z R` is the background field with its reserved coefficients `Z = Z⁰`; `ζ : Ω → I → ℝ` are fresh independent standard normal variables, independent of `(R,Z)`: `Fresh P Z R ζ`
(`Coef.fst`, `fresh_prod`: on `P.prod (Γ I)` with `ζ` the second coordinate).

| notion | Lean |
|---|---|
| `𝔟`, `T`, `χ` | `b`, `T`, `clip T` |
| the new coefficients `√(1-𝔟²) Z⁰ + 𝔟 Z` | `mix b z₀ z` |
| `h' = k + Σ_i [(√(1-𝔟²) - 1) Z_i⁰ + 𝔟 Z_i] g_i` | `addF (h ω) (comb g (sft b (Z ω) (ζ ω)))`; it is `R + Σ mix_i g_i` (`resample_eq`) |
| `w_z` | `exp (ξ * comb g (sft b (Z ω) (clip T z)) x)` |
| `D_z = w_z E` | `weyl E w_z`, `E = nrm ξ ρ D (h ω)` |

* `Coef.resample`: `h'` is a field with the coefficients `mix` and the same rest; `Coef.map_resample`: it has the law of `h`
* `Coef.clip_eq`: `D_ζ = w_ζ E` is a.s. the metric of the field `h + Σ sft(clip ζ)_i g_i`, whose law is absolutely continuous with respect to the law of `h` (`Coef.clip_ae`); `Coef.clip_eq_resample`: it is `D̃(h')` a.s. on `{max |ζ_i| ≤ T}`
* `weight_bounds`, `weyl_two`: the bound of the weights, if `max |Z_i⁰| ≤ T`
* `tail`: `P[max(|Z⁰|,|ζ|) > T - 2] ≤ 4 e² |I| e^{-T²/4}`
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology ProbabilityTheory
open PositiveQMetric hiding Test
open NonposCharge NonposCharge.Proofs
open AllChargeCovariance (IsWholeSpaceField)
open StrongConfluence.Nrm
open scoped ENNReal NNReal

namespace StrongConfluence.Res

variable {d : ℕ} {I : Type*} [Fintype I] {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)} {g : I → Nrm.Test d}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Dist (Space d)} {Z ζ : Ω → I → ℝ} {R : Ω → Dist (Space d)} {b T : ℝ}

/-! ### Coefficients -/

/-- `√(1-𝔟²) z₀ + 𝔟 z` -/
def mix (b : ℝ) (z₀ z : I → ℝ) : I → ℝ := fun i => √(1 - b ^ 2) * z₀ i + b * z i
/-- `(√(1-𝔟²) - 1) z₀ + 𝔟 z` -/
def sft (b : ℝ) (z₀ z : I → ℝ) : I → ℝ := fun i => (√(1 - b ^ 2) - 1) * z₀ i + b * z i
/-- the clipping `χ` at `T`, for every coordinate -/
def clip (T : ℝ) (z : I → ℝ) : I → ℝ := fun i => max (-T) (min (z i) T)

omit [Fintype I] in
theorem add_sft (b : ℝ) (z₀ z : I → ℝ) : z₀ + sft b z₀ z = mix b z₀ z := funext fun i => by simp only [Pi.add_apply, sft, mix]; ring
omit [Fintype I] in
theorem abs_clip (hT : 0 ≤ T) (z : I → ℝ) (i : I) : |clip T z i| ≤ T := abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
omit [Fintype I] in
theorem clip_of_le (z : I → ℝ) (h : ∀ i, |z i| ≤ T) : clip T z = z := funext fun i => by
  have := abs_le.1 (h i)
  rw [clip, min_eq_left this.2, max_eq_right this.1]
omit [Fintype I] in
theorem measurable_clip (T : ℝ) : Measurable (clip (I := I) T) := by unfold clip; fun_prop
omit [Fintype I] in
theorem measurable_mix (b : ℝ) : Measurable fun p : (I → ℝ) × (I → ℝ) => mix b p.1 p.2 := by unfold mix; fun_prop

theorem map_mix_one (hb : |b| ≤ 1) : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ => √(1 - b ^ 2) * p.1 + b * p.2) = gaussianReal 0 1 := by
  have h1 : 0 ≤ 1 - b ^ 2 := by have := sq_le_one_iff_abs_le_one b |>.2 hb; linarith
  have h2 := Measure.map_prod_map (gaussianReal 0 1) (gaussianReal 0 1) (f := fun x => √(1 - b ^ 2) * x) (g := fun x => b * x) (measurable_const_mul _) (measurable_const_mul _)
  rw [gaussianReal_map_const_mul, gaussianReal_map_const_mul] at h2
  have h3 := congrArg (Measure.map fun p : ℝ × ℝ => p.1 + p.2) h2
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at h3
  refine h3.symm.trans ?_
  change Measure.conv _ _ = _
  rw [gaussianReal_conv_gaussianReal]
  congr 1
  · ring
  · ext; push_cast; rw [Real.sq_sqrt h1]; ring

/-- the new coefficients are independent standard normal variables again -/
theorem map_mix (hb : |b| ≤ 1) : ((Γ I).prod (Γ I)).map (fun p => mix b p.1 p.2) = Γ I := by
  have h1 := measurePreserving_arrowProdEquivProdArrow ℝ ℝ I (fun _ => gaussianReal 0 1) fun _ => gaussianReal 0 1
  rw [← h1.map_eq, Measure.map_map (measurable_mix b) (MeasurableEquiv.measurable _)]
  have h2 := Measure.pi_map_pi (μ := fun _ : I => (gaussianReal 0 1).prod (gaussianReal 0 1)) (f := fun _ p => √(1 - b ^ 2) * p.1 + b * p.2) fun _ => (by fun_prop : Measurable _).aemeasurable
  simp only [map_mix_one hb] at h2
  exact h2

/-! ### Fresh variables -/

/-- `ζ` is a vector of independent standard normal variables, independent of `(R,Z)` -/
structure Fresh (P : Measure Ω) (Z : Ω → I → ℝ) (R : Ω → Dist (Space d)) (ζ : Ω → I → ℝ) : Prop where
  measurable : Measurable ζ
  law : P.map (fun ω => ((R ω, Z ω), ζ ω)) = (P.map fun ω => (R ω, Z ω)).prod (Γ I)

omit [IsProbabilityMeasure P] in
theorem map_fst_comp {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] [SFinite P] {β : Type*} [MeasurableSpace β] {f : Ω → β} (hf : Measurable f) :
    (P.prod P').map (fun ω => f ω.1) = P.map f := by
  have := Measure.map_map (μ := P.prod P') hf measurable_fst
  rw [Measure.map_fst_prod, measure_univ, one_smul] at this; exact this.symm

/-- the background on a larger probability space -/
theorem Coef.fst (H : Coef P h g Z R) {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] : Coef (P.prod P') (fun ω => h ω.1) g (fun ω => Z ω.1) fun ω => R ω.1 := by
  refine ⟨Pin.field_iff.2 (isWholeSpaceLGF_of_map_eq (H.measurable.comp measurable_fst) (Pin.field_iff.1 H.field) (map_fst_comp P' H.measurable)), H.rest.comp measurable_fst, H.coef.comp measurable_fst, ?_,
    Measure.quasiMeasurePreserving_fst.ae H.eq⟩
  rw [map_fst_comp P' (H.rest.prodMk H.coef), map_fst_comp P' H.rest, H.law]

/-- fresh variables exist: the second coordinate of the product space; there they are independent of everything on `Ω` -/
theorem fresh_prod (H : Coef P h g Z R) : Fresh (P.prod (Γ I)) (fun ω => Z ω.1) (fun ω => R ω.1) fun ω => ω.2 := by
  refine ⟨measurable_snd, ?_⟩
  have h1 := Measure.map_prod_map P (Γ I) (f := fun ω => (R ω, Z ω)) (g := id) (H.rest.prodMk H.coef) measurable_id
  have h2 := map_fst_comp (P := P) (Γ I) (H.rest.prodMk H.coef)
  rw [Measure.map_id] at h1
  rw [h2, h1]; rfl

variable (H : Coef P h g Z R) (F : Fresh P Z R ζ)
include H F

omit [IsProbabilityMeasure P] in
theorem Coef.law3 : P.map (fun ω => ((R ω, Z ω), ζ ω)) = ((P.map R).prod (Γ I)).prod (Γ I) := by rw [F.law, H.law]

/-- the law of the rest and the new coefficients -/
theorem Coef.map_rest_mix (hb : |b| ≤ 1) : P.map (fun ω => (R ω, mix b (Z ω) (ζ ω))) = (P.map R).prod (Γ I) := by
  have := H.isProb
  have hm : Measurable fun p : (Dist (Space d) × (I → ℝ)) × (I → ℝ) => (p.1.1, mix b p.1.2 p.2) := measurable_fst.fst.prodMk ((measurable_mix b).comp (measurable_fst.snd.prodMk measurable_snd))
  have h1 := congrArg (Measure.map fun p : (Dist (Space d) × (I → ℝ)) × (I → ℝ) => (p.1.1, mix b p.1.2 p.2)) (H.law3 F)
  rw [Measure.map_map hm ((H.rest.prodMk H.coef).prodMk F.measurable)] at h1
  refine h1.trans ?_
  rw [← ((measurePreserving_prodAssoc (P.map R) (Γ I) (Γ I)).symm _).map_eq, Measure.map_map hm (MeasurableEquiv.measurable _)]
  have h2 := Measure.map_prod_map (P.map R) ((Γ I).prod (Γ I)) (f := id) (g := fun p => mix b p.1 p.2) measurable_id (measurable_mix b)
  rw [Measure.map_id, map_mix hb] at h2
  exact h2.symm

omit [IsProbabilityMeasure P] F in
/-- `h' = h + Σ sft_i g_i = R + Σ mix_i g_i` -/
theorem Coef.resample_eq (ζ' : Ω → I → ℝ) (b : ℝ) : ∀ᵐ ω ∂P, addF (h ω) (comb g (sft b (Z ω) (ζ' ω))) = addF (R ω) (comb g (mix b (Z ω) (ζ' ω))) := by
  filter_upwards [H.eq] with ω h1
  rw [h1, addF_comb_add, add_sft]

/-- **`h' = R + Σ mix_i g_i` has the law of the field, and the same structure**: rest `R`, coefficients `mix`. -/
theorem Coef.resample (hb : |b| ≤ 1) : Coef P (fun ω => addF (R ω) (comb g (mix b (Z ω) (ζ ω)))) g (fun ω => mix b (Z ω) (ζ ω)) R := by
  have hmm : Measurable fun ω => mix b (Z ω) (ζ ω) := (measurable_mix b).comp (H.coef.prodMk F.measurable)
  have hm : Measurable fun ω => addF (R ω) (comb g (mix b (Z ω) (ζ ω))) := (measurable_addF_comb' g).comp (H.rest.prodMk hmm)
  have h1 : P.map (fun ω => addF (R ω) (comb g (mix b (Z ω) (ζ ω)))) = P.map h := by
    rw [← H.map_eq, ← H.map_rest_mix F hb, Measure.map_map (measurable_addF_comb' g) (H.rest.prodMk hmm)]; rfl
  exact ⟨Pin.field_iff.2 (isWholeSpaceLGF_of_map_eq hm (Pin.field_iff.1 H.field) h1), H.rest, hmm, H.map_rest_mix F hb, Eventually.of_forall fun _ => rfl⟩

/-- **The law of `h'` is the law of `h`.** -/
theorem Coef.map_resample (hb : |b| ≤ 1) : P.map (fun ω => addF (h ω) (comb g (sft b (Z ω) (ζ ω)))) = P.map h := by
  refine (Measure.map_congr (H.resample_eq ζ b)).trans ((H.resample F hb).map_eq.symm.trans H.map_eq)

/-! ### Clipping -/

/-- The law of the rest and the clipped coefficients `√(1-𝔟²) Z⁰ + 𝔟 χ(ζ)` is absolutely continuous, since `𝔟 < 1`: `Z⁰` has a density for fixed `ζ`. -/
theorem Coef.clip_ac (hb : |b| < 1) (T : ℝ) : P.map (fun ω => (R ω, mix b (Z ω) (clip T (ζ ω)))) ≪ (P.map R).prod volume := by
  have := H.isProb
  have hm : Measurable fun p : (Dist (Space d) × (I → ℝ)) × (I → ℝ) => (p.1.1, mix b p.1.2 (clip T p.2)) :=
    measurable_fst.fst.prodMk ((measurable_mix b).comp (measurable_fst.snd.prodMk ((measurable_clip T).comp measurable_snd)))
  have h1 := congrArg (Measure.map fun p : (Dist (Space d) × (I → ℝ)) × (I → ℝ) => (p.1.1, mix b p.1.2 (clip T p.2))) (H.law3 F)
  rw [Measure.map_map hm ((H.rest.prodMk H.coef).prodMk F.measurable)] at h1
  change P.map (fun ω => (R ω, mix b (Z ω) (clip T (ζ ω)))) = _ at h1
  rw [h1]
  refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
  rw [Measure.map_apply hm hN]
  have hs : 0 < √(1 - b ^ 2) := Real.sqrt_pos.2 (by have := (sq_lt_one_iff_abs_lt_one b).2 hb; linarith)
  have h2 : ∀ᵐ r ∂P.map R, ∀ᵐ a : I → ℝ, (r, a) ∉ N := Measure.ae_ae_of_ae_prod (measure_eq_zero_iff_ae_notMem.1 h0)
  have h3 : ∀ z : I → ℝ, Measure.QuasiMeasurePreserving (fun a : I → ℝ => mix b a z) (Γ I) volume := fun z => by
    have h4 : (fun a : I → ℝ => mix b a z) = fun a => √(1 - b ^ 2) • a + b • z := funext fun a => funext fun i => rfl
    have h5 : Measure.QuasiMeasurePreserving (fun a : I → ℝ => √(1 - b ^ 2) • a) volume volume := by
      refine ⟨by fun_prop, ?_⟩
      rw [Measure.map_addHaar_smul _ hs.ne']; exact Measure.smul_absolutelyContinuous
    rw [h4]
    exact ((measurePreserving_add_right volume (b • z)).quasiMeasurePreserving.comp h5).mono_left Γ_ac_volume
  have h6 : ∀ᵐ p ∂((P.map R).prod (Γ I)).prod (Γ I), (p.1.1, mix b p.1.2 (clip T p.2)) ∉ N := by
    have h7 : ∀ᵐ p ∂(Γ I).prod ((P.map R).prod (Γ I)), (p.2.1, mix b p.2.2 (clip T p.1)) ∉ N := by
      have hm' : Measurable fun p : (I → ℝ) × (Dist (Space d) × (I → ℝ)) => (p.2.1, mix b p.2.2 (clip T p.1)) := hm.comp measurable_swap
      refine (Measure.ae_prod_iff_ae_ae (hm' hN).compl).2 (Eventually.of_forall fun z => ?_)
      have hm'' : Measurable fun p : Dist (Space d) × (I → ℝ) => (p.1, mix b p.2 (clip T z)) := measurable_fst.prodMk ((measurable_mix b).comp (measurable_snd.prodMk measurable_const))
      exact (Measure.ae_prod_iff_ae_ae (hm'' hN).compl).2 (h2.mono fun r hr => (h3 (clip T z)).ae hr)
    exact (Measure.measurePreserving_swap (μ := (P.map R).prod (Γ I)) (ν := Γ I)).quasiMeasurePreserving.ae h7
  exact measure_eq_zero_iff_ae_notMem.2 h6

omit [IsProbabilityMeasure P] in
theorem Coef.aem_clip (b T : ℝ) : AEMeasurable (fun ω => (R ω, mix b (Z ω) (clip T (ζ ω)))) P :=
  (H.rest.prodMk ((measurable_mix b).comp (H.coef.prodMk ((measurable_clip T).comp F.measurable)))).aemeasurable

/-- every almost sure property of the field holds for the field `h + Σ sft(clip ζ)_i g_i` of the clipped metric (the law of the clipped field is absolutely continuous) -/
theorem Coef.clip_ae (hb : |b| < 1) (T : ℝ) {p : Dist (Space d) → Prop} (hp : ∀ᵐ r ∂P.map h, p r) : ∀ᵐ ω ∂P, p (addF (h ω) (comb g (sft b (Z ω) (clip T (ζ ω))))) := by
  filter_upwards [H.ae_of_ac (H.aem_clip F b T) (H.clip_ac F hb T) hp, H.resample_eq (fun ω => clip T (ζ ω)) b] with ω h1 h2
  rw [h2]; exact h1

/-- **The clipped metric `D_ζ = w_ζ E` is almost surely the metric of a field**, namely of `h + Σ sft(clip ζ)_i g_i`. -/
theorem Coef.clip_eq (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) (hb : |b| < 1) (T : ℝ) : ∀ᵐ ω ∂P, Good (nrm ξ ρ D (h ω)) ∧ Good (nrm ξ ρ D (addF (h ω) (comb g (sft b (Z ω) (clip T (ζ ω)))))) ∧
    ∀ x, nrm ξ ρ D (addF (h ω) (comb g (sft b (Z ω) (clip T (ζ ω))))) x = weyl (nrm ξ ρ D (h ω)).toExtMetric (fun y => Real.exp (ξ * comb g (sft b (Z ω) (clip T (ζ ω))) y)) x := by
  have hZ : P.map (fun ω => (R ω, Z ω)) ≪ (P.map R).prod volume := by
    have := H.isProb
    rw [H.law]; exact (Measure.AbsolutelyContinuous.refl _).prod Γ_ac_volume
  filter_upwards [H.rel_of_ac hd hD (H.aem_clip F b T) (H.rest.prodMk H.coef).aemeasurable (H.clip_ac F hb T) hZ, H.resample_eq (fun ω => clip T (ζ ω)) b, H.eq,
    H.ae_cod_of_ac hd hD (H.rest.prodMk H.coef).aemeasurable hZ] with ω h1 h2 h3 h4
  have h5 : mix b (Z ω) (clip T (ζ ω)) - Z ω = sft b (Z ω) (clip T (ζ ω)) := by rw [← add_sft, add_sub_cancel_left]
  have h6 := h1.2
  rw [Rel, h5, ← h3, ← h2] at h6
  refine ⟨by rw [h3]; exact h4.1, by rw [h2]; exact h1.1, h6⟩

/-- **`D' = D̃(h')` almost surely on `{max |ζ_i| ≤ T}`.** -/
theorem Coef.clip_eq_resample (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) (hb : |b| < 1) (T : ℝ) : ∀ᵐ ω ∂P, (∀ i, |ζ ω i| ≤ T) →
    ∀ x, nrm ξ ρ D (addF (h ω) (comb g (sft b (Z ω) (ζ ω)))) x = weyl (nrm ξ ρ D (h ω)).toExtMetric (fun y => Real.exp (ξ * comb g (sft b (Z ω) (clip T (ζ ω))) y)) x := by
  filter_upwards [H.clip_eq F hd hD hb T] with ω h1 h2 x
  have := h1.2.2 x
  rwa [clip_of_le _ h2] at this ⊢

end StrongConfluence.Res
