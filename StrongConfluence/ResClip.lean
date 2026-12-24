import StrongConfluence.ResSam
import StrongConfluence.ResFrame

/-!
# The resampling, part 2: the exceptional probability, all clauses for one family

* `abs_comb_sft_le`, `weyl_two`: the bound of the weights from the overlap
* `tail`: `P[max(|Z⁰_i|,|ζ_i|) > T - 2] ≤ 4 e² |I| e^{-T²/4}`, for every `T ≥ 0`
* `Reserve`: all the clauses of the resampling for one family, on the probability space `P.prod (Γ I)`; `reserve_of`: from the overlap and the count
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology ProbabilityTheory
open PositiveQMetric hiding Test
open NonposCharge NonposCharge.Proofs
open AllChargeCovariance (IsWholeSpaceField)
open HigherDimLFPP.DGZ (cbox obox)
open StrongConfluence.Nrm StrongConfluence.Noi
open scoped ENNReal NNReal

namespace StrongConfluence.Res

variable {d : ℕ} {I : Type*} [Fintype I] {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)} {g : I → Nrm.Test d} {b T : ℝ}

/-! ### Weights of the resampled field -/

omit [Fintype I] in
theorem abs_sft_le (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {z₀ z : I → ℝ} {i : I} (h₀ : |z₀ i| ≤ T) (h : |z i| ≤ T) : |sft b z₀ z i| ≤ 2 * b * T := by
  have h1 : 1 - b ≤ √(1 - b ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have h2 : √(1 - b ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith [sq_nonneg b])
  have h3 : |(√(1 - b ^ 2) - 1) * z₀ i| ≤ b * T := by
    rw [abs_mul]; exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) h₀ (abs_nonneg _) hb0
  have h4 : |b * z i| ≤ b * T := by rw [abs_mul, abs_of_nonneg hb0]; exact mul_le_mul_of_nonneg_left h hb0
  exact (abs_add_le _ _).trans (by linarith)

/-- the sum with bounded overlap `N` of the supports -/
theorem abs_comb_le {N G s : ℝ} (hG : 0 ≤ G) (hs : 0 ≤ s) (hg : ∀ i x, |g i x| ≤ G) {x : Space d} (hN : (Fintype.card {i // g i x ≠ 0} : ℝ) ≤ N) {t : I → ℝ} (ht : ∀ i, |t i| ≤ s) :
    |comb g t x| ≤ N * G * s := by
  classical
  rw [comb_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∑ i, |t i * g i x| = ∑ i ∈ Finset.univ.filter (fun i => g i x ≠ 0), |t i * g i x| := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
    have : g i x = 0 := by by_contra h; exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
    rw [this, mul_zero, abs_zero]
  rw [h1]
  refine (Finset.sum_le_card_nsmul _ _ (G * s) fun i _ => ?_).trans ?_
  · rw [abs_mul, mul_comm]; exact mul_le_mul (hg i x) (ht i) (abs_nonneg _) hG
  · rw [nsmul_eq_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hG hs)
    rwa [Fintype.card_subtype] at hN

/-- `½ E ≤ w E ≤ 2 E` if `½ ≤ w ≤ 2`, for every weight `w` -/
theorem weyl_two {M : LSCMetric (Space d)} (hM : M.toExtMetric.IsLength) {w : Space d → ℝ} (h1 : ∀ x, 1 / 2 ≤ w x) (h2 : ∀ x, w x ≤ 2) (x : Space d × Space d) :
    2⁻¹ * M x ≤ weyl M.toExtMetric w x ∧ weyl M.toExtMetric w x ≤ 2 * M x := by
  have h3 : weyl M.toExtMetric (fun _ => 1) x = M x := by
    have := weyl_const M.toExtMetric hM one_pos x.1 x.2
    rw [ENNReal.ofReal_one, one_mul] at this; exact this
  have e : ENNReal.ofReal 2 = 2 := by norm_num
  constructor
  · have := weyl_le_mul M.toExtMetric (w := w) (w' := fun _ => 1) two_pos (fun y => by linarith [h1 y]) x
    rw [h3, e] at this
    rwa [ENNReal.inv_mul_le_iff (by norm_num) (by norm_num)]
  · have := weyl_le_mul M.toExtMetric (w := fun _ => 1) (w' := w) two_pos (fun y => by linarith [h2 y]) x
    rwa [h3, e] at this

theorem half_le_exp {s : ℝ} (h : |s| ≤ Real.log 2) : 1 / 2 ≤ Real.exp s ∧ Real.exp s ≤ 2 := by
  have h1 := abs_le.1 h
  constructor
  · rw [one_div, ← Real.exp_log (show (0 : ℝ) < 2⁻¹ by norm_num), Real.log_inv]; exact Real.exp_le_exp.2 h1.1
  · rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num)]; exact Real.exp_le_exp.2 h1.2

/-! ### The exceptional probability -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Dist (Space d)} {Z ζ : Ω → I → ℝ} {R : Ω → Dist (Space d)}

/-- one standard normal variable: `P[|X| > T - 2] ≤ 2 e² e^{-T²/4}` for all `T ≥ 0` -/
theorem tail_one {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) (hT : 0 ≤ T) : P.real {ω | T - 2 < |X ω|} ≤ 2 * (Real.exp 2 * Real.exp (-T ^ 2 / 4)) := by
  rw [← Real.exp_add]
  rcases le_or_gt 2 T with h | h
  · refine (GaussianLQG.measureReal_lt_abs_le_of_hasLaw_gaussianReal hX (by linarith)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num))
    rw [NNReal.coe_one]; nlinarith [sq_nonneg (T - 4)]
  · have h1 : 1 ≤ Real.exp (2 + -T ^ 2 / 4) := Real.one_le_exp (by nlinarith)
    exact measureReal_le_one.trans (by linarith)

omit [IsProbabilityMeasure P] in
theorem hasLaw_coord (hm : Measurable Z) (hZ : P.map Z = Γ I) (i : I) : HasLaw (fun ω => Z ω i) (gaussianReal 0 1) P := by
  refine ⟨((measurable_pi_apply i).comp hm).aemeasurable, ?_⟩
  have h1 := Measure.map_map (μ := P) (measurable_pi_apply (X := fun _ : I => ℝ) i) hm
  rw [hZ, (measurePreserving_eval (fun _ : I => gaussianReal 0 1) i).map_eq] at h1
  exact h1.symm

/-- the union bound -/
theorem tail (hm : Measurable Z) (hZ : P.map Z = Γ I) (hm' : Measurable ζ) (hζ : P.map ζ = Γ I) (hT : 0 ≤ T) :
    P.real {ω | ∃ i, T - 2 < max |Z ω i| |ζ ω i|} ≤ Fintype.card I * (4 * Real.exp 2 * Real.exp (-T ^ 2 / 4)) := by
  have h1 : {ω | ∃ i, T - 2 < max |Z ω i| |ζ ω i|} = ⋃ i : I, ({ω | T - 2 < |Z ω i|} ∪ {ω | T - 2 < |ζ ω i|}) := by
    ext ω; simp only [mem_ofPred_eq, lt_max_iff, mem_iUnion, mem_union]
  rw [h1]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (4 * Real.exp 2 * Real.exp (-T ^ 2 / 4)) fun i _ => ?_).trans (by rw [nsmul_eq_mul, Finset.card_univ])
  refine (measureReal_union_le _ _).trans ?_
  linarith [tail_one (hasLaw_coord hm hZ i) hT, tail_one (hasLaw_coord hm' hζ i) hT]

omit [IsProbabilityMeasure P] in
theorem Coef.map_coef [IsProbabilityMeasure P] (H : Coef P h g Z R) : P.map Z = Γ I := by
  have := H.isProb
  have h1 := congrArg (Measure.map Prod.snd) H.law
  rwa [Measure.map_map measurable_snd (H.rest.prodMk H.coef), Measure.map_snd_prod, measure_univ, one_smul] at h1

/-! ### All clauses for one family -/

/-- **The resampling** for one family: on `P.prod (Γ I)`, with the background at the first coordinate and the fresh variables `ω.2`. `E = nrm ξ ρ D (h ω)`. -/
structure Reserve (ξ : ℝ) (ρ : PinDensity (Space d)) (D : Dist (Space d) → LSCMetric (Space d)) (P : Measure Ω) (h : Ω → Dist (Space d)) (g : I → Nrm.Test d) (Z : Ω → I → ℝ) (R : Ω → Dist (Space d))
    (b T ε : ℝ) : Prop where
  coef : Coef P h g Z R
  b_nonneg : 0 ≤ b
  b_lt : b < 1
  T_nonneg : 0 ≤ T
  /-- the field `h'` has the law of the field, with the same rest and the coefficients `mix` -/
  resample : Coef (P.prod (Γ I)) (fun ω => addF (R ω.1) (comb g (mix b (Z ω.1) ω.2))) g (fun ω => mix b (Z ω.1) ω.2) fun ω => R ω.1
  law : (P.prod (Γ I)).map (fun ω => addF (h ω.1) (comb g (sft b (Z ω.1) ω.2))) = P.map h
  /-- the clipped metric `D' = w E` is almost surely the metric of the field with the clipped coefficients -/
  clip : ∀ᵐ ω ∂P.prod (Γ I), Good (nrm ξ ρ D (h ω.1)) ∧ Good (nrm ξ ρ D (addF (h ω.1) (comb g (sft b (Z ω.1) (clip T ω.2))))) ∧
    ∀ x, nrm ξ ρ D (addF (h ω.1) (comb g (sft b (Z ω.1) (clip T ω.2)))) x = weyl (nrm ξ ρ D (h ω.1)).toExtMetric (fun y => Real.exp (ξ * comb g (sft b (Z ω.1) (clip T ω.2)) y)) x
  /-- every almost sure property of the field passes to the clipped field -/
  clip_ae : ∀ p : Dist (Space d) → Prop, (∀ᵐ r ∂P.map h, p r) → ∀ᵐ ω ∂P.prod (Γ I), p (addF (h ω.1) (comb g (sft b (Z ω.1) (Res.clip T ω.2))))
  /-- `D' = D̃(h')` almost surely if no fresh variable is clipped -/
  eq : ∀ᵐ ω ∂P.prod (Γ I), (∀ i, |ω.2 i| ≤ T) → ∀ x, nrm ξ ρ D (addF (h ω.1) (comb g (sft b (Z ω.1) ω.2))) x =
    weyl (nrm ξ ρ D (h ω.1)).toExtMetric (fun y => Real.exp (ξ * comb g (sft b (Z ω.1) (Res.clip T ω.2)) y)) x
  /-- **The bound of the weights** for ALL values `z` of the fresh variables; no exceptional set -/
  weight : ∀ ω, (∀ i, |Z ω i| ≤ T) → ∀ (z : I → ℝ) (y : Space d), 1 / 2 ≤ Real.exp (ξ * comb g (sft b (Z ω) (Res.clip T z)) y) ∧ Real.exp (ξ * comb g (sft b (Z ω) (Res.clip T z)) y) ≤ 2
  /-- **The comparison of the metrics** for ALL values `z` of the fresh variables -/
  bounds : ∀ᵐ ω ∂P, (∀ i, |Z ω i| ≤ T) → ∀ (z : I → ℝ) (x : Space d × Space d),
    2⁻¹ * nrm ξ ρ D (h ω) x ≤ weyl (nrm ξ ρ D (h ω)).toExtMetric (fun y => Real.exp (ξ * comb g (sft b (Z ω) (Res.clip T z)) y)) x ∧
    weyl (nrm ξ ρ D (h ω)).toExtMetric (fun y => Real.exp (ξ * comb g (sft b (Z ω) (Res.clip T z)) y)) x ≤ 2 * nrm ξ ρ D (h ω) x
  /-- the exceptional event -/
  prob : (P.prod (Γ I)).real {ω | ∃ i, T - 2 < max |Z ω.1 i| |ω.2 i|} ≤ ε

theorem reserve_of (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) (H : Coef P h g Z R) {N G : ℝ} (hG : 0 ≤ G) (hg : ∀ i x, |g i x| ≤ G) (hN : ∀ x, (Fintype.card {i // g i x ≠ 0} : ℝ) ≤ N)
    (hb0 : 0 ≤ b) (hb1 : b < 1) (hT : 0 ≤ T) (hsmall : |ξ| * (N * G * (2 * b * T)) ≤ Real.log 2) :
    Reserve ξ ρ D P h g Z R b T (Fintype.card I * (4 * Real.exp 2 * Real.exp (-T ^ 2 / 4))) := by
  have hb : |b| < 1 := by rwa [abs_of_nonneg hb0]
  have H' := H.fst (Γ I)
  have F := fresh_prod H
  have hl : (P.prod (Γ I)).map (fun ω => h ω.1) = P.map h := map_fst_comp (Γ I) H.measurable
  have hw : ∀ ω, (∀ i, |Z ω i| ≤ T) → ∀ (z : I → ℝ) (y : Space d), 1 / 2 ≤ Real.exp (ξ * comb g (sft b (Z ω) (clip T z)) y) ∧ Real.exp (ξ * comb g (sft b (Z ω) (clip T z)) y) ≤ 2 := fun ω h1 z y => by
    refine half_le_exp ?_
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left ?_ (abs_nonneg ξ)).trans hsmall
    exact abs_comb_le hG (by positivity) hg (hN y) fun i => abs_sft_le hb0 hb1.le (h1 i) (abs_clip hT z i)
  refine ⟨H, hb0, hb1, hT, H'.resample F hb.le, (H'.map_resample F hb.le).trans hl, H'.clip_eq F hd hD hb T, fun p hp => H'.clip_ae F hb T (by rwa [hl]), H'.clip_eq_resample F hd hD hb T, hw, ?_, ?_⟩
  · have h1 : ∀ᵐ ω ∂P, Good (nrm ξ ρ D (h ω)) := (as_good hD).field inv_good P h H.field
    filter_upwards [h1] with ω h2 h3 z x
    exact weyl_two h2.length (fun y => (hw ω h3 z y).1) (fun y => (hw ω h3 z y).2) x
  · have h1 := tail (P := P.prod (Γ I)) (Z := fun ω => Z ω.1) (ζ := fun ω => ω.2) (H.coef.comp measurable_fst) ((map_fst_comp (Γ I) H.coef).trans H.map_coef) measurable_snd
      (by change Measure.map Prod.snd _ = _; rw [Measure.map_snd_prod, measure_univ, one_smul]) hT
    exact h1

end StrongConfluence.Res
