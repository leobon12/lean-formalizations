import AlmostSureLFPP.RwsScl

/-!
# C7: the ratio of the two cocycles in (S1)

`ratio_det`: if `A₂ ≤ C A₁`, and the zooms satisfy `B₁ ≤ C B₂`, then `κ₂ ≤ C² κ₁`, as soon as `A₁` is finite for one pair of different points. `IsSch.ratio`: so `κ₁`, `κ₂` are comparable, uniformly in the level.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric NonposCharge NonposCharge.Proofs LQGMetric.MetricGeometry
open NonposCharge.Proofs.S10Loc NonposCharge.Proofs.S10Scl NonposCharge.Proofs.S10Lcl NonposCharge.Proofs.S10Lim NonposCharge.Proofs.S10Can
open scoped NNReal ENNReal unitInterval BoundedContinuousFunction

namespace AlmostSureLFPP.Rws
variable {d : ℕ}

/-- a continuous positive weight does not change the pairs with finite distance -/
theorem weyl_lt_top {A : ExtMetric (Space d)} (hA : IsLocallyRegular A) (g : C(Space d, ℝ)) {x y : Space d} (h : A (x, y) < ∞) : weylMet A (ew g) (x, y) < ∞ := by
  rw [← hA.isLength x y] at h
  obtain ⟨l, P, hl, -, rfl, rfl, -, hlip⟩ := exists_unit_path (U := univ) (D := A) (c := ∞) (by rw [intDist, show A.pt '' univ = univ from image_univ_of_surjective fun z => ⟨A.val z, rfl⟩]; exact h)
  have hl1 := lip_iff.2 hlip
  have hlen : A.len P 0 l ≤ ENNReal.ofReal l := by simpa using len_le_of_lip hl1
  obtain ⟨-, h2⟩ := (weylMet_curve_iff hA (ew_cont g) (ew_pos g) P 0 l).2 ⟨⟨hl, hl1.continuousOn⟩, (hlen.trans_lt ENNReal.ofReal_lt_top).ne⟩
  exact ((weylMet A (ew g)).le_len P hl).trans_lt h2.lt_top

theorem weyl_wt (ξ : ℝ) (j : ℕ) (κ : PosReal) (f : C(Space d, ℝ)) {A : ExtMetric (Space d)} (hA : IsLocallyRegular A) (hξ : ξ ≠ 0) :
    weylMet A (ew (wt ξ j κ f)) = smulMet (twoPow (j : ℝ) * κ⁻¹) (weylMet A (ew (ξ • -f))) := by
  have h1 : wt ξ j κ f = ξ • -f + ContinuousMap.const _ (ξ * (ξ⁻¹ * Real.log ((twoPow (j : ℝ) * κ⁻¹ : PosReal) : ℝ))) := by
    rw [wt, shC, smul_add]; rfl
  have h2 : expPos (ξ * (ξ⁻¹ * Real.log ((twoPow (j : ℝ) * κ⁻¹ : PosReal) : ℝ))) = twoPow (j : ℝ) * κ⁻¹ := Subtype.ext <| by
    change Real.exp _ = _
    rw [mul_inv_cancel_left₀ hξ, Real.exp_log (twoPow (j : ℝ) * κ⁻¹).2]
  rw [h1, weyl_ew_add hA, h2]

theorem ratio_det {A₁ A₂ : ExtMetric (Space d)} (h₁ : IsLocallyRegular A₁) (h₂ : IsLocallyRegular A₂) {C : ℝ} (hC : 0 < C) (h : ∀ x, A₂ x ≤ ENNReal.ofReal C * A₁ x) {ξ : ℝ} (hξ : ξ ≠ 0) (j : ℕ)
    (κ₁ κ₂ : PosReal) (f : C(Space d, ℝ)) (hB : ∀ x, weylMet A₁ (ew (wt ξ j κ₁ f)) x ≤ ENNReal.ofReal C * weylMet A₂ (ew (wt ξ j κ₂ f)) x) {x y : Space d} (hxy : x ≠ y) (hf : A₁ (x, y) < ∞) :
    (κ₂ : ℝ) ≤ C ^ 2 * κ₁ := by
  set W₁ := weylMet A₁ (ew (ξ • -f)) with hW₁
  set W₂ := weylMet A₂ (ew (ξ • -f)) with hW₂
  let c : PosReal := ⟨C, hC⟩
  have h3 : W₂ (x, y) ≤ ENNReal.ofReal C * W₁ (x, y) := by
    have h4 := Nor.weylMet_mono (Nor.isLocallyRegular_smulMet h₁ c) h₂ (fun x y => by rw [smulMet_apply]; exact h (x, y)) (ew_cont (ξ • -f)) (ew_pos (ξ • -f)) x y
    rwa [Nor.weylMet_smulMet, smulMet_apply] at h4
  have h5 := hB (x, y)
  rw [weyl_wt ξ j κ₁ f h₁ hξ, weyl_wt ξ j κ₂ f h₂ hξ, smulMet_apply, smulMet_apply, ← hW₁, ← hW₂] at h5
  have hfin : W₁ (x, y) ≠ ∞ := (weyl_lt_top h₁ _ hf).ne
  have hpos : W₁ (x, y) ≠ 0 := fun h0 => hxy (W₁.isExtMetric.2.1 x y h0)
  have h6 : ENNReal.ofReal ((twoPow (j : ℝ) * κ₁⁻¹ : PosReal) : ℝ) * W₁ (x, y) ≤ ENNReal.ofReal (C * ((twoPow (j : ℝ) * κ₂⁻¹ : PosReal) : ℝ) * C) * W₁ (x, y) := by
    refine h5.trans ?_
    rw [ENNReal.ofReal_mul (mul_nonneg hC.le (twoPow (j : ℝ) * κ₂⁻¹).2.le), ENNReal.ofReal_mul hC.le, mul_assoc, mul_assoc]
    gcongr
  have h7 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hC.le (twoPow (j : ℝ) * κ₂⁻¹).2.le) hC.le)).1 ((ENNReal.mul_le_mul_iff_left hpos hfin).1 h6)
  have t0 : (0 : ℝ) < (twoPow (j : ℝ) : PosReal) := (twoPow (j : ℝ)).2
  have p1 : (0 : ℝ) < κ₁ := κ₁.2
  have p2 : (0 : ℝ) < κ₂ := κ₂.2
  have e1 : ((twoPow (j : ℝ) * κ₁⁻¹ : PosReal) : ℝ) = (twoPow (j : ℝ) : PosReal) / κ₁ := by rw [div_eq_mul_inv]; rfl
  have e2 : ((twoPow (j : ℝ) * κ₂⁻¹ : PosReal) : ℝ) = (twoPow (j : ℝ) : PosReal) / κ₂ := by rw [div_eq_mul_inv]; rfl
  rw [e1, e2, div_le_iff₀ p1] at h7
  have e3 : C * ((twoPow (j : ℝ) : PosReal) / κ₂ : ℝ) * C * κ₁ = (twoPow (j : ℝ) : PosReal) * (C ^ 2 * κ₁ / κ₂) := by field_simp
  rw [e3] at h7
  have h8 : (1 : ℝ) ≤ C ^ 2 * κ₁ / κ₂ := by
    by_contra hlt
    exact absurd h7 (not_le.2 (by nlinarith [not_le.1 hlt]))
  rwa [le_div_iff₀ p2, one_mul] at h8

theorem le_of_pull (j : ℕ) {M M' : FamLSC d} (hM : LimO M) (hM' : LimO M') {c : ℝ≥0∞} (h : ∀ x, famMet (pullFam (-(j : ℤ)) isDyadic_zero M) x ≤ c * famMet (pullFam (-(j : ℤ)) isDyadic_zero M') x)
    (x : Space d × Space d) : famMet M x ≤ c * famMet M' x := by
  rw [famMet_pullFam j _ hM.ext, famMet_pullFam j _ hM'.ext] at h
  let φ := affE (rat (-(j : ℤ))) (0 : Space d)
  have h1 := h (φ.symm x.1, φ.symm x.2)
  rw [affMet_apply, affMet_apply, Positive.val_one, ENNReal.ofReal_one, one_mul, one_mul] at h1
  have e : ∀ y : Space d, (0 : Space d) + ((rat (-(j : ℤ)) : PosReal) : ℝ) • φ.symm y = y := fun y => φ.apply_symm_apply y
  rwa [e, e] at h1

variable [NeZero d] {K : NoiseKernel d} {γ : Measure (Noise d)} {S₀ : Setup K γ} {ξ : ℝ} {e₁ e₂ : ℕ → ℕ → Noise d → ExtMetric (Space d)} {k₁ k₂ : ℕ → ℕ → PosReal} {κ₁ κ₂ : ℕ → PosReal}
  {ν : ℕ → NoiseLaw d (FamLSC d × FamLSC d)}

/-- **The bounds in (S1)**: the ratios of units of two comparable components are comparable. -/
theorem IsSch.ratio (hξ : 0 < ξ) (H : IsSch S₀ ξ e₁ e₂ k₁ k₂ κ₁ κ₂ ν) {C : ℝ} (hC : 0 < C)
    (hcmp : ∀ j, ∀ᵐ p ∂(ν j).toMeasure, ∀ x, famMet p.2.2 x ≤ ENNReal.ofReal C * famMet p.2.1 x ∧ famMet p.2.1 x ≤ ENNReal.ofReal C * famMet p.2.2 x)
    {G : Set (Noise d)} (hG : MeasurableSet G) (hG0 : γ G ≠ 0) (hfin : ∀ᵐ p ∂(ν 0).toMeasure, p.1 ∈ G → ∃ x y : Space d, x ≠ y ∧ famMet p.2.1 (x, y) < ∞) (j : ℕ) :
    (κ₂ j : ℝ) ≤ C ^ 2 * κ₁ j ∧ (κ₁ j : ℝ) ≤ C ^ 2 * κ₂ j := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  have := S10Lim.secondCountable_of_compact (FamLSC d)
  obtain ⟨f, μ, J⟩ := exists_joint hξ H (m := 1) fun _ => j
  have hc : Measurable fun p : Noise d × XJ d 1 => (p.1, p.2.2.1) := measurable_fst.prodMk (by fun_prop)
  let g : XJ d 1 → FamLSC d × FamLSC d := fun x => (pullFam (-(j : ℤ)) isDyadic_zero (x.2.2 0).1, pullFam (-(j : ℤ)) isDyadic_zero (x.2.2 0).2)
  have hg : Measurable (Prod.map (noiseR (simN (0 : Space d) j)) g : Noise d × XJ d 1 → _) :=
    (measurable_noiseR _).prodMap (((continuous_pullFam _ _).measurable.comp (by fun_prop)).prodMk ((continuous_pullFam _ _).measurable.comp (by fun_prop)))
  have hpull : μ.toMeasure.map (Prod.map (noiseR (simN (0 : Space d) j)) g) = (ν j).toMeasure := J.pull 0 0 isDyadic_zero
  have q1 := ae_of_ae_map hc.aemeasurable (J.marg ▸ (H.lo 0).and ((hcmp 0).and hfin))
  have q2 := ae_of_ae_map hg.aemeasurable (hpull ▸ hcmp j)
  have hμG : μ.toMeasure (Prod.fst ⁻¹' G) ≠ 0 := by
    have h1 : (ν 0).toMeasure (Prod.fst ⁻¹' G) = γ G := by rw [← H.fst 0, Measure.map_apply measurable_fst hG]
    rw [J.marg, Measure.map_apply hc (measurable_fst hG)] at h1
    exact fun h2 => hG0 (h1.symm.trans h2)
  obtain ⟨p, hpG, ⟨hl, hc0, hf⟩, hcj, hlb, w1, w2⟩ : ∃ p, p ∈ (Prod.fst ⁻¹' G : Set (Noise d × XJ d 1)) ∧ _ :=
    ((frequently_ae_mem_iff.2 hμG).and_eventually (q1.and (q2.and ((J.lo 0).and ((J.w₁ 0).and (J.w₂ 0)))))).exists
  obtain ⟨x, y, hxy, hfxy⟩ := hf hpG
  have hB1 := le_of_pull j hlb.1 hlb.2 fun x => (hcj x).2
  have hB2 := le_of_pull j hlb.2 hlb.1 fun x => (hcj x).1
  rw [w1.1, w2.1] at hB1 hB2
  have hf2 : famMet p.2.2.1.2 (x, y) < ∞ := (hc0 (x, y)).1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfxy)
  exact ⟨ratio_det hl.1.reg hl.2.reg hC (fun x => (hc0 x).1) hξ.ne' j _ _ _ hB1 hxy hfxy, ratio_det hl.2.reg hl.1.reg hC (fun x => (hc0 x).2) hξ.ne' j _ _ _ hB2 hxy hf2⟩

end AlmostSureLFPP.Rws
