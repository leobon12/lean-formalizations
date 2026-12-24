import ChargeContinuity.B9Prob
import ChargeContinuity.B9Field
import ChargeContinuity.B7
import ChargeContinuity.B6Main
import ChargeContinuity.B5Main
import ChargeContinuity.B3

/-!
# Lemma 2.3 and (8.3), assembly

`main : Skel.StB9 d K`, without hypotheses; `main_of` is the form with the statements of `StB2`, `StB5`, `StB7`. The chain: `base_X` for one fixed noise; `pinF η h 0 1 = X + (G - m)` and Weyl; the law transfer to every whole-space field and place; `X = h - G` in the coordinates `z + ·` and Weyl.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open AllChargeCovariance (IsAdmissible IsWholeSpaceField)
open NonposCharge (Setup)
open HigherDimLQGMetric (affineComp)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.B9

variable {d : ℕ}

theorem pinF_unit (η : PinDensity (Space d)) (g : Distr d) (f : C(Space d, ℝ)) : pinF η (addF g f) 0 1 = addF g (f + ContinuousMap.const (Space d) (-pinM η (addF g f) 0 1) : C(Space d, ℝ)) := by
  have h : ∀ g' : Distr d, affineComp 1 0 g' = g' := fun g' => by
    have h2 := HigherDimLQGMetric.affineComp_inv_affineComp (r := 1) one_ne_zero (0 : Space d) g'
    rw [HigherDimLQGMetric.affineComp_affineComp] at h2
    simpa only [inv_one, mul_one, smul_zero, neg_zero, add_zero] using h2
  rw [pinF_def, h, B5.addF_addF]; rfl

variable [NeZero d] {K : NoiseKernel d}

/-- the tail of `G` on a bounded set, with a prescribed probability -/
theorem exists_G_bound (hd : 2 ≤ d) {F : Set (Space d)} (hF : Bornology.IsBounded F) {q : ℝ} (hq : 0 < q) : ∃ M : ℝ, 0 ≤ M ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), Off P q fun ω => ∀ x ∈ F, |S.G ω x| ≤ M := by
  obtain ⟨c, C, hc, hC, h⟩ := A2.G_tail K hd hF
  have h1 : Tendsto (fun u : ℝ => C * Real.exp (-c * u ^ 2)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun u : ℝ => -c * u ^ 2) atTop atBot := (tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.2 hc)
    simpa using (Real.tendsto_exp_atBot.comp h2).const_mul C
  obtain ⟨M, hM, hM0⟩ := ((h1.eventually_lt_const hq).and (eventually_ge_atTop 0)).exists
  refine ⟨M, hM0, fun S => (measure_mono fun ω hω => ?_).trans ((h S M hM0).trans (ENNReal.ofReal_le_ofReal hM.le))⟩
  simp only [mem_ofPred_eq, not_forall, not_le] at hω
  obtain ⟨x, hx, h⟩ := hω
  exact ⟨x, hx, h⟩

theorem main_of (hB2 : StB2 d K) (hB5 : StB5 d K) (hB7 : StB7 d K) : StB9 d K := fun hd => by
  obtain ⟨pm, hpm, H⟩ := base_X hB2 hB5 hd
  refine ⟨pm, hpm, fun χ D a b hD ha hab => ⟨cI d, cI_pos d, fun σ b₁' b₁ b₂ b₂' h1 h2 h3 h4 η V hV hoV hηV ζ p' θ hζ hp' hθ hθ1 => ?_⟩⟩
  have hb : 0 < b := ha.trans_le hab
  set a₁ : ℝ := (b₁' + b₁) / 2 with ha₁
  set a₂ : ℝ := (b₂ + b₂') / 2 with ha₂
  have u1 : b₁' < a₁ := by linarith
  have u2 : a₁ < b₁ := by linarith
  have u3 : b₂ < a₂ := by linarith
  have u4 : a₂ < b₂' := by linarith
  let F : Closeds (Space d) := ⟨cband σ 0 1 a₁ a₂, isClosed_cband σ 0 1 a₁ a₂⟩
  have hFc : IsCompact (F : Set (Space d)) := isCompact_cband σ (h1.trans u1) (by linarith)
  have hbF : cband σ 0 1 b₁ b₂ ⊆ (F : Set (Space d)) := cband_subset σ u2.le u3.le
  have hFo : (F : Set (Space d)) ⊆ oband σ 0 1 b₁' b₂' := cband_subset_oband σ u1 u4
  have hηc : IsCompact (tsupport η.toFun) := η.toFun.hasCompactSupport
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, (F : Set (Space d)) ∪ tsupport η.toFun ⊆ Metric.closedBall 0 R₀ := (hFc.union hηc).isBounded.subset_closedBall 0
  set q : ℝ := p' / 4 with hq
  have hq0 : 0 < q := by positivity
  obtain ⟨Ω₀, _, _, P₀, _, S₀, -⟩ := A2.exists_noise hd K
  obtain ⟨M₁, hM₁, hG⟩ := exists_G_bound (K := K) hd (Metric.isBounded_closedBall (x := (0 : Space d)) (r := R₀)) hq0
  have hw₀ : IsWholeSpaceField S₀.h P₀ := (A2.isSpherePinnedField_h hd S₀).field
  obtain ⟨M₂, hM₂, hm⟩ := exists_tight (P := P₀) (X := fun ω => pinM η (S₀.h ω) 0 1) ((A4.measurable_pinM η 0 1).comp (ST.isAdmissible_of_field hw₀).1) hq0
  set M : ℝ := 2 * max M₁ M₂ with hMd
  have hM0 : 0 ≤ M := by have := hM₁.trans (le_max_left M₁ M₂); positivity
  set e : ℝ := Real.exp (b * M) with he
  have he0 : 0 < e := Real.exp_pos _
  have he1 : 1 ≤ e := Real.one_le_exp (by positivity)
  obtain ⟨B₁, b₀₁, hB₁, hb₀₁, hbase⟩ := H b (|χ a| + √(2 * d) * (b - a)) σ a₁ b₁ b₂ a₂ ((e ^ 2)⁻¹ * ((e ^ 2)⁻¹ * ζ)) q θ (h1.trans h2) u2 h3 u3 (by positivity) hq0 hθ hθ1
  refine ⟨e * (e * B₁), e⁻¹ * (e⁻¹ * b₀₁), by positivity, by positivity, fun β T T' R R' hβ0 hβ1 hT hT' {Ω _} P _ g z r hr hg => ?_⟩
  have hsub : ∀ t ∈ T ∪ T', t ∈ Icc a b := fun t ht => ht.elim (fun h => hT.subset h) fun h => hT'.subset h
  have h0 : ∀ t ∈ T ∪ T', 0 < t ∧ t ≤ b := fun t ht => ⟨ha.trans_le (hsub t ht).1, (hsub t ht).2⟩
  have h0' : ∀ t ∈ T ∪ T', 0 < t := fun t ht => (h0 t ht).1
  -- the pinned field of the fixed noise
  have s1 : Off P₀ (q + (q + q)) fun ω => Good (fun t => (D t (pinF η (S₀.h ω) 0 1)).toExtMetric) T T' (cI d) (e ^ 2 * ((e ^ 2)⁻¹ * ((e ^ 2)⁻¹ * ζ))) (e * B₁) (e⁻¹ * b₀₁) R' σ b₁ b₂ F :=
    weyl_step (F := F) (g := S₀.Hfine) hD hT.countable hT'.countable h0 hbF (ST.isAdmissible_X S₀) hM0 hq0.le (by positivity)
      (f := fun ω => S₀.G ω + ContinuousMap.const (Space d) (-pinM η (S₀.h ω) 0 1)) (fun ω => pinF_unit η (S₀.Hfine ω) (S₀.G ω))
      (((hG S₀).and hm hq0.le hq0.le).mono fun ω hω x hx => by
        have i1 := hω.1 x (hR₀ (Or.inl hx))
        have i2 := hω.2
        change |S₀.G ω x + -pinM η (S₀.h ω) 0 1| ≤ M
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg]
        linarith [le_max_left M₁ M₂, le_max_right M₁ M₂])
      (hbase χ D β T T' R' (hT.isPar hB7 hd hD ha) (hT'.isPar hB7 hd hD ha)
        (fun t ht t' ht' => by
          have := (hB7 hd χ D hD).1 t' t (h0' t' (Or.inr ht')) (h0' t ht)
          exact this) hβ0 hβ1 hT'.one_le_R hT.low hT'.low hT'.up S₀)
  have hz1 : e ^ 2 * ((e ^ 2)⁻¹ * ((e ^ 2)⁻¹ * ζ)) = (e ^ 2)⁻¹ * ζ := by field_simp
  rw [hz1] at s1
  -- every whole-space field, every place
  have s2 : ∀ {g₁ : Ω → Distr d}, IsWholeSpaceField g₁ P → ∀ (z₁ : Space d) {r₁ : ℝ}, 0 < r₁ → Off P (q + (q + q)) fun ω => Good (fun t => (D t (pinF η (g₁ ω) z₁ r₁)).toExtMetric) T T' (cI d) ((e ^ 2)⁻¹ * ζ) (e * B₁) (e⁻¹ * b₀₁) R' σ b₁ b₂ F :=
    fun {_} hg₁ z₁ {_} hr₁ => transfer hD hT.countable hT'.countable h0' hFc hbF η hw₀ hg₁ 0 z₁ one_pos hr₁ s1
  have hz2 : e ^ 2 * ((e ^ 2)⁻¹ * ζ) = ζ := by field_simp
  have hadm : IsAdmissible g P := by
    rcases hg with hg | ⟨-, S, rfl⟩
    · exact ST.isAdmissible_of_field hg
    · exact ST.isAdmissible_X S
  have s3 : Off P p' fun ω => Good (fun t => (D t (pinF η (g ω) z r)).toExtMetric) T T' (cI d) ζ (e * (e * B₁)) (e⁻¹ * (e⁻¹ * b₀₁)) R' σ b₁ b₂ F := by
    rcases hg with hg | ⟨hr1, S, rfl⟩
    · refine ((s2 hg z hr).le (by rw [hq]; linarith)).mono fun ω hω => hω.weaken ?_ ?_ ?_
      · exact mul_le_of_le_one_left hζ.le (inv_le_one_of_one_le₀ (one_le_pow₀ he1))
      · exact le_mul_of_one_le_left (by positivity) he1
      · exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ he1)
    · obtain ⟨S', hS', -⟩ := A2.exists_zoom S 0 z
      have k1 : ∀ ω, pinF η (S.Hfine ω) z r = pinF η (S'.Hfine ω) 0 r := fun ω => by
        rw [hS', Can.similar_eq (NeZero.pos d), show A2.Xk S 0 ω = S.Hfine ω from A2.Xk_zero S ω, pow_zero, pinF_shift]
      have k2 : ∀ ω, pinF η (S.Hfine ω) z r = addF (pinF η (S'.h ω) 0 r) (wt η (-S'.G ω) 0 r) := fun ω => by
        rw [k1, ← pinF_addF η _ _ 0 hr, A2.h_eq, B5.addF_addF, ContinuousMap.coe_neg, add_neg_cancel]
        congr 1
        change _ = S'.Hfine ω + HigherDimLQGMetric.ofCont 0
        rw [HigherDimLQGMetric.ofCont_zero, add_zero]
      have hw' : IsWholeSpaceField S'.h P := (A2.isSpherePinnedField_h hd S').field
      have hball : ∀ x ∈ (F : Set (Space d)) ∪ tsupport η.toFun, (0 : Space d) + r • x ∈ Metric.closedBall (0 : Space d) R₀ := fun x hx => by
        have := mem_closedBall_zero_iff.1 (hR₀ hx)
        rw [zero_add, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
        exact (mul_le_of_le_one_left (norm_nonneg x) hr1).trans this
      have k3 := weyl_step (F := F) (g := fun ω => pinF η (S'.h ω) 0 r) (g' := fun ω => pinF η (S.Hfine ω) z r) hD hT.countable hT'.countable h0 hbF (A4.isAdmissible_pinF η 0 hr (ST.isAdmissible_of_field hw')) hM0 (by positivity) hq0.le
        (f := fun ω => wt η (-S'.G ω) 0 r) k2
        ((hG S').mono fun ω hω x hx => by
          have k4 : ∀ y ∈ (F : Set (Space d)) ∪ tsupport η.toFun, |(-S'.G ω) (0 + r • y)| ≤ max M₁ M₂ := fun y hy => by
            rw [ContinuousMap.neg_apply, abs_neg]; exact (hω _ (hball y hy)).trans (le_max_left _ _)
          exact abs_wt_le (fun y hy => k4 y (Or.inl hy)) (fun y hy => k4 y (Or.inr hy)) x hx) (s2 hw' 0 hr)
      rw [← he, hz2] at k3
      exact k3.le (by rw [hq]; linarith)
  refine ⟨{ω | Good (fun t => (D t (pinF η (g ω) z r)).toExtMetric) T T' (cI d) ζ (e * (e * B₁)) (e⁻¹ * (e⁻¹ * b₀₁)) R' σ b₁ b₂ F}, good_local hD hT.countable hT'.countable h0' hFc hbF hV (hFo.trans hoV) hηV hadm z hr, s3, ?_⟩
  filter_upwards [ae_unit hD (hT.countable.union hT'.countable) h0' hadm η z hr] with ω h5 h6
  exact Good.bandGood h6 hr (fun t => unitS_pos η χ t (g ω) z hr) h5 hFo

/-- **`StB9` (Lemma 2.3, (8.3))** -/
theorem main (K : NoiseKernel d) : StB9 d K :=
  have h5 : StB5 d K := B5.main (B3.main K)
  main_of (B2.main (B1.main K)) h5 (B7.main h5 (B6.main h5))

end ChargeContinuity.B9
