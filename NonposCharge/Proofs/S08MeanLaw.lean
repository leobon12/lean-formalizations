import NonposCharge.Proofs.S08MeanMas


/-!
# Proposition 8.5 (`prop:conc`), part 9: a white noise with given coordinates

`isWhiteNoise_W2`: `W + ⟨·, V x - V ξ⟩` is a white noise on `ℝ^N × Ω`, `ξ_i = W(e_i)`; its coordinates are `x`. `measure_ext_eval`: a law on `ℝ^N × Fld d` is determined by the coordinates.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs.Mean

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}

/-- the coordinates `ξ_i = W(e_i)` -/
def xi (W : WhiteNoiseIndex d → Ω → ℝ) (e : Fin N → WhiteNoiseIndex d) (ω : Ω) : GSpace N := WithLp.toLp 2 fun i => W (e i) ω

theorem measurable_xi {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (e : Fin N → WhiteNoiseIndex d) : Measurable (xi W e) :=
  (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => hW.measurable (e i))

/-- the noise with coordinates `x` -/
def W2 (W : WhiteNoiseIndex d → Ω → ℝ) (e : Fin N → WhiteNoiseIndex d) (f : WhiteNoiseIndex d) (p : GSpace N × Ω) : ℝ :=
  W f p.2 + ⟪f, Vb e p.1⟫ - ⟪f, Vb e (xi W e p.2)⟫

theorem inner_Vb (e : Fin N → WhiteNoiseIndex d) (g : WhiteNoiseIndex d) (x : GSpace N) : ⟪g, Vb e x⟫ = ∑ i, x i * ⟪g, e i⟫ := by
  simp only [Vb_apply, inner_sum, real_inner_smul_right]

theorem isWhiteNoise_W2 {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) {e : Fin N → WhiteNoiseIndex d} (he : Orthonormal ℝ e) :
    IsWhiteNoise ((stdGaussian (GSpace N)).prod P) (W2 W e) := by
  have := hW.isProbabilityMeasure
  have hm : ∀ f, Measurable (W2 W e f) := fun f =>
    (((hW.measurable f).comp measurable_snd).add ((continuous_const.inner (Vb e).continuous).measurable.comp measurable_fst)).sub
      ((continuous_const.inner (Vb e).continuous).measurable.comp ((measurable_xi hW e).comp measurable_snd))
  refine ⟨hm, fun {ι} _ f c => ?_⟩
  set g := ∑ i, c i • f i with hg
  set b : GSpace N := WithLp.toLp 2 fun i => ⟪g, e i⟫ with hb
  set g' := ∑ i, ⟪g, e i⟫ • e i with hg'
  have hbx : ∀ x, ⟪g, Vb e x⟫ = ⟪b, x⟫ := fun x => by
    rw [inner_Vb, PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ => by simp [hb]
  have h1 : (fun p : GSpace N × Ω => ∑ i, c i * W2 W e (f i) p) =ᵐ[(stdGaussian (GSpace N)).prod P] (fun p => ⟪b, p.1⟫) + fun p => W (g - g') p.2 := by
    have h2 : ∀ᵐ ω ∂P, ∑ i, c i * W (f i) ω - ⟪b, xi W e ω⟫ = W (g - g') ω := by
      filter_upwards [hW.sum_smul_ae f c, hW.sub_ae g g', hW.sum_smul_ae e fun i => ⟪g, e i⟫] with ω h3 h4 h5
      rw [h4, ← h3, h5, PiLp.inner_apply]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by simp [hb, xi, mul_comm]
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae h2] with p hp
    rw [Pi.add_apply, ← hp, ← hbx, ← hbx]
    simp only [W2, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, hg, sum_inner, real_inner_smul_left]
    ring
  have hL1 : HasLaw (fun p : GSpace N × Ω => ⟪b, p.1⟫) (gaussianReal 0 (‖b‖ ^ 2).toNNReal) ((stdGaussian (GSpace N)).prod P) := by
    refine ⟨((continuous_const.inner continuous_id).measurable.comp measurable_fst).aemeasurable, ?_⟩
    have h2 : (fun p : GSpace N × Ω => ⟪b, p.1⟫) = (innerSL ℝ b : GSpace N →L[ℝ] ℝ) ∘ Prod.fst := rfl
    rw [h2, ← Measure.map_map (innerSL ℝ b : GSpace N →L[ℝ] ℝ).continuous.measurable measurable_fst, Measure.map_fst_prod, measure_univ, one_smul,
      IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm]
  have hL2 : HasLaw (fun p : GSpace N × Ω => W (g - g') p.2) (gaussianReal 0 (‖g - g'‖ ^ 2).toNNReal) ((stdGaussian (GSpace N)).prod P) := by
    refine ⟨((hW.measurable _).comp measurable_snd).aemeasurable, ?_⟩
    have h2 : (fun p : GSpace N × Ω => W (g - g') p.2) = W (g - g') ∘ Prod.snd := rfl
    rw [h2, ← Measure.map_map (hW.measurable _) measurable_snd, Measure.map_snd_prod, measure_univ, one_smul, (hW.hasLaw_single _).map_eq]
  have hind : IndepFun (fun p : GSpace N × Ω => ⟪b, p.1⟫) (fun p : GSpace N × Ω => W (g - g') p.2) ((stdGaussian (GSpace N)).prod P) :=
    indepFun_prod (X := fun x : GSpace N => ⟪b, x⟫) (continuous_const.inner continuous_id).measurable (hW.measurable _)
  have hsum := gaussianReal_add_gaussianReal_of_indepFun hind hL1 hL2
  refine ⟨(Finset.measurable_fun_sum _ fun i _ => (hm (f i)).const_mul _).aemeasurable, ?_⟩
  rw [Measure.map_congr h1, hsum, add_zero, ← Real.toNNReal_add (sq_nonneg _) (sq_nonneg _)]
  congr 2
  have e1 : ⟪g, g'⟫ = ‖b‖ ^ 2 := by
    rw [hg', inner_sum, EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_right, hb]; simp [sq]
  have e2 : ‖g'‖ ^ 2 = ‖b‖ ^ 2 := by
    rw [hg', ← real_inner_self_eq_norm_sq, he.inner_sum, EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun i _ => by simp [hb, sq]
  rw [norm_sub_sq_real, e1, e2]; ring

/-- Measures on `X × Fld d` are determined by the coordinates. -/
theorem measure_ext_eval {T : Type*} {μ ν : Measure (GSpace N × Fld d)} (Φ : GSpace N × Fld d → T → ℝ) (hΦ : Measurable Φ)
    (h1 : ∀ i, ∃ t, ∀ p, p.1 i = Φ p t) (h2 : ∀ (j : ℕ) (y : Space d), ∃ t, ∀ p, p.2 j y = Φ p t) (h : μ.map Φ = ν.map Φ) : μ = ν := by
  have hle : (inferInstance : MeasurableSpace (GSpace N × Fld d)) ≤ MeasurableSpace.comap Φ MeasurableSpace.pi := by
    have hev : ∀ t, @Measurable _ _ (MeasurableSpace.comap Φ MeasurableSpace.pi) _ fun p => Φ p t := fun t =>
      (measurable_pi_apply t).comp (comap_measurable Φ)
    have a1 : @Measurable _ _ (MeasurableSpace.comap Φ MeasurableSpace.pi) _ (Prod.fst : GSpace N × Fld d → GSpace N) := by
      have a3 : @Measurable _ _ (MeasurableSpace.comap Φ MeasurableSpace.pi) _ fun p : GSpace N × Fld d => WithLp.ofLp p.1 := by
        refine @measurable_pi_iff _ _ _ (_) _ _ |>.2 fun i => ?_
        obtain ⟨t, ht⟩ := h1 i
        have : (fun p : GSpace N × Fld d => p.1 i) = fun p => Φ p t := funext ht
        exact this ▸ hev t
      exact (WithLp.measurable_toLp 2 (Fin N → ℝ)).comp a3
    have a2 : @Measurable _ _ (MeasurableSpace.comap Φ MeasurableSpace.pi) _ (Prod.snd : GSpace N × Fld d → Fld d) := by
      refine @measurable_pi_iff _ _ _ (_) _ _ |>.2 fun j => ?_
      refine @ContinuousMap.measurable_iff_eval _ _ _ _ _ _ _ _ _ _ _ (_) _ |>.2 fun y => ?_
      obtain ⟨t, ht⟩ := h2 j y
      have : (fun p : GSpace N × Fld d => p.2 j y) = fun p => Φ p t := funext ht
      exact this ▸ hev t
    exact sup_le a1.comap_le a2.comap_le
  ext s hs
  obtain ⟨T', hT', rfl⟩ := hle s hs
  rw [← Measure.map_apply hΦ hT', h, Measure.map_apply hΦ hT']

end NonposCharge.Proofs.Mean
