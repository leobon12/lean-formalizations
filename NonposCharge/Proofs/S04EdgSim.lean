import NonposCharge.Proofs.S04EdgLoc

/-!
# Lemma 4.7 (`lem:edges`): the similarity which reduces level `k` to level `0`

`exists_scaled_setup`: on the same probability space there is a setup `S'` with `H_{k+j,t}(z + 2^{-k} y) = H'_{j,t-k}(y)` almost surely, `j ≤ 1`, whose noise generates no more than the noise of
`S`. `hasLaw_scaled`: conditional laws given the noise go over to the rescaled points.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Function
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S04Edg

variable {d : ℕ}

theorem wnsComplete_mono {Ω : Type*} {m₁ m₂ : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω} (h : m₁ ≤ m₂) :
    wnsComplete m₁ P ≤ wnsComplete m₂ P := fun _ hA => ⟨hA.1, hA.2.choose, h _ hA.2.choose_spec.1, hA.2.choose_spec.2⟩

/-- `σ(W ∘ T) ⊆ σ(W)`. -/
theorem noiseSigma_comp_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (W : WhiteNoiseIndex d → Ω → ℝ) (T : WhiteNoiseIndex d → WhiteNoiseIndex d) :
    noiseBlockSigma P (fun v => W (T v)) univ ≤ noiseBlockSigma P W univ := by
  refine wnsComplete_mono (Measurable.comap_le ?_)
  refine @Measurable.of_eval _ _ _ (MeasurableSpace.comap _ _) _ _ fun v => ?_
  have hv : T v ∈ supportedNoiseVectors (univ : Set (ℝ × Space d)) := 
    (Eventually.of_forall fun p hp => (hp (mem_univ p)).elim : ∀ᵐ p ∂(volume : Measure (ℝ × Space d)), p ∉ (univ : Set (ℝ × Space d)) → (T v : ℝ × Space d → ℝ) p = 0)
  exact (measurable_pi_apply (⟨_, hv⟩ : supportedNoiseVectors (univ : Set (ℝ × Space d)))).comp (comap_measurable (fullNoiseRestriction W univ))

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem exists_scaled_setup (S : Setup K P) (k : ℕ) (t : ℝ≥0) (z : Space d) :
    ∃ S' : Setup K P, noiseBlockSigma P S'.W univ ≤ noiseBlockSigma P S.W univ ∧
      ∀ j : ℕ, ((k + j : ℕ) : ℝ≥0) ≤ t → ∀ᵐ ω ∂P, ∀ y, S.H (k + j : ℕ) t (z + (2 : ℝ) ^ (-(k : ℝ)) • y) ω = S'.H j (t - k : ℝ≥0) y ω := by
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  obtain ⟨S', hS'⟩ := Setup.exists_setup (S.whiteNoise.comp_simL2 O z (scale_pos (-(k : ℝ)))) K
  refine ⟨S', by rw [hS']; exact noiseSigma_comp_le S.W _, fun j hj => ?_⟩
  have hj' : (((k + j : ℕ) : ℝ)) ≤ t := by exact_mod_cast hj
  have hkt : (k : ℝ≥0) ≤ t := le_trans (by exact_mod_cast Nat.le_add_right k j) hj
  have hc : ((t - k : ℝ≥0) : ℝ) = t - k := by rw [NNReal.coe_sub hkt, NNReal.coe_natCast]
  have h1 := (S.band_le hj').comp_sim K.2 O z (scale_pos (-(k : ℝ))) (scale_pos _)
  have h2 := S'.band_le (s := j) (t := (t - k : ℝ≥0)) (by rw [hc]; push_cast at hj'; linarith)
  have e1 : (2 : ℝ) ^ (-((t - k : ℝ≥0) : ℝ)) = (2 : ℝ) ^ (-(t : ℝ)) / (2 : ℝ) ^ (-(k : ℝ)) := by rw [hc, ← Real.rpow_sub two_pos]; congr 1; ring
  have e2 : (2 : ℝ) ^ (-(j : ℝ)) = (2 : ℝ) ^ (-((k + j : ℕ) : ℝ)) / (2 : ℝ) ^ (-(k : ℝ)) := by
    rw [← Real.rpow_sub two_pos]; congr 1; push_cast; ring
  rw [e1, e2, hS'] at h2
  filter_upwards [h1.ae_eq_forall h2] with ω h y
  exact h y

/-- The rescaling `x ↦ r⁻¹ (x - z)`. -/
def resc (z : Space d) (r : ℝ) (x : Space d) : Space d := r⁻¹ • (x - z)

omit [NeZero d] in
theorem measurable_resc (z : Space d) (r : ℝ) : Measurable (resc z r) := (measurable_id.sub_const z).const_smul r⁻¹

omit [NeZero d] in
theorem resc_inv (z : Space d) {r : ℝ} (hr : 0 < r) (x : Space d) : z + r • resc z r x = x := by
  rw [resc, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]

omit [NeZero d] in
theorem resc_sub (z : Space d) (r : ℝ) (x y : Space d) : resc z r x - resc z r y = r⁻¹ • (x - y) := by
  rw [resc, resc, ← smul_sub, sub_sub_sub_cancel_right]

omit [NeZero d] in
theorem resc_preimage_ball (z c : Space d) {r ρ : ℝ} (hr : 0 < r) :
    resc z r ⁻¹' Metric.closedBall (resc z r c) ρ = Metric.closedBall c (ρ * r) := by
  ext x
  rw [mem_preimage, mem_closedBall_iff_norm, mem_closedBall_iff_norm, resc_sub, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr, mul_comm r ρ]

omit [NeZero d] in
/-- The image of `g dx` under the rescaling. -/
theorem map_resc_withDensity (z : Space d) {r : ℝ} (hr : 0 < r) {g g' : Space d → ℝ≥0∞} (hg : Measurable g') (h : ∀ y, g (z + r • y) = g' y) :
    (volume.withDensity g).map (resc z r) = ENNReal.ofReal (r ^ d) • volume.withDensity g' := by
  have hm := measurable_resc z r
  have hmap : (volume : Measure (Space d)).map (resc z r) = ENNReal.ofReal (r ^ d) • volume := by
    have h1 := Measure.map_addHaar_smul (volume : Measure (Space d)) (inv_pos.2 hr).ne'
    rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity), inv_pow, inv_inv] at h1
    have h2 : resc z r = (fun y => r⁻¹ • y) ∘ fun x => x - z := rfl
    rw [h2, ← Measure.map_map (measurable_const_smul r⁻¹) (measurable_sub_const z), (measurePreserving_sub_right volume z).map_eq]
    exact h1
  ext A hA
  have hgg : g = fun x => g' (resc z r x) := funext fun x => by rw [← h, resc_inv z hr]
  rw [Measure.map_apply hm hA, withDensity_apply _ (hm hA), hgg, ← setLIntegral_map hA hg hm, hmap, Measure.restrict_smul, lintegral_smul_measure,
    Measure.smul_apply, withDensity_apply _ hA]

theorem cond_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β} (hf : Measurable f) {c : ℝ≥0∞} (h0 : c ≠ 0)
    (ht : c ≠ ∞) (h : μ.map f = c • ν) {B : Set β} (hB : MeasurableSet B) :
    (ProbabilityTheory.cond μ (f ⁻¹' B)).map f = ProbabilityTheory.cond ν B := by
  have h1 : μ (f ⁻¹' B) = c * ν B := by rw [← Measure.map_apply hf hB, h, Measure.smul_apply, smul_eq_mul]
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.map_smul _ hf.aemeasurable, ← Measure.restrict_map hf hB, h, h1, Measure.restrict_smul, smul_smul,
    ENNReal.mul_inv (Or.inl h0) (Or.inl ht), mul_right_comm, ENNReal.inv_mul_cancel h0 ht, one_mul]

/-- The normalized restriction of `μ_t^{(k+j)}` to a ball, rescaled, is the one of `μ'^{(j)}_{t-k}`. -/
theorem cond_mu_scaled (S S' : Setup K P) (ξ : ℝ) {k j : ℕ} {t : ℝ≥0} (hj : ((k + j : ℕ) : ℝ≥0) ≤ t) {z : Space d} {ω : Ω}
    (h : ∀ y, S.H (k + j : ℕ) t (z + (2 : ℝ) ^ (-(k : ℝ)) • y) ω = S'.H j (t - k : ℝ≥0) y ω) (c : Space d) :
    (ProbabilityTheory.cond (S.mu ξ (k + j) t ω) (Metric.closedBall c (rhoZero * (2 : ℝ) ^ (-((k + j : ℕ) : ℝ))))).map (resc z ((2 : ℝ) ^ (-(k : ℝ)))) =
      ProbabilityTheory.cond (S'.mu ξ j (t - k) ω) (Metric.closedBall (resc z ((2 : ℝ) ^ (-(k : ℝ))) c) (rhoZero * (2 : ℝ) ^ (-(j : ℝ)))) := by
  have hr := scale_pos (-(k : ℝ))
  have hkt : (k : ℝ≥0) ≤ t := le_trans (by exact_mod_cast Nat.le_add_right k j) hj
  have hc : ((t - k : ℝ≥0) : ℝ) = t - k := by rw [NNReal.coe_sub hkt, NNReal.coe_natCast]
  have hj' : (((k + j : ℕ) : ℝ)) ≤ t := by exact_mod_cast hj
  have hjt : (j : ℝ) ≤ (t - k : ℝ≥0) := by rw [hc]; push_cast at hj'; linarith
  have e : rhoZero * (2 : ℝ) ^ (-((k + j : ℕ) : ℝ)) = rhoZero * (2 : ℝ) ^ (-(j : ℝ)) * (2 : ℝ) ^ (-(k : ℝ)) := by
    rw [mul_assoc, ← Real.rpow_add two_pos]; congr 2; push_cast; ring
  rw [e, ← resc_preimage_ball z c hr]
  refine cond_map (measurable_resc z _) (c := ENNReal.ofReal (((2 : ℝ) ^ (-(k : ℝ))) ^ d)) (ENNReal.ofReal_pos.2 (pow_pos hr d)).ne' ENNReal.ofReal_ne_top ?_
    Metric.isClosed_closedBall.measurableSet
  refine map_resc_withDensity z hr (measurable_mu_weight S' ξ _ hjt ω) fun y => ?_
  rw [h y, hc]; push_cast; congr 3; ring

/-- Conditional laws given the noise under the rescaling. -/
theorem hasLaw_scaled (S S' : Setup K P) (hσ : noiseBlockSigma P S'.W univ ≤ noiseBlockSigma P S.W univ) {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {f : E → F} (hf : Measurable f) {Z : Ω → E} {ν : Ω → Measure E} {ν' : Ω → Measure F} (hZ : S.HasLawGivenNoise Z ν) (h : ∀ᵐ ω ∂P, (ν ω).map f = ν' ω) :
    S'.HasLawGivenNoise (fun ω => f (Z ω)) ν' := by
  intro G hG
  have hG' : Measurable[(noiseBlockSigma P S'.W univ).prod inferInstance] G := hG
  have hsec : ∀ ω, Measurable fun z => G (ω, z) := fun ω =>
    hG'.comp (@measurable_prodMk_left Ω F (noiseBlockSigma P S'.W univ) _ ω)
  have h1 := hZ (fun p => G (p.1, f p.2)) (hG'.comp ((@measurable_fst Ω E (noiseBlockSigma P S.W univ) _).mono le_rfl hσ |>.prodMk
    (hf.comp (@measurable_snd Ω E (noiseBlockSigma P S.W univ) _))))
  refine h1.trans (lintegral_congr_ae ?_)
  filter_upwards [h] with ω hω
  rw [← hω, lintegral_map (hsec ω) hf]

end NonposCharge.Proofs.S04Edg
