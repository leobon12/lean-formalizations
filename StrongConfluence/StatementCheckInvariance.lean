import StrongConfluence.StatementGeodesic

/-!
# The conclusion does not depend on the pin, nor on the model of the completion; it is not void

* `StronglyConfluent.of_equiv`: invariance under bijections which multiply all distances by one factor `c > 0`.
* `HasStrongConfluence.of_smul`: if `D' = c D`, `0 < c < ∞`, the predicate for `D` gives the one for `D'`. We allow the pinning density to change, which only rescales all lengths by the same positive number.
* `not_stronglyConfluent_plane`: the Euclidean plane does not have this property (parallel segments).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open PositiveQMetric
open scoped ENNReal

namespace StrongConfluence.Geo

section Equiv
variable {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]

theorem edist_symm (e : X ≃ Y) {c : ℝ} (hc : 0 < c) (he : ∀ x x', edist (e x) (e x') = ENNReal.ofReal c * edist x x') (y y' : Y) :
    edist (e.symm y) (e.symm y') = ENNReal.ofReal c⁻¹ * edist y y' := by
  have h := he (e.symm y) (e.symm y')
  rw [e.apply_symm_apply, e.apply_symm_apply] at h
  rw [h, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 hc).le, inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]

theorem image_equiv (e : X ≃ Y) {c : ℝ} (hc : 0 < c) (he : ∀ x x', edist (e x) (e x') = ENNReal.ofReal c * edist x x') {P : Set X} {x y : X} (h : IsGeodesicImage P x y) :
    IsGeodesicImage (e '' P) (e x) (e y) := by
  obtain ⟨L, γ, hL, rfl, rfl, hi, rfl⟩ := h
  have hm : ∀ t ∈ Icc 0 (c * L), c⁻¹ * t ∈ Icc 0 L := fun t ht => ⟨mul_nonneg (inv_pos.2 hc).le ht.1, by rw [inv_mul_le_iff₀ hc]; exact ht.2⟩
  refine ⟨c * L, fun t => e (γ (c⁻¹ * t)), mul_nonneg hc.le hL, by simp, by simp [hc.ne'], fun s hs t ht => ?_, ?_⟩
  · rw [he, hi _ (hm s hs) _ (hm t ht), ← ENNReal.ofReal_mul hc.le, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hc), mul_inv_cancel_left₀ hc.ne']
  · ext z; constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨c * t, ⟨mul_nonneg hc.le ht.1, mul_le_mul_of_nonneg_left ht.2 hc.le⟩, by simp [hc.ne']⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨_, ⟨_, hm t ht, rfl⟩, rfl⟩

theorem hausdorffEDist_image (e : X ≃ Y) {c : ℝ} (hc : 0 < c) (he : ∀ x x', edist (e x) (e x') = ENNReal.ofReal c * edist x x') (s t : Set X) :
    Metric.hausdorffEDist (e '' s) (e '' t) = ENNReal.ofReal c * Metric.hausdorffEDist s t := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  have h : ∀ (x : X) (u : Set X), Metric.infEDist (e x) (e '' u) = ENNReal.ofReal c * Metric.infEDist x u := fun x u => by
    simp only [Metric.infEDist, iInf_image, he, ENNReal.mul_iInf_of_ne hc0 ENNReal.ofReal_ne_top]
  simp only [Metric.hausdorffEDist_def, iSup_image, h, ← ENNReal.mul_iSup]
  exact (Monotone.map_max (f := fun a => ENNReal.ofReal c * a) fun _ _ hab => mul_le_mul_right hab _).symm

theorem _root_.StrongConfluence.StronglyConfluent.of_equiv (hX : StronglyConfluent X) (e : X ≃ Y) {c : ℝ} (hc : 0 < c) (he : ∀ x x', edist (e x) (e x') = ENNReal.ofReal c * edist x x') :
    StronglyConfluent Y := by
  intro x y P Pn hxy hP hPn hlim ε hε
  have hs := edist_symm e hc he
  have hc' := inv_pos.2 hc
  have h1 : Tendsto (fun n => Metric.hausdorffEDist (e.symm '' Pn n) (e.symm '' P)) atTop (𝓝 0) := by
    simp only [hausdorffEDist_image e.symm hc' hs]
    simpa using ENNReal.Tendsto.const_mul hlim (Or.inr ENNReal.ofReal_ne_top)
  filter_upwards [hX _ _ _ _ (e.symm.injective.ne hxy) (image_equiv e.symm hc' hs hP) (fun n => by obtain ⟨u, v, h⟩ := hPn n; exact ⟨_, _, image_equiv e.symm hc' hs h⟩) h1 (c⁻¹ * ε)
    (mul_pos hc' hε)] with n hn z hz
  have hz' : e.symm z ∈ symmDiff (e.symm '' Pn n) (e.symm '' P) := by
    rw [← image_symmDiff e.symm.injective]; exact mem_image_of_mem _ hz
  have hb : ∀ w : Y, e.symm z ∈ Metric.eball (e.symm w) (ENNReal.ofReal (c⁻¹ * ε)) → z ∈ Metric.eball w (ENNReal.ofReal ε) := fun w hw => by
    rw [Metric.mem_eball, hs, ENNReal.ofReal_mul hc'.le] at hw
    exact (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.2 hc').ne' ENNReal.ofReal_ne_top).1 hw
  exact (hn hz').imp (hb x) (hb y)

end Equiv

/-- The same for completions. -/
theorem completion_of_equiv {A B : Type*} [MetricSpace A] [MetricSpace B] (i : A ≃ B) {c : ℝ} (hc : 0 < c) (hi : ∀ a b, dist (i a) (i b) = c * dist a b)
    (h : StronglyConfluent (UniformSpace.Completion A)) : StronglyConfluent (UniformSpace.Completion B) := by
  have hi' : ∀ a b, dist (i.symm a) (i.symm b) = c⁻¹ * dist a b := fun a b => by
    have := hi (i.symm a) (i.symm b)
    rw [i.apply_symm_apply, i.apply_symm_apply] at this
    rw [this, inv_mul_cancel_left₀ hc.ne']
  have h1 : LipschitzWith c.toNNReal i := LipschitzWith.of_dist_le_mul fun a b => by rw [Real.coe_toNNReal _ hc.le, hi]
  have h2 : LipschitzWith c⁻¹.toNNReal i.symm := LipschitzWith.of_dist_le_mul fun a b => by rw [Real.coe_toNNReal _ (inv_pos.2 hc).le, hi']
  let u : A ≃ᵤ B := ⟨i, h1.uniformContinuous, h2.uniformContinuous⟩
  let E := UniformSpace.Completion.mapEquiv u
  refine h.of_equiv E.toEquiv hc fun x y => ?_
  have hd : dist (UniformSpace.Completion.map i x) (UniformSpace.Completion.map i y) = c * dist x y := by
    refine UniformSpace.Completion.induction_on₂ x y (isClosed_eq ?_ (by fun_prop)) fun a b => ?_
    · exact (UniformSpace.Completion.continuous_map.comp continuous_fst).dist (UniformSpace.Completion.continuous_map.comp continuous_snd)
    · rw [UniformSpace.Completion.map_coe h1.uniformContinuous, UniformSpace.Completion.map_coe h1.uniformContinuous, UniformSpace.Completion.dist_eq, UniformSpace.Completion.dist_eq, hi]
  change edist (UniformSpace.Completion.map i x) (UniformSpace.Completion.map i y) = _
  rw [edist_dist, hd, ENNReal.ofReal_mul hc.le, ← edist_dist]

section Smul
variable {α : Type*} {D D' : ExtMetric α}

theorem lt_top_smul {c : ℝ} (hc : 0 < c) (h : ∀ x y, D' (x, y) = ENNReal.ofReal c * D (x, y)) (x y : α) : D' (x, y) < ∞ ↔ D (x, y) < ∞ := by
  have h0 := (ENNReal.ofReal_pos.2 hc).ne'
  rw [h, lt_top_iff_ne_top, lt_top_iff_ne_top, Ne, Ne, ENNReal.mul_eq_top]
  simp [h0]

/-- **The conclusion is invariant under one factor `c ∈ (0,∞)`**, for the space and for the completion. -/
theorem _root_.StrongConfluence.HasStrongConfluence.of_smul {c : ℝ} (hc : 0 < c) (h : ∀ x y, D' (x, y) = ENNReal.ofReal c * D (x, y)) (H : HasStrongConfluence D) : HasStrongConfluence D' := by
  have ht := lt_top_smul hc h
  refine ⟨H.space.of_equiv (Equiv.refl α : D.Space ≃ D'.Space) hc fun x y => h x y, fun x₀ hx₀ => ?_⟩
  have h2 : x₀ ∈ finitePoints D := by obtain ⟨y, hy, hf⟩ := hx₀; exact ⟨y, hy, (ht _ _).1 hf⟩
  let _ := D.componentMetricSpace x₀
  let _ := D'.componentMetricSpace x₀
  let i : D.Component x₀ ≃ D'.Component x₀ := ⟨fun y => ⟨y.1, (ht _ _).2 y.2⟩, fun y => ⟨y.1, (ht _ _).1 y.2⟩, fun _ => rfl, fun _ => rfl⟩
  refine completion_of_equiv i hc (fun a b => ?_) (H.completion x₀ h2)
  have h3 := congrArg ENNReal.toReal (h a.1 b.1)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le] at h3
  exact h3

end Smul

/-- **The conclusion is not void**: in the Euclidean plane the segments `[0,1] + i/(n+1)` converge to `[0,1]` and do not meet it. -/
theorem not_stronglyConfluent_plane : ¬ StronglyConfluent ℂ := by
  intro h
  have hg : ∀ w : ℂ, IsGeodesicImage ((fun t : ℝ => (t : ℂ) + w) '' Icc 0 1) w (1 + w) := fun w => by
    refine ⟨1, fun t => (t : ℂ) + w, zero_le_one, by simp, by simp, fun s _ t _ => ?_, rfl⟩
    rw [edist_dist, dist_add_right, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  let w : ℕ → ℂ := fun n => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I
  have hw : ∀ n, ‖w n‖ = 1 / ((n : ℝ) + 1) := fun n => by
    simp only [w, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_pos (by positivity)
  have hlim : Tendsto (fun n => Metric.hausdorffEDist ((fun t : ℝ => (t : ℂ) + w n) '' Icc 0 1) ((fun t : ℝ => (t : ℂ) + 0) '' Icc 0 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun n => ?_
    refine Metric.hausdorffEDist_le_of_mem_edist ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨_, ⟨t, ht, rfl⟩, by rw [edist_dist, dist_eq_norm]; simp [hw]⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨_, ⟨t, ht, rfl⟩, by rw [edist_dist, dist_eq_norm]; simp [hw]⟩
  obtain ⟨n, hn⟩ := (h 0 (1 + 0) _ _ (by simp) (hg 0) (fun n => ⟨_, _, hg (w n)⟩) hlim (1 / 4) (by norm_num)).exists
  have hmem : ((1 / 2 : ℝ) : ℂ) ∈ symmDiff ((fun t : ℝ => (t : ℂ) + w n) '' Icc 0 1) ((fun t : ℝ => (t : ℂ) + 0) '' Icc 0 1) := by
    refine Or.inr ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩, by simp⟩, ?_⟩
    rintro ⟨t, -, ht⟩
    have h2 := congrArg Complex.im ht
    simp only [w, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add] at h2
    have h3 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact h3.ne' h2
  rcases hn hmem with h2 | h2
  · rw [Metric.mem_eball, edist_dist, ENNReal.ofReal_lt_ofReal_iff (by norm_num), dist_zero_right, Complex.norm_real] at h2
    norm_num at h2
  · rw [Metric.mem_eball, edist_dist, ENNReal.ofReal_lt_ofReal_iff (by norm_num), Complex.dist_eq, add_zero, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real] at h2
    norm_num at h2

end StrongConfluence.Geo
