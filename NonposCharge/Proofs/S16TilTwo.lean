import NonposCharge.Proofs.S16TilMesh

/-!
# Lemma 4.5 (`lem:palm`): the theorem
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- Tonelli's theorem for a weighted product. -/
theorem lintegral_weight_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [SFinite ν]
    {w₁ : α → ℝ≥0∞} {w₂ : β → ℝ≥0∞} {g : α × β → ℝ≥0∞} (h₁ : Measurable w₁) (h₂ : Measurable w₂) (hg : Measurable g) (a b : ℝ≥0∞) :
    a * ∫⁻ x, w₁ x * (b * ∫⁻ y, w₂ y * g (x, y) ∂ν) ∂μ = ∫⁻ z, w₁ z.1 * w₂ z.2 * (g z * (a * b)) ∂(μ.prod ν) := by
  have hm : Measurable fun z : α × β => w₁ z.1 * w₂ z.2 * g z := ((h₁.comp measurable_fst).mul (h₂.comp measurable_snd)).mul hg
  have e : ∀ x, w₁ x * (b * ∫⁻ y, w₂ y * g (x, y) ∂ν) = b * ∫⁻ y, w₁ x * w₂ y * g (x, y) ∂ν := fun x => by
    have hx : Measurable fun y => w₂ y * g (x, y) := h₂.mul (hg.comp measurable_prodMk_left)
    simp only [mul_assoc (w₁ x)]
    rw [lintegral_const_mul _ hx]; ring
  have hin : Measurable fun x => ∫⁻ y, w₁ x * w₂ y * g (x, y) ∂ν := hm.lintegral_prod_right'
  simp only [e]
  rw [lintegral_const_mul _ hin, ← lintegral_prod _ hm.aemeasurable, ← mul_assoc, ← lintegral_const_mul _ hm]
  exact lintegral_congr fun z => by ring

/-- Integrals over a normalized restriction of `w μ`. -/
theorem lintegral_cond_withDensity {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ] {w : α → ℝ≥0∞} (hw : Measurable w) {U : Set α}
    (hU : MeasurableSet U) {g : α → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂(ProbabilityTheory.cond (μ.withDensity w) U) = (μ.withDensity w U)⁻¹ * ∫⁻ x in U, w x * g x ∂μ := by
  rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, setLIntegral_withDensity_eq_setLIntegral_mul _ hw hg hU]
  rfl

/-- Integrals over a product of two normalized restrictions. -/
theorem lintegral_cond_prod {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ] {w₁ w₂ : α → ℝ≥0∞} (hw₁ : Measurable w₁)
    (hw₂ : Measurable w₂) {U₁ U₂ : Set α} (h₁ : MeasurableSet U₁) (h₂ : MeasurableSet U₂) (hp₁ : 0 < μ.withDensity w₁ U₁)
    (hp₂ : 0 < μ.withDensity w₂ U₂) {g : α × α → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂((ProbabilityTheory.cond (μ.withDensity w₁) U₁).prod (ProbabilityTheory.cond (μ.withDensity w₂) U₂)) =
      ∫⁻ z, w₁ z.1 * w₂ z.2 * (g z * (μ.withDensity w₁ U₁ * μ.withDensity w₂ U₂)⁻¹) ∂((μ.restrict U₁).prod (μ.restrict U₂)) := by
  have hs : SFinite (ProbabilityTheory.cond (μ.withDensity w₂) U₂) := by rw [ProbabilityTheory.cond]; infer_instance
  have hinner : Measurable fun x => ∫⁻ y in U₂, w₂ y * g (x, y) ∂μ :=
    Measurable.lintegral_prod_right' (f := fun p : α × α => w₂ p.2 * g p) ((hw₂.comp measurable_snd).mul hg)
  have h : ∀ x, ∫⁻ y, g (x, y) ∂(ProbabilityTheory.cond (μ.withDensity w₂) U₂) = (μ.withDensity w₂ U₂)⁻¹ * ∫⁻ y in U₂, w₂ y * g (x, y) ∂μ :=
    fun x => lintegral_cond_withDensity μ hw₂ h₂ (hg.comp measurable_prodMk_left)
  rw [lintegral_prod _ hg.aemeasurable, lintegral_congr h,
    lintegral_cond_withDensity μ hw₁ h₁ (hinner.const_mul _), ENNReal.mul_inv (Or.inl hp₁.ne') (Or.inr hp₂.ne')]
  exact lintegral_weight_prod _ _ hw₁ hw₂ hg _ _

theorem mu_eq_withDensity [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ξ : ℝ) {k : ℕ}
    {t : ℝ≥0} (hkt : (k : ℝ) ≤ t) (ω : Ω) :
    S.mu ξ k t ω = volume.withDensity fun x => tiltW (betaPar d ξ) (t - k) (S.bandC k t ω) x := by
  rw [Setup.mu]; congr 1; funext x; rw [tiltW, S.bandC_apply hkt]

/-- **Lemma 4.5** (`lem:palm`). -/
theorem two_point_tilting [NeZero d] (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0)
    {r u : ℝ} (hr : 0 < r) (hru : r < u) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0) (k' : ℕ),
      k' ≤ 1 → (k' : ℝ≥0) ≤ t → ∀ (c₁ c₂ : Space d) (U₁ U₂ O : Set (Space d)),
        U₁ = Metric.closedBall c₁ rhoZero → U₂ = Metric.closedBall c₂ (rhoZero * (2 : ℝ) ^ (-(k' : ℝ))) →
        (∀ x ∈ U₁, ∀ y ∈ U₂, 1 ≤ ‖x - y‖) → IsCompact O → Convex ℝ O → U₁ ∪ U₂ ⊆ O →
        ∀ X Y : Ω → Space d, Measurable X → Measurable Y →
          S.HasLawGivenNoise (fun ω => (X ω, Y ω))
            (fun ω => (ProbabilityTheory.cond (S.mu ξ 0 t ω) U₁).prod (ProbabilityTheory.cond (S.mu ξ k' t ω) U₂)) →
          momNorm P r (fun ω => weightedDistanceIn ξ (S.sharp t ω) O (X ω) (Y ω)) ≤
            ENNReal.ofReal C * ⨆ x ∈ U₁, ⨆ y ∈ U₂,
              momNorm P u (fun ω => weightedDistanceIn ξ (fun z => S.inserted ξ t x y z ω) O x y) := by
  obtain ⟨R, hR⟩ := exists_isKernelRadius K
  have hβ : 0 ≤ betaPar d ξ := (parameter_margins hd K hξ hq).2.2.1.1.le
  have hs0 : 0 < 2 * (u / (u - r)) := mul_pos two_pos (div_pos (hr.trans hru) (sub_pos.2 hru))
  obtain ⟨C₁, hC₁, hmom⟩ := exists_ball_moment hd K hξ hq hs0
  have hρ : (0 : ℝ) < rhoZero := by norm_num [rhoZero]
  set β := betaPar d ξ with hβdef
  set a₁ : ℝ := Real.exp (β ^ 2 * (Real.log (2 * R) + |Real.log 1|)) with ha₁
  set a₂ : ℝ := Real.exp (ξ * (β * Real.log 2)) ^ r with ha₂
  set a₃ : ℝ := (2 * C₁) ^ (1 / (u / (u - r))) with ha₃
  set V : ℝ := (volume (Metric.closedBall (0 : Space d) rhoZero)).toReal with hV
  have hV0 : 0 < V := ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 hρ).ne' measure_closedBall_lt_top.ne
  have hVB : volume (Metric.closedBall (0 : Space d) rhoZero) = ENNReal.ofReal V := (ENNReal.ofReal_toReal measure_closedBall_lt_top.ne).symm
  have ha₁0 : 0 < a₁ := Real.exp_pos _
  have ha₂0 : 0 < a₂ := Real.rpow_pos_of_pos (Real.exp_pos _) _
  have ha₃0 : 0 < a₃ := by positivity
  refine ⟨(a₁ * a₂ * a₃ * (V * V)) ^ (1 / r), by positivity,
    fun {Ω _ P} S t k hk hkt c₁ c₂ U₁ U₂ O hU₁ hU₂ hdist hO hOc hsub X Y _ _ hlaw => ?_⟩
  have := S.isProbabilityMeasure
  have hkt' : (k : ℝ) ≤ t := by exact_mod_cast hkt
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hk1 : (k : ℝ) ≤ 1 := by exact_mod_cast hk
  have ht0 : (0 : ℝ) ≤ t := t.coe_nonneg
  have h₁ : MeasurableSet U₁ := hU₁ ▸ Metric.isClosed_closedBall.measurableSet
  have h₂ : MeasurableSet U₂ := hU₂ ▸ Metric.isClosed_closedBall.measurableSet
  have hsub₁ := subset_union_left.trans hsub
  have hsub₂ := subset_union_right.trans hsub
  have hOi : (interior O).Nonempty :=
    ⟨c₁, interior_mono hsub₁ (hU₁ ▸ Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hρ))⟩
  set B : ℝ≥0∞ := ⨆ x ∈ U₁, ⨆ y ∈ U₂, momNorm P u (fun ω => weightedDistanceIn ξ (fun z => S.inserted ξ t x y z ω) O x y) with hB
  have hG := measurable_distG hd hξ r hO hOc hOi h₁ h₂ hsub₁ hsub₂
  set M₁ : Ω → ℝ≥0∞ := fun ω => tiltM β t (volume.restrict U₁) (S.bandC 0 t ω) with hM₁
  set M₂ : Ω → ℝ≥0∞ := fun ω => tiltM β (t - k) (volume.restrict U₂) (S.bandC k t ω) with hM₂
  have eM₁ : ∀ ω, S.mu ξ 0 t ω U₁ = M₁ ω := fun ω => by
    have h := mu_eq_tiltM S ξ (k := 0) (t := t) (by simp) ω h₁
    simpa only [Nat.cast_zero, sub_zero] using h
  have eM₂ : ∀ ω, S.mu ξ k t ω U₂ = M₂ ω := fun ω => mu_eq_tiltM S ξ hkt' ω h₂
  have hM₁m : Measurable M₁ := (measurable_tiltM_sfinite _ _ _).comp (S.measurable_bandC _ _)
  have hM₂m : Measurable M₂ := (measurable_tiltM_sfinite _ _ _).comp (S.measurable_bandC _ _)
  have hmom₁ : ∫⁻ ω, M₁ ω ^ (-(2 * (u / (u - r)))) ∂P ≤ ENNReal.ofReal C₁ := by
    have h := hmom S t 0 zero_le_one (by simp) c₁
    simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one, ← hU₁, eM₁] at h
    exact h
  have hmom₂ : ∫⁻ ω, M₂ ω ^ (-(2 * (u / (u - r)))) ∂P ≤ ENNReal.ofReal C₁ := by
    have h := hmom S t k hk hkt c₂
    simp only [← hU₂, eM₂] at h
    exact h
  -- the bound for a pair of points
  let T : Ω → Space d × Space d → ℝ≥0∞ := fun ω z => tiltW β t (S.bandC 0 t ω) z.1 * tiltW β (t - k) (S.bandC k t ω) z.2 *
    (distG ξ r O U₁ U₂ (S.bandC 0 t ω, z) * (M₁ ω * M₂ ω)⁻¹)
  have hTm : Measurable (Function.uncurry T) := by
    have hb0 : Measurable fun p : Ω × (Space d × Space d) => S.bandC 0 t p.1 := (S.measurable_bandC _ _).comp measurable_fst
    have hbk : Measurable fun p : Ω × (Space d × Space d) => S.bandC k t p.1 := (S.measurable_bandC _ _).comp measurable_fst
    exact (((measurable_tiltW_uncurry β t).comp (hb0.prodMk measurable_snd.fst)).mul
      ((measurable_tiltW_uncurry β (t - k)).comp (hbk.prodMk measurable_snd.snd))).mul
        ((hG.comp (hb0.prodMk measurable_snd)).mul ((hM₁m.mul hM₂m).comp measurable_fst).inv)
  have hpair : ∀ z ∈ U₁ ×ˢ U₂, ∫⁻ ω, T ω z ∂P ≤ ENNReal.ofReal (a₁ * a₂ * a₃) * B ^ r := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hx' : x ∈ U₁ := hx
    have hy' : y ∈ U₂ := hy
    have hcov := bandCov_le_of_dist hR S one_pos hk0 hkt' (hdist x hx' y hy')
    have hF : Measurable fun f : C(Space d, ℝ) => distG ξ r O U₁ U₂ (f, (x, y)) := hG.comp (measurable_id.prodMk measurable_const)
    have h := mesh_pair S hβ hk0 hkt' (volume.restrict U₁) (volume.restrict U₂) hcov hF
    have hD : ∀ f : C(Space d, ℝ), distG ξ r O U₁ U₂ (f, (x, y)) = weightedDistanceIn ξ f O x y ^ r := fun f => by
      simp only [distG, hx', hy', and_self, ite_true]
    set Z : Ω → ℝ≥0∞ := fun ω => weightedDistanceIn ξ (fun z => S.inserted ξ t x y z ω) O x y with hZ
    have hZm : Measurable Z := by
      have h1 := measurable_dist_sub hd hξ (U := O) (Or.inr ⟨hO.isClosed, hOc, hOi⟩) (continuous_insertion S ξ ht0 x y) (hsub₁ hx') (hsub₂ hy')
      have h2 := h1.comp (S.measurable_sharp t)
      rw [hZ, inserted_eq]; exact h2
    have hZB : momNorm P u Z ≤ B := le_iSup₂_of_le x hx' (le_iSup₂ (f := fun y (_ : y ∈ U₂) =>
      momNorm P u (fun ω => weightedDistanceIn ξ (fun z => S.inserted ξ t x y z ω) O x y)) y hy')
    refine h.trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ha₁0.le, mul_assoc, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    calc _ ≤ ∫⁻ ω, ENNReal.ofReal a₂ * (Z ω ^ r * (M₁ ω * M₂ ω)⁻¹) ∂P := by
          refine lintegral_mono fun ω => ?_
          rw [← mul_assoc]
          refine mul_le_mul' ?_ le_rfl
          rw [hD]
          refine (ENNReal.rpow_le_rpow (dist_shift_le S hξ.le hβ hk0 hk1 hkt' O x y ω) hr.le).trans_eq ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _)]
      _ = ENNReal.ofReal a₂ * ∫⁻ ω, Z ω ^ r * (M₁ ω * M₂ ω)⁻¹ ∂P := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal a₂ * (B ^ r * ENNReal.ofReal a₃) :=
          mul_le_mul' le_rfl ((holder_masses hr hru hC₁ hZm hM₁m hM₂m hmom₁ hmom₂).trans
            (mul_le_mul' (ENNReal.rpow_le_rpow hZB hr.le) le_rfl))
      _ = _ := by ring
  -- the volume of the two balls
  have hvol₁ : volume U₁ = ENNReal.ofReal V := by rw [hU₁, ← hVB]; exact Measure.addHaar_closedBall_center _ _ _
  have hvol₂ : volume U₂ ≤ ENNReal.ofReal V := by
    rw [hU₂, ← hVB, Measure.addHaar_closedBall_center volume c₂]
    refine measure_mono (Metric.closedBall_subset_closedBall (mul_le_of_le_one_right hρ.le ?_))
    exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  have hmain : ∫⁻ ω, weightedDistanceIn ξ (S.sharp t ω) O (X ω) (Y ω) ^ r ∂P ≤ ENNReal.ofReal (a₁ * a₂ * a₃ * (V * V)) * B ^ r := by
    have hGn : @Measurable (Ω × (Space d × Space d)) ℝ≥0∞ ((noiseBlockSigma P S.W univ).prod inferInstance) _
        (fun p => distG ξ r O U₁ U₂ (S.bandC 0 t p.1, p.2)) :=
      hG.comp (@Measurable.prodMk _ ((noiseBlockSigma P S.W univ).prod _) _ _ _ _ _ _
        ((S.measurable_bandC_noise ht0).comp (@measurable_fst Ω (Space d × Space d) (noiseBlockSigma P S.W univ) _))
        (@measurable_snd Ω (Space d × Space d) (noiseBlockSigma P S.W univ) _))
    calc _ ≤ ∫⁻ ω, distG ξ r O U₁ U₂ (S.bandC 0 t ω, (X ω, Y ω)) ∂P := by
          refine lintegral_mono fun ω => ?_
          simp only [distG]
          split_ifs
          · rw [← sharp_eq_bandC]
          · exact le_top
      _ = ∫⁻ ω, ∫⁻ z, distG ξ r O U₁ U₂ (S.bandC 0 t ω, z) ∂((ProbabilityTheory.cond (S.mu ξ 0 t ω) U₁).prod
            (ProbabilityTheory.cond (S.mu ξ k t ω) U₂)) ∂P := hlaw _ hGn
      _ = ∫⁻ ω, ∫⁻ z, T ω z ∂((volume.restrict U₁).prod (volume.restrict U₂)) ∂P := by
          refine lintegral_congr fun ω => ?_
          have hp₁ : 0 < S.mu ξ 0 t ω U₁ := by
            rw [hU₁]; exact S.mu_closedBall_pos ξ (k := 0) (t := t) (by simp) ω c₁ hρ
          have hp₂ : 0 < S.mu ξ k t ω U₂ := by
            rw [hU₂]; exact S.mu_closedBall_pos ξ hkt ω c₂ (mul_pos hρ (scale_pos _))
          have e₁ := mu_eq_withDensity S ξ (k := 0) (t := t) (by simp) ω
          simp only [Nat.cast_zero, sub_zero] at e₁
          have e₂ := mu_eq_withDensity S ξ hkt' ω
          have hw : ∀ (s : ℝ) (f : C(Space d, ℝ)), Measurable fun x => tiltW β s f x := fun s f =>
            (measurable_tiltW_uncurry β s).comp (measurable_const.prodMk measurable_id)
          have hGω : Measurable fun z => distG ξ r O U₁ U₂ (S.bandC 0 t ω, z) := hG.comp (measurable_const.prodMk measurable_id)
          have h := lintegral_cond_prod volume (hw t (S.bandC 0 t ω)) (hw (t - k) (S.bandC k t ω)) h₁ h₂ (e₁ ▸ hp₁) (e₂ ▸ hp₂) hGω
          rw [← e₁, ← e₂, eM₁, eM₂] at h
          exact h
      _ = ∫⁻ z, ∫⁻ ω, T ω z ∂P ∂((volume.restrict U₁).prod (volume.restrict U₂)) := lintegral_lintegral_swap hTm.aemeasurable
      _ = ∫⁻ z in U₁ ×ˢ U₂, ∫⁻ ω, T ω z ∂P ∂(volume.prod volume) := by rw [Measure.prod_restrict]
      _ ≤ ∫⁻ _ in U₁ ×ˢ U₂, ENNReal.ofReal (a₁ * a₂ * a₃) * B ^ r ∂((volume : Measure (Space d)).prod volume) :=
          setLIntegral_mono' (h₁.prod h₂) hpair
      _ = ENNReal.ofReal (a₁ * a₂ * a₃) * B ^ r * (volume U₁ * volume U₂) := by rw [setLIntegral_const, Measure.prod_prod]
      _ ≤ ENNReal.ofReal (a₁ * a₂ * a₃) * B ^ r * (ENNReal.ofReal V * ENNReal.ofReal V) := mul_le_mul' le_rfl (mul_le_mul' hvol₁.le hvol₂)
      _ = _ := by
          rw [ENNReal.ofReal_mul (p := a₁ * a₂ * a₃) (by positivity), ENNReal.ofReal_mul hV0.le]; ring
  refine (ENNReal.rpow_le_rpow hmain (by positivity : 0 ≤ 1 / r)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_pos (by positivity)]

end NonposCharge.Proofs
