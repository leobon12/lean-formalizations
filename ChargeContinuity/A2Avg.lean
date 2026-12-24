import ChargeContinuity.A2Mean

/-!
# Gaussian tails of `sup |G|` and of `sup |h_k - H_k|`

* `G_tail`: `P{sup_F |G| > u} ≤ C e^{-cu²}`, `h = X + G`
* `avg_sub_tail`: `P{sup_F |h_k - H_k| > u} ≤ C e^{Ck - cu²}` for the averages with an arbitrary density `φ`

The constants depend on `K, φ, F` only. The proofs of `sup_fine_tail`, `sup_diff_tail`, `cell_tail` are those of `StrongConfluence.Gbd`, for every density instead of one.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric NonposCharge.Proofs StrongConfluence
open NonposCharge (Setup)
open HigherDimLQGMetric (ofCont ofCont_apply)
open HigherDimLFPP.DGZ (cbox latPt)
open NonposCharge.Proofs.S05Mta (bigBox card_bigBox)
open StrongConfluence.Gbd (exists_supp exists_fine_bound sup_g_tail mem_cbox_of_norm_le exists_cell exists_cbox_of_isBounded fineVector_sub_test)
open StrongConfluence.Noi (zoom field)
open scoped ENNReal NNReal

namespace ChargeContinuity.A2

variable {d : ℕ}

theorem exists_tst_lipschitz (φ : PinDensity (Space d)) : ∃ L : ℝ, 0 ≤ L ∧ ∀ y y' x : Space d, |tst φ 1 y x - tst φ 1 y' x| ≤ L * ‖y - y'‖ := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport φ.toFun.hasCompactSupport φ.toFun.contDiff (by simp)
  refine ⟨L, L.2, fun y y' x => ?_⟩
  have h := hL.dist_le_mul (x - y) (x - y')
  rw [Real.dist_eq, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev] at h
  rwa [tst_one_apply, tst_one_apply]

/-- sum of two bounds -/
theorem two_tails {p p₁ p₂ : ℝ≥0∞} {c₁ c₂ C₁ C₂ q a : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hq : 0 ≤ q) (h : p ≤ p₁ + p₂) (h₁ : p₁ ≤ ENNReal.ofReal (C₁ * Real.exp (a - c₁ * q)))
    (h₂ : p₂ ≤ ENNReal.ofReal (C₂ * Real.exp (a - c₂ * q))) : p ≤ ENNReal.ofReal ((C₁ + C₂) * Real.exp (a - min c₁ c₂ * q)) := by
  refine h.trans ((add_le_add h₁ h₂).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  have aux : ∀ c, min c₁ c₂ ≤ c → Real.exp (a - c * q) ≤ Real.exp (a - min c₁ c₂ * q) := fun c hc => Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_right hc hq])
  exact ENNReal.ofReal_le_ofReal (add_le_add (mul_le_mul_of_nonneg_left (aux _ (min_le_left _ _)) hC₁.le) (mul_le_mul_of_nonneg_left (aux _ (min_le_right _ _)) hC₂.le))

variable [NeZero d] (K : NoiseKernel d)

theorem sup_fine_tail (φ : PinDensity (Space d)) {R : ℝ} (hR : 0 ≤ R) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (v : ℝ), 0 ≤ v →
    P {ω | ∃ y ∈ cbox (0 : Space d) R, v < |S.Hfine ω (tst φ 1 y)|} ≤ ENNReal.ofReal (C * Real.exp (-c * v ^ 2)) := by
  obtain ⟨L, hL, h⟩ := exists_tst_lipschitz φ
  obtain ⟨D, hD0, hD⟩ := exists_supp φ.toFun
  obtain ⟨C₁, hC₁, h₁⟩ := exists_fine_bound K ⟨1, zero_lt_one⟩ (1 * D + √(d : ℝ) * R)
  set A : ℝ := C₁ * L + ‖fineVector K ⟨1, zero_lt_one⟩ (tst φ 1 0)‖ + 1 with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨c, C, hc, hC, h2⟩ := NonposCharge.Proofs.exists_sup_tail d hA0 hR
  refine ⟨c, C, hc, hC, fun {Ω _ P} S v hv => h2 S.whiteNoise (fun y => fineVector K ⟨1, zero_lt_one⟩ (tst φ 1 y)) (fun y ω => S.Hfine ω (tst φ 1 y))
    (fun ω => continuous_pair_tst φ _) (fun y => S.fine.ae_pairing _) (fun y hy y' hy' => ?_) ?_ v hv⟩
  · rw [← fineVector_sub_test]
    refine (h₁ _ (L * ‖y - y'‖) (by positivity) (h y y') fun x hx => ?_).trans ?_
    · change tst φ 1 y x - tst φ 1 y' x = 0
      rw [tst_supp hD one_pos (lt_of_le_of_lt (by linarith [norm_le_of_mem_cbox hR hy]) hx), tst_supp hD one_pos (lt_of_le_of_lt (by linarith [norm_le_of_mem_cbox hR hy']) hx), sub_zero]
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by rw [hA]; linarith [norm_nonneg (fineVector K ⟨1, zero_lt_one⟩ (tst φ 1 0))]) (norm_nonneg _)
  · rw [hA]; linarith [mul_nonneg hC₁ hL]

/-- Gaussian tail of `sup_y |m_{y,1} - H_1(y)|` over the unit cube, for the unpinned field -/
theorem sup_diff_tail (φ : PinDensity (Space d)) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (v : ℝ), 0 ≤ v →
    P {ω | ∃ y ∈ cbox (0 : Space d) 1, v < |mean φ one_pos y (field S ω) - S.g ω y|} ≤ ENNReal.ofReal (C * Real.exp (-c * v ^ 2)) := by
  obtain ⟨D, hD0, hD⟩ := exists_supp φ.toFun
  obtain ⟨c₁, C₁, hc₁, hC₁, h₁⟩ := sup_fine_tail K φ (zero_le_one (α := ℝ))
  obtain ⟨c₂, C₂, hc₂, hC₂, h₂⟩ := sup_g_tail K (show 0 ≤ 1 * D + √(d : ℝ) * 1 by positivity)
  refine ⟨min c₁ c₂ / 9, C₁ + C₂, by positivity, by positivity, fun {Ω _ P} S v hv => ?_⟩
  have hv3 : 0 ≤ v / 3 := by positivity
  have hsub : {ω | ∃ y ∈ cbox (0 : Space d) 1, v < |mean φ one_pos y (field S ω) - S.g ω y|} ⊆
      {ω | ∃ y ∈ cbox (0 : Space d) 1, v / 3 < |S.Hfine ω (tst φ 1 y)|} ∪ {ω | ∃ x ∈ cbox (0 : Space d) (1 * D + √(d : ℝ) * 1), v / 3 < |S.g ω x|} := by
    rintro ω ⟨y, hy, hlt⟩
    by_contra hn
    simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hn
    obtain ⟨a1, a2⟩ := hn
    have hyn := norm_le_of_mem_cbox zero_le_one hy
    have a3 := a2 y (mem_cbox_of_norm_le (by linarith))
    have a4 : |ofCont (S.g ω) (tst φ 1 y)| ≤ v / 3 := by
      rw [ofCont_apply]
      have hi : Integrable fun x : Space d => tst φ 1 y x * (v / 3) :=
        ((tst φ 1 y).continuous.integrable_of_hasCompactSupport (tst φ 1 y).hasCompactSupport).mul_const _
      calc |∫ x, tst φ 1 y x * S.g ω x| ≤ ∫ x, tst φ 1 y x * (v / 3) := by
            refine norm_integral_le_of_norm_le (f := fun x : Space d => tst φ 1 y x * S.g ω x) hi (ae_of_all _ fun x => ?_)
            rw [norm_mul, Real.norm_of_nonneg (tst_nonneg φ one_pos y x)]
            by_cases hx : 1 * D + ‖y‖ < ‖x‖
            · rw [tst_supp hD one_pos hx, zero_mul, zero_mul]
            · exact mul_le_mul_of_nonneg_left (a2 x (mem_cbox_of_norm_le (by linarith [not_lt.1 hx]))) (tst_nonneg φ one_pos y x)
        _ = v / 3 := by rw [integral_mul_const, integral_tst φ one_pos, one_mul]
    have e : mean φ one_pos y (field S ω) = S.Hfine ω (tst φ 1 y) + ofCont (S.g ω) (tst φ 1 y) := by rw [mean_eq (NeZero.pos d)]; rfl
    rw [e] at hlt
    have a5 := abs_le.1 (a1 y hy)
    have a6 := abs_le.1 a4
    have a7 := abs_le.1 a3
    exact hlt.not_ge (abs_le.2 ⟨by linarith, by linarith⟩)
  have k1 := h₁ S _ hv3
  have k2 := h₂ S _ hv3
  rw [show -c₁ * (v / 3) ^ 2 = 0 - c₁ * (v / 3) ^ 2 by ring] at k1
  rw [show -c₂ * (v / 3) ^ 2 = 0 - c₂ * (v / 3) ^ 2 by ring] at k2
  have := two_tails hC₁ hC₂ (sq_nonneg (v / 3)) ((measure_mono hsub).trans (measure_union_le _ _)) k1 k2
  rwa [show 0 - min c₁ c₂ * (v / 3) ^ 2 = -(min c₁ c₂ / 9) * v ^ 2 by ring] at this

/-- the union over the cells of size `2^{-k}` -/
theorem cell_tail (φ : PinDensity (Space d)) (N : ℕ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ) (v : ℝ), 0 ≤ v →
    P {ω | ∃ x ∈ cbox (0 : Space d) N, v < |smoothAvg φ (field S ω) k x - Noi.H S (2⁻¹ ^ k) ω x|} ≤ ENNReal.ofReal (C * Real.exp (d * Real.log 2 * k) * Real.exp (-c * v ^ 2)) := by
  obtain ⟨c, C, hc, hC, h⟩ := sup_diff_tail K φ
  refine ⟨c, (2 * N + 5) ^ d * C, hc, by positivity, fun {Ω _ P} S k v hv => ?_⟩
  have hr : (0 : ℝ) < 2⁻¹ ^ k := by positivity
  have hsub : {ω | ∃ x ∈ cbox (0 : Space d) N, v < |smoothAvg φ (field S ω) k x - Noi.H S (2⁻¹ ^ k) ω x|} ⊆
      ⋃ n ∈ bigBox d N k, {ω | ∃ y ∈ cbox (0 : Space d) 1, v < |mean φ one_pos y (field (zoom S (latPt (2⁻¹ ^ k) n) hr) ω) - (zoom S (latPt (2⁻¹ ^ k) n) hr).g ω y|} := by
    rintro ω ⟨x, hx, hlt⟩
    obtain ⟨n, hn, y, hy, rfl⟩ := exists_cell N k hx
    refine mem_iUnion₂.2 ⟨n, hn, y, hy, ?_⟩
    have e : (zoom S (latPt (2⁻¹ ^ k) n) hr).g ω y = Noi.H S (2⁻¹ ^ k) ω (latPt (2⁻¹ ^ k) n + (2 : ℝ)⁻¹ ^ k • y) - Noi.H S (2⁻¹ ^ k) ω (latPt (2⁻¹ ^ k) n) := by
      change Noi.H S (2⁻¹ ^ k) ω ((2 : ℝ)⁻¹ ^ k • y + latPt (2⁻¹ ^ k) n) - Noi.H S (2⁻¹ ^ k) ω (latPt (2⁻¹ ^ k) n) = _
      rw [add_comm]
    have e2 : mean φ (mul_pos hr one_pos) (latPt (2⁻¹ ^ k) n + (2 : ℝ)⁻¹ ^ k • y) (field S ω) = smoothAvg φ (field S ω) k (latPt (2⁻¹ ^ k) n + (2 : ℝ)⁻¹ ^ k • y) := by
      rw [smoothAvg_eq_mean, mean_eq (NeZero.pos d), mean_eq (NeZero.pos d), mul_one]
    change v < |_ - _|
    rwa [e, mean_zoom φ S _ y hr one_pos, sub_sub_sub_cancel_right, e2]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun n _ => h (zoom S (latPt (2⁻¹ ^ k) n) hr) v hv).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ ((2 * N + 5) ^ d * Real.exp (d * Real.log 2 * k)) * (C * Real.exp (-c * v ^ 2)) := mul_le_mul_of_nonneg_right (card_bigBox d N k) (by positivity)
    _ = _ := by ring

/-- the law of the average over the unit sphere is the same for all set-ups -/
theorem map_sphereConst_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} (S : Setup K P) (S' : Setup K P') : P.map S.sphereConst = P'.map S'.sphereConst := by
  let f : Noi.All d → ℝ := fun p => HigherDimLQGMetric.sphereAvg p.2.1 1 0
  have hf : Measurable f := (HigherDimLQGMetric.measurable_sphereAvg_left 1 0).comp measurable_snd.fst
  have e : P.map S.sphereConst = (P.map (Noi.all S)).map f := by rw [Measure.map_map hf (Noi.measurable_all S)]; rfl
  have e' : P'.map S'.sphereConst = (P'.map (Noi.all S')).map f := by rw [Measure.map_map hf (Noi.measurable_all S')]; rfl
  rw [e, e', Noi.map_all_eq S S']

/-- **(a), the tail of `G`.** -/
theorem G_tail (hd : 2 ≤ d) {F : Set (Space d)} (hF : Bornology.IsBounded F) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (u : ℝ), 0 ≤ u → P {ω | ∃ x ∈ F, u < |S.G ω x|} ≤ ENNReal.ofReal (C * Real.exp (-c * u ^ 2)) := by
  obtain ⟨N, hN, -⟩ := exists_cbox_of_isBounded hF
  obtain ⟨c₁, C₁, hc₁, hC₁, h₁⟩ := sup_g_tail K (Nat.cast_nonneg (α := ℝ) N)
  let T := Noi.canon K
  obtain ⟨-, hT, hT0, -⟩ := T.isPrePinned.sphere_pairing T.whiteNoise hd ⟨1, zero_lt_one⟩ 0
  set V : ℝ := Var[T.sphereConst; Noi.P₀ d] + 1 with hV
  have hV0 : 0 < V := by have := variance_nonneg T.sphereConst (Noi.P₀ d); positivity
  refine ⟨min (c₁ / 4) (1 / (8 * V)), C₁ + 2, by positivity, by positivity, fun {Ω _ P} S u hu => ?_⟩
  have hu2 : 0 ≤ u / 2 := by positivity
  have k1 := h₁ S _ hu2
  have k2 : P {ω | u / 2 < |S.sphereConst ω|} ≤ ENNReal.ofReal (2 * Real.exp (0 - 1 / (8 * V) * u ^ 2)) := by
    have hs : MeasurableSet {x : ℝ | u / 2 < |x|} := measurableSet_lt measurable_const measurable_norm
    have e : P {ω | u / 2 < |S.sphereConst ω|} = Noi.P₀ d {ω | u / 2 < |T.sphereConst ω|} := by
      have h := congrArg (fun μ => μ {x : ℝ | u / 2 < |x|}) (map_sphereConst_eq K S T)
      simp only [Measure.map_apply (measurable_sphereConst _) hs] at h
      exact h
    rw [e]
    refine (HigherDimLQGMetric.w2_gaussian_abs_tail hT hT0 (V := V) (T := u / 2) (s := u / 2 / V) (by
      change Var[T.sphereConst; Noi.P₀ d] ≤ V; rw [hV]; linarith) (by positivity)).trans (le_of_eq ?_)
    congr 3; field_simp; ring
  rw [show -c₁ * (u / 2) ^ 2 = 0 - c₁ / 4 * u ^ 2 by ring] at k1
  have hsub : {ω | ∃ x ∈ F, u < |S.G ω x|} ⊆ {ω | ∃ x ∈ cbox (0 : Space d) N, u / 2 < |S.g ω x|} ∪ {ω | u / 2 < |S.sphereConst ω|} := by
    rintro ω ⟨x, hx, hlt⟩
    by_contra hn
    simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hn
    have := abs_sub (S.g ω x) (S.sphereConst ω)
    rw [Setup.G_apply] at hlt
    linarith [hn.1 x (hN hx), hn.2]
  have := two_tails hC₁ two_pos (sq_nonneg u) ((measure_mono hsub).trans (measure_union_le _ _)) k1 k2
  rwa [show 0 - min (c₁ / 4) (1 / (8 * V)) * u ^ 2 = -min (c₁ / 4) (1 / (8 * V)) * u ^ 2 by ring] at this

/-- `h_k - H_k`, for `h = X + G`, in terms of the unpinned field: the constant `g - G` drops out -/
theorem smoothAvg_sub (φ : PinDensity (Space d)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ) (ω : Ω) (x : Space d) :
    smoothAvg φ (S.h ω) k x - S.H 0 k x ω = (smoothAvg φ (field S ω) k x - Noi.H S (2⁻¹ ^ k) ω x) + S.G ω x := by
  have e : S.h ω = addF (field S ω) fun _ => -S.sphereConst ω := by rw [S.h_eq_spherePinnedField]; rfl
  rw [e, ST.smoothAvg_addConst (NeZero.pos d), Noi.H_dyadic, Setup.G_apply]; ring

/-- **(c), `|h_k - H_k|`**, for every density `φ`. -/
theorem avg_sub_tail (hd : 2 ≤ d) (φ : PinDensity (Space d)) {F : Set (Space d)} (hF : Bornology.IsBounded F) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ) (u : ℝ), 0 ≤ u →
      P {ω | ∃ x ∈ F, u < |smoothAvg φ (S.h ω) k x - S.H 0 k x ω|} ≤ ENNReal.ofReal (C * Real.exp (C * k - c * u ^ 2)) := by
  obtain ⟨N, hN, -⟩ := exists_cbox_of_isBounded hF
  obtain ⟨c₁, C₁, hc₁, hC₁, h₁⟩ := cell_tail K φ N
  obtain ⟨c₂, C₂, hc₂, hC₂, h₂⟩ := G_tail K hd hF
  have hl := Real.log_nonneg one_le_two
  set C : ℝ := C₁ + C₂ + d * Real.log 2 with hC
  refine ⟨min (c₁ / 4) (c₂ / 4), C, by positivity, by positivity, fun {Ω _ P} S k u hu => ?_⟩
  have hu2 : 0 ≤ u / 2 := by positivity
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hdk : 0 ≤ d * Real.log 2 * k := by positivity
  have k1 : _ ≤ ENNReal.ofReal (C₁ * Real.exp (d * Real.log 2 * k - c₁ / 4 * u ^ 2)) := (h₁ S k _ hu2).trans (le_of_eq (by
    rw [mul_assoc, ← Real.exp_add]; congr 3; ring))
  have k2 : _ ≤ ENNReal.ofReal (C₂ * Real.exp (d * Real.log 2 * k - c₂ / 4 * u ^ 2)) := (h₂ S _ hu2).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hC₂.le))
  have hsub : {ω | ∃ x ∈ F, u < |smoothAvg φ (S.h ω) k x - S.H 0 k x ω|} ⊆
      {ω | ∃ x ∈ cbox (0 : Space d) N, u / 2 < |smoothAvg φ (field S ω) k x - Noi.H S (2⁻¹ ^ k) ω x|} ∪ {ω | ∃ x ∈ F, u / 2 < |S.G ω x|} := by
    rintro ω ⟨x, hx, hlt⟩
    by_contra hn
    simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hn
    rw [smoothAvg_sub] at hlt
    linarith [hn.1 x (hN hx), hn.2 x hx, abs_add_le (smoothAvg φ (field S ω) k x - Noi.H S (2⁻¹ ^ k) ω x) (S.G ω x)]
  refine (two_tails hC₁ hC₂ (sq_nonneg u) ((measure_mono hsub).trans (measure_union_le _ _)) k1 k2).trans (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_mul (by rw [hC]; linarith [mul_nonneg d.cast_nonneg hl]) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
  have : d * Real.log 2 * k ≤ C * k := mul_le_mul_of_nonneg_right (by rw [hC]; linarith) hk0
  linarith

end ChargeContinuity.A2
