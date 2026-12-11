import GMCTilings.Cone.Palm

/-!
# The level averages: (2.c) (Lemma T2C.3) and the path properties and level stationarity (Lemma T2C.4)

`levelLaw P κ y` is `Law(θ_{σ_y} S)`, and `levelAvg P κ a N` is `N⁻¹ ∫_a^{a+N} Law(θ_{σ_y} S) dy`. The exact identity
`N P^rec(B) = E ∫_{J_0}^{J_T} 1_B(θ_{σ_y} S) dy`, `T = N/κ`, compares `P^rec` with the average up to the length of the symmetric difference of the
intervals `(J_0, J_T]` and `(0, N]`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace GMCTilings
namespace Cone

/-- `Q_y = Law(θ_{σ_y} S)`. -/
noncomputable def levelLaw (P : Measure C(ℝ, ℝ)) (κ y : ℝ) : Measure C(ℝ, ℝ) := P.map (recenter κ y)

theorem firstPassageLaw_eq (d : ℕ) (κ b : ℝ) : firstPassageLaw d κ b = levelLaw (lgfRadialLaw d) κ b := rfl

/-- The level average `N⁻¹ ∫_a^{a+N} Q_y dy`. -/
noncomputable def levelAvg (P : Measure C(ℝ, ℝ)) (κ a N : ℝ) : Measure C(ℝ, ℝ) :=
  (ENNReal.ofReal N)⁻¹ • (volume.restrict (Ioc a (a + N))).bind (levelLaw P κ)

/-- `|{y ∈ U : R_y S ∈ B}|`. -/
noncomputable def windowMass (κ : ℝ) (U : Set ℝ) (B : Set C(ℝ, ℝ)) (S : C(ℝ, ℝ)) : ℝ≥0∞ :=
  volume (U ∩ {y | recenterM κ (y, S) ∈ B})

theorem measurableSet_recenterM_section {κ : ℝ} (hκ : 0 < κ) {B : Set C(ℝ, ℝ)} (hB : MeasurableSet B) (S : C(ℝ, ℝ)) :
    MeasurableSet {y : ℝ | recenterM κ (y, S) ∈ B} :=
  (measurable_recenterM hκ).comp (measurable_id.prodMk measurable_const) hB

theorem measurable_windowMass {κ : ℝ} (hκ : 0 < κ) {U : Set ℝ} (hU : MeasurableSet U) {B : Set C(ℝ, ℝ)} (hB : MeasurableSet B) :
    Measurable (windowMass κ U B) := by
  have hE : MeasurableSet ((U ×ˢ univ) ∩ recenterM κ ⁻¹' B) :=
    (hU.prod MeasurableSet.univ).inter (measurable_recenterM hκ hB)
  have h := measurable_measure_prodMk_right (μ := (volume : Measure ℝ)) hE
  have heq : windowMass κ U B = fun S => volume ((fun x : ℝ => (x, S)) ⁻¹' ((U ×ˢ univ) ∩ recenterM κ ⁻¹' B)) := by
    funext S
    unfold windowMass
    congr 1
    ext y
    simp
  rw [heq]
  exact h

theorem windowMass_le (κ : ℝ) (U V : Set ℝ) (B : Set C(ℝ, ℝ)) (S : C(ℝ, ℝ)) :
    windowMass κ U B S ≤ windowMass κ V B S + volume (U \ V) := by
  refine (measure_mono ?_).trans (measure_union_le _ _)
  rintro y ⟨hU, hB⟩
  by_cases hV : y ∈ V
  · exact Or.inl ⟨hV, hB⟩
  · exact Or.inr ⟨hU, hV⟩

theorem windowMass_le_volume (κ : ℝ) (U : Set ℝ) (B : Set C(ℝ, ℝ)) (S : C(ℝ, ℝ)) : windowMass κ U B S ≤ volume U :=
  measure_mono inter_subset_left

theorem volume_Ioc_diff_le (u v a b : ℝ) :
    volume (Ioc u v \ Ioc a b) ≤ ENNReal.ofReal (a - u) + ENNReal.ofReal (v - b) := by
  have hsub : Ioc u v \ Ioc a b ⊆ Ioc u a ∪ Ioc b v := by
    rintro y ⟨⟨h1, h2⟩, h3⟩
    by_cases hya : y ≤ a
    · exact Or.inl ⟨h1, hya⟩
    · refine Or.inr ⟨?_, h2⟩
      by_contra hyb
      exact h3 ⟨not_le.1 hya, not_lt.1 hyb⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [Real.volume_Ioc, Real.volume_Ioc]

/-- The section of the Palm event, in terms of `J`. -/
theorem palmMass_Ioc_eq_windowMass {κ : ℝ} (hκ : 0 < κ) {S : C(ℝ, ℝ)} (hS : IsSublinear S) (a b : ℝ) (B : Set C(ℝ, ℝ)) :
    palmMass κ (Ioc a b) B S = windowMass κ (Ioc (recordLevel κ S a) (recordLevel κ S b)) B S := by
  rw [palmMass, palmSection_eq hS, windowMass, ← firstPassage_preimage_Ioc hκ hS a b]
  congr 1
  ext y
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, recenterM_of_sublinear hS]

section Law

variable {P : Measure C(ℝ, ℝ)} {κ : ℝ}

theorem levelLaw_eq_map (hP : ∀ᵐ S ∂P, IsSublinear S) (y : ℝ) :
    levelLaw P κ y = P.map fun S => recenterM κ (y, S) := by
  refine Measure.map_congr ?_
  filter_upwards [hP] with S hS
  exact (recenterM_of_sublinear hS).symm

theorem levelLaw_apply (hκ : 0 < κ) (hP : ∀ᵐ S ∂P, IsSublinear S) (y : ℝ) {B : Set C(ℝ, ℝ)} (hB : MeasurableSet B) :
    levelLaw P κ y B = P ((fun S => (y, S)) ⁻¹' (recenterM κ ⁻¹' B)) := by
  have hm : Measurable fun S => recenterM κ (y, S) := (measurable_recenterM hκ).comp measurable_prodMk_left
  rw [levelLaw_eq_map hP, Measure.map_apply hm hB]
  rfl

theorem measurable_levelLaw [SFinite P] (hκ : 0 < κ) (hP : ∀ᵐ S ∂P, IsSublinear S) : Measurable (levelLaw P κ) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  simp_rw [levelLaw_apply hκ hP _ hB]
  exact measurable_measure_prodMk_left (measurable_recenterM hκ hB)

theorem levelAvg_apply [SFinite P] (hκ : 0 < κ) (hP : ∀ᵐ S ∂P, IsSublinear S) (a N : ℝ) {B : Set C(ℝ, ℝ)} (hB : MeasurableSet B) :
    levelAvg P κ a N B = (ENNReal.ofReal N)⁻¹ * ∫⁻ S, windowMass κ (Ioc a (a + N)) B S ∂P := by
  rw [levelAvg, Measure.smul_apply, smul_eq_mul, Measure.bind_apply hB (measurable_levelLaw hκ hP).aemeasurable]
  congr 1
  simp_rw [levelLaw_apply hκ hP _ hB]
  have hE := measurable_recenterM hκ hB
  rw [← Measure.prod_apply hE, Measure.prod_apply_symm hE]
  refine lintegral_congr fun S => ?_
  show (volume.restrict (Ioc a (a + N))) {y | recenterM κ (y, S) ∈ B} = _
  rw [Measure.restrict_apply (measurableSet_recenterM_section hκ hB S), windowMass, inter_comm]

end Law

theorem toReal_abs_sub_le {x y : ℝ≥0∞} {δ : ℝ} (hδ : 0 ≤ δ) (hx : x ≠ ⊤) (hy : y ≠ ⊤) (h1 : x ≤ y + ENNReal.ofReal δ)
    (h2 : y ≤ x + ENNReal.ofReal δ) : |x.toReal - y.toReal| ≤ δ := by
  have e1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hy, ENNReal.ofReal_ne_top⟩) h1
  have e2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hx, ENNReal.ofReal_ne_top⟩) h2
  rw [ENNReal.toReal_add hy ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ] at e1
  rw [ENNReal.toReal_add hx ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ] at e2
  rw [abs_le]
  constructor <;> linarith

theorem ofReal_add_ofReal_le {a b c : ℝ} (h : max a 0 + max b 0 ≤ c) :
    ENNReal.ofReal a + ENNReal.ofReal b ≤ ENNReal.ofReal c := by
  have e : ∀ x : ℝ, ENNReal.ofReal x = ENNReal.ofReal (max x 0) := fun x => by
    rcases le_total x 0 with hx | hx
    · simp [ENNReal.ofReal_of_nonpos hx, max_eq_right hx]
    · simp [max_eq_left hx]
  rw [e a, e b, ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
  exact ENNReal.ofReal_le_ofReal h

namespace RecordLaw

variable {P : Measure C(ℝ, ℝ)} {κ : ℝ}

/-- The pointwise error of comparing `(J_0, J_T]` with `(0, κ T]`. -/
theorem window_error (hκ : 0 < κ) {S : C(ℝ, ℝ)} (hS : IsSublinear S) (h0 : S 0 = 0) (T : ℝ) :
    volume (Ioc (recordLevel κ S 0) (recordLevel κ S T) \ Ioc 0 (κ * T)) ≤
        ENNReal.ofReal (drawdown κ S 0 + drawdown κ S T + |S T|) ∧
    volume (Ioc 0 (κ * T) \ Ioc (recordLevel κ S 0) (recordLevel κ S T)) ≤
        ENNReal.ofReal (drawdown κ S 0 + drawdown κ S T + |S T|) := by
  have hD0 := drawdown_nonneg hκ hS 0
  have hDT := drawdown_nonneg hκ hS T
  have hJ0 : recordLevel κ S 0 = drawdown κ S 0 := by simp [drawdown, drift, h0]
  have hJT : recordLevel κ S T - κ * T = drawdown κ S T - S T := by
    simp only [drawdown, drift]; ring
  have habs := abs_nonneg (S T)
  have hle := le_abs_self (S T)
  have hle' := neg_abs_le (S T)
  constructor
  · refine (volume_Ioc_diff_le _ _ _ _).trans (ofReal_add_ofReal_le ?_)
    have h1 : max (0 - recordLevel κ S 0) 0 ≤ 0 := max_le (by linarith) le_rfl
    have h2 : max (recordLevel κ S T - κ * T) 0 ≤ drawdown κ S T + |S T| := max_le (by linarith) (by linarith)
    linarith
  · refine (volume_Ioc_diff_le _ _ _ _).trans (ofReal_add_ofReal_le ?_)
    have h1 : max (recordLevel κ S 0 - 0) 0 ≤ drawdown κ S 0 := max_le (by linarith) hD0
    have h2 : max (κ * T - recordLevel κ S T) 0 ≤ |S T| := max_le (by linarith) habs
    linarith

theorem lintegral_error (hP : RecordLaw P κ) (T : ℝ) :
    ∫⁻ S, ENNReal.ofReal (drawdown κ S 0 + drawdown κ S T + |S T|) ∂P =
      ENNReal.ofReal (2 * ∫ S, drawdown κ S 0 ∂P + ∫ S, |S T| ∂P) := by
  have hi1 := hP.integrable_drawdown
  have hi2 := hP.integrable_drawdown_at T
  have hi3 : Integrable (fun S : C(ℝ, ℝ) => |S T|) P := (hP.integrable_eval T).abs
  have hi12 : Integrable (fun S => drawdown κ S 0 + drawdown κ S T) P := hi1.add hi2
  have hi : Integrable (fun S => drawdown κ S 0 + drawdown κ S T + |S T|) P := hi12.add hi3
  have hnn : 0 ≤ᵐ[P] fun S => drawdown κ S 0 + drawdown κ S T + |S T| := by
    filter_upwards [hP.sublinear] with S hS
    have := drawdown_nonneg hP.pos hS 0
    have := drawdown_nonneg hP.pos hS T
    have := abs_nonneg (S T)
    simp only [Pi.zero_apply]
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn, integral_add hi12 hi3, integral_add hi1 hi2,
    hP.integral_drawdown_at T]
  congr 1
  ring

/-- The comparison at the heart of (2.c), for `T ≥ 0`. -/
theorem compare (hP : RecordLaw P κ) {cS : ℝ} (hc : ∀ T : ℝ, 0 ≤ T → ∫ S, |S T| ∂P ≤ √T + cS) {T : ℝ} (hT : 0 ≤ T)
    {B : Set C(ℝ, ℝ)} (hB : MeasurableSet B) :
    ∫⁻ S, palmMass κ (Ioc 0 T) B S ∂P ≤ ∫⁻ S, windowMass κ (Ioc 0 (κ * T)) B S ∂P +
        ENNReal.ofReal (2 * ∫ S, drawdown κ S 0 ∂P + √T + cS) ∧
    ∫⁻ S, windowMass κ (Ioc 0 (κ * T)) B S ∂P ≤ ∫⁻ S, palmMass κ (Ioc 0 T) B S ∂P +
        ENNReal.ofReal (2 * ∫ S, drawdown κ S 0 ∂P + √T + cS) := by
  have hκ := hP.pos
  have hmW := measurable_windowMass hκ (measurableSet_Ioc (a := (0 : ℝ)) (b := κ * T)) hB
  have hmP := measurable_palmMass hκ (measurableSet_Ioc (a := (0 : ℝ)) (b := T)) hB
  have hE : ENNReal.ofReal (2 * ∫ S, drawdown κ S 0 ∂P + ∫ S, |S T| ∂P) ≤
      ENNReal.ofReal (2 * ∫ S, drawdown κ S 0 ∂P + √T + cS) :=
    ENNReal.ofReal_le_ofReal (by linarith [hc T hT])
  constructor
  · calc ∫⁻ S, palmMass κ (Ioc 0 T) B S ∂P
        ≤ ∫⁻ S, (windowMass κ (Ioc 0 (κ * T)) B S +
            ENNReal.ofReal (drawdown κ S 0 + drawdown κ S T + |S T|)) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hP.sublinear, hP.zero] with S hS h0
          rw [palmMass_Ioc_eq_windowMass hκ hS]
          exact (windowMass_le _ _ _ _ _).trans (add_le_add le_rfl (window_error hκ hS h0 T).1)
      _ = _ + ∫⁻ S, ENNReal.ofReal (drawdown κ S 0 + drawdown κ S T + |S T|) ∂P := lintegral_add_left hmW _
      _ ≤ _ := by
          rw [lintegral_error hP]
          exact add_le_add le_rfl hE
  · calc ∫⁻ S, windowMass κ (Ioc 0 (κ * T)) B S ∂P
        ≤ ∫⁻ S, (palmMass κ (Ioc 0 T) B S +
            ENNReal.ofReal (drawdown κ S 0 + drawdown κ S T + |S T|)) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hP.sublinear, hP.zero] with S hS h0
          rw [palmMass_Ioc_eq_windowMass hκ hS]
          exact (windowMass_le _ _ _ _ _).trans (add_le_add le_rfl (window_error hκ hS h0 T).2)
      _ = _ + ∫⁻ S, ENNReal.ofReal (drawdown κ S 0 + drawdown κ S T + |S T|) ∂P := lintegral_add_left hmP _
      _ ≤ _ := by
          rw [lintegral_error hP]
          exact add_le_add le_rfl hE

/-- **(2.c), Lemma T2C.3.** For all `a` and `N > 0`, in total variation on all of `C(ℝ, ℝ)`:
`|av_{a,N}(B) - P^rec(B)| ≤ (|a| + c₀ + √(N/κ))/N`, with `c₀ = 2 E D_0 + c_S`, where `E|S_T| ≤ √T + c_S`. -/
theorem abs_levelAvg_sub_palmLaw_le (hP : RecordLaw P κ) {cS : ℝ} (hc : ∀ T : ℝ, 0 ≤ T → ∫ S, |S T| ∂P ≤ √T + cS) (a : ℝ)
    {N : ℝ} (hN : 0 < N) {B : Set C(ℝ, ℝ)} (hB : MeasurableSet B) :
    |(levelAvg P κ a N).real B - (palmLaw P κ).real B| ≤
      (|a| + (2 * ∫ S, drawdown κ S 0 ∂P + cS) + √(N / κ)) / N := by
  have := hP.prob
  have hprob := hP.isProbabilityMeasure_palmLaw
  have hκ := hP.pos
  set T := N / κ with hTdef
  have hT : 0 ≤ T := (div_pos hN hκ).le
  have hκT : κ * T = N := by rw [hTdef]; field_simp
  set c₀ := 2 * ∫ S, drawdown κ S 0 ∂P + cS with hc₀
  have hc0 : 0 ≤ cS := by
    have h := hc 0 le_rfl
    have h' : 0 ≤ ∫ S, |S 0| ∂P := integral_nonneg fun _ => abs_nonneg _
    simpa using h'.trans h
  have hD : 0 ≤ ∫ S, drawdown κ S 0 ∂P := integral_nonneg_of_ae (by
    filter_upwards [hP.sublinear] with S hS using drawdown_nonneg hκ hS 0)
  have hδ0 : 0 ≤ 2 * ∫ S, drawdown κ S 0 ∂P + √T + cS := by positivity
  set L := ∫⁻ S, windowMass κ (Ioc a (a + N)) B S ∂P with hL
  set L0 := ∫⁻ S, windowMass κ (Ioc 0 (κ * T)) B S ∂P with hL0
  set Pal := ∫⁻ S, palmMass κ (Ioc 0 T) B S ∂P with hPal
  have hmW := measurable_windowMass hκ (measurableSet_Ioc (a := a) (b := a + N)) hB
  have hmW0 := measurable_windowMass hκ (measurableSet_Ioc (a := (0 : ℝ)) (b := κ * T)) hB
  have hdiff1 : volume (Ioc a (a + N) \ Ioc 0 (κ * T)) ≤ ENNReal.ofReal |a| := by
    rw [hκT]
    refine (volume_Ioc_diff_le _ _ _ _).trans (ofReal_add_ofReal_le ?_)
    rcases le_total a 0 with ha | ha
    · rw [abs_of_nonpos ha, max_eq_left (by linarith), max_eq_right (by linarith)]; linarith
    · rw [abs_of_nonneg ha, max_eq_right (by linarith), max_eq_left (by linarith)]; linarith
  have hdiff2 : volume (Ioc 0 (κ * T) \ Ioc a (a + N)) ≤ ENNReal.ofReal |a| := by
    rw [hκT]
    refine (volume_Ioc_diff_le _ _ _ _).trans (ofReal_add_ofReal_le ?_)
    rcases le_total a 0 with ha | ha
    · rw [abs_of_nonpos ha, max_eq_right (by linarith), max_eq_left (by linarith)]; linarith
    · rw [abs_of_nonneg ha, max_eq_left (by linarith), max_eq_right (by linarith)]; linarith
  have h1 : L ≤ L0 + ENNReal.ofReal |a| := by
    calc L ≤ ∫⁻ S, (windowMass κ (Ioc 0 (κ * T)) B S + ENNReal.ofReal |a|) ∂P :=
          lintegral_mono fun S => (windowMass_le _ _ _ _ _).trans (add_le_add le_rfl hdiff1)
      _ = L0 + ENNReal.ofReal |a| := by
          rw [lintegral_add_left hmW0, lintegral_const, measure_univ, mul_one]
  have h2 : L0 ≤ L + ENNReal.ofReal |a| := by
    calc L0 ≤ ∫⁻ S, (windowMass κ (Ioc a (a + N)) B S + ENNReal.ofReal |a|) ∂P :=
          lintegral_mono fun S => (windowMass_le _ _ _ _ _).trans (add_le_add le_rfl hdiff2)
      _ = L + ENNReal.ofReal |a| := by
          rw [lintegral_add_left hmW, lintegral_const, measure_univ, mul_one]
  obtain ⟨h3, h4⟩ := hP.compare hc hT hB
  have hsum : ENNReal.ofReal |a| + ENNReal.ofReal (2 * ∫ S, drawdown κ S 0 ∂P + √T + cS) =
      ENNReal.ofReal (|a| + (2 * ∫ S, drawdown κ S 0 ∂P + √T + cS)) :=
    (ENNReal.ofReal_add (abs_nonneg a) hδ0).symm
  have h5 : L ≤ Pal + ENNReal.ofReal (|a| + (2 * ∫ S, drawdown κ S 0 ∂P + √T + cS)) := by
    rw [← hsum]
    calc L ≤ L0 + ENNReal.ofReal |a| := h1
      _ ≤ (Pal + ENNReal.ofReal (2 * ∫ S, drawdown κ S 0 ∂P + √T + cS)) + ENNReal.ofReal |a| :=
          add_le_add h4 le_rfl
      _ = _ := by ring
  have h6 : Pal ≤ L + ENNReal.ofReal (|a| + (2 * ∫ S, drawdown κ S 0 ∂P + √T + cS)) := by
    rw [← hsum]
    calc Pal ≤ L0 + ENNReal.ofReal (2 * ∫ S, drawdown κ S 0 ∂P + √T + cS) := h3
      _ ≤ (L + ENNReal.ofReal |a|) + ENNReal.ofReal (2 * ∫ S, drawdown κ S 0 ∂P + √T + cS) :=
          add_le_add h2 le_rfl
      _ = _ := by ring
  have hLfin : L ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal N) ENNReal.ofReal_ne_top ?_
    calc L ≤ ∫⁻ _, ENNReal.ofReal N ∂P := lintegral_mono fun S => by
          refine (windowMass_le_volume _ _ _ _).trans ?_
          rw [Real.volume_Ioc]
          exact ENNReal.ofReal_le_ofReal (by linarith)
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  have hPalEq : Pal = ENNReal.ofReal N * palmLaw P κ B := by
    rw [hPal, hP.lintegral_palmMass measurableSet_Ioc hB, Real.volume_Ioc, sub_zero, ← hκT,
      ENNReal.ofReal_mul hκ.le]
    ring
  have hPalfin : Pal ≠ ⊤ := by
    rw [hPalEq]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hmain := toReal_abs_sub_le (by positivity) hLfin hPalfin h5 h6
  have hLreal : (levelAvg P κ a N).real B = L.toReal / N := by
    rw [measureReal_def, levelAvg_apply hκ hP.sublinear _ _ hB, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hN.le]
    field_simp
    rfl
  have hPreal : (palmLaw P κ).real B = Pal.toReal / N := by
    rw [hPalEq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hN.le, measureReal_def]
    field_simp
  rw [hLreal, hPreal, ← sub_div, abs_div, abs_of_pos hN]
  refine div_le_div_of_nonneg_right ?_ hN.le
  calc |L.toReal - Pal.toReal| ≤ |a| + (2 * ∫ S, drawdown κ S 0 ∂P + √T + cS) := hmain
    _ = _ := by rw [hc₀]; ring

end RecordLaw

/-- The bound of (2.c) tends to `0`. -/
theorem tendsto_levelBound (A : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun N : ℝ => (A + √(N / κ)) / N) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℝ => A / N) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun N : ℝ => (√κ)⁻¹ * (√N)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul (√κ)⁻¹
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
  rw [add_div]
  congr 1
  rw [Real.sqrt_div hN.le]
  have hs : √N ≠ 0 := (Real.sqrt_pos.2 hN).ne'
  have hs' : √κ ≠ 0 := (Real.sqrt_pos.2 hκ).ne'
  have hNN : N = √N * √N := (Real.mul_self_sqrt hN.le).symm
  field_simp
  rw [sq, ← hNN]

namespace RecordLaw

variable {P : Measure C(ℝ, ℝ)} {κ : ℝ}

/-- A Borel property of all `θ_{σ_y} S`, almost surely, passes to `P^rec`. -/
theorem palmLaw_compl_eq_zero (hP : RecordLaw P κ) {C : Set C(ℝ, ℝ)} (hC : MeasurableSet C)
    (h : ∀ᵐ S ∂P, ∀ y, recenter κ y S ∈ C) : palmLaw P κ Cᶜ = 0 := by
  rw [palmLaw_apply hP.pos hP.sublinear hC.compl]
  have : ∫⁻ S, palmMass κ (Ioc 0 1) Cᶜ S ∂P = 0 := by
    rw [lintegral_eq_zero_iff (measurable_palmMass hP.pos measurableSet_Ioc hC.compl)]
    filter_upwards [hP.sublinear, h] with S hS hS'
    simp only [Pi.zero_apply]
    rw [palmMass, palmSection_eq hS]
    convert measure_empty (μ := (volume : Measure ℝ))
    ext y
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro _ hy
    exact hy (hS' y)
  rw [this, mul_zero]

/-- T2C.4(a): `P^rec` is carried by sublinear paths. -/
theorem ae_sublinear_palmLaw (hP : RecordLaw P κ) : ∀ᵐ S ∂palmLaw P κ, IsSublinear S := by
  have := hP.palmLaw_compl_eq_zero measurableSet_isSublinear (by
    filter_upwards [hP.sublinear] with S hS y using hS.recenter y)
  exact this

end RecordLaw

/-- `Γ` of T2C.4(b) is Borel. -/
theorem measurableSet_gamma (κ : ℝ) : MeasurableSet {S : C(ℝ, ℝ) | ∀ u : ℝ, u < 0 → 0 < S u - κ * u} := by
  have hg : Continuous fun S : C(ℝ, ℝ) => S - (⟨fun u => κ * u, by fun_prop⟩ : C(ℝ, ℝ)) := by fun_prop
  have hset : {S : C(ℝ, ℝ) | ∀ u : ℝ, u < 0 → 0 < S u - κ * u} =
      ⋂ k : ℕ, (fun S : C(ℝ, ℝ) => S - (⟨fun u => κ * u, by fun_prop⟩ : C(ℝ, ℝ))) ⁻¹'
        {f : C(ℝ, ℝ) | MapsTo f (Icc (-((k : ℝ) + 1)) (-(1 / ((k : ℝ) + 1)))) (Ioi 0)} := by
    ext S
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
    constructor
    · intro h k u hu
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      exact h u (by linarith [hu.2])
    · intro h u hu
      obtain ⟨k₁, hk₁⟩ := exists_nat_one_div_lt (show 0 < -u by linarith)
      obtain ⟨k₂, hk₂⟩ := exists_nat_ge (-u)
      have hmem : u ∈ Icc (-(((max k₁ k₂ : ℕ) : ℝ) + 1)) (-(1 / (((max k₁ k₂ : ℕ) : ℝ) + 1))) := by
        have hm1 : (k₁ : ℝ) ≤ ((max k₁ k₂ : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
        have hm2 : (k₂ : ℝ) ≤ ((max k₁ k₂ : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
        constructor
        · linarith
        · have : 1 / (((max k₁ k₂ : ℕ) : ℝ) + 1) ≤ 1 / ((k₁ : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          linarith
      exact h _ hmem
  rw [hset]
  refine MeasurableSet.iInter fun k => ?_
  exact (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc isOpen_Ioi).preimage hg |>.measurableSet

namespace RecordLaw

variable {P : Measure C(ℝ, ℝ)} {κ : ℝ}

/-- T2C.4(b): almost surely, `S⋆_t - κ t > 0` for all `t < 0`. -/
theorem ae_pos_palmLaw (hP : RecordLaw P κ) : ∀ᵐ S ∂palmLaw P κ, ∀ u : ℝ, u < 0 → 0 < S u - κ * u := by
  have := hP.palmLaw_compl_eq_zero (measurableSet_gamma κ) (by
    filter_upwards [hP.sublinear] with S hS y u hu using recenter_pos hP.pos hS y hu)
  exact this

/-- `P^rec` is carried by paths with `S 0 = 0`. -/
theorem ae_zero_palmLaw (hP : RecordLaw P κ) : ∀ᵐ S ∂palmLaw P κ, S 0 = 0 := by
  have hC : MeasurableSet {S : C(ℝ, ℝ) | S 0 = 0} :=
    measurableSet_eq_fun (measurable_eval_real 0) measurable_const
  have := hP.palmLaw_compl_eq_zero hC (by
    filter_upwards with S y using pathShift_apply_zero _ _)
  exact this

/-- The translate of the level window under `R_a`: `av_{0,N}(R_a⁻¹ B) = av_{a,N}(B)`. -/
theorem levelAvg_preimage_recenter (hP : RecordLaw P κ) (a : ℝ) {N : ℝ} {B : Set C(ℝ, ℝ)} (hB : MeasurableSet B) :
    levelAvg P κ 0 N ((fun S => recenterM κ (a, S)) ⁻¹' B) = levelAvg P κ a N B := by
  have := hP.prob
  have hκ := hP.pos
  have hm : Measurable fun S => recenterM κ (a, S) := (measurable_recenterM hκ).comp measurable_prodMk_left
  rw [levelAvg_apply hκ hP.sublinear _ _ (hm hB), levelAvg_apply hκ hP.sublinear _ _ hB]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [hP.sublinear] with S hS
  unfold windowMass
  rw [← measure_preimage_add_right (volume : Measure ℝ) a (Ioc a (a + N) ∩ {y | recenterM κ (y, S) ∈ B})]
  congr 1
  ext y
  simp only [mem_inter_iff, mem_Ioc, mem_preimage, mem_ofPred_eq, zero_add]
  rw [recenterM_of_sublinear hS, recenterM_of_sublinear (hS.recenter y), recenterM_of_sublinear hS,
    recenter_recenter hκ hS]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨by linarith, by linarith⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨by linarith, by linarith⟩, h3⟩

/-- **(2.3), T2C.4(c): level stationarity.** `θ_{τ_a} S⋆` has the law of `S⋆`, for every real `a`. -/
theorem map_recenter_palmLaw (hP : RecordLaw P κ) {cS : ℝ} (hc : ∀ T : ℝ, 0 ≤ T → ∫ S, |S T| ∂P ≤ √T + cS) (a : ℝ) :
    (palmLaw P κ).map (recenter κ a) = palmLaw P κ := by
  have := hP.prob
  have hprob := hP.isProbabilityMeasure_palmLaw
  have hκ := hP.pos
  have hm : Measurable fun S => recenterM κ (a, S) := (measurable_recenterM hκ).comp measurable_prodMk_left
  have hcongr : (palmLaw P κ).map (recenter κ a) = (palmLaw P κ).map fun S => recenterM κ (a, S) := by
    refine Measure.map_congr ?_
    filter_upwards [hP.ae_sublinear_palmLaw] with S hS
    exact (recenterM_of_sublinear hS).symm
  rw [hcongr]
  refine Measure.ext fun B hB => ?_
  rw [Measure.map_apply hm hB]
  set B' := (fun S => recenterM κ (a, S)) ⁻¹' B with hB'
  have hmB' : MeasurableSet B' := hm hB
  set c₀ := 2 * ∫ S, drawdown κ S 0 ∂P + cS with hc₀
  have hbound : ∀ᶠ N : ℝ in atTop, |(palmLaw P κ).real B' - (palmLaw P κ).real B| ≤
      ((|(0 : ℝ)| + c₀) + (|a| + c₀) + 2 * √(N / κ)) / N := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    have h1 := hP.abs_levelAvg_sub_palmLaw_le hc 0 hN hmB'
    have h2 := hP.abs_levelAvg_sub_palmLaw_le hc a hN hB
    have h3 : (levelAvg P κ 0 N).real B' = (levelAvg P κ a N).real B := by
      rw [measureReal_def, measureReal_def, hB', hP.levelAvg_preimage_recenter a hB]
    rw [h3, ← hc₀] at h1
    rw [← hc₀] at h2
    have htri := abs_sub_le ((palmLaw P κ).real B') ((levelAvg P κ a N).real B) ((palmLaw P κ).real B)
    have hcomm := abs_sub_comm ((palmLaw P κ).real B') ((levelAvg P κ a N).real B)
    have heq : ((|(0 : ℝ)| + c₀) + (|a| + c₀) + 2 * √(N / κ)) / N =
        (|(0 : ℝ)| + c₀ + √(N / κ)) / N + (|a| + c₀ + √(N / κ)) / N := by
      rw [← add_div]; congr 1; ring
    rw [heq]
    linarith
  have hlim : Tendsto (fun N : ℝ => ((|(0 : ℝ)| + c₀) + (|a| + c₀) + 2 * √(N / κ)) / N) atTop (𝓝 0) := by
    have h := (tendsto_levelBound ((|(0 : ℝ)| + c₀) + (|a| + c₀)) hκ).add
      ((tendsto_levelBound 0 hκ))
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards with N
    rw [← add_div]
    congr 1
    ring
  have hzero : |(palmLaw P κ).real B' - (palmLaw P κ).real B| ≤ 0 := ge_of_tendsto hlim hbound
  have heq : (palmLaw P κ).real B' = (palmLaw P κ).real B := by
    have := abs_nonpos_iff.1 hzero
    linarith
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 heq

end RecordLaw

end Cone
end GMCTilings
