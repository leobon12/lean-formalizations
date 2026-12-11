import GMCTilings.Limit.WalkLaw

/-!
# Voronoi tessellations under a dilation about the origin (T5 (6.C), T6 §7.1)

For `φ(x) = x/r`: cells are mapped to cells, conductances and `π` are multiplied by `r^{2-d}`, jump probabilities are unchanged, the root moves with the dilation, and the walk law is mapped by `φ`. With
`ν' = r^{2-d} φ_* ν` the speed ratio is invariant, so the law of `(g(V_j), E_j)` does not change (`clockLaw_dilate`). This is the scale invariance behind `g` in T6 §7.1.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Pointwise

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk Limit

variable {d : ℕ}

/-- The dilation `x ↦ x/r`. -/
noncomputable def dil (r : ℝ) (x : Euc d) : Euc d := r⁻¹ • x

lemma dil_injective {r : ℝ} (hr : 0 < r) : Function.Injective (dil (d := d) r) :=
  smul_right_injective _ (inv_ne_zero hr.ne')

lemma dil_surjective {r : ℝ} (hr : 0 < r) (y : Euc d) : dil r (r • y) = y := by
  simp [dil, smul_smul, hr.ne']

lemma measurable_dil (r : ℝ) : Measurable (dil (d := d) r) := measurable_const_smul _

lemma norm_dil_sub {r : ℝ} (hr : 0 < r) (x y : Euc d) : ‖dil r x - dil r y‖ = r⁻¹ * ‖x - y‖ := by
  rw [dil, dil, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]

/-- The cell of the image is the image of the cell. -/
lemma voronoiCell_image {r : ℝ} (hr : 0 < r) (S : Set (Euc d)) (v : Euc d) :
    voronoiCell (dil r '' S) (dil r v) = dil r '' voronoiCell S v := by
  have hinv : 0 < r⁻¹ := inv_pos.2 hr
  ext x
  constructor
  · intro hx
    refine ⟨r • x, ?_, dil_surjective hr x⟩
    intro w hw
    have h := hx (dil r w) ⟨w, hw, rfl⟩
    have e : x = dil r (r • x) := (dil_surjective hr x).symm
    rw [e, norm_dil_sub hr, norm_dil_sub hr] at h
    exact le_of_mul_le_mul_left h hinv
  · rintro ⟨y, hy, rfl⟩ _ ⟨w, hw, rfl⟩
    rw [norm_dil_sub hr, norm_dil_sub hr]
    exact mul_le_mul_of_nonneg_left (hy w hw) hinv.le

/-- `μHE[k]` scales with exponent `k`. -/
lemma muHE_image_dil {r : ℝ} (hr : 0 < r) (k : ℕ) (A : Set (Euc d)) :
    μHE[k] (dil r '' A) = ENNReal.ofReal r⁻¹ ^ k * μHE[k] A := by
  have hset : dil r '' A = r⁻¹ • A := rfl
  rw [hset, Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, Measure.smul_apply,
    Measure.hausdorffMeasure_smul₀ (d := (k : ℝ)) (Nat.cast_nonneg k) (inv_ne_zero hr.ne') A]
  have hnn : ((‖r⁻¹‖₊ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal r⁻¹ := by
    rw [ENNReal.ofReal, Real.toNNReal_of_nonneg (inv_nonneg.2 hr.le)]
    congr 1
    ext
    simp [abs_of_pos hr]
  simp only [ENNReal.smul_def, smul_eq_mul]
  have hrp : ((‖r⁻¹‖₊ ^ (k : ℝ) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal r⁻¹ ^ k := by
    rw [NNReal.rpow_natCast, ENNReal.coe_pow, hnn]
  rw [hrp]
  ring

/-- The factor `r^{2-d}` of conductances. -/
noncomputable def dilFactor (d : ℕ) (r : ℝ) : ℝ≥0∞ := ENNReal.ofReal r⁻¹ ^ (d - 2)

lemma dilFactor_ne_zero {r : ℝ} (hr : 0 < r) : dilFactor d r ≠ 0 :=
  pow_ne_zero _ (ENNReal.ofReal_pos.2 (inv_pos.2 hr)).ne'

lemma dilFactor_ne_top (r : ℝ) : dilFactor d r ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top

lemma dilFactor_eq (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) : dilFactor d r = ENNReal.ofReal (r ^ (2 - (d : ℝ))) := by
  rw [dilFactor, ← ENNReal.ofReal_pow (inv_nonneg.2 hr.le)]
  congr 1
  have hcast : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
    rw [Nat.cast_sub hd]; simp
  rw [← Real.rpow_natCast, Real.inv_rpow hr.le, hcast, ← Real.rpow_neg hr.le]
  congr 1
  ring

/-- Conductances are multiplied by `r^{2-d}`. -/
lemma voronoiCond_image (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) (S : Set (Euc d)) (v w : Euc d) :
    voronoiCond (dil r '' S) (dil r v) (dil r w) = dilFactor d r * voronoiCond S v w := by
  have hinv : 0 < r⁻¹ := inv_pos.2 hr
  have ha0 : ENNReal.ofReal r⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 hinv).ne'
  have hpow : ENNReal.ofReal r⁻¹ ^ (d - 1) = dilFactor d r * ENNReal.ofReal r⁻¹ := by
    rw [dilFactor, ← pow_succ]
    congr 1
    omega
  rw [voronoiCond, voronoiCond, voronoiCell_image hr, voronoiCell_image hr, ← Set.image_inter (dil_injective hr),
    muHE_image_dil hr, norm_dil_sub hr, ENNReal.ofReal_mul hinv.le, hpow]
  rw [mul_comm (dilFactor d r), mul_assoc, ENNReal.mul_div_mul_left _ _ ha0 ENNReal.ofReal_ne_top, ← mul_div_assoc]

/-- `π` is multiplied by `r^{2-d}`. -/
lemma voronoiPi_image (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) (S : Set (Euc d)) (v : Euc d) :
    voronoiPi (dil r '' S) (dil r v) = dilFactor d r * voronoiPi S v := by
  classical
  let e : S ≃ dil r '' S := Equiv.Set.image (dil r) S (dil_injective hr)
  have h1 : voronoiPi (dil r '' S) (dil r v) =
      ∑' w : dil r '' S, if (w : Euc d) = dil r v then 0 else voronoiCond (dil r '' S) (dil r v) w := by
    unfold voronoiPi
    refine tsum_congr fun w => ?_
    congr
  have h2 : voronoiPi S v = ∑' w : S, if (w : Euc d) = v then 0 else voronoiCond S v w := by
    unfold voronoiPi
    refine tsum_congr fun w => ?_
    congr
  rw [h1, h2, ← ENNReal.tsum_mul_left, ← e.tsum_eq]
  refine tsum_congr fun w => ?_
  have hval : ((e w : dil r '' S) : Euc d) = dil r w := rfl
  rw [hval]
  by_cases hw : (w : Euc d) = v
  · simp [hw]
  · have hne : dil r (w : Euc d) ≠ dil r v := fun h => hw (dil_injective hr h)
    simp only [hne, hw, ite_false]
    exact voronoiCond_image hd hr S v w

/-- Jump probabilities are unchanged. -/
lemma jumpProb_image (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) (S : Set (Euc d)) (a b : Euc d) :
    jumpProb (dil r '' S) (dil r a) (dil r b) = jumpProb S a b := by
  classical
  have hinj := dil_injective (d := d) hr
  unfold jumpProb
  simp only [hinj.mem_set_image, ne_eq, hinj.eq_iff]
  split_ifs
  · rw [voronoiCond_image hd hr, voronoiPi_image hd hr,
      ENNReal.mul_div_mul_left _ _ (dilFactor_ne_zero hr) (dilFactor_ne_top r)]
  · rfl

lemma isBounded_image_dil {r : ℝ} {A : Set (Euc d)} (hA : Bornology.IsBounded A) : Bornology.IsBounded (dil r '' A) :=
  hA.smul₀ r⁻¹

/-- Good sets of nuclei are preserved. -/
theorem IsGoodNuclei.image_dil (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) {S : Set (Euc d)} (h : IsGoodNuclei S) :
    IsGoodNuclei (dil r '' S) := by
  have hinj := dil_injective (d := d) hr
  refine ⟨fun R => ?_, ?_, ?_, ?_, ?_⟩
  · refine ((h.locallyFinite (r * R)).image (dil r)).subset ?_
    rintro _ ⟨⟨w, hw, rfl⟩, hb⟩
    refine ⟨w, ⟨hw, ?_⟩, rfl⟩
    have h1 : ‖dil r w‖ ≤ R := by simpa using hb
    have h2 : ‖dil r w‖ = r⁻¹ * ‖w‖ := by
      rw [dil, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    rw [h2] at h1
    have h3 : ‖w‖ ≤ r * R := by
      rwa [inv_mul_le_iff₀ hr] at h1
    simpa using h3
  · rintro _ ⟨v, hv, rfl⟩
    rw [voronoiCell_image hr]
    exact isBounded_image_dil (h.bounded_cell v hv)
  · rintro _ ⟨v, hv, rfl⟩
    rw [voronoiPi_image hd hr]
    exact mul_ne_zero (dilFactor_ne_zero hr) (h.pi_ne_zero v hv)
  · rintro _ ⟨v, hv, rfl⟩
    rw [voronoiPi_image hd hr]
    exact ENNReal.mul_ne_top (dilFactor_ne_top r) (h.pi_ne_top v hv)
  · obtain ⟨o, ⟨ho, h0⟩, huniq⟩ := h.existsUnique_root
    refine ⟨dil r o, ⟨⟨o, ho, rfl⟩, ?_⟩, ?_⟩
    · rw [voronoiCell_image hr]
      exact ⟨0, h0, by simp [dil]⟩
    · rintro _ ⟨⟨u, hu, rfl⟩, h0'⟩
      rw [voronoiCell_image hr] at h0'
      obtain ⟨y, hy, hy0⟩ := h0'
      have hy00 : y = 0 := hinj (by rw [hy0]; simp [dil])
      rw [hy00] at hy
      rw [huniq u ⟨hu, hy⟩]

/-- The root moves with the dilation. -/
lemma rootNucleus_image (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) {S : Set (Euc d)} (h : IsGoodNuclei S) :
    rootNucleus (dil r '' S) = dil r (rootNucleus S) := by
  have h' := h.image_dil hd hr
  obtain ⟨hm, h0⟩ := h.root_mem
  refine h'.existsUnique_root.unique h'.root_mem ⟨⟨_, hm, rfl⟩, ?_⟩
  rw [voronoiCell_image hr]
  exact ⟨0, h0, by simp [dil]⟩

/-- The dilation of a sequence. -/
noncomputable def dilSeq (r : ℝ) (x : ℕ → Euc d) (j : ℕ) : Euc d := dil r (x j)

lemma measurable_dilSeq (r : ℝ) : Measurable (dilSeq (d := d) r) :=
  measurable_pi_iff.2 fun j => (measurable_dil r).comp (measurable_pi_apply j)

/-- The walk law is mapped by the dilation. -/
theorem IsWalkLaw.map_dil (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) {S : Set (Euc d)} {o : Euc d} {L : Measure (ℕ → Euc d)} (hL : IsWalkLaw S o L) :
    IsWalkLaw (dil r '' S) (dil r o) (L.map (dilSeq r)) := by
  have := hL.prob
  have hinj := dil_injective (d := d) hr
  refine ⟨(Measure.isProbabilityMeasure_map_iff (measurable_dilSeq r).aemeasurable).2 inferInstance, fun n v => ?_⟩
  let u : ℕ → Euc d := fun j => r • v j
  have hu : ∀ j, dil r (u j) = v j := fun j => dil_surjective hr (v j)
  have hm : MeasurableSet {x : ℕ → Euc d | ∀ i ≤ n, x i = v i} := measurableSet_walkCyl n v
  rw [Measure.map_apply (measurable_dilSeq r) hm]
  have hset : dilSeq r ⁻¹' {x : ℕ → Euc d | ∀ i ≤ n, x i = v i} = {x | ∀ i ≤ n, x i = u i} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, dilSeq]
    refine forall₂_congr fun i _ => ?_
    rw [← hu i]
    exact hinj.eq_iff
  rw [hset, hL.cylinder n u]
  have hprod : ∏ i ∈ Finset.range n, jumpProb S (u i) (u (i + 1)) = ∏ i ∈ Finset.range n, jumpProb (dil r '' S) (v i) (v (i + 1)) :=
    Finset.prod_congr rfl fun i _ => by rw [← hu i, ← hu (i + 1), jumpProb_image hd hr]
  rw [hprod]
  congr 1
  have hiff : (u 0 = o) ↔ (v 0 = dil r o) := by
    rw [← hu 0]
    exact hinj.eq_iff.symm
  simp only [hiff]

/-- **The walk from the root is mapped by the dilation.** -/
theorem walkTrajLaw_image (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) {S : Set (Euc d)} (h : IsGoodNuclei S)
    (hex : ∃ L, IsWalkLaw S (rootNucleus S) L) :
    walkTrajLaw (dil r '' S) = (walkTrajLaw S).map (dilSeq r) := by
  have hL := isWalkLaw_walkTrajLaw hex
  have h' := h.image_dil hd hr
  have hL' : IsWalkLaw (dil r '' S) (rootNucleus (dil r '' S)) ((walkTrajLaw S).map (dilSeq r)) := by
    rw [rootNucleus_image hd hr h]
    exact hL.map_dil hd hr
  have hW := isWalkLaw_walkTrajLaw ⟨_, hL'⟩
  exact hW.unique hL' h'.countable h'.root_mem.1 fun v hv => ⟨h'.pi_ne_zero v hv, h'.pi_ne_top v hv⟩

/-- The dilated speed measure `r^{2-d} φ_* ν`. -/
noncomputable def dilMeasure (r : ℝ) (ν : Measure (Euc d)) : Measure (Euc d) := dilFactor d r • ν.map (dil r)

/-- The speed ratio `g` is invariant, T6 §7.1. -/
lemma speedRatio_image (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) (ν : Measure (Euc d)) (S : Set (Euc d)) (v : Euc d) :
    speedRatio (dilMeasure r ν) (dil r '' S) (dil r v) = speedRatio ν S v := by
  have hmeas : MeasurableSet (voronoiCell (dil r '' S) (dil r v)) := (isClosed_voronoiCell _ _).measurableSet
  unfold speedRatio dilMeasure
  rw [Measure.smul_apply, Measure.map_apply (measurable_dil r) hmeas, voronoiCell_image hr,
    Set.preimage_image_eq _ (dil_injective hr), voronoiPi_image hd hr, smul_eq_mul,
    ENNReal.mul_div_mul_left _ _ (dilFactor_ne_zero hr) (dilFactor_ne_top r)]

/-- The speed sequence is a.e. measurable along the walk. -/
lemma IsWalkLaw.aemeasurable_speedSeq {S : Set (Euc d)} {o : Euc d} {L : Measure (ℕ → Euc d)} (hL : IsWalkLaw S o L) (hS : S.Countable) (ho : o ∈ S)
    (hπ : ∀ v ∈ S, voronoiPi S v ≠ 0 ∧ voronoiPi S v ≠ ⊤) (ν : Measure (Euc d)) : AEMeasurable (speedSeq ν S) L := by
  have : Countable S := hS.to_subtype
  have hg : Measurable fun y : S => speedRatio ν S y := measurable_of_countable _
  refine ⟨fun x j => speedRatio ν S (toSeq ho x j),
    measurable_pi_iff.2 fun j => hg.comp ((measurable_pi_apply j).comp (measurable_toSeq hS ho)), ?_⟩
  filter_upwards [hL.ae_mem hS ho hπ] with x hx
  funext j
  rw [speedSeq, show (toSeq ho x j : Euc d) = x j from congrFun (coe_toSeq ho hx) j]

/-- **The law of `(g(V_j), E_j)` does not change under a dilation about the origin.** -/
theorem clockLaw_dilate (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) (ν : Measure (Euc d)) {S : Set (Euc d)} (h : IsGoodNuclei S)
    (hex : ∃ L, IsWalkLaw S (rootNucleus S) L) :
    clockLaw (dilMeasure r ν) (dil r '' S) = clockLaw ν S := by
  have h' := h.image_dil hd hr
  have hW : IsWalkLaw (dil r '' S) (rootNucleus (dil r '' S)) (walkTrajLaw (dil r '' S)) :=
    isWalkLaw_walkTrajLaw ⟨_, by
      rw [rootNucleus_image hd hr h]
      exact (isWalkLaw_walkTrajLaw hex).map_dil hd hr⟩
  have hae := hW.aemeasurable_speedSeq h'.countable h'.root_mem.1
    (fun v hv => ⟨h'.pi_ne_zero v hv, h'.pi_ne_top v hv⟩) (dilMeasure r ν)
  have hcomp : speedSeq (dilMeasure r ν) (dil r '' S) ∘ dilSeq r = speedSeq ν S := by
    funext x j
    exact speedRatio_image hd hr ν S (x j)
  unfold clockLaw
  congr 1
  rw [walkTrajLaw_image hd hr h hex] at hae ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hae (measurable_dilSeq r).aemeasurable, hcomp]

/-- The atoms of the image of a configuration. -/
lemma nuclei_map_dil {r : ℝ} (hr : 0 < r) (N : Config (Euc d)) : nuclei (N.map (dil r)) = dil r '' nuclei N := by
  have hinj := dil_injective (d := d) hr
  ext y
  simp only [nuclei, mem_ofPred_eq, mem_image]
  rw [Measure.map_apply (measurable_dil r) (measurableSet_singleton y)]
  have hpre : dil r ⁻¹' {y} = {r • y} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · rintro rfl
      simp [dil, smul_smul, hr.ne']
    · rintro rfl
      exact dil_surjective hr y
  rw [hpre]
  constructor
  · intro hne
    exact ⟨r • y, hne, dil_surjective hr y⟩
  · rintro ⟨x, hx, rfl⟩
    have : r • dil r x = x := by simp [dil, smul_smul, hr.ne']
    rwa [this]

end GMCTilings
