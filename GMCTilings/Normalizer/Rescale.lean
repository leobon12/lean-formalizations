import GMCTilings.Normalizer.Shield
import GMCTilings.Limit.Dilation
import GMCTilings.GMC.Det

/-!
# Lemma 4.G, the deterministic part: the root ratio under `T x = r⁻¹(x - z)`

Under `T`, cells go to cells, facet measures scale by `r^{-(d-1)}`, distances by `r⁻¹`, so conductances by `r^{2-d}`. On the shielding event, the rescaled root ratio with the mass
`c₁ r^{2-d} T_* ν` is at most `c₁⁻¹` times the ratio at `z`, clipped to `D` (`rootL_map_le`). Only this inequality is needed (T3 proves the identity on the event).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

namespace GMCTilings.Normalizer

open BouRabeeGwynne GMCTilings.Voronoi GMCTilings.Poisson

variable {d : ℕ}

/-- `T x = r⁻¹(x - z)`. -/
noncomputable def simT (r : ℝ) (z x : Euc d) : Euc d := r⁻¹ • (x - z)

section Sim

variable {r : ℝ} {z : Euc d}

lemma measurable_simT (r : ℝ) (z : Euc d) : Measurable (simT r z) := by
  unfold simT
  fun_prop

lemma simT_injective (hr : 0 < r) (z : Euc d) : Function.Injective (simT r z) := by
  intro a b h
  have := smul_right_injective (Euc d) (inv_ne_zero hr.ne') h
  simpa using this

lemma simT_smul_add (hr : 0 < r) (z y : Euc d) : simT r z (r • y + z) = y := by
  simp [simT, smul_smul, hr.ne']

lemma smul_simT_add (hr : 0 < r) (z x : Euc d) : r • simT r z x + z = x := by
  simp [simT, smul_smul, hr.ne']

lemma simT_self (r : ℝ) (z : Euc d) : simT r z z = 0 := by simp [simT]

lemma norm_simT_sub (hr : 0 < r) (z x y : Euc d) : ‖simT r z x - simT r z y‖ = r⁻¹ * ‖x - y‖ := by
  have e : simT r z x - simT r z y = r⁻¹ • (x - y) := by
    unfold simT
    rw [← smul_sub]
    congr 1
    abel
  rw [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]

lemma measurableEmbedding_simT (hr : 0 < r) (z : Euc d) : MeasurableEmbedding (simT r z) :=
  (dilateHomeo hr z).measurableEmbedding

lemma preimage_simT_singleton (hr : 0 < r) (z y : Euc d) : simT r z ⁻¹' {y} = {r • y + z} := by
  ext x
  simp only [mem_preimage, mem_singleton_iff]
  constructor
  · rintro rfl
    exact (smul_simT_add hr z x).symm
  · rintro rfl
    exact simT_smul_add hr z y

lemma voronoiCell_image_simT (hr : 0 < r) (z : Euc d) (S : Set (Euc d)) (v : Euc d) :
    voronoiCell (simT r z '' S) (simT r z v) = simT r z '' voronoiCell S v := by
  have hinv : 0 < r⁻¹ := inv_pos.2 hr
  ext x
  constructor
  · intro hx
    refine ⟨r • x + z, ?_, simT_smul_add hr z x⟩
    intro w hw
    have h := hx (simT r z w) ⟨w, hw, rfl⟩
    have e : x = simT r z (r • x + z) := (simT_smul_add hr z x).symm
    rw [e, norm_simT_sub hr, norm_simT_sub hr] at h
    exact le_of_mul_le_mul_left h hinv
  · rintro ⟨y, hy, rfl⟩ _ ⟨w, hw, rfl⟩
    rw [norm_simT_sub hr, norm_simT_sub hr]
    exact mul_le_mul_of_nonneg_left (hy w hw) hinv.le

lemma muHE_image_simT (hr : 0 < r) (z : Euc d) (k : ℕ) (A : Set (Euc d)) :
    μHE[k] (simT r z '' A) = ENNReal.ofReal r⁻¹ ^ k * μHE[k] A := by
  have e : simT r z '' A = dil r '' ((fun x => x - z) '' A) := by
    rw [image_image]
    rfl
  have hiso : Isometry fun x : Euc d => x - z := by simpa [sub_eq_add_neg] using isometry_add_right (-z)
  rw [e, muHE_image_dil hr, hiso.euclideanHausdorffMeasure_image]

lemma nuclei_map_simT (hr : 0 < r) (z : Euc d) (N : Config (Euc d)) : nuclei (N.map (simT r z)) = simT r z '' nuclei N := by
  ext y
  simp only [nuclei, mem_ofPred_eq, mem_image]
  rw [Measure.map_apply (measurable_simT r z) (measurableSet_singleton y), preimage_simT_singleton hr]
  constructor
  · intro hne
    exact ⟨r • y + z, hne, simT_smul_add hr z y⟩
  · rintro ⟨x, hx, rfl⟩
    rwa [smul_simT_add hr]

theorem IsAtomicFin.map {N : Config (Euc d)} (h : IsAtomicFin N) (hr : 0 < r) (z : Euc d) : IsAtomicFin (N.map (simT r z)) := by
  have hm := measurable_simT (d := d) r z
  refine ⟨?_, ?_, fun A hA hne => ?_⟩
  · rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ]
    exact h.finite
  · rw [nuclei_map_simT hr]
    exact h.fin_nuclei.image _
  · rw [Measure.map_apply hm hA] at hne
    obtain ⟨x, hx, hxN⟩ := h.atom _ (hm hA) hne
    refine ⟨simT r z x, hx, ?_⟩
    have : simT r z x ∈ nuclei (N.map (simT r z)) := by
      rw [nuclei_map_simT hr]
      exact ⟨x, hxN, rfl⟩
    exact this

end Sim

/-! ### The scaling of the clipped conductance on the shielding event -/

section Scale

variable {N : Config (Euc d)} {r R : ℝ} {z : Euc d} {D : Set (Euc d)}

/-- The set-up of the shielding event at `v`. -/
structure ShieldAt (N : Config (Euc d)) (r R : ℝ) (z : Euc d) (D : Set (Euc d)) (v : Euc d) : Prop where
  hr : 0 < r
  hR : 0 < R
  atomic : IsAtomicFin N
  mem : v ∈ nuclei N
  memB : simT r z v ∈ closedBall (0 : Euc d) R
  cell : voronoiCell (nuclei ((N.map (simT r z)).restrict (closedBall 0 R) : Config (Euc d))) (simT r z v) ⊆ closedBall 0 (R / 4)
  sub : ∀ x, simT r z x ∈ closedBall (0 : Euc d) (R / 4) → x ∈ D

namespace ShieldAt

variable {v : Euc d} (H : ShieldAt N r R z D v)
include H

lemma nuclei_eq : nuclei ((N.map (simT r z)).restrict (closedBall 0 R) : Config (Euc d)) =
    (simT r z '' nuclei N) ∩ closedBall 0 R := by
  rw [nuclei_restrict measurableSet_closedBall, nuclei_map_simT H.hr]

lemma mem_nuclei' {w : Euc d} (hw : w ∈ nuclei N) (hwB : simT r z w ∈ closedBall (0 : Euc d) R) :
    simT r z w ∈ nuclei ((N.map (simT r z)).restrict (closedBall 0 R) : Config (Euc d)) := by
  rw [H.nuclei_eq]
  exact ⟨⟨w, hw, rfl⟩, hwB⟩

lemma hsub : nuclei ((N.map (simT r z)).restrict (closedBall 0 R) : Config (Euc d)) ⊆ simT r z '' nuclei N := by
  rw [H.nuclei_eq]
  exact inter_subset_left

lemma hfar : ∀ u ∈ simT r z '' nuclei N, u ∉ nuclei ((N.map (simT r z)).restrict (closedBall 0 R) : Config (Euc d)) → R ≤ ‖u‖ := by
  intro u hu hu'
  rw [H.nuclei_eq] at hu'
  have : u ∉ closedBall (0 : Euc d) R := fun h => hu' ⟨hu, h⟩
  rw [mem_closedBall_zero_iff, not_le] at this
  exact this.le

/-- The cell of `T v` in the ball is the image of the cell of `v`. -/
lemma cell_eq : voronoiCell (nuclei ((N.map (simT r z)).restrict (closedBall 0 R) : Config (Euc d))) (simT r z v) =
    simT r z '' voronoiCell (nuclei N) v := by
  rw [← shield_cell H.hR H.hsub H.hfar H.cell, voronoiCell_image_simT H.hr]

lemma cell_sub_D : voronoiCell (nuclei N) v ⊆ D := fun x hx => by
  refine H.sub x (H.cell ?_)
  rw [H.cell_eq]
  exact ⟨x, hx, rfl⟩

/-- The scaling of the conductance. -/
theorem condClip_eq_mul (hd : 2 ≤ d) (hD : MeasurableSet D) {w : Euc d} (hw : w ∈ nuclei N) (hwB : simT r z w ∈ closedBall (0 : Euc d) R) (hvw : v ≠ w) :
    condClip univ ((N.map (simT r z)).restrict (closedBall 0 R) : Config (Euc d)) (simT r z v) (simT r z w) =
      dilFactor d r * condClip D N v w := by
  have hr := H.hr
  have hinv : 0 < r⁻¹ := inv_pos.2 hr
  have hat := (IsAtomicFin.map H.atomic hr z).restrict (measurableSet_closedBall (x := (0 : Euc d)) (ε := R))
  have hne : simT r z v ≠ simT r z w := fun h => hvw (simT_injective hr z h)
  rw [condClip_eq MeasurableSet.univ hat.cellEq (H.mem_nuclei' H.mem H.memB) (H.mem_nuclei' hw hwB) hne, inter_univ,
    ← shield_facet H.hR H.hsub H.hfar H.cell (H.mem_nuclei' H.mem H.memB) (simT r z w), voronoiCell_image_simT hr, voronoiCell_image_simT hr,
    ← image_inter (simT_injective hr z), muHE_image_simT hr, norm_simT_sub hr, condClip_eq hD H.atomic.cellEq H.mem hw hvw]
  have hfac : voronoiCell (nuclei N) v ∩ voronoiCell (nuclei N) w ∩ D = voronoiCell (nuclei N) v ∩ voronoiCell (nuclei N) w :=
    inter_eq_left.2 fun x hx => H.cell_sub_D hx.1
  rw [hfac]
  have ha0 : ENNReal.ofReal r⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 hinv).ne'
  have hpow : ENNReal.ofReal r⁻¹ ^ (d - 1) = dilFactor d r * ENNReal.ofReal r⁻¹ := by
    rw [dilFactor, ← pow_succ]
    congr 1
    omega
  rw [ENNReal.ofReal_mul hinv.le, hpow, mul_comm (dilFactor d r), mul_assoc, ENNReal.mul_div_mul_left _ _ ha0 ENNReal.ofReal_ne_top, ← mul_div_assoc]

end ShieldAt

end Scale

/-! ### The root ratio -/

theorem IsAtomicFin.ae_mem_nuclei {N : Config (Euc d)} (h : IsAtomicFin N) : ∀ᵐ v ∂N, v ∈ nuclei N := by
  have hm : MeasurableSet (nuclei N)ᶜ := h.fin_nuclei.measurableSet.compl
  rw [ae_iff]
  by_contra hne
  obtain ⟨x, hx, hxN⟩ := h.atom _ hm hne
  exact hx hxN

lemma simT_eq_zero_iff {r : ℝ} (hr : 0 < r) {z x : Euc d} : simT r z x = 0 ↔ x = z := by
  have := (simT_injective hr z).eq_iff (a := x) (b := z)
  rwa [simT_self] at this

/-- The numerator on the shielding event. -/
theorem ShieldAt.piClip_le {N : Config (Euc d)} {r R : ℝ} {z : Euc d} {D : Set (Euc d)} {v : Euc d} (H : ShieldAt N r R z D v) (hd : 2 ≤ d)
    (hD : MeasurableSet D) :
    piClip univ ((N.map (simT r z)).restrict (closedBall 0 R) : Config (Euc d)) (simT r z v) ≤ dilFactor d r * piClip D N v := by
  classical
  have hr := H.hr
  have hat := H.atomic
  have hBm : MeasurableSet (closedBall (0 : Euc d) R) := measurableSet_closedBall
  have hat' := (IsAtomicFin.map hat hr z).restrict hBm
  unfold piClip
  rw [hat'.locPart_eq, hat.locPart_eq, ← lintegral_const_mul' _ _ (dilFactor_ne_top r), ← lintegral_indicator hBm,
    (measurableEmbedding_simT hr z).lintegral_map]
  refine lintegral_mono_ae ?_
  filter_upwards [hat.ae_mem_nuclei] with w hw
  by_cases hwB : simT r z w ∈ closedBall (0 : Euc d) R
  · rw [indicator_of_mem hwB]
    by_cases hwv : w = v
    · simp [hwv]
    · have hne : simT r z w ≠ simT r z v := fun h => hwv (simT_injective hr z h)
      simp only [hne, hwv, ↓reduceIte]
      exact le_of_eq (H.condClip_eq_mul hd hD hw hwB (Ne.symm hwv))
  · rw [indicator_of_notMem hwB]
    exact zero_le

/-- The ratio, on the shielding event. -/
theorem ShieldAt.ratio_le {N : Config (Euc d)} {r R c₁ : ℝ} {z : Euc d} {D : Set (Euc d)} {v : Euc d} (H : ShieldAt N r R z D v) (hd : 2 ≤ d)
    (hD : MeasurableSet D) (hc₁ : 0 < c₁) (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] :
    piClip univ ((N.map (simT r z)).restrict (closedBall 0 R) : Config (Euc d)) (simT r z v) /
        locPart ((ENNReal.ofReal (c₁ * r ^ (2 - (d : ℝ))) • ν.map (simT r z)).restrict (closedBall 0 R)) (voronoiCell (nuclei ((N.map (simT r z)).restrict (closedBall 0 R) : Config (Euc d))) (simT r z v)) ≤
      ENNReal.ofReal c₁⁻¹ * (piClip D N v / ν (voronoiCell (nuclei N) v)) := by
  have hr := H.hr
  have hBm : MeasurableSet (closedBall (0 : Euc d) R) := measurableSet_closedBall
  have hm := measurable_simT (d := d) r z
  set a := ENNReal.ofReal c₁ with ha
  set δ := dilFactor d r with hδ
  have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.2 hc₁).ne'
  have hat : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hδ0 : δ ≠ 0 := dilFactor_ne_zero hr
  have hδt : δ ≠ ⊤ := dilFactor_ne_top r
  have hc : ENNReal.ofReal (c₁ * r ^ (2 - (d : ℝ))) = a * δ := by
    rw [ENNReal.ofReal_mul hc₁.le, hδ, dilFactor_eq hd hr]
  -- the mass is finite
  have hfin : IsFiniteMeasure ((ENNReal.ofReal (c₁ * r ^ (2 - (d : ℝ))) • ν.map (simT r z)).restrict (closedBall 0 R)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Measure.smul_apply, Measure.map_apply hm hBm, smul_eq_mul]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    refine (measure_mono ?_).trans_lt (isCompact_closedBall z (r * R)).measure_lt_top
    intro x hx
    have h1 : ‖simT r z x‖ ≤ R := by simpa using hx
    rw [mem_closedBall, dist_eq_norm]
    have h2 : ‖simT r z x‖ = r⁻¹ * ‖x - z‖ := by
      unfold simT
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    rw [h2, inv_mul_le_iff₀ hr] at h1
    exact h1
  rw [locPart_of_isLocallyFinite]
  have hcm : MeasurableSet (voronoiCell (nuclei ((N.map (simT r z)).restrict (closedBall 0 R) : Config (Euc d))) (simT r z v)) :=
    (isClosed_voronoiCell _ _).measurableSet
  have hsub : voronoiCell (nuclei ((N.map (simT r z)).restrict (closedBall 0 R) : Config (Euc d))) (simT r z v) ⊆ closedBall 0 R :=
    H.cell.trans (closedBall_subset_closedBall (by linarith [H.hR]))
  rw [Measure.restrict_apply hcm, inter_eq_left.2 hsub, Measure.smul_apply, smul_eq_mul, Measure.map_apply hm hcm, H.cell_eq,
    preimage_image_eq _ (simT_injective hr z), hc]
  set n := ν (voronoiCell (nuclei N) v) with hn
  refine (ENNReal.div_le_div_right (H.piClip_le hd hD) _).trans (le_of_eq ?_)
  have e1 : a * δ * n = δ * (a * n) := by ring
  rw [e1, ENNReal.mul_div_mul_left _ _ hδ0 hδt, ENNReal.ofReal_inv_of_pos hc₁, ← ha, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl ha0) (Or.inl hat)]
  ring

/-- **Lemma 4.G, the inequality.** -/
theorem rootL_map_le (hd : 2 ≤ d) {D : Set (Euc d)} (hD : MeasurableSet D) {N : Config (Euc d)} (hN : IsPointMeasure N) (ν : Measure (Euc d))
    [IsLocallyFiniteMeasure ν] {r R c₁ : ℝ} {z : Euc d} (hr : 0 < r) (hR : 0 < R) (hc₁ : 0 < c₁)
    (hsubD : ∀ x, simT r z x ∈ closedBall (0 : Euc d) (R / 4) → x ∈ D) :
    rootL R ((N.map (simT r z)).restrict (closedBall 0 R)) ((ENNReal.ofReal (c₁ * r ^ (2 - (d : ℝ))) • ν.map (simT r z)).restrict (closedBall 0 R)) ≤
      ENNReal.ofReal c₁⁻¹ * rootSum D N ν z := by
  have hat := IsPointMeasure.isAtomicFin hN
  have hBm : MeasurableSet (closedBall (0 : Euc d) R) := measurableSet_closedBall
  have hat' := (IsAtomicFin.map hat hr z).restrict hBm
  unfold rootL rootSum
  rw [hat'.locPart_eq, hat.locPart_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hBm,
    (measurableEmbedding_simT hr z).lintegral_map]
  refine lintegral_mono_ae ?_
  filter_upwards [hat.ae_mem_nuclei] with v hv
  by_cases hvB : simT r z v ∈ closedBall (0 : Euc d) R
  swap
  · rw [indicator_of_notMem hvB]
    exact zero_le
  rw [indicator_of_mem hvB]
  by_cases hE : simT r z v ∈ rootEvent R ((N.map (simT r z)).restrict (closedBall 0 R))
  swap
  · rw [indicator_of_notMem hE]
    exact zero_le
  rw [indicator_of_mem hE]
  have hce' := hat'.cellEq
  obtain ⟨hE0, hEv⟩ := hE
  rw [← hce'] at hE0 hEv
  have hcell := subset_closedBall_of_volume_eq_zero hat'.locFin hEv
  have H : ShieldAt N r R z D v := ⟨hr, hR, hat, hv, hvB, hcell, hsubD⟩
  -- `z` is in the cell of `v`
  have hz : z ∈ voronoiCell (nuclei N) v := by
    rw [H.cell_eq] at hE0
    obtain ⟨x, hx, hx0⟩ := hE0
    rwa [← (simT_eq_zero_iff hr).1 hx0]
  have hce := hat.cellEq
  have hzmem : v ∈ {v | z ∈ cellL N v} := by
    show z ∈ cellL N v
    rw [← hce]
    exact hz
  rw [indicator_of_mem hzmem, ← hce' (simT r z v), ← hce v, inter_eq_left.2 H.cell_sub_D, locPart_of_isLocallyFinite ν]
  exact H.ratio_le hd hD hc₁ ν

end GMCTilings.Normalizer
