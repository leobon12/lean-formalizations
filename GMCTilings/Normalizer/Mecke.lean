import GMCTilings.Normalizer.Clip
import GMCTilings.Voronoi.CellMass

/-!
# (4.3), given the field: the two-point Mecke formula for clipped conductances

`lintegral_sumClip`: for a Poisson process with finite intensity `M`,
`E ∑_{v ≠ w} a(v,w) = ∫∫ M(dv) M(dw) |w-v|⁻² ∫_{cylinder} e^{-M(B(foot, |foot - v|))} dx`, where, by the cylinder formula, the inner integral over the cylinder is `|w-v|` times the integral over the bisector.
This is the display in T3's proof of (4.3), with a volume in place of `H^{d-1}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

namespace GMCTilings.Normalizer

open BouRabeeGwynne GMCTilings.Voronoi GMCTilings.Poisson

variable {d : ℕ}

/-- The foot point lies on the bisector. -/
lemma norm_footPoint_sub {v w : Euc d} (hvw : v ≠ w) (x : Euc d) : ‖footPoint v w x - w‖ = ‖footPoint v w x - v‖ := by
  have he : ⟪w - v, w - v⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hvw.symm))
  set t := ⟪w - v, x⟫ / ⟪w - v, w - v⟫ with ht
  have hin : ⟪w - v, footPoint v w x⟫ = ⟪w - v, (1 / 2 : ℝ) • (v + w)⟫ := by
    unfold footPoint
    rw [← ht, inner_add_right, inner_sub_right, inner_smul_right, ht, div_mul_cancel₀ _ he]
    ring
  have h2 : ⟪w - v, (1 / 2 : ℝ) • (v + w)⟫ = (‖w‖ ^ 2 - ‖v‖ ^ 2) / 2 := by
    rw [inner_smul_right, inner_add_right, inner_sub_left, inner_sub_left, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm v w]
    ring
  have h3 : ‖footPoint v w x - w‖ ^ 2 = ‖footPoint v w x - v‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real]
    rw [inner_sub_left, real_inner_comm, real_inner_comm (footPoint v w x) v, h2] at hin
    linarith
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3

/-- The base of the cylinder over the bisector, clipped to `D`. -/
def cylBase (D : Set (Euc d)) (v w : Euc d) : Set (Euc d) := {x | footPoint v w x ∈ D ∧ cylT v w x ∈ Icc (0 : ℝ) 1}

/-- The void probability at the foot point of `x`, as an integrand on the cylinder. -/
noncomputable def voidKer (D : Set (Euc d)) (M : Config (Euc d)) (v w x : Euc d) : ℝ≥0∞ :=
  (cylBase D v w).indicator (fun x => ENNReal.ofReal (Real.exp (-(M (ball (footPoint v w x) ‖footPoint v w x - v‖)).toReal))) x

/-- The integral of the void probability over the cylinder. -/
noncomputable def voidInt (D : Set (Euc d)) (M : Config (Euc d)) (v w : Euc d) : ℝ≥0∞ := ∫⁻ x, voidKer D M v w x

open Classical in
/-- The integrand of (4.3), at `v`, `w`. -/
noncomputable def voidF (D : Set (Euc d)) (M : Config (Euc d)) (v w : Euc d) : ℝ≥0∞ :=
  if w = v then 0 else voidInt D M v w / ENNReal.ofReal (‖w - v‖ ^ 2)

/-- Adding the two endpoints leaves the cell of a foot point unchanged. -/
lemma mem_cellL_add_dirac_iff {N : Config (Euc d)} (hN : N univ ≠ ⊤) {v w : Euc d} (hvw : v ≠ w) (x : Euc d) :
    footPoint v w x ∈ cellL (N + Measure.dirac v + Measure.dirac w) v ↔ N (ball (footPoint v w x) ‖footPoint v w x - v‖) = 0 := by
  have hfin : ∀ R : ℕ, (N + Measure.dirac v + Measure.dirac w : Config (Euc d)) (closedBall 0 (R : ℝ)) ≠ ⊤ := fun R => by
    simp only [Measure.add_apply]
    refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top hN (measure_mono (subset_univ _)), measure_ne_top _ _⟩, measure_ne_top _ _⟩
  have hv : v ∉ ball (footPoint v w x) ‖footPoint v w x - v‖ := by
    rw [mem_ball, dist_comm, dist_eq_norm]
    exact lt_irrefl _
  have hw : w ∉ ball (footPoint v w x) ‖footPoint v w x - v‖ := by
    rw [mem_ball, dist_comm, dist_eq_norm, norm_footPoint_sub hvw]
    exact lt_irrefl _
  rw [cellL, mem_ofPred_eq, locPart_eq hfin]
  simp only [Measure.add_apply, Measure.dirac_apply' _ measurableSet_ball, indicator_of_notMem hv, indicator_of_notMem hw, add_zero]

lemma mem_cellL_add_dirac_iff' {N : Config (Euc d)} (hN : N univ ≠ ⊤) {v w : Euc d} (hvw : v ≠ w) (x : Euc d) :
    footPoint v w x ∈ cellL (N + Measure.dirac v + Measure.dirac w) w ↔ N (ball (footPoint v w x) ‖footPoint v w x - v‖) = 0 := by
  rw [← mem_cellL_add_dirac_iff hN hvw, cellL, cellL, mem_ofPred_eq, mem_ofPred_eq, norm_footPoint_sub hvw]

/-- The cylinder of `N + δ_v + δ_w`: the event that the ball at the foot point is void. -/
lemma cylClip_add_dirac {D : Set (Euc d)} {N : Config (Euc d)} (hN : N univ ≠ ⊤) {v w : Euc d} (hvw : v ≠ w) :
    cylClip D (N + Measure.dirac v + Measure.dirac w) v w =
      volume {x : Euc d | x ∈ cylBase D v w ∧ N (ball (footPoint v w x) ‖footPoint v w x - v‖) = 0} := by
  unfold cylClip
  congr 1
  ext x
  simp only [mem_ofPred_eq, mem_cellL_add_dirac_iff hN hvw, mem_cellL_add_dirac_iff' hN hvw, cylBase]
  tauto

lemma measurableSet_cylBase {D : Set (Euc d)} (hD : MeasurableSet D) {P : Type*} [MeasurableSpace P] {V W X : P → Euc d} (hV : Measurable V)
    (hW : Measurable W) (hX : Measurable X) : MeasurableSet {p | X p ∈ cylBase D (V p) (W p)} :=
  (measurable_footPoint hV hW hX hD).inter ((measurable_cylT hV hW hX) measurableSet_Icc)

/-- The conditional expectation of the conductance of two added points. -/
theorem lintegral_condClip_add_dirac {D : Set (Euc d)} (hD : MeasurableSet D) {M : Config (Euc d)} [IsFiniteMeasure M] {L : Measure (Config (Euc d))}
    (hL : IsPoissonLaw M L) {v w : Euc d} (hvw : v ≠ w) :
    ∫⁻ N, condClip D (N + Measure.dirac v + Measure.dirac w) v w ∂L = voidInt D M v w / ENNReal.ofReal (‖w - v‖ ^ 2) := by
  have hprob := hL.prob
  have hae : ∀ᵐ N ∂L, N univ ≠ ⊤ := by
    rw [hL.eq_finiteLaw]
    exact ae_finiteLaw_univ_ne_top M
  -- the event, through `locPart`, measurable in `(N, x)`
  have hset : MeasurableSet {q : Config (Euc d) × Euc d | q.2 ∈ cylBase D v w ∧
      locPart q.1 (ball (footPoint v w q.2) ‖footPoint v w q.2 - v‖) = 0} :=
    (measurableSet_cylBase hD measurable_const measurable_const measurable_snd).inter
      (measurableSet_cellRel measurable_fst measurable_const (measurable_footPoint measurable_const measurable_const measurable_snd))
  have h1 : ∫⁻ N, condClip D (N + Measure.dirac v + Measure.dirac w) v w ∂L =
      ∫⁻ N, volume (Prod.mk N ⁻¹' {q : Config (Euc d) × Euc d | q.2 ∈ cylBase D v w ∧
        locPart q.1 (ball (footPoint v w q.2) ‖footPoint v w q.2 - v‖) = 0}) / ENNReal.ofReal (‖w - v‖ ^ 2) ∂L := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with N hN
    have hN' : locPart N = N := locPart_eq fun R => ne_top_of_le_ne_top hN (measure_mono (subset_univ _))
    rw [condClip, cylClip_add_dirac hN hvw]
    congr 2
    ext x
    simp [hN']
  rw [h1]
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const _ (measurable_measure_prodMk_left hset)]
  congr 1
  have hone : ∀ N, volume (Prod.mk N ⁻¹' {q : Config (Euc d) × Euc d | q.2 ∈ cylBase D v w ∧
      locPart q.1 (ball (footPoint v w q.2) ‖footPoint v w q.2 - v‖) = 0}) = ∫⁻ x, indicator (Prod.mk N ⁻¹' {q : Config (Euc d) × Euc d | q.2 ∈ cylBase D v w ∧
      locPart q.1 (ball (footPoint v w q.2) ‖footPoint v w q.2 - v‖) = 0}) 1 x := fun N => by
    rw [lintegral_indicator_one (measurable_prodMk_left hset)]
  simp_rw [hone]
  have hind : Measurable fun q : Config (Euc d) × Euc d => indicator {q : Config (Euc d) × Euc d | q.2 ∈ cylBase D v w ∧
      locPart q.1 (ball (footPoint v w q.2) ‖footPoint v w q.2 - v‖) = 0} (1 : Config (Euc d) × Euc d → ℝ≥0∞) q :=
    measurable_one.indicator hset
  have hswap := lintegral_lintegral_swap (μ := L) (ν := (volume : Measure (Euc d)))
    (f := fun N x => indicator {q : Config (Euc d) × Euc d | q.2 ∈ cylBase D v w ∧
      locPart q.1 (ball (footPoint v w q.2) ‖footPoint v w q.2 - v‖) = 0} (1 : Config (Euc d) × Euc d → ℝ≥0∞) (N, x)) hind.aemeasurable
  have hsec : ∀ N, indicator (Prod.mk N ⁻¹' {q : Config (Euc d) × Euc d | q.2 ∈ cylBase D v w ∧
      locPart q.1 (ball (footPoint v w q.2) ‖footPoint v w q.2 - v‖) = 0}) 1 = fun x => indicator {q : Config (Euc d) × Euc d | q.2 ∈ cylBase D v w ∧
      locPart q.1 (ball (footPoint v w q.2) ‖footPoint v w q.2 - v‖) = 0} (1 : Config (Euc d) × Euc d → ℝ≥0∞) (N, x) := fun N => rfl
  simp_rw [hsec]
  rw [hswap]
  unfold voidInt
  refine lintegral_congr fun x => ?_
  unfold voidKer
  by_cases hx : x ∈ cylBase D v w
  · rw [indicator_of_mem hx]
    set B := ball (footPoint v w x) ‖footPoint v w x - v‖ with hB
    have hBm : MeasurableSet B := measurableSet_ball
    have hvoid := hL.void hBm (measure_ne_top M B)
    rw [← hvoid]
    have hs : MeasurableSet {N : Config (Euc d) | locPart N B = 0} := by
      have := measurableSet_cellRel (P := Config (Euc d)) measurable_id measurable_const
        (measurable_const (a := footPoint v w x)) (V := fun _ => v)
      exact this
    have heq : ∀ N, indicator {q : Config (Euc d) × Euc d | q.2 ∈ cylBase D v w ∧ locPart q.1 (ball (footPoint v w q.2) ‖footPoint v w q.2 - v‖) = 0}
        (1 : Config (Euc d) × Euc d → ℝ≥0∞) (N, x) = {N : Config (Euc d) | locPart N B = 0}.indicator 1 N := by
      intro N
      by_cases hN : locPart N B = 0
      · rw [indicator_of_mem (show (N, x) ∈ {q : Config (Euc d) × Euc d | q.2 ∈ cylBase D v w ∧
          locPart q.1 (ball (footPoint v w q.2) ‖footPoint v w q.2 - v‖) = 0} from ⟨hx, hN⟩), indicator_of_mem (show N ∈ {N : Config (Euc d) | locPart N B = 0} from hN)]
        rfl
      · rw [indicator_of_notMem (show (N, x) ∉ {q : Config (Euc d) × Euc d | q.2 ∈ cylBase D v w ∧
          locPart q.1 (ball (footPoint v w q.2) ‖footPoint v w q.2 - v‖) = 0} from fun h => hN h.2), indicator_of_notMem (show N ∉ {N : Config (Euc d) | locPart N B = 0} from hN)]
    simp_rw [heq]
    rw [lintegral_indicator_one hs]
    refine measure_congr ?_
    filter_upwards [hae] with N hN
    have hN' : locPart N = N := locPart_eq fun R => ne_top_of_le_ne_top hN (measure_mono (subset_univ _))
    apply propext
    show locPart N B = 0 ↔ N B = 0
    rw [hN']
  · rw [indicator_of_notMem hx]
    refine (lintegral_congr fun N => ?_).trans lintegral_zero
    exact indicator_of_notMem (fun h => hx h.1) _

/-- **(4.3), given the field.** -/
theorem lintegral_sumClip {D : Set (Euc d)} (hD : MeasurableSet D) {M : Config (Euc d)} [IsFiniteMeasure M] {L : Measure (Config (Euc d))}
    (hL : IsPoissonLaw M L) : ∫⁻ N, sumClip D N ∂L = ∫⁻ v, ∫⁻ w, voidF D M v w ∂M ∂M := by
  classical
  have hae : ∀ᵐ N ∂L, N univ ≠ ⊤ := by
    rw [hL.eq_finiteLaw]
    exact ae_finiteLaw_univ_ne_top M
  set F : Euc d → Euc d → Config (Euc d) → ℝ≥0∞ := fun v w N => if w = v then 0 else condClip D N v w with hF
  have hFm : Measurable fun p : Euc d × Euc d × Config (Euc d) => F p.1 p.2.1 p.2.2 := by
    refine Measurable.ite (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_fst) measurable_const ?_
    exact measurable_condClip hD (measurable_snd.comp measurable_snd) measurable_fst (measurable_fst.comp measurable_snd)
  have h1 : ∫⁻ N, sumClip D N ∂L = ∫⁻ N, ∫⁻ v, ∫⁻ w, F v w N ∂N ∂N ∂L := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with N hN
    have hN' : locPart N = N := locPart_eq fun R => ne_top_of_le_ne_top hN (measure_mono (subset_univ _))
    simp only [sumClip, piClip, hN', hF]
  rw [h1, hL.lintegral_mecke_two hFm (fun x N => by simp [hF])]
  refine lintegral_congr fun v => lintegral_congr fun w => ?_
  unfold voidF
  by_cases hvw : w = v
  · simp [hF, hvw]
  · simp only [hF, hvw, ↓reduceIte]
    exact lintegral_condClip_add_dirac hD hL (Ne.symm hvw)

end GMCTilings.Normalizer
