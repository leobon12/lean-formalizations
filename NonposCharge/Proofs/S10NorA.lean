import NonposCharge.Defs.S10
import NonposCharge.Checks.S10
import NonposCharge.Proofs.S11FinA
import NonposCharge.Proofs.S09Loc

/-!
# Lemma 10.8 (`lem:normalize`), first part: multiples `c D` of a metric

`c D` commutes with weights and changes of coordinates; `(c,D) ↦ c D` is measurable; the set `leSet c` is measurable and is `{E ≤ c D}` for locally regular metrics.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Nor

variable {d : ℕ}

theorem ofReal_ne_zero (c : PosReal) : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 c.2).ne'

theorem ofReal_mul (a c : PosReal) : ENNReal.ofReal ((a * c : PosReal) : ℝ) = ENNReal.ofReal a * ENNReal.ofReal c := by
  rw [Positive.val_mul, ENNReal.ofReal_mul a.2.le]

theorem smulMet_smulMet (a c : PosReal) (D : ExtMetric (Space d)) : smulMet a (smulMet c D) = smulMet (a * c) D := by
  refine ExtMetric.ext fun ⟨x, y⟩ => ?_
  rw [smulMet_apply, smulMet_apply, smulMet_apply, ofReal_mul, mul_assoc]

theorem smulMet_one (D : ExtMetric (Space d)) : smulMet 1 D = D := by
  refine ExtMetric.ext fun ⟨x, y⟩ => ?_
  rw [smulMet_apply, Positive.val_one, ENNReal.ofReal_one, one_mul]

theorem smulMet_affMet (a c r : PosReal) (z : Space d) (D : ExtMetric (Space d)) :
    smulMet a (affMet c r z D) = affMet (a * c) r z D := by
  refine ExtMetric.ext fun ⟨x, y⟩ => ?_
  rw [smulMet_apply, affMet_apply, affMet_apply, ofReal_mul, mul_assoc]

theorem affMet_smulMet (a c r : PosReal) (z : Space d) (D : ExtMetric (Space d)) :
    affMet c r z (smulMet a D) = affMet (c * a) r z D := by
  refine ExtMetric.ext fun ⟨x, y⟩ => ?_
  rw [affMet_apply, affMet_apply, smulMet_apply, ofReal_mul, mul_assoc]

theorem isLocallyRegular_smulMet {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (c : PosReal) :
    IsLocallyRegular (smulMet c D) := affMet_isLocallyRegular hD c 1 0

/-! ### Weights -/

theorem continuous_to_smulMet (c : PosReal) (D : ExtMetric (Space d)) : Continuous ((smulMet c D).pt ∘ D.val) := by
  have h : LipschitzWith (c : ℝ).toNNReal ((smulMet c D).pt ∘ D.val) := fun x y => (smulMet_apply c D x y).le
  exact h.continuous

theorem continuous_from_smulMet (c : PosReal) (D : ExtMetric (Space d)) : Continuous (D.pt ∘ (smulMet c D).val) := by
  have h : LipschitzWith ((c⁻¹ : PosReal) : ℝ).toNNReal (D.pt ∘ (smulMet c D).val) := fun x y => by
    have h1 : ∀ x y : Space d, D (x, y) = ENNReal.ofReal (c⁻¹ : PosReal) * smulMet c D (x, y) := fun x y => by
      rw [← smulMet_apply, smulMet_smulMet, inv_mul_cancel, smulMet_one]
    exact (h1 x y).le
  exact h.continuous

theorem weightedDistOn_smulMet_le (c : PosReal) (D : ExtMetric (Space d)) (w : Space d → ℝ) (p : Space d × Space d) :
    (smulMet c D).weightedDistOn w univ p ≤ ENNReal.ofReal c * D.weightedDistOn w univ p := by
  unfold ExtMetric.weightedDistOn weylDistOn
  simp only [ENNReal.mul_iInf_of_ne (ofReal_ne_zero c) ENNReal.ofReal_ne_top]
  refine le_iInf fun P => le_iInf fun hP => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun _ => ?_
  have hlen : ∀ u v : ℝ, curveLength ((smulMet c D).pt ∘ D.val ∘ P) u v = ENNReal.ofReal c * curveLength P u v :=
    fun u v => (affMet_len c 1 0 D (D.val ∘ P) u v).trans (by
      have : affE (1 : PosReal) (0 : Space d) ∘ (D.val ∘ P) = D.val ∘ P := funext fun t => by
        simp [affE_apply]
      rw [this]; rfl)
  refine iInf_le_of_le ((smulMet c D).pt ∘ D.val ∘ P) (iInf_le_of_le ((continuous_to_smulMet c D).comp_continuousOn hP)
    (iInf_le_of_le h0 (iInf_le_of_le h1 (iInf_le_of_le (fun t _ => ⟨D.val (P t), mem_univ _, rfl⟩) ?_))))
  refine partitionSup_le fun q => ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl (le_partitionSup q))
  unfold IccPartition.sum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  beta_reduce
  rw [hlen, mul_left_comm]; rfl

theorem weightedDistOn_smulMet (c : PosReal) (D : ExtMetric (Space d)) (w : Space d → ℝ) (p : Space d × Space d) :
    (smulMet c D).weightedDistOn w univ p = ENNReal.ofReal c * D.weightedDistOn w univ p := by
  refine le_antisymm (weightedDistOn_smulMet_le c D w p) ?_
  have h := mul_le_mul' (le_refl (ENNReal.ofReal c)) (weightedDistOn_smulMet_le c⁻¹ (smulMet c D) w p)
  rwa [smulMet_smulMet, inv_mul_cancel, smulMet_one, ← mul_assoc, ← ofReal_mul, mul_inv_cancel, Positive.val_one,
    ENNReal.ofReal_one, one_mul] at h

/-- `w · (c D) = c (w · D)`, for every extended metric and every weight (also in the default case of `weylMet`). -/
theorem weylMet_smulMet (c : PosReal) (D : ExtMetric (Space d)) (w : Space d → ℝ) :
    weylMet (smulMet c D) w = smulMet c (weylMet D w) := by
  by_cases h : Continuous (w ∘ D.val) ∧ ∀ x, 0 < w x
  · have h' : Continuous (w ∘ (smulMet c D).val) := h.1.comp (continuous_from_smulMet c D)
    refine ExtMetric.ext fun ⟨x, y⟩ => ?_
    rw [smulMet_apply, weylMet, weylMet, dite_eq_left ⟨h', h.2⟩, dite_eq_left h]
    exact weightedDistOn_smulMet c D w (x, y)
  · have h' : ¬ (Continuous (w ∘ (smulMet c D).val) ∧ ∀ x, 0 < w x) := fun h1 =>
      h ⟨h1.1.comp (continuous_to_smulMet c D), h1.2⟩
    rw [weylMet, weylMet, dite_eq_right h', dite_eq_right h]

/-! ### The spaces `LSC(F)` -/

theorem epiOn_mono (F : Closeds (Space d)) {φ ψ : F × F → ℝ≥0∞} (h : φ ≤ ψ) (p : F × F) : epiOn F φ p ≤ epiOn F ψ p :=
  iSup_le fun g => le_iSup (fun g : {g : F × F → ℝ≥0∞ // LowerSemicontinuous g ∧ g ≤ ψ} => g.1 p) ⟨g.1, g.2.1, g.2.2.trans h⟩

/-- `c f` for `f ∈ LSC(F)`. -/
def smulLSC {F : Closeds (Space d)} (c : PosReal) (f : LSCOn F) : LSCOn F :=
  ⟨fun p => ENNReal.ofReal c * f p,
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp_lowerSemicontinuous f.2 fun _ _ h => mul_le_mul' le_rfl h⟩

theorem epiOn_smul_ge (F : Closeds (Space d)) (c : PosReal) (φ : F × F → ℝ≥0∞) (p : F × F) :
    ENNReal.ofReal c * epiOn F φ p ≤ epiOn F (fun q => ENNReal.ofReal c * φ q) p :=
  le_iSup (fun g : {g : F × F → ℝ≥0∞ // LowerSemicontinuous g ∧ g ≤ fun q => ENNReal.ofReal c * φ q} => g.1 p)
    ⟨fun q => smulLSC c (epiOn F φ) q, (smulLSC c (epiOn F φ)).2, fun q => mul_le_mul' le_rfl (epiOn_le F φ q)⟩

theorem epiOn_smul (F : Closeds (Space d)) (c : PosReal) (φ : F × F → ℝ≥0∞) :
    epiOn F (fun q => ENNReal.ofReal c * φ q) = smulLSC c (epiOn F φ) := by
  refine Appendix.EpigraphFun.ext fun p => le_antisymm ?_ (epiOn_smul_ge F c φ p)
  have h := mul_le_mul' (le_refl (ENNReal.ofReal c)) (epiOn_smul_ge F c⁻¹ (fun q => ENNReal.ofReal c * φ q) p)
  have h1 : ENNReal.ofReal c * ENNReal.ofReal (c⁻¹ : PosReal) = 1 := by
    rw [← ofReal_mul, mul_inv_cancel, Positive.val_one, ENNReal.ofReal_one]
  have h2 : (fun q => ENNReal.ofReal (c⁻¹ : PosReal) * (ENNReal.ofReal c * φ q)) = φ := funext fun q => by
    rw [← mul_assoc, mul_comm (ENNReal.ofReal _), h1, one_mul]
  rw [← mul_assoc, h1, one_mul, h2] at h
  exact h

theorem fam_smulMet (c : PosReal) (D : ExtMetric (Space d)) (F : Polycube d) : (smulMet c D).fam F = smulLSC c (D.fam F) := by
  rw [ExtMetric.fam, ExtMetric.fam, ← epiOn_smul]
  congr 1
  exact funext fun p => internal_smulMet c D F p

theorem continuous_smulLSC (F : Closeds (Space d)) : Continuous fun q : PosReal × LSCOn F => smulLSC q.1 q.2 := by
  have := (lscOn_compact_metrizable F).2
  refine continuous_iff_seqContinuous.2 fun q q₀ hq => ?_
  have h1 : Tendsto (fun n => (q n).1) atTop (𝓝 q₀.1) := (continuous_fst.tendsto _).comp hq
  have h2 : Tendsto (fun n => (q n).2) atTop (𝓝 q₀.2) := (continuous_snd.tendsto _).comp hq
  have hc : Tendsto (fun n => ENNReal.ofReal ((q n).1 : ℝ)) atTop (𝓝 (ENNReal.ofReal (q₀.1 : ℝ))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp ((continuous_subtype_val.tendsto _).comp h1)
  obtain ⟨h3, h4⟩ := (lscOn_tendsto_iff F _ _).1 h2
  refine (lscOn_tendsto_iff F _ _).2 ⟨fun p x hp => ?_, fun x => ?_⟩
  · refine (mul_le_mul' hc.liminf_eq.ge (h3 p x hp)).trans ?_
    exact ENNReal.le_liminf_mul
  · obtain ⟨p, hp, hlim⟩ := h4 x
    exact ⟨p, hp, ENNReal.Tendsto.mul hc (Or.inl (ofReal_ne_zero _)) hlim (Or.inr ENNReal.ofReal_ne_top)⟩

theorem secondCountable_lscOn (F : Closeds (Space d)) : SecondCountableTopology (LSCOn F) := by
  have := (lscOn_compact_metrizable F).1
  have := (lscOn_compact_metrizable F).2
  let _ := metrizableSpaceMetric (LSCOn F)
  infer_instance

/-- `(c,D) ↦ c D` is measurable. -/
theorem measurable_smulMet : Measurable fun q : PosReal × ExtMetric (Space d) => smulMet q.1 q.2 := by
  have hreg : ∀ q : PosReal × ExtMetric (Space d), IsLocallyRegular (smulMet q.1 q.2) ↔ IsLocallyRegular q.2 := fun q =>
    ⟨fun h => by simpa only [smulMet_smulMet, inv_mul_cancel, smulMet_one] using isLocallyRegular_smulMet h q.1⁻¹,
      fun h => isLocallyRegular_smulMet h q.1⟩
  refine measurable_extMetric_iff.2 ⟨measurable_pi_iff.2 fun F => ?_, by
    simp only [hreg]; exact measurable_snd measurableSet_isLocallyRegular⟩
  have := secondCountable_lscOn (d := d) F.1
  simp only [fam_smulMet]
  exact (continuous_smulLSC F.1).measurable.comp (measurable_fst.prodMk ((measurable_pi_apply F).comp (measurable_fam.comp measurable_snd)))

theorem isClosed_le_lscOn (F : Closeds (Space d)) : IsClosed {q : LSCOn F × LSCOn F | ∀ p, q.2 p ≤ q.1 p} := by
  have := (lscOn_compact_metrizable F).2
  refine IsSeqClosed.isClosed fun q q₀ hq hlim p => ?_
  have h1 := (lscOn_tendsto_iff F _ _).1 ((continuous_fst.tendsto _).comp hlim)
  have h2 := (lscOn_tendsto_iff F _ _).1 ((continuous_snd.tendsto _).comp hlim)
  obtain ⟨x, hx, hxl⟩ := h1.2 p
  exact (h2.1 x p hx).trans ((liminf_le_liminf (Eventually.of_forall fun n => hq n (x n))).trans hxl.liminf_eq.le)

/-! ### The event `E ≤ c D` -/

/-- The pairs `(D,E)` with `E(·,·;F) ≤ c D(·,·;F)` for all polycubes. -/
def leSet (d : ℕ) (c : PosReal) : Set (ExtMetric (Space d) × ExtMetric (Space d)) :=
  {p | ∀ (F : Polycube d) (q : F.1 × F.1), p.2.fam F q ≤ (smulMet c p.1).fam F q}

theorem measurableSet_leSet (c : PosReal) : MeasurableSet (leSet d c) := by
  have h : leSet d c = ⋂ F : Polycube d, (fun p : ExtMetric (Space d) × ExtMetric (Space d) => ((smulMet c p.1).fam F, p.2.fam F)) ⁻¹'
      {q : LSCOn F.1 × LSCOn F.1 | ∀ p, q.2 p ≤ q.1 p} := by
    ext p; simp only [leSet, mem_ofPred_eq, mem_iInter, mem_preimage]
  rw [h]
  refine MeasurableSet.iInter fun F => ?_
  have := secondCountable_lscOn (d := d) F.1
  refine (Measurable.prodMk ?_ ?_) (isClosed_le_lscOn F.1).measurableSet
  · exact (measurable_pi_apply F).comp (measurable_fam.comp (measurable_smulMet.comp (measurable_const.prodMk measurable_fst)))
  · exact (measurable_pi_apply F).comp (measurable_fam.comp measurable_snd)

theorem internal_mono {D E : ExtMetric (Space d)} (h : ∀ x y, E (x, y) ≤ D (x, y)) (F : Set (Space d)) (p : F × F) :
    E.internal F p ≤ D.internal F p := by
  have hl : LipschitzWith 1 (E.pt ∘ D.val) := fun x y => by rw [ENNReal.coe_one, one_mul]; exact h x y
  refine le_iInf fun γ => ?_
  refine (internalEDist_le_pathLength (γ.1.map hl.continuous) fun t => ?_).trans ?_
  · obtain ⟨x, hx, he⟩ := γ.2 t
    exact ⟨x, hx, by rw [Path.map_coe, Function.comp_apply, ← he]; rfl⟩
  · have h1 := (hl.lipschitzOnWith (s := univ)).comp_eVariationOn_le (g := γ.1.extend) (s := Icc 0 1) fun _ _ => mem_univ _
    rw [ENNReal.coe_one, one_mul] at h1
    have h2 : (γ.1.map hl.continuous).extend = (E.pt ∘ D.val) ∘ γ.1.extend := by
      ext t; simp only [Path.extend, IccExtend]; rfl
    show eVariationOn (γ.1.map hl.continuous).extend (Icc 0 1) ≤ eVariationOn γ.1.extend (Icc 0 1)
    rw [h2]; exact h1

theorem mem_leSet_iff {c : PosReal} {D E : ExtMetric (Space d)} (hD : IsLocallyRegular D) (hE : IsLocallyRegular E) :
    (D, E) ∈ leSet d c ↔ ∀ x y, E (x, y) ≤ ENNReal.ofReal c * D (x, y) := by
  constructor
  · intro h x y
    rw [← smulMet_apply, ← famInf_fam hE, ← famInf_fam (isLocallyRegular_smulMet hD c)]
    exact iInf_mono fun F => iInf_mono fun h1 => iInf_mono fun h2 => h F _
  · exact fun h F q => epiOn_mono F.1 (fun x => internal_mono (fun x y => (h x y).trans (smulMet_apply c D x y).ge) F x) q

/-! ### Inequalities and weights -/

theorem weightedDistOn_mono {D E : ExtMetric (Space d)} (h : ∀ x y, E (x, y) ≤ D (x, y)) (w : Space d → ℝ) (p : Space d × Space d) :
    E.weightedDistOn w univ p ≤ D.weightedDistOn w univ p := by
  have hl : LipschitzWith 1 (E.pt ∘ D.val) := fun x y => by rw [ENNReal.coe_one, one_mul]; exact h x y
  refine le_weylDistOn fun P hP h0 h1 _ => ?_
  have hlen : ∀ u v : ℝ, curveLength (E.pt ∘ D.val ∘ P) u v ≤ curveLength P u v := fun u v => by
    have h1 := (hl.lipschitzOnWith (s := univ)).comp_eVariationOn_le (g := P) (s := Icc u v) fun _ _ => mem_univ _
    rwa [ENNReal.coe_one, one_mul] at h1
  refine iInf_le_of_le (E.pt ∘ D.val ∘ P) (iInf_le_of_le (hl.continuous.comp_continuousOn hP)
    (iInf_le_of_le h0 (iInf_le_of_le h1 (iInf_le_of_le (fun t _ => ⟨D.val (P t), mem_univ _, rfl⟩) ?_))))
  refine partitionSup_le fun q => le_trans ?_ (le_partitionSup q)
  exact Finset.sum_le_sum fun i _ => mul_le_mul' le_rfl (hlen _ _)

theorem weylMet_mono {D E : ExtMetric (Space d)} (hD : IsLocallyRegular D) (hE : IsLocallyRegular E)
    (h : ∀ x y, E (x, y) ≤ D (x, y)) {w : Space d → ℝ} (hw : Continuous w) (hpos : ∀ x, 0 < w x) (x y : Space d) :
    weylMet E w (x, y) ≤ weylMet D w (x, y) := by
  rw [weylMet_eq (hw.comp hD.continuous_val) hpos, weylMet_eq (hw.comp hE.continuous_val) hpos]
  exact weightedDistOn_mono h w (x, y)

theorem weylMet_const {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (c : PosReal) : weylMet D (fun _ => (c : ℝ)) = smulMet c D := by
  refine ExtMetric.ext fun ⟨x, y⟩ => ?_
  rw [hD.weylMet_apply continuous_const (fun _ => c.2), weyl_const D hD.isLength c.2, smulMet_apply]

theorem weylMet_le_iff {D E : ExtMetric (Space d)} (hD : IsLocallyRegular D) (hE : IsLocallyRegular E) {w : Space d → ℝ}
    (hw : Continuous w) (hpos : ∀ x, 0 < w x) :
    (∀ x y, weylMet E w (x, y) ≤ weylMet D w (x, y)) ↔ ∀ x y, E (x, y) ≤ D (x, y) := by
  refine ⟨fun h => ?_, fun h => weylMet_mono hD hE h hw hpos⟩
  have hw' : Continuous fun x => (w x)⁻¹ := hw.inv₀ fun x => (hpos x).ne'
  have hpos' : ∀ x, 0 < (w x)⁻¹ := fun x => inv_pos.2 (hpos x)
  have hback : ∀ {D : ExtMetric (Space d)}, IsLocallyRegular D → weylMet (weylMet D w) (fun x => (w x)⁻¹) = D := fun {D} hD => by
    rw [weylMet_weylMet hD hw hpos hw' hpos']
    have h1 : (fun x => (w x)⁻¹ * w x) = fun _ => ((1 : PosReal) : ℝ) := funext fun x => inv_mul_cancel₀ (hpos x).ne'
    rw [h1, weylMet_const hD, smulMet_one]
  have h2 := weylMet_mono (weylMet_isLocallyRegular hD hw hpos) (weylMet_isLocallyRegular hE hw hpos) h hw' hpos'
  rwa [hback hD, hback hE] at h2

/-! ### The metrics `D^{z,j}` -/

theorem zoomMet_smulMet (ξ : ℝ) (k a : PosReal) (f : Space d → ℝ) (z : Space d) (j : ℕ) (D : ExtMetric (Space d)) :
    zoomMet ξ k f z j (smulMet a D) = smulMet a (zoomMet ξ k f z j D) := by
  rw [zoomMet, zoomMet, weylMet_smulMet, affMet_smulMet, smulMet_affMet, mul_comm]

theorem zoomMet_eq (ξ : ℝ) (k : PosReal) (f : Space d → ℝ) (z : Space d) (j : ℕ) (D : ExtMetric (Space d)) :
    zoomMet ξ k f z j D = smulMet k⁻¹ (zoomMet ξ 1 f z j D) := by
  rw [zoomMet, zoomMet, smulMet_affMet, inv_one, mul_one, mul_comm]

theorem continuous_expw (ξ : ℝ) {f : Space d → ℝ} (hf : Continuous f) : Continuous fun x => Real.exp (-ξ * f x) :=
  Real.continuous_exp.comp (continuous_const.mul hf)

theorem zoomMet_isLocallyRegular (ξ : ℝ) (k : PosReal) {f : Space d → ℝ} (hf : Continuous f) (z : Space d) (j : ℕ)
    {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) : IsLocallyRegular (zoomMet ξ k f z j D) :=
  affMet_isLocallyRegular (weylMet_isLocallyRegular hD (continuous_expw ξ hf) fun _ => Real.exp_pos _) _ _ _

theorem zoomMet_le_iff (ξ : ℝ) (k : PosReal) {f : Space d → ℝ} (hf : Continuous f) (z : Space d) (j : ℕ)
    {D E : ExtMetric (Space d)} (hD : IsLocallyRegular D) (hE : IsLocallyRegular E) :
    (∀ x y, zoomMet ξ k f z j E (x, y) ≤ zoomMet ξ k f z j D (x, y)) ↔ ∀ x y, E (x, y) ≤ D (x, y) := by
  rw [← weylMet_le_iff hD hE (continuous_expw ξ hf) fun _ => Real.exp_pos _]
  have hc : ∀ c : PosReal, ∀ a b : ℝ≥0∞, ENNReal.ofReal c * a ≤ ENNReal.ofReal c * b ↔ a ≤ b := fun c a b =>
    ENNReal.mul_le_mul_iff_right (ofReal_ne_zero c) ENNReal.ofReal_ne_top
  constructor
  · intro h x y
    have h1 := h ((affE (twoPow (-(j : ℝ))) z).symm x) ((affE (twoPow (-(j : ℝ))) z).symm y)
    rw [zoomMet, zoomMet, affMet_apply, affMet_apply, hc] at h1
    simpa only [← affE_apply, Equiv.apply_symm_apply] using h1
  · intro h x y
    rw [zoomMet, zoomMet, affMet_apply, affMet_apply, hc]
    exact h _ _

/-- `E^{z,j} ≤ c D^{z,j}` with the constants `k'` for `E` and `k` for `D` is `E ≤ c (k'/k) D`. -/
theorem zoomMet_le_mul_iff (ξ : ℝ) (k k' c : PosReal) {f : Space d → ℝ} (hf : Continuous f) (z : Space d) (j : ℕ)
    {D E : ExtMetric (Space d)} (hD : IsLocallyRegular D) (hE : IsLocallyRegular E) :
    (∀ x y, zoomMet ξ k' f z j E (x, y) ≤ ENNReal.ofReal c * zoomMet ξ k f z j D (x, y)) ↔
      ∀ x y, E (x, y) ≤ ENNReal.ofReal ((c * (k' * k⁻¹) : PosReal) : ℝ) * D (x, y) := by
  simp only [← smulMet_apply]
  rw [← zoomMet_le_iff ξ k' hf z j (isLocallyRegular_smulMet hD _) hE, zoomMet_smulMet, zoomMet_eq ξ k, zoomMet_eq ξ k' f z j D,
    smulMet_smulMet, smulMet_smulMet, show c * (k' * k⁻¹) * k'⁻¹ = c * k⁻¹ by rw [mul_comm k', ← mul_assoc, mul_inv_cancel_right]]

end NonposCharge.Proofs.Nor
