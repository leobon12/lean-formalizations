import LocalMeasureNonexistence.Adm.Basic
import LocalMeasureNonexistence.Root.Palm
import ConformalDimension.Rooting.Transfer

/-!
# Packet LOCEV: the locality event `E` of LM (20) and the Palm locality (21)

LM: `source/higher-dimensional-local-measure-nonexistence.txt` §5.1, (20) l. 435–446, (21) l. 448–451. Graph nodes
`LM:eq20` (contract `lm.eq20` v1) and `LM:eq21` (contract `lm.eq21` v1, route R′ under contract GCR C6 of
`planning/PACKETS-LM.md` §5.2: `X ↦ ĥ` on `hatP d`, `G_z ↦ rootField Q z`, `µ_Q ↦ canonGMC Q h̄`).

Headlines `measurableSet_locEvent`, `ae_hat_mem_locEvent`, `ae_ae_rooted_mem_locEvent` are copied byte-for-byte from the
normative probe `planning/drafts/PLAN-LM/Probe.lean` (l. 405–406, l. 409–411, l. 414–417).

Proofs.
* Measurability: `E` is a countable intersection (over `(i, j, s) : ℕ × ℕ × Finset (ℕ × ℕ)`) of sets `{f = g}` of two
  measurable `ℝ≥0∞`-valued maps `g ↦ m W (g|_W) (piece)` (`Measure.measurable_coe` ∘ `hm W` ∘ `measurable_restrictTo`).
* `ĥ ∈ E` a.s.: locality (2) of `m` for the admissible field `ĥ|_{ℝ^d}` (ADM `isAdmissible_hat`) and the subdomain
  `B_{ij}`, with `A = piece ⊆ B_{ij}`; countably many null sets (`ae_all_iff`).
* (21): PALM's `palm_hat` with `F(p, z) = 1{ĥ(p) ∉ E}`; the left side vanishes, so `∫ w_Q(z) P[G_z ∉ E] dz = 0` and
  `w_Q > 0` (CDIM `ae_eq_zero_of_lintegral_gmcWeight_mul_eq_zero`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd)

namespace LocalMeasureNonexistence.Root

variable {d : ℕ}

/-- The Boolean pieces of rational balls are Borel. -/
theorem measurableSet_pieceSet (i j : ℕ) (s : Finset (ℕ × ℕ)) : MeasurableSet (pieceSet d i j s) := by
  unfold pieceSet
  refine (TopologicalSpace.Opens.isOpen _).measurableSet.diff ?_
  exact MeasurableSet.biUnion s.countable_toSet fun k _ => (TopologicalSpace.Opens.isOpen _).measurableSet

/-- `g ↦ m W (g|_W) A` is measurable for a measurable `A ⊆ W`. -/
theorem measurable_assignment_restrictTo_apply (m : Assignment d) (W : Domain d) (hm : Measurable (m W))
    {A : Set W.1} (hA : MeasurableSet A) : Measurable fun g : DistRd d => m W (restrictTo W.1 g) A :=
  (Measure.measurable_coe hA).comp (hm.comp (measurable_restrictTo W.1))

/-- LOCEV (`LM:eq20`): the locality event is measurable. -/
theorem measurableSet_locEvent (m : Assignment d) (hm : ∀ U, Measurable (m U)) : MeasurableSet (locEvent m) := by
  have e : locEvent m = ⋂ (i : ℕ) (j : ℕ) (s : Finset (ℕ × ℕ)),
      {g : DistRd d | m (univD d) (restrictTo (univD d).1 g) (Subtype.val ⁻¹' pieceSet d i j s) =
        m (ratBallD d i j) (restrictTo (ratBallD d i j).1 g) (Subtype.val ⁻¹' pieceSet d i j s)} := by
    ext g; simp [locEvent]
  rw [e]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun s => ?_
  exact measurableSet_eq_fun
    (measurable_assignment_restrictTo_apply m _ (hm _) (measurable_subtype_coe (measurableSet_pieceSet i j s)))
    (measurable_assignment_restrictTo_apply m _ (hm _) (measurable_subtype_coe (measurableSet_pieceSet i j s)))

/-- The image of `piece ∩ B_{ij}` (as a subset of `B_{ij}`) in `ℝ^d` is the piece (as a subset of `ℝ^d`). -/
private theorem image_piece_eq (i j : ℕ) (s : Finset (ℕ × ℕ)) (hVU : (ratBallD d i j).1 ≤ (univD d).1) :
    (fun x : (ratBallD d i j).1 => (⟨x.1, hVU x.2⟩ : (univD d).1)) ''
        (Subtype.val ⁻¹' pieceSet d i j s) = Subtype.val ⁻¹' pieceSet d i j s := by
  ext ⟨y, hy⟩
  constructor
  · rintro ⟨x, hx, hxy⟩
    simp only [Subtype.mk.injEq] at hxy
    subst hxy
    exact hx
  · intro h
    exact ⟨⟨y, h.1⟩, h, rfl⟩

/-- LOCEV (`LM:eq20`): `ĥ ∈ E` a.s. -/
theorem ae_hat_mem_locEvent (hd : 2 ≤ d) (m : Assignment d) (hm : ∀ U, Measurable (m U)) (hloc : IsLocal hd m) :
    ∀ᵐ p ∂(hatP d), hatField p ∈ locEvent m := by
  have := isProbabilityMeasure_hatP hd
  have key : ∀ (i j : ℕ) (s : Finset (ℕ × ℕ)), ∀ᵐ p ∂(hatP d),
      m (univD d) (restrictTo (univD d).1 (hatField p)) (Subtype.val ⁻¹' pieceSet d i j s) =
        m (ratBallD d i j) (restrictTo (ratBallD d i j).1 (hatField p)) (Subtype.val ⁻¹' pieceSet d i j s) := by
    intro i j s
    have hVU : (ratBallD d i j).1 ≤ (univD d).1 := fun x _ => trivial
    filter_upwards [hloc (univD d) (hatP d) (fun p => restrictTo (univD d).1 (hatField p)) (Adm.isAdmissible_hat hd _)
      (ratBallD d i j) hVU] with p hp
    have h1 := hp (Subtype.val ⁻¹' pieceSet d i j s) (measurable_subtype_coe (measurableSet_pieceSet i j s))
    rwa [image_piece_eq i j s hVU, restrictOn_restrictTo] at h1
  simp only [locEvent, Set.mem_ofPred_eq, ae_all_iff]
  exact key

/-- `ĥ` evaluated at the shifted reference point is the rooted field. -/
theorem hatField_shift_eq_rootField (Q : ℝ) (z : Rd d) (p : DistRd d × ℝ) :
    hatField (p.1 + GMCTilings.Normalizer.insF Q z, p.2) = rootField Q z p := by
  simp only [hatField, rootField]
  rw [add_comm (addConst _ _), add_addConst, add_comm]

/-- `p ↦ rootField Q z p` is measurable. -/
theorem measurable_rootField (hd : 2 ≤ d) (Q : ℝ) (z : Rd d) : Measurable (rootField (d := d) Q z) := by
  have e : rootField (d := d) Q z = fun p => hatField (p.1 + GMCTilings.Normalizer.insF Q z, p.2) := by
    funext p; exact (hatField_shift_eq_rootField Q z p).symm
  rw [e]
  exact Adm.measurable_hatField.comp
    ((GMCTilings.Normalizer.measurable_add_insF hd Q measurable_fst measurable_const).prodMk measurable_snd)

/-- The Palm form of (21): for a.e. root `z`, `P[G_z ∉ E] = 0`. -/
theorem ae_hatP_rooted_notMem_locEvent_eq_zero (hd : 2 ≤ d) {Q : ℝ} (hQ : 0 < Q) (hQd : Q < Real.sqrt (2 * d))
    (m : Assignment d) (hm : ∀ U, Measurable (m U)) (hloc : IsLocal hd m) :
    ∀ᵐ z ∂(volume : Measure (Rd d)), (hatP d) {p | rootField Q z p ∉ locEvent m} = 0 := by
  have := isProbabilityMeasure_hatP hd
  set S : Set (DistRd d) := (locEvent m)ᶜ with hS
  have hSm : MeasurableSet S := (measurableSet_locEvent m hm).compl
  set F : (DistRd d × ℝ) × Rd d → ℝ≥0∞ := fun q => S.indicator 1 (hatField q.1) with hF
  have hFm : Measurable F := (measurable_one.indicator hSm).comp (Adm.measurable_hatField.comp measurable_fst)
  have palm := palm_hat hd hQ hQd hFm
  -- the left side vanishes
  have hL : ∫⁻ p, ∫⁻ z, F (p, z) ∂(LBMHigherDim.canonGMC Q p.1) ∂(hatP d) = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_hat_mem_locEvent hd m hm hloc] with p hp
    have : S.indicator (1 : DistRd d → ℝ≥0∞) (hatField p) = 0 := indicator_of_notMem (by simpa [hS] using hp) _
    simp only [hF, this, lintegral_zero]
  rw [hL] at palm
  -- the right integrand
  set f : Rd d → ℝ≥0∞ := fun z => ∫⁻ p, F ((p.1 + GMCTilings.Normalizer.insF Q z, p.2), z) ∂(hatP d) with hfdef
  have hfm : Measurable f := by
    have hj : Measurable fun q : Rd d × (DistRd d × ℝ) =>
        F ((q.2.1 + GMCTilings.Normalizer.insF Q q.1, q.2.2), q.1) :=
      hFm.comp (((GMCTilings.Normalizer.measurable_add_insF hd Q measurable_snd.fst measurable_fst).prodMk
        measurable_snd.snd).prodMk measurable_fst)
    exact hj.lintegral_prod_right'
  have hf0 := ConformalDimension.Rooting.ae_eq_zero_of_lintegral_gmcWeight_mul_eq_zero Q hfm palm.symm
  filter_upwards [hf0] with z hz
  have hfz : f z = (hatP d) {p | rootField Q z p ∉ locEvent m} := by
    have e : (fun p : DistRd d × ℝ => F ((p.1 + GMCTilings.Normalizer.insF Q z, p.2), z)) =
        (rootField Q z ⁻¹' S).indicator 1 := by
      funext p
      simp only [hF, hatField_shift_eq_rootField]
      rfl
    simp only [hfdef, e]
    rw [lintegral_indicator_one ((measurable_rootField hd Q z) hSm)]
    rfl
  rw [← hfz]; exact hz

/-- LOCEV (`LM:eq21`): for a.e. root `z`, the rooted field lies in `E` a.s. -/
theorem ae_ae_rooted_mem_locEvent (hd : 2 ≤ d) {Q : ℝ} (hQ : 0 < Q) (hQd : Q < Real.sqrt (2 * d))
    (m : Assignment d) (hm : ∀ U, Measurable (m U)) (hloc : IsLocal hd m) :
    ∀ᵐ z ∂(volume : Measure (Rd d)), ∀ᵐ p ∂(hatP d), rootField Q z p ∈ locEvent m := by
  filter_upwards [ae_hatP_rooted_notMem_locEvent_eq_zero hd hQ hQd m hm hloc] with z hz
  exact ae_iff.2 hz

/-- Graph node `LM:eq20` (contract `lm.eq20` v1; LM (20), l. 435–447): the event `E` (`locEvent m`, DEF-A) is measurable and
the admissible reference field lies in it almost surely (`P[X ∈ E] = 1`, route R′ under GCR C6: `X ↦ ĥ` on `hatP`). -/
theorem lm_eq20 (hd : 2 ≤ d) (m : Assignment d) (hm : ∀ U, Measurable (m U)) (hloc : IsLocal hd m) :
    MeasurableSet (locEvent m) ∧ (hatP d) {p | hatField p ∈ locEvent m} = 1 := by
  have := isProbabilityMeasure_hatP hd
  refine ⟨measurableSet_locEvent m hm, ?_⟩
  show (hatP d) (hatField ⁻¹' locEvent m) = 1
  rw [← prob_compl_eq_zero_iff ((measurableSet_locEvent m hm).preimage Adm.measurable_hatField)]
  exact ae_iff.1 (ae_hat_mem_locEvent hd m hm hloc)

/-- Graph node `LM:eq21` (contract `lm.eq21` v1; LM (21), l. 448–451), route R′ under GCR C6 (`G_z ↦ rootField Q z`):
for every bounded Borel set `V`, `P[G_z ∈ E] = 1` for Lebesgue-almost every `z ∈ V`. -/
theorem lm_eq21 (hd : 2 ≤ d) {Q : ℝ} (hQ : 0 < Q) (hQd : Q < Real.sqrt (2 * d))
    (m : Assignment d) (hm : ∀ U, Measurable (m U)) (hloc : IsLocal hd m) (V : Set (Rd d))
    (_hVb : Bornology.IsBounded V) (_hV : MeasurableSet V) :
    ∀ᵐ z ∂((volume : Measure (Rd d)).restrict V), (hatP d) {p | rootField Q z p ∈ locEvent m} = 1 := by
  have := isProbabilityMeasure_hatP hd
  refine ae_restrict_of_ae ?_
  filter_upwards [ae_hatP_rooted_notMem_locEvent_eq_zero hd hQ hQd m hm hloc] with z hz
  show (hatP d) (rootField Q z ⁻¹' locEvent m) = 1
  rw [← prob_compl_eq_zero_iff ((measurableSet_locEvent m hm).preimage (measurable_rootField hd Q z))]
  exact hz

end LocalMeasureNonexistence.Root
