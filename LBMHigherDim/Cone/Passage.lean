import LBMHigherDim.Cone.Forget
import Mathlib

/-!
# First passages: level shift and passage after a time (blueprint L5, Lemma L5.9(c), (e))

* `firstPassage_add_const`, `recenter_add_const` (Lemma L5.9(c)): `σ_b(S + c) = σ_{b+c}(S)` and `R_b(S + c) = R_{b+c}(S)`, for
  every path.
* `freezeAt u S = S(max(·, u))`, a function of `S|_{[u,∞)}` (`measurable_freezeAt`), and Lemma L5.9(e) in the form
  `recenter_freezeAt`: if `S` is sublinear and `S_t − κt > −b` for all `t ≤ τ'` (`u ≤ τ'`), then `R_b(freezeAt u S)` and `R_b(S)`
  agree on `[u − τ', ∞)`. So, on that event, membership of `R_b S` in an event of `σ(ω(t) : t ≥ T)` is decided by
  `S|_{[u,∞)}` (`mem_iff_recenterM_freezeAt`), with `τ' = u + max(−T, 0)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open GMCTilings GMCTilings.Cone

/-! ### Measurability of `C(ℝ, ℝ)`-valued maps through evaluations -/

/-- A map into `C(ℝ, ℝ)` is measurable as soon as every evaluation is (`ContinuousMap.borel_eq_iSup_comap_eval`). -/
lemma measurable_continuousMap_of_eval {α : Type*} {m : MeasurableSpace α} {F : α → C(ℝ, ℝ)}
    (h : ∀ t : ℝ, Measurable[m] fun a => F a t) : Measurable[m] F := by
  refine measurable_iff_comap_le.2 ?_
  show MeasurableSpace.comap F (borel C(ℝ, ℝ)) ≤ m
  rw [ContinuousMap.borel_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
  refine iSup_le fun t => ?_
  rw [MeasurableSpace.comap_comp]
  exact (h t).comap_le

/-! ### Level shift (Lemma L5.9(c)) -/

lemma firstPassage_add_const (κ : ℝ) (S : C(ℝ, ℝ)) (b c : ℝ) :
    firstPassage κ (S + ContinuousMap.const ℝ c) b = firstPassage κ S (b + c) := by
  unfold firstPassage
  congr 1
  ext t
  simp only [mem_ofPred_eq, ContinuousMap.add_apply, ContinuousMap.const_apply]
  constructor <;> intro h <;> linarith

lemma pathShift_add_const (t : ℝ) (S : C(ℝ, ℝ)) (c : ℝ) :
    pathShift t (S + ContinuousMap.const ℝ c) = pathShift t S := by
  ext u
  simp [pathShift]

/-- **Lemma L5.9(c)**: `R_b(S + c) = R_{b+c}(S)`. -/
lemma recenter_add_const (κ : ℝ) (S : C(ℝ, ℝ)) (b c : ℝ) :
    recenter κ b (S + ContinuousMap.const ℝ c) = recenter κ (b + c) S := by
  rw [recenter, recenter, firstPassage_add_const, pathShift_add_const]

lemma isSublinear_add_const {S : C(ℝ, ℝ)} (hS : IsSublinear S) (c : ℝ) :
    IsSublinear (S + ContinuousMap.const ℝ c) := fun ε hε => by
  obtain ⟨C, hC⟩ := hS ε hε
  refine ⟨C + |c|, fun t => ?_⟩
  simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]
  have := hC t
  have := abs_add_le (S t) c
  linarith

/-! ### The frozen path and the passage after a time (Lemma L5.9(e)) -/

/-- `S(max(·, u))`: the path made constant before `u`. -/
def freezeAt (u : ℝ) (S : C(ℝ, ℝ)) : C(ℝ, ℝ) := ⟨fun t => S (max t u), by fun_prop⟩

lemma freezeAt_apply (u t : ℝ) (S : C(ℝ, ℝ)) : freezeAt u S t = S (max t u) := rfl

/-- `freezeAt u` is measurable for `σ(S_t : t ≥ u)` (GMCTilings' `Forgetting.tailP u`). -/
lemma measurable_freezeAt (u : ℝ) : Measurable[Forgetting.tailP u] (freezeAt u) := by
  refine measurable_continuousMap_of_eval fun t => ?_
  have hs : 0 ≤ max t u - u := by have := le_max_right t u; linarith
  have h1 : Measurable fun f : ℝ≥0 → ℝ => f ⟨max t u - u, hs⟩ := measurable_pi_apply _
  have h2 : Measurable[Forgetting.tailP u] fun (S : C(ℝ, ℝ)) (s : ℝ≥0) => S (u + s) :=
    Measurable.of_comap_le le_rfl
  have := h1.comp h2
  convert this using 2 with S
  show S (max t u) = S (u + (max t u - u))
  congr 1; ring

lemma isSublinear_freezeAt {S : C(ℝ, ℝ)} (hS : IsSublinear S) (u : ℝ) : IsSublinear (freezeAt u S) := fun ε hε => by
  obtain ⟨C, hC⟩ := hS ε hε
  refine ⟨C + ε * |u|, fun t => ?_⟩
  rw [freezeAt_apply]
  rcases le_total t u with htu | htu
  · rw [max_eq_right htu]
    have := hC u
    have : 0 ≤ ε * |t| := mul_nonneg hε.le (abs_nonneg t)
    linarith
  · rw [max_eq_left htu]
    have := hC t
    have : 0 ≤ ε * |u| := mul_nonneg hε.le (abs_nonneg u)
    linarith

/-- The hitting sets of `−b` by the drifted paths of `S` and `freezeAt u S` agree, if the drift of `S` stays above `−b` up to
`τ' ≥ u`. -/
lemma setOf_drift_freezeAt {κ : ℝ} (hκ : 0 < κ) {S : C(ℝ, ℝ)} {u τ' b : ℝ} (huτ : u ≤ τ')
    (hG : ∀ t ≤ τ', -b < S t - κ * t) :
    {t | freezeAt u S t - κ * t = -b} = {t | S t - κ * t = -b} := by
  ext t
  simp only [mem_ofPred_eq, freezeAt_apply]
  rcases le_or_gt t τ' with htτ | htτ
  · constructor
    · intro h
      exfalso
      rcases le_total t u with htu | htu
      · rw [max_eq_right htu] at h
        have := hG u huτ
        have : κ * t ≤ κ * u := mul_le_mul_of_nonneg_left htu hκ.le
        linarith
      · rw [max_eq_left htu] at h
        linarith [hG t htτ]
    · intro h
      linarith [hG t htτ]
  · rw [max_eq_left (huτ.trans htτ.le)]

/-- **Lemma L5.9(e)** (passage after a time). -/
theorem recenter_freezeAt {κ : ℝ} (hκ : 0 < κ) {S : C(ℝ, ℝ)} (hS : IsSublinear S) {u τ' b : ℝ} (huτ : u ≤ τ')
    (hG : ∀ t ≤ τ', -b < S t - κ * t) :
    firstPassage κ (freezeAt u S) b = firstPassage κ S b ∧ τ' < firstPassage κ S b ∧
      ∀ s : ℝ, u - τ' ≤ s → recenter κ b (freezeAt u S) s = recenter κ b S s := by
  have he : firstPassage κ (freezeAt u S) b = firstPassage κ S b := by
    unfold firstPassage
    rw [setOf_drift_freezeAt hκ huτ hG]
  have hlt : τ' < firstPassage κ S b := by
    by_contra hle
    have h1 := drift_firstPassage hκ hS b
    have h2 := hG _ (not_lt.1 hle)
    simp only [drift] at h1
    linarith
  refine ⟨he, hlt, fun s hs => ?_⟩
  simp only [recenter, he, pathShift_apply, freezeAt_apply]
  rw [max_eq_left (by linarith), max_eq_left (by linarith)]

/-- The event `{R_b S ∈ B}`, for `B ∈ σ(ω(t) : t ≥ T)`, is decided by `S|_{[u,∞)}` on the event that the drift of `S` stays
above `−b` up to `u + max(−T, 0)`. -/
theorem mem_iff_recenterM_freezeAt {κ : ℝ} (hκ : 0 < κ) {S : C(ℝ, ℝ)} (hS : IsSublinear S) {u T b : ℝ}
    (hG : ∀ t ≤ u + max (-T) 0, -b < S t - κ * t) {B : Set C(ℝ, ℝ)} (hB : MeasurableSet[tailSigma T] B) :
    recenter κ b S ∈ B ↔ recenterM κ (b, freezeAt u S) ∈ B := by
  have huτ : u ≤ u + max (-T) 0 := le_add_of_nonneg_right (le_max_right _ _)
  obtain ⟨-, -, hagree⟩ := recenter_freezeAt hκ hS huτ hG
  rw [recenterM_of_sublinear (isSublinear_freezeAt hS u)]
  obtain ⟨A, -, rfl⟩ := hB
  have : (fun t : Ici T => recenter κ b S t) = fun t : Ici T => recenter κ b (freezeAt u S) t := by
    funext t
    refine (hagree t ?_).symm
    have := t.2
    simp only [mem_Ici] at this
    have := le_max_left (-T) 0
    linarith
  simp only [mem_preimage]
  rw [this]

/-- The event `{S : recenterM κ (b, freezeAt u S) ∈ B}` belongs to `σ(S_t : t ≥ u)`. -/
lemma measurableSet_recenterM_freezeAt {κ : ℝ} (hκ : 0 < κ) (u b : ℝ) {B : Set C(ℝ, ℝ)} (hB : MeasurableSet B) :
    MeasurableSet[Forgetting.tailP u] {S : C(ℝ, ℝ) | recenterM κ (b, freezeAt u S) ∈ B} := by
  have hm : Measurable[Forgetting.tailP u] fun S : C(ℝ, ℝ) => (b, freezeAt u S) :=
    measurable_const.prodMk (measurable_freezeAt u)
  exact ((measurable_recenterM hκ).comp hm) hB

/-! ### The good event -/

/-- The good event: `S` sublinear with record level `< b` at time `τ'`. -/
def goodSet (κ τ' b : ℝ) : Set C(ℝ, ℝ) := {S | IsSublinear S ∧ recordLevel κ S τ' < b}

lemma measurableSet_goodSet (κ τ' b : ℝ) : MeasurableSet (goodSet κ τ' b) :=
  measurableSet_isSublinear.inter (measurableSet_lt (measurable_recordLevel κ τ') measurable_const)

lemma drift_gt_of_mem_goodSet {κ : ℝ} (hκ : 0 < κ) {τ' b : ℝ} {S : C(ℝ, ℝ)} (hS : S ∈ goodSet κ τ' b) :
    ∀ t ≤ τ', -b < S t - κ * t := fun t ht => by
  have := neg_drift_le_recordLevel hκ hS.1 ht
  simp only [drift] at this
  linarith [hS.2]

lemma goodSet_mono (κ τ' : ℝ) {b b' : ℝ} (h : b ≤ b') : goodSet κ τ' b ⊆ goodSet κ τ' b' :=
  fun _ hS => ⟨hS.1, hS.2.trans_le h⟩

/-- Under a law of sublinear paths, the good event has probability `→ 1` as `b → ∞`. -/
theorem tendsto_measure_compl_goodSet {P : Measure C(ℝ, ℝ)} [IsProbabilityMeasure P] (hP : ∀ᵐ S ∂P, IsSublinear S)
    (κ τ' : ℝ) : Tendsto (fun b : ℝ => P (goodSet κ τ' b)ᶜ) atTop (𝓝 0) := by
  have hU : ⋃ n : ℕ, goodSet κ τ' n = {S | IsSublinear S} := by
    ext S
    simp only [mem_iUnion, goodSet, mem_ofPred_eq]
    constructor
    · rintro ⟨n, h, -⟩; exact h
    · intro h; obtain ⟨n, hn⟩ := exists_nat_gt (recordLevel κ S τ'); exact ⟨n, h, hn⟩
  have hmono : Monotone fun n : ℕ => goodSet κ τ' n := fun m n hmn => goodSet_mono κ τ' (by exact_mod_cast hmn)
  have h1 := tendsto_measure_iUnion_atTop (μ := P) hmono
  rw [hU, measure_congr (ae_eq_univ.2 (ae_iff.1 hP) : {S : C(ℝ, ℝ) | IsSublinear S} =ᵐ[P] univ),
    measure_univ] at h1
  have h2 : Tendsto (fun n : ℕ => P (goodSet κ τ' n)ᶜ) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.sub tendsto_const_nhds h1 (Or.inl ENNReal.one_ne_top)
    simp only [tsub_self] at this
    refine this.congr fun n => ?_
    rw [prob_compl_eq_one_sub (measurableSet_goodSet κ τ' n)]
    rfl
  refine tendsto_order.2 ⟨fun a ha => absurd ha (not_lt_zero), fun a ha => ?_⟩
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 h2).2 a ha)
  filter_upwards [eventually_ge_atTop (n : ℝ)] with b hb
  exact lt_of_le_of_lt (measure_mono (compl_subset_compl.2 (goodSet_mono κ τ' hb))) (hn n le_rfl)

end LBMHigherDim
