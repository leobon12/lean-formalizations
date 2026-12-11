import GMCTilings.Cone.Record

/-!
# Measurability of the record objects (T2, Lemma 2.J(b), T2C, "Level averages")

The set of sublinear paths is Borel; `(y, S) ↦ σ_y(S)` and `(y, S) ↦ θ_{σ_y(S)} S` are jointly Borel on sublinear paths (`fpM`, `recenterM`,
which are total functions). The Palm kernel `S ↦ ν_S|_{(0,1]} ∘ θ_·(S)⁻¹` is therefore a.e. measurable: by the image formula, its mass at `B` is a
section `palmMass` of a Borel subset of `ℝ × C(ℝ, ℝ)`, so no monotone class argument is needed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace GMCTilings
namespace Cone

theorem measurable_eval_real (t : ℝ) : Measurable fun S : C(ℝ, ℝ) => S t := ContinuousMap.measurable_eval t

theorem measurable_abs_eval_real (t : ℝ) : Measurable fun S : C(ℝ, ℝ) => |S t| :=
  measurable_abs.comp (measurable_eval_real t)

theorem measurableSet_isSublinear : MeasurableSet {S : C(ℝ, ℝ) | IsSublinear S} := by
  have key : {S : C(ℝ, ℝ) | IsSublinear S} =
      ⋂ k : ℕ, ⋃ C : ℕ, ⋂ q : ℚ, {S : C(ℝ, ℝ) | |S q| ≤ (1 / ((k : ℝ) + 1)) * |(q : ℝ)| + C} := by
    ext S
    simp only [mem_iInter, mem_iUnion, mem_ofPred_eq]
    constructor
    · intro hS k
      obtain ⟨C, hC⟩ := hS (1 / ((k : ℝ) + 1)) (by positivity)
      obtain ⟨n, hn⟩ := exists_nat_ge C
      exact ⟨n, fun q => (hC q).trans (by linarith)⟩
    · intro h ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨C, hC⟩ := h k
      refine ⟨C, fun t => ?_⟩
      have hcl : IsClosed {t : ℝ | |S t| ≤ (1 / ((k : ℝ) + 1)) * |t| + C} :=
        isClosed_le (by fun_prop) (by fun_prop)
      have hall : |S t| ≤ (1 / ((k : ℝ) + 1)) * |t| + C :=
        Rat.denseRange_cast.induction_on (p := fun t => |S t| ≤ (1 / ((k : ℝ) + 1)) * |t| + C) t hcl hC
      have : (1 / ((k : ℝ) + 1)) * |t| ≤ ε * |t| := mul_le_mul_of_nonneg_right hk.le (abs_nonneg t)
      linarith
  rw [key]
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun C => MeasurableSet.iInter fun q => ?_
  exact measurableSet_le (measurable_abs_eval_real _) measurable_const

section Inf

variable {f : ℝ → ℝ} {t c : ℝ}

private theorem lower_of_rat (hf : Continuous f) (h : ∀ q : {q : ℚ // (q : ℝ) < t}, c ≤ f (q : ℚ)) {s : ℝ} (hs : s ≤ t) :
    c ≤ f s := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuous_iff.1 hf s ε hε
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show s - δ < s by linarith)
  have hd : dist (q : ℝ) s < δ := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have h1 := hclose _ hd
  rw [Real.dist_eq, abs_lt] at h1
  linarith [h ⟨q, hq2.trans_le hs⟩]

theorem ciInf_Iic_eq_rat (hf : Continuous f) (t : ℝ) :
    ⨅ s : Iic t, f s = ⨅ q : {q : ℚ // (q : ℝ) < t}, f (q : ℚ) := by
  obtain ⟨q₀, hq₀⟩ := exists_rat_lt t
  have hne : Nonempty {q : ℚ // (q : ℝ) < t} := ⟨⟨q₀, hq₀⟩⟩
  have hne' : Nonempty (Iic t) := ⟨⟨t, mem_Iic.2 le_rfl⟩⟩
  by_cases hb : BddBelow (range fun q : {q : ℚ // (q : ℝ) < t} => f (q : ℚ))
  · obtain ⟨c, hc⟩ := hb
    have hc' : ∀ q : {q : ℚ // (q : ℝ) < t}, c ≤ f (q : ℚ) := fun q => hc ⟨q, rfl⟩
    have hbI : BddBelow (range fun s : Iic t => f s) := ⟨c, by
      rintro _ ⟨s, rfl⟩; exact lower_of_rat hf hc' s.2⟩
    apply le_antisymm
    · exact le_ciInf fun q => ciInf_le hbI (⟨(q : ℚ), q.2.le⟩ : Iic t)
    · refine le_ciInf fun s => lower_of_rat hf (fun q => ?_) s.2
      exact ciInf_le ⟨c, by rintro _ ⟨q, rfl⟩; exact hc' q⟩ q
  · have hbI : ¬ BddBelow (range fun s : Iic t => f s) := by
      rintro ⟨c, hc⟩
      exact hb ⟨c, by rintro _ ⟨q, rfl⟩; exact hc ⟨(⟨(q : ℚ), q.2.le⟩ : Iic t), rfl⟩⟩
    rw [Real.iInf_of_not_bddBelow hb, Real.iInf_of_not_bddBelow hbI]

end Inf

/-- `S ↦ J_t(S)` is Borel, for every path. -/
theorem measurable_recordLevel (κ t : ℝ) : Measurable fun S : C(ℝ, ℝ) => recordLevel κ S t := by
  have hne : Nonempty {q : ℚ // (q : ℝ) < t} := by
    obtain ⟨q₀, hq₀⟩ := exists_rat_lt t
    exact ⟨⟨q₀, hq₀⟩⟩
  have : (fun S : C(ℝ, ℝ) => recordLevel κ S t) =
      fun S => -⨅ q : {q : ℚ // (q : ℝ) < t}, (S (q : ℚ) - κ * (q : ℚ)) := by
    funext S
    unfold recordLevel
    congr 1
    exact ciInf_Iic_eq_rat (f := fun s => S s - κ * s) (by fun_prop) t
  rw [this]
  exact (Measurable.iInf fun q => (measurable_eval_real _).sub measurable_const).neg

open Classical in
/-- The first passage, jointly Borel: `σ_y(S)` on sublinear paths, `0` elsewhere. -/
noncomputable def fpM (κ : ℝ) (p : ℝ × C(ℝ, ℝ)) : ℝ := if IsSublinear p.2 then firstPassage κ p.2 p.1 else 0

theorem fpM_of_sublinear {κ y : ℝ} {S : C(ℝ, ℝ)} (hS : IsSublinear S) : fpM κ (y, S) = firstPassage κ S y := by
  simp [fpM, hS]

theorem measurableSet_snd_isSublinear : MeasurableSet {p : ℝ × C(ℝ, ℝ) | IsSublinear p.2} :=
  measurable_snd measurableSet_isSublinear

theorem measurable_fpM {κ : ℝ} (hκ : 0 < κ) : Measurable (fpM κ) := by
  refine measurable_of_Iic fun t => ?_
  have hset : fpM κ ⁻¹' Iic t = ({p : ℝ × C(ℝ, ℝ) | IsSublinear p.2} ∩ {p | p.1 ≤ recordLevel κ p.2 t}) ∪
      ({p : ℝ × C(ℝ, ℝ) | IsSublinear p.2}ᶜ ∩ {_p | (0 : ℝ) ≤ t}) := by
    ext ⟨y, S⟩
    by_cases hS : IsSublinear S
    · simp [fpM, hS, firstPassage_le_iff hκ hS]
    · simp [fpM, hS]
  rw [hset]
  refine (measurableSet_snd_isSublinear.inter ?_).union (measurableSet_snd_isSublinear.compl.inter ?_)
  · exact measurableSet_le measurable_fst ((measurable_recordLevel κ t).comp measurable_snd)
  · exact MeasurableSet.const _

theorem continuous_pathShift_uncurry : Continuous fun p : ℝ × C(ℝ, ℝ) => pathShift p.1 p.2 := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have : Function.uncurry (fun (p : ℝ × C(ℝ, ℝ)) (u : ℝ) => (pathShift p.1 p.2) u) =
      fun q : (ℝ × C(ℝ, ℝ)) × ℝ => q.1.2 (q.1.1 + q.2) - q.1.2 q.1.1 := rfl
  show Continuous (Function.uncurry fun (p : ℝ × C(ℝ, ℝ)) (u : ℝ) => (pathShift p.1 p.2) u)
  rw [this]
  fun_prop

theorem measurable_pathShift_uncurry : Measurable fun p : ℝ × C(ℝ, ℝ) => pathShift p.1 p.2 :=
  continuous_pathShift_uncurry.measurable

theorem continuous_pathShift (r : ℝ) : Continuous (pathShift r) :=
  continuous_pathShift_uncurry.comp (Continuous.prodMk_right r)

theorem measurable_pathShift (r : ℝ) : Measurable (pathShift r) := (continuous_pathShift r).measurable

theorem continuous_pathShift_time (S : C(ℝ, ℝ)) : Continuous fun t => pathShift t S :=
  continuous_pathShift_uncurry.comp (Continuous.prodMk_left S)

/-- The recentring, jointly Borel. -/
noncomputable def recenterM (κ : ℝ) (p : ℝ × C(ℝ, ℝ)) : C(ℝ, ℝ) := pathShift (fpM κ p) p.2

theorem recenterM_of_sublinear {κ y : ℝ} {S : C(ℝ, ℝ)} (hS : IsSublinear S) : recenterM κ (y, S) = recenter κ y S := by
  simp [recenterM, recenter, fpM_of_sublinear hS]

theorem measurable_recenterM {κ : ℝ} (hκ : 0 < κ) : Measurable (recenterM κ) :=
  measurable_pathShift_uncurry.comp ((measurable_fpM hκ).prodMk measurable_snd)

/-- The Borel subset of `ℝ × C(ℝ, ℝ)` behind the Palm law: first passage in `A`, recentred path in `B`. -/
def palmEvent (κ : ℝ) (A : Set ℝ) (B : Set C(ℝ, ℝ)) : Set (ℝ × C(ℝ, ℝ)) := {p | fpM κ p ∈ A ∧ recenterM κ p ∈ B}

theorem measurableSet_palmEvent {κ : ℝ} (hκ : 0 < κ) {A : Set ℝ} {B : Set C(ℝ, ℝ)} (hA : MeasurableSet A)
    (hB : MeasurableSet B) : MeasurableSet (palmEvent κ A B) :=
  (measurable_fpM hκ hA).inter (measurable_recenterM hκ hB)

/-- `∫_A 1_B(θ_t S) ν_S(dt)`, as the Lebesgue measure of a section (Lemma 2.J(c)). -/
noncomputable def palmMass (κ : ℝ) (A : Set ℝ) (B : Set C(ℝ, ℝ)) (S : C(ℝ, ℝ)) : ℝ≥0∞ :=
  volume ((fun y : ℝ => (y, S)) ⁻¹' palmEvent κ A B)

theorem measurable_palmMass {κ : ℝ} (hκ : 0 < κ) {A : Set ℝ} {B : Set C(ℝ, ℝ)} (hA : MeasurableSet A)
    (hB : MeasurableSet B) : Measurable (palmMass κ A B) :=
  measurable_measure_prodMk_right (measurableSet_palmEvent hκ hA hB)

/-- The section is the level set in terms of `σ`, `R`. -/
theorem palmSection_eq {κ : ℝ} {A : Set ℝ} {B : Set C(ℝ, ℝ)} {S : C(ℝ, ℝ)} (hS : IsSublinear S) :
    (fun y : ℝ => (y, S)) ⁻¹' palmEvent κ A B = {y | firstPassage κ S y ∈ A ∧ recenter κ y S ∈ B} := by
  ext y
  simp only [palmEvent, mem_preimage, mem_ofPred_eq, fpM_of_sublinear hS, recenterM_of_sublinear hS]

theorem palmMass_eq {κ : ℝ} (hκ : 0 < κ) {A : Set ℝ} {B : Set C(ℝ, ℝ)} {S : C(ℝ, ℝ)} (hS : IsSublinear S)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    palmMass κ A B S = recordMeasure κ S (A ∩ (fun t => pathShift t S) ⁻¹' B) := by
  have hm : MeasurableSet (A ∩ (fun t => pathShift t S) ⁻¹' B) :=
    hA.inter ((continuous_pathShift_time S).measurable hB)
  rw [recordMeasure_window hκ hS hm, palmMass, palmSection_eq hS]
  rfl

/-- The kernel of (2.2). -/
noncomputable def recKernel (κ : ℝ) (S : C(ℝ, ℝ)) : Measure C(ℝ, ℝ) :=
  ((recordMeasure κ S).restrict (Ioc 0 1)).map fun t => pathShift t S

theorem recKernel_apply {κ : ℝ} (hκ : 0 < κ) {B : Set C(ℝ, ℝ)} {S : C(ℝ, ℝ)} (hS : IsSublinear S)
    (hB : MeasurableSet B) : recKernel κ S B = palmMass κ (Ioc 0 1) B S := by
  have hm := (continuous_pathShift_time S).measurable
  rw [recKernel, Measure.map_apply hm hB, Measure.restrict_apply (hm hB),
    palmMass_eq hκ hS measurableSet_Ioc hB, inter_comm]

theorem aemeasurable_recKernel {κ : ℝ} (hκ : 0 < κ) {P : Measure C(ℝ, ℝ)} (hP : ∀ᵐ S ∂P, IsSublinear S) :
    AEMeasurable (recKernel κ) P := by
  classical
  refine ⟨fun S => if IsSublinear S then recKernel κ S else 0, ?_, ?_⟩
  · refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have : (fun S : C(ℝ, ℝ) => (if IsSublinear S then recKernel κ S else 0) B) =
        fun S => if IsSublinear S then palmMass κ (Ioc 0 1) B S else 0 := by
      funext S
      by_cases hS : IsSublinear S
      · simp [hS, recKernel_apply hκ hS hB]
      · simp [hS]
    rw [this]
    exact Measurable.ite measurableSet_isSublinear (measurable_palmMass hκ measurableSet_Ioc hB) measurable_const
  · filter_upwards [hP] with S hS
    simp [hS]

/-- The Palm law (2.2) of a law `P` of paths. -/
noncomputable def palmLaw (P : Measure C(ℝ, ℝ)) (κ : ℝ) : Measure C(ℝ, ℝ) :=
  (ENNReal.ofReal κ)⁻¹ • P.bind (recKernel κ)

theorem coneRadialLaw_eq_palmLaw (d : ℕ) (κ : ℝ) : coneRadialLaw d κ = palmLaw (lgfRadialLaw d) κ := rfl

theorem palmLaw_apply {κ : ℝ} (hκ : 0 < κ) {P : Measure C(ℝ, ℝ)} (hP : ∀ᵐ S ∂P, IsSublinear S) {B : Set C(ℝ, ℝ)}
    (hB : MeasurableSet B) : palmLaw P κ B = (ENNReal.ofReal κ)⁻¹ * ∫⁻ S, palmMass κ (Ioc 0 1) B S ∂P := by
  rw [palmLaw, Measure.smul_apply, smul_eq_mul, Measure.bind_apply hB (aemeasurable_recKernel hκ hP)]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [hP] with S hS
  exact recKernel_apply hκ hS hB

end Cone
end GMCTilings
