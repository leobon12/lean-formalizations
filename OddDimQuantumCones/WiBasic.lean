import OddDimQuantumCones.WiStep
import GMCTilings.Frozen.PathShift

/-!
# The predicate `IsWienerIntegral`: uniqueness, existence, linearity, shifts

`isWienerIntegral_iff`: `IsWienerIntegral B f I P` holds exactly when `B` is a two-sided Brownian motion, `f ∈ L²(ℝ)` and
`I` is a.s. the image of `f` under the Wiener isometry `wienerL2`. Everything else follows from this.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace OddDimQuantumCones.Wi

variable {Ω : Type*} [MeasurableSpace Ω] {B : Ω → C(ℝ, ℝ)} {P : Measure Ω}

lemma coeFn_sum_Lp {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (S : Finset ι) (F : ι → Lp ℝ 2 μ) :
    (⇑(∑ i ∈ S, F i) : α → ℝ) =ᵐ[μ] fun x => ∑ i ∈ S, F i x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℝ 2 μ
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (F i) (∑ j ∈ S, F j), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert hi]

/-- A step function as a vector of `L²(ℝ)`. -/
def stepSum {n : ℕ} (a b c : Fin n → ℝ) : Lp ℝ 2 (volume : Measure ℝ) := ∑ k, c k • (stepL (b k) - stepL (a k))

/-- Its elementary Wiener integral. -/
def bmSum (hB : GMCTilings.IsBMPath B P) {n : ℕ} (a b c : Fin n → ℝ) : Lp ℝ 2 P :=
  ∑ k, c k • (bmL hB (b k) - bmL hB (a k))

lemma wienerL2_stepSum (hB : GMCTilings.IsBMPath B P) {n : ℕ} (a b c : Fin n → ℝ) :
    wienerL2 hB (stepSum a b c) = bmSum hB a b c := by
  simp [stepSum, bmSum, wienerL2_stepL]

lemma coeFn_stepSum {n : ℕ} {a b : Fin n → ℝ} (c : Fin n → ℝ) (h : ∀ k, a k ≤ b k) :
    (stepSum a b c : ℝ → ℝ) =ᵐ[volume] fun s => ∑ k, (Ioc (a k) (b k)).indicator (fun _ => c k) s := by
  have h1 : ∀ᵐ s : ℝ, ∀ k, (c k • (stepL (b k) - stepL (a k)) : Lp ℝ 2 (volume : Measure ℝ)) s =
      (Ioc (a k) (b k)).indicator (fun _ => c k) s := by
    refine ae_all_iff.2 fun k => ?_
    filter_upwards [Lp.coeFn_smul (c k) (stepL (b k) - stepL (a k)), Lp.coeFn_sub (stepL (b k)) (stepL (a k)),
      (memLp_stepFn (b k)).coeFn_toLp, (memLp_stepFn (a k)).coeFn_toLp] with s e1 e2 e3 e4
    rw [e1, Pi.smul_apply, e2, Pi.sub_apply]
    unfold stepL
    rw [e3, e4, stepFn_sub_of_le (h k)]
    by_cases hs : s ∈ Ioc (a k) (b k) <;> simp [hs]
  filter_upwards [coeFn_sum_Lp Finset.univ fun k => c k • (stepL (b k) - stepL (a k)), h1] with s e1 e2
  rw [stepSum, e1]
  exact Finset.sum_congr rfl fun k _ => e2 k

lemma coeFn_bmSum (hB : GMCTilings.IsBMPath B P) {n : ℕ} (a b c : Fin n → ℝ) :
    (bmSum hB a b c : Ω → ℝ) =ᵐ[P] fun ω => ∑ k, c k * (B ω (b k) - B ω (a k)) := by
  have h1 : ∀ᵐ ω ∂P, ∀ k, (c k • (bmL hB (b k) - bmL hB (a k)) : Lp ℝ 2 P) ω = c k * (B ω (b k) - B ω (a k)) := by
    refine ae_all_iff.2 fun k => ?_
    filter_upwards [Lp.coeFn_smul (c k) (bmL hB (b k) - bmL hB (a k)), Lp.coeFn_sub (bmL hB (b k)) (bmL hB (a k)),
      (hB.memLp_eval (b k)).coeFn_toLp, (hB.memLp_eval (a k)).coeFn_toLp] with s e1 e2 e3 e4
    rw [e1, Pi.smul_apply, e2, Pi.sub_apply]
    unfold bmL
    rw [e3, e4, smul_eq_mul]
  filter_upwards [coeFn_sum_Lp Finset.univ fun k => c k • (bmL hB (b k) - bmL hB (a k)), h1] with s e1 e2
  rw [bmSum, e1]
  exact Finset.sum_congr rfl fun k _ => e2 k

/-- Every finite combination of the `stepFn x` is a step function with ordered end points. -/
lemma exists_stepSum (c : ℝ →₀ ℝ) : ∃ (n : ℕ) (a b c' : Fin n → ℝ), (∀ k, a k ≤ b k) ∧ stepComb c = stepSum a b c' := by
  let e := c.support.equivFin
  refine ⟨c.support.card, fun k => min (e.symm k : ℝ) 0, fun k => max (e.symm k : ℝ) 0,
    fun k => if 0 ≤ (e.symm k : ℝ) then c (e.symm k) else -c (e.symm k), fun k => min_le_max, ?_⟩
  have h1 : ∀ x : ℝ, c x • stepL x =
      (if 0 ≤ x then c x else -c x) • (stepL (max x 0) - stepL (min x 0)) := by
    intro x
    split_ifs with hx
    · rw [max_eq_left hx, min_eq_right hx, stepL_zero, sub_zero]
    · have hx' := le_of_lt (not_le.1 hx)
      rw [max_eq_right hx', min_eq_left hx', stepL_zero, zero_sub, smul_neg, neg_smul, neg_neg]
  rw [stepComb, Finsupp.linearCombination_apply, Finsupp.sum, stepSum, ← Finset.sum_coe_sort c.support]
  rw [← Equiv.sum_comp e.symm]
  exact Finset.sum_congr rfl fun k _ => h1 _

lemma eLpNorm_sub_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} {F G : Lp ℝ 2 μ}
    (hf : f =ᵐ[μ] F) (hg : G =ᵐ[μ] g) : eLpNorm (fun x => f x - g x) 2 μ = ENNReal.ofReal ‖F - G‖ := by
  rw [ofReal_norm, Lp.enorm_def]
  refine eLpNorm_congr_ae ?_
  filter_upwards [hf, hg, Lp.coeFn_sub F G] with x h1 h2 h3
  rw [h3, Pi.sub_apply, h1, h2]

/-- **The predicate is the Wiener isometry.** -/
theorem isWienerIntegral_iff (hB : GMCTilings.IsBMPath B P) {f : ℝ → ℝ} (hf : MemLp f 2 volume) {I : Ω → ℝ} :
    IsWienerIntegral B f I P ↔ I =ᵐ[P] wienerL2 hB hf.toLp := by
  constructor
  · rintro ⟨-, -, hI, h⟩
    have hIL : MemLp I 2 P := by
      refine ⟨hI.aestronglyMeasurable, ?_⟩
      have h0 := h 0 Fin.elim0 Fin.elim0 Fin.elim0 (fun k => k.elim0)
      simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at h0
      rw [h0]; exact hf.2
    have key : ∀ c : ℝ →₀ ℝ, ‖hIL.toLp - wienerL2 hB (stepComb c)‖ = ‖hf.toLp - stepComb c‖ := by
      intro c
      obtain ⟨n, a, b, c', hab, e⟩ := exists_stepSum c
      have h1 := h n a b c' hab
      rw [eLpNorm_sub_eq hIL.coeFn_toLp.symm (coeFn_bmSum hB a b c'),
        eLpNorm_sub_eq hf.coeFn_toLp.symm (coeFn_stepSum c' hab)] at h1
      rw [e, wienerL2_stepSum]
      exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) (norm_nonneg _)).1 h1
    have h2 : hIL.toLp = wienerL2 hB hf.toLp := by
      rw [← sub_eq_zero, ← norm_le_zero_iff]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨c, hc⟩ := denseRange_stepComb.exists_dist_lt hf.toLp (half_pos hε)
      rw [dist_eq_norm] at hc
      calc ‖hIL.toLp - wienerL2 hB hf.toLp‖
          ≤ ‖hIL.toLp - wienerL2 hB (stepComb c)‖ + ‖wienerL2 hB (stepComb c) - wienerL2 hB hf.toLp‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖hf.toLp - stepComb c‖ + ‖hf.toLp - stepComb c‖ := by
            rw [key, ← map_sub, LinearIsometry.norm_map, norm_sub_rev (stepComb c)]
        _ ≤ 0 + ε := by linarith
    rw [← h2]
    exact hIL.coeFn_toLp.symm
  · intro h
    refine ⟨ofGMC hB, hf, (Lp.aestronglyMeasurable _).aemeasurable.congr h.symm, fun n a b c hab => ?_⟩
    rw [eLpNorm_sub_eq h (coeFn_bmSum hB a b c), eLpNorm_sub_eq hf.coeFn_toLp.symm (coeFn_stepSum c hab),
      ← wienerL2_stepSum, ← map_sub, LinearIsometry.norm_map]

/-- **Uniqueness** of the Wiener integral. -/
theorem _root_.OddDimQuantumCones.IsWienerIntegral.ae_eq {f : ℝ → ℝ} {I I' : Ω → ℝ} (h : IsWienerIntegral B f I P)
    (h' : IsWienerIntegral B f I' P) : I =ᵐ[P] I' :=
  ((isWienerIntegral_iff (toGMC h.1) h.2.1).1 h).trans ((isWienerIntegral_iff (toGMC h.1) h.2.1).1 h').symm

/-- **Existence** of the Wiener integral, with a measurable version. -/
theorem _root_.OddDimQuantumCones.exists_isWienerIntegral (hB : LBMHigherDim.Copy.IsBMPath B P) {f : ℝ → ℝ}
    (hf : MemLp f 2 volume) : ∃ I : Ω → ℝ, Measurable I ∧ IsWienerIntegral B f I P :=
  ⟨wienerL2 (toGMC hB) hf.toLp, (Lp.stronglyMeasurable _).measurable,
    (isWienerIntegral_iff (toGMC hB) hf).2 (ae_eq_refl _)⟩

/-- **Invariance** under a.s. equality of the value and a.e. equality of the integrand. -/
theorem _root_.OddDimQuantumCones.IsWienerIntegral.congr {f g : ℝ → ℝ} {I J : Ω → ℝ} (h : IsWienerIntegral B f I P)
    (hfg : f =ᵐ[volume] g) (hIJ : I =ᵐ[P] J) : IsWienerIntegral B g J P := by
  have hg := h.2.1.ae_eq hfg
  rw [isWienerIntegral_iff (toGMC h.1) hg, ← MemLp.toLp_congr h.2.1 hg hfg]
  exact hIJ.symm.trans ((isWienerIntegral_iff (toGMC h.1) h.2.1).1 h)

theorem _root_.OddDimQuantumCones.IsWienerIntegral.add {f g : ℝ → ℝ} {I J : Ω → ℝ} (h : IsWienerIntegral B f I P)
    (h' : IsWienerIntegral B g J P) : IsWienerIntegral B (fun s => f s + g s) (fun ω => I ω + J ω) P := by
  have hB := toGMC h.1
  refine (isWienerIntegral_iff hB (h.2.1.add h'.2.1)).2 ?_
  rw [MemLp.toLp_add h.2.1 h'.2.1, map_add]
  filter_upwards [(isWienerIntegral_iff hB h.2.1).1 h, (isWienerIntegral_iff hB h'.2.1).1 h',
    Lp.coeFn_add (wienerL2 hB h.2.1.toLp) (wienerL2 hB h'.2.1.toLp)] with ω e1 e2 e3
  rw [e3, Pi.add_apply, e1, e2]

theorem _root_.OddDimQuantumCones.IsWienerIntegral.const_mul {f : ℝ → ℝ} {I : Ω → ℝ} (h : IsWienerIntegral B f I P)
    (c : ℝ) : IsWienerIntegral B (fun s => c * f s) (fun ω => c * I ω) P := by
  have hB := toGMC h.1
  refine (isWienerIntegral_iff hB (h.2.1.const_smul c)).2 ?_
  rw [MemLp.toLp_const_smul c h.2.1, map_smul]
  filter_upwards [(isWienerIntegral_iff hB h.2.1).1 h, Lp.coeFn_smul c (wienerL2 hB h.2.1.toLp)] with ω e1 e3
  rw [e3, Pi.smul_apply, e1, smul_eq_mul]

theorem _root_.OddDimQuantumCones.IsWienerIntegral.sub {f g : ℝ → ℝ} {I J : Ω → ℝ} (h : IsWienerIntegral B f I P)
    (h' : IsWienerIntegral B g J P) : IsWienerIntegral B (fun s => f s - g s) (fun ω => I ω - J ω) P :=
  (h.add (h'.const_mul (-1))).congr (ae_of_all _ fun s => by ring) (ae_of_all _ fun s => by ring)

/-- `B_x = ∫ stepFn x dB`. -/
theorem isWienerIntegral_stepFn (hB : LBMHigherDim.Copy.IsBMPath B P) (x : ℝ) :
    IsWienerIntegral B (stepFn x) (fun ω => B ω x) P := by
  refine (isWienerIntegral_iff (toGMC hB) (memLp_stepFn x)).2 ?_
  show _ =ᵐ[P] wienerL2 (toGMC hB) (stepL x)
  rw [wienerL2_stepL]
  exact ((toGMC hB).memLp_eval x).coeFn_toLp.symm

theorem isWienerIntegral_zero (hB : LBMHigherDim.Copy.IsBMPath B P) :
    IsWienerIntegral B (fun _ => 0) (fun _ => 0) P :=
  ((isWienerIntegral_stepFn hB 0).const_mul 0).congr (ae_of_all _ fun s => by simp) (ae_of_all _ fun s => by simp)

theorem isWienerIntegral_sum (hB : LBMHigherDim.Copy.IsBMPath B P) {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ}
    {I : ι → Ω → ℝ} (h : ∀ i ∈ S, IsWienerIntegral B (f i) (I i) P) :
    IsWienerIntegral B (fun s => ∑ i ∈ S, f i s) (fun ω => ∑ i ∈ S, I i ω) P := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using isWienerIntegral_zero hB
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i S)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- **Shifts**: `∫ f(s) d(θ_t B)_s = ∫ f(s − t) dB_s`. -/
theorem isWienerIntegral_pathShift {f : ℝ → ℝ} {I : Ω → ℝ} {t : ℝ}
    (h : IsWienerIntegral B (fun s => f (s - t)) I P) :
    IsWienerIntegral (fun ω => GMCTilings.pathShift t (B ω)) f I P := by
  have hmp : MeasurePreserving (fun s : ℝ => s + t) volume volume := measurePreserving_add_right volume t
  have hf : MemLp f 2 volume :=
    (h.2.1.comp_measurePreserving hmp).ae_eq (ae_of_all _ fun s => by simp)
  refine ⟨ofGMC ((toGMC h.1).pathShift t), hf, h.2.2.1, fun n a b c hab => ?_⟩
  have h1 := h.2.2.2 n (fun k => t + a k) (fun k => t + b k) c (fun k => by linarith [hab k])
  have e1 : (fun ω => I ω - ∑ k, c k * (GMCTilings.pathShift t (B ω) (b k) - GMCTilings.pathShift t (B ω) (a k))) =
      fun ω => I ω - ∑ k, c k * (B ω (t + b k) - B ω (t + a k)) := by
    ext ω
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    show c k * (B ω (t + b k) - B ω t - (B ω (t + a k) - B ω t)) = _
    ring
  rw [e1, h1]
  have hm : AEStronglyMeasurable (fun s => f (s - t) -
      ∑ k, (Ioc (t + a k) (t + b k)).indicator (fun _ => c k) s) volume := by
    refine h.2.1.1.sub (Measurable.aestronglyMeasurable ?_)
    exact Finset.measurable_fun_sum _ fun k _ => measurable_const.indicator measurableSet_Ioc
  rw [← eLpNorm_comp_measurePreserving hm hmp]
  congr 1
  ext s
  simp only [Function.comp, add_sub_cancel_right]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [indicator_apply, mem_Ioc]
  refine if_congr ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩, fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩ rfl rfl

end OddDimQuantumCones.Wi
