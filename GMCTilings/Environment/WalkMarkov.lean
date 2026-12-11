import GMCTilings.Environment.State

/-!
# The Markov property of the conductance walk (T1 Definition 1.O; T6 Claim (7.1))

For a walk law `L` (`IsWalkLaw S o L`) on a countable set of nuclei with `0 < π < ∞`, the law of `(x_0, …, x_k, x_{k+1})` is the law of
the prefix composed with the step kernel at the last coordinate (`walkLaw_map_prefix_succ`): both measures live on the countable set
`S^{k+1} × S` and agree on its points by the cylinder formula. Hence, for `F` depending on the first `k + 1` coordinates and bounded `χ`,
`E[F χ(x_{k+1})] = E[F ∫ χ dP(x_k, ·)]` (`walkLaw_integral_markov`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GMCTilings.Environment

open GMCTilings GMCTilings.Voronoi BouRabeeGwynne

variable {d : ℕ}

/-- Two measures carried by a countable set that agree on its points are equal. -/
lemma Measure.ext_of_countable_support {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] {μ ν : Measure α}
    {C : Set α} (hC : C.Countable) (hμ : μ Cᶜ = 0) (hν : ν Cᶜ = 0) (h : ∀ c ∈ C, μ {c} = ν {c}) : μ = ν := by
  ext A hA
  have hμA : μ A = μ (A ∩ C) := by
    refine le_antisymm ?_ (measure_mono inter_subset_left)
    calc μ A ≤ μ (A ∩ C) + μ (A ∩ Cᶜ) := by
          rw [← measure_union (disjoint_left.2 fun x hx hx' => hx'.2 hx.2) (hA.inter hC.measurableSet.compl)]
          exact measure_mono fun x hx => by
            by_cases hxC : x ∈ C
            · exact Or.inl ⟨hx, hxC⟩
            · exact Or.inr ⟨hx, hxC⟩
      _ = μ (A ∩ C) := by rw [measure_mono_null inter_subset_right hμ, add_zero]
  have hνA : ν A = ν (A ∩ C) := by
    refine le_antisymm ?_ (measure_mono inter_subset_left)
    calc ν A ≤ ν (A ∩ C) + ν (A ∩ Cᶜ) := by
          rw [← measure_union (disjoint_left.2 fun x hx hx' => hx'.2 hx.2) (hA.inter hC.measurableSet.compl)]
          exact measure_mono fun x hx => by
            by_cases hxC : x ∈ C
            · exact Or.inl ⟨hx, hxC⟩
            · exact Or.inr ⟨hx, hxC⟩
      _ = ν (A ∩ C) := by rw [measure_mono_null inter_subset_right hν, add_zero]
  have hc : (A ∩ C).Countable := hC.mono inter_subset_right
  rw [hμA, hνA, ← setLIntegral_one, ← setLIntegral_one, lintegral_countable _ hc, lintegral_countable _ hc]
  exact tsum_congr fun c => by rw [h c c.2.2]

/-- A function vanishing off a countable set is measurable. -/
lemma measurable_of_countable_support {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] {f : α → ℝ≥0∞}
    {C : Set α} (hC : C.Countable) (hf : ∀ x ∉ C, f x = 0) : Measurable f := by
  classical
  have : f = fun x : α => ∑' c : C, (if x = (c : α) then f c else 0) := by
    funext x
    by_cases hx : x ∈ C
    · rw [tsum_eq_single ⟨x, hx⟩]
      · simp
      · intro c hc
        have : x ≠ c := fun h => hc (Subtype.ext h.symm)
        simp [this]
    · rw [hf x hx]
      symm
      refine ENNReal.tsum_eq_zero.2 fun c => ?_
      have : x ≠ c := fun h => hx (h ▸ c.2)
      simp [this]
  rw [this]
  have : Countable C := hC.to_subtype
  exact Measurable.ennreal_tsum fun c => Measurable.ite (measurableSet_singleton _) measurable_const measurable_const

lemma measurable_jumpProb_left (S : Set (Euc d)) (hS : S.Countable) (w : Euc d) :
    Measurable fun v => jumpProb S v w := by
  classical
  refine measurable_of_countable_support hS fun v hv => ?_
  simp [jumpProb, hv]

lemma measurable_stepLaw (S : Set (Euc d)) (hS : S.Countable) : Measurable (stepLaw S) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp_rw [stepLaw_apply S _ hA]
  have : Countable S := hS.to_subtype
  exact Measurable.ennreal_tsum fun w => (measurable_jumpProb_left S hS w).mul_const _

/-- The prefix `(x_0, …, x_k)`. -/
def prefixF (k : ℕ) (x : ℕ → Euc d) : Fin (k + 1) → Euc d := fun i => x i

lemma measurable_prefixF (k : ℕ) : Measurable (prefixF (d := d) k) :=
  measurable_pi_iff.2 fun i => measurable_pi_apply (i : ℕ)

/-- The extension of a prefix by `0`. -/
noncomputable def extendF {k : ℕ} (u : Fin (k + 1) → Euc d) (i : ℕ) : Euc d := if h : i < k + 1 then u ⟨i, h⟩ else 0

lemma measurable_extendF (k : ℕ) : Measurable (extendF (d := d) (k := k)) := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases h : i < k + 1
  · simp only [extendF, h, ↓reduceDIte]
    exact measurable_pi_apply _
  · simp only [extendF, h, ↓reduceDIte]
    exact measurable_const

/-- The step kernel at the last coordinate of a prefix. -/
noncomputable def stepKernel (S : Set (Euc d)) (hS : S.Countable) (k : ℕ) : Kernel (Fin (k + 1) → Euc d) (Euc d) where
  toFun u := stepLaw S (u (Fin.last k))
  measurable' := (measurable_stepLaw S hS).comp (measurable_pi_apply _)

lemma stepLaw_univ_le_one (S : Set (Euc d)) (v : Euc d) : stepLaw S v univ ≤ 1 := by
  classical
  rw [stepLaw_apply S v MeasurableSet.univ]
  simp only [indicator_univ, Pi.one_apply, mul_one]
  by_cases hv : v ∈ S
  · have hterm : ∀ w : S, jumpProb S v w = (if (w : Euc d) = v then 0 else voronoiCond S v w) * (voronoiPi S v)⁻¹ := by
      intro w
      by_cases hw : (w : Euc d) = v
      · simp [jumpProb, hw]
      · simp [jumpProb, hw, hv, w.2, div_eq_mul_inv]
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_right]
    have hpi : (∑' w : S, if (w : Euc d) = v then 0 else voronoiCond S v w) = voronoiPi S v := by
      unfold voronoiPi
      refine tsum_congr fun w => ?_
      congr
    rw [hpi, ← div_eq_mul_inv]
    exact ENNReal.div_self_le_one
  · simp [jumpProb, hv]

instance isFiniteKernel_stepKernel (S : Set (Euc d)) (hS : S.Countable) (k : ℕ) : IsFiniteKernel (stepKernel S hS k) :=
  ⟨⟨1, ENNReal.one_lt_top, fun _ => stepLaw_univ_le_one S _⟩⟩

section WalkLaw

variable {S : Set (Euc d)} {o : Euc d} {L : Measure (ℕ → Euc d)}

lemma countable_prefixSet (hS : S.Countable) (k : ℕ) : {u : Fin (k + 1) → Euc d | ∀ i, u i ∈ S}.Countable := by
  have : Countable S := hS.to_subtype
  have e : {u : Fin (k + 1) → Euc d | ∀ i, u i ∈ S} = range (fun g : Fin (k + 1) → S => fun i => (g i : Euc d)) := by
    ext u
    constructor
    · intro hu; exact ⟨fun i => ⟨u i, hu i⟩, rfl⟩
    · rintro ⟨g, rfl⟩ i; exact (g i).2
  rw [e]
  exact countable_range _

lemma stepLaw_singleton {S : Set (Euc d)} (v : Euc d) {s : Euc d} (hs : s ∈ S) : stepLaw S v {s} = jumpProb S v s := by
  classical
  rw [stepLaw_apply S v (measurableSet_singleton s), tsum_eq_single ⟨s, hs⟩]
  · simp
  · intro w hw
    have : (w : Euc d) ≠ s := fun h => hw (Subtype.ext h)
    simp [this]

lemma prefixF_extendF {k : ℕ} (u : Fin (k + 1) → Euc d) : prefixF k (extendF u) = u := by
  funext i
  simp [prefixF, extendF, i.2]

lemma extendF_prefixF {k : ℕ} (x : ℕ → Euc d) {i : ℕ} (hi : i ≤ k) : extendF (prefixF k x) i = x i := by
  simp [extendF, prefixF, Nat.lt_succ_of_le hi]

/-- **The prefix and the next step**: `law(x_{≤k}, x_{k+1}) = law(x_{≤k}) ⊗ P(x_k, ·)`. -/
theorem walkLaw_map_prefix_succ (hL : IsWalkLaw S o L) (hS : S.Countable) (ho : o ∈ S)
    (hπ : ∀ v ∈ S, voronoiPi S v ≠ 0 ∧ voronoiPi S v ≠ ⊤) (k : ℕ) :
    L.map (fun x => (prefixF k x, x (k + 1))) = (L.map (prefixF k)) ⊗ₘ (stepKernel S hS k) := by
  classical
  have hprob := hL.prob
  have hpm : Measurable fun x : ℕ → Euc d => (prefixF k x, x (k + 1)) :=
    (measurable_prefixF k).prodMk (measurable_pi_apply _)
  have hmem := hL.ae_mem hS ho hπ
  set C : Set ((Fin (k + 1) → Euc d) × Euc d) := {u | ∀ i, u i ∈ S} ×ˢ S with hCdef
  have hCc : C.Countable := (countable_prefixSet hS k).prod hS
  have hSm : MeasurableSet S := hS.measurableSet
  refine Measure.ext_of_countable_support hCc ?_ ?_ ?_
  · rw [Measure.map_apply hpm hCc.measurableSet.compl]
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hmem)
    simp only [mem_preimage, mem_compl_iff, hCdef, mem_prod, mem_ofPred_eq, not_and_or] at hx
    simp only [mem_ofPred_eq, not_forall]
    rcases hx with hx | hx
    · simp only [not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact ⟨i, hi⟩
    · exact ⟨k + 1, hx⟩
  · rw [Measure.compProd_apply hCc.measurableSet.compl]
    refine (lintegral_eq_zero_iff' ?_).2 ?_
    · exact (Kernel.measurable_kernel_prodMk_left hCc.measurableSet.compl).aemeasurable
    · have : ∀ᵐ u ∂(L.map (prefixF k)), ∀ i, u i ∈ S := by
        rw [ae_map_iff (measurable_prefixF k).aemeasurable]
        · filter_upwards [hmem] with x hx i
          exact hx i
        · exact (countable_prefixSet hS k).measurableSet
      filter_upwards [this] with u hu
      refine measure_mono_null (fun s hs => ?_) (stepLaw_compl S (u (Fin.last k)) hSm)
      simp only [mem_preimage, mem_compl_iff, hCdef, mem_prod, mem_ofPred_eq, not_and] at hs
      exact hs hu
  · rintro ⟨u, s⟩ ⟨hu, hs⟩
    have hu' : ∀ i, u i ∈ S := hu
    have h1 : (fun x : ℕ → Euc d => (prefixF k x, x (k + 1))) ⁻¹' {(u, s)} =
        walkCyl (k + 1) (Function.update (extendF u) (k + 1) s) := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, Prod.mk.injEq, walkCyl, mem_ofPred_eq]
      constructor
      · rintro ⟨hx1, hx2⟩ i hi
        rcases Nat.lt_or_ge i (k + 1) with hlt | hge
        · rw [Function.update_of_ne (by omega)]
          have := congrFun hx1 ⟨i, hlt⟩
          simp only [prefixF] at this
          simp [extendF, hlt, this]
        · obtain rfl : i = k + 1 := by omega
          rw [Function.update_self, hx2]
      · intro hx
        refine ⟨funext fun i => ?_, ?_⟩
        · have := hx i (by omega)
          rw [Function.update_of_ne (by omega)] at this
          simp only [prefixF, this, extendF, i.2, ↓reduceDIte]
        · have := hx (k + 1) le_rfl
          rwa [Function.update_self] at this
    have h2 : prefixF k ⁻¹' {u} = walkCyl k (extendF u) := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, walkCyl, mem_ofPred_eq]
      constructor
      · rintro rfl i hi
        rw [extendF_prefixF x hi]
      · intro hx
        funext i
        have := hx i (Nat.lt_succ_iff.1 i.2)
        simp only [prefixF, this, extendF, i.2, ↓reduceDIte]
    rw [Measure.map_apply hpm (measurableSet_singleton _), h1,
      show ({(u, s)} : Set ((Fin (k + 1) → Euc d) × Euc d)) = {u} ×ˢ {s} from Set.singleton_prod_singleton.symm,
      Measure.compProd_apply_prod (measurableSet_singleton u) (measurableSet_singleton s),
      lintegral_singleton, Measure.map_apply (measurable_prefixF k) (measurableSet_singleton u), h2]
    have c1 := hL.cylinder (k + 1) (Function.update (extendF u) (k + 1) s)
    have c2 := hL.cylinder k (extendF u)
    change L (walkCyl _ _) = _ at c1
    change L (walkCyl _ _) = _ at c2
    rw [c1, c2]
    change _ = stepLaw S (u (Fin.last k)) {s} * _
    rw [stepLaw_singleton _ hs, Finset.prod_range_succ]
    have hz : Function.update (extendF u) (k + 1) s 0 = extendF u 0 := Function.update_of_ne (by omega) _ _
    have hk : Function.update (extendF u) (k + 1) s k = u (Fin.last k) := by
      rw [Function.update_of_ne (by omega)]
      simp [extendF, Fin.last]
    have hk1 : Function.update (extendF u) (k + 1) s (k + 1) = s := Function.update_self _ _ _
    have hprod : ∏ i ∈ Finset.range k, jumpProb S (Function.update (extendF u) (k + 1) s i)
        (Function.update (extendF u) (k + 1) s (i + 1)) = ∏ i ∈ Finset.range k, jumpProb S (extendF u i) (extendF u (i + 1)) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    rw [hz, hprod, hk, hk1]
    ring

/-- **The Markov property of the walk.** For `F` depending on `x_0, …, x_k` only and bounded `χ`,
`E[F · χ(x_{k+1})] = E[F · ∫ χ dP(x_k, ·)]`. -/
theorem walkLaw_integral_markov (hL : IsWalkLaw S o L) (hS : S.Countable) (ho : o ∈ S)
    (hπ : ∀ v ∈ S, voronoiPi S v ≠ 0 ∧ voronoiPi S v ≠ ⊤) (k : ℕ) {F : (ℕ → Euc d) → ℝ} (hF : Measurable F) {CF : ℝ}
    (hFb : ∀ x, |F x| ≤ CF) (hFk : ∀ x y, (∀ i ≤ k, x i = y i) → F x = F y) {χ : Euc d → ℝ} (hχ : Measurable χ) {Cχ : ℝ}
    (hχb : ∀ x, |χ x| ≤ Cχ) :
    ∫ x, F x * χ (x (k + 1)) ∂L = ∫ x, F x * ∫ w, χ w ∂(stepLaw S (x k)) ∂L := by
  have hprob := hL.prob
  set G : (Fin (k + 1) → Euc d) → ℝ := fun u => F (extendF u) with hGdef
  have hG : Measurable G := hF.comp (measurable_extendF k)
  have hFG : ∀ x, F x = G (prefixF k x) := fun x => hFk _ _ (fun i hi => (extendF_prefixF x hi).symm)
  have hpm : Measurable fun x : ℕ → Euc d => (prefixF k x, x (k + 1)) :=
    (measurable_prefixF k).prodMk (measurable_pi_apply _)
  have hGχ : Measurable fun p : (Fin (k + 1) → Euc d) × Euc d => G p.1 * χ p.2 :=
    (hG.comp measurable_fst).mul (hχ.comp measurable_snd)
  have e1 : ∫ x, F x * χ (x (k + 1)) ∂L = ∫ p, G p.1 * χ p.2 ∂(L.map fun x => (prefixF k x, x (k + 1))) := by
    rw [integral_map hpm.aemeasurable hGχ.aestronglyMeasurable]
    simp_rw [← hFG]
  have hint : Integrable (fun p : (Fin (k + 1) → Euc d) × Euc d => G p.1 * χ p.2)
      ((L.map (prefixF k)) ⊗ₘ (stepKernel S hS k)) := by
    refine Integrable.of_bound hGχ.aestronglyMeasurable (CF * Cχ) (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hFb (extendF p.1)) (hχb p.2) (abs_nonneg _) ((abs_nonneg _).trans (hFb (extendF p.1)))
  rw [e1, walkLaw_map_prefix_succ hL hS ho hπ k, Measure.integral_compProd hint]
  have hin : StronglyMeasurable fun u : Fin (k + 1) → Euc d => ∫ w, G u * χ w ∂(stepKernel S hS k u) :=
    StronglyMeasurable.integral_kernel_prod_right' hGχ.stronglyMeasurable
  rw [integral_map (measurable_prefixF k).aemeasurable hin.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [integral_const_mul, ← hFG]
  rfl

end WalkLaw

end GMCTilings.Environment
