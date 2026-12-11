import GMCTilings.Poisson.Finite

/-!
# Counts of the finite Poisson process; mapping and restriction

* `isPoissonLaw_finiteLaw`: `finiteLaw M` has independent Poisson counts on disjoint sets. By superposition, induction on the number of
  sets: `M = M|_{A₀} + M|_{A₀ᶜ}`, the first summand only sees `A₀`, the second only sees the rest, and on `A₀` the count is the total
  number of points, which is Poisson.
* `IsPoissonLaw.map`, `IsPoissonLaw.restrict`: the **mapping theorem** and restriction, immediate from the definition.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GMCTilings.Poisson

variable {X : Type*} [MeasurableSpace X]

/-- An almost sure property of `E_n(M)`, by induction on `n`. -/
lemma ae_janossy_of_step (M : Measure X) [IsFiniteMeasure M] {P : ℕ → Config X → Prop}
    (hP : ∀ n, MeasurableSet {N | P n N}) (h0 : P 0 0)
    (hstep : ∀ n N, P n N → ∀ᵐ x ∂M, P (n + 1) (N + Measure.dirac x)) (n : ℕ) :
    ∀ᵐ N ∂janossy M n, P n N := by
  induction n with
  | zero =>
    simp only [janossy]
    exact (ae_dirac_iff (hP 0)).2 h0
  | succ n ih =>
    have hs : MeasurableSet {N | P (n + 1) N}ᶜ := (hP (n + 1)).compl
    have hmeas : Measurable (({N | P (n + 1) N}ᶜ).indicator (1 : Config X → ℝ≥0∞)) := measurable_one.indicator hs
    have hzero : ∫⁻ N, ({N | P (n + 1) N}ᶜ).indicator (1 : Config X → ℝ≥0∞) N ∂janossy M (n + 1) = 0 := by
      rw [lintegral_janossy_succ M n hmeas]
      have : ∫⁻ N, ∫⁻ x, ({N | P (n + 1) N}ᶜ).indicator (1 : Config X → ℝ≥0∞) (N + Measure.dirac x) ∂M ∂janossy M n = 0 := by
        rw [lintegral_eq_zero_iff (measurable_lintegral_add_dirac M hmeas)]
        filter_upwards [ih] with N hN
        simp only [Pi.zero_apply]
        have hm : Measurable fun x : X => ({N | P (n + 1) N}ᶜ).indicator (1 : Config X → ℝ≥0∞) (N + Measure.dirac x) :=
          hmeas.comp (measurable_config_add_dirac.comp (measurable_const.prodMk measurable_id))
        rw [lintegral_eq_zero_iff hm]
        filter_upwards [hstep n N hN] with x hx
        simp [hx]
      rw [this, mul_zero]
    rw [lintegral_indicator_one hs] at hzero
    exact measure_eq_zero_iff_ae_notMem.1 hzero |>.mono fun N hN => by simpa using hN

lemma ae_finiteLaw_of_forall (M : Measure X) {p : Config X → Prop} (h : ∀ n, ∀ᵐ N ∂janossy M n, p N) :
    ∀ᵐ N ∂finiteLaw M, p N := by
  rw [finiteLaw]
  exact Measure.ae_smul_measure (Measure.ae_sum_iff.2 h) _

/-- A null set of the intensity carries no point. -/
lemma ae_finiteLaw_eq_zero (M : Measure X) [IsFiniteMeasure M] {B : Set X} (hB : MeasurableSet B) (hM : M B = 0) :
    ∀ᵐ N ∂finiteLaw M, N B = 0 := by
  refine ae_finiteLaw_of_forall M fun n => ?_
  refine ae_janossy_of_step M (P := fun _ N => N B = 0) (fun _ => ?_) (by simp) (fun n N hN => ?_) n
  · exact (Measure.measurable_coe hB) (measurableSet_singleton 0)
  · have : ∀ᵐ x ∂M, x ∉ B := measure_eq_zero_iff_ae_notMem.1 hM
    filter_upwards [this] with x hx
    simp [Measure.add_apply, hN, Measure.dirac_apply' _ hB, hx]

/-- Under `E_n`, a set of full intensity carries exactly `n` points. -/
lemma ae_janossy_apply_eq (M : Measure X) [IsFiniteMeasure M] {B : Set X} (hB : MeasurableSet B) (hM : M Bᶜ = 0) (n : ℕ) :
    ∀ᵐ N ∂janossy M n, N B = (n : ℝ≥0∞) := by
  refine ae_janossy_of_step M (P := fun n N => N B = (n : ℝ≥0∞)) (fun n => ?_) (by simp) (fun n N hN => ?_) n
  · exact (Measure.measurable_coe hB) (measurableSet_singleton _)
  · have : ∀ᵐ x ∂M, x ∈ B := by
      have := measure_eq_zero_iff_ae_notMem.1 hM
      filter_upwards [this] with x hx
      simpa using hx
    filter_upwards [this] with x hx
    simp [Measure.add_apply, hN, Measure.dirac_apply' _ hB, hx]

/-- The number of points of a set of full intensity is Poisson. -/
lemma map_apply_finiteLaw (M : Measure X) [IsFiniteMeasure M] {B : Set X} (hB : MeasurableSet B) (hM : M Bᶜ = 0) :
    (finiteLaw M).map (fun N => N B) = (poissonMeasure (M univ).toNNReal).map fun k : ℕ => (k : ℝ≥0∞) := by
  ext C hC
  have hc : Measurable fun N : Config X => N B := Measure.measurable_coe hB
  have hk : Measurable fun k : ℕ => (k : ℝ≥0∞) := measurable_from_nat
  rw [Measure.map_apply hc hC, Measure.map_apply hk hC, finiteLaw, Measure.smul_apply, smul_eq_mul,
    Measure.sum_apply _ (hc hC), ← ENNReal.tsum_mul_left, ← Measure.tsum_indicator_apply_singleton _ _ (hk hC)]
  refine tsum_congr fun n => ?_
  by_cases hn : (n : ℝ≥0∞) ∈ C
  · have hfull : janossy M n ((fun N => N B) ⁻¹' C) = janossy M n univ := by
      refine measure_congr ?_
      filter_upwards [ae_janossy_apply_eq M hB hM n] with N hN
      exact propext ⟨fun _ => trivial, fun _ => by
        show N B ∈ C
        rw [hN]
        exact hn⟩
    rw [hfull, ofReal_exp_mul_janossy_univ, indicator_of_mem (by simpa using hn), poissonMeasure_singleton]
  · have hnull : janossy M n ((fun N => N B) ⁻¹' C) = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [ae_janossy_apply_eq M hB hM n] with N hN
      show N B ∉ C
      rw [hN]
      exact hn
    rw [hnull, mul_zero, indicator_of_notMem (by simpa using hn)]

lemma measurable_counts {n : ℕ} {A : Fin n → Set X} (hA : ∀ i, MeasurableSet (A i)) :
    Measurable fun (N : Config X) (i : Fin n) => N (A i) :=
  measurable_pi_iff.2 fun i => Measure.measurable_coe (hA i)

/-- **Independent Poisson counts on disjoint sets**, for a finite intensity. -/
theorem map_counts_finiteLaw (n : ℕ) (M : Measure X) [IsFiniteMeasure M] (A : Fin n → Set X)
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A)) :
    (finiteLaw M).map (fun (N : Config X) (i : Fin n) => N (A i)) =
      (Measure.pi fun i => poissonMeasure (M (A i)).toNNReal).map fun (k : Fin n → ℕ) (i : Fin n) => (k i : ℝ≥0∞) := by
  induction n generalizing M with
  | zero =>
    have hk : Measurable fun (k : Fin 0 → ℕ) (i : Fin 0) => (k i : ℝ≥0∞) := measurable_pi_iff.2 fun i => i.elim0
    have : IsProbabilityMeasure ((finiteLaw M).map (fun (N : Config X) (i : Fin 0) => N (A i))) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_counts hA).aemeasurable).2 inferInstance
    have : IsProbabilityMeasure ((Measure.pi fun i => poissonMeasure (M (A i)).toNNReal).map
        fun (k : Fin 0 → ℕ) (i : Fin 0) => (k i : ℝ≥0∞)) := (Measure.isProbabilityMeasure_map_iff hk.aemeasurable).2 inferInstance
    ext C _
    by_cases hC : C.Nonempty
    · rw [Subsingleton.eq_univ_of_nonempty hC, measure_univ, measure_univ]
    · rw [not_nonempty_iff_eq_empty.1 hC, measure_empty, measure_empty]
  | succ n ih =>
    set A₀ := A 0 with hA₀
    have hA₀m : MeasurableSet A₀ := hA 0
    set A' : Fin n → Set X := fun i => A i.succ with hA'
    have hA'm : ∀ i, MeasurableSet (A' i) := fun i => hA _
    have hd' : Pairwise (Function.onFun Disjoint A') := fun i j hij => hd (Fin.succ_injective _ |>.ne hij)
    have hsub : ∀ i, A' i ⊆ A₀ᶜ := fun i => Set.subset_compl_iff_disjoint_right.2 (hd (Fin.succ_ne_zero i))
    set M₁ := M.restrict A₀ with hM₁
    set M₂ := M.restrict A₀ᶜ with hM₂
    have hM : M₁ + M₂ = M := Measure.restrict_add_restrict_compl hA₀m
    have hM₂A : ∀ i, M₂ (A' i) = M (A' i) := fun i => by
      rw [hM₂, Measure.restrict_apply (hA'm i), Set.inter_eq_left.2 (hsub i)]
    have hM₁A : ∀ i, M₁ (A' i) = 0 := fun i => by
      rw [hM₁, Measure.restrict_apply (hA'm i)]
      have : A' i ∩ A₀ = ∅ := by
        rw [← Set.disjoint_iff_inter_eq_empty]
        exact (Set.subset_compl_iff_disjoint_right.1 (hsub i))
      rw [this, measure_empty]
    have hM₂₀ : M₂ A₀ = 0 := by
      rw [hM₂, Measure.restrict_apply hA₀m, Set.inter_compl_self, measure_empty]
    have hM₁c : M₁ A₀ᶜ = 0 := by
      rw [hM₁, Measure.restrict_apply hA₀m.compl, Set.compl_inter_self, measure_empty]
    have hM₁u : M₁ univ = M A₀ := by rw [hM₁, Measure.restrict_apply_univ]
    -- the two marginals
    set a : Config X → ℝ≥0∞ := fun N => N A₀ with ha
    set b : Config X → Fin n → ℝ≥0∞ := fun N i => N (A' i) with hb
    have ham : Measurable a := Measure.measurable_coe hA₀m
    have hbm : Measurable b := measurable_counts hA'm
    let Φ : ℝ≥0∞ × (Fin n → ℝ≥0∞) → Fin (n + 1) → ℝ≥0∞ := fun p => Fin.cons p.1 p.2
    have hΦ : Measurable Φ := by
      refine measurable_pi_iff.2 fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [Φ] using measurable_fst
      · have : (fun p : ℝ≥0∞ × (Fin n → ℝ≥0∞) => Φ p j.succ) = fun p => p.2 j := by
          funext p
          simp [Φ]
        rw [this]
        exact (measurable_pi_apply j).comp measurable_snd
    have hc := measurable_counts hA
    -- the left side
    have hL : (finiteLaw M).map (fun (N : Config X) (i : Fin (n + 1)) => N (A i)) =
        (((finiteLaw M₁).map a).prod ((finiteLaw M₂).map b)).map Φ := by
      rw [Measure.map_prod_map _ _ ham hbm, Measure.map_map hΦ (ham.prodMap hbm)]
      ext C hC
      rw [Measure.map_apply hc hC, Measure.map_apply (hΦ.comp (ham.prodMap hbm)) hC]
      have hind := (measurable_one : Measurable (1 : Config X → ℝ≥0∞)).indicator (hc hC)
      have h1 := lintegral_finiteLaw_add M₁ M₂ hind
      rw [hM, lintegral_indicator_one (hc hC)] at h1
      rw [h1, Measure.prod_apply ((hΦ.comp (ham.prodMap hbm)) hC)]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_all_iff.2 fun i => ae_finiteLaw_eq_zero M₁ (hA'm i) (hM₁A i)] with N₁ hN₁
      have : ∫⁻ N₂, ((fun (N : Config X) (i : Fin (n + 1)) => N (A i)) ⁻¹' C).indicator 1 (N₁ + N₂) ∂finiteLaw M₂ =
          ∫⁻ N₂, (Prod.mk N₁ ⁻¹' ((Φ ∘ Prod.map a b) ⁻¹' C)).indicator 1 N₂ ∂finiteLaw M₂ := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_finiteLaw_eq_zero M₂ hA₀m hM₂₀] with N₂ hN₂
        have hvec : (fun i : Fin (n + 1) => (N₁ + N₂) (A i)) = Φ (a N₁, b N₂) := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · have hN₂' : N₂ (A 0) = 0 := hN₂
            simp [Φ, ha, Measure.add_apply, hN₂', hA₀]
          · have := hN₁ j
            simp only [hA'] at this
            simp [Φ, hb, Measure.add_apply, this, hA']
        have hiff : N₁ + N₂ ∈ (fun (N : Config X) (i : Fin (n + 1)) => N (A i)) ⁻¹' C ↔
            N₂ ∈ Prod.mk N₁ ⁻¹' ((Φ ∘ Prod.map a b) ⁻¹' C) := by
          show (fun i : Fin (n + 1) => (N₁ + N₂) (A i)) ∈ C ↔ Φ (a N₁, b N₂) ∈ C
          rw [hvec]
        by_cases hmem : N₂ ∈ Prod.mk N₁ ⁻¹' ((Φ ∘ Prod.map a b) ⁻¹' C)
        · rw [indicator_of_mem (hiff.2 hmem), indicator_of_mem hmem]
          rfl
        · rw [indicator_of_notMem (fun h => hmem (hiff.1 h)), indicator_of_notMem hmem]
      rw [this, lintegral_indicator_one (measurable_prodMk_left ((hΦ.comp (ham.prodMap hbm)) hC))]
    -- the right side
    have hk : ∀ m : ℕ, Measurable fun (k : Fin m → ℕ) (i : Fin m) => (k i : ℝ≥0∞) := fun m =>
      measurable_pi_iff.2 fun i => measurable_from_nat.comp (measurable_pi_apply i)
    have hR : (Measure.pi fun i => poissonMeasure (M (A i)).toNNReal).map
          (fun (k : Fin (n + 1) → ℕ) (i : Fin (n + 1)) => (k i : ℝ≥0∞)) =
        (((poissonMeasure (M A₀).toNNReal).map fun k : ℕ => (k : ℝ≥0∞)).prod
          ((Measure.pi fun i => poissonMeasure (M (A' i)).toNNReal).map
            fun (k : Fin n → ℕ) (i : Fin n) => (k i : ℝ≥0∞))).map Φ := by
      have hp := measurePreserving_piFinSuccAbove (fun i : Fin (n + 1) => poissonMeasure (M (A i)).toNNReal) 0
      have hcast : Measurable fun k : ℕ => (k : ℝ≥0∞) := measurable_from_nat
      rw [Measure.map_prod_map _ _ hcast (hk n), Measure.map_map hΦ (hcast.prodMap (hk n))]
      have hp' := hp.map_eq
      simp only [Fin.succAbove_zero] at hp'
      have hA0 : (fun i : Fin n => poissonMeasure (M (A i.succ)).toNNReal) =
          fun i => poissonMeasure (M (A' i)).toNNReal := rfl
      rw [hA0] at hp'
      rw [← hA₀] at hp'
      rw [← hp', Measure.map_map (hΦ.comp (hcast.prodMap (hk n))) hp.measurable]
      congr 1
      funext k i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [Φ, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv]
      · simp [Φ, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv]
        rfl
    rw [hL, hR, map_apply_finiteLaw M₁ hA₀m hM₁c, hM₁u, ih M₂ A' hA'm hd']
    simp_rw [hM₂A]

/-- **The finite law is a Poisson law.** -/
theorem isPoissonLaw_finiteLaw (M : Measure X) [IsFiniteMeasure M] : IsPoissonLaw M (finiteLaw M) where
  prob := inferInstance
  counts := fun n A hA hd _ => map_counts_finiteLaw n M A hA hd

lemma measurable_config_map {Y : Type*} [MeasurableSpace Y] {T : X → Y} (hT : Measurable T) :
    Measurable fun N : Config X => (N.map T : Config Y) := Measure.measurable_map T hT

lemma measurable_config_restrict {S : Set X} (hS : MeasurableSet S) :
    Measurable fun N : Config X => (N.restrict S : Config X) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [Measure.restrict_apply hs]
  exact Measure.measurable_coe (hs.inter hS)

/-- **The mapping theorem.** -/
theorem _root_.GMCTilings.IsPoissonLaw.map {Y : Type*} [MeasurableSpace Y] {M : Measure X} {L : Measure (Config X)} (h : IsPoissonLaw M L)
    {T : X → Y} (hT : Measurable T) : IsPoissonLaw (M.map T) (L.map fun N => (N.map T : Config Y)) where
  prob := (Measure.isProbabilityMeasure_map_iff (measurable_config_map hT).aemeasurable).2 h.prob
  counts := fun n A hA hd hfin => by
    have hc : Measurable fun (N : Config Y) (i : Fin n) => N (A i) := measurable_counts hA
    rw [Measure.map_map hc (measurable_config_map hT)]
    have heq : ((fun (N : Config Y) (i : Fin n) => N (A i)) ∘ fun N : Config X => (N.map T : Config Y)) =
        fun (N : Config X) (i : Fin n) => N (T ⁻¹' A i) := by
      funext N i
      exact Measure.map_apply hT (hA i)
    rw [heq]
    have hfin' : ∀ i, M (T ⁻¹' A i) ≠ ⊤ := fun i => by
      rw [← Measure.map_apply hT (hA i)]
      exact hfin i
    rw [h.counts n (fun i => T ⁻¹' A i) (fun i => hT (hA i))
      (fun i j hij => (hd hij).preimage T) hfin']
    simp_rw [Measure.map_apply hT (hA _)]

/-- **Restriction.** -/
theorem _root_.GMCTilings.IsPoissonLaw.restrict {M : Measure X} {L : Measure (Config X)} (h : IsPoissonLaw M L) {S : Set X} (hS : MeasurableSet S) :
    IsPoissonLaw (M.restrict S) (L.map fun N => (N.restrict S : Config X)) where
  prob := (Measure.isProbabilityMeasure_map_iff (measurable_config_restrict hS).aemeasurable).2 h.prob
  counts := fun n A hA hd hfin => by
    have hc : Measurable fun (N : Config X) (i : Fin n) => N (A i) := measurable_counts hA
    rw [Measure.map_map hc (measurable_config_restrict hS)]
    have heq : ((fun (N : Config X) (i : Fin n) => N (A i)) ∘ fun N : Config X => (N.restrict S : Config X)) =
        fun (N : Config X) (i : Fin n) => N (A i ∩ S) := by
      funext N i
      exact Measure.restrict_apply (hA i)
    rw [heq]
    have hfin' : ∀ i, M (A i ∩ S) ≠ ⊤ := fun i => by
      rw [← Measure.restrict_apply (hA i)]
      exact hfin i
    rw [h.counts n (fun i => A i ∩ S) (fun i => (hA i).inter hS)
      (fun i j hij => (hd hij).mono inter_subset_left inter_subset_left) hfin']
    simp_rw [Measure.restrict_apply (hA _)]

end GMCTilings.Poisson
