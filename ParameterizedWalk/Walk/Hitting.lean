import ParameterizedWalk.Walk.GreenBound

/-!
# Hitting probabilities with an infinite avoided set, and separating sets

* `IsKilledMinimizer.eq_integral_indicator_xiBefore_subset`: Paper Lemma 2.20, (2.49), in the form
  `u(v) = E_v[φ(X_{τ_A}); Ξ_A ⊆ Ξ_B]` for the `E₀`-minimiser `u` with `u = φ` on `A` and `u = 0` on `B`;
* `coupling_xiBefore_subset_real_eq`, `coupling_xiBefore_subset_hit_real_eq`: the two statements of (2.49);
* `coupling_ae_xiBefore_subset_of_separates`: Paper Lemma 2.21, (2.51), as repaired (W1#23);
* `coupling_ae_xiBefore_compl_eq`: Paper (2.52).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open Classical

namespace ParameterizedWalk

open ReflectedWalk ReflectedWalk.IndexSet ReflectedWalk.MarkovChain

section Deterministic

variable {V : Type*} {Gs : ℕ → Set V} {Y : ℕ → ℕ → V}

lemma IsFirstHit.of_union_left {A B : Set V} {η : ℕ →₀ ℕ} (h : IsFirstHit Gs Y (A ∪ B) η)
    (hη : Yxi Gs Y η ∈ A) : IsFirstHit Gs Y A η :=
  ⟨h.1, hη, fun c hc hlt hm => h.2.2 c hc hlt (Or.inl hm)⟩

/-- With `η = τ_{A ∪ B}`, `A`, `B` disjoint: `Ξ_A ⊆ Ξ_B` iff `X_η ∈ A`. -/
lemma xiBefore_subset_iff_of_firstHit {A B : Set V} (hd : Disjoint A B) {η : ℕ →₀ ℕ}
    (h : IsFirstHit Gs Y (A ∪ B) η) :
    xiBefore Gs Y A ⊆ xiBefore Gs Y B ↔ Yxi Gs Y η ∈ A := by
  have hbefore : ∀ {C : Set V} {a : ℕ →₀ ℕ}, a ∈ xiBefore Gs Y (A ∪ B) → C ⊆ A ∪ B →
      a ∈ xiBefore Gs Y C := fun ha hC => xiBefore_mono hC ha
  constructor
  · intro hsub
    rcases h.2.1 with hA | hB
    · exact hA
    · exfalso
      have hη : η ∈ xiBefore Gs Y A := by
        refine ⟨h.1, fun c hc hle hcA => ?_⟩
        rcases hle.lt_or_eq with hlt | heq
        · exact h.2.2 c hc hlt (Or.inl hcA)
        · have : c = η := toLex.injective heq
          subst this
          exact Set.disjoint_left.mp hd hcA hB
      exact (hsub hη).2 η h.1 le_rfl hB
  · intro hA a ha
    have hlt : toLex a < toLex η := by
      refine lt_of_not_ge fun hle => ?_
      exact ha.2 η h.1 hle hA
    exact xiBefore_mono subset_union_right (h.mem_xiBefore_iff.2 ⟨ha.1, hlt⟩)

/-- `Ξ_A ⊆ Ξ_B` is equivalent to `Ξ_A ⊆ Ξ_{Bₙ}` for all `n`, if `B = ⋃ Bₙ`. -/
lemma xiBefore_subset_iUnion_iff {A : Set V} {ι : Type*} {B : ι → Set V} :
    xiBefore Gs Y A ⊆ xiBefore Gs Y (⋃ i, B i) ↔ ∀ i, xiBefore Gs Y A ⊆ xiBefore Gs Y (B i) := by
  constructor
  · intro h i a ha
    exact xiBefore_mono (subset_iUnion B i) (h ha)
  · intro h a ha
    exact (mem_xiBefore_iUnion ha.1).2 fun i => h i ha

end Deterministic

/-- A set in a countable type is an increasing union of finite sets. -/
lemma exists_finset_exhaustion {V : Type*} [Countable V] [Nonempty V] (B : Set V) :
    ∃ F : ℕ → Finset V, Monotone F ∧ (∀ n, (↑(F n) : Set V) ⊆ B) ∧ ∀ x ∈ B, ∃ n, x ∈ F n := by
  obtain ⟨e, he⟩ := exists_surjective_nat V
  refine ⟨fun n => ((Finset.range n).image e).filter (· ∈ B), ?_, ?_, ?_⟩
  · intro m n hmn x hx
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hx ⊢
    obtain ⟨⟨i, hi, rfl⟩, hb⟩ := hx
    exact ⟨⟨i, by omega, rfl⟩, hb⟩
  · intro n x hx
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
  · intro x hx
    obtain ⟨i, rfl⟩ := he x
    exact ⟨i + 1, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, by simp, rfl⟩, hx⟩⟩

variable {V : Type*} [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] [Nontrivial V]
  {G : ConductanceGraph V} (hG : G.toSimpleGraph.Connected) (E : G.Exhaustion)

section Finite

/-- The finite case: a.s. the event is read off the level-`N` path. -/
lemma coupling_ae_xiBefore_subset_finset (n₀ : ℕ) (v : V) {A B : Finset V} (hA : A.Nonempty)
    (hd : Disjoint (↑A : Set V) (↑B : Set V)) {N : ℕ} (hN : (↑(A ∪ B) : Set V) ⊆ E.levelSets n₀ N) :
    ∀ᵐ ω ∂E.coupling hG n₀ v,
      hitTime (↑(A ∪ B) : Set V) (ω N) ≠ ⊤ ∧
      (xiBefore (E.levelSets n₀) ω (↑A : Set V) ⊆ xiBefore (E.levelSets n₀) ω (↑B : Set V) ↔
        hitVertex (↑(A ∪ B) : Set V) (ω N) ∈ A) ∧
      (hitVertex (↑(A ∪ B) : Set V) (ω N) ∈ A →
        xiHit (E.levelSets n₀) ω (↑A : Set V) = hitVertex (↑(A ∪ B) : Set V) (ω N)) := by
  have hne : (A ∪ B).Nonempty := hA.mono Finset.subset_union_left
  filter_upwards [E.coupling_ae_consistent hG n₀ v,
    Exhaustion.coupling_ae_hitTime_ne_top hG E n₀ v hne hN] with ω hc hhit
  have hN' := hhit N le_rfl
  have hmono := E.levelSets_mono n₀
  have hF0 := isFirstHit_addr_hitIndex hc hmono hN hN'
  set η := addr (E.levelSets n₀) ω N (hitIndex (↑(A ∪ B) : Set V) (ω N)) with hη
  have hF : IsFirstHit (E.levelSets n₀) ω ((↑A : Set V) ∪ ↑B) η := by
    rw [← Finset.coe_union]
    exact hF0
  have hY : Yxi (E.levelSets n₀) ω η = hitVertex (↑(A ∪ B) : Set V) (ω N) := hc.Yxi_addr _ _ N _
  refine ⟨hN', ?_, fun hmem => ?_⟩
  · rw [xiBefore_subset_iff_of_firstHit hd hF, hY, Finset.mem_coe]
  · rw [(hF.of_union_left (by rw [hY]; exact Finset.mem_coe.mpr hmem)).xiHit_eq, hY]

/-- The finite case of Paper (2.49). -/
theorem IsKilledMinimizer.eq_integral_hitVertex_union {A B : Finset V} (hA : A.Nonempty) {φ u : V → ℝ}
    (hu : IsKilledMinimizer G (fun _ => 0) (↑(A ∪ B) : Set V) φ u) (n₀ : ℕ) {N : ℕ}
    (hN : (↑(A ∪ B) : Set V) ⊆ E.levelSets n₀ N) (v : V) :
    u v = ∫ ω, φ (hitVertex (↑(A ∪ B) : Set V) (ω N)) ∂E.coupling hG n₀ v := by
  have hne : (A ∪ B).Nonempty := hA.mono Finset.subset_union_left
  have hu' : u = G.energyMin hG (A ∪ B) φ :=
    hu.unique hG hne (isKilledMinimizer_energyMin hG hne φ)
  have hsub : A ∪ B ⊆ E.Gsub (n₀ + N) := fun y hy => hN (Finset.mem_coe.mpr hy)
  have hint := E.energyMin_eq_integral_hitVertex hG (n₀ + N) hne hsub φ v
  rw [hu', hint, ← E.coupling_map_apply hG n₀ v N]
  exact integral_map (measurable_pi_apply N).aemeasurable
    ((measurable_of_countable φ).comp (measurable_hitVertex _)).aestronglyMeasurable

end Finite

section General

/-- The integrand of Paper (2.49). -/
noncomputable def hitIndicator (Gs : ℕ → Set V) (A B : Set V) (φ : V → ℝ) (ω : ℕ → ℕ → V) : ℝ :=
  {ω : ℕ → ℕ → V | xiBefore Gs ω A ⊆ xiBefore Gs ω B}.indicator (fun ω => φ (xiHit Gs ω A)) ω

omit [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] [Nontrivial V] in
lemma hitIndicator_of_subset {Gs : ℕ → Set V} {A B : Set V} {φ : V → ℝ} {ω : ℕ → ℕ → V}
    (h : xiBefore Gs ω A ⊆ xiBefore Gs ω B) : hitIndicator Gs A B φ ω = φ (xiHit Gs ω A) :=
  indicator_of_mem (s := {ω : ℕ → ℕ → V | xiBefore Gs ω A ⊆ xiBefore Gs ω B}) h _

omit [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] [Nontrivial V] in
lemma hitIndicator_of_not_subset {Gs : ℕ → Set V} {A B : Set V} {φ : V → ℝ} {ω : ℕ → ℕ → V}
    (h : ¬ xiBefore Gs ω A ⊆ xiBefore Gs ω B) : hitIndicator Gs A B φ ω = 0 :=
  indicator_of_notMem (s := {ω : ℕ → ℕ → V | xiBefore Gs ω A ⊆ xiBefore Gs ω B}) h _

/-- For a finite `B`, the integrand is a.s. a measurable function of the level-`N` path. -/
lemma coupling_ae_hitIndicator_finset (n₀ : ℕ) (v : V) {A B : Finset V} (hA : A.Nonempty)
    (hd : Disjoint (↑A : Set V) (↑B : Set V)) {φ : V → ℝ} (hφB : ∀ y ∈ B, φ y = 0) {N : ℕ}
    (hN : (↑(A ∪ B) : Set V) ⊆ E.levelSets n₀ N) :
    ∀ᵐ ω ∂E.coupling hG n₀ v, hitIndicator (E.levelSets n₀) (↑A) (↑B) φ ω =
      φ (hitVertex (↑(A ∪ B) : Set V) (ω N)) := by
  filter_upwards [coupling_ae_xiBefore_subset_finset hG E n₀ v hA hd hN] with ω ⟨hhit, hiff, hval⟩
  by_cases hm : hitVertex (↑(A ∪ B) : Set V) (ω N) ∈ A
  · rw [hitIndicator_of_subset (hiff.2 hm), hval hm]
  · rw [hitIndicator_of_not_subset fun h => hm (hiff.1 h)]
    have hB := hitVertex_mem hhit
    rw [Finset.coe_union] at hB
    rcases hB with hB | hB
    · exact absurd (Finset.mem_coe.mp (by simpa using hB)) hm
    · exact (hφB _ (Finset.mem_coe.mp (by simpa using hB))).symm

lemma coupling_ae_abs_phi_xiHit_le (n₀ : ℕ) (v : V) {A : Finset V} (hA : A.Nonempty) (φ : V → ℝ) :
    ∀ᵐ ω ∂E.coupling hG n₀ v, |φ (xiHit (E.levelSets n₀) ω (↑A : Set V))| ≤ ∑ a ∈ A, |φ a| := by
  obtain ⟨N, hN⟩ := Exhaustion.exists_finset_subset_levelSets E n₀ A
  filter_upwards [E.coupling_ae_consistent hG n₀ v,
    Exhaustion.coupling_ae_hitTime_ne_top hG E n₀ v hA hN] with ω hc hhit
  rw [xiHit_eq_hitVertex hc (E.levelSets_mono n₀) hN (hhit N le_rfl)]
  exact Finset.single_le_sum (f := fun a => |φ a|) (fun a _ => abs_nonneg _)
    (Finset.mem_coe.mp (hitVertex_mem (hhit N le_rfl)))

/-- **Paper Lemma 2.20, (2.49), general form.** Let `A` be finite and non-empty, `B` disjoint from `A`, and let `u` minimise
the Dirichlet energy subject to `u = φ` on `A ∪ B`, where `φ = 0` on `B`. Then `u(v) = E_v[φ(X_{τ_A}); Ξ_A ⊆ Ξ_B]`. -/
theorem IsKilledMinimizer.eq_integral_hitIndicator {A : Finset V} (hA : A.Nonempty) {B : Set V}
    (hd : Disjoint (↑A : Set V) B) {φ u : V → ℝ} (hφB : ∀ y ∈ B, φ y = 0)
    (hu : IsKilledMinimizer G (fun _ => 0) ((↑A : Set V) ∪ B) φ u) (n₀ : ℕ) (v : V) :
    u v = ∫ ω, hitIndicator (E.levelSets n₀) (↑A) B φ ω ∂E.coupling hG n₀ v := by
  obtain ⟨F, hFmono, hFB, hFcov⟩ := exists_finset_exhaustion B
  have hdF : ∀ m, Disjoint (↑A : Set V) (↑(F m) : Set V) := fun m =>
    Set.disjoint_of_subset_right (hFB m) hd
  have hneF : ∀ m, (↑(A ∪ F m) : Set V).Nonempty := fun m =>
    Finset.coe_nonempty.2 (hA.mono Finset.subset_union_left)
  have hex : ∀ m, ∃ U, IsKilledMinimizer G (fun _ => 0) (↑(A ∪ F m) : Set V) φ U := fun m =>
    exists_isKilledMinimizer_of_finite_boundary hG (hneF m) (A ∪ F m).finite_toSet _ φ
  choose U hU using hex
  have hsubU : ∀ m, (↑(A ∪ F m) : Set V) ⊆ (↑A : Set V) ∪ B := fun m => by
    rw [Finset.coe_union]
    exact union_subset_union_right _ (hFB m)
  set M : ℝ := ∑ a ∈ A, |φ a| with hM
  have hMA : ∀ a ∈ A, |φ a| ≤ M := fun a ha => Finset.single_le_sum (f := fun a => |φ a|)
    (fun a _ => abs_nonneg _) ha
  have hMB : 0 ≤ M := Finset.sum_nonneg fun a _ => abs_nonneg _
  have hφM : ∀ x ∈ (↑A : Set V) ∪ B, |φ x| ≤ M := by
    rintro x (hx | hx)
    · exact hMA x (Finset.mem_coe.mp hx)
    · rw [hφB x hx, abs_zero]
      exact hMB
  have hUuniv : ∀ m, IsKilledMinimizer G ((univ : Set V).indicator fun _ => 0)
      (↑(A ∪ F m) : Set V) φ (U m) := fun m => by
    rw [indicator_univ]
    exact hU m
  have hlim : Tendsto (fun m => U m v) atTop (𝓝 (u v)) := by
    refine hu.tendsto_of_exhaustion hG (Set.Nonempty.mono (hsubU 0) (hneF 0)) (W := univ)
      (subset_univ _) hφM ?_ (A := fun m => ↑(A ∪ F m)) (Wn := fun _ => univ) hsubU hneF ?_
      (fun _ => subset_rfl) (fun _ _ => Eventually.of_forall fun _ => mem_univ _) hUuniv v
    · simp
    · rintro x (hx | hx)
      · exact Eventually.of_forall fun m =>
          Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hx))
      · obtain ⟨m, hm⟩ := hFcov x hx
        filter_upwards [eventually_ge_atTop m] with k hk
        exact Finset.mem_coe.mpr (Finset.mem_union_right _ (hFmono hk hm))
  -- `φ` modified to vanish on all of `B`, so that `φ` on `F m` vanishes
  have hrep : ∀ m, U m v = ∫ ω, hitIndicator (E.levelSets n₀) (↑A) (↑(F m)) φ ω ∂E.coupling hG n₀ v := by
    intro m
    obtain ⟨N, hN⟩ := Exhaustion.exists_finset_subset_levelSets E n₀ (A ∪ F m)
    rw [(hU m).eq_integral_hitVertex_union hG E hA n₀ hN v]
    exact integral_congr_ae ((coupling_ae_hitIndicator_finset hG E n₀ v hA (hdF m)
      (fun y hy => hφB y (hFB m (Finset.mem_coe.mpr hy))) hN).mono fun ω h => h.symm)
  have hlim2 : Tendsto (fun m => ∫ ω, hitIndicator (E.levelSets n₀) (↑A) (↑(F m)) φ ω ∂E.coupling hG n₀ v)
      atTop (𝓝 (∫ ω, hitIndicator (E.levelSets n₀) (↑A) B φ ω ∂E.coupling hG n₀ v)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M) (fun m => ?_) (integrable_const M)
      (fun m => ?_) ?_
    · obtain ⟨N, hN⟩ := Exhaustion.exists_finset_subset_levelSets E n₀ (A ∪ F m)
      have hmeas : Measurable fun ω : ℕ → ℕ → V => φ (hitVertex (↑(A ∪ F m) : Set V) (ω N)) :=
        ((measurable_of_countable φ).comp (measurable_hitVertex _)).comp (measurable_pi_apply N)
      exact hmeas.aestronglyMeasurable.congr
        ((coupling_ae_hitIndicator_finset hG E n₀ v hA (hdF m)
          (fun y hy => hφB y (hFB m (Finset.mem_coe.mpr hy))) hN).mono fun ω h => h.symm)
    · filter_upwards [coupling_ae_abs_phi_xiHit_le hG E n₀ v hA φ] with ω hω
      rw [Real.norm_eq_abs]
      by_cases hs : xiBefore (E.levelSets n₀) ω (↑A : Set V) ⊆
          xiBefore (E.levelSets n₀) ω (↑(F m) : Set V)
      · rw [hitIndicator_of_subset hs]
        exact hω
      · rw [hitIndicator_of_not_subset hs, abs_zero]
        exact hMB
    · refine ae_of_all _ fun ω => ?_
      have hBeq : B = ⋃ m, (↑(F m) : Set V) := by
        ext x
        simp only [mem_iUnion]
        exact ⟨fun hx => (hFcov x hx).imp fun m hm => Finset.mem_coe.mpr hm,
          fun ⟨m, hm⟩ => hFB m hm⟩
      by_cases hω : xiBefore (E.levelSets n₀) ω (↑A : Set V) ⊆ xiBefore (E.levelSets n₀) ω B
      · have hall : ∀ m, xiBefore (E.levelSets n₀) ω (↑A : Set V) ⊆
            xiBefore (E.levelSets n₀) ω (↑(F m) : Set V) := fun m a ha =>
          xiBefore_mono (hFB m) (hω ha)
        simp_rw [hitIndicator_of_subset (hall _), hitIndicator_of_subset hω]
        exact tendsto_const_nhds
      · have hex2 : ∃ m, ¬ xiBefore (E.levelSets n₀) ω (↑A : Set V) ⊆
            xiBefore (E.levelSets n₀) ω (↑(F m) : Set V) := by
          by_contra hcon
          push Not at hcon
          rw [hBeq] at hω
          exact hω (xiBefore_subset_iUnion_iff.2 hcon)
        obtain ⟨m, hm⟩ := hex2
        have hev : ∀ᶠ k in atTop, hitIndicator (E.levelSets n₀) (↑A) (↑(F k)) φ ω = 0 := by
          filter_upwards [eventually_ge_atTop m] with k hk
          refine hitIndicator_of_not_subset fun hk' => hm fun a ha => ?_
          exact xiBefore_mono (Finset.coe_subset.2 (hFmono hk)) (hk' ha)
        rw [hitIndicator_of_not_subset hω]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  simp_rw [← hrep] at hlim2
  exact tendsto_nhds_unique hlim hlim2

/-- The event `Ξ_A ⊆ Ξ_B` is null-measurable. -/
lemma nullMeasurableSet_xiBefore_subset (n₀ : ℕ) (v : V) {A : Finset V} (hA : A.Nonempty) {B : Set V}
    (hd : Disjoint (↑A : Set V) B) :
    NullMeasurableSet {ω : ℕ → ℕ → V | xiBefore (E.levelSets n₀) ω (↑A : Set V) ⊆
      xiBefore (E.levelSets n₀) ω B} (E.coupling hG n₀ v) := by
  obtain ⟨F, -, hFB, hFcov⟩ := exists_finset_exhaustion B
  have hBeq : B = ⋃ m, (↑(F m) : Set V) := by
    ext x
    simp only [mem_iUnion]
    exact ⟨fun hx => (hFcov x hx).imp fun m hm => Finset.mem_coe.mpr hm, fun ⟨m, hm⟩ => hFB m hm⟩
  have heq : {ω : ℕ → ℕ → V | xiBefore (E.levelSets n₀) ω (↑A : Set V) ⊆ xiBefore (E.levelSets n₀) ω B} =
      ⋂ m, {ω : ℕ → ℕ → V | xiBefore (E.levelSets n₀) ω (↑A : Set V) ⊆
        xiBefore (E.levelSets n₀) ω (↑(F m) : Set V)} := by
    ext ω
    simp only [mem_iInter, mem_ofPred_eq]
    conv_lhs => rw [hBeq]
    exact xiBefore_subset_iUnion_iff
  rw [heq]
  refine NullMeasurableSet.iInter fun m => ?_
  obtain ⟨N, hN⟩ := Exhaustion.exists_finset_subset_levelSets E n₀ (A ∪ F m)
  have hmeas : MeasurableSet {ω : ℕ → ℕ → V | hitVertex (↑(A ∪ F m) : Set V) (ω N) ∈ A} :=
    ((measurable_hitVertex _).comp (measurable_pi_apply N)) (Set.to_countable (↑A : Set V)).measurableSet
  refine hmeas.nullMeasurableSet.congr ?_
  rw [Filter.eventuallyEq_set]
  filter_upwards [coupling_ae_xiBefore_subset_finset hG E n₀ v hA
    (Set.disjoint_of_subset_right (hFB m) hd) hN] with ω h
  exact h.2.1.symm

omit [Countable V] [MeasurableSingletonClass V] [Nontrivial V] in
lemma real_eq_integral_indicator₀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s : Set Ω}
    (hs : NullMeasurableSet s μ) : μ.real s = ∫ x, s.indicator (fun _ => (1 : ℝ)) x ∂μ := by
  rw [integral_indicator₀ hs, setIntegral_const]
  simp

/-- **Paper Lemma 2.20, (2.49), first statement.** If `u` minimises the Dirichlet energy with `u = 1` on `A` and `u = 0` on
`B`, then `P_v[Ξ_A ⊆ Ξ_B] = u(v)`. -/
theorem coupling_xiBefore_subset_real_eq {A : Finset V} (hA : A.Nonempty) {B : Set V}
    (hd : Disjoint (↑A : Set V) B) {φ u : V → ℝ} (hφA : ∀ y ∈ A, φ y = 1) (hφB : ∀ y ∈ B, φ y = 0)
    (hu : IsKilledMinimizer G (fun _ => 0) ((↑A : Set V) ∪ B) φ u) (n₀ : ℕ) (v : V) :
    (E.coupling hG n₀ v).real {ω | xiBefore (E.levelSets n₀) ω (↑A : Set V) ⊆
      xiBefore (E.levelSets n₀) ω B} = u v := by
  rw [hu.eq_integral_hitIndicator hG E hA hd hφB n₀ v,
    real_eq_integral_indicator₀ (nullMeasurableSet_xiBefore_subset hG E n₀ v hA hd)]
  obtain ⟨N, hN⟩ := Exhaustion.exists_finset_subset_levelSets E n₀ A
  refine integral_congr_ae ?_
  filter_upwards [E.coupling_ae_consistent hG n₀ v,
    Exhaustion.coupling_ae_hitTime_ne_top hG E n₀ v hA hN] with ω hc hhit
  by_cases hs : xiBefore (E.levelSets n₀) ω (↑A : Set V) ⊆ xiBefore (E.levelSets n₀) ω B
  · rw [hitIndicator_of_subset hs, xiHit_eq_hitVertex hc (E.levelSets_mono n₀) hN (hhit N le_rfl),
      hφA _ (Finset.mem_coe.mp (hitVertex_mem (hhit N le_rfl))), indicator_of_mem (show ω ∈ _ from hs)]
  · rw [hitIndicator_of_not_subset hs, indicator_of_notMem (show ω ∉ _ from hs)]

/-- **Paper Lemma 2.20, (2.49), second statement.** If `u_p` minimises the Dirichlet energy with `u_p = 𝟏_p` on `A` and
`u_p = 0` on `B`, then `P_v[Ξ_A ⊆ Ξ_B, X_{τ_A} = p] = u_p(v)`. -/
theorem coupling_xiBefore_subset_hit_real_eq {A : Finset V} (hA : A.Nonempty) {B : Set V}
    (hd : Disjoint (↑A : Set V) B) {p : V} {φ u : V → ℝ} (hφA : ∀ y ∈ A, φ y = if y = p then 1 else 0)
    (hφB : ∀ y ∈ B, φ y = 0) (hu : IsKilledMinimizer G (fun _ => 0) ((↑A : Set V) ∪ B) φ u) (n₀ : ℕ)
    (v : V) :
    (E.coupling hG n₀ v).real {ω | xiBefore (E.levelSets n₀) ω (↑A : Set V) ⊆
      xiBefore (E.levelSets n₀) ω B ∧ xiHit (E.levelSets n₀) ω (↑A : Set V) = p} = u v := by
  obtain ⟨N, hN⟩ := Exhaustion.exists_finset_subset_levelSets E n₀ A
  have hmeasHit : NullMeasurableSet {ω : ℕ → ℕ → V | xiHit (E.levelSets n₀) ω (↑A : Set V) = p}
      (E.coupling hG n₀ v) := by
    have hmeas : MeasurableSet {ω : ℕ → ℕ → V | hitVertex (↑A : Set V) (ω N) = p} :=
      ((measurable_hitVertex _).comp (measurable_pi_apply N)) (measurableSet_singleton p)
    refine hmeas.nullMeasurableSet.congr ?_
    rw [Filter.eventuallyEq_set]
    filter_upwards [E.coupling_ae_consistent hG n₀ v,
      Exhaustion.coupling_ae_hitTime_ne_top hG E n₀ v hA hN] with ω hc hhit
    rw [xiHit_eq_hitVertex hc (E.levelSets_mono n₀) hN (hhit N le_rfl)]
  have hset := (nullMeasurableSet_xiBefore_subset hG E n₀ v hA hd).inter hmeasHit
  rw [hu.eq_integral_hitIndicator hG E hA hd hφB n₀ v]
  have hset' : NullMeasurableSet {ω : ℕ → ℕ → V | xiBefore (E.levelSets n₀) ω (↑A : Set V) ⊆
      xiBefore (E.levelSets n₀) ω B ∧ xiHit (E.levelSets n₀) ω (↑A : Set V) = p}
      (E.coupling hG n₀ v) := hset
  rw [real_eq_integral_indicator₀ hset']
  refine integral_congr_ae ?_
  filter_upwards [E.coupling_ae_consistent hG n₀ v,
    Exhaustion.coupling_ae_hitTime_ne_top hG E n₀ v hA hN] with ω hc hhit
  have hmemA : xiHit (E.levelSets n₀) ω (↑A : Set V) ∈ A := by
    rw [xiHit_eq_hitVertex hc (E.levelSets_mono n₀) hN (hhit N le_rfl)]
    exact Finset.mem_coe.mp (hitVertex_mem (hhit N le_rfl))
  by_cases hs : xiBefore (E.levelSets n₀) ω (↑A : Set V) ⊆ xiBefore (E.levelSets n₀) ω B
  · rw [hitIndicator_of_subset hs, hφA _ hmemA]
    by_cases hp : xiHit (E.levelSets n₀) ω (↑A : Set V) = p
    · have hmem : ω ∈ {ω : ℕ → ℕ → V | xiBefore (E.levelSets n₀) ω (↑A : Set V) ⊆
          xiBefore (E.levelSets n₀) ω B ∧ xiHit (E.levelSets n₀) ω (↑A : Set V) = p} := ⟨hs, hp⟩
      rw [if_pos hp, indicator_of_mem hmem]
    · have hmem : ω ∉ {ω : ℕ → ℕ → V | xiBefore (E.levelSets n₀) ω (↑A : Set V) ⊆
          xiBefore (E.levelSets n₀) ω B ∧ xiHit (E.levelSets n₀) ω (↑A : Set V) = p} := fun h => hp h.2
      rw [if_neg hp, indicator_of_notMem hmem]
  · have hmem : ω ∉ {ω : ℕ → ℕ → V | xiBefore (E.levelSets n₀) ω (↑A : Set V) ⊆
        xiBefore (E.levelSets n₀) ω B ∧ xiHit (E.levelSets n₀) ω (↑A : Set V) = p} := fun h => hs h.1
    rw [hitIndicator_of_not_subset hs, indicator_of_notMem hmem]

end General

section Separating

omit [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] [Nontrivial V] in
include hG in
/-- The core of Paper Lemma 2.21: the `E₀`-minimiser equal to `1` on `A` and `0` on a finite set `B'` which is separated from
`v` by `A` equals `1` at `v`. On the connected component `C` of `v` in `V ∖ A`, replacing the minimiser by `1` does not raise
the energy, since all neighbours of `C` outside `C` lie in `A`. -/
theorem IsKilledMinimizer.eq_one_of_separates {A B' : Set V} {v : V} (hv : v ∉ A)
    (hsep : ∀ y ∈ B', ∀ w : G.toSimpleGraph.Walk v y, ∃ z ∈ w.support, z ∈ A) {φ u : V → ℝ}
    (hne : (A ∪ B').Nonempty) (hφA : ∀ y ∈ A, φ y = 1)
    (hu : IsKilledMinimizer G (fun _ => 0) (A ∪ B') φ u) : u v = 1 := by
  set C : Set V := {x | ∃ w : G.toSimpleGraph.Walk v x, ∀ z ∈ w.support, z ∉ A} with hC
  have hvC : v ∈ C := ⟨SimpleGraph.Walk.nil, fun z hz => by
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ hv⟩
  have hCA : ∀ x ∈ C, x ∉ A := fun x ⟨w, hw⟩ => hw x w.end_mem_support
  have hCB : ∀ x ∈ C, x ∉ B' := fun x ⟨w, hw⟩ hx => by
    obtain ⟨z, hz, hzA⟩ := hsep x hx w
    exact hw z hz hzA
  have hstep : ∀ x y, G.toSimpleGraph.Adj x y → x ∈ C → y ∉ C → y ∈ A := by
    rintro x y hxy ⟨w, hw⟩ hy
    by_contra hyA
    refine hy ⟨w.concat hxy, fun z hz => ?_⟩
    rw [SimpleGraph.Walk.support_concat] at hz
    rcases List.mem_append.mp hz with hz | hz
    · exact hw z hz
    · rw [List.mem_singleton.mp hz]
      exact hyA
  set f : V → ℝ := fun x => if x ∈ C then 1 else u x with hf
  have hfout : ∀ x, x ∉ C → f x = u x := fun x hx => by simp [hf, hx]
  have hfin : ∀ x, x ∈ C → f x = 1 := fun x hx => by simp [hf, hx]
  have huA : ∀ y ∈ A, u y = 1 := fun y hy => by rw [hu.eqOn (Or.inl hy), hφA y hy]
  have hfEq : EqOn f φ (A ∪ B') := by
    rintro x (hx | hx)
    · rw [hfout x fun h => hCA x h hx, hu.eqOn (Or.inl hx)]
    · rw [hfout x fun h => hCB x h hx, hu.eqOn (Or.inr hx)]
  have hgrad : ∀ p : V × V, G.gradSq f p ≤ G.gradSq u p := by
    rintro ⟨x, y⟩
    simp only [ConductanceGraph.gradSq]
    by_cases hc : G.c x y = 0
    · simp [hc]
    have hxy : G.toSimpleGraph.Adj x y := lt_of_le_of_ne (G.c_nonneg x y) (Ne.symm hc)
    refine mul_le_mul_of_nonneg_left ?_ (G.c_nonneg _ _)
    by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
    · rw [hfin x hx, hfin y hy]
      simpa using sq_nonneg _
    · rw [hfin x hx, hfout y hy, huA y (hstep x y hxy hx hy)]
      simpa using sq_nonneg _
    · rw [hfout x hx, hfin y hy, huA x (hstep y x hxy.symm hy hx)]
      simpa using sq_nonneg _
    · rw [hfout x hx, hfout y hy]
  have hle : killedEnergy G (fun _ => 0) (A ∪ B') f ≤ killedEnergy G (fun _ => 0) (A ∪ B') u := by
    rw [killedEnergy_zero_eq, killedEnergy_zero_eq]
    exact ENNReal.div_le_div_right (ENNReal.tsum_le_tsum fun p => ENNReal.ofReal_le_ofReal (hgrad p)) _
  have hfmin : IsKilledMinimizer G (fun _ => 0) (A ∪ B') φ f :=
    ⟨hfEq, hle.trans_lt hu.lt_top, fun g hg => hle.trans (hu.le g hg)⟩
  have heq := hu.unique hG hne hfmin
  rw [heq, hfin v hvC]

/-- The finite core of Paper Lemma 2.21: a.s. `Ξ_A ⊆ Ξ_{B'}` for finite `B' ⊆ B ∖ A`. -/
lemma coupling_ae_xiBefore_subset_finset_of_separates {A : Set V} {B' : Finset V} {v : V} (hv : v ∉ A)
    (hAne : A.Nonempty) (hd : Disjoint A (↑B' : Set V))
    (hsep : ∀ y ∈ (↑B' : Set V), ∀ w : G.toSimpleGraph.Walk v y, ∃ z ∈ w.support, z ∈ A) (n₀ : ℕ) :
    ∀ᵐ ω ∂E.coupling hG n₀ v, xiBefore (E.levelSets n₀) ω A ⊆ xiBefore (E.levelSets n₀) ω (↑B' : Set V) := by
  obtain ⟨F₀, hF₀mono, hF₀A, hF₀cov⟩ := exists_finset_exhaustion A
  obtain ⟨a₀, ha₀⟩ := hAne
  obtain ⟨m₀, hm₀⟩ := hF₀cov a₀ ha₀
  set F : ℕ → Finset V := fun n => F₀ (n + m₀) with hF
  have hFA : ∀ n, (↑(F n) : Set V) ⊆ A := fun n => hF₀A _
  have hFne : ∀ n, (F n).Nonempty := fun n => ⟨a₀, hF₀mono (Nat.le_add_left m₀ n) hm₀⟩
  have hFd : ∀ n, Disjoint (↑(F n) : Set V) (↑B' : Set V) := fun n =>
    Set.disjoint_of_subset_left (hFA n) hd
  set φ : V → ℝ := fun y => if y ∈ A then 1 else 0 with hφ
  have hφA : ∀ y ∈ A, φ y = 1 := fun y hy => by simp [hφ, hy]
  have hφB : ∀ y ∈ (↑B' : Set V), φ y = 0 := fun y hy => by
    have hyA : y ∉ A := fun h => Set.disjoint_left.mp hd h hy
    simp [hφ, hyA]
  have hbdry : (A ∪ (↑B' : Set V)).Nonempty := ⟨a₀, Or.inl ha₀⟩
  obtain ⟨ũ, hũ⟩ : ∃ ũ, IsKilledMinimizer G (fun _ => 0) (A ∪ (↑B' : Set V)) φ ũ := by
    refine exists_isKilledMinimizer hG hbdry ⟨fun y => 1 - (if y ∈ B' then 1 else 0), ?_, ?_⟩
    · rintro y (hy | hy)
      · have hyB : y ∉ B' := fun h => Set.disjoint_left.mp hd hy (Finset.mem_coe.mpr h)
        simp [hφ, hy, hyB]
      · have hyB : y ∈ B' := Finset.mem_coe.mp hy
        simp [hyB, hφB y hy]
    · rw [killedEnergy_zero_eq, dirichletEnergy_lt_top_iff]
      exact (G.hasFiniteEnergy_const 1).sub
        (G.hasFiniteEnergy_of_support_subset B' fun x hx => by simp [hx])
  have hũv : ũ v = 1 := hũ.eq_one_of_separates hG hv hsep hbdry hφA
  have hex : ∀ n, ∃ U, IsKilledMinimizer G (fun _ => 0) ((↑(F n) : Set V) ∪ (↑B' : Set V)) φ U := fun n =>
    exists_isKilledMinimizer_of_finite_boundary hG
      ⟨(hFne n).choose, Or.inl (Finset.mem_coe.mpr (hFne n).choose_spec)⟩
      ((F n).finite_toSet.union B'.finite_toSet) _ φ
  choose U hU using hex
  have hUuniv : ∀ n, IsKilledMinimizer G ((univ : Set V).indicator fun _ => 0)
      ((↑(F n) : Set V) ∪ (↑B' : Set V)) φ (U n) := fun n => by
    rw [indicator_univ]
    exact hU n
  have hlim : Tendsto (fun n => U n v) atTop (𝓝 (ũ v)) := by
    refine hũ.tendsto_of_exhaustion hG hbdry (W := univ) (M := 1) (subset_univ _) ?_ ?_
      (A := fun n => (↑(F n) : Set V) ∪ (↑B' : Set V)) (Wn := fun _ => univ) ?_ ?_ ?_
      (fun _ => subset_rfl) (fun _ _ => Eventually.of_forall fun _ => mem_univ _) hUuniv v
    · intro x _
      simp only [hφ]
      split_ifs <;> simp
    · simp
    · exact fun n => union_subset_union_left _ (hFA n)
    · exact fun n => ⟨(hFne n).choose, Or.inl (Finset.mem_coe.mpr (hFne n).choose_spec)⟩
    · rintro x (hx | hx)
      · obtain ⟨m, hm⟩ := hF₀cov x hx
        filter_upwards [eventually_ge_atTop m] with k hk
        exact Or.inl (Finset.mem_coe.mpr (hF₀mono (hk.trans (Nat.le_add_right k m₀)) hm))
      · exact Eventually.of_forall fun _ => Or.inr hx
  rw [hũv] at hlim
  have hprob : ∀ n, (E.coupling hG n₀ v).real {ω | xiBefore (E.levelSets n₀) ω (↑(F n) : Set V) ⊆
      xiBefore (E.levelSets n₀) ω (↑B' : Set V)} = U n v := fun n =>
    coupling_xiBefore_subset_real_eq hG E (hFne n) (hFd n)
      (fun y hy => hφA y (hFA n (Finset.mem_coe.mpr hy))) hφB (hU n) n₀ v
  set S : Set (ℕ → ℕ → V) := {ω | xiBefore (E.levelSets n₀) ω A ⊆
    xiBefore (E.levelSets n₀) ω (↑B' : Set V)} with hS
  have hSsub : ∀ n, {ω | xiBefore (E.levelSets n₀) ω (↑(F n) : Set V) ⊆
      xiBefore (E.levelSets n₀) ω (↑B' : Set V)} ⊆ S := fun n ω hω a ha =>
    hω (xiBefore_mono (hFA n) ha)
  have hcompl : ∀ n, (E.coupling hG n₀ v) Sᶜ ≤ ENNReal.ofReal (1 - U n v) := by
    intro n
    refine (measure_mono (compl_subset_compl.2 (hSsub n))).trans ?_
    rw [prob_compl_eq_one_sub₀ (nullMeasurableSet_xiBefore_subset hG E n₀ v (hFne n) (hFd n))]
    have hreal := hprob n
    rw [← hreal, measureReal_def, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hzero : (E.coupling hG n₀ v) Sᶜ = 0 := by
    have htend : Tendsto (fun n => ENNReal.ofReal (1 - U n v)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (hlim.const_sub 1)
      simpa using this
    exact le_antisymm (ge_of_tendsto' htend hcompl) bot_le
  exact mem_ae_iff.mpr hzero

/-- **Paper Lemma 2.21, (2.51), as repaired (W1#23).** If every path from `v` to a point of `B` meets `A` (which is the
hypothesis "any path from `v` to `B` hits `A` before or at the same time as `B`": apply it to the part of the path up to the
first point of `B`), then a.s. `Ξ_A ⊆ Ξ_B`. -/
theorem coupling_ae_xiBefore_subset_of_separates {A B : Set V} {v : V}
    (hsep : ∀ y ∈ B, ∀ w : G.toSimpleGraph.Walk v y, ∃ z ∈ w.support, z ∈ A) (n₀ : ℕ) :
    ∀ᵐ ω ∂E.coupling hG n₀ v, xiBefore (E.levelSets n₀) ω A ⊆ xiBefore (E.levelSets n₀) ω B := by
  by_cases hvA : v ∈ A
  · filter_upwards [coupling_ae_xiBefore_eq_empty hG E n₀ hvA] with ω hω
    rw [hω]
    exact empty_subset _
  by_cases hAne : A.Nonempty
  swap
  · have hAe : A = ∅ := not_nonempty_iff_eq_empty.mp hAne
    have hBe : B = ∅ := by
      refine eq_empty_of_forall_notMem fun y hy => ?_
      obtain ⟨w⟩ := hG.preconnected v y
      obtain ⟨z, -, hz⟩ := hsep y hy w
      exact hAne ⟨z, hz⟩
    rw [hAe, hBe]
    exact ae_of_all _ fun _ => subset_rfl
  obtain ⟨F, -, hFB, hFcov⟩ := exists_finset_exhaustion (B \ A)
  have hall : ∀ᵐ ω ∂E.coupling hG n₀ v, ∀ m, xiBefore (E.levelSets n₀) ω A ⊆
      xiBefore (E.levelSets n₀) ω (↑(F m) : Set V) := by
    rw [ae_all_iff]
    intro m
    refine coupling_ae_xiBefore_subset_finset_of_separates hG E hvA hAne
      (Set.disjoint_left.mpr fun x hxA hxF => (hFB m hxF).2 hxA)
      (fun y hy w => hsep y (hFB m hy).1 w) n₀
  filter_upwards [hall] with ω hω a ha
  refine ⟨ha.1, fun c hc hle hcB => ?_⟩
  by_cases hcA : Yxi (E.levelSets n₀) ω c ∈ A
  · exact ha.2 c hc hle hcA
  · obtain ⟨m, hm⟩ := hFcov _ ⟨hcB, hcA⟩
    exact (hω m ha).2 c hc hle (Finset.mem_coe.mpr hm)

/-- The outer vertex boundary `∂A = {y ∉ A : y ∼ x for some x ∈ A}`. -/
def outerBoundary (G : ConductanceGraph V) (A : Set V) : Set V := {y | y ∉ A ∧ ∃ x ∈ A, G.Adj x y}

omit [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] [Nontrivial V] in
/-- A walk from `A` to the complement of `A` meets the outer boundary. -/
lemma exists_mem_support_outerBoundary {A : Set V} :
    ∀ {x y : V} (w : G.toSimpleGraph.Walk x y), x ∈ A → y ∉ A →
      ∃ z ∈ w.support, z ∈ outerBoundary G A
  | _, _, .nil, hx, hy => absurd hx hy
  | x, y, .cons (v := u) h p, hx, hy => by
    by_cases hu : u ∈ A
    · obtain ⟨z, hz, hzB⟩ := exists_mem_support_outerBoundary p hu hy
      exact ⟨z, by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hz, hzB⟩
    · refine ⟨u, ?_, hu, x, hx, h⟩
      rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ p.start_mem_support

/-- **Paper (2.52).** For any `A` and `v ∈ A`, a.s. `Ξ_{V ∖ A} = Ξ_{∂A}`: the walk reflected off of `∞` does not skip over
the boundary. -/
theorem coupling_ae_xiBefore_compl_eq {A : Set V} {v : V} (hv : v ∈ A) (n₀ : ℕ) :
    ∀ᵐ ω ∂E.coupling hG n₀ v,
      xiBefore (E.levelSets n₀) ω Aᶜ = xiBefore (E.levelSets n₀) ω (outerBoundary G A) := by
  filter_upwards [coupling_ae_xiBefore_subset_of_separates hG E (A := outerBoundary G A) (B := Aᶜ)
    (fun y hy w => exists_mem_support_outerBoundary w hv hy) n₀] with ω hω
  exact Subset.antisymm (xiBefore_mono fun _ hy => hy.1) hω

end Separating

end ParameterizedWalk
