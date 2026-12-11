import PositiveQMetric.S21.B_11Bridge

/-!
# SV-21.11: fresh target arms are original (hybrid chunks)

Theorem 13.46, paper pp. 96–97, text lines 5094–5100 (SV-21.11 of the blueprint, "Proof
invariant"): "Choose the first surviving target-support visit. In the immediately preceding
original chunk, trace backwards […] The chunk starts either at a global endpoint or at an endpoint
of an insertion in another working region; both are outside the target region. […] The
corresponding original interval of `P` may include pieces erased earlier; it still exists in the
original parameter."

This is the hybrid half of SV-21.11 (the blueprint's `fresh_target_arms_are_original`). The 13.42
half — contacts on the **original** path between two original times off the working region — is
the forward prover's `s21_fresh_inactive_curve` (PR-SV-21), taken here as the hypothesis `horig`
in exactly its conclusion form (transported to the parameter interval `[0,T]`).

`s21B_freshContactsInput_of_original`: for a hybrid fresh at the open working region `W`, with
the open support inside `W` and the global endpoints outside `W`, the chunk ends
`σ_in ≤ (first visit) ≤ (last visit) ≤ σ_out` are retained original times off `W`; the contacts
returned by `horig` on `[σ_in, σ_out]` lie on the two surviving chunks, bracket every hybrid visit
strictly, and the connection is reparametrized onto the contact interval. The result is the named
input `S21_11FreshContactsInput` consumed by SV-21.12 (`s21B_restored_of_fresh`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open S19

variable {X : Type*} [TopologicalSpace X] {D E : ExtMetric X} {O : OriginalPath D}

/-- A time just before a positive time `σ`, inside a given open interval `(J₁, σ)` and a given
ball around `σ`, and nonnegative. -/
theorem s21B_exists_time_left {σ J₁ ε : ℝ} (hσ : 0 < σ) (hJ : J₁ < σ) (hε : 0 < ε) :
    ∃ u : ℝ, J₁ < u ∧ u < σ ∧ 0 ≤ u ∧ dist u σ < ε := by
  refine ⟨max (max ((J₁ + σ) / 2) (σ - ε / 2)) (σ / 2), ?_, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact max_lt (max_lt (by linarith) (by linarith)) (by linarith)
  · exact le_trans (by linarith) (le_max_right _ _)
  · have h1 : σ - ε / 2 ≤ max (max ((J₁ + σ) / 2) (σ - ε / 2)) (σ / 2) :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    have h2 : max (max ((J₁ + σ) / 2) (σ - ε / 2)) (σ / 2) < σ :=
      max_lt (max_lt (by linarith) (by linarith)) (by linarith)
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    linarith

/-- A time just after `σ < T`, inside `(σ, J₂)` and a given ball, and at most `T`. -/
theorem s21B_exists_time_right {σ J₂ T ε : ℝ} (hσ : σ < T) (hJ : σ < J₂) (hε : 0 < ε) :
    ∃ u : ℝ, σ < u ∧ u < J₂ ∧ u ≤ T ∧ dist u σ < ε := by
  refine ⟨min (min ((σ + J₂) / 2) (σ + ε / 2)) ((σ + T) / 2), ?_, ?_, ?_, ?_⟩
  · exact lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  · exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
  · exact le_trans (min_le_right _ _) (by linarith)
  · have h1 : min (min ((σ + J₂) / 2) (σ + ε / 2)) ((σ + T) / 2) ≤ σ + ε / 2 :=
      le_trans (min_le_left _ _) (min_le_right _ _)
    have h2 : σ < min (min ((σ + J₂) / 2) (σ + ε / 2)) ((σ + T) / 2) :=
      lt_min (lt_min (by linarith) (by linarith)) (by linarith)
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    linarith

/-- A deleted time of a hybrid fresh at `W` is not mapped into `W`. -/
theorem s21B_deleted_not_mem (hy : HybridCurve O E) {W : Set X} (hf : hy.Fresh W) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) O.duration) (hdel : u ∉ retainedTimes 0 O.duration hy.original_deleted) :
    hy.curve u ∉ W := by
  intro huW
  rcases hy.covers u hu with ho | ⟨p, hp, hl⟩
  · exact hdel ho
  · have hr : hy.curve u ∈ p.region := by
      rw [hy.insertion_eq p hp hl]; exact p.confined hl.1
    exact Set.disjoint_left.mp (hf p hp) hr huW

/-- **SV-21.11, hybrid half (`fresh_target_arms_are_original`), and the named input.** -/
theorem s21B_freshContactsInput_of_original (hy : HybridCurve O E) (hval : Continuous E.val)
    {W supp : Set X} (hWo : IsOpen W) (hso : IsOpen supp) (hsW : supp ⊆ W) (hf : hy.Fresh W)
    (h0 : hy.curve 0 ∉ W) (hT : hy.curve O.duration ∉ W) {ε₀ s : ℝ}
    (horig : ∀ σ σ', 0 ≤ σ → σ < σ' → σ' ≤ O.duration → O.curve σ ∉ W → O.curve σ' ∉ W →
      (∃ t ∈ Icc σ σ', O.curve t ∈ supp) →
      ∃ α β : ℝ, σ ≤ α ∧ α < β ∧ β ≤ σ' ∧
        (∀ t ∈ Icc σ σ', O.curve t ∈ supp → t ∈ Icc α β) ∧
        ∃ (γ : ℝ → X) (a e : ℝ), E.IsCurve γ a e ∧ ContinuousOn γ (Icc a e) ∧
          MapsTo γ (Icc a e) W ∧ γ a = O.curve α ∧ γ e = O.curve β ∧
          E.len γ a e < ENNReal.ofReal (ε₀ * s)) :
    S21_11FreshContactsInput E hy.curve O.duration ε₀ s W supp := by
  classical
  intro hvis
  set T := O.duration with hTdef
  set R := retainedTimes 0 T hy.original_deleted with hR
  set V : Set ℝ := {t | t ∈ Icc (0 : ℝ) T ∧ hy.curve t ∈ supp} with hVdef
  have hVne : V.Nonempty := by
    obtain ⟨t, ht, hts⟩ := hvis; exact ⟨t, ht, hts⟩
  have hbb : BddBelow V := ⟨0, fun t ht => ht.1.1⟩
  have hba : BddAbove V := ⟨T, fun t ht => ht.1.2⟩
  set t₁ := sInf V with ht₁
  set t₂ := sSup V with ht₂
  have hVret : ∀ v ∈ V, v ∈ R ∧ hy.curve v = O.curve v :=
    fun v hv => hy.fresh_original hf hv.1 (hsW hv.2)
  have ht₁v : ∀ v ∈ V, t₁ ≤ v := fun v hv => csInf_le hbb hv
  have ht₂v : ∀ v ∈ V, v ≤ t₂ := fun v hv => le_csSup hba hv
  have ht₁0 : 0 ≤ t₁ := le_csInf hVne fun t ht => ht.1.1
  have ht₂T : t₂ ≤ T := csSup_le hVne fun t ht => ht.1.2
  have ht₁₂ : t₁ ≤ t₂ := (ht₁v _ hVne.some_mem).trans (ht₂v _ hVne.some_mem)
  have hT0 : 0 ≤ T := O.duration_nonneg
  -- the left chunk end
  set Lset : Finset ℝ := insert 0 ((hy.original_deleted.filter
    (fun J => decide (J.1 < J.2 ∧ J.2 ≤ t₁))).map Prod.snd).toFinset with hLset
  have hLne : Lset.Nonempty := Finset.insert_nonempty _ _
  set σ := Lset.max' hLne with hσ
  have hσ0 : 0 ≤ σ := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hJσ : ∀ J ∈ hy.original_deleted, J.1 < J.2 → J.2 ≤ t₁ → J.2 ≤ σ := by
    intro J hJ h1 h2
    apply Finset.le_max'
    refine Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨J, ?_, rfl⟩))
    exact List.mem_filter.mpr ⟨hJ, by simp [h1, h2]⟩
  have hσt₁ : σ ≤ t₁ := by
    apply Finset.max'_le
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ht₁0
    · obtain ⟨J, hJ, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      have := (List.mem_filter.mp hJ).2
      simp only [decide_eq_true_eq] at this
      exact this.2
  have hleft : Icc σ t₁ ⊆ R := by
    intro x hx
    refine ⟨⟨hσ0.trans hx.1, hx.2.trans (ht₁₂.trans ht₂T)⟩, ?_⟩
    intro hxU
    obtain ⟨J, hJ, h1, h2⟩ : ∃ J ∈ hy.original_deleted, J.1 < x ∧ x < J.2 := by
      simpa only [mem_iUnion, mem_Ioo, exists_prop] using hxU
    by_cases hJt : J.2 ≤ t₁
    · exact absurd (hJσ J hJ (h1.trans h2) hJt) (not_le.mpr (lt_of_le_of_lt hx.1 h2))
    · push Not at hJt
      obtain ⟨v, hv, hvJ⟩ := exists_lt_of_csInf_lt hVne hJt
      have hvU : v ∈ ⋃ J ∈ hy.original_deleted, Ioo J.1 J.2 :=
        mem_iUnion₂.mpr ⟨J, hJ, lt_of_lt_of_le h1 (hx.2.trans (ht₁v v hv)), hvJ⟩
      exact (hVret v hv).1.2 hvU
  -- the right chunk end
  set Rset : Finset ℝ := insert T ((hy.original_deleted.filter
    (fun J => decide (J.1 < J.2 ∧ t₂ ≤ J.1))).map Prod.fst).toFinset with hRset
  have hRne : Rset.Nonempty := Finset.insert_nonempty _ _
  set σ' := Rset.min' hRne with hσ'
  have hσ'T : σ' ≤ T := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hJσ' : ∀ J ∈ hy.original_deleted, J.1 < J.2 → t₂ ≤ J.1 → σ' ≤ J.1 := by
    intro J hJ h1 h2
    apply Finset.min'_le
    refine Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨J, ?_, rfl⟩))
    exact List.mem_filter.mpr ⟨hJ, by simp [h1, h2]⟩
  have ht₂σ' : t₂ ≤ σ' := by
    apply Finset.le_min'
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ht₂T
    · obtain ⟨J, hJ, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      have := (List.mem_filter.mp hJ).2
      simp only [decide_eq_true_eq] at this
      exact this.2
  have hright : Icc t₂ σ' ⊆ R := by
    intro x hx
    refine ⟨⟨ht₁0.trans (ht₁₂.trans hx.1), hx.2.trans hσ'T⟩, ?_⟩
    intro hxU
    obtain ⟨J, hJ, h1, h2⟩ : ∃ J ∈ hy.original_deleted, J.1 < x ∧ x < J.2 := by
      simpa only [mem_iUnion, mem_Ioo, exists_prop] using hxU
    by_cases hJt : t₂ ≤ J.1
    · exact absurd (hJσ' J hJ (h1.trans h2) hJt) (not_le.mpr (lt_of_lt_of_le h1 hx.2))
    · push Not at hJt
      obtain ⟨v, hv, hvJ⟩ := exists_lt_of_lt_csSup hVne hJt
      have hvU : v ∈ ⋃ J ∈ hy.original_deleted, Ioo J.1 J.2 :=
        mem_iUnion₂.mpr ⟨J, hJ, hvJ, lt_of_le_of_lt ((ht₂v v hv).trans hx.1) h2⟩
      exact (hVret v hv).1.2 hvU
  -- the chunk ends are off the working region
  have hσmemR : σ ∈ R := hleft ⟨le_rfl, hσt₁⟩
  have hσ'memR : σ' ∈ R := hright ⟨ht₂σ', le_rfl⟩
  have hσW : O.curve σ ∉ W := by
    rw [← hy.original_eq hσmemR]
    intro hσW
    by_cases hσz : σ = 0
    · exact h0 (hσz ▸ hσW)
    have hσpos : 0 < σ := lt_of_le_of_ne hσ0 (Ne.symm hσz)
    have hmem : σ ∈ Lset := Finset.max'_mem _ _
    rcases Finset.mem_insert.mp hmem with hσ0' | hmem
    · exact hσz hσ0'
    obtain ⟨J, hJ, hJσ2⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
    have hJc := (List.mem_filter.mp hJ).2
    simp only [decide_eq_true_eq] at hJc
    have hnb : hy.curve ⁻¹' W ∈ 𝓝[Icc 0 T] σ :=
      (hy.continuous σ (hσmemR.1)).preimage_mem_nhdsWithin (hWo.mem_nhds hσW)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hnb
    obtain ⟨u, hJu, huσ, hu0, hud⟩ := s21B_exists_time_left hσpos (hJσ2 ▸ hJc.1) hε
    have huT : u ∈ Icc (0 : ℝ) T := ⟨hu0, huσ.le.trans (hσt₁.trans (ht₁₂.trans ht₂T))⟩
    have huW : hy.curve u ∈ W := hball ⟨Metric.mem_ball.mpr hud, huT⟩
    refine s21B_deleted_not_mem hy hf huT (fun hret => hret.2 ?_) huW
    exact mem_iUnion₂.mpr ⟨J, (List.mem_filter.mp hJ).1, hJu, hJσ2 ▸ huσ⟩
  have hσ'W : O.curve σ' ∉ W := by
    rw [← hy.original_eq hσ'memR]
    intro hσ'W
    by_cases hσ'z : σ' = T
    · exact hT (hσ'z ▸ hσ'W)
    have hσ'lt : σ' < T := lt_of_le_of_ne hσ'T hσ'z
    have hmem : σ' ∈ Rset := Finset.min'_mem _ _
    rcases Finset.mem_insert.mp hmem with hσT' | hmem
    · exact hσ'z hσT'
    obtain ⟨J, hJ, hJσ1⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
    have hJc := (List.mem_filter.mp hJ).2
    simp only [decide_eq_true_eq] at hJc
    have hnb : hy.curve ⁻¹' W ∈ 𝓝[Icc 0 T] σ' :=
      (hy.continuous σ' (hσ'memR.1)).preimage_mem_nhdsWithin (hWo.mem_nhds hσ'W)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hnb
    obtain ⟨u, hσu, huJ, huT', hud⟩ := s21B_exists_time_right hσ'lt (hJσ1 ▸ hJc.1) hε
    have huT : u ∈ Icc (0 : ℝ) T := ⟨(ht₁0.trans (ht₁₂.trans ht₂σ')).trans hσu.le, huT'⟩
    have huW : hy.curve u ∈ W := hball ⟨Metric.mem_ball.mpr hud, huT⟩
    refine s21B_deleted_not_mem hy hf huT (fun hret => hret.2 ?_) huW
    exact mem_iUnion₂.mpr ⟨J, (List.mem_filter.mp hJ).1, hJσ1 ▸ hσu, huJ⟩
  -- a visit lies in `[σ, σ']`, so `σ < σ'`
  obtain ⟨v₀, hv₀⟩ := hVne
  have hv₀orig : O.curve v₀ ∈ supp := (hVret v₀ hv₀).2 ▸ hv₀.2
  have hv₀σ : v₀ ∈ Icc σ σ' := ⟨hσt₁.trans (ht₁v v₀ hv₀), (ht₂v v₀ hv₀).trans ht₂σ'⟩
  have hσσ' : σ < σ' := by
    rcases hv₀σ.1.eq_or_lt with heq | hlt
    · exact absurd (heq ▸ hsW hv₀orig) hσW
    · exact hlt.trans_le hv₀σ.2
  obtain ⟨α, β, hσα, hαβ, hβσ', hbr, γ, a, e, hγ, hγc, hγW, hγa, hγe, hlen⟩ :=
    horig σ σ' hσ0 hσσ' hσ'T hσW hσ'W ⟨v₀, hv₀σ, hv₀orig⟩
  have hVσ : ∀ v ∈ V, v ∈ Icc σ σ' ∧ O.curve v ∈ supp := fun v hv =>
    ⟨⟨hσt₁.trans (ht₁v v hv), (ht₂v v hv).trans ht₂σ'⟩, (hVret v hv).2 ▸ hv.2⟩
  have hαt₁ : α ≤ t₁ := le_csInf ⟨v₀, hv₀⟩ fun v hv => (hbr v (hVσ v hv).1 (hVσ v hv).2).1
  have ht₂β : t₂ ≤ β := csSup_le ⟨v₀, hv₀⟩ fun v hv => (hbr v (hVσ v hv).1 (hVσ v hv).2).2
  have hαR : α ∈ R := hleft ⟨hσα, hαt₁⟩
  have hβR : β ∈ R := hright ⟨ht₂β, hβσ'⟩
  have hbrH : ∀ t ∈ Icc (0 : ℝ) T, hy.curve t ∈ supp → t ∈ Icc α β :=
    fun t ht hts => hbr t (hVσ t ⟨ht, hts⟩).1 (hVσ t ⟨ht, hts⟩).2
  have hα0 : 0 ≤ α := hσ0.trans hσα
  have hβT : β ≤ T := hβσ'.trans hσ'T
  have hstrict := s21B_strict_of_closed_bracket hy.curve hy.continuous hso
    (fun h => h0 (hsW h)) (fun h => hT (hsW h)) hα0 hβT hbrH
  obtain ⟨γ', hc', hcont', h0', h1', hmaps', hlen'⟩ :=
    s21B_reparam_interval E hval γ hγ hαβ hγW
  refine ⟨α, β, hα0, hαβ, hβT, hstrict, γ', hcont', hc', ?_, ?_, hmaps', hlen' ▸ hlen⟩
  · rw [h0', hγa, hy.original_eq hαR]
  · rw [h1', hγe, hy.original_eq hβR]

end PositiveQMetric

#print axioms PositiveQMetric.s21B_exists_time_left
#print axioms PositiveQMetric.s21B_exists_time_right
#print axioms PositiveQMetric.s21B_deleted_not_mem
#print axioms PositiveQMetric.s21B_freshContactsInput_of_original
