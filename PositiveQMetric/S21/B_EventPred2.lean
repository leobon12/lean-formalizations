import PositiveQMetric.S21.B_EventPred
import PositiveQMetric.S21.B_11Chunk

/-!
# SV-21.13 lower side with SV-21.11 in its original-path form

`s21B_outputPred_of_subset` consumes SV-21.11 as the named hybrid input `S21_11FreshContactsInput`.
Here that input is discharged for every fresh hybrid of every minimizing original path by
`s21B_freshContactsInput_of_original` (B_11Chunk) from SV-21.11 in its **original-path** form — the
conclusion of the forward prover's `s21_fresh_inactive_curve`, required for every inactive label of
every output and every pair of original times off the label's region (`horig`). The extra geometric
facts used are the paper's: working regions are open, profiles are continuous (open positive
supports inside the regions), and the endpoint sets avoid every working region ("Also avoid the
entire endpoint buffers").

* `s21B_endpoint_not_mem`: a fresh hybrid's endpoints are outside a working region that the
  original endpoints avoid;
* `s21B_outputPred_of_subset_orig`: the lower-count side with SV-21.11 in original-path form.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal

namespace PositiveQMetric

open S19

variable {X : Type*}

/-- The endpoints of a hybrid fresh at `W` lie outside `W` when the original ones do. -/
theorem s21B_endpoint_not_mem [TopologicalSpace X] {D E : ExtMetric X} {O : OriginalPath D}
    (hy : HybridCurve O E) {W : Set X} (hf : hy.Fresh W) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) O.duration) (hO : O.curve t ∉ W) : hy.curve t ∉ W := by
  by_cases hret : t ∈ retainedTimes 0 O.duration hy.original_deleted
  · rw [hy.original_eq hret]; exact hO
  · exact s21B_deleted_not_mem hy hf ht hret

/-- **Rescaling SV-21.11's original-path statement from `[0,1]` to `[0,T]`.** The forward prover's
`s21_fresh_inactive_curve` is stated for the original path rescaled to `[0,1]`,
`u ↦ P (T u)`; this gives the same statement for `P` on `[0,T]` (the hypothesis `horig` of
`s21B_freshContactsInput_of_original` and `s21B_outputPred_of_subset_orig`). -/
theorem s21B_horig_of_unit [TopologicalSpace X] (E : ExtMetric X) (P : ℝ → X) {T : ℝ} (hT : 0 < T) (W : Set X)
    (f : X → ℝ) {ε : ℝ}
    (hunit : ∀ σ σ' : ℝ, 0 ≤ σ → σ < σ' → σ' ≤ 1 → P (T * σ) ∉ W → P (T * σ') ∉ W →
      (∃ u ∈ Icc σ σ', 0 < f (P (T * u))) →
      ∃ α β : ℝ, σ ≤ α ∧ α < β ∧ β ≤ σ' ∧
        (∀ u ∈ Icc σ σ', 0 < f (P (T * u)) → u ∈ Icc α β) ∧
        ∃ (γ : ℝ → X) (a e : ℝ), E.IsCurve γ a e ∧ ContinuousOn γ (Icc a e) ∧
          MapsTo γ (Icc a e) W ∧ γ a = P (T * α) ∧ γ e = P (T * β) ∧
          E.len γ a e < ENNReal.ofReal ε) :
    ∀ σ σ' : ℝ, 0 ≤ σ → σ < σ' → σ' ≤ T → P σ ∉ W → P σ' ∉ W →
      (∃ t ∈ Icc σ σ', 0 < f (P t)) →
      ∃ α β : ℝ, σ ≤ α ∧ α < β ∧ β ≤ σ' ∧
        (∀ t ∈ Icc σ σ', 0 < f (P t) → t ∈ Icc α β) ∧
        ∃ (γ : ℝ → X) (a e : ℝ), E.IsCurve γ a e ∧ ContinuousOn γ (Icc a e) ∧
          MapsTo γ (Icc a e) W ∧ γ a = P α ∧ γ e = P β ∧ E.len γ a e < ENNReal.ofReal ε := by
  intro σ σ' hσ hσσ' hσ'T hσW hσ'W hvis
  have hTne : T ≠ 0 := hT.ne'
  have hres : ∀ t, T * (t / T) = t := fun t => by field_simp
  obtain ⟨α, β, hσα, hαβ, hβσ', hbr, γ, a, e, hγ, hγc, hγW, hγa, hγe, hlen⟩ :=
    hunit (σ / T) (σ' / T) (div_nonneg hσ hT.le) (div_lt_div_of_pos_right hσσ' hT)
      ((div_le_one hT).mpr hσ'T) (by rw [hres]; exact hσW) (by rw [hres]; exact hσ'W) (by
        obtain ⟨t, ht, hft⟩ := hvis
        exact ⟨t / T, ⟨div_le_div_of_nonneg_right ht.1 hT.le,
          div_le_div_of_nonneg_right ht.2 hT.le⟩, by rw [hres]; exact hft⟩)
  refine ⟨T * α, T * β, ?_, mul_lt_mul_of_pos_left hαβ hT, ?_, ?_, γ, a, e, hγ, hγc, hγW,
    hγa, hγe, hlen⟩
  · have := mul_le_mul_of_nonneg_left hσα hT.le; rwa [hres] at this
  · have := mul_le_mul_of_nonneg_left hβσ' hT.le; rwa [hres] at this
  · intro t ht hft
    have hu := hbr (t / T) ⟨div_le_div_of_nonneg_right ht.1 hT.le,
      div_le_div_of_nonneg_right ht.2 hT.le⟩ (by rw [hres]; exact hft)
    refine ⟨?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left hu.1 hT.le; rwa [hres] at this
    · have := mul_le_mul_of_nonneg_left hu.2 hT.le; rwa [hres] at this

variable [MetricSpace X]

/-- **SV-21.13, lower-count side, with SV-21.11 in its original-path form.** -/
theorem s21B_outputPred_of_subset_orig (D E : ExtMetric X) (hval : Continuous D.val)
    (hvalE : Continuous E.val) {C : ℝ}
    (hC : 0 < C) (hCE : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    {ι : Type*} [DecidableEq ι] {ξ : ℝ} (hξ : 0 ≤ ξ) (f : ι → X → ℝ) (hf : ∀ i x, 0 ≤ f i x)
    (hfc : ∀ i, Continuous (f i))
    (hw : ∀ J, Continuous (s21DiscountWeight ξ f J ∘ D.val))
    (DJ : Finset ι → LSCMetric X)
    (hDJ : ∀ J, (DJ J).toExtMetric =
      D.weighted (s21DiscountWeight ξ f J) (hw J) (fun _ => Real.exp_pos _))
    {K K₁ K₂ : Set X} (hK : IsCompact K) (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂)
    (hK₁K : K₁ ⊆ K) (hK₂K : K₂ ⊆ K) (hfin : s21DiscountedDist D ξ f K K₁ K₂ ∅ < ⊤)
    (I : Finset ι) {k : ℕ} (hIk : I.card ≤ k) (hk : 1 ≤ k)
    {g q S δ c qR Hr ε₀ c₁ b : ℝ}
    (hc : 0 < c) (hcC : c < C) (hqR : qR < 1) (hHr : 0 ≤ Hr) (hε₀0 : 0 ≤ ε₀) (hg : 0 < g)
    (hA : C * g ≤ 1 + (1 - qR) * Hr) (hε₀ : ε₀ < C * g / 16) (hq : 0 < q) (hS : 0 < S)
    (herror : δ / q ≤ C * g / 4)
    (hgainI : (s21DiscountedDist D ξ f K K₁ K₂ I).toReal ≤
      (s21SetDist D K K₁ K₂).toReal - g * k * q * S)
    (hposZ : ∀ Z ⊆ I, 0 < (s21DiscountedDist D ξ f K K₁ K₂ Z).toReal)
    (R : ι → Set X) (hRo : ∀ j, IsOpen (R j)) (hsuppR : ∀ j, s21BSupp f j ⊆ R j)
    (hK₁R : ∀ j ∈ I, Disjoint K₁ (R j)) (hK₂R : ∀ j ∈ I, Disjoint K₂ (R j))
    (s : ι → ℝ) (hs : ∀ j ∈ I, 0 < s j) (hs2 : ∀ j ∈ I, s j ≤ 2 * q * S)
    (hRdisj : (↑I : Set ι).PairwiseDisjoint R) (hRK : ∀ j ∈ I, R j ⊆ K)
    (hSV19 : ∀ Z ⊆ I, ∀ O : OriginalPath
        (D.weighted (s21DiscountWeight ξ f Z) (hw Z) (fun _ => Real.exp_pos _)),
      (∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ K) → O.curve 0 ∈ K₁ →
      O.curve O.duration ∈ K₂ →
      ∀ j ∈ Z, S21BRestorationAvail O E c qR Hr (s j) (R j) (s21BSupp f j))
    (horig : ∀ Z ⊆ I, ∀ O : OriginalPath
        (D.weighted (s21DiscountWeight ξ f Z) (hw Z) (fun _ => Real.exp_pos _)),
      (∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ K) → O.curve 0 ∈ K₁ →
      O.curve O.duration ∈ K₂ →
      ∀ j ∈ Z \ s21BActiveSet E ξ c₁ b f R Z O.curve O.duration,
      ∀ σ σ', 0 ≤ σ → σ < σ' → σ' ≤ O.duration → O.curve σ ∉ R j → O.curve σ' ∉ R j →
        (∃ t ∈ Icc σ σ', O.curve t ∈ s21BSupp f j) →
        ∃ α β : ℝ, σ ≤ α ∧ α < β ∧ β ≤ σ' ∧
          (∀ t ∈ Icc σ σ', O.curve t ∈ s21BSupp f j → t ∈ Icc α β) ∧
          ∃ (γ : ℝ → X) (a e : ℝ), E.IsCurve γ a e ∧ ContinuousOn γ (Icc a e) ∧
            MapsTo γ (Icc a e) (R j) ∧ γ a = O.curve α ∧ γ e = O.curve β ∧
            E.len γ a e < ENNReal.ofReal (ε₀ * s j))
    (h1338 : ENNReal.ofReal (C * (s21SetDist D K K₁ K₂).toReal - δ * S) ≤
      s21SetDist E K K₁ K₂) :
    ∃ Z ⊆ I, C * g / (4 * (1 + (1 - qR) * Hr)) * k ≤ Z.card ∧
      S21BOutputPred (D.weighted (s21DiscountWeight ξ f Z) (hw Z) (fun _ => Real.exp_pos _))
        E D K K₁ K₂ ξ C c₁ b g q S δ (C * g / (4 * (1 + (1 - qR) * Hr))) c qR Hr f R s Z := by
  refine s21B_outputPred_of_subset D E hval hC hCE hξ f hf hw DJ hDJ hK hK₁ hK₂ hK₁K hK₂K hfin I
    hIk hk hc hcC hqR hHr hε₀0 hg hA hε₀ hq hS herror hgainI hposZ R s hs hs2 hRdisj hRK hSV19
    ?_ h1338
  intro Z hZ O hOK hO0 hOT j hj hy hfr
  have hjI : j ∈ I := hZ (Finset.mem_sdiff.mp hj).1
  have hsopen : IsOpen (s21BSupp f j) := isOpen_lt continuous_const (hfc j)
  have h0 : hy.curve 0 ∉ R j := s21B_endpoint_not_mem hy hfr ⟨le_rfl, O.duration_nonneg⟩
    fun h => Set.disjoint_left.mp (hK₁R j hjI) hO0 h
  have hT : hy.curve O.duration ∉ R j :=
    s21B_endpoint_not_mem hy hfr ⟨O.duration_nonneg, le_rfl⟩
      fun h => Set.disjoint_left.mp (hK₂R j hjI) hOT h
  exact s21B_freshContactsInput_of_original hy hvalE (hRo j) hsopen (hsuppR j) hfr h0 hT
    (horig Z hZ O hOK hO0 hOT j hj)

end PositiveQMetric

#print axioms PositiveQMetric.s21B_endpoint_not_mem
#print axioms PositiveQMetric.s21B_outputPred_of_subset_orig
#print axioms PositiveQMetric.s21B_horig_of_unit
