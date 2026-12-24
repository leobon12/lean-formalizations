import StrongConfluence.SpnStep

/-!
# The visit spans, part 4: iterated span bounds

* `span_bound`, `span_bound_ennreal`: the span bound for an increasing sequence of closed sets `K j` with open
  sets `K j ⊆ O j ⊆ K (j+1)` between them (cubes: `SpnCube.lean`; the exterior version is the same
  statement for other sets);
* `span_count`: the count of successful shells, the form with additive excess: a decreasing chain of shells, some of them successful;
* `reference_bound`: the bound for the last visit iterated, for the last visit times.
-/

set_option autoImplicit false
open Set Filter Topology PositiveQMetric
open scoped ENNReal

namespace StrongConfluence.Spn

variable {X : Type*} [TopologicalSpace X] {D : ExtMetric X} {E : X → X → ℝ≥0∞} {P : ℝ → X}
  {L A C e κ : ℝ}

/-- **The span bound.** The span of `K 0` is bounded independently of the total length `L`.
Here `θ = factor (C κ A)`, `1 - θ = 1 / (1 + C κ A)`. -/
theorem span_bound (hP : SpanCurve D E P L A C e) (hA : 0 ≤ A) (hC : 0 ≤ C) (he : 0 ≤ e)
    (hκ : 0 ≤ κ) {K O : ℕ → Set X} {y : ℕ → ℝ} (hy : ∀ j, 0 ≤ y j)
    (hJ : ∀ j, Joined D E (K j) (O j) κ (y j)) (hK : ∀ j, IsClosed (K j)) (hO : ∀ j, IsOpen (O j))
    (hKO : ∀ j, K j ⊆ O j) (hOK : ∀ j, O j ⊆ K (j + 1)) (h0 : ∀ j, P 0 ∉ O j)
    (hL : ∀ j, P L ∉ O j) (hsum : Summable fun j => factor (C * κ * A) ^ j * y j) :
    S15.visitSpan P L (K 0) ≤
      C * (1 - factor (C * κ * A)) * ∑' j, factor (C * κ * A) ^ j * y j + e := by
  have h := span_series (T := fun j => S15.visitSpan P L (K j)) (c := fun j => C * y j)
    (κ := C * κ * A) (B := L) (e := e) (mul_nonneg (mul_nonneg hC hκ) hA)
    (fun j => S15.visitSpan_le P hP.nonneg _) (fun j => mul_nonneg hC (hy j))
    ((hsum.mul_left C).congr fun j => by ring)
    (fun j => span_step hP (hJ j) hA hC he hκ (hy j) (hK j) (hO j) (hK (j + 1)) (hKO j) (hOK j)
      (h0 j) (hL j))
  refine h.trans (le_of_eq ?_)
  rw [show (fun j => factor (C * κ * A) ^ j * (C * y j)) =
    fun j => C * (factor (C * κ * A) ^ j * y j) from funext fun j => by ring, tsum_mul_left]
  ring

/-- The span bound in `[0, ∞]`, without a summability hypothesis. -/
theorem span_bound_ennreal (hP : SpanCurve D E P L A C e) (hA : 0 ≤ A) (hC : 0 ≤ C) (he : 0 ≤ e)
    (hκ : 0 ≤ κ) {K O : ℕ → Set X} {y : ℕ → ℝ} (hy : ∀ j, 0 ≤ y j)
    (hJ : ∀ j, Joined D E (K j) (O j) κ (y j)) (hK : ∀ j, IsClosed (K j)) (hO : ∀ j, IsOpen (O j))
    (hKO : ∀ j, K j ⊆ O j) (hOK : ∀ j, O j ⊆ K (j + 1)) (h0 : ∀ j, P 0 ∉ O j)
    (hL : ∀ j, P L ∉ O j) :
    ENNReal.ofReal (S15.visitSpan P L (K 0)) ≤ ENNReal.ofReal (C * (1 - factor (C * κ * A))) *
      ∑' j, ENNReal.ofReal (factor (C * κ * A)) ^ j * ENNReal.ofReal (y j) + ENNReal.ofReal e := by
  have h := span_series_ennreal (T := fun j => S15.visitSpan P L (K j)) (c := fun j => C * y j)
    (κ := C * κ * A) (B := L) (e := e) (mul_nonneg (mul_nonneg hC hκ) hA)
    (fun j => S15.visitSpan_le P hP.nonneg _) (fun j => mul_nonneg hC (hy j))
    (fun j => span_step hP (hJ j) hA hC he hκ (hy j) (hK j) (hO j) (hK (j + 1)) (hKO j) (hOK j)
      (h0 j) (hL j))
  refine h.trans (le_of_eq ?_)
  have hterm : ∀ j, ENNReal.ofReal (factor (C * κ * A)) ^ j * ENNReal.ofReal (C * y j) =
      ENNReal.ofReal C * (ENNReal.ofReal (factor (C * κ * A)) ^ j * ENNReal.ofReal (y j)) :=
    fun j => by rw [ENNReal.ofReal_mul hC]; ring
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul hC]
  ring

/-- **The span of one shell, the count of successful shells, the form with additive excess.** A decreasing chain `F 0 ⊇ O 0 ⊇ K 0 ⊇ F 1 ⊇ ...`; for the indices with
`good j` any two arms of the shell `(K j, O j)` are joined at cost `≤ κ (ℓ₁ + ℓ₂)`.  Then
`span (F n) - e ≤ θ ^ #{good j, j < n} · (span (F 0) - e)⁺`, `θ = factor (C κ A)`.  With `e = 0` this
is the count of successful shells; nothing is assumed about the shells which are not good. -/
theorem span_count (hP : SpanCurve D E P L A C e) (hA : 0 ≤ A) (hC : 0 ≤ C) (he : 0 ≤ e)
    (hκ : 0 ≤ κ) {F K O : ℕ → Set X} (good : ℕ → Bool)
    (hJ : ∀ j, good j → Joined D E (K j) (O j) κ 0) (hF : ∀ j, IsClosed (F j))
    (hK : ∀ j, IsClosed (K j)) (hO : ∀ j, IsOpen (O j)) (hKO : ∀ j, K j ⊆ O j)
    (hOF : ∀ j, O j ⊆ F j) (hFK : ∀ j, F (j + 1) ⊆ K j) (h0 : ∀ j, good j → P 0 ∉ O j)
    (hL : ∀ j, good j → P L ∉ O j) (n : ℕ) :
    S15.visitSpan P L (F n) - e ≤
      factor (C * κ * A) ^ ((Finset.range n).filter (fun j => good j)).card *
        max (S15.visitSpan P L (F 0) - e) 0 := by
  have hκ' : 0 ≤ C * κ * A := mul_nonneg (mul_nonneg hC hκ) hA
  have hθ := factor_nonneg hκ'
  refine (le_max_left _ 0).trans (S15.span_le_pow_successes hθ
    (fun j => max (S15.visitSpan P L (F j) - e) 0) good le_rfl (fun j => ?_) n)
  have hm0 : 0 ≤ max (S15.visitSpan P L (F j) - e) 0 := le_max_right _ _
  by_cases hg : good j
  · rw [ite_eq_left hg]
    refine max_le ?_ (mul_nonneg hθ hm0)
    have h1 := span_step hP (hJ j hg) hA hC he hκ le_rfl (hK j) (hO j) (hF j) (hKO j) (hOF j)
      (h0 j hg) (hL j hg)
    rw [mul_zero, zero_add] at h1
    have h2 := sub_le_factor_mul hκ' h1
    have h3 := S15.visitSpan_mono P L (hFK j)
    have h4 := mul_le_mul_of_nonneg_left (le_max_left (S15.visitSpan P L (F j) - e) 0) hθ
    linarith
  · rw [ite_eq_right hg, one_mul]
    exact max_le_max (sub_le_sub_right
      (S15.visitSpan_mono P L ((hFK j).trans ((hKO j).trans (hOF j)))) _) le_rfl

/-- The last visit time of a set (zero if it is not visited). -/
noncomputable def lastVisit (P : ℝ → X) (L : ℝ) (K : Set X) : ℝ := sSup (S15.visitTimes P L K)

omit [TopologicalSpace X] in
lemma le_lastVisit {K : Set X} {t : ℝ} (ht : t ∈ S15.visitTimes P L K) : t ≤ lastVisit P L K :=
  le_csSup (S15.visitTimes_bddAbove P L K) ht

lemma lastVisit_mem (hP : SpanCurve D E P L A C e) {K : Set X} (hK : IsClosed K)
    (hx : P 0 ∈ K) : lastVisit P L K ∈ S15.visitTimes P L K :=
  (isCompact_Icc.of_isClosed_subset (hP.cont.preimage_isClosed_of_isClosed isClosed_Icc hK)
    inter_subset_left).sSup_mem ⟨0, ⟨le_rfl, hP.nonneg⟩, hx⟩

/-- **The bound for the last visit times** `T, T'` of `K ⊆ O ⊆ F`:
`T ≤ C κ A (T' - T) + C (1 + κ) L_* + C y + e`. (With `C = Λ`, `A = 1/λ`, `κ = 1` this is the bound for the last visit.) -/
theorem reference_step_lastVisit {y : ℝ} {K O F : Set X} (hP : SpanCurve D E P L A C e)
    (hJ : Joined D E K O κ y) (hA : 0 ≤ A) (hC : 0 ≤ C) (he : 0 ≤ e) (hκ : 0 ≤ κ) (hy : 0 ≤ y)
    (hK : IsClosed K) (hO : IsOpen O) (hF : IsClosed F) (hKO : K ⊆ O) (hOF : O ⊆ F)
    (htri : ∀ x z z', E x z' ≤ E x z + E z z') {R : ℝ → X} {ℓ Lstar : ℝ}
    (hR : D.IsCurve R 0 ℓ) (hRc : ContinuousOn R (Icc 0 ℓ)) (hLs : 0 ≤ Lstar)
    (hRlen : D.len R 0 ℓ ≤ ENNReal.ofReal Lstar)
    (hRE : ∀ u ∈ Icc 0 ℓ, E (R 0) (R u) ≤ ENNReal.ofReal Lstar) (hR0 : R 0 = P 0)
    (hx : P 0 ∈ K) (hRℓ : R ℓ ∉ O) (hL : P L ∉ O) :
    lastVisit P L K ≤ C * κ * A * (lastVisit P L F - lastVisit P L K) +
      (C * y + (C * (1 + κ) * Lstar + e)) := by
  have ht := lastVisit_mem hP hK hx
  have hT := lastVisit_mem hP hF (hOF (hKO hx))
  set t := lastVisit P L K
  -- the first time after `t` outside `O`
  obtain ⟨b, hb, htb, hbf, hin⟩ := exists_first_hit ht.1.2 (hP.contOn ht.1.1 le_rfl)
    hO.isClosed_compl (not_not.2 (hKO ht.2)) hL
  rw [frontier_compl, hO.frontier_eq] at hbf
  have hbT : b ≤ lastVisit P L F := by
    refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
    have hlt : max r t < b := max_lt hr htb
    exact (le_max_left r t).trans (le_lastVisit ⟨⟨ht.1.1.trans (le_max_right _ _),
      hlt.le.trans hb.2⟩, hOF (not_not.1 (hin _ ⟨le_max_right _ _, hlt⟩))⟩)
  have h := reference_step hP hJ hA hC he hκ hy hK hO hKO htri hR hRc hLs hRlen hRE hR0 hx hRℓ
    ht.1.1 htb.le hb.2 ht.2 hbf.2
  have h1 := mul_le_mul_of_nonneg_left hbT (mul_nonneg (mul_nonneg hC hκ) hA)
  calc t ≤ C * (Lstar + κ * (Lstar + A * (b - t)) + y) + e := h
    _ = C * κ * A * b - C * κ * A * t + (C * y + (C * (1 + κ) * Lstar + e)) := by ring
    _ ≤ C * κ * A * lastVisit P L F - C * κ * A * t + (C * y + (C * (1 + κ) * Lstar + e)) := by
      linarith
    _ = _ := by ring

/-- **The bound for the last visit iterated**: the last visit time of `K 0` is at most a constant times `L_*` plus the series
of the span bound plus the excess. -/
theorem reference_bound (hP : SpanCurve D E P L A C e) (hA : 0 ≤ A) (hC : 0 ≤ C) (he : 0 ≤ e)
    (hκ : 0 ≤ κ) {K O : ℕ → Set X} {y : ℕ → ℝ} (hy : ∀ j, 0 ≤ y j)
    (hJ : ∀ j, Joined D E (K j) (O j) κ (y j)) (hK : ∀ j, IsClosed (K j)) (hO : ∀ j, IsOpen (O j))
    (hKO : ∀ j, K j ⊆ O j) (hOK : ∀ j, O j ⊆ K (j + 1))
    (htri : ∀ x z z', E x z' ≤ E x z + E z z') {R : ℝ → X} {ℓ Lstar : ℝ}
    (hR : D.IsCurve R 0 ℓ) (hRc : ContinuousOn R (Icc 0 ℓ)) (hLs : 0 ≤ Lstar)
    (hRlen : D.len R 0 ℓ ≤ ENNReal.ofReal Lstar)
    (hRE : ∀ u ∈ Icc 0 ℓ, E (R 0) (R u) ≤ ENNReal.ofReal Lstar) (hR0 : R 0 = P 0)
    (hx : P 0 ∈ K 0) (hRℓ : ∀ j, R ℓ ∉ O j) (hL : ∀ j, P L ∉ O j)
    (hsum : Summable fun j => factor (C * κ * A) ^ j * y j) :
    lastVisit P L (K 0) ≤ C * (1 - factor (C * κ * A)) * ∑' j, factor (C * κ * A) ^ j * y j +
      (C * (1 + κ) * Lstar + e) := by
  have hxj : ∀ j, P 0 ∈ K j := fun j => by
    induction j with
    | zero => exact hx
    | succ j ih => exact hOK j (hKO j ih)
  have h := span_series (T := fun j => lastVisit P L (K j)) (c := fun j => C * y j)
    (κ := C * κ * A) (B := L) (e := C * (1 + κ) * Lstar + e) (mul_nonneg (mul_nonneg hC hκ) hA)
    (fun j => (lastVisit_mem hP (hK j) (hxj j)).1.2) (fun j => mul_nonneg hC (hy j))
    ((hsum.mul_left C).congr fun j => by ring)
    (fun j => reference_step_lastVisit hP (hJ j) hA hC he hκ (hy j) (hK j) (hO j) (hK (j + 1))
      (hKO j) (hOK j) htri hR hRc hLs hRlen hRE hR0 (hxj j) (hRℓ j) (hL j))
  refine h.trans (le_of_eq ?_)
  rw [show (fun j => factor (C * κ * A) ^ j * (C * y j)) =
    fun j => C * (factor (C * κ * A) ^ j * y j) from funext fun j => by ring, tsum_mul_left]
  ring

end StrongConfluence.Spn
