import StrongConfluence.SpnArm
import StrongConfluence.SpnRec

/-!
# The visit spans, part 3: the shell step

One theorem, `span_step`, serves for the span bound, its exterior version and paths of additive excess;
`reference_step` is the bound for the last visit.  The curve is described by `SpanCurve`, which covers

* a `C`-quasigeodesic of `D` parametrized by `D`-length: `A = 1`, `e = 0`;
* a geodesic of `wD`, `λ ≤ w ≤ Λ`, parametrized by `wD`-length: `A = 1/λ`, `C = Λ`, `e = 0`;
* a path of `wD`-excess at most `e`, parametrized by `wD`-length: `A = 1/λ`, `C = Λ`, this `e`.
-/

set_option autoImplicit false
open Set Filter Topology PositiveQMetric
open scoped ENNReal

namespace StrongConfluence.Spn

variable {X : Type*} [TopologicalSpace X]

/-- A curve on `[0, L]` in its own clock.  `speed`: a time interval of length `τ` has `D`-length at
most `A τ`.  `quasi`: the elapsed time is at most `C` times the distance `E` of the ends, plus the
excess `e`. `E` is any function of two points (the distance `D`, `D_U`, ...). -/
structure SpanCurve (D : ExtMetric X) (E : X → X → ℝ≥0∞) (P : ℝ → X) (L A C e : ℝ) : Prop where
  curve : D.IsCurve P 0 L
  cont : ContinuousOn P (Icc 0 L)
  speed : ∀ u v, 0 ≤ u → u ≤ v → v ≤ L → D.len P u v ≤ ENNReal.ofReal (A * (v - u))
  quasi : ∀ u v, 0 ≤ u → u ≤ v → v ≤ L →
    ENNReal.ofReal (v - u) ≤ ENNReal.ofReal C * E (P u) (P v) + ENNReal.ofReal e

variable {D : ExtMetric X} {E : X → X → ℝ≥0∞} {K O F : Set X} {P : ℝ → X}
  {L A C e κ y : ℝ}

lemma SpanCurve.nonneg (h : SpanCurve D E P L A C e) : 0 ≤ L := h.curve.1

lemma SpanCurve.isCurve (h : SpanCurve D E P L A C e) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ L) : D.IsCurve P a b :=
  ⟨hab, h.curve.2.mono (Icc_subset_Icc ha hb)⟩

lemma SpanCurve.contOn (h : SpanCurve D E P L A C e) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ L) :
    ContinuousOn P (Icc a b) := h.cont.mono (Icc_subset_Icc ha hb)

lemma SpanCurve.len_lt (h : SpanCurve D E P L A C e) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ L) : D.len P a b < ∞ := (h.speed a b ha hab hb).trans_lt ENNReal.ofReal_lt_top

/-- `τ ≤ C z + e` when `τ ≤ C E + e` holds for some `E` as close to `z` as we want. -/
lemma le_of_approx {τ C e z : ℝ} (hC : 0 ≤ C) (hz : 0 ≤ z) (he : 0 ≤ e)
    (h : ∀ ε > 0, ∃ q : ℝ≥0∞, q < ENNReal.ofReal (z + ε) ∧
      ENNReal.ofReal τ ≤ ENNReal.ofReal C * q + ENNReal.ofReal e) : τ ≤ C * z + e := by
  have h1 : ∀ ε > 0, τ ≤ C * (z + ε) + e := by
    intro ε hε
    obtain ⟨q, hq, hτ⟩ := h ε hε
    have : ENNReal.ofReal τ ≤ ENNReal.ofReal (C * (z + ε) + e) := by
      rw [ENNReal.ofReal_add (mul_nonneg hC (by linarith)) he, ENNReal.ofReal_mul hC]
      exact hτ.trans (add_le_add (mul_le_mul' le_rfl hq.le) le_rfl)
    exact (ENNReal.ofReal_le_ofReal_iff
      (add_nonneg (mul_nonneg hC (by linarith)) he)).1 this
  have hlim : Tendsto (fun ε : ℝ => C * (z + ε) + e) (𝓝[>] 0) (𝓝 (C * (z + 0) + e)) :=
    Tendsto.mono_left (Continuous.tendsto (by fun_prop) 0) nhdsWithin_le_nhds
  rw [add_zero] at hlim
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε hε => h1 ε hε)

/-- Two joined arms give two points at distance almost `κ (ℓ₁ + ℓ₂) + y`. -/
lemma Joined.exists_lt (h : Joined D E K O κ y) (hκ : 0 ≤ κ) (hy : 0 ≤ y) {Q : ℝ → X}
    {a b c d ℓ₁ ℓ₂ : ℝ} (hP : IsArm D K O P a b) (hQ : IsArm D K O Q c d) (h1 : 0 ≤ ℓ₁)
    (h2 : 0 ≤ ℓ₂) (hℓ₁ : D.len P a b ≤ ENNReal.ofReal ℓ₁) (hℓ₂ : D.len Q c d ≤ ENNReal.ofReal ℓ₂)
    {ε : ℝ} (hε : 0 < ε) : ∃ u ∈ Icc a b, ∃ v ∈ Icc c d,
      E (P u) (Q v) < ENNReal.ofReal (κ * (ℓ₁ + ℓ₂) + y + ε) := by
  have hle : ⨅ u ∈ Icc a b, ⨅ v ∈ Icc c d, E (P u) (Q v) ≤
      ENNReal.ofReal (κ * (ℓ₁ + ℓ₂) + y) := by
    refine (h P a b Q c d hP hQ).trans ?_
    rw [ENNReal.ofReal_add (mul_nonneg hκ (add_nonneg h1 h2)) hy, ENNReal.ofReal_mul hκ,
      ENNReal.ofReal_add h1 h2]
    exact add_le_add (mul_le_mul' le_rfl (add_le_add hℓ₁ hℓ₂)) le_rfl
  have h0 : 0 ≤ κ * (ℓ₁ + ℓ₂) + y := add_nonneg (mul_nonneg hκ (add_nonneg h1 h2)) hy
  have hlt := hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2
    (show κ * (ℓ₁ + ℓ₂) + y < κ * (ℓ₁ + ℓ₂) + y + ε by linarith))
  simp only [iInf_lt_iff, exists_prop] at hlt
  exact hlt

/-- **The two-arm estimate**, for times: `[a, s']` and `[t', b]` are arms of the curve, `s' ≤ t'`. -/
theorem arm_bound (hP : SpanCurve D E P L A C e) (hJ : Joined D E K O κ y) (hA : 0 ≤ A)
    (hC : 0 ≤ C) (he : 0 ≤ e) (hκ : 0 ≤ κ) (hy : 0 ≤ y) {a s' t' b : ℝ} (ha : 0 ≤ a)
    (hst : s' ≤ t') (hb : b ≤ L) (h1 : IsArm D K O P a s') (h2 : IsArm D K O P t' b) :
    t' - s' ≤ C * (κ * (A * (s' - a) + A * (b - t')) + y) + e := by
  have ha1 := h1.1
  have hb1 := h2.1
  have l1 : 0 ≤ A * (s' - a) := mul_nonneg hA (by linarith)
  have l2 : 0 ≤ A * (b - t') := mul_nonneg hA (by linarith)
  refine le_of_approx hC (add_nonneg (mul_nonneg hκ (add_nonneg l1 l2)) hy) he fun ε hε => ?_
  obtain ⟨u, hu, v, hv, hE⟩ := hJ.exists_lt hκ hy h1 h2 l1 l2
    (hP.speed a s' ha h1.1.le (by linarith)) (hP.speed t' b (by linarith) h2.1.le hb) hε
  refine ⟨_, hE, le_trans (ENNReal.ofReal_le_ofReal ?_) (hP.quasi u v (ha.trans hu.1)
    (hu.2.trans (hst.trans hv.1)) (hv.2.trans hb))⟩
  linarith [hu.2, hv.1]

/-- **The visit spans, part (b), (c): the shell step.**  `K ⊆ O ⊆ F`, `K` and `F` closed, `O` open; both ends of the
curve are outside `O`; any two arms of the shell `(K, O)` are joined at cost `≤ κ (ℓ₁+ℓ₂) + y`.
Then `span K ≤ C κ A (span F - span K) + C y + e`. -/
theorem span_step (hP : SpanCurve D E P L A C e) (hJ : Joined D E K O κ y) (hA : 0 ≤ A)
    (hC : 0 ≤ C) (he : 0 ≤ e) (hκ : 0 ≤ κ) (hy : 0 ≤ y) (hK : IsClosed K) (hO : IsOpen O)
    (hF : IsClosed F) (hKO : K ⊆ O) (hOF : O ⊆ F) (h0 : P 0 ∉ O) (hL : P L ∉ O) :
    S15.visitSpan P L K ≤
      C * κ * A * (S15.visitSpan P L F - S15.visitSpan P L K) + (C * y + e) := by
  have hmono := S15.visitSpan_mono P L (hKO.trans hOF)
  have hcoef : 0 ≤ C * κ * A := mul_nonneg (mul_nonneg hC hκ) hA
  by_cases hvis : (S15.visitTimes P L K).Nonempty
  · obtain ⟨s, t, hs, ht, hst, hspan, -⟩ := S15.visitSpan_attained hP.cont hK hvis
    obtain ⟨a, b, -, -, -, hspanF, hallF⟩ := S15.visitSpan_attained hP.cont hF
      (hvis.mono fun r hr => ⟨hr.1, hOF (hKO hr.2)⟩)
    obtain ⟨a', s', ha', hs', h1⟩ := exists_arm_in hK hO hKO hs.1.1
      (hP.isCurve le_rfl hs.1.1 hs.1.2) (hP.contOn le_rfl hs.1.2)
      (hP.len_lt le_rfl hs.1.1 hs.1.2) h0 hs.2
    obtain ⟨t', b', ht', hb', h2⟩ := exists_arm_out hK hO hKO ht.1.2
      (hP.isCurve ht.1.1 ht.1.2 le_rfl) (hP.contOn ht.1.1 le_rfl)
      (hP.len_lt ht.1.1 ht.1.2 le_rfl) ht.2 hL
    have hb := arm_bound hP hJ hA hC he hκ hy ha' (by linarith) hb' h1 h2
    -- the arms lie in `F`
    have haa : a ≤ a' := by
      refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
      have hm := min_le_right r ((a' + s') / 2)
      have hlt : a' < min r ((a' + s') / 2) := lt_min hr (by linarith [h1.1])
      have := (hallF (min r ((a' + s') / 2)) ⟨⟨by linarith, by linarith [h1.1, hs.1.2]⟩,
        hOF (h1.2.2.2.2.2 _ ⟨hlt, by linarith [h1.1]⟩).1⟩).1
      exact this.trans (min_le_left _ _)
    have hbb : b' ≤ b := by
      refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
      have hm := le_max_right r ((t' + b') / 2)
      have hlt : max r ((t' + b') / 2) < b' := max_lt hr (by linarith [h2.1])
      have := (hallF (max r ((t' + b') / 2)) ⟨⟨by linarith [h2.1, ht.1.1], by linarith⟩,
        hOF (h2.2.2.2.2.2 _ ⟨by linarith [h2.1], hlt⟩).1⟩).2
      exact (le_max_left _ _).trans this
    rw [hspan, hspanF]
    have hle : A * (s' - a') + A * (b' - t') ≤ A * (b - a - (t - s)) := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) hA
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hκ) hC
    calc t - s ≤ t' - s' := by linarith
      _ ≤ C * (κ * (A * (s' - a') + A * (b' - t')) + y) + e := hb
      _ ≤ C * (κ * (A * (b - a - (t - s))) + y) + e := by linarith
      _ = _ := by ring
  · rw [S15.visitSpan, ite_eq_right hvis, sub_zero]
    exact add_nonneg (mul_nonneg hcoef (S15.visitSpan_nonneg P L F))
      (add_nonneg (mul_nonneg hC hy) he)

/-- **The visit spans, part (d), the bound for the last visit.**  `R` is a reference curve on `[0, ℓ]` of `D`-length `≤ L_*` from the starting
point `x = P 0` of the curve to the outside of `O`; `x ∈ K`.  If `P t ∈ K`, `P b ∉ O`, `t ≤ b`, then
`t ≤ C (L_* + κ (L_* + A (b - t)) + y) + e`.
With `t`, `b` last visit times this is the bound for the last visit; with `t`, `b` first exit times it is the variant
"we may use the first exit time instead". -/
theorem reference_step (hP : SpanCurve D E P L A C e) (hJ : Joined D E K O κ y) (hA : 0 ≤ A)
    (hC : 0 ≤ C) (he : 0 ≤ e) (hκ : 0 ≤ κ) (hy : 0 ≤ y) (hK : IsClosed K) (hO : IsOpen O)
    (hKO : K ⊆ O) (htri : ∀ x z z', E x z' ≤ E x z + E z z') {R : ℝ → X} {ℓ Lstar : ℝ}
    (hR : D.IsCurve R 0 ℓ) (hRc : ContinuousOn R (Icc 0 ℓ)) (hLs : 0 ≤ Lstar)
    (hRlen : D.len R 0 ℓ ≤ ENNReal.ofReal Lstar)
    (hRE : ∀ u ∈ Icc 0 ℓ, E (R 0) (R u) ≤ ENNReal.ofReal Lstar) (hR0 : R 0 = P 0)
    (hx : P 0 ∈ K) (hRℓ : R ℓ ∉ O) {t b : ℝ} (ht : 0 ≤ t) (htb : t ≤ b) (hb : b ≤ L)
    (htK : P t ∈ K) (hbO : P b ∉ O) :
    t ≤ C * (Lstar + κ * (Lstar + A * (b - t)) + y) + e := by
  obtain ⟨t', b', ht', hb', h2⟩ := exists_arm_out hK hO hKO htb (hP.isCurve ht htb hb)
    (hP.contOn ht hb) (hP.len_lt ht htb hb) htK hbO
  obtain ⟨c, d, hc, hd, h1⟩ := exists_arm_out hK hO hKO hR.1 hR hRc
    (hRlen.trans_lt ENNReal.ofReal_lt_top) (hR0 ▸ hx) hRℓ
  have l2 : 0 ≤ A * (b - t) := mul_nonneg hA (by linarith)
  have hlen2 : D.len P t' b' ≤ ENNReal.ofReal (A * (b - t)) :=
    (hP.speed t' b' (by linarith) h2.1.le (by linarith)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith) hA))
  have hlen1 : D.len R c d ≤ ENNReal.ofReal Lstar :=
    (eVariationOn.mono _ (Icc_subset_Icc hc hd)).trans hRlen
  refine le_of_approx hC (add_nonneg (add_nonneg hLs (mul_nonneg hκ (add_nonneg hLs l2))) hy) he
    fun ε hε => ?_
  obtain ⟨u, hu, v, hv, hE⟩ := hJ.exists_lt hκ hy h1 h2 hLs l2 hlen1 hlen2 hε
  have hz : 0 ≤ κ * (Lstar + A * (b - t)) + y + ε := by
    have := mul_nonneg hκ (add_nonneg hLs l2)
    linarith
  refine ⟨E (P 0) (P v), ?_, le_trans (ENNReal.ofReal_le_ofReal ?_) (hP.quasi 0 v le_rfl
    (by linarith [hv.1]) (by linarith [hv.2]))⟩
  · refine (htri _ (R u) _).trans_lt ?_
    rw [show Lstar + κ * (Lstar + A * (b - t)) + y + ε =
      Lstar + (κ * (Lstar + A * (b - t)) + y + ε) by ring, ENNReal.ofReal_add hLs hz, ← hR0]
    have hle := hRE u ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact ENNReal.add_lt_add_of_le_of_lt (hle.trans_lt ENNReal.ofReal_lt_top).ne hle hE
  · linarith [hv.1]

end StrongConfluence.Spn
