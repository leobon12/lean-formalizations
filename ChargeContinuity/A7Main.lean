import ChargeContinuity.StatementAssignment
import ChargeContinuity.A7Concat
import ChargeContinuity.A7Hit
import ChargeContinuity.A7Limit
import StrongConfluence.TktWeight

/-!
# `StA7`: path toolkit for every `d`

Words: `Tkt.Reg D` (locally regular), `Tkt.IsArc D S P L` (path `[0,L] → S` parametrized by `D`-length), `intDist D S x y` (`NonposCharge`: infimum of the lengths of paths in `S`), `weylMet D w` (`w·D`).

* `ae_reg`: the metrics of Definition 1.1 are locally regular almost surely; so is `w·D` for every positive continuous `w` (`Tkt.Reg.weyl`). All theorems of `StA7` are deterministic, for every locally regular `D`.
* `exists_arclength`: arclength parametrization with its clock.
* `exists_concat_curves`, `intDist_le_tsum`: infinite concatenation for paths with any parametrization, and for distances.
* `len_weylMet_concat`: the `w`-length of an infinite concatenation is the sum.
* `toolkit`: the statement of `StA7` in one theorem.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory PositiveQMetric NonposCharge NonposCharge.Proofs LQGMetric.MetricGeometry StrongConfluence
open AllChargeCovariance (IsAdmissible)
open StrongConfluence.Tkt (Reg IsArc)
open scoped ENNReal

namespace ChargeContinuity.A7
variable {d : ℕ} {D E : ExtMetric (Space d)} {S F A B : Set (Space d)} {P : ℝ → Space d} {a b L : ℝ} {x y : Space d}

/-- **Definition 1.1 gives locally regular metrics.** -/
theorem ae_reg [NeZero d] {K : NoiseKernel d} {t χ : ℝ} {D : Distr d → LSCMetric (Space d)} (h : IsMetricAssignment K t χ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → Distr d) (hg : IsAdmissible g P) : ∀ᵐ ω ∂P, Reg (D (g ω)).toExtMetric := by
  filter_upwards [h.length P g hg, h.curves P g hg] with ω h1 h2
  exact Reg.of_curves _ h1 h2

/-- The internal distance of the main statements (`AllChargeCovariance.intDist`) is the one used here (`NonposCharge.intDist`). -/
theorem intDist_eq (D : ExtMetric (Space d)) (U : Set (Space d)) (x y : Space d) : AllChargeCovariance.intDist D U x y = NonposCharge.intDist D U x y := rfl

/-- **Arclength parametrization.** `P = Q ∘ σ` on `[a,b]`, `Q` an arc, `σ` the clock: `σ t - σ s` is the length of `P` between `s` and `t`. -/
theorem exists_arclength (hP : D.IsCurve P a b) (hL : D.len P a b ≠ ∞) (hS : MapsTo P (Icc a b) S) :
    ∃ (Q : ℝ → Space d) (σ : ℝ → ℝ), IsArc D S Q (D.len P a b).toReal ∧ MonotoneOn σ (Icc a b) ∧ σ '' Icc a b = Icc 0 (D.len P a b).toReal ∧ σ a = 0 ∧ σ b = (D.len P a b).toReal ∧
      (∀ t ∈ Icc a b, P t = Q (σ t)) ∧ (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → D.len P s t = ENNReal.ofReal (σ t - σ s)) ∧
      Q 0 = P a ∧ Q (D.len P a b).toReal = P b ∧ Q '' Icc 0 (D.len P a b).toReal = P '' Icc a b := by
  obtain ⟨Q, σ, -, hσm, hσ, hPQ, hu⟩ := exists_length_param D hP hL
  have hl : 0 ≤ (D.len P a b).toReal := ENNReal.toReal_nonneg
  have himg : Q '' Icc 0 (D.len P a b).toReal = P '' Icc a b := by rw [← hσ, ← image_comp]; exact (image_congr hPQ).symm
  have ha : a ∈ Icc a b := left_mem_Icc.2 hP.1
  have hb : b ∈ Icc a b := right_mem_Icc.2 hP.1
  have hmem : ∀ t ∈ Icc a b, σ t ∈ Icc 0 (D.len P a b).toReal := fun t ht => hσ ▸ mem_image_of_mem σ ht
  have h0 : σ a = 0 := by
    obtain ⟨t, ht, h0⟩ := (hσ ▸ left_mem_Icc.2 hl : (0 : ℝ) ∈ σ '' Icc a b)
    exact le_antisymm (h0 ▸ hσm ha ht ht.1) (hmem a ha).1
  have h1 : σ b = (D.len P a b).toReal := by
    obtain ⟨t, ht, h1⟩ := (hσ ▸ right_mem_Icc.2 hl : (D.len P a b).toReal ∈ σ '' Icc a b)
    exact le_antisymm (hmem b hb).2 (h1.symm.le.trans (hσm ht hb ht.2))
  refine ⟨Q, σ, ⟨hl, fun t ht => ?_, hu⟩, hσm, hσ, h0, h1, hPQ, fun s hs t ht hst => ?_, ?_, ?_, himg⟩
  · obtain ⟨s, hs, he⟩ := (himg ▸ mem_image_of_mem Q ht : Q t ∈ P '' Icc a b)
    exact he ▸ hS hs
  · have h2 : D.len P s t = D.len (Q ∘ σ) s t := len_congr fun r hr => hPQ ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
    have h3 := eVariationOn.comp_inter_Icc_eq_of_monotoneOn (D.pt ∘ Q) σ hσm hs ht
    rw [hσ, inter_eq_right.2 (Icc_subset_Icc hs.1 ht.2), inter_eq_right.2 (Icc_subset_Icc (hmem s hs).1 (hmem t ht).2)] at h3
    rw [h2, ← hu (σ s) (σ t) (hmem s hs).1 (hσm hs ht hst) (hmem t ht).2]
    exact h3
  · rw [hPQ ha, Function.comp, h0]
  · rw [hPQ hb, Function.comp, h1]

/-- **Infinite concatenation, any parametrization.** Curves `γ n` in `S` on `[a n, b n]`, each starting where the one before ends, with `∑ ℓ(γ n) < ∞` and starting points which converge to `x`. The arc `R` runs through all of them, ends at `x` and has the sum of the lengths. -/
theorem exists_concat_curves (hD : Reg D) {γ : ℕ → ℝ → Space d} {a b : ℕ → ℝ} (hγ : ∀ n, D.IsCurve (γ n) (a n) (b n)) (hS : ∀ n, MapsTo (γ n) (Icc (a n) (b n)) S)
    (hj : ∀ n, γ n (b n) = γ (n + 1) (a (n + 1))) (hs : ∑' n, D.len (γ n) (a n) (b n) ≠ ∞) (hx : Tendsto (fun n => γ n (a n)) atTop (𝓝 x)) :
    ∃ (R : ℝ → Space d) (L : ℝ), IsArc D (insert x S) R L ∧ ENNReal.ofReal L = ∑' n, D.len (γ n) (a n) (b n) ∧ R 0 = γ 0 (a 0) ∧ R L = x ∧
      R '' Icc 0 L = insert x (⋃ n, γ n '' Icc (a n) (b n)) := by
  have hfin : ∀ n, D.len (γ n) (a n) (b n) ≠ ∞ := ENNReal.ne_top_of_tsum_ne_top hs
  choose Q hQ h0 h1 himg using fun n => Tkt.exists_arc_of_curve (hγ n) (hfin n) (hS n)
  obtain ⟨R, h2, h3, h4, -, h5⟩ := exists_concat hD hQ (fun n => by rw [h1, h0, hj]) (ENNReal.summable_toReal hs) (hx.congr fun n => (h0 n).symm)
  refine ⟨R, _, h2, ?_, h3.trans (h0 0), h4, h5.trans ?_⟩
  · rw [ENNReal.ofReal_tsum_of_nonneg (fun n => ENNReal.toReal_nonneg) (ENNReal.summable_toReal hs)]
    exact tsum_congr fun n => ENNReal.ofReal_toReal (hfin n)
  · simp only [himg]

/-- **Chains of points.** `q n → x ∈ S`: `D(q 0, x; S) ≤ ∑ D(q n, q (n+1); S)`. No compactness and no minimizers are needed. -/
theorem intDist_le_tsum (hD : Reg D) (hxS : x ∈ S) {q : ℕ → Space d} (hx : Tendsto q atTop (𝓝 x)) : intDist D S (q 0) x ≤ ∑' n, intDist D S (q n) (q (n + 1)) := by
  rcases eq_or_ne (∑' n, intDist D S (q n) (q (n + 1))) ∞ with h | h
  · rw [h]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨e, he0, he⟩ := ENNReal.exists_pos_sum_of_countable (ENNReal.coe_ne_zero.2 hε.ne') ℕ
  choose P l hP h0 h1 hl using fun n => Tkt.exists_arc_lt (ENNReal.lt_add_right (ENNReal.ne_top_of_tsum_ne_top h n) (ENNReal.coe_ne_zero.2 (he0 n).ne'))
  have hsum : ∑' n, ENNReal.ofReal (l n) ≤ ∑' n, intDist D S (q n) (q (n + 1)) + ε :=
    (ENNReal.tsum_le_tsum fun n => (hl n).le).trans (by rw [ENNReal.tsum_add]; exact add_le_add le_rfl he.le)
  have hfin : ∑' n, ENNReal.ofReal (l n) ≠ ∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, ENNReal.coe_ne_top⟩) hsum
  have hs : Summable l := (ENNReal.summable_toReal hfin).congr fun n => ENNReal.toReal_ofReal (hP n).1
  obtain ⟨R, h2, h3, h4, -, -⟩ := exists_concat hD hP (fun n => by rw [h1, h0]) hs (hx.congr fun n => (h0 n).symm)
  rw [insert_eq_of_mem hxS] at h2
  have h5 := h2.intDist_le (left_mem_Icc.2 h2.1) (right_mem_Icc.2 h2.1)
  rw [h3, h4, h0, zero_sub, abs_neg, abs_of_nonneg h2.1, ENNReal.ofReal_tsum_of_nonneg (fun n => (hP n).1) hs] at h5
  exact h5.trans hsum

/-- The length of an infinite concatenation for another metric `E`, for which it is continuous, is the sum of the `E`-lengths of the pieces. `R`, `P`, `l` as in `exists_concat`. -/
theorem len_concat {R : ℝ → Space d} {P : ℕ → ℝ → Space d} {l : ℕ → ℝ} (hl : ∀ n, 0 ≤ l n) (hs : Summable l) (hR : ∀ n, ∀ r ∈ Icc 0 (l n), R (clock l n + r) = P n r)
    (hE : E.IsCurve R 0 (∑' n, l n)) : E.len R 0 (∑' n, l n) = ∑' n, E.len (P n) 0 (l n) := by
  rw [len_eq_tsum hE (clock_zero l) (clock_mono hl) (clock_le hl hs) (clock_tendsto hs)]
  refine tsum_congr fun n => ?_
  rw [clock_succ, ← len_congr (hR n), len_shift, add_zero]

/-- The `w`-length of an infinite concatenation of `D`-arcs, `w` positive and continuous. -/
theorem len_weylMet_concat (hD : Reg D) {w : Space d → ℝ} (hw : Continuous w) (hpos : ∀ z, 0 < w z) {R : ℝ → Space d} {P : ℕ → ℝ → Space d} {l : ℕ → ℝ} (hl : ∀ n, 0 ≤ l n) (hs : Summable l)
    (hR : ∀ n, ∀ r ∈ Icc 0 (l n), R (clock l n + r) = P n r) (hRa : IsArc D S R (∑' n, l n)) :
    (weylMet D w).len R 0 (∑' n, l n) = ∑' n, (weylMet D w).len (P n) 0 (l n) :=
  len_concat hl hs hR ((Tkt.weylMet_curve hD hw hpos).2 ⟨hRa.isCurve, by rw [hRa.len]; exact ENNReal.ofReal_ne_top⟩).1

/-- **`StA7` in one theorem**, for a separating lsc length metric whose curves of finite length are Euclidean continuous (Definition 1.1(i)), in every dimension:
1. arclength parametrization;
2. paths of bounded length in a compact set have a convergent subsequence, and the length does not go up;
3. the distance in a compact set is attained;
4. additivity, and the piece between the last visit of `A` before the first visit of `B`;
5. infinite concatenation. -/
theorem toolkit (D : LSCMetric (Space d)) (hlen : D.toExtMetric.IsLength)
    (hcurve : ∀ (P : ℝ → Space d) (a b : ℝ), D.toExtMetric.IsCurve P a b → D.toExtMetric.len P a b ≠ ∞ → ContinuousOn P (Icc a b)) :
    (∀ (S : Set (Space d)) (P : ℝ → Space d) (a b : ℝ), D.toExtMetric.IsCurve P a b → D.toExtMetric.len P a b ≠ ∞ → MapsTo P (Icc a b) S →
      ∃ Q, IsArc D.toExtMetric S Q (D.toExtMetric.len P a b).toReal ∧ Q 0 = P a ∧ Q (D.toExtMetric.len P a b).toReal = P b ∧ Q '' Icc 0 (D.toExtMetric.len P a b).toReal = P '' Icc a b) ∧
    (∀ (F : Set (Space d)), IsCompact F → ∀ (P : ℕ → ℝ → Space d) (L : ℕ → ℝ) (M : ℝ), (∀ n, IsArc D.toExtMetric F (P n) (L n)) → (∀ n, L n ≤ M) →
      ∃ (φ : ℕ → ℕ) (Q : ℝ → Space d) (L₀ : ℝ), StrictMono φ ∧ Tendsto (fun n => L (φ n)) atTop (𝓝 L₀) ∧ TendstoUniformlyOn (fun n s => P (φ n) (min s (L (φ n)))) Q atTop (Icc 0 L₀) ∧
        MapsTo Q (Icc 0 L₀) F ∧ D.toExtMetric.IsCurve Q 0 L₀ ∧ D.toExtMetric.len Q 0 L₀ ≤ ENNReal.ofReal L₀ ∧ Tendsto (fun n => P (φ n) 0) atTop (𝓝 (Q 0)) ∧
        Tendsto (fun n => P (φ n) (L (φ n))) atTop (𝓝 (Q L₀))) ∧
    (∀ (F : Set (Space d)), IsCompact F → ∀ x y, intDist D.toExtMetric F x y < ∞ → ∃ P L, IsArc D.toExtMetric F P L ∧ P 0 = x ∧ P L = y ∧ ENNReal.ofReal L = intDist D.toExtMetric F x y) ∧
    (∀ (S A B : Set (Space d)) (P : ℝ → Space d) (L : ℝ), IsArc D.toExtMetric S P L → IsClosed A → IsClosed B → Disjoint A B → P 0 ∈ A → P L ∈ B →
      ∃ s t, 0 ≤ s ∧ s < t ∧ t ≤ L ∧ IsFirstHit P 0 L B t ∧ IsLastHit P 0 t A s ∧ IsArc D.toExtMetric S (fun r => P (s + r)) (t - s) ∧
        D.toExtMetric.len P 0 s + D.toExtMetric.len P s t + D.toExtMetric.len P t L = D.toExtMetric.len P 0 L) ∧
    ∀ (S : Set (Space d)) (P : ℕ → ℝ → Space d) (l : ℕ → ℝ) (x : Space d), (∀ n, IsArc D.toExtMetric S (P n) (l n)) → (∀ n, P n (l n) = P (n + 1) 0) → Summable l →
      Tendsto (fun n => P n 0) atTop (𝓝 x) → ∃ R, IsArc D.toExtMetric (insert x S) R (∑' n, l n) ∧ R 0 = P 0 0 ∧ R (∑' n, l n) = x ∧
        R '' Icc 0 (∑' n, l n) = insert x (⋃ n, P n '' Icc 0 (l n)) := by
  have hD : Reg D.toExtMetric := Reg.of_curves D hlen hcurve
  refine ⟨fun S P a b h1 h2 h3 => Tkt.exists_arc_of_curve h1 h2 h3, fun F hF P L M hP hM => ?_, fun F hF x y h => Tkt.exists_geo_compact hD hF h, fun S A B P L hP hA hB hAB h0 h1 => ?_,
    fun S P l x hP hj hs hx => ?_⟩
  · obtain ⟨φ, Q, L₀, h1, h2, h3, h4, h5, -, h7, -, h9, h10⟩ := exists_subseq_limit hD (fun _ => hF) antitone_const (iInter_const F) hP hM
    refine ⟨φ, Q, L₀, h1, h3, h4, h5, h7, by simpa using h9 0 L₀ le_rfl h2.1 le_rfl, ?_, h10 _ _ (fun n => right_mem_Icc.2 (hP _).1) h3⟩
    exact h10 (fun _ => 0) 0 (fun n => left_mem_Icc.2 (hP _).1) tendsto_const_nhds
  · obtain ⟨s, t, h2, h3, h4, h5, h6, h7, -⟩ := IsArc.trim hD hP hA hB hAB h0 h1
    exact ⟨s, t, h2, h3, h4, h5, h6, h7, len_split _ _ h2 h3.le h4⟩
  · obtain ⟨R, h1, h2, h3, -, h5⟩ := exists_concat hD hP hj hs hx
    exact ⟨R, h1, h2, h3, h5⟩

/-! ### Extreme cases -/

/-- All pieces constant: the concatenation is one point and has length `0`. -/
example (hD : Reg D) (x : Space d) : ∃ R, IsArc D {x} R 0 ∧ R 0 = x := by
  obtain ⟨R, h1, h2, -⟩ := exists_concat (S := {x}) hD (P := fun _ _ => x) (l := fun _ => 0) (fun _ => isArc_const (mem_singleton x)) (fun _ => rfl) summable_zero tendsto_const_nhds
  exact ⟨R, by simpa using h1, h2⟩

/-- `A` and `B` have to be disjoint for a piece of positive duration: a constant path. -/
example (x : Space d) : ¬ ∃ s t : ℝ, s < t ∧ ∀ r ∈ Ioc s t, (fun _ : ℝ => x) r ∉ ({x} : Set (Space d)) := fun ⟨_, t, h, h'⟩ => h' t ⟨h, le_rfl⟩ rfl

end ChargeContinuity.A7
