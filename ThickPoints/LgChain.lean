import ThickPoints.LgDefs
import PositiveQMetric.S06.PolygonalInterpolation
import HigherDimLQGMetric.Metric.Lemma21

/-! # A path in a union of finitely many closed sets: the chain of its last times, and the length of the polygon -/

set_option autoImplicit false
open Set PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open scoped ENNReal

namespace ThickPoints.Lg

/-- If a path lies in the union of `m` closed sets, its ends are joined by at most `m` steps between points of the path, each step in
one of the sets. The relation `R k x y` stands for "`x` and `y` are joined by `k` steps". -/
theorem chain {X ι : Type*} [TopologicalSpace X] [DecidableEq ι] (c : ι → Set X) (hc : ∀ i, IsClosed (c i)) (γ : ℝ → X)
    (hγ : Continuous γ) (R : ℕ → X → X → Prop) (hmono : ∀ k l x y, k ≤ l → R k x y → R l x y)
    (hstep : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ s ∈ c i → γ t ∈ c i → R 1 (γ s) (γ t))
    (htrans : ∀ k l x y z, R k x y → R l y z → R (k + l) x z) :
    ∀ (m : ℕ) (T : Finset ι), T.card = m → ∀ a ∈ Icc (0 : ℝ) 1, (∀ t ∈ Icc a 1, ∃ i ∈ T, γ t ∈ c i) → R m (γ a) (γ 1) := by
  intro m
  induction m with
  | zero =>
    intro T hT a ha h
    obtain ⟨i, hi, -⟩ := h a ⟨le_rfl, ha.2⟩
    simp [Finset.card_eq_zero.1 hT] at hi
  | succ m ih =>
    intro T hT a ha h
    obtain ⟨i, hi, hia⟩ := h a ⟨le_rfl, ha.2⟩
    have hK : IsCompact (Icc a 1 ∩ γ ⁻¹' c i) := isCompact_Icc.inter_right ((hc i).preimage hγ)
    obtain ⟨s, ⟨hs, hsi⟩, hmax⟩ := hK.exists_isGreatest ⟨a, ⟨le_rfl, ha.2⟩, hia⟩
    have hs0 : s ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hs.1, hs.2⟩
    have h1 := hstep i a ha s hs0 hia hsi
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact hmono 1 _ _ _ (by omega) h1
    have hF : IsClosed (⋃ j ∈ T.erase i, c j) := isClosed_biUnion_finset fun j _ => hc j
    have hsub : Ioc s 1 ⊆ γ ⁻¹' ⋃ j ∈ T.erase i, c j := by
      intro t ht
      obtain ⟨j, hj, hjt⟩ := h t ⟨hs.1.trans ht.1.le, ht.2⟩
      refine mem_iUnion₂.2 ⟨j, Finset.mem_erase.2 ⟨?_, hj⟩, hjt⟩
      rintro rfl
      exact absurd (hmax ⟨⟨hs.1.trans ht.1.le, ht.2⟩, hjt⟩) (not_le.2 ht.1)
    have hsub' : Icc s 1 ⊆ γ ⁻¹' ⋃ j ∈ T.erase i, c j := by
      rw [← closure_Ioc hlt.ne]
      exact closure_minimal hsub (hF.preimage hγ)
    have h2 := ih (T.erase i) (by rw [Finset.card_erase_of_mem hi, hT]; rfl) s hs0 fun t ht => by
      obtain ⟨j, hj, hjt⟩ := mem_iUnion₂.1 (hsub' ht)
      exact ⟨j, hj, hjt⟩
    rw [add_comm]
    exact htrans 1 m _ _ _ h1 h2

variable {X : Type*} [PseudoEMetricSpace X]

/-- `x` and `y` are joined in `S` by a curve of weighted length at most `k B`. -/
def Joined (w : X → ℝ) (S : Set X) (B : ℝ≥0∞) (k : ℕ) (x y : X) : Prop :=
  ∃ Q : ℝ → X, ContinuousOn Q (Icc 0 1) ∧ Q 0 = x ∧ Q 1 = y ∧ MapsTo Q (Icc 0 1) S ∧ weightedLength w Q 0 1 ≤ k * B

theorem Joined.mono {w : X → ℝ} {S : Set X} {B : ℝ≥0∞} {k l : ℕ} {x y : X} (h : k ≤ l) : Joined w S B k x y → Joined w S B l x y := by
  rintro ⟨Q, h1, h2, h3, h4, h5⟩
  exact ⟨Q, h1, h2, h3, h4, h5.trans (by gcongr)⟩

theorem Joined.trans {w : X → ℝ} {S : Set X} {B : ℝ≥0∞} {k l : ℕ} {x y z : X} :
    Joined w S B k x y → Joined w S B l y z → Joined w S B (k + l) x z := by
  rintro ⟨P₁, hc₁, h₁0, h₁1, hS₁, hl₁⟩ ⟨P₂, hc₂, h₂0, h₂1, hS₂, hl₂⟩
  set Q : ℝ → X := fun t => P₂ (t - 1) with hQ
  have hQc : ContinuousOn Q (Icc 1 2) := hc₂.comp (by fun_prop) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hPQ : P₁ 1 = Q 1 := by simp [hQ, h₁1, h₂0]
  set R : ℝ → X := fun t => if t ≤ 1 then P₁ t else Q t with hR
  have hRc : ContinuousOn R (Icc 0 2) := continuousOn_concat zero_le_one one_le_two hPQ hc₁ hQc
  have hRS : MapsTo R (Icc 0 2) S := by
    intro t ht
    by_cases h : t ≤ 1
    · simp only [hR, ite_eq_left h]; exact hS₁ ⟨ht.1, h⟩
    · simp only [hR, ite_eq_right h, hQ]
      exact hS₂ ⟨by linarith [not_le.1 h], by linarith [ht.2]⟩
  have hR0 : R 0 = x := by simp [hR, h₁0]
  have hR2 : R 2 = z := by
    simp [hR, hQ, show ¬(2 : ℝ) ≤ 1 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num, h₂1]
  have h1 : weightedLength w R 0 1 = weightedLength w P₁ 0 1 := weightedLength_congr fun t ht => by simp [hR, ht.2]
  have h2 : weightedLength w R 1 2 = weightedLength w P₂ 0 1 := by
    rw [weightedLength_congr (Q := Q) fun t ht => ?_]
    · have := weightedLength_comp_monotoneOn (w := w) (P := P₂) (φ := fun t => t - 1)
        one_le_two (by fun_prop) (fun s _ t _ hst => by simp only; linarith)
      simpa [hQ, Function.comp_def, show (2 : ℝ) - 1 = 1 by norm_num] using this
    · rcases eq_or_lt_of_le ht.1 with h | h
      · subst h; simp [hR, hPQ]
      · simp [hR, not_le.2 h]
  have hφ : MapsTo (fun s : ℝ => 0 + s * (2 - 0)) (Icc 0 1) (Icc 0 2) := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨fun s => R (0 + s * (2 - 0)), hRc.comp (by fun_prop) hφ, by simp [hR0], by simp [hR2], hRS.comp hφ, ?_⟩
  rw [weightedLength_affine zero_le_two, ← weightedLength_add zero_le_one one_le_two, h1, h2, Nat.cast_add, add_mul]
  exact add_le_add hl₁ hl₂

/-- One segment. -/
theorem joined_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : E → ℝ} {S : Set E} {M l : ℝ} (hM : 0 ≤ M) {x y : E}
    (hS : segment ℝ x y ⊆ S) (hw : ∀ z ∈ S, w z ≤ M) (hl : ‖x - y‖ ≤ l) : Joined w S (ENNReal.ofReal (M * l)) 1 x y := by
  have hm : MapsTo (AffineMap.lineMap x y : ℝ → E) (Icc 0 1) S := fun t ht => hS (lineMap_mem_segment ℝ _ _ ht)
  refine ⟨AffineMap.lineMap x y, AffineMap.lineMap_continuous.continuousOn, by simp, by simp, hm, ?_⟩
  refine (weightedLength_le_ofReal_mul_curveLength fun s hs => hw _ (hm hs)).trans ?_
  rw [curveLength_lineMap_zero_one, Nat.cast_one, one_mul, ENNReal.ofReal_mul hM, edist_dist, dist_eq_norm]
  gcongr

end ThickPoints.Lg
