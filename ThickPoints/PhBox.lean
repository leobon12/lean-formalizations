import ThickPoints.SkelRT4

/-! # Step P7b: crossings of boxes -/

set_option autoImplicit false
noncomputable section
open Filter Topology Set
open PositiveQMetric
open scoped unitInterval NNReal

namespace ThickPoints.Ph

open RT4

variable {d : ℕ}

/-- A continuous function on `[0,1]` from below `a` to above `b` has a crossing of `[a,b]` in an interval `[t₀,t₁]`. -/
theorem exists_crossing_times {f : I → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b) (h0 : f 0 < a) (h1 : b < f 1) :
    ∃ t₀ t₁ : I, 0 < t₀ ∧ t₀ ≤ t₁ ∧ t₁ < 1 ∧ f t₀ = a ∧ f t₁ = b ∧ ∀ t ∈ Icc t₀ t₁, f t ∈ Icc a b := by
  have hc : IsCompact {t | f t = b} := (isClosed_eq hf continuous_const).isCompact
  obtain ⟨u, -, hu⟩ := intermediate_value_Icc (zero_le_one (α := I)) hf.continuousOn (show b ∈ Icc (f 0) (f 1) from ⟨by linarith, h1.le⟩)
  obtain ⟨t₁, ht₁, hmin⟩ := hc.exists_isLeast ⟨u, hu⟩
  have ht₁ : f t₁ = b := ht₁
  have hc' : IsCompact {t | t ≤ t₁ ∧ f t = a} := (isClosed_Iic.inter (isClosed_eq hf continuous_const)).isCompact
  obtain ⟨u', hu', hu''⟩ := intermediate_value_Icc (unitInterval.nonneg' (t := t₁)) hf.continuousOn (show a ∈ Icc (f 0) (f t₁) from ⟨h0.le, by linarith⟩)
  obtain ⟨t₀, ⟨ht₀₁, ht₀⟩, hmax⟩ := hc'.exists_isGreatest ⟨u', hu'.2, hu''⟩
  refine ⟨t₀, t₁, unitInterval.pos_iff_ne_zero.2 ?_, ht₀₁, unitInterval.lt_one_iff_ne_one.2 ?_, ht₀, ht₁, fun t ht => ⟨?_, ?_⟩⟩
  · rintro rfl; linarith
  · rintro rfl; linarith
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc ht.2 hf.continuousOn (show a ∈ Icc (f t) (f t₁) from ⟨hlt.le, by linarith⟩)
    have h2 : s ≤ t₀ := hmax ⟨hs.2, hs'⟩
    have : t = t₀ := le_antisymm (hs.1.trans h2) ht.1
    rw [this] at hlt; linarith
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc (unitInterval.nonneg' (t := t)) hf.continuousOn (show b ∈ Icc (f 0) (f t) from ⟨by linarith, hlt.le⟩)
    have h2 : t₁ ≤ s := hmin hs'
    have : t = t₁ := le_antisymm ht.2 (h2.trans hs.2)
    rw [this] at hlt; linarith

/-- The affine time change of `[0,1]` onto `[t₀,t₁]`. -/
theorem exists_timeChange {t₀ t₁ : I} (h : t₀ ≤ t₁) : ∃ φ : C(I, I), φ 0 = t₀ ∧ φ 1 = t₁ ∧ ∀ u, φ u ∈ Icc t₀ t₁ := by
  have h' : (t₀ : ℝ) ≤ t₁ := h
  have hm : ∀ u : I, (t₀ : ℝ) + u * (t₁ - t₀) ∈ Icc (t₀ : ℝ) t₁ := fun u => by
    constructor <;> nlinarith [u.2.1, u.2.2]
  refine ⟨⟨fun u => ⟨t₀ + u * (t₁ - t₀), t₀.2.1.trans (hm u).1, (hm u).2.trans t₁.2.2⟩, by fun_prop⟩, ?_, ?_, fun u => hm u⟩
  · ext; simp
  · ext; simp

/-- **Step P7b.** -/
theorem main_P7b : StP7b := by
  intro d T hT a b hab i
  obtain ⟨k, hk⟩ := (haveI : Nonempty (Fin d) := ⟨i⟩; Finite.exists_min fun j => (b j - a j) / 4)
  set δ := (b k - a k) / 4 with hδ
  have hδ0 : 0 < δ := by have := hab k; rw [hδ]; linarith
  let P : Curve d := ⟨fun t => WithLp.toLp 2 fun j => if j = i then a i - 2 * δ + t * (b i - a i + 4 * δ) else (a j + b j) / 2, by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    split_ifs <;> fun_prop⟩
  have hPi : ∀ t, P t i = a i - 2 * δ + t * (b i - a i + 4 * δ) := fun t => by simp [P]
  have hPj : ∀ t j, j ≠ i → P t j = (a j + b j) / 2 := fun t j h => by simp [P, h]
  obtain ⟨Q, h0, h1, hd, hQ⟩ := hT P δ hδ0
  have hco : ∀ t j, |Q t j - P t j| < δ := fun t j =>
    lt_of_le_of_lt (by simpa using PiLp.norm_apply_le (Q t - P t) j) (hd t)
  have hc : Continuous fun t => Q t i := by fun_prop
  obtain ⟨t₀, t₁, hp, hle, hl, e0, e1, hmem⟩ := exists_crossing_times hc (hab i)
    (by rw [h0, hPi]; simp; linarith) (by rw [h1, hPi]; simp; linarith)
  obtain ⟨φ, f0, f1, hφ⟩ := exists_timeChange hle
  refine ⟨Q.comp φ, by simpa [f0] using e0, by simpa [f1] using e1, fun t j => ?_, fun t => ?_⟩
  · rcases eq_or_ne j i with rfl | h
    · exact hmem _ (hφ t)
    · have h2 := abs_lt.1 (hco (φ t) j)
      rw [hPj _ _ h] at h2
      have h3 := hk j
      change Q (φ t) j ∈ _
      constructor <;> linarith [h2.1, h2.2, hab j]
  · exact hQ _ ⟨hp.trans_le (hφ t).1, (hφ t).2.trans_lt hl⟩

end ThickPoints.Ph
