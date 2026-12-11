import ConformalDimension.Radial.DecayProduct

/-!
# Oscillations of continuous paths over windows

Shared toolkit for Lemma B3.8 (simultaneous short durations) and Lemma B7.1 (adaptive radial anchors) of blueprint B.

* `oscR w α β = sup_{s, s' ∈ [α, β]} |w s − w s'|` (`0` if `β < α`), defined as the sup norm of the difference function
  on the parameter square `[0,1]²` (`oscFun`); `abs_sub_le_oscR`, `oscR_le`, `oscR_mono`, `oscR_le_add`
  (subadditivity over adjacent intervals), `oscR_congr`, `oscR_pathShift` (invariance under recentred shifts),
  `continuous_oscR` / `measurable_oscR` (joint in the path and the endpoints).
* `extF V` extends a forward path `V ∈ C([0,∞), ℝ)` to `ℝ` (constant on `(−∞, 0]`); window oscillations of
  `realShift`ed and stopped forward paths.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace ConformalDimension.Radial

open LBMHigherDim LBMHigherDim.DMS

/-- The unit square `[0,1]²`, the parameter space of the window oscillation. -/
abbrev UnitSq : Type := Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1

/-- The difference function `(r, r') ↦ w(α + r(β−α)₊) − w(α + r'(β−α)₊)` on `[0,1]²`. -/
def oscFun (w : C(ℝ, ℝ)) (α β : ℝ) : C(UnitSq, ℝ) :=
  ⟨fun p => w (α + (p.1 : ℝ) * max (β - α) 0) - w (α + (p.2 : ℝ) * max (β - α) 0), by fun_prop⟩

/-- The oscillation `osc_{[α,β]} w = sup_{s, s' ∈ [α, β]} |w s − w s'|` (`0` if `β < α`). -/
noncomputable def oscR (w : C(ℝ, ℝ)) (α β : ℝ) : ℝ := ‖oscFun w α β‖

theorem oscR_nonneg (w : C(ℝ, ℝ)) (α β : ℝ) : 0 ≤ oscR w α β := norm_nonneg _

theorem oscR_of_le {w : C(ℝ, ℝ)} {α β : ℝ} (h : β ≤ α) : oscR w α β = 0 := by
  have e : oscFun w α β = 0 := by
    ext p
    simp [oscFun, max_eq_right (sub_nonpos.2 h)]
  rw [oscR, e, norm_zero]

theorem abs_sub_le_oscR (w : C(ℝ, ℝ)) {α β s s' : ℝ} (hs : s ∈ Icc α β) (hs' : s' ∈ Icc α β) :
    |w s - w s'| ≤ oscR w α β := by
  rcases eq_or_lt_of_le (hs.1.trans hs.2) with hαβ | hαβ
  · have h1 : s = α := le_antisymm (hαβ ▸ hs.2) hs.1
    have h2 : s' = α := le_antisymm (hαβ ▸ hs'.2) hs'.1
    rw [h1, h2, sub_self, abs_zero]
    exact oscR_nonneg w α β
  have hpos : 0 < β - α := sub_pos.2 hαβ
  have hmax : max (β - α) 0 = β - α := max_eq_left hpos.le
  set r : ℝ := (s - α) / (β - α)
  set r' : ℝ := (s' - α) / (β - α)
  have hr : r ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [hs.1]) hpos.le,
    (div_le_one hpos).2 (by linarith [hs.2])⟩
  have hr' : r' ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [hs'.1]) hpos.le,
    (div_le_one hpos).2 (by linarith [hs'.2])⟩
  have h := ContinuousMap.norm_coe_le_norm (oscFun w α β) (⟨r, hr⟩, ⟨r', hr'⟩)
  have e1 : α + r * max (β - α) 0 = s := by rw [hmax]; simp only [r]; field_simp; ring
  have e2 : α + r' * max (β - α) 0 = s' := by rw [hmax]; simp only [r']; field_simp; ring
  simp only [oscFun, ContinuousMap.coe_mk, e1, e2, Real.norm_eq_abs] at h
  exact h

theorem oscR_le {w : C(ℝ, ℝ)} {α β C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s ∈ Icc α β, ∀ s' ∈ Icc α β, |w s - w s'| ≤ C) : oscR w α β ≤ C := by
  rcases lt_or_ge β α with hβα | hαβ
  · rw [oscR_of_le hβα.le]; exact hC
  refine (ContinuousMap.norm_le _ hC).2 fun p => ?_
  have hmax : max (β - α) 0 = β - α := max_eq_left (sub_nonneg.2 hαβ)
  have hmem : ∀ r : Icc (0 : ℝ) 1, α + (r : ℝ) * max (β - α) 0 ∈ Icc α β := fun r => by
    rw [hmax]
    have h0 := r.2.1
    have h1 := r.2.2
    constructor
    · nlinarith [sub_nonneg.2 hαβ]
    · nlinarith [sub_nonneg.2 hαβ]
  simp only [oscFun, ContinuousMap.coe_mk, Real.norm_eq_abs]
  exact h _ (hmem p.1) _ (hmem p.2)

theorem oscR_mono (w : C(ℝ, ℝ)) {α β α' β' : ℝ} (hα : α ≤ α') (hβ : β' ≤ β) :
    oscR w α' β' ≤ oscR w α β :=
  oscR_le (oscR_nonneg _ _ _) fun _ hs _ hs' =>
    abs_sub_le_oscR w ⟨hα.trans hs.1, hs.2.trans hβ⟩ ⟨hα.trans hs'.1, hs'.2.trans hβ⟩

/-- Subadditivity over adjacent intervals: `osc_{[α,γ]} ≤ osc_{[α,β]} + osc_{[β,γ]}` for `α ≤ β ≤ γ`. -/
theorem oscR_le_add (w : C(ℝ, ℝ)) {α β γ : ℝ} (hαβ : α ≤ β) (hβγ : β ≤ γ) :
    oscR w α γ ≤ oscR w α β + oscR w β γ := by
  have h1 := oscR_nonneg w α β
  have h2 := oscR_nonneg w β γ
  refine oscR_le (by positivity) fun s hs s' hs' => ?_
  have hβ1 : β ∈ Icc α β := ⟨hαβ, le_rfl⟩
  have hβ2 : β ∈ Icc β γ := ⟨le_rfl, hβγ⟩
  rcases le_total s β with hsβ | hsβ <;> rcases le_total s' β with hs'β | hs'β
  · have := abs_sub_le_oscR w ⟨hs.1, hsβ⟩ ⟨hs'.1, hs'β⟩; linarith
  · have h3 := abs_sub_le_oscR w ⟨hs.1, hsβ⟩ hβ1
    have h4 := abs_sub_le_oscR w hβ2 ⟨hs'β, hs'.2⟩
    calc |w s - w s'| = |(w s - w β) + (w β - w s')| := by ring_nf
      _ ≤ |w s - w β| + |w β - w s'| := abs_add_le _ _
      _ ≤ _ := add_le_add h3 h4
  · have h3 := abs_sub_le_oscR w ⟨hsβ, hs.2⟩ hβ2
    have h4 := abs_sub_le_oscR w hβ1 ⟨hs'.1, hs'β⟩
    calc |w s - w s'| = |(w s - w β) + (w β - w s')| := by ring_nf
      _ ≤ |w s - w β| + |w β - w s'| := abs_add_le _ _
      _ ≤ _ := by linarith
  · have := abs_sub_le_oscR w ⟨hsβ, hs.2⟩ ⟨hs'β, hs'.2⟩; linarith

/-- The oscillation only depends on the values on `[α, β]`. -/
theorem oscR_congr {w w' : C(ℝ, ℝ)} {α β : ℝ} (h : ∀ s ∈ Icc α β, w s = w' s) : oscR w α β = oscR w' α β := by
  refine le_antisymm (oscR_le (oscR_nonneg _ _ _) fun s hs s' hs' => ?_)
    (oscR_le (oscR_nonneg _ _ _) fun s hs s' hs' => ?_)
  · rw [h s hs, h s' hs']; exact abs_sub_le_oscR w' hs hs'
  · rw [← h s hs, ← h s' hs']; exact abs_sub_le_oscR w hs hs'

/-- Invariance under the recentred shift: `osc_{[α,β]} (w(s + ·) − w(s)) = osc_{[s+α, s+β]} w`. -/
theorem oscR_pathShift (s : ℝ) (w : C(ℝ, ℝ)) (α β : ℝ) :
    oscR (GMCTilings.pathShift s w) α β = oscR w (s + α) (s + β) := by
  unfold oscR
  congr 1
  ext p
  simp only [oscFun, ContinuousMap.coe_mk, pathShift_apply']
  have e : s + β - (s + α) = β - α := by ring
  rw [e]
  ring_nf

theorem continuous_oscR : Continuous fun q : C(ℝ, ℝ) × ℝ × ℝ => oscR q.1 q.2.1 q.2.2 := by
  refine continuous_norm.comp ?_
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  show Continuous fun x : (C(ℝ, ℝ) × ℝ × ℝ) × UnitSq =>
    x.1.1 (x.1.2.1 + (x.2.1 : ℝ) * max (x.1.2.2 - x.1.2.1) 0) -
      x.1.1 (x.1.2.1 + (x.2.2 : ℝ) * max (x.1.2.2 - x.1.2.1) 0)
  fun_prop

theorem measurable_oscR : Measurable fun q : C(ℝ, ℝ) × ℝ × ℝ => oscR q.1 q.2.1 q.2.2 :=
  continuous_oscR.measurable

theorem measurable_oscR_const (α β : ℝ) : Measurable fun w : C(ℝ, ℝ) => oscR w α β :=
  measurable_oscR.comp (f := fun w : C(ℝ, ℝ) => ((w, α, β) : C(ℝ, ℝ) × ℝ × ℝ))
    (measurable_id.prodMk (measurable_const.prodMk measurable_const))

/-! ### Forward paths -/

/-- Extension of a forward path `V ∈ C([0,∞), ℝ)` to `ℝ`, constant on `(−∞, 0]`. -/
def extF (V : C(ℝ≥0, ℝ)) : C(ℝ, ℝ) := ⟨fun t => V t.toNNReal, by fun_prop⟩

@[simp] theorem extF_apply (V : C(ℝ≥0, ℝ)) (t : ℝ) : extF V t = V t.toNNReal := rfl

theorem extF_apply_coe (V : C(ℝ≥0, ℝ)) (t : ℝ≥0) : extF V t = V t := by
  rw [extF_apply, Real.toNNReal_coe]

theorem continuous_extF : Continuous extF := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  show Continuous fun x : C(ℝ≥0, ℝ) × ℝ => x.1 x.2.toNNReal
  fun_prop

theorem measurable_extF : Measurable extF := continuous_extF.measurable

theorem extF_fwdPath_of_nonneg (w : C(ℝ, ℝ)) {t : ℝ} (ht : 0 ≤ t) : extF (fwdPath w) t = w t := by
  rw [extF_apply, fwdPath_apply, Real.coe_toNNReal _ ht]

/-- Window oscillations of the forward path agree with those of the two-sided path on `[0, ∞)`. -/
theorem oscR_extF_fwdPath (w : C(ℝ, ℝ)) {α β : ℝ} (hα : 0 ≤ α) :
    oscR (extF (fwdPath w)) α β = oscR w α β :=
  oscR_congr fun _ hs => extF_fwdPath_of_nonneg w (hα.trans hs.1)

/-- Window oscillations of the increments after `s`: `osc_{[α,β]}(V(s + ·) − V(s)) = osc_{[s+α, s+β]} V`
(`α ≥ 0`). -/
theorem oscR_extF_realShift (s : ℝ≥0) (V : C(ℝ≥0, ℝ)) {α β : ℝ} (hα : 0 ≤ α) :
    oscR (extF (realShift s V)) α β = oscR (extF V) (s + α) (s + β) := by
  have h1 : oscR (extF (realShift s V)) α β = oscR (GMCTilings.pathShift (s : ℝ) (extF V)) α β := by
    refine oscR_congr fun t ht => ?_
    have ht0 : 0 ≤ t := hα.trans ht.1
    rw [extF_apply, realShift_apply, pathShift_apply', extF_apply, extF_apply_coe]
    congr 2
    rw [← NNReal.coe_inj, NNReal.coe_add, Real.coe_toNNReal _ ht0, Real.coe_toNNReal _ (by positivity)]
  rw [h1, oscR_pathShift]

/-- Stopping a forward path at `s` does not increase window oscillations on `[0, ∞)`. -/
theorem oscR_extF_stopAt_le (s : ℝ≥0) (V : C(ℝ≥0, ℝ)) {α β : ℝ} (hα : 0 ≤ α) :
    oscR (extF (stopAt s V)) α β ≤ oscR (extF V) α β := by
  refine oscR_le (oscR_nonneg _ _ _) fun t ht t' ht' => ?_
  have ht0 : 0 ≤ t := hα.trans ht.1
  have ht0' : 0 ≤ t' := hα.trans ht'.1
  rw [extF_apply, extF_apply, stopAt_apply, stopAt_apply]
  rcases lt_or_ge (s : ℝ) α with hsα | hsα
  · have h1 : min t.toNNReal s = s := min_eq_right (by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht0]; linarith [ht.1])
    have h2 : min t'.toNNReal s = s := min_eq_right (by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht0']; linarith [ht'.1])
    rw [h1, h2, sub_self, abs_zero]
    exact oscR_nonneg _ _ _
  · have hm : ∀ x : ℝ, x ∈ Icc α β → ((min x.toNNReal s : ℝ≥0) : ℝ) ∈ Icc α β := fun x hx => by
      have hx0 : 0 ≤ x := hα.trans hx.1
      rw [NNReal.coe_min, Real.coe_toNNReal _ hx0]
      exact ⟨le_min hx.1 hsα, (min_le_left _ _).trans hx.2⟩
    have h := abs_sub_le_oscR (extF V) (hm t ht) (hm t' ht')
    rwa [extF_apply_coe, extF_apply_coe] at h

/-- Stopping a forward path at `s ≥ β` does not change window oscillations on `[α, β]`. -/
theorem oscR_extF_stopAt_of_le (s : ℝ≥0) (V : C(ℝ≥0, ℝ)) {α β : ℝ} (hβ : β ≤ s) :
    oscR (extF (stopAt s V)) α β = oscR (extF V) α β := by
  refine oscR_congr fun t ht => ?_
  rw [extF_apply, extF_apply, stopAt_apply, min_eq_left]
  rw [← NNReal.coe_le_coe]
  rcases le_total 0 t with h | h
  · rw [Real.coe_toNNReal _ h]; linarith [ht.2]
  · rw [Real.toNNReal_of_nonpos h]; exact NNReal.coe_nonneg _

end ConformalDimension.Radial
