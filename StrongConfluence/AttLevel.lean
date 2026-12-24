import PositiveQMetric.Metric.Length
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The attachment, part 1: integration over levels

`P` is a curve on `[u, v]` and `ρ` a real function (the radial coordinate) which is continuous along
`P`.  `hitTime t` is the first time at which `ρ ∘ P ≥ t`.  Let `F(t)` be the length of `P` up to
`hitTime t`.  `F` is monotone, so `∫_α^β (F(t+h) - F(t)) dt ≤ h · len P`; and `F(t+h) - F(t)` is the
length of a piece of `P` which starts at the point `x(t)` and raises `ρ` by `h`.

This replaces the sum over the lattice of levels of spacing `h` and the integration over its offset
with the same constant, and it needs no measurability of the local units `s_r(x)`.
-/

set_option autoImplicit false
open Set Filter Topology MeasureTheory PositiveQMetric
open scoped ENNReal

namespace StrongConfluence.Att

variable {X : Type*} {f : ℝ → ℝ} {u v : ℝ}

/-- First time in `[u, v]` with `f ≥ t`; equal to `v` if there is none. -/
noncomputable def hitTime (f : ℝ → ℝ) (u v t : ℝ) : ℝ := sInf ({r ∈ Icc u v | t ≤ f r} ∪ {v})

lemma hitTime_mem (huv : u ≤ v) (t : ℝ) : hitTime f u v t ∈ Icc u v := by
  have hsub : ({r ∈ Icc u v | t ≤ f r} ∪ {v}) ⊆ Icc u v :=
    union_subset (fun r hr => hr.1) (singleton_subset_iff.2 ⟨huv, le_rfl⟩)
  exact ⟨le_csInf ⟨v, Or.inr rfl⟩ fun r hr => (hsub hr).1,
    csInf_le ⟨u, fun r hr => (hsub hr).1⟩ (Or.inr rfl)⟩

lemma hitTime_mono (huv : u ≤ v) : Monotone (hitTime f u v) := by
  intro s t hst
  refine csInf_le_csInf ⟨u, ?_⟩ ⟨v, Or.inr rfl⟩
    (union_subset_union_left _ fun r hr => ⟨hr.1, hst.trans hr.2⟩)
  rintro r (hr | rfl)
  exacts [hr.1.1, huv]

lemma lt_of_lt_hitTime {t r : ℝ} (hr : r ∈ Icc u v) (h : r < hitTime f u v t) : f r < t := by
  by_contra hcon
  refine absurd (csInf_le ⟨u, ?_⟩ (Or.inl ⟨hr, not_lt.1 hcon⟩)) (not_le.2 h)
  rintro r (hr | rfl)
  exacts [hr.1.1, hr.1.trans hr.2]

lemma le_hitTime (hf : ContinuousOn f (Icc u v)) (huv : u ≤ v) {t : ℝ} (ht : t ≤ f v) :
    t ≤ f (hitTime f u v t) := by
  have hS : ({r ∈ Icc u v | t ≤ f r} ∪ {v}) = Icc u v ∩ f ⁻¹' Ici t := by
    ext r
    constructor
    · rintro (hr | rfl)
      exacts [hr, ⟨⟨huv, le_rfl⟩, ht⟩]
    · exact fun hr => Or.inl hr
  have hc : IsCompact (Icc u v ∩ f ⁻¹' Ici t) :=
    isCompact_Icc.of_isClosed_subset (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      inter_subset_left
  rw [hitTime, hS]
  exact (hc.sInf_mem ⟨v, ⟨huv, le_rfl⟩, ht⟩).2

lemma apply_hitTime (hf : ContinuousOn f (Icc u v)) (huv : u ≤ v) {t : ℝ} (hu : f u ≤ t)
    (ht : t ≤ f v) : f (hitTime f u v t) = t := by
  have hm := hitTime_mem (f := f) huv t
  refine le_antisymm ?_ (le_hitTime hf huv ht)
  by_contra hcon
  obtain ⟨r, hr, hrt⟩ := intermediate_value_Icc hm.1
    (hf.mono (Icc_subset_Icc le_rfl hm.2)) ⟨hu, (not_le.1 hcon).le⟩
  have hlt : r < hitTime f u v t := lt_of_le_of_ne hr.2 fun h => by
    rw [← h, hrt] at hcon; exact hcon le_rfl
  exact absurd hrt (lt_of_lt_hitTime ⟨hr.1, hr.2.trans hm.2⟩ hlt).ne

/-- A monotone function with values in `[0, B]`: `∫_α^β (F(t+h) - F(t)) dt ≤ h B`. -/
lemma integral_increment_le {F : ℝ → ℝ} (hF : Monotone F) {B : ℝ} (h0 : ∀ t, 0 ≤ F t)
    (hB : ∀ t, F t ≤ B) {α β h : ℝ} (hh : 0 ≤ h) :
    ∫ t in α..β, (F (t + h) - F t) ≤ h * B := by
  have hi : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b => hF.intervalIntegrable
  have hi' : IntervalIntegrable (fun t => F (t + h)) volume α β :=
    (show Monotone fun t => F (t + h) from fun s t hst => hF (by linarith)).intervalIntegrable
  rw [intervalIntegral.integral_sub hi' (hi _ _), intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_interval_sub_interval_comm' (hi _ _) (hi _ _) (hi _ _)]
  have h1 : ∫ t in β..β + h, F t ≤ h * B := by
    calc ∫ t in β..β + h, F t ≤ ∫ _t in β..β + h, B :=
          intervalIntegral.integral_mono_on (by linarith) (hi _ _) (by simp) fun t _ => hB t
      _ = h * B := by simp
  have h2 : 0 ≤ ∫ t in α..α + h, F t :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => h0 t
  linarith

/-- **Integration over levels and the choice of the level.**  `P` is a curve of finite length on `[u, v]`, `ρ` is
continuous along `P`, starts at a value `≤ α` and ends at a value `≥ β + h k` for all `k`.
`low k x` is a lower bound for the length of the curves from `x` which raise `ρ` by `h k`, for the
points `x` with `ρ x ∈ [α, β]`.  Then for all weights `b k` there is one level `t ∈ [α, β]` such that
the first point `x = P s` at level `t` satisfies
`Σ_k b_k low_k(x) ≤ (Σ_k b_k h_k) · len P / (β - α)`. -/
theorem exists_level (D : ExtMetric X) {P : ℝ → X} {ρ : X → ℝ} (hP : D.IsCurve P u v)
    (hfin : D.len P u v ≠ ⊤) (hρ : ContinuousOn (fun r => ρ (P r)) (Icc u v)) {α β : ℝ}
    (hαβ : α < β) {h : ℕ → ℝ} (hh : ∀ k, 0 ≤ h k) (hstart : ρ (P u) ≤ α)
    (hend : ∀ k, β + h k ≤ ρ (P v)) {low : ℕ → X → ℝ≥0∞}
    (hlow : ∀ k, ∀ s ∈ Icc u v, ρ (P s) ∈ Icc α β → ∀ s' ∈ Icc s v,
      ρ (P s) + h k ≤ ρ (P s') → low k (P s) ≤ D.len P s s') (b : ℕ → ℝ≥0∞) :
    ∃ t ∈ Icc α β, ∃ s ∈ Icc u v, ρ (P s) = t ∧ (∀ r ∈ Ico u s, ρ (P r) < t) ∧
      ∑' k, b k * low k (P s) ≤
        (∑' k, b k * ENNReal.ofReal (h k)) * D.len P u v / ENNReal.ofReal (β - α) := by
  have huv := hP.1
  set f : ℝ → ℝ := fun r => ρ (P r)
  set τ : ℝ → ℝ := hitTime f u v
  have hτ : ∀ t, τ t ∈ Icc u v := hitTime_mem huv
  have hτm : Monotone τ := hitTime_mono huv
  have hle : ∀ t, D.len P u (τ t) ≤ D.len P u v := fun t =>
    eVariationOn.mono _ (Icc_subset_Icc le_rfl (hτ t).2)
  have hne : ∀ t, D.len P u (τ t) ≠ ⊤ := fun t => ((hle t).trans_lt hfin.lt_top).ne
  set F : ℝ → ℝ := fun t => (D.len P u (τ t)).toReal
  have hF : Monotone F := fun s t hst => ENNReal.toReal_mono (hne t)
    (eVariationOn.mono _ (Icc_subset_Icc le_rfl (hτm hst)))
  have hF0 : ∀ t, 0 ≤ F t := fun t => ENNReal.toReal_nonneg
  have hFB : ∀ t, F t ≤ (D.len P u v).toReal := fun t => ENNReal.toReal_mono hfin (hle t)
  -- an increment of `F` is the length of a piece
  have hinc : ∀ s t, s ≤ t → ENNReal.ofReal (F t - F s) = D.len P (τ s) (τ t) := by
    intro s t hst
    have hadd := D.len_add P (hτ s).1 (hτm hst)
    rw [ENNReal.ofReal_sub _ (hF0 s), ENNReal.ofReal_toReal (hne t),
      ENNReal.ofReal_toReal (hne s), ← hadd, ENNReal.add_sub_cancel_left (hne s)]
  set G : ℝ → ℝ≥0∞ := fun t => ∑' k, b k * ENNReal.ofReal (F (t + h k) - F t)
  have hmeas : ∀ k, Measurable fun t => ENNReal.ofReal (F (t + h k) - F t) := fun k =>
    ((hF.measurable.comp (measurable_id.add_const _)).sub hF.measurable).ennreal_ofReal
  have hint : ∀ k, ∫⁻ t in Icc α β, ENNReal.ofReal (F (t + h k) - F t) ≤
      ENNReal.ofReal (h k) * D.len P u v := by
    intro k
    have hnn : ∀ t, 0 ≤ F (t + h k) - F t := fun t => sub_nonneg.2 (hF (by linarith [hh k]))
    have hii : IntervalIntegrable (fun t => F (t + h k) - F t) volume α β :=
      (show Monotone fun t => F (t + h k) from
        fun s t hst => hF (by linarith)).intervalIntegrable.sub hF.intervalIntegrable
    rw [← setLIntegral_congr Ioc_ae_eq_Icc, ← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hαβ.le).1 hii)
      (ae_of_all _ hnn), ← intervalIntegral.integral_of_le hαβ.le]
    calc _ ≤ ENNReal.ofReal (h k * (D.len P u v).toReal) :=
          ENNReal.ofReal_le_ofReal (integral_increment_le hF hF0 hFB (hh k))
      _ = _ := by rw [ENNReal.ofReal_mul (hh k), ENNReal.ofReal_toReal hfin]
  have hvol : volume (Icc α β) = ENNReal.ofReal (β - α) := Real.volume_Icc
  have hpos : ENNReal.ofReal (β - α) ≠ 0 := (ENNReal.ofReal_pos.2 (sub_pos.2 hαβ)).ne'
  obtain ⟨t, ht, hGt⟩ := exists_le_setLAverage (μ := volume) (s := Icc α β) (f := G)
    (by rwa [hvol]) (by rw [hvol]; exact ENNReal.ofReal_ne_top)
    (Measurable.tsum fun k => (hmeas k).const_mul _).aemeasurable
  have htv : t ≤ f v := by linarith [ht.2, hend 0, hh 0]
  have hft : f (τ t) = t := apply_hitTime hρ huv (hstart.trans ht.1) htv
  refine ⟨t, ht, τ t, hτ t, hft, fun r hr =>
    lt_of_lt_hitTime ⟨hr.1, hr.2.le.trans (hτ t).2⟩ hr.2, ?_⟩
  have hterm : ∑' k, b k * low k (P (τ t)) ≤ G t := by
    refine ENNReal.tsum_le_tsum fun k => mul_le_mul' le_rfl ?_
    have hst : t ≤ t + h k := by linarith [hh k]
    rw [hinc t _ hst]
    refine hlow k (τ t) (hτ t) (by rw [show ρ (P (τ t)) = t from hft]; exact ht) _
      ⟨hτm hst, (hτ _).2⟩ ?_
    rw [show ρ (P (τ t)) = t from hft]
    exact le_hitTime hρ huv (by linarith [ht.2, hend k] : t + h k ≤ f v)
  refine hterm.trans (hGt.trans ?_)
  rw [setLAverage_eq, hvol]
  refine ENNReal.div_le_div_right ?_ _
  rw [lintegral_tsum fun k => ((hmeas k).const_mul _).aemeasurable, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [lintegral_const_mul _ (hmeas k), mul_assoc]
  exact mul_le_mul' le_rfl (hint k)

end StrongConfluence.Att
