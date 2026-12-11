import PositiveQMetric.S16.WallCrossing
import PositiveQMetric.S16.Inputs

/-!
# Ordered complete cut traversals and actual germ contacts (SV-16.12)

Proposition 13.19, source lines 3662–3671, uses the compatibility of two
successive tree cut coordinates to select genuinely ordered traversals.
The topology below constructs disjoint complete slab intervals; the local
germ-access consequence supplies actual original path contacts and actual
connector paths on such ordered original subarms. It does not assume the
ordered-contact conclusion as a geometric certificate.
-/

open Set
open scoped ENNReal

namespace PositiveQMetric

/-- SV-16.12, scalar chronology: successive compatible coordinates have two
strictly ordered complete slab traversal intervals. The intervening original
path may otherwise oscillate or leave either slab arbitrarily often. -/
theorem s16_exists_ordered_complete_cut_traversals
    {u v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hcompat : ∀ r ∈ Icc a b,
      (u r < 1 → v r = -1) ∧ (-1 < v r → u r = 1))
    (hstart : u a = -1 ∧ v a = -1) (hend : u b = 1 ∧ v b = 1) :
    ∃ su tu sv tv : ℝ,
      a ≤ su ∧ su < tu ∧ tu < sv ∧ sv < tv ∧ tv ≤ b ∧
      u su = -(1 / 2) ∧ u tu = 1 / 2 ∧
      v sv = -(1 / 2) ∧ v tv = 1 / 2 ∧
      MapsTo u (Icc su tu) (Icc (-(1 / 2)) (1 / 2)) ∧
      MapsTo v (Icc sv tv) (Icc (-(1 / 2)) (1 / 2)) := by
  obtain ⟨m, hm, hvm⟩ := intermediate_value_Icc hab hv
    (show (-(1 / 2) : ℝ) ∈ Icc (v a) (v b) by
      rw [hstart.2, hend.2]
      constructor <;> norm_num)
  have hum : u m = 1 := (hcompat m hm).2 (by rw [hvm]; norm_num)
  obtain ⟨su, tu, hsu, htu, hust, hus, hut, huslab, _, _⟩ :=
    s16_exists_last_lower_first_upper hm.1 (hu.mono (Icc_subset_Icc le_rfl hm.2))
      (by norm_num : (-(1 / 2) : ℝ) < 1 / 2)
      (by rw [hstart.1]; norm_num) (by rw [hum]; norm_num)
  obtain ⟨sv, tv, hsv, htv, hvst, hvs, hvt, hvslab, _, _⟩ :=
    s16_exists_last_lower_first_upper hm.2 (hv.mono (Icc_subset_Icc hm.1 le_rfl))
      (by norm_num : (-(1 / 2) : ℝ) < 1 / 2)
      hvm.le (by rw [hend.2]; norm_num)
  have htum : tu < m := lt_of_le_of_ne htu.2 (by
    intro heq
    have hbad : (1 / 2 : ℝ) = 1 := by rw [← hut, heq, hum]
    norm_num at hbad)
  exact ⟨su, tu, sv, tv, hsu.1, hust, htum.trans_le hsv.1, hvst, htv.2,
    hus, hut, hvs, hvt, huslab, hvslab⟩

/-- SV-16.12 local actual-contact consequence: choose the two germ charts
from the exact upstream bounded-path access input, then apply them to two
ordered bounded original subarms that hit the triggers and leave the outer
balls. The returned contacts lie in the prescribed open neighborhoods,
are strictly ordered, and have actual connector paths of cost below `η`.
This is conditional only on the named upstream Lemma 13.12 input. -/
theorem s16_exists_ordered_actual_germ_contacts
    {X : Type*} [MetricSpace X] (E : ExtMetric X)
    (hgerm : S16BoundedPathGermAccessInput E)
    (xu xv : X) (hxu : E.Nonsingular xu) (hxv : E.Nonsingular xv)
    (Ou Ov : Set X) (hOu : IsOpen Ou) (hOv : IsOpen Ov)
    (hxuO : xu ∈ Ou) (hxvO : xv ∈ Ov)
    (T η : ℝ) (hT : 0 ≤ T) (hη : 0 < η) :
    ∃ ρu Ru ρv Rv : ℝ,
      0 < ρu ∧ ρu < Ru ∧ closure (Metric.ball xu Ru) ⊆ Ou ∧
      0 < ρv ∧ ρv < Rv ∧ closure (Metric.ball xv Rv) ⊆ Ov ∧
      ∀ (P : ℝ → X) (su tu sv tv : ℝ), tu < sv →
        E.IsCurve P su tu → E.IsCurve P sv tv →
        ContinuousOn P (Icc su tu) → ContinuousOn P (Icc sv tv) →
        E.len P su tu ≤ ENNReal.ofReal T → E.len P sv tv ≤ ENNReal.ofReal T →
        (∃ r ∈ Icc su tu, P r ∈ Metric.ball xu ρu) →
        (∃ r ∈ Icc su tu, P r ∉ Metric.ball xu Ru) →
        (∃ r ∈ Icc sv tv, P r ∈ Metric.ball xv ρv) →
        (∃ r ∈ Icc sv tv, P r ∉ Metric.ball xv Rv) →
        ∃ s ∈ Icc su tu, ∃ t ∈ Icc sv tv, s < t ∧ P s ∈ Ou ∧ P t ∈ Ov ∧
          ∃ (Qu Qv : ℝ → X) (au bu av bv : ℝ),
            E.IsCurve Qu au bu ∧ ContinuousOn Qu (Icc au bu) ∧ MapsTo Qu (Icc au bu) Ou ∧
            Qu au = xu ∧ Qu bu = P s ∧ E.len Qu au bu < ENNReal.ofReal η ∧
            E.IsCurve Qv av bv ∧ ContinuousOn Qv (Icc av bv) ∧ MapsTo Qv (Icc av bv) Ov ∧
            Qv av = xv ∧ Qv bv = P t ∧ E.len Qv av bv < ENNReal.ofReal η := by
  obtain ⟨ρu, Ru, hρu, hρuRu, hRu, huaccess⟩ := hgerm xu hxu Ou hOu hxuO T hT η hη
  obtain ⟨ρv, Rv, hρv, hρvRv, hRv, hvaccess⟩ := hgerm xv hxv Ov hOv hxvO T hT η hη
  refine ⟨ρu, Ru, ρv, Rv, hρu, hρuRu, hRu, hρv, hρvRv, hRv, ?_⟩
  intro P su tu sv tv huv hPu hPv hPuc hPvc hPuL hPvL hhitU hexitU hhitV hexitV
  obtain ⟨s, hs, Qu, au, bu, hQu, hQuc, hQuO, hQuA, hQuB, hQuL⟩ :=
    huaccess P su tu hPu hPuc (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hPuL)
      hPuL hhitU hexitU
  obtain ⟨t, ht, Qv, av, bv, hQv, hQvc, hQvO, hQvA, hQvB, hQvL⟩ :=
    hvaccess P sv tv hPv hPvc (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hPvL)
      hPvL hhitV hexitV
  have hsO : P s ∈ Ou := by rw [← hQuB]; exact hQuO (right_mem_Icc.mpr hQu.1)
  have htO : P t ∈ Ov := by rw [← hQvB]; exact hQvO (right_mem_Icc.mpr hQv.1)
  exact ⟨s, hs, t, ht, (hs.2.trans_lt huv).trans_le ht.1, hsO, htO,
    Qu, Qv, au, bu, av, bv, hQu, hQuc, hQuO, hQuA, hQuB, hQuL,
    hQv, hQvc, hQvO, hQvA, hQvB, hQvL⟩

end PositiveQMetric
