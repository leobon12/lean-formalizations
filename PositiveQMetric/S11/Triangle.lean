import PositiveQMetric.S11.B_23
import PositiveQMetric.Appendix.A9Limits

/-!
# Cheap annular gluing before installing the limiting metric

SV-11.8, Proposition 12.3, paper §12.2 pp. 41–42, text lines 2238–2285.
Only the prelimit distances carry extended-metric structures. The limiting
distance in the passage lemmas is an arbitrary nonnegative extended function.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S11

/-- A finite nonnegative sum has an entry at most its average upper bound. -/
theorem ennreal_cheap_entry {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ≥0∞)
    {T : ℝ≥0∞} (hT : T ≠ ∞) (hsum : ∑ i, a i ≤ T) :
    ∃ i, a i ≤ T / N := by
  classical
  have hfin (i : Fin N) : a i ≠ ∞ :=
    ne_top_of_le_ne_top hT ((Finset.single_le_sum (fun _ _ => bot_le)
      (Finset.mem_univ i)).trans hsum)
  have hreal : ∑ i, (a i).toReal ≤ T.toReal := by
    rw [← ENNReal.toReal_sum (fun i _ => hfin i)]
    exact ENNReal.toReal_mono hT hsum
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨i, _, hmin⟩ := (Finset.univ : Finset (Fin N)).exists_min_image
    (fun i => (a i).toReal) Finset.univ_nonempty
  have hmul : (N : ℝ) * (a i).toReal ≤ ∑ j, (a j).toReal := by
    simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.card_nsmul_le_sum Finset.univ (fun j => (a j).toReal) (a i).toReal hmin
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN.ne'
  refine ⟨i, (ENNReal.toReal_le_toReal (hfin i) (ENNReal.div_ne_top hT hN0)).mp ?_⟩
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast]
  exact (le_div_iff₀ (by exact_mod_cast hN : (0 : ℝ) < N)).mpr
    (by simpa only [mul_comm] using hmul.trans hreal)

/-- SV-11.8's finite deterministic gluing estimate. Each shell contributes
one crossing of each of the two paths. Disjoint working sets make the crossing
time intervals disjoint, so their combined total is charged once. -/
theorem prelimit_cheap_annular_gluing {d N : ℕ} {A : Type*} (hN : 0 < N)
    (E : ExtMetric (Space d)) (hval : Continuous E.val)
    (P R : ℝ → Space d) (hP : E.IsCurve P 0 1) (hR : E.IsCurve R 0 1)
    (hPfin : E.len P 0 1 < ∞) (hRfin : E.len R 0 1 < ∞)
    (inner outer : A → RationalCube d) (work : A → Set (Space d))
    (ann : Fin N → A)
    (hIO : ∀ i, closure (inner (ann i)).openSet ⊆ (outer (ann i)).openSet)
    (hband : ∀ i, B_band (inner (ann i)) (outer (ann i)) ⊆ work (ann i))
    (hdisj : Pairwise fun i j => Disjoint (work (ann i)) (work (ann j)))
    (hPin : ∀ i, P 1 ∈ (inner (ann i)).openSet)
    (hPout : ∀ i, P 0 ∉ (outer (ann i)).openSet)
    (hRin : ∀ i, R 0 ∈ (inner (ann i)).openSet)
    (hRout : ∀ i, R 1 ∉ (outer (ann i)).openSet)
    (C0 : ℝ≥0) (δ : ℝ≥0∞)
    (hconnect : ∀ (i : Fin N) (a b c e : ℝ),
      B_IsArm E (inner (ann i)) (outer (ann i)) P a b →
      B_IsArm E (inner (ann i)) (outer (ann i)) R c e →
      ∃ s ∈ Icc a b, ∃ t ∈ Icc c e,
        NetworkConnection E (work (ann i)) (P s) (R t)
          ((C0 : ℝ≥0∞) * (E.len P a b + E.len R c e) + δ)) :
    E (P 0, R 1) ≤ E.len P 0 1 + E.len R 0 1 +
      (C0 : ℝ≥0∞) * ((E.len P 0 1 + E.len R 0 1) / N) + δ := by
  classical
  have hPe := hval.comp_continuousOn hP.2
  have hRe := hval.comp_continuousOn hR.2
  have hp (i : Fin N) := B_extract_arm E hP hPe hPfin
    (inner (ann i)) (outer (ann i)) (hIO i)
    (show (1 : ℝ) ∈ Icc 0 1 by norm_num) (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    (hPin i) (hPout i)
  have hr (i : Fin N) := B_extract_arm E hR hRe hRfin
    (inner (ann i)) (outer (ann i)) (hIO i)
    (show (0 : ℝ) ∈ Icc 0 1 by norm_num) (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
    (hRin i) (hRout i)
  choose sp tp hsp hstp htp hParm using hp
  choose sr tr hsr hstr htr hRarm using hr
  have hpd : Pairwise fun i j => Disjoint (Icc (sp i) (tp i)) (Icc (sp j) (tp j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun t hti htj => ?_
    exact Set.disjoint_left.mp (hdisj hij)
      (hband i ((hParm i).2.2.1 hti)) (hband j ((hParm j).2.2.1 htj))
  have hrd : Pairwise fun i j => Disjoint (Icc (sr i) (tr i)) (Icc (sr j) (tr j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun t hti htj => ?_
    exact Set.disjoint_left.mp (hdisj hij)
      (hband i ((hRarm i).2.2.1 hti)) (hband j ((hRarm j).2.2.1 htj))
  have hsumP := B_sum_disjoint_lengths_le (E.pt ∘ P) Finset.univ sp tp
    (fun i _ => ⟨hsp i, hstp i, htp i⟩) (fun i _ j _ hij => hpd hij)
  have hsumR := B_sum_disjoint_lengths_le (E.pt ∘ R) Finset.univ sr tr
    (fun i _ => ⟨hsr i, hstr i, htr i⟩) (fun i _ j _ hij => hrd hij)
  let T := E.len P 0 1 + E.len R 0 1
  let cost : Fin N → ℝ≥0∞ := fun i => E.len P (sp i) (tp i) + E.len R (sr i) (tr i)
  have hsum : ∑ i, cost i ≤ T := by
    simp only [cost, Finset.sum_add_distrib]
    exact add_le_add hsumP hsumR
  obtain ⟨i, hcheap⟩ := ennreal_cheap_entry hN cost
    (ENNReal.add_ne_top.mpr ⟨hPfin.ne, hRfin.ne⟩) hsum
  obtain ⟨s, hs, t, ht, hγ⟩ := hconnect i (sp i) (tp i) (sr i) (tr i) (hParm i) (hRarm i)
  obtain ⟨γ, _, hγlen⟩ := hγ
  have hs0 : 0 ≤ s := (hsp i).trans hs.1
  have hs1 : s ≤ 1 := hs.2.trans (htp i)
  have ht0 : 0 ≤ t := (hsr i).trans ht.1
  have ht1 : t ≤ 1 := ht.2.trans (htr i)
  have hleft : E (P 0, P s) ≤ E.len P 0 1 :=
    (E.le_len P hs0).trans (curveLength_mono (E.pt ∘ P) le_rfl hs1)
  have hright : E (R t, R 1) ≤ E.len R 0 1 :=
    (E.le_len R ht1).trans (curveLength_mono (E.pt ∘ R) ht0 le_rfl)
  have hmid : E (P s, R t) ≤ (C0 : ℝ≥0∞) * cost i + δ :=
    (edist_le_pathLength γ).trans hγlen
  calc
    E (P 0, R 1) ≤ E (P 0, P s) + (E (P s, R t) + E (R t, R 1)) :=
      (E.triangle _ _ _).trans (add_le_add le_rfl (E.triangle _ _ _))
    _ ≤ E.len P 0 1 + ((C0 : ℝ≥0∞) * cost i + δ + E.len R 0 1) :=
      add_le_add hleft (add_le_add hmid hright)
    _ = T + (C0 : ℝ≥0∞) * cost i + δ := by dsimp [T]; ac_rfl
    _ ≤ T + (C0 : ℝ≥0∞) * (T / N) + δ := by
      gcongr

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.ennreal_cheap_entry
#print axioms PositiveQMetric.S11.prelimit_cheap_annular_gluing
