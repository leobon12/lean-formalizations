import PositiveQMetric.S16.ActualContacts
import PositiveQMetric.S16.Inputs
import PositiveQMetric.S16.Span
import PositiveQMetric.S16.Compare
import PositiveQMetric.S16.WallCrossing
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Original-arm frame routing (SV-16.12)

Proposition 13.19, source lines 3662–3685. The lemmas here select actual
local original arms at the exits of germ-chart buffers, apply the literal
weighted visit-span cap to those arms, and obtain actual contact paths from
Lemma 13.12. Fresh past contacts are selected after any retained original
start which is initial or belongs to a different gate buffer. No restoration or universal
path-routing statement is included as a field of geometric data.
-/

open Set Metric
open scoped ENNReal Topology

namespace PositiveQMetric

/-- Last contact with an outer level before a point strictly inside it.
The entire resulting terminal arm lies below the level. -/
theorem s16_last_outer_level_before {q : ℝ → ℝ} {a b R : ℝ}
    (hab : a ≤ b) (hq : ContinuousOn q (Icc a b))
    (ha : R ≤ q a) (hb : q b < R) :
    ∃ s ∈ Icc a b, s < b ∧ q s = R ∧ ∀ t ∈ Icc s b, q t ≤ R := by
  let Z : Set ℝ := Icc a b ∩ {t | R ≤ q t}
  have hZclosed : IsClosed Z := hq.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hZcompact : IsCompact Z := isCompact_Icc.of_isClosed_subset hZclosed inter_subset_left
  have hZne : Z.Nonempty := ⟨a, ⟨left_mem_Icc.mpr hab, ha⟩⟩
  obtain ⟨s, hsZ, hsmax⟩ := hZcompact.exists_isMaxOn hZne continuousOn_id
  have hs : s ∈ Icc a b := hsZ.1
  have hqs : q s = R := by
    by_contra hne
    have hgt : R < q s := lt_of_le_of_ne hsZ.2 (Ne.symm hne)
    obtain ⟨t, ht, hqt⟩ := intermediate_value_Icc' hs.2
      (hq.mono (Icc_subset_Icc hs.1 le_rfl)) ⟨hb.le, hgt.le⟩
    have hst : s < t := lt_of_le_of_ne ht.1 (by
      intro heq
      exact hne (heq ▸ hqt))
    exact (not_lt_of_ge (hsmax ⟨⟨hs.1.trans ht.1, ht.2⟩, hqt.ge⟩)) hst
  have hsb : s < b := lt_of_le_of_ne hs.2 (by
    intro heq
    rw [← heq, hqs] at hb
    exact lt_irrefl _ hb)
  refine ⟨s, hs, hsb, hqs, ?_⟩
  intro t ht
  by_contra hn
  have hgt : R < q t := lt_of_not_ge hn
  have hts : t ≤ s := hsmax ⟨⟨hs.1.trans ht.1, ht.2⟩, hgt.le⟩
  have hteq : t = s := le_antisymm hts ht.1
  rw [hteq, hqs] at hgt
  exact lt_irrefl _ hgt

/-- Fresh two-sided contacts at a leaf trigger. The radii are constructed
from the exact upstream Lemma 13.12 input. Every selected original arm is
proved to lie inside the chart's closed outer ball and hence inside `W`.
Thus the cap used by the access theorem comes from the actual weighted
first-to-last `W` span, including when a combined weight is used.

The retained start `r` may be any earlier original time outside this chart's
outer ball. In particular it may be a contact in a disjoint other gate.
Both contacts are actual original points with actual cheap connector paths.
-/
theorem s16_fresh_contacts_at_trigger {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D E : ExtMetric X) (hgerm : S16BoundedPathGermAccessInput E)
    {C lam A η : ℝ} (hC : 0 ≤ C) (hlam : 0 < lam) (hA : 0 ≤ A) (hη : 0 < η)
    (hED : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (x : X) (hx : E.Nonsingular x) (O W : Set X)
    (hO : IsOpen O) (hxO : x ∈ O) (hOW : O ⊆ W) :
    ∃ ρ R : ℝ, 0 < ρ ∧ ρ < R ∧ closure (ball x R) ⊆ O ∧
      ∀ (w : X → ℝ) (P : ℝ → X) (a b r c : ℝ),
        E.IsCurve P a b → ContinuousOn P (Icc a b) →
        r ∈ Icc a c → c ≤ b → P r ∉ ball x R → P b ∉ W → P c ∈ ball x ρ →
        (∀ y ∈ W, lam ≤ w y) →
        D.weightedVisitSpan w P a b W ≤ ENNReal.ofReal A →
        ∃ s t : ℝ, r ≤ s ∧ s ≤ c ∧ c ≤ t ∧ t ≤ b ∧ P s ∈ O ∧ P t ∈ O ∧
          ∃ (Qs Qt : ℝ → X) (as_ bs at_ bt : ℝ),
            E.IsCurve Qs as_ bs ∧ ContinuousOn Qs (Icc as_ bs) ∧ MapsTo Qs (Icc as_ bs) O ∧
            Qs as_ = x ∧ Qs bs = P s ∧ E.len Qs as_ bs < ENNReal.ofReal η ∧
            E.IsCurve Qt at_ bt ∧ ContinuousOn Qt (Icc at_ bt) ∧ MapsTo Qt (Icc at_ bt) O ∧
            Qt at_ = x ∧ Qt bt = P t ∧ E.len Qt at_ bt < ENNReal.ofReal η := by
  have hcapnonneg : 0 ≤ C * A / lam := div_nonneg (mul_nonneg hC hA) hlam.le
  obtain ⟨ρ, R, hρ, hρR, hR, hcontact⟩ :=
    hgerm x hx O hO hxO (C * A / lam) hcapnonneg η hη
  refine ⟨ρ, R, hρ, hρR, hR, ?_⟩
  intro w P a b r c hP hPc hr hcb hPr hPb hPρ hw hspan
  have hc : c ∈ Icc a b := ⟨hr.1.trans hr.2, hcb⟩
  have hrc : Icc r c ⊆ Icc a b := Icc_subset_Icc hr.1 hcb
  let q : ℝ → ℝ := fun t => dist (P t) x
  have hq : ContinuousOn q (Icc a b) := continuous_dist.comp_continuousOn (hPc.prodMk continuousOn_const)
  have hqr : R ≤ q r := by
    change ¬ dist (P r) x < R at hPr
    exact le_of_not_gt hPr
  have hqc : q c < ρ := hPρ
  have hqcR : q c < R := hqc.trans hρR
  obtain ⟨s₀, hs₀, hs₀c, hqs₀, hinc⟩ :=
    s16_last_outer_level_before hr.2 (hq.mono hrc) hqr hqcR
  have hrev : ContinuousOn (fun t => q (-t)) (Icc (-b) (-c)) :=
    hq.comp continuous_neg.continuousOn (by
      intro t ht
      constructor <;> linarith [ht.1, ht.2, hc.1])
  have hqb : R ≤ q b := by
    by_contra hn
    apply hPb
    exact hOW (hR (subset_closure (show P b ∈ ball x R from lt_of_not_ge hn)))
  obtain ⟨z, hz, hzc, hqz, houtrev⟩ := s16_last_outer_level_before
    (show -b ≤ -c by linarith) hrev
    (by simpa only [neg_neg] using hqb) (by simpa only [neg_neg] using hqcR)
  let t₀ := -z
  have hct₀ : c ≤ t₀ := by dsimp [t₀]; linarith [hz.2]
  have ht₀b : t₀ ≤ b := by dsimp [t₀]; linarith [hz.1]
  have hqt₀ : q t₀ = R := hqz
  have hout (t : ℝ) (ht : t ∈ Icc c t₀) : q t ≤ R := by
    have hn : -t ∈ Icc z (-c) := by dsimp [t₀] at ht; constructor <;> linarith [ht.1, ht.2]
    simpa only [neg_neg] using houtrev (-t) hn
  have hs₀a : a ≤ s₀ := hr.1.trans hs₀.1
  have hsinW : MapsTo P (Icc s₀ c) W := by
    intro t ht
    exact hOW (hR (show P t ∈ closure (ball x R) by
      rw [closure_ball x (hρ.trans hρR).ne']
      exact hinc t ht))
  have htoutW : MapsTo P (Icc c t₀) W := by
    intro t ht
    exact hOW (hR (show P t ∈ closure (ball x R) by
      rw [closure_ball x (hρ.trans hρR).ne']
      exact hout t ht))
  have hEbound {s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
      (hPW : MapsTo P (Icc s t) W) : E.len P s t ≤ ENNReal.ofReal (C * A / lam) := by
    exact s16_local_arm_bound D E hC hlam hED w P hst
      (fun u hu => hw (P u) (hPW hu))
      ((D.weightedLen_le_weightedVisitSpan w has hst htb hPW).trans hspan)
  have hsE : E.len P s₀ c ≤ ENNReal.ofReal (C * A / lam) :=
    hEbound hs₀a hs₀.2 hcb hsinW
  have htE : E.len P c t₀ ≤ ENNReal.ofReal (C * A / lam) :=
    hEbound hc.1 hct₀ ht₀b htoutW
  have hsi : Icc s₀ c ⊆ Icc a b := Icc_subset_Icc hs₀a hcb
  have hti : Icc c t₀ ⊆ Icc a b := Icc_subset_Icc hc.1 ht₀b
  obtain ⟨s, hs, Qs, as_, bs, hQs, hQsc, hQsO, hQsA, hQsB, hQsL⟩ :=
    hcontact P s₀ c ⟨hs₀.2, hP.2.mono hsi⟩ (hPc.mono hsi)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsE) hsE
      ⟨c, right_mem_Icc.mpr hs₀.2, hPρ⟩
      ⟨s₀, left_mem_Icc.mpr hs₀.2, by change ¬ q s₀ < R; rw [hqs₀]; exact lt_irrefl _⟩
  obtain ⟨t, ht, Qt, at_, bt, hQt, hQtc, hQtO, hQtA, hQtB, hQtL⟩ :=
    hcontact P c t₀ ⟨hct₀, hP.2.mono hti⟩ (hPc.mono hti)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top htE) htE
      ⟨c, left_mem_Icc.mpr hct₀, hPρ⟩
      ⟨t₀, right_mem_Icc.mpr hct₀, by change ¬ q t₀ < R; rw [hqt₀]; exact lt_irrefl _⟩
  have hsO : P s ∈ O := by rw [← hQsB]; exact hQsO (right_mem_Icc.mpr hQs.1)
  have htO : P t ∈ O := by rw [← hQtB]; exact hQtO (right_mem_Icc.mpr hQt.1)
  exact ⟨s, t, hs₀.1.trans hs.1, hs.2, ht.1, ht.2.trans ht₀b, hsO, htO,
    Qs, Qt, as_, bs, at_, bt, hQs, hQsc, hQsO, hQsA, hQsB, hQsL,
    hQt, hQtc, hQtO, hQtA, hQtB, hQtL⟩


/-- Construct local germ radii for a wall menu and prove actual contact
routing through that wall. The high surcharge is only assumed on the fixed
inner scalar slab outside the trigger balls. Original endpoints lie on the
strictly separated outer scalar levels; hence the selected chart's outer
ball is actually exited on the selected original subarm.

The conclusion supplies an actual original contact and its actual cheap
connector; neither is a field or a premise of the frame data. -/
theorem s16_exists_wall_contact_menu {X J : Type*} [MetricSpace X]
    (D E : ExtMetric X) (hgerm : S16BoundedPathGermAccessInput E)
    {C lam A η B aWall : ℝ} (hC : 0 ≤ C) (hlam : 0 < lam)
    (hA : 0 ≤ A) (hη : 0 < η) (hB : 0 < B) (haWall : 0 < aWall)
    (hbarrier : A < B * aWall)
    (hED : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (q : X → ℝ) (W L : Set X) (hLW : L ⊆ W)
    (x : J → X) (O : J → Set X)
    (hx : ∀ j, E.Nonsingular (x j)) (hO : ∀ j, IsOpen (O j))
    (hxO : ∀ j, x j ∈ O j)
    {loOuter loWall hiWall hiOuter : ℝ}
    (hlo : loOuter < loWall) (hlevels : loWall < hiWall) (hhi : hiWall < hiOuter)
    (hOslab : ∀ j, O j ⊆ {y | q y ∈ Ioo loOuter hiOuter})
    (hsep : ∀ y ∈ L, q y = loWall → ∀ z ∈ L, q z = hiWall →
      ENNReal.ofReal aWall ≤ D (y, z)) :
    ∃ ρ R : J → ℝ,
      (∀ j, 0 < ρ j ∧ ρ j < R j ∧ closure (ball (x j) (R j)) ⊆ O j) ∧
      ∀ (w : X → ℝ) (P : ℝ → X) (a b s t : ℝ),
        D.IsCurve P a b → E.IsCurve P a b → ContinuousOn P (Icc a b) →
        ContinuousOn (q ∘ P) (Icc a b) →
        a ≤ s → s ≤ t → t ≤ b → MapsTo P (Icc s t) L →
        q (P s) = loOuter → q (P t) = hiOuter →
        (∀ y ∈ W, lam ≤ w y) →
        D.weightedVisitSpan w P a b W ≤ ENNReal.ofReal A →
        (∀ y ∈ L, q y ∈ Icc loWall hiWall →
          y ∉ ⋃ j, ball (x j) (ρ j) → B ≤ w y) →
        ∃ j : J, ∃ u ∈ Icc s t, P u ∈ O j ∧
          ∃ (Q : ℝ → X) (c d : ℝ), E.IsCurve Q c d ∧ ContinuousOn Q (Icc c d) ∧
            MapsTo Q (Icc c d) (O j) ∧ Q c = x j ∧ Q d = P u ∧
            E.len Q c d < ENNReal.ofReal η := by
  classical
  have hcapnonneg : 0 ≤ C * A / lam := div_nonneg (mul_nonneg hC hA) hlam.le
  have hg := fun j : J => hgerm (x j) (hx j) (O j) (hO j) (hxO j)
    (C * A / lam) hcapnonneg η hη
  choose ρ R hρ hρR hR hcontact using hg
  refine ⟨ρ, R, (fun j => ⟨hρ j, hρR j, hR j⟩), ?_⟩
  intro w P a b s t hPD hPE hPc hqP has hst htb hPL hqs hqt hw hspan hwall
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc has htb
  have hPW : MapsTo P (Icc s t) W := fun u hu => hLW (hPL hu)
  have hweightcap : D.weightedLen w P s t ≤ ENNReal.ofReal A :=
    (D.weightedLen_le_weightedVisitSpan w has hst htb hPW).trans hspan
  have hEcap : E.len P s t ≤ ENNReal.ofReal (C * A / lam) :=
    s16_local_arm_bound D E hC hlam hED w P hst
      (fun u hu => hw (P u) (hPW hu)) hweightcap
  obtain ⟨r, hr, hPr⟩ := s16_complete_slab_traversal_hits_trigger D
    ⟨hst, hPD.2.mono hsub⟩ (hqP.mono hsub) hPL hlevels
    (by rw [hqs]; exact hlo.le) (by rw [hqt]; exact hhi.le)
    hsep hwall hB haWall hbarrier hweightcap
  obtain ⟨j, hj⟩ := mem_iUnion.mp hPr
  have hsexit : P s ∉ ball (x j) (R j) := by
    intro hsin
    have hineq := (hOslab j (hR j (subset_closure hsin))).1
    rw [hqs] at hineq
    exact lt_irrefl _ hineq
  obtain ⟨u, hu, Q, c, d, hQ, hQc, hQO, hQA, hQB, hQL⟩ :=
    hcontact j P s t ⟨hst, hPE.2.mono hsub⟩ (hPc.mono hsub)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hEcap) hEcap
      ⟨r, hr, hj⟩ ⟨s, left_mem_Icc.mpr hst, hsexit⟩
  have huO : P u ∈ O j := by rw [← hQB]; exact hQO (right_mem_Icc.mpr hQ.1)
  exact ⟨j, u, hu, huO, Q, c, d, hQ, hQc, hQO, hQA, hQB, hQL⟩


private theorem s16_ordered_expanded_slabs {u v : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hcompat : ∀ r ∈ Icc a b, -1 < v r → u r = 1)
    (hstart : u a = -1 ∧ v a = -1) (hend : u b = 1 ∧ v b = 1) :
    ∃ su tu sv tv : ℝ, a ≤ su ∧ su < tu ∧ tu < sv ∧ sv < tv ∧ tv ≤ b ∧
      u su = -(3 / 4) ∧ u tu = 3 / 4 ∧ v sv = -(3 / 4) ∧ v tv = 3 / 4 := by
  obtain ⟨m, hm, hvm⟩ := intermediate_value_Icc hab hv
    (show (-(3 / 4) : ℝ) ∈ Icc (v a) (v b) by
      rw [hstart.2, hend.2]
      constructor <;> norm_num)
  have hum : u m = 1 := hcompat m hm (by rw [hvm]; norm_num)
  obtain ⟨su, tu, hsu, htu, hust, hus, hut, _, _, _⟩ :=
    s16_exists_last_lower_first_upper hm.1 (hu.mono (Icc_subset_Icc le_rfl hm.2))
      (by norm_num : (-(3 / 4) : ℝ) < 3 / 4)
      (by rw [hstart.1]; norm_num) (by rw [hum]; norm_num)
  obtain ⟨sv, tv, hsv, htv, hvst, hvs, hvt, _, _, _⟩ :=
    s16_exists_last_lower_first_upper hm.2 (hv.mono (Icc_subset_Icc hm.1 le_rfl))
      (by norm_num : (-(3 / 4) : ℝ) < 3 / 4)
      hvm.le (by rw [hend.2]; norm_num)
  have htum : tu < m := lt_of_le_of_ne htu.2 (by
    intro heq
    have hbad : (3 / 4 : ℝ) = 1 := by rw [← hut, heq, hum]
    norm_num at hbad)
  exact ⟨su, tu, sv, tv, hsu.1, hust, htum.trans_le hsv.1, hvst, htv.2,
    hus, hut, hvs, hvt⟩

/-- SV-16.12, actual ordered cut routing. The two finite menus are constructed
from Lemma 13.12. The fixed high walls occupy the `[-1/2,1/2]` slabs;
chart buffers lie strictly inside the expanded `(-3/4,3/4)` slabs. Compatible
coordinates force two disjoint expanded original traversal intervals. Each
then pays the high wall or hits a trigger and yields an actual germ contact.
The resulting original contact interval stays in `U` and has the prescribed
strict original-`D` endpoint lower test.

This is an actual path theorem, not a hypothesized ordered-contact contract.
Gate-to-sign implications are literal finite geometry supplied by SV-16.8.
-/
theorem s16_exists_actual_ordered_cut_routing {X Ju Jv : Type*} [MetricSpace X]
    (D E : ExtMetric X) (hgerm : S16BoundedPathGermAccessInput E)
    {C lam A η B aWall cutLower : ℝ} (hC : 0 ≤ C) (hlam : 0 < lam)
    (hA : 0 ≤ A) (hη : 0 < η) (hB : 0 < B) (haWall : 0 < aWall)
    (hbarrier : A < B * aWall)
    (hED : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (u v : X → ℝ) (W U L : Set X) (hLW : L ⊆ W) (hLU : L ⊆ U)
    (hcompat : ∀ y, -1 < v y → u y = 1)
    (xu : Ju → X) (xv : Jv → X) (Ou : Ju → Set X) (Ov : Jv → Set X)
    (hxu : ∀ j, E.Nonsingular (xu j)) (hxv : ∀ j, E.Nonsingular (xv j))
    (hOu : ∀ j, IsOpen (Ou j)) (hOv : ∀ j, IsOpen (Ov j))
    (hxuO : ∀ j, xu j ∈ Ou j) (hxvO : ∀ j, xv j ∈ Ov j)
    (hOuslab : ∀ j, Ou j ⊆ {y | u y ∈ Ioo (-(3 / 4)) (3 / 4)})
    (hOvslab : ∀ j, Ov j ⊆ {y | v y ∈ Ioo (-(3 / 4)) (3 / 4)})
    (hsepu : ∀ y ∈ L, u y = -(1 / 2) → ∀ z ∈ L, u z = 1 / 2 →
      ENNReal.ofReal aWall ≤ D (y, z))
    (hsepv : ∀ y ∈ L, v y = -(1 / 2) → ∀ z ∈ L, v z = 1 / 2 →
      ENNReal.ofReal aWall ≤ D (y, z))
    (hcutLower : ∀ j k, ∀ y ∈ Ou j, ∀ z ∈ Ov k, ENNReal.ofReal cutLower < D (y, z)) :
    ∃ (ρu Ru : Ju → ℝ) (ρv Rv : Jv → ℝ),
      (∀ j, 0 < ρu j ∧ ρu j < Ru j ∧ closure (ball (xu j) (Ru j)) ⊆ Ou j) ∧
      (∀ j, 0 < ρv j ∧ ρv j < Rv j ∧ closure (ball (xv j) (Rv j)) ⊆ Ov j) ∧
      ∀ (w : X → ℝ) (P : ℝ → X) (a b s t : ℝ),
        D.IsCurve P a b → E.IsCurve P a b → ContinuousOn P (Icc a b) →
        ContinuousOn (u ∘ P) (Icc a b) → ContinuousOn (v ∘ P) (Icc a b) →
        a ≤ s → s ≤ t → t ≤ b → MapsTo P (Icc s t) L →
        (u (P s) = -1 ∧ v (P s) = -1) → (u (P t) = 1 ∧ v (P t) = 1) →
        (∀ y ∈ W, lam ≤ w y) →
        D.weightedVisitSpan w P a b W ≤ ENNReal.ofReal A →
        (∀ y ∈ L, u y ∈ Icc (-(1 / 2)) (1 / 2) →
          y ∉ ⋃ j, ball (xu j) (ρu j) → B ≤ w y) →
        (∀ y ∈ L, v y ∈ Icc (-(1 / 2)) (1 / 2) →
          y ∉ ⋃ j, ball (xv j) (ρv j) → B ≤ w y) →
        ∃ j k, ∃ p q : ℝ, s ≤ p ∧ p < q ∧ q ≤ t ∧ P p ∈ Ou j ∧ P q ∈ Ov k ∧
          MapsTo P (Icc p q) (U ∩ W) ∧ ENNReal.ofReal cutLower < D (P p, P q) ∧
          ∃ (Qp Qq : ℝ → X) (ap bp aq bq : ℝ),
            E.IsCurve Qp ap bp ∧ ContinuousOn Qp (Icc ap bp) ∧ MapsTo Qp (Icc ap bp) (Ou j) ∧
            Qp ap = xu j ∧ Qp bp = P p ∧ E.len Qp ap bp < ENNReal.ofReal η ∧
            E.IsCurve Qq aq bq ∧ ContinuousOn Qq (Icc aq bq) ∧ MapsTo Qq (Icc aq bq) (Ov k) ∧
            Qq aq = xv k ∧ Qq bq = P q ∧ E.len Qq aq bq < ENNReal.ofReal η := by
  obtain ⟨ρu, Ru, hgu, hrouteu⟩ := s16_exists_wall_contact_menu D E hgerm
    hC hlam hA hη hB haWall hbarrier hED u W L hLW xu Ou hxu hOu hxuO
    (by norm_num : (-(3 / 4) : ℝ) < -(1 / 2))
    (by norm_num : (-(1 / 2) : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 3 / 4) hOuslab hsepu
  obtain ⟨ρv, Rv, hgv, hroutev⟩ := s16_exists_wall_contact_menu D E hgerm
    hC hlam hA hη hB haWall hbarrier hED v W L hLW xv Ov hxv hOv hxvO
    (by norm_num : (-(3 / 4) : ℝ) < -(1 / 2))
    (by norm_num : (-(1 / 2) : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 3 / 4) hOvslab hsepv
  refine ⟨ρu, Ru, ρv, Rv, hgu, hgv, ?_⟩
  intro w P a b s t hPD hPE hPc huP hvP has hst htb hPL hstart hend hw hspan hwu hwv
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc has htb
  obtain ⟨su, tu, sv, tv, hssu, hsutu, htusv, hsvtv, htvt, husu, hutu, hvsv, hvtv⟩ :=
    s16_ordered_expanded_slabs hst (huP.mono hsub) (hvP.mono hsub)
      (fun r _ hr => hcompat (P r) hr) hstart hend
  have htub : tu ≤ b := (htusv.le.trans (hsvtv.le.trans htvt)).trans htb
  have hsvA : a ≤ sv := has.trans (hssu.trans (hsutu.le.trans htusv.le))
  obtain ⟨j, p, hp, hpO, Qp, ap, bp, hQp, hQpc, hQpO, hQpA, hQpB, hQpL⟩ :=
    hrouteu w P a b su tu hPD hPE hPc huP (has.trans hssu) hsutu.le htub
      (hPL.mono_left (Icc_subset_Icc hssu (htusv.le.trans (hsvtv.le.trans htvt))))
      husu hutu hw hspan hwu
  obtain ⟨k, q, hq, hqO, Qq, aq, bq, hQq, hQqc, hQqO, hQqA, hQqB, hQqL⟩ :=
    hroutev w P a b sv tv hPD hPE hPc hvP hsvA hsvtv.le (htvt.trans htb)
      (hPL.mono_left (Icc_subset_Icc (hssu.trans (hsutu.le.trans htusv.le)) htvt))
      hvsv hvtv hw hspan hwv
  have hsp : s ≤ p := hssu.trans hp.1
  have hqt : q ≤ t := hq.2.trans htvt
  have hpq : p < q := (hp.2.trans_lt htusv).trans_le hq.1
  have hPU : MapsTo P (Icc p q) (U ∩ W) := fun r hr =>
    ⟨hLU (hPL (Icc_subset_Icc hsp hqt hr)), hLW (hPL (Icc_subset_Icc hsp hqt hr))⟩
  exact ⟨j, k, p, q, hsp, hpq, hqt, hpO, hqO, hPU, hcutLower j k _ hpO _ hqO,
    Qp, Qq, ap, bp, aq, bq, hQp, hQpc, hQpO, hQpA, hQpB, hQpL,
    hQq, hQqc, hQqO, hQqA, hQqB, hQqL⟩


/-- The closed body excursion surrounding a visit to the inner body. Its
endpoints are actual outer-level hits and its whole original interval is in
the compact outer sublevel body. Endpoints outside `W` force both hits. -/
theorem s16_exists_body_excursion {X : Type*} {P : ℝ → X} {q : X → ℝ}
    {a b c r₀ r₃ : ℝ} {W : Set X} (hc : c ∈ Icc a b)
    (hq : ContinuousOn (q ∘ P) (Icc a b)) (hlevels : r₀ < r₃)
    (hbodyW : {y | q y ≤ r₃} ⊆ W) (hPa : P a ∉ W) (hPb : P b ∉ W)
    (hinner : q (P c) ≤ r₀) :
    ∃ l r : ℝ, a ≤ l ∧ l < c ∧ c < r ∧ r ≤ b ∧
      q (P l) = r₃ ∧ q (P r) = r₃ ∧ MapsTo P (Icc l r) {y | q y ≤ r₃} := by
  have hqa : r₃ ≤ q (P a) := by
    by_contra hn
    exact hPa (hbodyW (le_of_lt (lt_of_not_ge hn)))
  have hqb : r₃ ≤ q (P b) := by
    by_contra hn
    exact hPb (hbodyW (le_of_lt (lt_of_not_ge hn)))
  have hqc : q (P c) < r₃ := hinner.trans_lt hlevels
  obtain ⟨l, hl, hlc, hql, hin⟩ := s16_last_outer_level_before hc.1
    (hq.mono (Icc_subset_Icc le_rfl hc.2)) hqa hqc
  have hrev : ContinuousOn (fun t => q (P (-t))) (Icc (-b) (-c)) :=
    hq.comp continuous_neg.continuousOn (by
      intro t ht
      constructor <;> linarith [ht.1, ht.2, hc.1])
  obtain ⟨z, hz, hzc, hqz, hout⟩ := s16_last_outer_level_before
    (show -b ≤ -c by linarith [hc.2]) hrev
    (by simpa only [neg_neg] using hqb) (by simpa only [neg_neg] using hqc)
  refine ⟨l, -z, hl.1, hlc, by linarith, by linarith [hz.1], hql, hqz, ?_⟩
  intro t ht
  rcases le_total t c with htc | hct
  · exact hin t ⟨ht.1, htc⟩
  · have hn : -t ∈ Icc z (-c) := by constructor <;> linarith [ht.2]
    change q (P t) ≤ r₃
    simpa only [neg_neg] using hout (-t) hn

/-- Actual incoming and outgoing leaf-chart contacts around every inner-body
visit. This constructs the full outer body excursion from endpoints outside
`W`, forces both wall traversals into finite germ menus, and obtains actual
original contacts with actual cheap access paths before and after the visit.
The whole bracket lies in the outer body, so later cut routing can be applied
without adding a confinement hypothesis on that bracket.

The two menus are refined separately before the smooth tube is chosen; the
weight assumptions mean its outer-wall discount holes lie in both recorded
trigger covers. They are pointwise wall conditions, not routing fields. -/
theorem s16_exists_body_gate_contact_menus {X J : Type*} [MetricSpace X]
    (D E : ExtMetric X) (hgerm : S16BoundedPathGermAccessInput E)
    {C lam A η B aWall r₀ r₁ r₂ r₃ : ℝ}
    (hC : 0 ≤ C) (hlam : 0 < lam) (hA : 0 ≤ A) (hη : 0 < η)
    (hB : 0 < B) (haWall : 0 < aWall) (hbarrier : A < B * aWall)
    (hED : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (q : X → ℝ) (W : Set X) (hbodyW : {y | q y ≤ r₃} ⊆ W)
    (x : J → X) (O : J → Set X)
    (hx : ∀ j, E.Nonsingular (x j)) (hO : ∀ j, IsOpen (O j))
    (hxO : ∀ j, x j ∈ O j) (hOslab : ∀ j, O j ⊆ {y | q y ∈ Ioo r₀ r₃})
    (h₀₁ : r₀ < r₁) (h₁₂ : r₁ < r₂) (h₂₃ : r₂ < r₃)
    (hsep : ∀ y, q y ≤ r₃ → q y = r₁ → ∀ z, q z ≤ r₃ → q z = r₂ →
      ENNReal.ofReal aWall ≤ D (y, z)) :
    ∃ (ρin Rin ρout Rout : J → ℝ),
      (∀ j, 0 < ρin j ∧ ρin j < Rin j ∧ closure (ball (x j) (Rin j)) ⊆ O j) ∧
      (∀ j, 0 < ρout j ∧ ρout j < Rout j ∧ closure (ball (x j) (Rout j)) ⊆ O j) ∧
      ∀ (w : X → ℝ) (P : ℝ → X) (a b c : ℝ),
        D.IsCurve P a b → E.IsCurve P a b → ContinuousOn P (Icc a b) →
        ContinuousOn (q ∘ P) (Icc a b) → c ∈ Icc a b →
        P a ∉ W → P b ∉ W → q (P c) ≤ r₀ →
        (∀ y ∈ W, lam ≤ w y) →
        D.weightedVisitSpan w P a b W ≤ ENNReal.ofReal A →
        (∀ y, q y ≤ r₃ → q y ∈ Icc r₁ r₂ →
          y ∉ ⋃ j, ball (x j) (ρin j) → B ≤ w y) →
        (∀ y, q y ≤ r₃ → q y ∈ Icc r₁ r₂ →
          y ∉ ⋃ j, ball (x j) (ρout j) → B ≤ w y) →
        ∃ j k, ∃ s t : ℝ, a ≤ s ∧ s ≤ c ∧ c ≤ t ∧ t ≤ b ∧
          P s ∈ O j ∧ P t ∈ O k ∧ MapsTo P (Icc s t) {y | q y ≤ r₃} ∧
          ∃ (Qs Qt : ℝ → X) (as_ bs at_ bt : ℝ),
            E.IsCurve Qs as_ bs ∧ ContinuousOn Qs (Icc as_ bs) ∧ MapsTo Qs (Icc as_ bs) (O j) ∧
            Qs as_ = x j ∧ Qs bs = P s ∧ E.len Qs as_ bs < ENNReal.ofReal η ∧
            E.IsCurve Qt at_ bt ∧ ContinuousOn Qt (Icc at_ bt) ∧ MapsTo Qt (Icc at_ bt) (O k) ∧
            Qt at_ = x k ∧ Qt bt = P t ∧ E.len Qt at_ bt < ENNReal.ofReal η := by
  have hnegsep : ∀ y ∈ {y | q y ≤ r₃}, -q y = -r₂ →
      ∀ z ∈ {y | q y ≤ r₃}, -q z = -r₁ → ENNReal.ofReal aWall ≤ D (y, z) := by
    intro y hy hqy z hz hqz
    rw [D.comm]
    exact hsep z hz (by linarith) y hy (by linarith)
  obtain ⟨ρin, Rin, hgin, hroutein⟩ := s16_exists_wall_contact_menu D E hgerm
    hC hlam hA hη hB haWall hbarrier hED (fun y => -q y) W {y | q y ≤ r₃} hbodyW
    x O hx hO hxO (by linarith : -r₃ < -r₂) (by linarith : -r₂ < -r₁)
    (by linarith : -r₁ < -r₀) (fun j y hy => by
      have h := hOslab j hy
      constructor <;> linarith [h.1, h.2]) hnegsep
  obtain ⟨ρout, Rout, hgout, hrouteout⟩ := s16_exists_wall_contact_menu D E hgerm
    hC hlam hA hη hB haWall hbarrier hED q W {y | q y ≤ r₃} hbodyW
    x O hx hO hxO h₀₁ h₁₂ h₂₃ hOslab hsep
  refine ⟨ρin, Rin, ρout, Rout, hgin, hgout, ?_⟩
  intro w P a b c hPD hPE hPc hqP hc hPa hPb hinner hw hspan hwin hwout
  obtain ⟨l, r, hal, hlc, hcr, hrb, hql, hqr, hPL⟩ :=
    s16_exists_body_excursion hc hqP (h₀₁.trans (h₁₂.trans h₂₃)) hbodyW hPa hPb hinner
  obtain ⟨d, hd, hqd⟩ := intermediate_value_Icc' hlc.le
    (hqP.mono (Icc_subset_Icc hal hc.2)) ⟨hinner, by change r₀ ≤ q (P l); rw [hql]; exact (h₀₁.trans (h₁₂.trans h₂₃)).le⟩
  obtain ⟨e, he, hqe⟩ := intermediate_value_Icc hcr.le
    (hqP.mono (Icc_subset_Icc hc.1 hrb)) ⟨hinner, by change r₀ ≤ q (P r); rw [hqr]; exact (h₀₁.trans (h₁₂.trans h₂₃)).le⟩
  have hld : Icc l d ⊆ Icc l r := Icc_subset_Icc le_rfl (hd.2.trans hcr.le)
  have her : Icc e r ⊆ Icc l r := Icc_subset_Icc (hlc.le.trans he.1) le_rfl
  obtain ⟨j, s, hs, hsO, Qs, as_, bs, hQs, hQsc, hQsO, hQsA, hQsB, hQsL⟩ :=
    hroutein w P a b l d hPD hPE hPc hqP.neg hal hd.1 (hd.2.trans hc.2)
      (hPL.mono_left hld) (congrArg Neg.neg hql) (congrArg Neg.neg hqd) hw hspan
      (fun y hy hyslab hyholes => hwin y hy
        ⟨by linarith [hyslab.2], by linarith [hyslab.1]⟩ hyholes)
  obtain ⟨k, t, ht, htO, Qt, at_, bt, hQt, hQtc, hQtO, hQtA, hQtB, hQtL⟩ :=
    hrouteout w P a b e r hPD hPE hPc hqP (hc.1.trans he.1) he.2 hrb
      (hPL.mono_left her) hqe hqr hw hspan hwout
  have has : a ≤ s := hal.trans hs.1
  have hsc : s ≤ c := hs.2.trans hd.2
  have hct : c ≤ t := he.1.trans ht.1
  have htb : t ≤ b := ht.2.trans hrb
  have hbracket : MapsTo P (Icc s t) {y | q y ≤ r₃} :=
    hPL.mono_left (Icc_subset_Icc hs.1 ht.2)
  exact ⟨j, k, s, t, has, hsc, hct, htb, hsO, htO, hbracket,
    Qs, Qt, as_, bs, at_, bt, hQs, hQsc, hQsO, hQsA, hQsB, hQsL,
    hQt, hQtc, hQtO, hQtA, hQtB, hQtL⟩


/-- Literal finite cut-frame geometry. All fields describe spatial sets,
continuous scalar coordinates, anchor points, buffers, incidence signs, or
fixed endpoint distance tests. No field asserts any path-routing conclusion. -/
structure S16CutFrameGeometry {X I Ju Jv : Type*} [MetricSpace X]
    (D E : ExtMetric X) (L U W : Set X) (aWall : ℝ) (cutLower : I → ℝ) where
  gate : I → Set X
  open_gate : ∀ i, IsOpen (gate i)
  compact_gate : ∀ i, IsCompact (closure (gate i))
  gate_buffer : ∀ i, closure (gate i) ⊆ U ∩ W
  gateDisjoint : Pairwise (fun i j => Disjoint (gate i) (gate j))
  u : I → X → ℝ
  v : I → X → ℝ
  range_u : ∀ i x, u i x ∈ Icc (-1) 1
  range_v : ∀ i x, v i x ∈ Icc (-1) 1
  continuous_u : ∀ i, Continuous (u i)
  continuous_v : ∀ i, Continuous (v i)
  compatible : ∀ i x, (u i x < 1 → v i x = -1) ∧ (-1 < v i x → u i x = 1)
  leafSigns : ∀ i x, x ∈ gate i → u i x = -1 ∧ v i x = -1
  centralSigns : ∀ i j, i ≠ j → ∀ x ∈ gate j, u i x = 1 ∧ v i x = 1
  xu : I → Ju → X
  xv : I → Jv → X
  Ou : I → Ju → Set X
  Ov : I → Jv → Set X
  nonsingular_xu : ∀ i j, E.Nonsingular (xu i j)
  nonsingular_xv : ∀ i j, E.Nonsingular (xv i j)
  open_Ou : ∀ i j, IsOpen (Ou i j)
  open_Ov : ∀ i j, IsOpen (Ov i j)
  compact_Ou : ∀ i j, IsCompact (closure (Ou i j))
  compact_Ov : ∀ i j, IsCompact (closure (Ov i j))
  Ou_buffer : ∀ i j, closure (Ou i j) ⊆ U ∩ W
  Ov_buffer : ∀ i j, closure (Ov i j) ⊆ U ∩ W
  positive_cutLower : ∀ i, 0 < cutLower i
  xu_mem : ∀ i j, xu i j ∈ Ou i j
  xv_mem : ∀ i j, xv i j ∈ Ov i j
  Ou_slab : ∀ i j, Ou i j ⊆ {x | u i x ∈ Ioo (-(3 / 4)) (3 / 4)}
  Ov_slab : ∀ i j, Ov i j ⊆ {x | v i x ∈ Ioo (-(3 / 4)) (3 / 4)}
  lower_u : ∀ i x, x ∈ L → u i x = -(1 / 2) → ∀ y ∈ L, u i y = 1 / 2 →
    ENNReal.ofReal aWall ≤ D (x, y)
  lower_v : ∀ i x, x ∈ L → v i x = -(1 / 2) → ∀ y ∈ L, v i y = 1 / 2 →
    ENNReal.ofReal aWall ≤ D (x, y)
  cutLowerTest : ∀ i j k, ∀ x ∈ Ou i j, ∀ y ∈ Ov i k,
    ENNReal.ofReal (cutLower i) < D (x, y)
  body_U : L ⊆ U
  body_W : L ⊆ W

/-- The literal ordered-contact pattern of SV-16.12.2: actual original
points, original `U` confinement, a strict original-distance test, and two
actual cheap connector paths to the recorded cut anchors. -/
def S16ActualCutPattern {X I Ju Jv : Type*} [MetricSpace X]
    {D E : ExtMetric X} {L U W : Set X} {aWall : ℝ} {cutLower : I → ℝ}
    (F : S16CutFrameGeometry (I := I) (Ju := Ju) (Jv := Jv) D E L U W aWall cutLower)
    (η : ℝ) (P : ℝ → X) (a b : ℝ) : Prop :=
  ∃ i j k, ∃ s t : ℝ, s ∈ Icc a b ∧ t ∈ Icc a b ∧ s < t ∧
    P s ∈ F.Ou i j ∧ P t ∈ F.Ov i k ∧ MapsTo P (Icc s t) (U ∩ W) ∧
    ENNReal.ofReal (cutLower i) < D (P s, P t) ∧
    ∃ (Qs Qt : ℝ → X) (as_ bs at_ bt : ℝ),
      E.IsCurve Qs as_ bs ∧ ContinuousOn Qs (Icc as_ bs) ∧ MapsTo Qs (Icc as_ bs) (F.Ou i j) ∧
      Qs as_ = F.xu i j ∧ Qs bs = P s ∧ E.len Qs as_ bs < ENNReal.ofReal η ∧
      E.IsCurve Qt at_ bt ∧ ContinuousOn Qt (Icc at_ bt) ∧ MapsTo Qt (Icc at_ bt) (F.Ov i k) ∧
      Qt at_ = F.xv i k ∧ Qt bt = P t ∧ E.len Qt at_ bt < ENNReal.ofReal η

/-- SV-16.12 inactive-frame routing and the fresh retained-start invariant.
Construct the cut charts from the exact upstream germ theorem. Absence of
an actual ordered cut pattern then forces equal labels on any original
body-confined interval between gate contacts. For an existing same-gate
bracket of an inner visit, every earlier retained start which is initial
or lies in another gate precedes that bracket's incoming contact.

The restriction on retained starts is essential: an arbitrary point in the
inner body outside the gate need not have a new gate contact before a later
inner-body visit. Greedy restoration starts are initial or actual contacts
in an already charged, different gate, which is exactly the proved case. -/
theorem s16_inactive_frame_gate_labels_and_freshness
    {X I Ju Jv : Type*} [MetricSpace X] (D E : ExtMetric X)
    {L U W : Set X} {C lam A η B aWall : ℝ} {cutLower : I → ℝ}
    (F : S16CutFrameGeometry (I := I) (Ju := Ju) (Jv := Jv) D E L U W aWall cutLower)
    (hgerm : S16BoundedPathGermAccessInput E)
    (hC : 0 ≤ C) (hlam : 0 < lam) (hA : 0 ≤ A) (hη : 0 < η)
    (hB : 0 < B) (haWall : 0 < aWall) (hbarrier : A < B * aWall)
    (hED : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y)) :
    ∃ (ρu Ru : I → Ju → ℝ) (ρv Rv : I → Jv → ℝ),
      (∀ i j, 0 < ρu i j ∧ ρu i j < Ru i j ∧ closure (ball (F.xu i j) (Ru i j)) ⊆ F.Ou i j) ∧
      (∀ i j, 0 < ρv i j ∧ ρv i j < Rv i j ∧ closure (ball (F.xv i j) (Rv i j)) ⊆ F.Ov i j) ∧
      ∀ (w : X → ℝ) (P : ℝ → X) (a b : ℝ),
        D.IsCurve P a b → E.IsCurve P a b → ContinuousOn P (Icc a b) →
        (∀ y ∈ W, lam ≤ w y) → D.weightedVisitSpan w P a b W ≤ ENNReal.ofReal A →
        (∀ i, ∀ y ∈ L, F.u i y ∈ Icc (-(1 / 2)) (1 / 2) →
          y ∉ ⋃ j, ball (F.xu i j) (ρu i j) → B ≤ w y) →
        (∀ i, ∀ y ∈ L, F.v i y ∈ Icc (-(1 / 2)) (1 / 2) →
          y ∉ ⋃ j, ball (F.xv i j) (ρv i j) → B ≤ w y) →
        ¬ S16ActualCutPattern F η P a b →
        (∀ (s t : ℝ) (i j : I), a ≤ s → s ≤ t → t ≤ b → MapsTo P (Icc s t) L →
          P s ∈ F.gate i → P t ∈ F.gate j → i = j) ∧
        (∀ (s c t : ℝ) (i : I), a ≤ s → s ≤ c → c ≤ t → t ≤ b →
          MapsTo P (Icc s t) L → P s ∈ F.gate i → P t ∈ F.gate i →
          ∀ r ∈ Icc a c, (r = a ∨ ∃ j, j ≠ i ∧ P r ∈ F.gate j) → r ≤ s) := by
  classical
  have hc := fun i : I => s16_exists_actual_ordered_cut_routing D E hgerm
    hC hlam hA hη hB haWall hbarrier hED (F.u i) (F.v i) W U L F.body_W F.body_U
    (fun y hy => (F.compatible i y).2 hy) (F.xu i) (F.xv i) (F.Ou i) (F.Ov i)
    (F.nonsingular_xu i) (F.nonsingular_xv i) (F.open_Ou i) (F.open_Ov i)
    (F.xu_mem i) (F.xv_mem i) (F.Ou_slab i) (F.Ov_slab i)
    (F.lower_u i) (F.lower_v i) (F.cutLowerTest i)
  choose ρu Ru ρv Rv hgu hgv hroute using hc
  refine ⟨ρu, Ru, ρv, Rv, hgu, hgv, ?_⟩
  intro w P a b hPD hPE hPc hw hspan hwu hwv hinactive
  have hsame (s t : ℝ) (i j : I) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
      (hPL : MapsTo P (Icc s t) L) (hsi : P s ∈ F.gate i) (htj : P t ∈ F.gate j) : i = j := by
    by_contra hij
    obtain ⟨k, l, p, q, hsp, hpq, hqt, hpO, hqO, hPU, htest, Qp, Qq, ap, bp, aq, bq,
      hQp, hQpc, hQpO, hQpA, hQpB, hQpL, hQq, hQqc, hQqO, hQqA, hQqB, hQqL⟩ :=
      hroute i w P a b s t hPD hPE hPc
        ((F.continuous_u i).comp_continuousOn hPc) ((F.continuous_v i).comp_continuousOn hPc)
        has hst htb hPL (F.leafSigns i _ hsi) (F.centralSigns i j hij _ htj)
        hw hspan (hwu i) (hwv i)
    apply hinactive
    exact ⟨i, k, l, p, q, ⟨has.trans hsp, (hpq.le.trans hqt).trans htb⟩,
      ⟨(has.trans hsp).trans hpq.le, hqt.trans htb⟩, hpq, hpO, hqO, hPU, htest,
      Qp, Qq, ap, bp, aq, bq, hQp, hQpc, hQpO, hQpA, hQpB, hQpL,
      hQq, hQqc, hQqO, hQqA, hQqB, hQqL⟩
  refine ⟨hsame, ?_⟩
  intro s c t i has hsc hct htb hPL hsi hti r hr hstart
  rcases hstart with heq | ⟨j, hji, hrj⟩
  · exact heq ▸ has
  · by_contra hn
    have hsr : s < r := lt_of_not_ge hn
    have hrt : r ≤ t := hr.2.trans hct
    have hji' : j = i := hsame r t j i hr.1 hrt htb
      (hPL.mono_left (Icc_subset_Icc hsr.le le_rfl)) hrj hti
    exact hji hji'


/-- Actual reserved contact times in a fixed compact spatial carrier inside
an open access buffer. The infimum is taken in that actual open internal
metric, and the original time labels are retained. -/
noncomputable def S16BufferedContactTimes {X : Type*} (E : ExtMetric X)
    (P : ℝ → X) (a b : ℝ) (U J : Set X) (hJU : J ⊆ U)
    (K : Set U) (r : ℝ≥0∞) : Set ℝ :=
  Subtype.val '' {t : Icc a b | ∃ ht : P t ∈ J,
    ∃ x ∈ K, E.internal U (⟨P t, hJU ht⟩, x) ≤ r}

/-- Compactness of the exact original reserved contact-time set, using the
named intrinsic lower-semicontinuity input on the actual buffer. -/
theorem s16_buffered_contact_times_compact {X : Type*} [TopologicalSpace X] [T2Space X]
    (E : ExtMetric X) (hls : S16InternalLowerSemicontinuityInput E)
    {P : ℝ → X} {a b : ℝ} (hP : ContinuousOn P (Icc a b))
    (U J : Set X) (hU : IsOpen U) (hJ : IsCompact J) (hJU : J ⊆ U)
    (K : Set U) (hK : IsCompact K) (r : ℝ≥0∞) :
    IsCompact (S16BufferedContactTimes E P a b U J hJU K r) ∧
      S16BufferedContactTimes E P a b U J hJU K r ⊆ Icc a b := by
  let Q : C(Icc a b, X) := ⟨fun t => P t, hP.domRestrict⟩
  have hcompact := s16_compact_buffered_access_times E Q U hJ hJU hK (hls U hU) r
  constructor
  · exact hcompact.image continuous_subtype_val
  · rintro t ⟨s, _, rfl⟩
    exact s.property

/-- A contact's spatial carrier gives its actual gate label. -/
theorem s16_buffered_contact_times_in_gate {X : Type*} (E : ExtMetric X)
    (P : ℝ → X) (a b : ℝ) (U J G : Set X) (hJU : J ⊆ U)
    (K : Set U) (r : ℝ≥0∞) (hJG : J ⊆ G) :
    ∀ t ∈ S16BufferedContactTimes E P a b U J hJU K r, P t ∈ G := by
  rintro t ⟨s, ⟨hs, _, _, _⟩, rfl⟩
  exact hJG hs

/-- An actual connector with reserved cost puts its actual original endpoint
in the closed contact-time constraint. This is the bridge from all the
constructed frame paths above to the compact sets used by finite restoration. -/
theorem s16_actual_path_mem_buffered_contacts {X : Type*} (E : ExtMetric X)
    {P : ℝ → X} {a b t c d : ℝ} (ht : t ∈ Icc a b)
    (U J : Set X) (hJU : J ⊆ U) (K : Set U) {r : ℝ≥0∞}
    (hx : P t ∈ J) (z : U) (hz : z ∈ K) (Q : ℝ → X)
    (hQ : E.IsCurve Q c d) (hQU : MapsTo Q (Icc c d) U)
    (hQa : Q c = z) (hQb : Q d = P t) (hQL : E.len Q c d ≤ r) :
    t ∈ S16BufferedContactTimes E P a b U J hJU K r := by
  refine ⟨⟨t, ht⟩, ⟨hx, z, hz, ?_⟩, rfl⟩
  have hi := E.internal_le_len U hQ hQU
  have heqa : (⟨Q c, hQU (left_mem_Icc.mpr hQ.1)⟩ : U) = z := Subtype.ext hQa
  have heqb : (⟨Q d, hQU (right_mem_Icc.mpr hQ.1)⟩ : U) = ⟨P t, hJU hx⟩ := Subtype.ext hQb
  rw [heqa, heqb, E.internal_comm] at hi
  exact hi.trans hQL


/-- Full original-time carrier labeling for a fixed spatial frame (SV-16.12).
All germ menus are constructed from the exact upstream access theorem.
Their radii are fixed before the tested weight and original path. The weight
has only pointwise high-wall conditions; no route conclusion is assumed.

The resulting reserved contact-time sets are compact, lie in their disjoint
actual gates, and give the future/fresh-past interface for finite restoration.
Every original carrier visit is labeled. Freshness holds from the initial
original time or a contact in another gate, exactly as required by the
retained-original-time greedy ledger.
-/
theorem s16_frame_carrier_contact_labels
    {X I Jg Ju Jv : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype I] [Fintype Jg]
    (D E : ExtMetric X) {L U W : Set X} {C lam A η B aWall r₀ r₁ r₂ r₃ : ℝ} {cutLower : I → ℝ}
    (F : S16CutFrameGeometry (I := I) (Ju := Ju) (Jv := Jv) D E L U W aWall cutLower)
    (hgerm : S16BoundedPathGermAccessInput E) (hls : S16InternalLowerSemicontinuityInput E)
    (hC : 0 ≤ C) (hlam : 0 < lam) (hA : 0 ≤ A) (hη : 0 < η)
    (hB : 0 < B) (haWall : 0 < aWall) (hbarrier : A < B * aWall)
    (hED : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (q : X → ℝ) (hq : Continuous q) (hL : L = {y | q y ≤ r₃})
    (h₀₁ : r₀ < r₁) (h₁₂ : r₁ < r₂) (h₂₃ : r₂ < r₃)
    (label : Jg → I) (x : Jg → X) (O : Jg → Set X)
    (hx : ∀ j, E.Nonsingular (x j)) (hO : ∀ j, IsOpen (O j))
    (hxO : ∀ j, x j ∈ O j) (hOcompact : ∀ j, IsCompact (closure (O j)))
    (hOgate : ∀ j, closure (O j) ⊆ F.gate (label j))
    (hOslab : ∀ j, O j ⊆ {y | q y ∈ Ioo r₀ r₃})
    (hsep : ∀ y, q y ≤ r₃ → q y = r₁ → ∀ z, q z ≤ r₃ → q z = r₂ →
      ENNReal.ofReal aWall ≤ D (y, z)) :
    ∃ (ρin Rin ρout Rout ρfresh Rfresh : Jg → ℝ)
      (ρu Ru : I → Ju → ℝ) (ρv Rv : I → Jv → ℝ),
      (∀ j, 0 < ρin j ∧ ρin j < Rin j ∧ closure (ball (x j) (Rin j)) ⊆ O j) ∧
      (∀ j, 0 < ρout j ∧ ρout j < Rout j ∧ closure (ball (x j) (Rout j)) ⊆ O j) ∧
      (∀ j, 0 < ρfresh j ∧ ρfresh j < Rfresh j ∧ closure (ball (x j) (Rfresh j)) ⊆ O j) ∧
      (∀ i j, 0 < ρu i j ∧ ρu i j < Ru i j ∧ closure (ball (F.xu i j) (Ru i j)) ⊆ F.Ou i j) ∧
      (∀ i j, 0 < ρv i j ∧ ρv i j < Rv i j ∧ closure (ball (F.xv i j) (Rv i j)) ⊆ F.Ov i j) ∧
      ∀ (w : X → ℝ) (K : Set X) (P : ℝ → X) (a b : ℝ),
        D.IsCurve P a b → E.IsCurve P a b → ContinuousOn P (Icc a b) →
        P a ∉ W → P b ∉ W →
        K ⊆ {y | q y ≤ r₀} ∪ ⋃ j, ball (x j) (ρfresh j) →
        (∀ y ∈ W, lam ≤ w y) → D.weightedVisitSpan w P a b W ≤ ENNReal.ofReal A →
        (∀ y, q y ≤ r₃ → q y ∈ Icc r₁ r₂ → y ∉ ⋃ j, ball (x j) (ρin j) → B ≤ w y) →
        (∀ y, q y ≤ r₃ → q y ∈ Icc r₁ r₂ → y ∉ ⋃ j, ball (x j) (ρout j) → B ≤ w y) →
        (∀ i, ∀ y ∈ L, F.u i y ∈ Icc (-(1 / 2)) (1 / 2) →
          y ∉ ⋃ j, ball (F.xu i j) (ρu i j) → B ≤ w y) →
        (∀ i, ∀ y ∈ L, F.v i y ∈ Icc (-(1 / 2)) (1 / 2) →
          y ∉ ⋃ j, ball (F.xv i j) (ρv i j) → B ≤ w y) →
        ¬ S16ActualCutPattern F η P a b →
        ∃ contacts : I → Set ℝ,
          (∀ i, IsCompact (contacts i) ∧ contacts i ⊆ Icc a b ∧
            ∀ t ∈ contacts i, P t ∈ F.gate i) ∧
          (∀ c ∈ Icc a b, P c ∈ K → ∃ i,
            (∃ t ∈ contacts i, c ≤ t) ∧
            ∀ r ∈ Icc a c, (r = a ∨ ∃ j, j ≠ i ∧ P r ∈ F.gate j) →
              ∃ s ∈ contacts i, r ≤ s ∧ s ≤ c) := by
  classical
  have hbodyW : {y | q y ≤ r₃} ⊆ W := by rw [← hL]; exact F.body_W
  have hOW (j : Jg) : O j ⊆ W := by
    intro y hy
    exact (F.gate_buffer (label j) (subset_closure (hOgate j (subset_closure hy)))).2
  obtain ⟨ρin, Rin, ρout, Rout, hgin, hgout, hbodyroute⟩ :=
    s16_exists_body_gate_contact_menus D E hgerm hC hlam hA hη hB haWall hbarrier hED
      q W hbodyW x O hx hO hxO hOslab h₀₁ h₁₂ h₂₃ hsep
  have hfr := fun j : Jg => s16_fresh_contacts_at_trigger D E hgerm hC hlam hA hη hED
    (x j) (hx j) (O j) W (hO j) (hxO j) (hOW j)
  choose ρfresh Rfresh hρf hρR hRf hfresh using hfr
  obtain ⟨ρu, Ru, ρv, Rv, hgu, hgv, hcutroute⟩ :=
    s16_inactive_frame_gate_labels_and_freshness D E F hgerm
      hC hlam hA hη hB haWall hbarrier hED
  refine ⟨ρin, Rin, ρout, Rout, ρfresh, Rfresh, ρu, Ru, ρv, Rv,
    hgin, hgout, (fun j => ⟨hρf j, hρR j, hRf j⟩), hgu, hgv, ?_⟩
  intro w K P a b hPD hPE hPc hPa hPb hK hw hspan hwin hwout hwu hwv hinactive
  obtain ⟨hsame, hstartfresh⟩ := hcutroute w P a b hPD hPE hPc hw hspan hwu hwv hinactive
  let carrier (i : I) : Set X := ⋃ j : {j : Jg // label j = i}, closure (O j.val)
  have hcarrierCompact (i : I) : IsCompact (carrier i) :=
    isCompact_iUnion fun j => hOcompact j.val
  have hcarrierGate (i : I) : carrier i ⊆ F.gate i := by
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    simpa only [j.property] using hOgate j.val hj
  let anchor (i : I) (j : {j : Jg // label j = i}) : F.gate i :=
    ⟨x j.val, by simpa only [j.property] using hOgate j.val (subset_closure (hxO j.val))⟩
  let anchors (i : I) : Set (F.gate i) := range (anchor i)
  have hanchorsCompact (i : I) : IsCompact (anchors i) := (Set.finite_range (anchor i)).isCompact
  let contacts (i : I) : Set ℝ := S16BufferedContactTimes E P a b
    (F.gate i) (carrier i) (hcarrierGate i) (anchors i) (ENNReal.ofReal (2 * η))
  have hcontacts (i : I) : IsCompact (contacts i) ∧ contacts i ⊆ Icc a b ∧
      ∀ t ∈ contacts i, P t ∈ F.gate i := by
    obtain ⟨hcomp, hsub⟩ := s16_buffered_contact_times_compact E hls hPc
      (F.gate i) (carrier i) (F.open_gate i) (hcarrierCompact i) (hcarrierGate i)
      (anchors i) (hanchorsCompact i) (ENNReal.ofReal (2 * η))
    exact ⟨hcomp, hsub, s16_buffered_contact_times_in_gate E P a b
      (F.gate i) (carrier i) (F.gate i) (hcarrierGate i) (anchors i)
      (ENNReal.ofReal (2 * η)) (hcarrierGate i)⟩
  have hmem (j : Jg) (t c d : ℝ) (ht : t ∈ Icc a b) (htO : P t ∈ O j)
      (Q : ℝ → X) (hQ : E.IsCurve Q c d) (hQO : MapsTo Q (Icc c d) (O j))
      (hQA : Q c = x j) (hQB : Q d = P t) (hQL : E.len Q c d < ENNReal.ofReal η) :
      t ∈ contacts (label j) := by
    let jj : {k : Jg // label k = label j} := ⟨j, rfl⟩
    have htCarrier : P t ∈ carrier (label j) := mem_iUnion.mpr ⟨jj, subset_closure htO⟩
    have hQGate : MapsTo Q (Icc c d) (F.gate (label j)) :=
      fun r hr => hOgate j (subset_closure (hQO hr))
    exact s16_actual_path_mem_buffered_contacts E ht (F.gate (label j))
      (carrier (label j)) (hcarrierGate (label j)) (anchors (label j)) htCarrier
      (anchor (label j) jj) (mem_range_self jj) Q hQ hQGate hQA hQB
      (hQL.le.trans (ENNReal.ofReal_le_ofReal (by linarith)))
  refine ⟨contacts, hcontacts, ?_⟩
  intro c hc hcK
  rcases hK hcK with hinner | hhole
  · obtain ⟨j, k, s, t, has, hsc, hct, htb, hsO, htO, hPL,
      Qs, Qt, as_, bs, at_, bt, hQs, hQsc, hQsO, hQsA, hQsB, hQsL,
      hQt, hQtc, hQtO, hQtA, hQtB, hQtL⟩ :=
      hbodyroute w P a b c hPD hPE hPc (hq.comp_continuousOn hPc) hc
        hPa hPb hinner hw hspan hwin hwout
    have hsGate : P s ∈ F.gate (label j) := hOgate j (subset_closure hsO)
    have htGate : P t ∈ F.gate (label k) := hOgate k (subset_closure htO)
    have hPL' : MapsTo P (Icc s t) L := by rw [hL]; exact hPL
    have hlabels : label j = label k :=
      hsame s t (label j) (label k) has (hsc.trans hct) htb hPL' hsGate htGate
    have hsMem := hmem j s as_ bs ⟨has, (hsc.trans hct).trans htb⟩ hsO Qs hQs hQsO hQsA hQsB hQsL
    have htMem := hmem k t at_ bt ⟨has.trans (hsc.trans hct), htb⟩ htO Qt hQt hQtO hQtA hQtB hQtL
    rw [← hlabels] at htMem htGate
    refine ⟨label j, ⟨t, htMem, hct⟩, ?_⟩
    intro r hr hstart
    have hrs := hstartfresh s c t (label j) has hsc hct htb hPL' hsGate htGate r hr hstart
    exact ⟨s, hsMem, hrs, hsc⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hhole
    have hPaBall : P a ∉ ball (x j) (Rfresh j) := by
      intro haBall
      exact hPa (hOW j (hRf j (subset_closure haBall)))
    obtain ⟨s₀, t₀, has₀, hs₀c, hct₀, ht₀b, hs₀O, ht₀O,
      Qs₀, Qt₀, as₀, bs₀, at₀, bt₀, hQs₀, hQs₀c, hQs₀O, hQs₀A, hQs₀B, hQs₀L,
      hQt₀, hQt₀c, hQt₀O, hQt₀A, hQt₀B, hQt₀L⟩ :=
      hfresh j w P a b a c hPE hPc ⟨le_rfl, hc.1⟩ hc.2 hPaBall hPb hj hw hspan
    have ht₀Mem := hmem j t₀ at₀ bt₀ ⟨hc.1.trans hct₀, ht₀b⟩ ht₀O
      Qt₀ hQt₀ hQt₀O hQt₀A hQt₀B hQt₀L
    refine ⟨label j, ⟨t₀, ht₀Mem, hct₀⟩, ?_⟩
    intro r hr hstart
    have hPrBall : P r ∉ ball (x j) (Rfresh j) := by
      rcases hstart with heq | ⟨i, hij, hri⟩
      · exact heq ▸ hPaBall
      · intro hrBall
        have hrGate : P r ∈ F.gate (label j) := hOgate j
          (subset_closure (hRf j (subset_closure hrBall)))
        exact Set.disjoint_left.mp (F.gateDisjoint hij) hri hrGate
    obtain ⟨s, t, hrs, hsc, hct, htb, hsO, htO,
      Qs, Qt, as_, bs, at_, bt, hQs, hQsc, hQsO, hQsA, hQsB, hQsL,
      hQt, hQtc, hQtO, hQtA, hQtB, hQtL⟩ :=
      hfresh j w P a b r c hPE hPc hr hc.2 hPrBall hPb hj hw hspan
    have hsMem := hmem j s as_ bs ⟨hr.1.trans hrs, hsc.trans hc.2⟩ hsO
      Qs hQs hQsO hQsA hQsB hQsL
    exact ⟨s, hsMem, hrs, hsc⟩

end PositiveQMetric
