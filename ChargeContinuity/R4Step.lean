import ChargeContinuity.R4Lab

/-!
# `StR4`, part 3: the two estimates for one path

* `remove`: if the second alternative holds for the path `Q` at `z ∈ Z`, then without the site `z` the distance of the ends of `Q` is at most the length of `Q` with all sites `Z`, plus the cost of the jumps.
* `gain`: the shifts of all sites save `|𝒮| G` on the path `P`, if each saves `G` between the first and the last visit, and these intervals are disjoint (`Legal`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory PositiveQMetric StrongConfluence
open NonposCharge (intDist weylMet)
open StrongConfluence.Tkt (Reg)
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.R4
variable {d : ℕ} {r t : ℝ} {𝒮 Z : Finset (Space d)} {lab : Space d → C(Space d, ℝ)} {z : Space d} {w₀ : Space d → ℝ} {p : ℝ} {M : ExtMetric (Space d)} {P Q : ℝ → Space d}

theorem remove [DecidableEq (Space d)] (h : Sit r 𝒮 lab) (hw : IsBdyWeight (annA d) w₀ p (platA d)) (hM : Reg M) (ht : 0 ≤ t) (hZ : Z ⊆ 𝒮) (hz : z ∈ Z) {a b c : ℝ} (hQ : IsPath M Q a b) (hQU : MapsTo Q (Icc a b) (annA d))
    (hs : Skip M (plc (lab z) z r) c z r Q a b) :
    wdist M (W w₀ t (ff lab r (Z.erase z))) (annA d) (Q a) (Q b) ≤ wlen M (W w₀ t (ff lab r Z)) Q a b + ENNReal.ofReal c := by
  obtain ⟨a₁, b₁, a₂, b₂, c₁, c₂, h1, h2, h3, h4, h5, hc, hj1, hj2, hpos⟩ := hs
  have hwc := W_cont hw t (ff lab r (Z.erase z))
  have hwp := W_pos hw t (ff lab r (Z.erase z))
  have hwc' := W_cont hw t (ff lab r Z)
  have hwp' := W_pos hw t (ff lab r Z)
  have hZ' : Z.erase z ⊆ 𝒮 := (Finset.erase_subset _ _).trans hZ
  have hU : ∀ {τ}, a ≤ τ → τ ≤ b → Q τ ∈ annA d := fun h h' => hQU ⟨h, h'⟩
  have jump : ∀ {x y : ℝ} {e : ℝ≥0∞}, a ≤ x → x ≤ b → (x = y ∨ intDist M (insR z r) (Q x) (Q y) ≤ e) → wdist M (W w₀ t (ff lab r (Z.erase z))) (annA d) (Q x) (Q y) ≤ e := fun hx hx' hxy => by
    rcases hxy with rfl | hxy
    · rw [A6.wdist_self _ _ (hU hx hx')]; exact zero_le
    · exact (h.wdist_off hw (hZ hz) (fun y hy => h.ff_off hZ' (hZ hz) (Finset.notMem_erase z Z) (mem_insR.1 hy).2.le) _ _).trans hxy
  have piece : ∀ {x y : ℝ}, a ≤ x → x ≤ y → y ≤ b → (∀ τ ∈ Icc x y, 0 ≤ plc (lab z) z r (Q τ)) → wdist M (W w₀ t (ff lab r (Z.erase z))) (annA d) (Q x) (Q y) ≤ wlen M (W w₀ t (ff lab r Z)) Q x y := fun hx hxy hy hf => by
    have hq := A7.isPath_sub hQ hx hxy hy
    have hm : MapsTo Q (Icc _ _) (annA d) := hQU.mono_left (Icc_subset_Icc hx hy)
    refine (A6.wdist_le hq hm).trans (wlen_mono hq fun τ hτ => ?_)
    have e : ff lab r Z (Q τ) = plc (lab z) z r (Q τ) + ff lab r (Z.erase z) (Q τ) := by rw [← ff_erase lab r hz]; rfl
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ ht)) (A6.bdy_pos hw _ (hm hτ)).le
    linarith [hf τ hτ]
  have p1 := piece le_rfl h1 (h2.trans (h3.trans (h4.trans h5))) fun τ hτ => hpos τ ⟨hτ.1, hτ.2.trans (h2.trans (h3.trans (h4.trans h5)))⟩ (fun hh => absurd hh.1 (not_lt.2 hτ.2)) fun hh => absurd hh.1 (not_lt.2 (hτ.2.trans (h2.trans h3)))
  have p2 := piece (h1.trans h2) h3 (h4.trans h5) fun τ hτ => hpos τ ⟨(h1.trans h2).trans hτ.1, hτ.2.trans (h4.trans h5)⟩ (fun hh => absurd hh.2 (not_lt.2 hτ.1)) fun hh => absurd hh.1 (not_lt.2 hτ.2)
  have p3 := piece (h1.trans (h2.trans (h3.trans h4))) h5 le_rfl fun τ hτ => hpos τ ⟨(h1.trans (h2.trans (h3.trans h4))).trans hτ.1, hτ.2⟩ (fun hh => absurd hh.2 (not_lt.2 ((h3.trans h4).trans hτ.1))) fun hh => absurd hh.2 (not_lt.2 hτ.1)
  have j1 := jump h1 (h2.trans (h3.trans (h4.trans h5))) hj1
  have j2 := jump (h1.trans (h2.trans h3)) (h4.trans h5) hj2
  have tri := A6.wdist_triangle hM hwc hwp
  have e1 := A6.wlen_add hM hwc' hwp' hQ hQU le_rfl h1 h2 (h3.trans (h4.trans h5))
  have e2 := A6.wlen_add hM hwc' hwp' hQ hQU le_rfl (h1.trans h2) h3 (h4.trans h5)
  have e3 := A6.wlen_add hM hwc' hwp' hQ hQU le_rfl (h1.trans (h2.trans h3)) h4 h5
  have e4 := A6.wlen_add hM hwc' hwp' hQ hQU le_rfl (h1.trans (h2.trans (h3.trans h4))) h5 le_rfl
  calc _ ≤ wdist M (W w₀ t (ff lab r (Z.erase z))) (annA d) (Q a) (Q a₁) + (wdist M (W w₀ t (ff lab r (Z.erase z))) (annA d) (Q a₁) (Q b₁) + (wdist M (W w₀ t (ff lab r (Z.erase z))) (annA d) (Q b₁) (Q a₂)
        + (wdist M (W w₀ t (ff lab r (Z.erase z))) (annA d) (Q a₂) (Q b₂) + wdist M (W w₀ t (ff lab r (Z.erase z))) (annA d) (Q b₂) (Q b)))) :=
      (tri _ _ _).trans (add_le_add le_rfl ((tri _ _ _).trans (add_le_add le_rfl ((tri _ _ _).trans (add_le_add le_rfl (tri _ _ _))))))
    _ ≤ wlen M (W w₀ t (ff lab r Z)) Q a a₁ + (c₁ + (wlen M (W w₀ t (ff lab r Z)) Q b₁ a₂ + (c₂ + wlen M (W w₀ t (ff lab r Z)) Q b₂ b))) := by gcongr
    _ = (wlen M (W w₀ t (ff lab r Z)) Q a a₁ + wlen M (W w₀ t (ff lab r Z)) Q b₁ a₂ + wlen M (W w₀ t (ff lab r Z)) Q b₂ b) + (c₁ + c₂) := by ring
    _ ≤ wlen M (W w₀ t (ff lab r Z)) Q a b + ENNReal.ofReal c := by
      refine add_le_add ?_ hc
      rw [← e4, ← e3, ← e2, ← e1]
      exact add_le_add ((add_le_add le_self_add le_rfl).trans le_self_add) le_rfl

/-- outside the balls nothing is changed -/
theorem avoid (h : Sit r 𝒮 lab) (hM : Reg M) (hZ : Z ⊆ 𝒮) {a b : ℝ} (hab : a ≤ b) (hP : IsPath M P a b) (hPU : MapsTo P (Icc a b) (annA d))
    (ha : ∀ z ∈ Z, ∀ τ ∈ Ioo a b, P τ ∉ Metric.closedBall z r) : wdist M (W w₀ t (ff lab r Z)) (annA d) (P a) (P b) ≤ wlen M w₀ P a b := by
  rcases hab.eq_or_lt with rfl | hab
  · rw [A6.wdist_self _ _ (hPU (left_mem_Icc.2 le_rfl))]; exact zero_le
  have hc : ContinuousOn P (Icc a b) := NonposCharge.Proofs.isCurve_continuousOn hM hP.curve
  have h0 : MapsTo P (Icc a b) {x | ff lab r Z x = 0} := by
    have hcl : IsClosed {x | ff lab r Z x = 0} := isClosed_eq (ff lab r Z).continuous continuous_const
    have h1 : MapsTo P (Ioo a b) {x | ff lab r Z x = 0} := fun τ hτ => h.ff_zero hZ fun z hz => by
      have := ha z hz τ hτ
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at this; exact this.le
    have h2 := h1.closure_of_continuousOn (by rwa [closure_Ioo hab.ne])
    rwa [closure_Ioo hab.ne, hcl.closure_eq] at h2
  exact (A6.wdist_le hP hPU).trans (le_of_eq (A6.wlen_congr hP fun τ hτ => W_zero (h0 hτ)))

open Classical in
theorem gain_aux (h : Sit r 𝒮 lab) (hw : IsBdyWeight (annA d) w₀ p (platA d)) (hM : Reg M) {u₁ u₂ ρ : ℝ} (hP : IsPath M P u₁ u₂) (hPU : MapsTo P (Icc u₁ u₂) (annA d)) (hL : Legal ρ r P u₁ u₂ 𝒮)
    (hv : ∀ z ∈ 𝒮, (visits P u₁ u₂ (Metric.closedBall z r)).Nonempty) {G : ℝ≥0∞}
    (hG : ∀ z ∈ 𝒮, intDist (weylMet M fun x => Real.exp (t * plc (lab z) z r x)) (insR z r) (P (sInf (visits P u₁ u₂ (Metric.closedBall z r)))) (P (sSup (visits P u₁ u₂ (Metric.closedBall z r)))) + G ≤ spn M P u₁ u₂ (Metric.closedBall z r)) :
    ∀ (n : ℕ) (T : Finset (Space d)), T.card = n → T ⊆ 𝒮 → ∀ a ∈ Icc u₁ u₂, (∀ z ∈ T, a ≤ sInf (visits P u₁ u₂ (Metric.closedBall z r))) → (∀ z ∈ 𝒮, z ∉ T → ∀ τ ∈ Ioc a u₂, P τ ∉ Metric.closedBall z r) →
      wdist M (W w₀ t (ff lab r 𝒮)) (annA d) (P a) (P u₂) + n * G ≤ wlen M w₀ P a u₂ := by
  intro n
  induction n with
  | zero =>
    intro T hT _ a ha _ h2
    rw [Finset.card_eq_zero.1 hT] at h2
    rw [Nat.cast_zero, zero_mul, add_zero]
    exact avoid h hM Subset.rfl ha.2 (A7.isPath_sub hP ha.1 ha.2 le_rfl) (hPU.mono_left (Icc_subset_Icc ha.1 le_rfl)) fun z hz τ hτ => h2 z hz (Finset.notMem_empty z) τ (Ioo_subset_Ioc_self hτ)
  | succ n ih =>
    intro T hT hTS a ha h1 h2
    have hne : T.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨z, hz, hmin⟩ := T.exists_min_image (fun z => sInf (visits P u₁ u₂ (Metric.closedBall z r))) hne
    have hc : ContinuousOn P (Icc u₁ u₂) := NonposCharge.Proofs.isCurve_continuousOn hM hP.curve
    have hbds := visits_bds (hv z (hTS hz))
    have hfm := first_mem hc Metric.isClosed_closedBall (hv z (hTS hz))
    have hlm := last_mem hc Metric.isClosed_closedBall (hv z (hTS hz))
    have hgz := hG z (hTS hz)
    rw [spn_eq_len (hv z (hTS hz))] at hgz
    have haz := h1 z hz
    have hlast : ∀ τ ∈ Icc u₁ u₂, sSup (visits P u₁ u₂ (Metric.closedBall z r)) < τ → P τ ∉ Metric.closedBall z r := fun τ hτ hlt hm => absurd ((visits_subset P u₁ u₂ _ ⟨hτ, hm⟩).2) (not_le.2 hlt)
    generalize sInf (visits P u₁ u₂ (Metric.closedBall z r)) = σ at hbds hfm hlm hgz haz hlast hmin
    generalize sSup (visits P u₁ u₂ (Metric.closedBall z r)) = τ₀ at hbds hfm hlm hgz haz hlast
    obtain ⟨hb1, hb2, hb3⟩ := hbds
    have h5 : ∀ y : Space d, Metric.closedBall y r ⊆ Metric.closedBall y (5 * r) := fun y => Metric.closedBall_subset_closedBall (by linarith [h.pos])
    -- before the first visit
    have s1 : wdist M (W w₀ t (ff lab r 𝒮)) (annA d) (P a) (P σ) ≤ wlen M w₀ P a σ := by
      refine avoid h hM Subset.rfl haz (A7.isPath_sub hP ha.1 haz (hb2.trans hb3)) (hPU.mono_left (Icc_subset_Icc ha.1 (hb2.trans hb3))) fun z' hz' τ hτ hm => ?_
      have hτ' : τ ∈ Icc u₁ u₂ := ⟨ha.1.trans hτ.1.le, hτ.2.le.trans (hb2.trans hb3)⟩
      by_cases h' : z' ∈ T
      · exact absurd ((hmin z' h').trans (visits_subset P u₁ u₂ _ ⟨hτ', hm⟩).1) (not_le.2 hτ.2)
      · exact h2 z' hz' h' τ ⟨hτ.1, hτ'.2⟩ hm
    -- the visit
    have hPz := A7.isPath_sub hP hb1 hb2 hb3
    have s2 : wdist M (W w₀ t (ff lab r 𝒮)) (annA d) (P σ) (P τ₀) + G ≤ wlen M w₀ P σ τ₀ := by
      refine (add_le_add (h.wdist_near hw hM (hTS hz) (f' := plc (lab z) z r) (fun x hx => h.ff_near Subset.rfl (hTS hz) (mem_insR.1 hx).2.le) _ _) le_rfl).trans (hgz.trans ?_)
      simpa using A6.le_wlen (c := 1) (w := w₀) hPz fun x hx => hw.one_le _ (hPU ⟨hb1.trans hx.1, hx.2.trans hb3⟩)
    -- after the last visit
    have s3 := ih (T.erase z) (by rw [Finset.card_erase_of_mem hz, hT, Nat.add_sub_cancel]) ((Finset.erase_subset _ _).trans hTS) τ₀ ⟨hb1.trans hb2, hb3⟩ (fun z' hz' => by
        by_contra hlt
        have hz'' := Finset.mem_erase.1 hz'
        have hm' := first_mem hc Metric.isClosed_closedBall (hv z' (hTS hz''.2))
        exact (hL z (hTS hz) z' (hTS hz''.2) (Ne.symm hz''.1)).2 σ _ τ₀ hb1 (hmin z' hz''.2) (not_le.1 hlt).le hb3 (h5 z hfm.2) (h5 z hlm.2) (h5 z' hm'.2))
      fun z' hz' hn τ hτ => by
        by_cases e : z' = z
        · subst e; exact hlast τ ⟨(hb1.trans hb2).trans hτ.1.le, hτ.2⟩ hτ.1
        · exact h2 z' hz' (fun h' => hn (Finset.mem_erase.2 ⟨e, h'⟩)) τ ⟨(haz.trans hb2).trans_lt hτ.1, hτ.2⟩
    have hwc := W_cont hw t (ff lab r 𝒮)
    have hwp := W_pos hw t (ff lab r 𝒮)
    have tri := A6.wdist_triangle hM hwc hwp
    have e1 := A6.wlen_add hM (A6.bdy_cont hw) (A6.bdy_pos hw) hP hPU ha.1 haz hb2 hb3
    have e2 := A6.wlen_add hM (A6.bdy_cont hw) (A6.bdy_pos hw) hP hPU ha.1 (haz.trans hb2) hb3 le_rfl
    rw [← e2, ← e1, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    calc _ ≤ (wdist M (W w₀ t (ff lab r 𝒮)) (annA d) (P a) (P σ) + (wdist M (W w₀ t (ff lab r 𝒮)) (annA d) (P σ) (P τ₀) + wdist M (W w₀ t (ff lab r 𝒮)) (annA d) (P τ₀) (P u₂))) + (n * G + G) :=
          add_le_add ((tri _ _ _).trans (add_le_add le_rfl (tri _ _ _))) le_rfl
      _ = wdist M (W w₀ t (ff lab r 𝒮)) (annA d) (P a) (P σ) + (wdist M (W w₀ t (ff lab r 𝒮)) (annA d) (P σ) (P τ₀) + G) + (wdist M (W w₀ t (ff lab r 𝒮)) (annA d) (P τ₀) (P u₂) + n * G) := by ring
      _ ≤ _ := add_le_add (add_le_add s1 s2) s3

/-- **the gain of all sites together** -/
theorem gain (h : Sit r 𝒮 lab) (hw : IsBdyWeight (annA d) w₀ p (platA d)) (hM : Reg M) {u₁ u₂ ρ : ℝ} (hP : IsPath M P u₁ u₂) (hPU : MapsTo P (Icc u₁ u₂) (annA d)) (hL : Legal ρ r P u₁ u₂ 𝒮)
    (hv : ∀ z ∈ 𝒮, (visits P u₁ u₂ (Metric.closedBall z r)).Nonempty) {G : ℝ≥0∞}
    (hG : ∀ z ∈ 𝒮, intDist (weylMet M fun x => Real.exp (t * plc (lab z) z r x)) (insR z r) (P (sInf (visits P u₁ u₂ (Metric.closedBall z r)))) (P (sSup (visits P u₁ u₂ (Metric.closedBall z r)))) + G ≤ spn M P u₁ u₂ (Metric.closedBall z r)) :
    wdist M (W w₀ t (ff lab r 𝒮)) (annA d) (P u₁) (P u₂) + 𝒮.card * G ≤ wlen M w₀ P u₁ u₂ :=
  gain_aux h hw hM hP hPU hL hv hG _ 𝒮 rfl Finset.Subset.rfl u₁ (left_mem_Icc.2 hP.curve.1) (fun z hz => (visits_bds (hv z hz)).1) fun _ hz hn => absurd hz hn

end ChargeContinuity.R4
