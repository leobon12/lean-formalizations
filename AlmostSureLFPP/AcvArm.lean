import AlmostSureLFPP.SkelJ1
import AlmostSureLFPP.SkelB5
import NonposCharge.Proofs.S11BindConn
import NonposCharge.Proofs.S11BindContact
import NonposCharge.Proofs.S02PathArm
import NonposCharge.Proofs.S15Sep

/-!
# Step B12L, first part: one curve

* `hasArm`: a finite curve with Euclidean continuity which has a point in `Q_r(0)` and a point outside the open cube `Q_{2r}(0)` contains an arm of `A_r(0)`.
* `join_dist`: two finite `D`-curves which both cross the shells `A_{4^j}(0)`, `j ∈ S`, all with contact constant `C`: their starting points have distance `≤ (1 + C/|S|)(len A + len B)`.
* `transfer`: from an `F`-curve of length `≤ M` from `x` to `y` to the bound `D(x'',y'') ≤ (1 + C/N)((1+ρ)M + 2ρ)` with `x''`, `y''` within `ρ` of `x`, `y`. If the curve stays in `Q_R`, `LCon` is applied to it;
  if not, `LCon` is applied to the part before the first exit from `Q_R` and to the part after the last entrance, and the two `D`-curves are joined with `join_dist`. No limits of curves are needed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open NonposCharge.Proofs.Bind (isCurve_sub len_mono isCurve_reverse exists_exit exists_exit_rev cbox_trans cbox_le cbox_symm notMem_obox_of_near)
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Acv
variable {d : ℕ}

theorem mapsTo_reverse {P : ℝ → Space d} {a b : ℝ} {S : Set (Space d)} (h : MapsTo P (Icc a b) S) : MapsTo (fun u => P (a + b - u)) (Icc a b) S :=
  fun u hu => h ⟨by linarith [hu.2], by linarith [hu.1]⟩

theorem finCurve_reverse {F : ExtMetric (Space d)} {S : Set (Space d)} {P : ℝ → Space d} {a b : ℝ} (h : FinCurve F S P a b) : FinCurve F S (fun u => P (a + b - u)) a b :=
  ⟨isCurve_reverse h.curve, by rw [F.len_reverse P h.curve.1]; exact h.finite, mapsTo_reverse h.mapsTo⟩

theorem hasArm {F : ExtMetric (Space d)} (hF : EucCont F) {P : ℝ → Space d} {a b r : ℝ} (hP : F.IsCurve P a b) (hL : F.len P a b ≠ ∞) (hr : 0 < r)
    (h₁ : ∃ t ∈ Icc a b, P t ∈ cbox 0 r) (h₂ : ∃ t ∈ Icc a b, P t ∉ obox 0 (2 * r)) : HasArm F 0 r P a b := by
  obtain ⟨s, hs, t, ht, hst, hm, h⟩ := NonposCharge.Proofs.exists_arm (hF P a b hP hL) 0 hr (by linarith : r < 2 * r) h₁ h₂
  have hC : FinCurve F (shl 0 r) P s t := ⟨isCurve_sub hP hs.1 hst.le ht.2, ne_top_of_le_ne_top hL (len_mono F P hs.1 ht.2), hm⟩
  refine ⟨s, t, hs.1, hst.le, ht.2, ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hC, h1, h2⟩
  · refine Or.inr ⟨finCurve_reverse hC, ?_, ?_⟩
    · simpa using h2
    · simpa using h1

theorem dist_le_len_sub {D : ExtMetric (Space d)} {P : ℝ → Space d} {a b t : ℝ} (ht : t ∈ Icc a b) : D (P a, P t) ≤ D.len P a b :=
  (D.le_len P ht.1).trans (len_mono D P le_rfl ht.2)

theorem le_intDist (D : ExtMetric (Space d)) (U : Set (Space d)) (x y : Space d) : D (x, y) ≤ NonposCharge.intDist D U x y :=
  LQGMetric.MetricGeometry.edist_le_internalEDist (D.pt '' U) (D.pt x) (D.pt y)

theorem nb_zero (A : Set (Space d)) : nb 0 A ⊆ A := by
  rintro x ⟨y, hy, h⟩
  have : x = y := by ext i; exact sub_eq_zero.1 (abs_nonpos_iff.1 (h i))
  exact this ▸ hy

theorem three_mul_pow_le {j k : ℕ} (h : j < k) : 3 * (4 : ℝ) ^ j ≤ 4 ^ k := by
  have h1 : (4 : ℝ) ^ (j + 1) ≤ 4 ^ k := pow_le_pow_right₀ (by norm_num) h
  have h2 : (0 : ℝ) < 4 ^ j := by positivity
  rw [pow_succ] at h1; linarith

/-- the two curves are joined through the shells `A_{4^j}(0)`, `j ∈ S` -/
theorem join_dist (hJ : StJ1 d) {D : ExtMetric (Space d)} {S : Finset ℕ} (hS : S.Nonempty) {C : ℝ} (hC : 0 ≤ C) (hc : ∀ j ∈ S, Contact D 0 (4 ^ j) C)
    {A : ℝ → Space d} {a b : ℝ} {B : ℝ → Space d} {a' b' : ℝ} (hA : ∀ j ∈ S, HasArm D 0 (4 ^ j) A a b) (hB : ∀ j ∈ S, HasArm D 0 (4 ^ j) B a' b') :
    D (A a, B a') ≤ ENNReal.ofReal (1 + C / S.card) * (D.len A a b + D.len B a' b') := by
  let e : Fin S.card ≃ S := S.equivFin.symm
  have hd : Pairwise fun i k => Disjoint (buf (0 : Space d) (4 ^ (e i : ℕ))) (buf 0 (4 ^ (e k : ℕ))) := by
    intro i k hik
    have hne : (e i : ℕ) ≠ e k := fun h => hik (e.injective (Subtype.ext h))
    rcases hne.lt_or_gt with h | h
    · exact disjoint_buf 0 (three_mul_pow_le h)
    · exact (disjoint_buf 0 (three_mul_pow_le h)).symm
  obtain ⟨i, hi⟩ := hJ D D S.card (fun _ => 0) (fun i => 4 ^ (e i : ℕ)) (fun _ => 1) C 1 0 (Finset.card_pos.2 hS) hC (fun i => by positivity) (fun _ => le_rfl) hd
    (fun i => (hc _ (e i).2).mixed le_rfl) B a' b' A a b (fun i => hB _ (e i).2) (fun i => hA _ (e i).2)
  rw [ENNReal.ofReal_one, one_mul] at hi
  have h1 : D (A a, B a') - (D.len A a b + D.len B a' b') ≤ intSetDist D (buf 0 (4 ^ (e i : ℕ))) (tr A a b) (nb 0 (tr B a' b')) := by
    refine le_iInf₂ fun u hu => le_iInf₂ fun v hv => ?_
    obtain ⟨s, hs, rfl⟩ := hu
    obtain ⟨t, ht, rfl⟩ := nb_zero _ hv
    rw [tsub_le_iff_right]
    calc D (A a, B a') ≤ D (A a, A s) + (D (A s, B t) + D (B t, B a')) := (D.triangle _ (A s) _).trans (add_le_add_right (D.triangle _ _ _) _)
      _ ≤ D.len A a b + (NonposCharge.intDist D (buf 0 (4 ^ (e i : ℕ))) (A s) (B t) + D.len B a' b') :=
        add_le_add (dist_le_len_sub hs) (add_le_add (le_intDist _ _ _ _) ((D.comm _ _).le.trans (dist_le_len_sub ht)))
      _ = _ := by ring
  have h2 := tsub_le_iff_right.1 (h1.trans hi)
  refine h2.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul, add_comm]

/-- **From one `F`-curve to a bound for `D`.** -/
theorem transfer (hJ : StJ1 d) {F D : ExtMetric (Space d)} (hF : EucCont F) (hD : EucCont D) {S : Finset ℕ} (hS : S.Nonempty) {C : ℝ} (hC : 0 ≤ C) (hc : ∀ j ∈ S, Contact D 0 (4 ^ j) C)
    {R₀ R M ρ : ℝ} (hM : 0 ≤ M) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hR : R₀ ≤ R) (hS0 : ∀ j ∈ S, R₀ + 1 ≤ 4 ^ j) (hS1 : ∀ j ∈ S, 2 * 4 ^ j + 1 ≤ R) (hL : LCon F D R M ρ)
    {P : ℝ → Space d} {a b : ℝ} (hP : F.IsCurve P a b) (hl : F.len P a b ≤ ENNReal.ofReal M) (ha : P a ∈ cbox 0 R₀) (hb : P b ∈ cbox 0 R₀) :
    ∃ x ∈ cbox (P a) ρ, ∃ y ∈ cbox (P b) ρ, D (x, y) ≤ ENNReal.ofReal ((1 + C / S.card) * ((1 + ρ) * M + 2 * ρ)) := by
  have hfin : F.len P a b ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hl
  have hcs : 0 ≤ C / S.card := by positivity
  have hbd : ∀ L : ℝ≥0∞, L ≤ ENNReal.ofReal (1 + ρ) * F.len P a b + (ENNReal.ofReal ρ + ENNReal.ofReal ρ) → L ≤ ENNReal.ofReal ((1 + ρ) * M + 2 * ρ) := fun L h => by
    refine h.trans ?_
    rw [ENNReal.ofReal_add (p := (1 + ρ) * M) (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity), two_mul, ENNReal.ofReal_add hρ.le hρ.le]
    gcongr
  by_cases hm : MapsTo P (Icc a b) (cbox 0 R)
  · obtain ⟨Q, s, t, hQ, h1, h2, h3⟩ := hL P a b ⟨hP, hfin, hm⟩ hl
    refine ⟨Q s, h1, Q t, h2, ?_⟩
    refine ((D.le_len Q hQ.curve.1).trans (hbd _ (h3.trans (add_le_add_right le_self_add _)))).trans (ENNReal.ofReal_le_ofReal ?_)
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  · obtain ⟨t₀, ht₀, hout⟩ : ∃ t ∈ Icc a b, P t ∉ cbox 0 R := by simpa only [MapsTo, not_forall, exists_prop] using hm
    have hc0 := hF P a b hP hfin
    have hout' : P t₀ ∉ obox 0 R := fun h => hout (HigherDimLFPP.DGZ.obox_subset_cbox _ _ h)
    obtain ⟨t₁, ht₁, hm₁, hs₁⟩ := exists_exit ht₀.1 (hc0.mono (Icc_subset_Icc le_rfl ht₀.2)) (cbox_le ha hR) hout'
    obtain ⟨t₂, ht₂, hm₂, hs₂⟩ := exists_exit_rev ht₀.2 (hc0.mono (Icc_subset_Icc ht₀.1 le_rfl)) (cbox_le hb hR) hout'
    have h12 : t₁ ≤ t₂ := ht₁.2.trans ht₂.1
    have hC₁ : FinCurve F (cbox 0 R) P a t₁ := ⟨isCurve_sub hP le_rfl ht₁.1 (h12.trans ht₂.2), ne_top_of_le_ne_top hfin (len_mono F P le_rfl (h12.trans ht₂.2)), hm₁⟩
    have hC₂ : FinCurve F (cbox 0 R) P t₂ b := ⟨isCurve_sub hP (ht₁.1.trans h12) ht₂.2 le_rfl, ne_top_of_le_ne_top hfin (len_mono F P (ht₁.1.trans h12) le_rfl), hm₂⟩
    have hsum : F.len P a t₁ + F.len P t₂ b ≤ F.len P a b := by
      rw [← F.len_add P (ht₁.1.trans h12) ht₂.2]
      exact add_le_add_left (len_mono F P le_rfl h12) _
    obtain ⟨A, s, t, hA, hA1, hA2, hA3⟩ := hL P a t₁ hC₁ ((len_mono F P le_rfl (h12.trans ht₂.2)).trans hl)
    have hrev := F.len_reverse P hC₂.curve.1
    obtain ⟨B, s', t', hB, hB1, hB2, hB3⟩ := hL _ t₂ b (finCurve_reverse hC₂) (hrev.le.trans ((len_mono F P (ht₁.1.trans h12) le_rfl).trans hl))
    simp only [add_sub_cancel_left, add_sub_cancel_right] at hB1 hB2
    rw [hrev] at hB3
    refine ⟨A s, hA1, B s', hB1, ?_⟩
    have arm : ∀ {Q : ℝ → Space d} {u v : ℝ} {p p' : Space d}, FinCurve D (cbox 0 (R + 4)) Q u v → p ∈ cbox 0 R₀ → p' ∈ lsph 0 R → Q u ∈ cbox p ρ → Q v ∈ cbox p' ρ →
        ∀ j ∈ S, HasArm D 0 (4 ^ j) Q u v := fun {Q u v p p'} hQ hp hp' h1 h2 j hj =>
      hasArm hD hQ.curve hQ.finite (by positivity) ⟨u, left_mem_Icc.2 hQ.curve.1, cbox_le (cbox_trans h1 hp) (by linarith [hS0 j hj])⟩
        ⟨v, right_mem_Icc.2 hQ.curve.1, notMem_obox_of_near h2 hp'.2 (by linarith [hS1 j hj])⟩
    refine (join_dist hJ hS hC hc (arm hA ha hs₁ hA1 hA2) (arm hB hb hs₂ hB1 hB2)).trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_right (hbd _ ((add_le_add hA3 hB3).trans ?_)) _
    calc _ = ENNReal.ofReal (1 + ρ) * (F.len P a t₁ + F.len P t₂ b) + (ENNReal.ofReal ρ + ENNReal.ofReal ρ) := by ring
      _ ≤ _ := by gcongr

end AlmostSureLFPP.Acv
