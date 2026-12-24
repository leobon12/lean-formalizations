import ChargeContinuity.D6Unit
import ChargeContinuity.D6Event
import ChargeContinuity.SkelDSeam4
import ChargeContinuity.D5Span
import ChargeContinuity.B9

/-!
# Spans in local units (Lemma 4.4)

`main_of`: `Skel.StD6 d` from `StB7` (only the bound of `|χ|` on `[a,b]`) and `StB9`. `main`: without these hypotheses.

Order of the constants: `w, A` → `C₆` (`pin_sums`), `C₅ = 2Λ log A + b(C₆+1)` → `θ₅` of `StD5` → `ζ = θ₅/(K₁R)` → the probability `p` of `StB10` for the fraction `1/16` → `B` of `StB9` for `p/3` → `Ms`; `ps = p/3`. The list comes after this, with the failure probability `p/3`, and moves only `bs`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open HigherDimLQGMetric (ann)
open ChargeContinuity.Skel
open Lvl (rad)
open scoped ENNReal

namespace ChargeContinuity.D6
variable {d : ℕ} [NeZero d]

/-- **`StD6`, Lemma 4.4**, from the statements of `StB7` and `StB9` -/
theorem main_of (hd : 2 ≤ d) (hB7 : ∀ K : NoiseKernel d, StB7 d K) (hB9 : ∀ K : NoiseKernel d, StB9 d K) : StD6 d := by
  classical
  intro K
  obtain ⟨pm₁, hpm₁, h9⟩ := PJoin.bad_events (hB9 K) hd
  obtain ⟨pm₂, hpm₂, hL⟩ := list_event (hB9 K) hd
  obtain ⟨s₀, A₀, hs₀, hA₀, h10⟩ := B10.main K hd (1 / 200) 12 (by norm_num) (by norm_num)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨min pm₁ pm₂, min pm₁ pm₂, min s₀ (1 / (1000 * d)), max A₀ 2, lt_min hpm₁ hpm₂, lt_min hpm₁ hpm₂, lt_min hs₀ (by positivity), ?_, le_max_right _ _, ?_⟩
  · calc (d : ℝ) * min s₀ (1 / (1000 * d)) ≤ d * (1 / (1000 * d)) := by gcongr; exact min_le_right _ _
      _ = 1 / 1000 := by field_simp
  intro w A hw hww hAA χ D a b β θ R hW C₄ K₁ _ hK₁
  have hA2 : 2 ≤ A := (le_max_right _ _).trans hAA
  have hA1 : 1 < A := by linarith
  have hA0 : 0 < A := by linarith
  have hw' : d * w ≤ 1 / 1000 := by
    calc (d : ℝ) * w ≤ d * (1 / (1000 * d)) := by gcongr; exact hww.trans (min_le_right _ _)
      _ = 1 / 1000 := by field_simp
  have hda := hW.data a (left_mem_Icc.2 hW.le)
  have hR := hda.one_le_R
  have hR0 : 0 < R := by linarith
  have hW₁ := hW.mono (min_le_left pm₁ pm₂) (min_le_left pm₁ pm₂)
  have hW₂ := hW.mono (min_le_right pm₁ pm₂) (min_le_right pm₁ pm₂)
  obtain ⟨cI, hcI, h9⟩ := h9 χ D a b β θ R hW.fam hW.pos hW.le hW.beta_nonneg hW.beta_lt hda.theta_pos hda.theta_le hW₁.data
  have hΛ := DSeam.exists_bound (hB7 K) hd hW
  set Λ : ℝ := |χ a| + √(2 * d) * (b - a) with hΛd
  have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans (hΛ a (left_mem_Icc.2 hW.le))
  have hb0 : 0 < b := hW.pos.trans_le hW.le
  have hl : 0 < Real.log A := Real.log_pos hA1
  obtain ⟨C₆, hC₆, hpin⟩ := pin_sums hd K hw hA1
  set C₅ : ℝ := 2 * Λ * Real.log A + b * (C₆ + 1) with hC₅
  have hC₅0 : 0 < C₅ := by positivity
  obtain ⟨θ₅, hθ₅, -, h5⟩ := D5.span_recursion C₄ C₅ C₅
  have hK0 : 0 < K₁ := by linarith
  obtain ⟨p, hp, h10⟩ := h10 w A hw (hww.trans (min_le_left _ _)) ((le_max_left _ _).trans hAA) (1 / 16) 1 (by norm_num) zero_le_one
  obtain ⟨B, b₀, hB, hb₀, h9⟩ := h9 (θ₅ / (K₁ * R)) (p / 3) (by positivity) (by positivity)
  obtain ⟨Ms, hMs, h5⟩ := h5 (K₁ * (R * B)) (by positivity)
  refine ⟨p / 3, Ms, C₅, by positivity, hMs, hC₅0, fun lst hlst => ?_⟩
  obtain ⟨bs, hbs, hL⟩ := hL χ D a b β θ R hW₂ lst hlst (p / 3) (by positivity)
  refine ⟨bs, 1, hbs, one_pos, fun ν ρ hρ => ?_⟩
  obtain ⟨C, n₀, hC, -, h10⟩ := h10 ρ hρ.le
  obtain ⟨C', hC', hpin⟩ := hpin ν ρ hρ.le
  refine ⟨C + C' + Real.exp n₀, by positivity, fun {Ω _ P} S t ht n Tst hT hT' => ?_⟩
  have := S.isProbabilityMeasure
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [one_mul]
  rcases lt_or_ge n n₀ with hn | hn
  · refine off_of_one_le ?_ _
    have h1 : (1 : ℝ) ≤ Real.exp n₀ * Real.exp (-n) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by have : (n : ℝ) ≤ n₀ := by exact_mod_cast hn.le
                                                     linarith)
    have h2 : 0 ≤ (C + C') * Real.exp (-n) := by positivity
    linarith [add_mul (C + C') (Real.exp n₀) (Real.exp (-n))]
  have ht0 := hW.pos_of_mem ht
  have hfld : ∀ r : ℝ, IsFld K P (nf S ν) r := fun r => Or.inl (isField_nf hd S ν)
  have hr : ∀ j : ℤ, 0 < A ^ (-j) := fun j => zpow_pos hA0 _
  have h1 := fun (z : Space d) (j : ℤ) => h9 t ht t ht P (nf S ν) z (A ^ (-j)) (hr j) (hfld _)
  have h2 := fun (z : Space d) (j : ℤ) => hL t ht P (nf S ν) z (A ^ (-j)) (hr j) (hfld _)
  choose E₁ hE₁ hE₁' h1 using h1
  choose E₂ hE₂ hE₂' h2 using h2
  have h3 := h10 P (nf S ν) (hfld 1) n (fun z j => (E₁ z j ∪ E₂ z j) ∪ (Tst z j.toNat)ᶜ) hn fun j hj z => by
    have hj' := Finset.mem_Icc.1 hj
    have hjn : ((j.toNat : ℕ) : ℤ) = j := by omega
    have hmem : j.toNat ∈ Finset.Icc 1 (2 * n) := Finset.mem_Icc.2 (by omega)
    obtain ⟨F, hF, hTF⟩ := hT z j.toNat hmem
    refine ⟨P2.loc_union (P2.loc_union (hE₁ z j) (hE₂ z j)) ⟨Fᶜ, ?_, hTF.compl⟩, ?_⟩
    · rw [restrictionSigma_nf]
      have e : rad A j.toNat = A ^ (-j) := by rw [Lvl.rad, hjn]
      rw [e] at hF
      exact hF.compl
    · refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans (add_le_add (hE₁' z j) (hE₂' z j))) (hT' z j.toNat hmem)).trans_eq ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have h4 : ∀ᵐ ω ∂P, ∀ (m : Fin d → ℤ) (j : ℤ),
      (ω ∉ E₁ (P2.lpt w A m j) j → BandGood (fun t => (D t (nf S ν ω)).toExtMetric) (fun t => unitS (pinA d) χ t (nf S ν ω) (P2.lpt w A m j) (A ^ (-j))) {t} {t} cI (θ₅ / (K₁ * R)) B b₀ R .round (P2.lpt w A m j) (A ^ (-j)) (11 / 2) 6 7 8) ∧
      (ω ∉ E₂ (P2.lpt w A m j) j → ∀ e ∈ lst, ENNReal.ofReal (bs * unitS (pinA d) χ t (nf S ν ω) (P2.lpt w A m j) (A ^ (-j))) ≤ armCost .round (D t (nf S ν ω)).toExtMetric (P2.lpt w A m j) (A ^ (-j)) e.1 e.2) :=
    ae_all_iff.2 fun m => ae_all_iff.2 fun j => (h1 _ j).and (h2 _ j)
  have h6 := (h3.and (hpin S n) (by positivity) (by positivity)).le (q := (C + C' + Real.exp n₀) * Real.exp (-n)) (by
    rw [neg_one_mul]
    have : 0 ≤ Real.exp n₀ * Real.exp (-n) := by positivity
    linarith [add_mul (C + C') (Real.exp n₀) (Real.exp (-n)), add_mul C C' (Real.exp (-n))])
  refine h6.of_ae (h4.mono fun ω h4 h7 x hx => ?_)
  obtain ⟨h7, h8⟩ := h7
  obtain ⟨h8, h8'⟩ := h8 x hx
  obtain ⟨u1, u2⟩ := units_det (z := fun j => ctr w A n j x) hA1 ht0 ht.2 (hΛ t ht) h8 h8'
  have hcnt := h7 x (mem_closedBall_zero_iff.1 hx) 1 (2 * n) le_rfl le_rfl (by
    rw [Int.card_Icc, show ((2 * n : ℤ) + 1 - 1).toNat = 2 * n by omega]; push_cast; linarith)
  have hbad := count (Bad := fun j => ω ∈ (E₁ (Sep.site w A (2 * n) j x) j ∪ E₂ (Sep.site w A (2 * n) j x) j) ∪ (Tst (Sep.site w A (2 * n) j x) j.toNat)ᶜ) hcnt
  have hrad : ∀ j, 0 < rad A j := fun j => zpow_pos hA0 _
  have hs : ∀ j, 0 < unitS (pinA d) χ t (nf S ν ω) (ctr w A n j x) (rad A j) := fun j => unitS_pos _ _ _ _ _ (hrad j)
  have hctr : ∀ j : ℕ, ∃ m : Fin d → ℤ, Sep.site w A (2 * n) j x = P2.lpt w A m j := fun j => P2.site_eq_lpt w A _ _ x
  obtain ⟨I, i1, i2, i3, i4⟩ := DSeam.spans_of_levels (D := (D t (nf S ν ω)).toExtMetric) (x := x) (n := n) (Aη := R * (θ₅ / (K₁ * R))) (B₀ := R * B) (C₄ := C₄) (C₅ := C₅) (C₆ := C₅) (K₁ := K₁) hw hw' hA2 hK₁ (by positivity) (by positivity) hθ₅
    (le_of_eq (by field_simp)) hMs h5 (s := fun j => unitS (pinA d) χ t (nf S ν ω) (ctr w A n j x) (rad A j))
    (G := fun j : ℕ => ¬ ω ∈ (E₁ (Sep.site w A (2 * n) j x) j ∪ E₂ (Sep.site w A (2 * n) j x) j) ∪ (Tst (Sep.site w A (2 * n) j x) (j : ℤ).toNat)ᶜ) hs
    (fun j hj => by
      obtain ⟨m, hm⟩ := hctr j
      have h11 := (h4 m j).1
      rw [← hm] at h11
      exact DSeam.joins_of_bandGood (h11 fun h => hj (Or.inl (Or.inl h))) hcI.le (hs j) (by positivity) hB.le hR0.le)
    (by
      refine le_of_eq_of_le ?_ hbad
      congr 2; ext j; simp only [Finset.mem_filter, not_not]) u1 (fun i hi => (u2 i hi).1)
  refine ⟨I, i1, i2, fun i hi => ?_⟩
  have hG := i3 i hi
  obtain ⟨m, hm⟩ := hctr i
  have h11 := (h4 m i).2
  rw [← hm] at h11
  exact ⟨fun _ => by_contra fun h => hG (Or.inr h), (u2 i (i1 hi)).1, (u2 i (i1 hi)).2, h11 fun h => hG (Or.inl (Or.inr h)), i4 i hi⟩

/-- **`StD6`** -/
theorem main (hd : 2 ≤ d) : StD6 d :=
  main_of hd (fun K => have h5 : StB5 d K := B5.main (B3.main K); B7.main h5 (B6.main h5)) B9.main

end ChargeContinuity.D6
