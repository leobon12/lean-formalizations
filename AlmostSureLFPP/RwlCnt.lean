import AlmostSureLFPP.JonMain
import NonposCharge.Proofs.S10LocC
import NonposCharge.Proofs.S11BindContact

/-!
# Step C6, deterministic part 1: contact at many levels gives the splicing property

* `Cnt F`: for every cube `Q_R` there is a constant `C` such that at arbitrarily large `m`, for all large `n`, every point of the mesh of size `2^{-m}/100` in `Q_R` has contact with constant `C` for `F n` at half of the levels `1,…,m`.
* `Cnt.weyl`: this property is kept by continuous weights which converge.
* `Cnt.spl`: it implies the clause `spl` of `S10Loc.Good`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs NonposCharge.Proofs.S10Loc AlmostSureLFPP.Skel
open NonposCharge.Proofs.Bind (isCurve_sub len_mono intDist_le_len_sub cbox_symm cbox_trans cbox_le notMem_obox_of_near)
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal

namespace AlmostSureLFPP.Rwl
variable {d : ℕ}

/-! ### Levels -/

theorem rad_pow (j : ℕ) : (rad j : ℝ) = (2⁻¹ : ℝ) ^ j := by
  change (2 : ℝ) ^ (-(j : ℝ)) = _
  rw [inv_pow, Real.rpow_neg two_pos.le, Real.rpow_natCast]

theorem rad_anti {i j : ℕ} (h : i ≤ j) : (rad j : ℝ) ≤ rad i := by
  rw [rad_pow, rad_pow]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem rad_le_one (j : ℕ) : (rad j : ℝ) ≤ 1 := by simpa [rad_pow] using rad_anti (Nat.zero_le j)

theorem disjoint_levels (w : Space d) {i k : ℕ} (h : i + 2 ≤ k) : Disjoint (buf w (rad i)) (buf w (rad k)) := by
  refine (disjoint_buf w ?_).symm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [rad_pow, rad_pow, pow_add, pow_add]
  have h1 : (0 : ℝ) < 2⁻¹ ^ i := by positivity
  have h2 : (2⁻¹ : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left h2 h1.le]

/-- every second element of a set of levels -/
theorem pick {S : Finset ℕ} {N : ℕ} (h : 2 * N ≤ S.card) : ∃ g : Fin N → ℕ, (∀ i, g i ∈ S) ∧ ∀ i k, i < k → g i + 2 ≤ g k := by
  let f := S.orderEmbOfFin rfl
  refine ⟨fun i => f ⟨2 * i, by omega⟩, fun i => S.orderEmbOfFin_mem rfl _, fun i k hik => ?_⟩
  change f ⟨2 * i, by omega⟩ + 2 ≤ f ⟨2 * k, by omega⟩
  have h0 : i.1 < k.1 := hik
  have h1 : f ⟨2 * i, by omega⟩ < f ⟨2 * i + 1, by omega⟩ := f.strictMono (Fin.mk_lt_mk.2 (by omega))
  have h2 : f ⟨2 * i + 1, by omega⟩ < f ⟨2 * k, by omega⟩ := f.strictMono (Fin.mk_lt_mk.2 (by omega))
  omega

/-- a mesh point close to a point of `Q_R` -/
theorem exists_mesh (m : ℕ) {R : ℝ} {x : Space d} (hx : x ∈ cbox 0 R) : ∃ z ∈ mesh d m ∩ cbox 0 (R + 1), z ∈ cbox x (rad m / 20) := by
  have h0 : (0 : ℝ) < rad m := (rad m).2
  have h1 := rad_le_one m
  have hh : (0 : ℝ) < rad m / 100 := by linarith
  refine ⟨WithLp.toLp 2 fun i => (round (x i / (rad m / 100)) : ℝ) * (rad m / 100), ?_⟩
  have key : ∀ i, |(round (x i / (rad m / 100)) : ℝ) * (rad m / 100) - x i| ≤ rad m / 20 := fun i => by
    have h2 := abs_sub_round (x i / (rad m / 100))
    have h3 : (round (x i / (rad m / 100)) : ℝ) * (rad m / 100) - x i = -((x i / (rad m / 100) - round (x i / (rad m / 100))) * (rad m / 100)) := by field_simp; ring
    rw [h3, abs_neg, abs_mul, abs_of_pos hh]
    nlinarith
  refine ⟨⟨⟨fun i => round (x i / (rad m / 100)), fun i => rfl⟩, fun i => ?_⟩, key⟩
  have h2 := hx i
  have h3 := key i
  simp only [PiLp.zero_apply, sub_zero] at h2 ⊢
  rw [abs_le] at h2 h3 ⊢
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

/-! ### Arms -/

theorem hasArm_of {G : ExtMetric (Space d)} (hG : IsLocallyRegular G) {Q : ℝ → Space d} {a b : ℝ} (hQ : G.IsCurve Q a b) (hL : G.len Q a b ≠ ∞) {w : Space d} {ρ : ℝ} (hρ : 0 < ρ)
    (h₁ : ∃ t ∈ Icc a b, Q t ∈ cbox w ρ) (h₂ : ∃ t ∈ Icc a b, Q t ∉ obox w (2 * ρ)) : HasArm G w ρ Q a b := by
  obtain ⟨s, hs, t, ht, hst, hin, hends⟩ := Proofs.exists_arm (isCurve_continuousOn hG hQ) w hρ (by linarith : ρ < 2 * ρ) h₁ h₂
  have hc : G.IsCurve Q s t := isCurve_sub hQ hs.1 hst.le ht.2
  have hl : G.len Q s t ≠ ∞ := ne_top_of_le_ne_top hL (len_mono G Q hs.1 ht.2)
  refine ⟨s, t, hs.1, hst.le, ht.2, ?_⟩
  rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨⟨hc, hl, hin⟩, h1, h2⟩
  · refine Or.inr ⟨⟨Bind.isCurve_reverse hc, by rwa [G.len_reverse Q hst.le], fun u hu => hin _ ⟨by linarith [hu.2], by linarith [hu.1]⟩⟩, ?_, ?_⟩
    · simpa using h2
    · simpa using h1

/-! ### Contact under a weight -/

theorem Contact.weyl {E : ExtMetric (Space d)} (hE : IsLocallyRegular E) {g : C(Space d, ℝ)} {z : Space d} {r C b : ℝ} (hr : 0 < r) (hg : ∀ x ∈ buf z r, |g x| ≤ b) (h : Contact E z r C) :
    Contact (weylMet E (ew g)) z r (Real.exp b * C * Real.exp b) := by
  intro P₁ a₁ b₁ P₂ a₂ b₂ h₁ h₂
  have key : ∀ {P : ℝ → Space d} {s t : ℝ}, IsArm (weylMet E (ew g)) z r P s t → IsArm E z r P s t ∧ E.len P s t ≤ ENNReal.ofReal (Real.exp b) * (weylMet E (ew g)).len P s t := fun {P s t} hP => by
    obtain ⟨q1, q2⟩ := (weylMet_curve_iff hE (ew_cont g) (ew_pos _) P s t).1 ⟨hP.curve, hP.finite⟩
    refine ⟨⟨⟨q1, q2, hP.mapsTo⟩, hP.left, hP.right⟩, ?_⟩
    have h5 := mul_len_le hE (ew_cont g) (ew_pos _) q1 (m := Real.exp (-b)) fun u hu => (ew_le (hg _ (shl_subset_buf z hr (hP.mapsTo hu)))).2
    calc E.len P s t = ENNReal.ofReal (Real.exp b) * (ENNReal.ofReal (Real.exp (-b)) * E.len P s t) := by rw [← mul_assoc, exp_mul_exp_neg, one_mul]
      _ ≤ _ := mul_le_mul' le_rfl h5
  obtain ⟨k₁, l₁⟩ := key h₁
  obtain ⟨k₂, l₂⟩ := key h₂
  have h3 : intSetDist (weylMet E (ew g)) (buf z r) (tr P₁ a₁ b₁) (tr P₂ a₂ b₂) ≤ ENNReal.ofReal (Real.exp b) * intSetDist E (buf z r) (tr P₁ a₁ b₁) (tr P₂ a₂ b₂) := by
    have hb0 : ENNReal.ofReal (Real.exp b) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    simp only [intSetDist, ENNReal.mul_iInf_of_ne hb0 ENNReal.ofReal_ne_top]
    exact iInf₂_mono fun x _ => iInf₂_mono fun y _ => intDist_weylMet_le_mul hE (ew_cont _) (ew_pos _) (Real.exp_pos _) (fun u hu => (ew_le (hg u hu)).1) x y
  calc _ ≤ ENNReal.ofReal (Real.exp b) * (ENNReal.ofReal C * (E.len P₁ a₁ b₁ + E.len P₂ a₂ b₂)) := h3.trans (mul_le_mul' le_rfl (h _ _ _ _ _ _ k₁ k₂))
    _ ≤ ENNReal.ofReal (Real.exp b) * (ENNReal.ofReal C * (ENNReal.ofReal (Real.exp b) * (weylMet E (ew g)).len P₁ a₁ b₁ + ENNReal.ofReal (Real.exp b) * (weylMet E (ew g)).len P₂ a₂ b₂)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl (add_le_add l₁ l₂))
    _ = _ := by rw [ENNReal.ofReal_mul' (Real.exp_pos b).le, ENNReal.ofReal_mul (Real.exp_pos b).le]; ring

/-! ### Contact at many levels -/

open Classical in
/-- the good levels `1 ≤ j ≤ m` at `z` -/
def lev (F : ExtMetric (Space d)) (C : ℝ) (z : Space d) (m : ℕ) : Finset ℕ := (Finset.Icc 1 m).filter fun j => Contact F z (rad j) C

/-- contact at half of the levels, at all mesh points, for arbitrarily large `m` -/
def Cnt (F : ℕ → ExtMetric (Space d)) : Prop :=
  ∀ R : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∀ᶠ n in atTop, ∀ z ∈ mesh d m ∩ cbox 0 (R : ℝ), m ≤ 2 * (lev (F n) C z m).card

theorem buf_sub_box {z : Space d} {j : ℕ} {R : ℝ} (hz : z ∈ cbox 0 R) : buf z (rad j) ⊆ cbox 0 (R + 3) := fun x hx =>
  cbox_le (cbox_trans (fun i => (hx.1 i).le) hz) (by linarith [rad_le_one j])

theorem Cnt.weyl {F : ℕ → ExtMetric (Space d)} (h : Cnt F) (hF : ∀ n, IsLocallyRegular (F n)) {g : ℕ → C(Space d, ℝ)} {g₀ : C(Space d, ℝ)} (hg : Tendsto g atTop (𝓝 g₀)) :
    Cnt fun n => weylMet (F n) (ew (g n)) := by
  classical
  intro R
  obtain ⟨C, hC, h⟩ := h R
  obtain ⟨b, -, hb⟩ := exists_bound hg (isCompact_cbox (0 : Space d) (R + 3))
  refine ⟨Real.exp b * C * Real.exp b, by positivity, fun N => ?_⟩
  obtain ⟨m, hm, h⟩ := h N
  refine ⟨m, hm, h.mono fun n hn z hz => (hn z hz).trans (Nat.mul_le_mul_left _ (Finset.card_le_card fun j hj => ?_))⟩
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
  exact Finset.mem_filter.2 ⟨h1, Contact.weyl (hF n) (rad j).2 (fun x hx => hb n x (buf_sub_box hz.2 hx)) h2⟩

/-- **The splicing property.** -/
theorem Cnt.spl {F : ℕ → ExtMetric (Space d)} (h : Cnt F) (hF : ∀ n, IsLocallyRegular (F n)) (y : Space d) (r ε : ℝ) (hr : 0 < r) (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop,
    ∀ (P P' : ℝ → Space d) (a b a' b' : ℝ), (F n).IsCurve P a b → (F n).len P a b ≠ ∞ → (F n).IsCurve P' a' b' → (F n).len P' a' b' ≠ ∞ →
      (∃ t ∈ Icc a b, P t ∈ cbox y η) → (∃ t ∈ Icc a b, P t ∉ obox y r) → (∃ t ∈ Icc a' b', P' t ∈ cbox y η) → (∃ t ∈ Icc a' b', P' t ∉ obox y r) →
      ∃ t ∈ Icc a b, ∃ t' ∈ Icc a' b', intDist (F n) (cbox y r) (P t) (P' t') ≤ ENNReal.ofReal ε * ((F n).len P a b + (F n).len P' a' b') := by
  classical
  obtain ⟨R, hR⟩ : ∃ R : ℕ, y ∈ cbox 0 (R : ℝ) := by
    obtain ⟨R, hR⟩ := exists_nat_ge ‖y‖
    exact ⟨R, fun i => by simpa using (PiLp.norm_apply_le y i).trans hR⟩
  obtain ⟨C, hC, h⟩ := h (R + 1)
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  have hN0 : 0 < N := by exact_mod_cast (by positivity : 0 < C / ε).trans hN
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ℕ, 3 * (2⁻¹ : ℝ) ^ j₀ < r := by
    obtain ⟨j₀, h⟩ := exists_pow_lt_of_lt_one (show 0 < r / 3 by positivity) (show (2⁻¹ : ℝ) < 1 by norm_num)
    exact ⟨j₀, by linarith⟩
  obtain ⟨m, hm, h⟩ := h (2 * j₀ + 4 * N)
  have hm0 : (0 : ℝ) < rad m := (rad m).2
  refine ⟨min (rad m / 20) (r / 2), by positivity, h.mono fun n hn P P' a b a' b' hP hPl hP' hPl' h1 h2 h3 h4 => ?_⟩
  obtain ⟨z, ⟨hz, hz'⟩, hzy⟩ := exists_mesh m hR
  have hcard := hn z ⟨hz, by push_cast; exact hz'⟩
  set S := (lev (F n) C z m).filter fun j => j₀ < j with hS
  have hS2 : 2 * N ≤ S.card := by
    have h5 : (lev (F n) C z m).card ≤ S.card + (Finset.Icc 1 j₀).card := by
      refine (Finset.card_le_card fun j hj => ?_).trans (Finset.card_union_le _ _)
      by_cases hj' : j₀ < j
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hj, hj'⟩)
      · exact Finset.mem_union_right _ (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 (Finset.mem_filter.1 hj).1).1, not_lt.1 hj'⟩)
    rw [Nat.card_Icc] at h5
    omega
  have hSj : ∀ j ∈ S, Contact (F n) z (rad j) C ∧ (rad m : ℝ) ≤ rad j ∧ 3 * (rad j : ℝ) < r := fun j hj => by
    obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hj
    obtain ⟨h7, h8⟩ := Finset.mem_filter.1 h5
    refine ⟨h8, rad_anti (Finset.mem_Icc.1 h7).2, ?_⟩
    have h9 := rad_anti h6.le
    rw [rad_pow j₀] at h9
    linarith
  obtain ⟨g, hg, hg2⟩ := pick hS2
  have hin : ∀ {Q : ℝ → Space d} {s t : ℝ}, (F n).IsCurve Q s t → (F n).len Q s t ≠ ∞ → (∃ u ∈ Icc s t, Q u ∈ cbox y (min (rad m / 20) (r / 2))) → (∃ u ∈ Icc s t, Q u ∉ obox y r) →
      ∀ i, HasArm (F n) z (rad (g i)) Q s t := fun {Q s t} hQ hQl ⟨u, hu, hu'⟩ ⟨u₂, hu₂, hu₂'⟩ i => by
    obtain ⟨-, h6, h7⟩ := hSj _ (hg i)
    refine hasArm_of (hF n) hQ hQl (rad (g i)).2 ⟨u, hu, cbox_le (cbox_trans hu' (cbox_symm hzy)) ?_⟩ ⟨u₂, hu₂, fun h8 => hu₂' fun k => ?_⟩
    · linarith [min_le_left ((rad m : ℝ) / 20) (r / 2)]
    · have h9 := abs_lt.1 (h8 k); have h10 := abs_le.1 (hzy k)
      exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hlink : Linked (F n) C N (cbox y r) P a b P' a' b' := by
    refine ⟨fun _ => z, fun i => rad (g i), fun i => ⟨(rad (g i)).2, fun x hx k => ?_, (hSj _ (hg i)).1, hin hP hPl h1 h2 i, hin hP' hPl' h3 h4 i⟩, fun i k hik => ?_⟩
    · obtain ⟨-, h6, h7⟩ := hSj _ (hg i)
      have h9 := abs_lt.1 (hx.1 k); have h10 := abs_le.1 (hzy k)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · rcases lt_or_gt_of_ne hik with h | h
      · exact disjoint_levels z (hg2 i k h)
      · exact (disjoint_levels z (hg2 k i h)).symm
  have hd := Jon.linked_dist hN0 hC.le hlink
  set L := (F n).len P a b + (F n).len P' a' b' with hL
  have hL1 : L ≠ ∞ := ENNReal.add_ne_top.2 ⟨hPl, hPl'⟩
  have hL0 : L ≠ 0 := fun h0 => by
    obtain ⟨t, ht, ht'⟩ := h1
    obtain ⟨u, hu, hu'⟩ := h2
    have h6 : intDist (F n) univ (P t) (P u) ≤ (F n).len P a b := intDist_le_len_sub hP (mapsTo_univ _ _) ht hu
    rw [(add_eq_zero.1 h0).1] at h6
    have h5 : edist ((F n).pt (P t)) ((F n).pt (P u)) = 0 := le_antisymm ((LQGMetric.MetricGeometry.edist_le_internalEDist _ _ _).trans h6) zero_le
    have h6 : P t = P u := ((F n).eq_zero_iff _ _).1 h5
    refine hu' (h6 ▸ fun i => (ht' i).trans_lt ?_)
    linarith [min_le_right ((rad m : ℝ) / 20) (r / 2)]
  have hlt : intSetDist (F n) (cbox y r) (tr P a b) (tr P' a' b') < ENNReal.ofReal ε * L := by
    refine hd.trans_lt ?_
    rw [ENNReal.mul_lt_mul_iff_left hL0 hL1]
    refine (ENNReal.ofReal_lt_ofReal_iff hε).2 ?_
    rw [div_lt_iff₀ (by exact_mod_cast hN0)]
    rwa [div_lt_iff₀ hε, mul_comm] at hN
  simp only [intSetDist, iInf_lt_iff] at hlt
  obtain ⟨_, ⟨t, ht, rfl⟩, _, ⟨t', ht', rfl⟩, h5⟩ := hlt
  exact ⟨t, ht, t', ht', h5.le⟩

end AlmostSureLFPP.Rwl
