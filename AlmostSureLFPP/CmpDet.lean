import AlmostSureLFPP.CmpLevel

/-!
# Step B6, second part: the comparison for one realization

`split_levels`: a set of `≥ m/10` levels is cut into a lower and an upper part with a gap of 7 levels, both with `≥ m/30` levels.
`radii_of`: `≥ m/60` levels contain `2⌊m/1000⌋+1` levels whose radii have ratios `≥ 100`.
`allPart_of`: J2 at the levels of the band: the start radius is taken from the lower part, the other radii from the upper part.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal

namespace AlmostSureLFPP.Cmp
variable {d : ℕ}

theorem split_levels {J : Finset ℕ} {m : ℕ} (hm : 3000 ≤ m) (hJ : m ≤ 10 * J.card) :
    ∃ t : ℕ, m ≤ 30 * (J.filter fun j => j ≤ t).card ∧ m ≤ 30 * (J.filter fun j => t + 7 ≤ j).card := by
  have hex : ∃ t : ℕ, m ≤ 30 * (J.filter fun j => j ≤ t).card := ⟨J.sup id, by
    have h : (J.filter fun j => j ≤ J.sup id) = J := Finset.filter_true_of_mem fun j hj => Finset.le_sup (f := id) hj
    rw [h]; omega⟩
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  set t := Nat.find hex with ht
  have h1 : 30 * (J.filter fun j => j < t).card < m := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · rw [h0]; simp; omega
    · have h2 := Nat.find_min hex (m := t - 1) (by omega)
      have h3 : (J.filter fun j => j < t) = J.filter fun j => j ≤ t - 1 := Finset.filter_congr fun j _ => by omega
      rw [h3]; omega
  have h2 : J ⊆ (J.filter fun j => j < t) ∪ (Finset.Icc t (t + 6) ∪ J.filter fun j => t + 7 ≤ j) := fun j hj => by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    rcases lt_or_ge j t with h | h
    · exact .inl ⟨hj, h⟩
    · rcases le_or_gt j (t + 6) with h' | h'
      · exact .inr (.inl ⟨h, h'⟩)
      · exact .inr (.inr ⟨hj, by omega⟩)
  have h3 := (Finset.card_le_card h2).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  rw [Nat.card_Icc] at h3
  omega

theorem rad_pos (j : ℕ) : (0 : ℝ) < rad j := (rad j).2

theorem rad_anti {i j : ℕ} (h : i ≤ j) : (rad j : ℝ) ≤ rad i := by
  rw [rad_eq, rad_eq, one_mul, one_mul]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem rad_seven {i j : ℕ} (h : i + 7 ≤ j) : 100 * (rad j : ℝ) ≤ rad i := by
  refine (mul_le_mul_of_nonneg_left (rad_anti h) (by norm_num)).trans ?_
  have h1 : (rad (i + 7) : ℝ) = rad i * (1 / 128) := by rw [rad_eq, rad_eq, pow_add]; norm_num
  linarith [rad_pos i]

theorem rad_inj {i j : ℕ} (h : (rad i : ℝ) = rad j) : i = j := by
  rw [rad_eq, rad_eq, one_mul, one_mul] at h
  exact pow_right_injective₀ (by norm_num) (by norm_num) h

theorem radii_of {S : Finset ℕ} {m : ℕ} (hm : 3000 ≤ m) (hS : m ≤ 60 * S.card) :
    ∃ S' : Finset ℝ, 2 * (m / 1000) + 1 ≤ S'.card ∧ (∀ r ∈ S', ∃ j ∈ S, r = rad j) ∧ ∀ r ∈ S', ∀ r' ∈ S', r < r' → 100 * r ≤ r' := by
  classical
  obtain ⟨y, _, hy⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to (s := S) (t := Finset.range 7) (f := fun j => j % 7) (n := 2 * (m / 1000) + 1)
    (fun j _ => Finset.mem_range.2 (Nat.mod_lt _ (by norm_num))) ⟨0, by simp⟩ (by rw [Finset.card_range]; omega)
  refine ⟨(S.filter fun j => j % 7 = y).image fun j => (rad j : ℝ), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ fun i j h => rad_inj h]; exact hy
  · intro r hr
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hr
    exact ⟨j, (Finset.mem_filter.1 hj).1, rfl⟩
  · intro r hr r' hr' hlt
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hr'
    have h1 := (Finset.mem_filter.1 hj).2
    have h2 := (Finset.mem_filter.1 hi).2
    have h3 : i < j := by
      by_contra h
      exact absurd (rad_anti (not_lt.1 h)) (not_le.2 hlt)
    exact rad_seven (by omega)

/-- a mesh point close to a point of `Q_R` -/
theorem exists_mesh (m : ℕ) {R : ℝ} {x : Space d} (hx : x ∈ cbox 0 R) : ∃ z ∈ mesh d m ∩ cbox 0 (R + 1), z ∈ cbox x (rad m / 20) := by
  have h0 := rad_pos m
  have h1 : (rad m : ℝ) ≤ 1 := by simpa [rad_eq] using rad_anti (Nat.zero_le m)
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

/-- the conclusion of J2 for given `θ, H, C` -/
def J2At (d : ℕ) (θ H C : ℝ) : Prop :=
  ∀ (F G : ExtMetric (Space d)), EucCont F → EucCont G → ∀ (P : ℝ → Space d) (a b : ℝ), FinCurve F univ P a b →
  ∀ (K τ ρ r₀ r₁ R₀ μF μG : ℝ) (n₁ : ℕ), 0 < K → 0 ≤ τ → τ ≤ θ / 2 → 0 ≤ ρ → ρ ≤ r₀ / 20 → 0 < r₀ → r₀ ≤ r₁ → 100 * r₁ ≤ R₀ → 0 < μF → 0 < μG →
  (∀ (Q : ℝ → Space d) (s t : ℝ), FinCurve F (nb (10 * R₀) (tr P a b)) Q s t → Wide Q s t (r₀ / 2) → ENNReal.ofReal μF ≤ F.len Q s t) →
  (∀ (Q : ℝ → Space d) (s t : ℝ), FinCurve G (nb (10 * R₀) (tr P a b)) Q s t → Wide Q s t (r₀ / 2) → ENNReal.ofReal μG ≤ G.len Q s t) →
  (F.len P a b).toReal ≤ μF * θ⁻¹ ^ n₁ → C * K * (F.len P a b).toReal ≤ μG * θ⁻¹ ^ n₁ →
  (∀ t ∈ Icc a b, ∃ z ∈ cbox (P t) (r₀ / 20), ∃ S : Finset ℝ, 2 * n₁ + 1 ≤ S.card ∧ (∀ r ∈ S, r₀ ≤ r ∧ r ≤ r₁ ∧ JoinAt F G z r ρ τ (H * K)) ∧ ∀ r ∈ S, ∀ r' ∈ S, r < r' → 100 * r ≤ r') →
  (∃ z ∈ cbox (P a) (R₀ / 20), StartAt F G z R₀ ρ (H * K)) →
    Partner G P a b (10 * R₀) (ENNReal.ofReal (C * K) * F.len P a b)

theorem ten_rad {m j : ℕ} (hm : 3000 ≤ m) (hj : m ≤ 4 * j) : 10 * (rad j : ℝ) ≤ (2 : ℝ) ^ (-((m : ℝ) / 8)) := by
  have h1 : (rad j : ℝ) = (2 : ℝ) ^ (-(j : ℝ)) := rfl
  have h2 : (10 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ) := by norm_num
  have h3 : (m : ℝ) ≤ 4 * j := by exact_mod_cast hj
  have h4 : (3000 : ℝ) ≤ m := by exact_mod_cast hm
  calc 10 * (rad j : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) := by rw [h1]; gcongr
    _ = (2 : ℝ) ^ (4 + -(j : ℝ)) := (Real.rpow_add two_pos _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

/-- **The comparison for one realization**, `F` source, `G` target. -/
theorem allPart_of {θ H C : ℝ} (hJ2 : J2At d θ H C) {F G : ExtMetric (Space d)} (hF : EucCont F) (hG : EucCont G) {R M K τ ρ μ : ℝ} {m t : ℕ} {J : Finset ℕ} (hC : 0 < C) (hK : 0 < K) (hτ : 0 ≤ τ) (hτθ : τ ≤ θ / 2)
    (hρ : 0 ≤ ρ) (hρm : ρ ≤ rad m / 20) (hμ : 0 < μ) (hm : 3000 ≤ m) (hJ : J ⊆ band m)
    (h1 : ∀ z ∈ mesh d m ∩ cbox 0 (R + 1), ∃ j ∈ J, j ≤ t ∧ Lev F G z (rad j) ρ τ (H * K))
    (h2 : ∀ z ∈ mesh d m ∩ cbox 0 (R + 1), ∃ S : Finset ℕ, m ≤ 60 * S.card ∧ ∀ j ∈ S, j ∈ J ∧ t + 7 ≤ j ∧ Lev F G z (rad j) ρ τ (H * K))
    (h3 : LongGE F (R + 1) (rad (m + 1)) μ) (h4 : LongGE G (R + 1) (rad (m + 1)) μ) (hM : 0 < M) (h5 : M ≤ μ * θ⁻¹ ^ (m / 1000)) (h6 : C * K * M ≤ μ * θ⁻¹ ^ (m / 1000)) :
    AllPart F G R M (C * K) ((2 : ℝ) ^ (-((m : ℝ) / 8))) := by
  intro P a b hP hlen
  have hab : a ≤ b := hP.curve.1
  have band_le : ∀ j ∈ J, j ≤ m ∧ m ≤ 4 * j := fun j hj => by
    have := Finset.mem_filter.1 (hJ hj)
    exact ⟨Nat.lt_succ_iff.1 (Finset.mem_range.1 this.1), this.2⟩
  obtain ⟨z₀, hz₀, hz₀P⟩ := exists_mesh m (hP.mapsTo (left_mem_Icc.2 hab))
  obtain ⟨j₀, hj₀, hj₀t, hlev⟩ := h1 z₀ hz₀
  -- the upper part is not empty
  have ht : t + 7 ≤ m := by
    obtain ⟨S, hS, hS'⟩ := h2 z₀ hz₀
    obtain ⟨j, hj⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
    exact (hS' j hj).2.1.trans (band_le j (hS' j hj).1).1
  have h10 : 10 * (rad j₀ : ℝ) ≤ (2 : ℝ) ^ (-((m : ℝ) / 8)) := ten_rad hm (band_le j₀ hj₀).2
  have h11 : 10 * (rad j₀ : ℝ) ≤ 1 := h10.trans (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith))
  have hnb : nb (10 * (rad j₀ : ℝ)) (tr P a b) ⊆ cbox 0 (R + 1) := by
    rintro x ⟨_, ⟨s, hs, rfl⟩, hx⟩ i
    have e1 := hP.mapsTo hs i
    have e2 := abs_add_le (x i - P s i) (P s i - (0 : Space d) i)
    rw [sub_add_sub_cancel] at e2
    linarith [hx i]
  have hr : (rad m : ℝ) / 2 = rad (m + 1) := by rw [rad_eq, rad_eq, pow_succ]; ring
  have hL : (F.len P a b).toReal ≤ M := ENNReal.toReal_le_of_le_ofReal hM.le hlen
  refine (hJ2 F G hF hG P a b ⟨hP.curve, hP.finite, fun _ _ => mem_univ _⟩ K τ ρ (rad m) (rad (t + 7)) (rad j₀) μ μ (m / 1000) hK hτ hτθ hρ hρm (rad_pos m) (rad_anti ht) (rad_seven (by omega)) hμ hμ
    (fun Q s t hQ hw => h3 Q s t ⟨hQ.curve, hQ.finite, hQ.mapsTo.mono_right hnb⟩ (hr ▸ hw)) (fun Q s t hQ hw => h4 Q s t ⟨hQ.curve, hQ.finite, hQ.mapsTo.mono_right hnb⟩ (hr ▸ hw))
    (hL.trans h5) ((mul_le_mul_of_nonneg_left hL (by positivity)).trans h6) (fun s hs => ?_) ⟨z₀, fun i => (hz₀P i).trans ?_, hlev.2⟩).mono h10 le_rfl
  · obtain ⟨z, hz, hzP⟩ := exists_mesh m (hP.mapsTo hs)
    obtain ⟨S, hS, hS'⟩ := h2 z hz
    obtain ⟨S', g1, g2, g3⟩ := radii_of hm hS
    refine ⟨z, hzP, S', g1, fun r hr => ?_, g3⟩
    obtain ⟨j, hj, rfl⟩ := g2 r hr
    obtain ⟨k1, k2, k3⟩ := hS' j hj
    exact ⟨rad_anti (band_le j k1).1, rad_anti k2, k3.1⟩
  · have := rad_anti (band_le j₀ hj₀).1
    linarith

end AlmostSureLFPP.Cmp
