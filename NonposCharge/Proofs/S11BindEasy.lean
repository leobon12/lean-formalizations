import NonposCharge.Proofs.S11BindSteps
import NonposCharge.Proofs.S11BindGeom
import NonposCharge.Proofs.S11BindConst
import NonposCharge.Proofs.S04LawCube

/-!
# `prop:binding`: the numbers (`Step05`), cubical sets (`Step07`), the time in `int A` (`Step08`), long excursions (`Step09`)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox isOpen_obox isClosed_cbox)
open HigherDimLFPP.Perc (Zd)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Bind

variable {d : ℕ}

/-! ### Step 5: numbers -/

theorem step05 : Step05 := by
  intro C₂ C h A₂ Etot emin ε' R L l₀ hC₂ hR hC hh hh8 hA₂ hE he hε' hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  set K : ℝ := 2 * C * L ^ 2 / h with hK
  have hK0 : 0 < K := by positivity
  set c : ℝ := (ε' / K) ^ R * (emin / (64 * (Etot + 1))) with hc
  have hc0 : 0 < c := by positivity
  have e1 : ∀ᶠ l : ℕ in atTop, (2 : ℝ) ^ (-(l : ℝ) / 2) ≤ h / 32 :=
    (eventually_two_pow 0 (m := 1 / 2) (by norm_num) (show 0 < h / 32 by positivity)).mono fun l hl => by
      rwa [show (0 : ℝ) - 1 / 2 * l = -(l : ℝ) / 2 by ring] at hl
  have e2 : ∀ᶠ l : ℕ in atTop, K * (2 : ℝ) ^ (-(9 / 10 : ℝ) * l) < ε' :=
    (eventually_two_pow 0 (m := 9 / 10) (by norm_num) (show 0 < ε' / K / 2 by positivity)).mono fun l hl => by
      rw [show (0 : ℝ) - 9 / 10 * l = -(9 / 10 : ℝ) * l by ring] at hl
      have h1 := mul_le_mul_of_nonneg_left hl hK0.le
      have h2 : K * (ε' / K / 2) = ε' / 2 := by field_simp
      linarith
  have e3 : ∀ᶠ l : ℕ in atTop, (2 : ℝ) ^ (0 - (l : ℝ)) ≤ c / (2 * A₂) := eventually_two_pow' 0 (by positivity)
  obtain ⟨l, h1, h2, h3, hl₀⟩ := (e1.and (e2.and (e3.and (eventually_ge_atTop l₀)))).exists
  set m : ℝ := (2 : ℝ) ^ (-(C₂ * l)) / (32 * (Etot + 1)) with hm
  have hp : (0 : ℝ) < (2 : ℝ) ^ (-(C₂ * l)) := by positivity
  have hp1 : (2 : ℝ) ^ (-(C₂ * l)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by have : (0 : ℝ) ≤ C₂ * l := by positivity
                                                                                              linarith)
  have hm0 : 0 < m := by positivity
  have hmE : m * (32 * (Etot + 1)) = (2 : ℝ) ^ (-(C₂ * l)) := by rw [hm]; field_simp
  obtain ⟨mu, hmu1, hmu2⟩ := exists_rat_btwn (show m / 2 < m by linarith)
  have hmu0 : (0 : ℝ) < mu := lt_trans (by linarith) hmu1
  have hmE0 : 0 ≤ m * Etot := by positivity
  refine ⟨l, mu, hl₀, h1, by exact_mod_cast hmu0, by linarith, ?_, h2, ?_⟩
  · have := mul_le_mul_of_nonneg_right hmu2.le hE
    linarith
  · have h4 : (ε' / (K * (2 : ℝ) ^ (-(9 / 10 : ℝ) * l))) ^ R = (ε' / K) ^ R * (2 : ℝ) ^ (9 / 10 * (R : ℝ) * l) := by
      have : ε' / (K * (2 : ℝ) ^ (-(9 / 10 : ℝ) * l)) = ε' / K * (2 : ℝ) ^ (9 / 10 * (l : ℝ)) := by
        rw [show -(9 / 10 : ℝ) * l = -(9 / 10 * l) by ring, Real.rpow_neg two_pos.le]; field_simp
      rw [this, mul_pow, ← Real.rpow_mul_natCast two_pos.le]
      congr 2; ring
    have h5 : (2 : ℝ) ^ (l : ℝ) ≤ (2 : ℝ) ^ (9 / 10 * (R : ℝ) * l) * (2 : ℝ) ^ (-(C₂ * l)) := by
      rw [← Real.rpow_add two_pos]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have := mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg l : (0 : ℝ) ≤ l)
      linarith
    have h6 : A₂ < c * (2 : ℝ) ^ (l : ℝ) := by
      rw [zero_sub, Real.rpow_neg two_pos.le] at h3
      have hp2 : (0 : ℝ) < (2 : ℝ) ^ (l : ℝ) := by positivity
      rw [inv_le_iff_one_le_mul₀ hp2] at h3
      have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * A₂ by positivity)
      have h7 : 2 * A₂ * (2 ^ (l : ℝ) * (c / (2 * A₂))) = c * (2 : ℝ) ^ (l : ℝ) := by field_simp
      linarith
    rw [h4]
    refine h6.trans_le ((mul_le_mul_of_nonneg_left h5 hc0.le).trans ?_)
    have h8 : c * ((2 : ℝ) ^ (9 / 10 * (R : ℝ) * l) * (2 : ℝ) ^ (-(C₂ * l))) = (ε' / K) ^ R * (2 : ℝ) ^ (9 / 10 * (R : ℝ) * l) * (m / 2 * emin) := by
      rw [hc, hm]; field_simp; ring
    rw [h8]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmu1.le he.le) (by positivity)

/-! ### Step 7: cubical sets -/

theorem exists_cubical {K : Set (Space d)} {ρ : ℝ} (hK : IsCompact K) (hρ : 0 < ρ) :
    ∃ T : Finset (ℤ × Zd d), K ⊆ interior (cubeUnion T) ∧ cubeUnion T ⊆ supNhd K ρ := by
  classical
  obtain ⟨m, hm⟩ := (eventually_two_pow' 0 (show 0 < ρ / 2 by positivity)).exists
  rw [zero_sub] at hm
  have hp : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℝ)) := by positivity
  have hfin := finite_gridCube_meets (m : ℝ) (isCompact_supNhd hK (ρ / 2)).isBounded
  have hcast : (((m : ℤ) : ℝ)) = (m : ℝ) := by norm_cast
  refine ⟨hfin.toFinset.image fun v => ((m : ℤ), v), fun x hx => ?_, ?_⟩
  · refine mem_interior.2 ⟨obox x (ρ / 2), fun y hy => ?_, isOpen_obox _ _, fun i => by simpa using by positivity⟩
    obtain ⟨v, hv⟩ := exists_mem_gridCube (m : ℝ) y
    exact mem_iUnion₂.2 ⟨((m : ℤ), v), Finset.mem_image.2 ⟨v, hfin.mem_toFinset.2 ⟨y, hv, x, hx, HigherDimLFPP.DGZ.obox_subset_cbox _ _ hy⟩, rfl⟩, by
      simpa only [hcast] using hv⟩
  · intro x hx
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨y, hy, hyK⟩ := hfin.mem_toFinset.1 hv
    simp only [hcast] at hxq
    refine supNhd_near (s := ρ / 2) (fun i => ?_) hyK (by linarith)
    have h1 := hxq i; have h2 := hy i
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem step07 : Step07 := by
  intro d K ρ hK hρ
  obtain ⟨T, h1, h2⟩ := exists_cubical hK (half_pos hρ)
  have hT : IsCompact (cubeUnion T) := (isCompact_supNhd hK _).of_isClosed_subset (isClosed_cubeUnion T) h2
  obtain ⟨T', h3, h4⟩ := exists_cubical hT (half_pos hρ)
  refine ⟨T, T', h1, h3, h4.trans ?_⟩
  rintro x ⟨y, hy, hxy⟩
  exact supNhd_near hxy (h2 hy) (by linarith)

/-! ### Step 8: the time in `A` -/

theorem cover_time {S : Skel d} (h : IsCells S) {s : ℝ} (hs : 0 ≤ s) : ∀ m : ℕ, m < S.n → s ≤ S.rm (m + 1) →
    s ∈ (⋃ k ∈ Finset.range S.n, Icc (S.rp k) (S.rm (k + 1))) ∪ ⋃ i ∈ Finset.Ioo 0 S.n, Icc (S.rm i) (S.rp i) := by
  intro m
  induction m with
  | zero => exact fun hm h1 => Or.inl (mem_iUnion₂.2 ⟨0, Finset.mem_range.2 hm, by rw [h.rp_zero]; exact hs, h1⟩)
  | succ m ih =>
    intro hm h1
    rcases le_total s (S.rm (m + 1)) with h2 | h2
    · exact ih (by omega) h2
    rcases le_total s (S.rp (m + 1)) with h3 | h3
    · exact Or.inr (mem_iUnion₂.2 ⟨m + 1, Finset.mem_Ioo.2 ⟨by omega, hm⟩, h2, h3⟩)
    · exact Or.inl (mem_iUnion₂.2 ⟨m + 1, Finset.mem_range.2 hm, h3, h1⟩)

theorem step08 : Step08 := by
  rintro d S hS T₀ P₀ hN ⟨φ, hφN, hφL⟩ A hA
  have hl := hS.lN_pos
  have hn := hS.n_pos
  set I : Set ℝ := ⋃ k ∈ Finset.range S.n, Icc (S.rp k) (S.rm (k + 1)) with hI
  have h1 : ENNReal.ofReal S.lN ≤ volume I + ENNReal.ofReal (S.lN / 8) := by
    have hcov : Icc 0 S.lN ⊆ I ∪ ⋃ i ∈ Finset.Ioo 0 S.n, Icc (S.rm i) (S.rp i) := fun s hs => by
      have := hS.two_le
      refine cover_time hS hs.1 (S.n - 1) (by omega) ?_
      rw [show S.n - 1 + 1 = S.n by omega, hS.rm_last]; exact hs.2
    calc ENNReal.ofReal S.lN = volume (Icc 0 S.lN) := by rw [Real.volume_Icc, sub_zero]
      _ ≤ volume I + volume (⋃ i ∈ Finset.Ioo 0 S.n, Icc (S.rm i) (S.rp i)) := (measure_mono hcov).trans (measure_union_le _ _)
      _ ≤ volume I + ∑ i ∈ Finset.Ioo 0 S.n, ENNReal.ofReal (S.lN / (8 * S.n)) := by
          refine add_le_add le_rfl ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i hi => ?_))
          rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (hS.width i hi)
      _ ≤ volume I + ENNReal.ofReal (S.lN / 8) := by
          refine add_le_add le_rfl ?_
          rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioo]
          have h3 : ((S.n - 0 - 1 : ℕ) : ℝ) ≤ S.n := by exact_mod_cast (by omega)
          have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ S.lN / (8 * S.n) by positivity)
          have h5 : (S.n : ℝ) * (S.lN / (8 * S.n)) = S.lN / 8 := by field_simp
          linarith
  have h2 : ENNReal.ofReal (7 / 8 * S.lN) ≤ volume I := by
    rw [show 7 / 8 * S.lN = S.lN - S.lN / 8 by ring, ENNReal.ofReal_sub _ (by positivity)]
    exact tsub_le_iff_right.2 h1
  refine h2.trans ?_
  set B : Set ℝ := {s | s ∈ Icc 0 T₀ ∧ P₀ s ∈ A} with hB
  have h3 : I ⊆ (fun s => φ (P₀ s)) '' B := by
    intro r hr
    obtain ⟨k, hk, hrk⟩ := mem_iUnion₂.1 hr
    have hr' := hS.arc_sub (Finset.mem_range.1 hk) hrk
    obtain ⟨s, hs, hsr⟩ := hN hr'
    exact ⟨s, ⟨hs, hA (mem_iUnion₂.2 ⟨k, hk, r, hrk, hsr.symm⟩)⟩, by simp only [hsr, hφN r hr']⟩
  have h4 : LipschitzOnWith 1 (fun s => φ (P₀ s)) B := LipschitzOnWith.of_dist_le_mul fun s hs s' hs' => by
    simpa [Real.dist_eq] using hφL s hs.1 s' hs'.1
  have h5 := h4.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [hausdorffMeasure_real] at h5
  simpa using (measure_mono h3).trans h5

/-! ### Step 9: long excursions -/

theorem step09 : Step09 := by
  intro d ξ f E P As b₁ τm τp σm σp hf hE hAs h1 h2 h3 hPm hPp hle hvol hlong
  have hsub : ∀ {a b : ℝ}, a ≤ 8 → 4 ≤ b → (cbox (0 : Space d) a \ obox 0 b) ⊆ ringR := fun ha hb x hx =>
    ⟨cbox_le hx.1 ha, fun h => hx.2 (obox_mono hb h)⟩
  refine ⟨by linarith, hsub le_rfl (by norm_num) hPm, hsub le_rfl (by norm_num) hPp, ?_, ?_⟩
  · have h4 := intDist_disc_le (ξ := ξ) hf hE (S := cbox (0 : Space d) 8 \ obox 0 6.9) (S' := ringR) (hsub le_rfl (by norm_num)) one_pos (fun x hx => by
      rw [hf.zero_off x fun h => hx.2 (obox_mono (by norm_num) h.2)]; simp) (P σm) (P σp)
    rw [ENNReal.ofReal_one, one_mul] at h4
    exact h4.trans (hle.trans (ENNReal.ofReal_le_ofReal (by linarith)))
  · exact hvol.trans (measure_mono fun s hs => ⟨⟨hs.1.1, by linarith [hs.1.2]⟩, hsub (by norm_num) (by norm_num) hs.2⟩)

end NonposCharge.Proofs.Bind
