import NonposCharge.Proofs.S07LowMark
import NonposCharge.Proofs.S07LowGood
import NonposCharge.Proofs.S03Che

/-!
# Proposition 7.6 (`prop:lowevent`): cheap marked graphs

Step 1 and Step 6 of the proof. The two targets are taken from the face which the crossing reaches, so the symmetry of the faces is not needed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

namespace S07Low

open S05Mta (bigBox mem_bigBox card_bigBox)

/-- The event `ℰ(𝗐₀,𝗐₁)`, with the bound `b` for `U^𝗐`. -/
def lowEvent {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ξ η : ℝ) (m n : ℕ) (b : ℝ) (w₀ w₁ : Target d m) :
    Set Ω :=
  {ω | ∃ (Q : ℝ → Space d) (x y : Space d), IsPolygonal Q x y ∧ MapsTo Q (Icc 0 1) (cbox 0 2) ∧
    weightedLength ξ (S.sharp n ω) Q ≤ ENNReal.ofReal (3 * S.a ξ n) ∧
    ∀ w : Target d m, w = w₀ ∨ w = w₁ → ∀ u ∈ cbox (0 : Space d) ((2 : ℝ) ^ (-(m : ℝ)) / 16),
      w.mark (alphaPar K ξ) (m + S.sN ξ η n + 10) (shiftLevels u (S.levels ω)) n ((fun x => x - u) '' (Q '' Icc 0 1)) ≤ b}

variable {d : ℕ}

theorem site_mem_bigBox {m : ℕ} (w : Target d m) : w.site ∈ bigBox d 20 m := by
  refine mem_bigBox fun i => ?_
  have h5 := w.site_mem i
  rw [HigherDimLFPP.DGZ.latPt_apply, PiLp.zero_apply, sub_zero, abs_mul, abs_of_pos (by have := scale_pos (-(m : ℝ)); positivity), Real.rpow_neg two_pos.le,
    Real.rpow_natCast, div_mul_eq_mul_div, div_le_iff₀ (by norm_num), inv_mul_le_iff₀ (by positivity)] at h5
  have h6 : (0 : ℝ) < 2 ^ m := by positivity
  push_cast
  linarith

/-- The code of a target. -/
def code {m : ℕ} (w : Target d m) : bigBox d 20 m × Fin d × Bool := (⟨w.site, site_mem_bigBox w⟩, w.dir, w.right)

theorem code_injective {m : ℕ} : Function.Injective (code (d := d) (m := m)) := by
  rintro ⟨s, i, b, h⟩ ⟨s', i', b', h'⟩ he
  simp only [code, Prod.mk.injEq, Subtype.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  rfl

instance {m : ℕ} : Finite (Target d m) := Finite.of_injective _ code_injective

/-- There are at most `C 2^{dm}` targets of depth `m`. -/
theorem card_target (m : ℕ) : (Nat.card (Target d m) : ℝ) ≤ (2 * (20 : ℕ) + 5) ^ d * Real.exp (d * Real.log 2 * m) * (d * 2) := by
  have h1 := Nat.card_le_card_of_injective _ (code_injective (d := d) (m := m))
  rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := bigBox d 20 m), Nat.card_eq_fintype_card (α := Fin d), Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_coe, Fintype.card_fin, Fintype.card_bool] at h1
  calc (Nat.card (Target d m) : ℝ) ≤ (((bigBox d 20 m).card * (d * 2) : ℕ) : ℝ) := by exact_mod_cast h1
    _ = (bigBox d 20 m).card * (d * 2) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_bigBox d 20 m) (by positivity)

/-- The face reached by a crossing. -/
theorem exists_face {y : Space d} (hy : y ∈ lsph (0 : Space d) 2) : ∃ (j : Fin d) (σ : ℝ), |σ| = 1 ∧ σ * y j = 2 := by
  obtain ⟨j, hj⟩ := (mem_lsph_iff.1 hy).2
  rw [PiLp.zero_apply, sub_zero] at hj
  rcases (abs_eq zero_le_two).1 hj with h | h
  · exact ⟨j, 1, by simp, by simp [h]⟩
  · exact ⟨j, -1, by simp, by rw [h]; norm_num⟩

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Steps 1-5: a good outcome with a cheap crossing is in one of the events `ℰ(𝗐₀,𝗐₁)`. -/
theorem exists_pair (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (S : Setup K P) {δ η Λ ε₁ : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hη' : η ≤ 1 / 200) (hΛ : 1 ≤ Λ) (hε₁ : 0 < ε₁) {m N k₀ : ℕ} (hm : 4 ≤ m) {ω : Ω} (hg : IsGood S ξ δ ε₁ m N k₀ ω)
    (hdef : S.a ξ ((m + N : ℕ) : ℝ≥0) ≤ Λ * S.envC ξ η (m + N)) (hT : S.T ξ ((m + N : ℕ) : ℝ≥0) ω ≤ ENNReal.ofReal (2 * S.a ξ ((m + N : ℕ) : ℝ≥0))) :
    ∃ w₀ w₁ : Target d m, TargetPair w₀ w₁ ∧ ω ∈ lowEvent S ξ η m (m + N) (markBd K ξ δ η ε₁ Λ m k₀) w₀ w₁ := by
  have hr1 : (2 : ℝ) ^ (-(m : ℝ)) ≤ 1 / 16 := by
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (show (4 : ℝ) ≤ m by exact_mod_cast hm))).trans ?_
    rw [Real.rpow_neg two_pos.le]; norm_num
  have hr0 := scale_pos (-(m : ℝ))
  obtain ⟨Q, q, q', hpoly, hQ2, hq1, hq2, hlen⟩ := exists_polygonal_crossing hd hξ (S.sharp ((m + N : ℕ) : ℝ≥0) ω).continuous (S.a_pos hξ _) hT
  have hQ : HigherDimLFPP.IsPcwC1Path Q q q' := by
    obtain ⟨M, p, rfl, rfl, rfl⟩ := hpoly
    exact HigherDimLFPP.isPcwC1Path_polygonPath p M
  obtain ⟨j, σ, hσ, hσj⟩ := exists_face hq2
  set g : ℝ → ℝ := fun t => σ * Q t j with hgdef
  have hgc : ContinuousOn g (Icc 0 1) := continuousOn_const.mul ((PiLp.continuous_apply 2 (fun _ => ℝ) j).comp_continuousOn hQ.continuousOn)
  have hg0 : g 0 ≤ 1 := by
    have h1 := hq1 j
    rw [PiLp.zero_apply, sub_zero] at h1
    simp only [hgdef, hQ.source]
    exact (le_abs_self _).trans (by rw [abs_mul, hσ, one_mul]; exact h1)
  have hg1 : g 1 = 2 := by simp only [hgdef, hQ.target]; exact hσj
  have hslab : ∀ c : ℝ, 1 ≤ c → c + 1 / 8 ≤ 2 → ∃ w : Target d m, |σ * w.center j - (c + 1 / 16)| ≤ 1 / 16 + (2 : ℝ) ^ (-(m : ℝ)) / 16 ∧
      (∀ i, |w.center i| ≤ 2 + (2 : ℝ) ^ (-(m : ℝ)) / 16) ∧
      ∀ u ∈ cbox (0 : Space d) ((2 : ℝ) ^ (-(m : ℝ)) / 16), ∀ κ : ℝ, 0 ≤ κ →
        w.mark (alphaPar K ξ) κ (shiftLevels u (S.levels ω)) (m + N) ((fun x => x - u) '' (Q '' Icc 0 1)) ≤ markBd K ξ δ η ε₁ Λ m k₀ := fun c hc hc' => by
    obtain ⟨a, b, ha, hab, hb, hga, hgb, hgab⟩ := exists_slab hgc (hg0.trans hc) (show c < c + 1 / 8 by linarith) (by rw [hg1]; exact hc')
    obtain ⟨w, ⟨s, hs, hw⟩, hmark⟩ := exists_target hd hξ hq S hδ hη hη' hΛ hε₁ hm hg hdef hQ hQ2 hlen ha hab hb fun h => by
      have h1 : |g b - g a| < 1 / 16 + (2 : ℝ) ^ (-(m : ℝ)) := by
        simp only [hgdef]
        rw [← mul_sub, abs_mul, hσ, one_mul]; exact h j
      rw [hga, hgb, add_sub_cancel_left, abs_of_pos (by norm_num)] at h1
      linarith
    refine ⟨w, ?_, fun i => ?_, hmark⟩
    · have h1 := hgab s hs
      have h2 : |σ * (w.center j - Q s j)| ≤ (2 : ℝ) ^ (-(m : ℝ)) / 16 := by rw [abs_mul, hσ, one_mul]; exact hw j
      have h3 := abs_le.1 h2
      have h4 : σ * w.center j = σ * (w.center j - Q s j) + g s := by simp only [hgdef]; ring
      rw [h4]
      exact abs_le.2 ⟨by linarith [h1.1, h3.1], by linarith [h1.2, h3.2]⟩
    · have h1 := hQ2 ⟨ha.trans hs.1, hs.2.trans hb⟩ i
      rw [PiLp.zero_apply, sub_zero] at h1
      linarith [hw i, abs_sub_abs_le_abs_sub (w.center i) (Q s i)]
  obtain ⟨w₀, hw₀, hb₀, hm₀⟩ := hslab (9 / 8) (by norm_num) (by norm_num)
  obtain ⟨w₁, hw₁, hb₁, hm₁⟩ := hslab (7 / 4) (by norm_num) (by norm_num)
  have hκ : (0 : ℝ) ≤ m + S.sN ξ η (m + N) + 10 := by have := S.one_le_sN ξ η (m + N); positivity
  refine ⟨w₀, w₁, ⟨?_, ?_⟩, Q, q, q', hpoly, hQ2, hlen, ?_⟩
  · have h1 := abs_le.1 hw₀; have h2 := abs_le.1 hw₁
    have h3 : σ * (w₁.center j - w₀.center j) ≤ ‖w₀.center - w₁.center‖ := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, hσ, one_mul, abs_sub_comm]
      exact PiLp.norm_apply_le (w₀.center - w₁.center) j
    have h4 : σ * (w₁.center j - w₀.center j) = σ * w₁.center j - σ * w₀.center j := by ring
    linarith [h1.2, h2.1]
  · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    have h1 : w₀.center ∈ cbox w₁.center (2 * (2 + (2 : ℝ) ^ (-(m : ℝ)) / 16)) := fun i => by
      linarith [hb₀ i, hb₁ i, abs_sub (w₀.center i) (w₁.center i)]
    have h2 := norm_le_of_mem_cbox_S04Aco h1
    have h3 : Real.sqrt d ≤ d := by rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have h4 := Real.sqrt_nonneg (d : ℝ)
    -- `√d (4 + 1/128) ≤ 4 d` since `√d ≥ √3`
    have h5 : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have h6 : (3 / 2 : ℝ) ≤ Real.sqrt d := Real.le_sqrt_of_sq_le (by linarith)
    have h7 := Real.mul_self_sqrt (d.cast_nonneg : (0 : ℝ) ≤ d)
    rw [ellZero]
    nlinarith
  · rintro w (rfl | rfl) u hu
    · exact hm₀ u hu _ hκ
    · exact hm₁ u hu _ hκ

/-- The bound of Step 5 is at most `ε m` for large `m`, for suitable parameters. -/
theorem markBd_le (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) {ε δ η Λ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hη : 0 < η) (hΛ : 1 ≤ Λ)
    (hδε : δ * (2 * |alphaPar K ξ| + 7 + 2 / ξ) ≤ ε / 8) (hηε : η ≤ ε * ξ / 16) :
    ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m → markBd K ξ δ η (ε / 16) Λ m ⌈δ * m⌉₊ ≤ ε * m := by
  have hd1 : (1 : ℝ) ≤ Real.sqrt d := Real.one_le_sqrt.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d))
  set L₀ : ℝ := Real.log (5 ^ d * (6 * Real.sqrt d) * Λ) with hL₀
  set X : ℝ := 2 * |alphaPar K ξ| + 2 / ξ * (L₀ + 4) with hX
  refine ⟨⌈X / (ε / 8)⌉₊, fun m hm => ?_⟩
  have hm1 : X / (ε / 8) ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast hm)
  rw [div_le_iff₀ (by positivity)] at hm1
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have hlog : Real.log (levA d ξ δ η Λ m) = L₀ + 3 * ξ * δ * m + (δ + η) * m * Real.log 2 := by
    have h1 : (0 : ℝ) < 5 ^ d * (6 * Real.sqrt d) * Λ := by positivity
    rw [levA, Real.log_mul (by positivity) (Real.rpow_pos_of_pos two_pos _).ne', Real.log_mul h1.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_rpow two_pos]
  have hl1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h1 : (δ + η) * m * Real.log 2 ≤ (δ + η) * m := mul_le_of_le_one_right (by positivity) hl1
  have h2 : (⌈δ * (m : ℝ)⌉₊ : ℝ) ≤ δ * m + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h3 : |alphaPar K ξ| * ⌈δ * (m : ℝ)⌉₊ ≤ |alphaPar K ξ| * (δ * m + 1) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have h4 : (Real.log (levA d ξ δ η Λ m) + 4) / ξ ≤ (L₀ + 4) / ξ + 3 * δ * m + (δ + η) * m / ξ := by
    rw [hlog, show (L₀ + 4) / ξ + 3 * δ * m + (δ + η) * m / ξ = (L₀ + 3 * ξ * δ * m + (δ + η) * m + 4) / ξ by field_simp; ring]
    gcongr
  have h5 : η * m / ξ ≤ ε * m / 16 := by
    rw [div_le_iff₀ hξ]
    calc η * m ≤ ε * ξ / 16 * m := mul_le_mul_of_nonneg_right hηε hm0
      _ = _ := by ring
  have h6 := mul_le_mul_of_nonneg_right hδε hm0
  have h7 : (δ + η) * m / ξ = δ * m / ξ + η * m / ξ := by ring
  have h8 : δ * (2 * |alphaPar K ξ| + 7 + 2 / ξ) * m = 2 * |alphaPar K ξ| * (δ * m) + 7 * (δ * m) + 2 * (δ * m / ξ) := by ring
  have h9 : 2 / ξ * (L₀ + 4) = 2 * ((L₀ + 4) / ξ) := by ring
  rw [hX, h9] at hm1
  rw [h8] at h6
  rw [h7] at h4
  unfold markBd
  have h10 : 0 ≤ ε * m := by positivity
  linarith

/-- The pigeonhole count of Step 6. -/
theorem count_le (d : ℕ) {p : ℝ} (hp : 0 < p) : ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m →
    ((2 * (20 : ℕ) + 5 : ℝ) ^ d * Real.exp (d * Real.log 2 * m) * (d * 2)) ^ 2 * (2 : ℝ) ^ (-((2 * (d : ℝ) + 1) * m)) < p := by
  have hl := Real.log_pos one_lt_two
  have hlim : Tendsto (fun m : ℕ => ((2 * (20 : ℕ) + 5 : ℝ) ^ d * (d * 2)) ^ 2 * Real.exp (-(Real.log 2 * (m : ℝ)))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hl)).const_mul (((2 * (20 : ℕ) + 5 : ℝ) ^ d * (d * 2)) ^ 2)
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.1 (hlim.eventually_lt_const hp)
  refine ⟨m₁, fun m hm => lt_of_eq_of_lt ?_ (hm₁ m hm)⟩
  have h1 : Real.exp (d * Real.log 2 * m) ^ 2 * (2 : ℝ) ^ (-((2 * (d : ℝ) + 1) * m)) = Real.exp (-(Real.log 2 * (m : ℝ))) := by
    rw [Real.rpow_def_of_pos two_pos, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [← h1]; ring

end S07Low

open S07Low

variable {d : ℕ} [NeZero d]

/-- **Proposition 7.6** (`prop:lowevent`). -/
theorem cheap_marked_graphs (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) :
    ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ ηε : ℝ, 0 < ηε ∧ ∀ η ∈ Ioc (0 : ℝ) (1 / 200), η ≤ ηε → ∀ Λ₀ : ℝ, ∃ m₂ : ℕ,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (m n : ℕ), m₂ ≤ m → 2 * m ≤ n →
        S.a ξ n ≤ Λ₀ * S.envC ξ η n → ∃ w₀ w₁ : Target d m, TargetPair w₀ w₁ ∧
          ENNReal.ofReal ((2 : ℝ) ^ (-((2 * (d : ℝ) + 1) * m))) ≤
            P {ω | ∃ (Q : ℝ → Space d) (x y : Space d), IsPolygonal Q x y ∧ MapsTo Q (Icc 0 1) (cbox 0 2) ∧
              weightedLength ξ (S.sharp n ω) Q ≤ ENNReal.ofReal (3 * S.a ξ n) ∧
              ∀ w : Target d m, w = w₀ ∨ w = w₁ → ∀ u ∈ cbox (0 : Space d) ((2 : ℝ) ^ (-(m : ℝ)) / 16),
                w.mark (alphaPar K ξ) (m + S.sN ξ η n + 10) (shiftLevels u (S.levels ω)) n
                  ((fun x => x - u) '' (Q '' Icc 0 1)) ≤ ε * m} := by
  intro ε hε
  obtain ⟨p, hp, hcheap⟩ := cheap_crossing hd K hξ
  obtain ⟨θ, hθ, hgood⟩ := exists_good hd K hξ
  set D : ℝ := 2 * |alphaPar K ξ| + 7 + 2 / ξ with hD
  have hD0 : 0 < D := by positivity
  set δ : ℝ := min (θ * (ε / 16) ^ 2) (ε / 8 / D) with hδdef
  have hε0 := hε.1
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδD : δ * D ≤ ε / 8 := (le_div_iff₀ hD0).1 (min_le_right _ _)
  refine ⟨ε * ξ / 16, by positivity, fun η hη hηε Λ₀ => ?_⟩
  obtain ⟨m₁, hm₁⟩ := hgood (ε / 16) ⟨by positivity, by linarith [hε.2]⟩ δ ⟨hδ, min_le_left _ _⟩ (p / 2) (half_pos hp)
  obtain ⟨m₃, hm₃⟩ := markBd_le K hξ hε0 hδ hη.1 (le_max_right Λ₀ 1) hδD hηε
  obtain ⟨m₄, hm₄⟩ := count_le d (half_pos hp)
  refine ⟨max (max m₁ m₃) (max m₄ 4), fun {Ω _ P} S m n hm hmn hdef => ?_⟩
  have g1 := ((le_max_left _ _).trans (le_max_left _ _)).trans hm
  have g3 := ((le_max_right _ _).trans (le_max_left _ _)).trans hm
  have g4 := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
  have g5 := ((le_max_right _ _).trans (le_max_right _ _)).trans hm
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ n by omega)
  have hdef' : S.a ξ ((m + N : ℕ) : ℝ≥0) ≤ max Λ₀ 1 * S.envC ξ η (m + N) :=
    hdef.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (S.envC_pos hξ η _).le)
  set ρ : ℝ := (2 : ℝ) ^ (-((2 * (d : ℝ) + 1) * m)) with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos two_pos _
  by_contra hcon
  push Not at hcon
  -- all pairs
  have hcover : {ω | S.T ξ ((m + N : ℕ) : ℝ≥0) ω ≤ ENNReal.ofReal (2 * S.a ξ ((m + N : ℕ) : ℝ≥0))} ⊆
      {ω | ¬ IsGood S ξ δ (ε / 16) m N ⌈δ * m⌉₊ ω} ∪ ⋃ w : {w : Target d m × Target d m // TargetPair w.1 w.2}, lowEvent S ξ η m (m + N) (ε * m) w.1.1 w.1.2 := by
    intro ω hω
    by_cases hg : IsGood S ξ δ (ε / 16) m N ⌈δ * m⌉₊ ω
    · right
      obtain ⟨w₀, w₁, hw, Q, x, y, h1, h2, h3, h4⟩ := exists_pair hd hξ hq S hδ hη.1 hη.2 (le_max_right Λ₀ 1) (by positivity) g5 hg hdef' hω
      exact mem_iUnion.2 ⟨⟨(w₀, w₁), hw⟩, Q, x, y, h1, h2, h3, fun w hw' u hu => (h4 w hw' u hu).trans (hm₃ m g3)⟩
    · exact Or.inl hg
  have hfin : Fintype {w : Target d m × Target d m // TargetPair w.1 w.2} := Fintype.ofFinite _
  have hU : P (⋃ w : {w : Target d m × Target d m // TargetPair w.1 w.2}, lowEvent S ξ η m (m + N) (ε * m) w.1.1 w.1.2) < ENNReal.ofReal (p / 2) := by
    refine (measure_iUnion_fintype_le _ _).trans_lt ((Finset.sum_le_sum fun w _ => (hcon w.1.1 w.1.2 w.2).le).trans_lt ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine (ENNReal.ofReal_lt_ofReal_iff (half_pos hp)).2 (lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ hρ0.le) (hm₄ m g4))
    have h1 : Fintype.card {w : Target d m × Target d m // TargetPair w.1 w.2} ≤ Nat.card (Target d m) * Nat.card (Target d m) := by
      rw [← Nat.card_prod, ← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective _ Subtype.val_injective
    calc _ ≤ ((Nat.card (Target d m) * Nat.card (Target d m) : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (Nat.card (Target d m) : ℝ) ^ 2 := by push_cast; ring
      _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) (card_target m) 2
  have h1 := (hcheap S ((m + N : ℕ) : ℝ≥0)).trans ((measure_mono hcover).trans (measure_union_le _ _))
  have h2 := h1.trans_lt (ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hm₁ S m N g1)) (hm₁ S m N g1) hU)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at h2
  exact lt_irrefl _ h2

end NonposCharge.Proofs
