import NonposCharge.Proofs.S08OccDet
import NonposCharge.Proofs.S08Cf0
import NonposCharge.Checks.S08

/-!
# Proposition 8.2 (`prop:occupation`), part 13: one good outcome
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Occ

variable {d : ℕ}

/-- `Φ` varies by a factor 2 on a cube which is small compared with the distance to the boundary. -/
theorem phiW_compare (a : ℕ) {x y : Space d} {t D : ℝ} (hD : 0 < D) (hx : D ≤ 8 - ‖WithLp.ofLp x‖) (hxy : |‖WithLp.ofLp y‖ - ‖WithLp.ofLp x‖| ≤ t) (ht : 2 * a * t ≤ D) (ht' : 2 * t ≤ D) :
    phiW a x / 2 ≤ phiW a y ∧ phiW a y ≤ 4 * (phiW a x / 2) := by
  set u := 8 - ‖WithLp.ofLp x‖ with hu
  set v := 8 - ‖WithLp.ofLp y‖ with hv
  have hu0 : 0 < u := hD.trans_le hx
  have h1 := abs_le.1 hxy
  have ht0 : 0 ≤ t := (abs_nonneg _).trans hxy
  -- `p ^ a ≤ 2 q ^ a` if `q ≥ p - t`
  have hB : ∀ p q : ℝ, 0 < p → p - t ≤ q → 2 * a * t ≤ p → 2 * t ≤ p → p ^ a ≤ 2 * q ^ a := fun p q hp h2 h3 h4 => by
    have h5 : 1 + (a : ℝ) * (-(t / p)) ≤ (1 + -(t / p)) ^ a := one_add_mul_le_pow (by
      have : t / p ≤ 1 := by rw [div_le_one hp]; linarith
      linarith) a
    have h6 : (a : ℝ) * (t / p) ≤ 1 / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hp]; linarith
    have h7 : (1 / 2 : ℝ) ≤ (1 + -(t / p)) ^ a := by linarith
    have h8 : (p * (1 + -(t / p))) ^ a ≤ q ^ a := by
      have e : p * (1 + -(t / p)) = p - t := by field_simp; ring
      rw [e]
      exact pow_le_pow_left₀ (by linarith) h2 a
    rw [mul_pow] at h8
    nlinarith [mul_le_mul_of_nonneg_left h7 (pow_pos hp a).le]
  have hinv : ∀ p q : ℝ, 0 < p → 0 < q → p ^ a ≤ 2 * q ^ a → max 1 (q ^ a)⁻¹ ≤ 2 * max 1 (p ^ a)⁻¹ := fun p q hp hq h => by
    have h2 : (q ^ a)⁻¹ ≤ 2 * (p ^ a)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hp a), inv_mul_le_iff₀ (pow_pos hq a)]; linarith
    refine max_le ?_ (h2.trans (by linarith [le_max_right 1 (p ^ a)⁻¹]))
    linarith [le_max_left 1 (p ^ a)⁻¹]
  have hv0 : 0 < v := by linarith [h1.1, h1.2]
  have h2 := hinv u v hu0 hv0 (hB u v hu0 (by linarith [h1.2]) (ht.trans hx) (ht'.trans hx))
  -- the other direction, with `v ≤ u + t`
  have h3 : v ^ a ≤ 2 * u ^ a := by
    rcases le_total v u with h | h
    · have := pow_le_pow_left₀ hv0.le h a
      have := pow_pos hu0 a
      linarith
    · exact hB v u hv0 (by linarith [h1.1]) (by linarith) (by linarith)
  have h4 := hinv v u hv0 hu0 h3
  change max 1 (u ^ a)⁻¹ / 2 ≤ max 1 (v ^ a)⁻¹ ∧ max 1 (v ^ a)⁻¹ ≤ 4 * (max 1 (u ^ a)⁻¹ / 2)
  constructor <;> linarith

theorem ann_disjoint (z : Space d) (J : ℕ) {L : ℕ} (hL : 2 ≤ L) {i j : ℕ} (hij : i < j) :
    Disjoint (ann z ((2 : ℝ) ^ (-((J + i * L : ℕ) : ℝ)))) (ann z ((2 : ℝ) ^ (-((J + j * L : ℕ) : ℝ)))) := by
  refine Set.disjoint_left.2 fun x hx hx' => ?_
  have h1 : (2 : ℝ) ^ (-((J + j * L : ℕ) : ℝ)) * 4 ≤ (2 : ℝ) ^ (-((J + i * L : ℕ) : ℝ)) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have h2 : (i + 1) * L ≤ j * L := Nat.mul_le_mul_right _ hij
    have h3 : ((J + i * L : ℕ) : ℝ) + 2 ≤ ((J + j * L : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : J + i * L + 2 ≤ J + j * L)
    linarith
  linarith [hx.1, hx'.2]

/-- More than half of the disjoint sets are good: one good set carries at most `2/N` of the total. -/
theorem exists_light {α : Type*} [MeasurableSpace α] (μ : Measure α) (g : α → ℝ≥0∞) {N : ℕ} (hN : 0 < N) {A : Fin N → Set α} (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) {G : Set α} {J : ℝ≥0∞} (hJ0 : J ≠ 0) (hJt : J ≠ ∞) (hJ : ∫⁻ x in G, g x ∂μ ≤ J) {bad : Fin N → Prop}
    (hb : ¬ 1 / 2 * (N : ℝ) ≤ Set.ncard {i | bad i}) : ∃ i, ¬ bad i ∧ ∫⁻ x in G ∩ A i, g x ∂μ ≤ ENNReal.ofReal (2 / N) * J := by
  classical
  by_contra hcon
  push Not at hcon hb
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set T := Finset.univ.filter fun i => ¬ bad i with hT
  have h1 : ((Finset.univ.filter fun i => bad i).card : ℝ) < 1 / 2 * N := by
    have e : {i | bad i} = ((Finset.univ.filter fun i => bad i : Finset (Fin N)) : Set (Fin N)) := by ext i; simp
    rw [e, Set.ncard_coe_finset] at hb
    exact hb
  have h2 : (Finset.univ.filter fun i => bad i).card + T.card = N := by
    rw [hT, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have h3 : 1 / 2 * (N : ℝ) < T.card := by
    have : ((Finset.univ.filter fun i => bad i).card : ℝ) + T.card = N := by exact_mod_cast h2
    linarith
  have h4 : ∑ i ∈ T, ∫⁻ x in G ∩ A i, g x ∂μ ≤ J := by
    refine le_trans ?_ hJ
    have h5 : ∀ i, ∫⁻ x in G ∩ A i, g x ∂μ = ∫⁻ x in A i, g x ∂(μ.restrict G) := fun i => by rw [Measure.restrict_restrict (hA i), inter_comm]
    simp only [h5]
    rw [← lintegral_biUnion_finset (fun i _ j _ hij => hd hij) (fun i _ => hA i)]
    exact setLIntegral_le_lintegral _ _
  have h6 : (T.card : ℝ≥0∞) * (ENNReal.ofReal (2 / N) * J) ≤ J := by
    rw [← nsmul_eq_mul]
    exact (Finset.card_nsmul_le_sum _ _ _ fun i hi => (hcon i (Finset.mem_filter.1 hi).2).le).trans h4
  have h7 : 1 < (T.card : ℝ≥0∞) * ENNReal.ofReal (2 / N) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_one]
    refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).2 ?_
    rw [← mul_div_assoc, lt_div_iff₀ hN']; linarith
  rw [← mul_assoc] at h6
  have h8 := ENNReal.mul_lt_mul_left hJ0 hJt h7
  rw [one_mul] at h8
  exact absurd h6 (not_le.2 h8)

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A near-minimizer meets both windows. -/
theorem meets_windows (S : Setup K P) {ξ : ℝ} (hξ : 0 < ξ) (η : ℝ) (a : ℕ) {M : MarkData d} (hM : M.Valid) {f : ℕ → Space d → ℝ} {δ : ℝ} {G : Set (Space d)}
    (hG : G ∈ S.nearMin ξ η a M f δ) : (∃ y ∈ G, y ∈ M.w₀.win) ∧ ∃ y ∈ G, y ∈ M.w₁.win := by
  have hE := S.envC_pos hξ η M.n
  have hκ := kHat_nonneg S ξ η M
  have key : ∀ w : Target d M.m, ENNReal.ofReal (S.envC ξ η M.n * Real.exp (M.lam * w.mark (alphaPar K ξ) (S.kHat ξ η M) f M.n G)) ≤
      ENNReal.ofReal (2 * Real.exp (S.sN ξ η M.n / 2) * S.envC ξ η M.n) → ∃ y ∈ G, y ∈ w.win := fun w h1 => by
    refine exists_mem_win w hκ (α := alphaPar K ξ) (f := f) (n := M.n) ?_
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity), mul_comm (S.envC ξ η M.n)] at h1
    have h2 := le_of_mul_le_mul_right h1 hE
    rw [← Real.exp_log two_pos, ← Real.exp_add, Real.exp_le_exp, Real.exp_log two_pos] at h2
    have h3 := le_mul_of_one_le_left (w.mark_nonneg (alphaPar K ξ) (S.kHat ξ η M) f M.n G) hM.one_le
    have h4 := Real.log_two_lt_d9
    have h5 := M.m.cast_nonneg (α := ℝ)
    have h6 : S.kHat ξ η M = M.m + S.sN ξ η M.n + 10 := rfl
    have h7 := S.one_le_sN ξ η M.n
    linarith
  exact ⟨key _ ((le_add_self.trans le_self_add).trans hG.2.2), key _ (le_add_self.trans hG.2.2)⟩

/-- A near-minimizer is not contained in a small cube. -/
theorem leaves_cube (S : Setup K P) {ξ : ℝ} (hξ : 0 < ξ) (η : ℝ) (a : ℕ) {M : MarkData d} (hM : M.Valid) {f : ℕ → Space d → ℝ} {δ : ℝ} {G : Set (Space d)}
    (hG : G ∈ S.nearMin ξ η a M f δ) (z : Space d) {w : ℝ} (hw : 0 < w) (hwd : 48 * d * w ≤ 1) : ∃ y ∈ G, 3 * w ≤ supD z y := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨y, hyG, hy⟩, y', hyG', hy'⟩ := meets_windows S hξ η a hM hG
  have h1 := (supD_lt_iff (by positivity)).1 (hcon y hyG)
  have h2 := (supD_lt_iff (by positivity)).1 (hcon y' hyG')
  have h3 := (mStar_le_iff hd0 M.m).1 hM.mStar_le
  have hd2 : (0 : ℝ) < d := by linarith
  have h4 : ∀ i, |(M.w₀.center - M.w₁.center) i| ≤ 3 / (16 * d) := fun i => by
    have e1 := abs_lt.1 (h1 i)
    have e2 := abs_lt.1 (h2 i)
    have e3 := abs_lt.1 (hy i)
    have e4 := abs_lt.1 (hy' i)
    have e5 : 6 * w ≤ 1 / (8 * d) := by rw [le_div_iff₀ (by positivity)]; linarith
    have e6 : (4 : ℝ) * (1 / (64 * d)) = 1 / (16 * d) := by field_simp; ring
    have e7 : (3 : ℝ) / (16 * d) = 1 / (8 * d) + 1 / (16 * d) := by field_simp; ring
    rw [PiLp.sub_apply, abs_le, e7]
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]
  have h5 : ‖M.w₀.center - M.w₁.center‖ ≤ Real.sqrt d * (3 / (16 * d)) := norm_le_of_mem_cbox_S04Aco h4
  have h6 : Real.sqrt d ≤ d := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have h7 : Real.sqrt d * (3 / (16 * d)) ≤ 3 / 16 := by
    calc _ ≤ (d : ℝ) * (3 / (16 * d)) := mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = _ := by field_simp
  linarith [hM.pair.1]

/-- **One good outcome.** `r = 2^{-i}` is the distance to the boundary, `q = 2^{-k}`. -/
theorem outcome (S : Setup K P) {ξ : ℝ} (hξ : 0 < ξ) (η : ℝ) (a : ℕ) {M : MarkData d} (hM : M.Valid) {f : ℕ → Space d → ℝ} (hf : Continuous (f M.n)) {k J L N : ℕ} (hL : 2 ≤ L)
    (hN : 0 < N) (hJk : ∀ i : Fin N, J + i * L + 2 ≤ k) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 ≤ ρ) (hJr : (12 * a + 48 * d) * (2 : ℝ) ^ (-(J : ℝ)) ≤ r) (hr1 : r ≤ 1)
    (hin : ∀ G ∈ S.nearMin ξ η a M f 1, G ⊆ obox (0 : Space d) (8 - r))
    (hgood : ∀ z ∈ boxF (0 : Zd d) (9 * 2 ^ k), ¬ 1 / 2 * (N : ℝ) ≤ Set.ncard {i : Fin N | ¬ AnnGood ξ (f M.n) (latPt ((2 : ℝ) ^ (-(k : ℝ))) z) ((2 : ℝ) ^ (-((J + i * L : ℕ) : ℝ))) ρ})
    {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) {G : Set (Space d)} (hG : G ∈ S.nearMin ξ η a M f δ) (x : Space d) :
    S.theta ξ η a M f G (cbox x ((2 : ℝ) ^ (-(k : ℝ)))) ≤
      ENNReal.ofReal (16 * ρ * (2 / N) + 2 * (M.lam * (12 * (2 : ℝ) ^ (M.m : ℝ) * (2 : ℝ) ^ (-(J : ℝ)) * S.kHat ξ η M)) + δ) := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  have hl : 0 ≤ M.lam := zero_le_one.trans hM.one_le
  set q := (2 : ℝ) ^ (-(k : ℝ)) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos two_pos _
  have hq2 : q * 2 ^ k = 1 := by rw [hq, Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_mul_cancel₀ (by positivity)]
  by_cases hne : (G ∩ cbox x q).Nonempty
  swap
  · rw [Setup.theta, not_nonempty_iff_eq_empty.1 hne]
    simp [graphLen]
  obtain ⟨x₀, hx₀, hx₀x⟩ := hne
  have hGin := hin G (nearMin_mono S ξ η a M f hδ.2 hG)
  have hx₀8 := hGin hx₀
  obtain ⟨z, hz⟩ := exists_latPt_near hq0 x₀
  have hzb : z ∈ boxF (0 : Zd d) (9 * 2 ^ k) := by
    rw [mem_boxF]
    intro j
    have h1 := hz j
    have h2 := hx₀8 j
    rw [PiLp.zero_apply, sub_zero] at h2
    rw [HigherDimLFPP.DGZ.latPt_apply, abs_sub_comm] at h1
    have h3 := abs_sub_abs_le_abs_sub (q * (z j : ℝ)) (x₀ j)
    rw [abs_mul, abs_of_pos hq0] at h3
    have h4 : q * |(z j : ℝ)| < q * (8 * 2 ^ k + 1) := by
      have : q * (8 * 2 ^ k + 1) = 8 + q := by linear_combination 8 * hq2
      linarith
    have h5 := lt_of_mul_lt_mul_left h4 hq0.le
    have h6 : |z j| < 8 * 2 ^ k + 1 := by exact_mod_cast h5
    have h7 : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    simp only [Pi.zero_apply, sub_zero]
    push_cast
    omega
  have hJ0 : S.markJ ξ η a M f G ≠ 0 := (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (mul_pos (S.envC_pos hξ η M.n) (Real.exp_pos _))) le_add_self).ne'
  obtain ⟨i, hi, hlight⟩ := exists_light (Measure.hausdorffMeasure 1 : Measure (Space d)) (fun x => ENNReal.ofReal (phiW a x * Real.exp (ξ * f M.n x))) hN
    (A := fun i : Fin N => ann (latPt q z) ((2 : ℝ) ^ (-((J + i * L : ℕ) : ℝ)))) (fun i => measurableSet_ann _ _) (fun i j hij => by
      rcases lt_or_gt_of_ne hij with h | h
      · exact ann_disjoint _ J hL h
      · exact (ann_disjoint _ J hL h).symm) (G := G) hJ0 (markJ_lt_top S ξ η a M (graphLen_lt_top ξ a hf hG.1)).ne
    (le_self_add.trans le_self_add) (hgood z hzb)
  rw [not_not] at hi
  obtain ⟨w, hwd⟩ : ∃ w : ℝ, w = (2 : ℝ) ^ (-((J + i * L : ℕ) : ℝ)) := ⟨_, rfl⟩
  rw [← hwd] at hi hlight
  have hw0 : 0 < w := hwd ▸ Real.rpow_pos_of_pos two_pos _
  have hwJ : w ≤ (2 : ℝ) ^ (-(J : ℝ)) := by
    rw [hwd]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg ?_)
    exact_mod_cast Nat.le_add_right J _
  have hwq : 4 * q ≤ w := by
    rw [hwd, hq, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have : ((J + i * L : ℕ) : ℝ) + 2 ≤ k := by exact_mod_cast hJk i
    linarith
  have ha0 : (0 : ℝ) ≤ a := a.cast_nonneg
  have hwr : (12 * a + 48 * d) * w ≤ r := (mul_le_mul_of_nonneg_left hwJ (by positivity)).trans hJr
  have haw : 0 ≤ a * w := by positivity
  have hdw : w ≤ d * w := le_mul_of_one_le_left hw0.le hd1
  have hz0 : supD (latPt q z) x₀ ≤ q := (supD_le_iff hq0.le).2 fun j => (hz j).trans (by linarith)
  have hsup0 : ∀ y : Space d, ‖WithLp.ofLp y‖ = supD 0 y := fun y => by simp [supD]
  have hx₀r : supD 0 x₀ < 8 - r := (supD_lt_iff (by linarith)).2 hx₀8
  have hdiff : ∀ y ∈ ann (latPt q z) w, |supD 0 y - supD 0 x₀| ≤ 6 * w := fun y hy => by
    refine supD_lip hd0 0 y x₀ (6 * w) fun j => ?_
    have e1 := (supD_le_iff (by positivity)).1 hy.2.le j
    have e2 := (supD_le_iff hq0.le).1 hz0 j
    rw [abs_le] at e1 e2 ⊢
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  have hθ := theta_le S hξ η a hl hf hδ.1 hG hw0 hρ hi (c := phiW a x₀ / 2) (fun y hy => ?_) ?_ (fun y hy => ?_) ⟨x₀, hx₀, by linarith⟩
    (leaves_cube S hξ η a hM hG _ hw0 (by nlinarith)) (ε := 2 / N) (by positivity) hlight (E := cbox x q) (fun y hy => ?_)
  · refine hθ.trans (ENNReal.ofReal_le_ofReal ?_)
    have hκ := kHat_nonneg S ξ η M
    gcongr
  · refine (supD_lt_iff (by norm_num)).1 ?_
    have := (abs_le.1 (hdiff y hy)).2
    nlinarith
  · have : (1 : ℝ) ≤ phiW a x₀ := le_max_left _ _
    linarith
  · refine phiW_compare a (t := 6 * w) hr (by rw [hsup0]; linarith) (by rw [hsup0, hsup0]; exact hdiff y hy) (by nlinarith) (by nlinarith)
  · refine (supD_lt_iff (by positivity)).1 (lt_of_le_of_lt ((supD_le_iff (r := 3 * q) (by positivity)).2 fun j => ?_) (by linarith))
    have e1 := hy j
    have e2 := hx₀x j
    have e3 := (supD_le_iff hq0.le).1 hz0 j
    rw [abs_le] at e1 e2 e3 ⊢
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

end NonposCharge.Proofs.Occ
