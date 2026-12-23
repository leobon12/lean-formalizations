import NonposCharge.Proofs.S11CntFin
import NonposCharge.Proofs.S11Dsc
import NonposCharge.Proofs.S11Win

/-!
# Corollary 11.18 (`cor:rarepaths`): near-extremal paths are rare

`exists_param`: a near-extremal path, parametrized by length. `cubes_finset`: the number of cubes of side `2^{-n}` in `C_8`. `exists_consts`: the choice of `B̃`, that is, of its root `s`. The target
`NonposCharge.Proofs.near_extremal_paths_rare` is a union bound over the pairs of cubes of Lemma 11.16, with Proposition 11.17 for every pair.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

namespace Rpt

/-- The path in `NearExtremal`, parametrized by length. -/
theorem exists_param {δ AQ : ℝ} (hAQ : 0 ≤ AQ) {D E : ExtMetric (Space d)} (h : NearExtremal δ AQ D E) :
    ∃ (Q : ℝ → Space d) (l : ℝ), IsLengthParam D Q l ∧ MapsTo Q (Icc 0 l) ringR ∧ Q 0 ∈ lsph 0 4 ∧ Q l ∈ lsph 0 8 ∧ l ≤ AQ ∧
      ENNReal.ofReal l ≤ intDist E ringU (Q 0) (Q l) + ENNReal.ofReal δ := by
  obtain ⟨P, a, b, hP, hPR, ha4, hb8, hA, hE⟩ := h
  have hL : D.len P a b ≠ ∞ := (hA.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨Q, σ, hQ, hσ, him, heq, hs⟩ := exists_length_param D hP hL
  have hl : ENNReal.ofReal (D.len P a b).toReal = D.len P a b := ENNReal.ofReal_toReal hL
  have ha : a ∈ Icc a b := left_mem_Icc.2 hP.1
  have hb : b ∈ Icc a b := right_mem_Icc.2 hP.1
  have h0 : σ a = 0 := by
    obtain ⟨t, ht, ht0⟩ : (0 : ℝ) ∈ σ '' Icc a b := him ▸ left_mem_Icc.2 ENNReal.toReal_nonneg
    exact le_antisymm (ht0 ▸ hσ ha ht ht.1) (him ▸ mem_image_of_mem σ ha : σ a ∈ Icc 0 _).1
  have h1 : σ b = (D.len P a b).toReal := by
    obtain ⟨t, ht, ht0⟩ : (D.len P a b).toReal ∈ σ '' Icc a b := him ▸ right_mem_Icc.2 ENNReal.toReal_nonneg
    exact le_antisymm (him ▸ mem_image_of_mem σ hb : σ b ∈ Icc 0 _).2 (ht0 ▸ hσ ht hb ht.2)
  have e0 : Q 0 = P a := by rw [← h0]; exact (heq ha).symm
  have e1 : Q (D.len P a b).toReal = P b := by rw [← h1]; exact (heq hb).symm
  refine ⟨Q, _, ⟨hQ, hs⟩, fun u hu => ?_, by rwa [e0], by rwa [e1], ENNReal.toReal_le_of_le_ofReal hAQ hA, by rwa [e0, e1, hl]⟩
  rw [← him] at hu
  obtain ⟨t, ht, rfl⟩ := hu
  have := hPR ht
  rwa [heq ht] at this

theorem isCompact_gridCube (s : ℝ) (v : Zd d) : IsCompact (gridCube s v) := by
  rcases (gridCube s v).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h]; exact isCompact_empty
  · exact (isCompact_cbox x _).of_isClosed_subset (isClosed_gridCube s v) fun y hy => Dsc.gridCube_near hx hy

/-- At most `(17·2^n)^d` cubes of side `2^{-n}` are in `C_8`. -/
theorem cubes_finset (d n : ℕ) : ∃ F : Finset (Zd d), (F.card : ℝ) ≤ (17 * 2 ^ n) ^ d ∧
    ∀ v : Zd d, gridCube (n : ℝ) v ⊆ cbox (0 : Space d) 8 → v ∈ F := by
  refine ⟨Fintype.piFinset fun _ => Finset.Icc (-(8 * 2 ^ n : ℤ)) (8 * 2 ^ n), ?_, fun v hv => ?_⟩
  · rw [Fintype.card_piFinset]
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ d
    have h1 : ((8 * 2 ^ n + 1 - -(8 * 2 ^ n) : ℤ).toNat : ℤ) = 16 * 2 ^ n + 1 := by
      have h0 : (0 : ℤ) < 2 ^ n := by positivity
      rw [Int.toNat_of_nonneg (by linarith)]; ring
    have h2 : (((8 * 2 ^ n + 1 - -(8 * 2 ^ n) : ℤ).toNat : ℕ) : ℝ) = 16 * 2 ^ n + 1 := by exact_mod_cast h1
    rw [h2]
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
    linarith
  · have hp : (0 : ℝ) < 2 ^ n := by positivity
    have e : (2 : ℝ) ^ (-(n : ℝ)) = (2 ^ n)⁻¹ := by rw [Real.rpow_neg two_pos.le, Real.rpow_natCast]
    have hx : (WithLp.toLp 2 fun i => (2 : ℝ) ^ (-(n : ℝ)) * v i : Space d) ∈ gridCube (n : ℝ) v := fun i => by
      have := Real.rpow_pos_of_pos two_pos (-(n : ℝ))
      exact ⟨le_rfl, by change (2 : ℝ) ^ (-(n : ℝ)) * v i ≤ _; nlinarith⟩
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
    have h1 : |(2 : ℝ) ^ (-(n : ℝ)) * v i - 0| ≤ 8 := hv hx i
    rw [sub_zero, e, abs_mul, abs_of_pos (inv_pos.2 hp), inv_mul_le_iff₀ hp] at h1
    have h2 := abs_le.1 h1
    constructor
    · have : (-(8 * 2 ^ n) : ℝ) ≤ v i := by linarith [h2.1]
      exact_mod_cast this
    · have : (v i : ℝ) ≤ 8 * 2 ^ n := by linarith [h2.2]
      exact_mod_cast this

/-- The choice of `s = √B̃`: with `m₁ = ⌈12 C₇ s m / θ⌉` we have `m ≤ m₁`, `6 C₇ s m ≤ θ m₁ / 2` and `c m₁ ≤ s² m`. -/
theorem exists_consts {C₇ θ c : ℝ} (hC : 1 ≤ C₇) (hθ : θ ∈ Ioo (0 : ℝ) 1) (hc : 1 ≤ c) :
    ∃ s : ℝ, 1 ≤ s ∧ ∀ m : ℕ, 1 ≤ m → ∃ m₁ : ℕ, m ≤ m₁ ∧ 6 * (C₇ * s) * m ≤ 1 / 2 * θ * m₁ ∧ c * m₁ ≤ s ^ 2 * m := by
  have hθ0 := hθ.1
  obtain ⟨r, hr⟩ : ∃ r, r = 12 * C₇ / θ := ⟨_, rfl⟩
  have hr' : r * θ = 12 * C₇ := by rw [hr]; field_simp
  have hr1 : 1 ≤ r := by rw [hr, le_div_iff₀ hθ0]; linarith [hθ.2]
  have hs : 1 ≤ c * (r + 1) := by nlinarith
  refine ⟨c * (r + 1), hs, fun m hm => ⟨⌈r * (c * (r + 1)) * m⌉₊, ?_, ?_, ?_⟩⟩
  all_goals
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h1 := Nat.le_ceil (r * (c * (r + 1)) * m)
    have h2 := Nat.ceil_lt_add_one (show 0 ≤ r * (c * (r + 1)) * m by positivity)
    generalize hse : c * (r + 1) = s at *
  · have : (m : ℝ) ≤ r * s * m := le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hr1 hs)
    exact_mod_cast this.trans h1
  · have h3 := mul_le_mul_of_nonneg_left h1 hθ0.le
    have h4 : θ * (r * s * m) = 12 * C₇ * s * m := by rw [← hr']; ring
    linarith
  · have h3 : c * ⌈r * s * m⌉₊ ≤ c * (r * s * m + s * m) := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    have h4 : c * (r * s * m + s * m) = s ^ 2 * m := by rw [sq, ← hse]; ring
    linarith

/-- The numbers of the union bound. -/
theorem union_arith {a c t : ℝ} {N C : ℝ} (m₁ : ℕ) (hC0 : 0 ≤ C) (hN : N ≤ C * (2 : ℝ) ^ (10 * d * m₁)) (hC : 2 * C ≤ (2 : ℝ) ^ (m₁ : ℝ)) (hc : c = 10 * d + a + 1)
    (ht : c * m₁ ≤ t) : N * (2 : ℝ) ^ (-t) ≤ 1 / 2 * (2 : ℝ) ^ (-(a * m₁)) := by
  have h1 : (2 : ℝ) ^ (-t) ≤ (2 : ℝ) ^ (-(c * m₁)) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have p1 : (0 : ℝ) < (2 : ℝ) ^ (-(a * m₁)) := Real.rpow_pos_of_pos two_pos _
  have p2 : (0 : ℝ) < (2 : ℝ) ^ (-(m₁ : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have e1 : (2 : ℝ) ^ (10 * d * m₁) * (2 : ℝ) ^ (-(c * m₁)) = (2 : ℝ) ^ (-(m₁ : ℝ)) * (2 : ℝ) ^ (-(a * m₁)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 1
    rw [hc]; push_cast; ring
  have e2 : (2 : ℝ) ^ (m₁ : ℝ) * (2 : ℝ) ^ (-(m₁ : ℝ)) = 1 := by rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
  have h2 : C * (2 : ℝ) ^ (-(m₁ : ℝ)) ≤ 1 / 2 := by nlinarith
  calc N * (2 : ℝ) ^ (-t) ≤ C * (2 : ℝ) ^ (10 * d * m₁) * (2 : ℝ) ^ (-(c * m₁)) :=
        (mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg two_pos.le _)).trans ((mul_le_mul_of_nonneg_left h1 (by positivity)))
    _ = C * (2 : ℝ) ^ (-(m₁ : ℝ)) * (2 : ℝ) ^ (-(a * m₁)) := by rw [mul_assoc, e1, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 p1.le

end Rpt

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {O : Type*} [MeasurableSpace O] {A : ScaleData d O} {Pi : Measure O}

/-- **Corollary 11.18** (`cor:rarepaths`), near-extremal paths are rare, under the assumption (11.1). `𝒬_{δ,A_Q}` is `NearExtremal δ AQ`. -/
theorem near_extremal_paths_rare (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (hS : IsScaleSystem K ξ A Pi) (hN : IsNormalized A Pi)
    (hne : IsUnequal A Pi) {AQ K₀ ϑ₁ δ₀ : ℝ} (hAQ : 1 ≤ AQ) (hK₀ : 1 ≤ K₀) (hϑ : ϑ₁ ∈ Ioo (0 : ℝ) 1) (hδ₀ : δ₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ δ ∈ Ioo 0 δ₀, ∃ O₁ : Set O, MeasurableSet O₁ ∧ Pi O₁ᶜ ≤ ENNReal.ofReal ϑ₁ ∧ ∀ ω ∈ O₁, ∀ (V : A.Field K ω) (b : ℕ),
      V.windowLaw b {p | NearExtremal δ AQ (V.winD ξ p) (V.winE ξ p)} ≤ ENNReal.ofReal (δ ^ K₀) := by
  -- the constants
  obtain ⟨C₇, hC₇⟩ := (window_properties hd hξ hq hS hN).2
  have hC1 : 1 ≤ C₇ := hC₇.1
  obtain ⟨B, hBe⟩ : ∃ B, B = (6 * K₀ * C₇) ^ 2 + 1 := ⟨_, rfl⟩
  have hB : 1 ≤ B := by rw [hBe]; nlinarith [sq_nonneg (6 * K₀ * C₇)]
  obtain ⟨γ, hγe⟩ : ∃ γ, γ = C₇ * √B := ⟨_, rfl⟩
  have hγ : 1 ≤ γ := hγe ▸ one_le_mul_of_one_le_of_one_le hC1 (Real.one_le_sqrt.2 hB)
  have hBγ : 6 * K₀ * γ ≤ B := by
    have h1 : 6 * K₀ * C₇ ≤ √B := Real.le_sqrt_of_sq_le (by rw [hBe]; linarith)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg B)
    rw [Real.mul_self_sqrt (by linarith)] at h2
    rw [hγe]; linarith
  obtain ⟨-, -, θ, -, -, ⟨-, -, hθ, -⟩, mD, -, hdisc⟩ := near_extremal_discretization hd hξ hq hS hN hC₇ hB hAQ
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 10 * d + 6 * K₀ * γ + 1 := ⟨_, rfl⟩
  have hKγ : 1 ≤ K₀ * γ := one_le_mul_of_one_le_of_one_le hK₀ hγ
  obtain ⟨s, hs, hsm⟩ := Rpt.exists_consts hC1 hθ (c := c) (by rw [hc]; nlinarith [Nat.cast_nonneg (α := ℝ) d])
  obtain ⟨mC, O₂, hO2, hO2P, hcount⟩ := near_extremal_pairs_rare hd hξ hq hS hN hne hC₇ (B := s ^ 2) (one_le_pow₀ hs) hAQ hϑ
  rw [Real.sqrt_sq (by linarith)] at hcount
  obtain ⟨m₂, h2⟩ := Cnt.exists_poly one_pos (2 * (17 : ℝ) ^ (2 * d)) 0
  obtain ⟨m₃, h3⟩ := Cnt.exists_poly one_pos (2 * δ₀⁻¹) 0
  obtain ⟨m, hm⟩ : ∃ m, m = max 1 (max mD (max mC (max m₂ m₃))) := ⟨_, rfl⟩
  have hm' := hm.ge
  simp only [max_le_iff] at hm'
  obtain ⟨e1, e2, e3, e4, e5⟩ := hm'
  obtain ⟨m₁, hm1, hθm, hcm⟩ := hsm m e1
  have hm1' : (1 : ℝ) ≤ m₁ := by exact_mod_cast e1.trans hm1
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (2 : ℝ) ^ (-(6 * γ * m₁)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδ ▸ Real.rpow_pos_of_pos two_pos _
  have hδK : δ ^ K₀ = (2 : ℝ) ^ (-(6 * K₀ * γ * m₁)) := by
    rw [hδ, ← Real.rpow_mul two_pos.le]; congr 1; ring
  have hδlt : δ < δ₀ := by
    have h := h3 m₁ (e5.trans hm1)
    rw [pow_zero, mul_one, one_mul] at h
    have h4 : δ ≤ (2 : ℝ) ^ (-(m₁ : ℝ)) := hδ ▸ Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
    have h5 : δ₀⁻¹ < (2 : ℝ) ^ (m₁ : ℝ) := by linarith [inv_pos.2 hδ₀.1]
    rw [Real.rpow_neg two_pos.le] at h4
    exact h4.trans_lt (inv_lt_of_inv_lt₀ hδ₀.1 h5)
  -- the environments
  obtain ⟨G, hG⟩ : ∃ G, G = {ω | ∀ (V : A.Field K ω) (b m : ℕ), mD ≤ m →
    V.windowLaw b {p | ¬ V.DiscretePaths ξ (C₇ * √B) AQ θ m p} ≤ ENNReal.ofReal ((2 : ℝ) ^ (-((B + 1) * m)))} := ⟨_, rfl⟩
  have hG0 : Pi Gᶜ = 0 := by rw [hG]; exact hdisc
  refine ⟨δ, ⟨hδ0, hδlt⟩, O₂ ∩ (toMeasurable Pi Gᶜ)ᶜ, hO2.inter (measurableSet_toMeasurable _ _).compl, ?_, fun ω hω V b => ?_⟩
  · rw [compl_inter, compl_compl]
    refine (measure_union_le _ _).trans ?_
    rw [measure_toMeasurable, hG0, add_zero]; exact hO2P
  have hωG : ω ∈ G := by_contra fun h => hω.2 (subset_toMeasurable _ _ h)
  rw [hG] at hωG
  have hD := hωG V b m₁ (e2.trans hm1)
  rw [← hγe] at hD
  -- the union over the pairs of cubes
  obtain ⟨F, hF, hFm⟩ := Rpt.cubes_finset d (5 * m₁)
  classical
  obtain ⟨S, hSe⟩ : ∃ S : Zd d × Zd d → Set (C(Space d, ℝ) × Triple d), S = fun v => {p |
      (gridCube ((5 * m₁ : ℕ) : ℝ) v.1 ⊆ cbox (0 : Space d) 4.6 \ obox 0 4.4 ∧ gridCube ((5 * m₁ : ℕ) : ℝ) v.2 ⊆ cbox (0 : Space d) 7.6 \ obox 0 7.4) ∧
      intSetDist (V.winD ξ p) ringU (gridCube ((5 * m₁ : ℕ) : ℝ) v.1) (gridCube ((5 * m₁ : ℕ) : ℝ) v.2) ≤ ENNReal.ofReal AQ ∧
      intSetDist (V.winD ξ p) ringU (gridCube ((5 * m₁ : ℕ) : ℝ) v.1) (gridCube ((5 * m₁ : ℕ) : ℝ) v.2) ≤
        intSetDist (V.winE ξ p) ringU (gridCube ((5 * m₁ : ℕ) : ℝ) v.1) (gridCube ((5 * m₁ : ℕ) : ℝ) v.2) +
          ENNReal.ofReal ((2 : ℝ) ^ (-(6 * (C₇ * s) * m)))} := ⟨_, rfl⟩
  have hSb : ∀ v, V.windowLaw b (S v) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(s ^ 2 * m))) := fun v => by
    by_cases hv : gridCube ((5 * m₁ : ℕ) : ℝ) v.1 ⊆ cbox (0 : Space d) 4.6 \ obox 0 4.4 ∧ gridCube ((5 * m₁ : ℕ) : ℝ) v.2 ⊆ cbox (0 : Space d) 7.6 \ obox 0 7.4
    · refine le_trans (measure_mono ?_) (hcount ω hω.1 V b m e3 _ _ (Rpt.isCompact_gridCube _ v.1) (Rpt.isCompact_gridCube _ v.2) hv.1 hv.2)
      rw [hSe]; exact fun p hp => hp.2
    · have : S v = ∅ := by rw [hSe]; exact eq_empty_of_forall_notMem fun p hp => hv hp.1
      rw [this, measure_empty]; exact zero_le
  have hsub : {p | NearExtremal δ AQ (V.winD ξ p) (V.winE ξ p)} ⊆ {p | ¬ V.DiscretePaths ξ γ AQ θ m₁ p} ∪ ⋃ v ∈ F ×ˢ F, S v := fun p hp => by
    by_cases hdp : V.DiscretePaths ξ γ AQ θ m₁ p
    swap; · exact Or.inl hdp
    obtain ⟨Q, l, hQ, hQR, hQ0, hQl, hlA, hE⟩ := Rpt.exists_param (by linarith) hp
    have hnear : ENNReal.ofReal (l - (2 : ℝ) ^ (-(6 * γ * m₁))) ≤ intDist (V.winE ξ p) ringU (Q 0) (Q l) := by
      rw [← hδ, ENNReal.ofReal_sub _ hδ0.le]
      exact tsub_le_iff_right.2 hE
    obtain ⟨v₁, v₂, k1, k2, k3, k4⟩ := hdp Q l hQ hQR hQ0 hQl hlA hnear
    have ecast : (5 * (m₁ : ℝ)) = ((5 * m₁ : ℕ) : ℝ) := by push_cast; ring
    rw [ecast] at k1 k2 k3 k4
    have hbox : ∀ r : ℝ, r ≤ 8 → cbox (0 : Space d) r ⊆ cbox 0 8 := fun r hr => cbox_mono 0 hr
    refine Or.inr (mem_iUnion₂.2 ⟨(v₁, v₂), Finset.mem_product.2 ⟨hFm _ (k1.trans (sdiff_subset.trans (hbox _ (by norm_num)))),
      hFm _ (k2.trans (sdiff_subset.trans (hbox _ (by norm_num))))⟩, ?_⟩)
    rw [hSe]
    exact ⟨⟨k1, k2⟩, k3, k4.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))))⟩
  -- the numbers
  have hcard : ((F ×ˢ F).card : ℝ) ≤ (17 : ℝ) ^ (2 * d) * (2 : ℝ) ^ (10 * d * m₁) := by
    rw [Finset.card_product, Nat.cast_mul]
    refine (mul_le_mul hF hF (Nat.cast_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [mul_pow, ← pow_mul]; ring
  have hU : V.windowLaw b (⋃ v ∈ F ×ˢ F, S v) ≤ ENNReal.ofReal (1 / 2 * δ ^ K₀) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun v _ => hSb v).trans ?_)
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hδK]
    have h := h2 m₁ (e4.trans hm1)
    rw [pow_zero, mul_one, one_mul] at h
    exact ENNReal.ofReal_le_ofReal (Rpt.union_arith m₁ (by positivity) hcard h hc hcm)
  have hD' : ENNReal.ofReal ((2 : ℝ) ^ (-((B + 1) * m₁))) ≤ ENNReal.ofReal (1 / 2 * δ ^ K₀) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have e : 1 / 2 * δ ^ K₀ = (2 : ℝ) ^ (-1 + -(6 * K₀ * γ * m₁)) := by
      rw [hδK, Real.rpow_add two_pos, Real.rpow_neg_one]; norm_num
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add (hD.trans hD') hU).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end NonposCharge.Proofs
