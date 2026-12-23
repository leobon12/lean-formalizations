import NonposCharge.Proofs.S12AllA
import NonposCharge.Proofs.S12Clo
import NonposCharge.Proofs.S11Rig

/-!
# Proposition 12.3 (`prop:alllimits`), all limits agree

`all_limits_agree` is the statement of the text.
`not_frequently`: for `r < C_*(ω)` it is impossible that for arbitrarily large `J` at least half of the ratios `R_j = κ'_j/κ_j`, `j ∈ [J,2J]`, are at most `r`. If `C_*(ω) > 1`, take `1 < r < C_*(ω)`. Then more than half of the
`R_j` are larger than `r` for all large `J`, so at least half of the inverse ratios are at most `r⁻¹ < 1 ≤ C_*(ω^sw)`, which is impossible for `ω^sw`. So `C_*(ω) ≤ 1` for all `ω`, that is, `E ≤ D`, and `D ≤ E` by the
same for `ω^sw`. No medians are needed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

namespace All12
open NonposCharge.Proofs.Den

/-! ### One label -/

theorem endP_far {x y : Space d} (h : EndP x y) : y ∉ obox x 1 := by
  intro hy
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine h2 fun i => ?_
    have e1 := hy i; have e2 := h1 i
    have e3 := abs_sub_le (y i) (x i) ((0 : Space d) i)
    linarith
  · refine h2 fun i => ?_
    have e1 := hy i; have e2 := h1 i
    have e3 := abs_sub_le (x i) (y i) ((0 : Space d) i)
    rw [abs_sub_comm] at e1
    linarith

/-- At a certified label the subpaths in (12.1) have length at least `b₃`. -/
theorem exists_length {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) {L : ℕ} : ∃ b₃ : ℝ, 0 < b₃ ∧ ∀ (η : ℕ → Space d → ℝ) (D E : ExtMetric (Space d)), Certified ξ q L ⊤ η D E →
    ∀ (Q : ℝ → Space d) (s s' : ℝ), D.IsCurve Q s s' → MapsTo Q (Icc s s') ringR → EndP (Q s) (Q s') → ENNReal.ofReal b₃ ≤ D.len Q s s' := by
  rcases Nat.eq_zero_or_pos L with hL | hL
  · exact ⟨1, one_pos, fun η D E h => absurd h.one_le (by omega)⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  refine ⟨(L : ℝ)⁻¹ * ((2 : ℝ) ^ (-(ξ * q + 1 / 40) * ((L + 2 : ℕ) : ℝ)) * Real.exp (ξ * -(L * ((L + 2 : ℕ) : ℝ)))), by positivity, fun η D E h Q s s' hQ hR hend => ?_⟩
  have hx : Q s ∈ (annA : Set (Space d)) := Cnt.ringR_sub_annA (hR ⟨le_rfl, hQ.1⟩)
  have hy : Q s' ∈ (annA : Set (Space d)) := Cnt.ringR_sub_annA (hR ⟨hQ.1, le_rfl⟩)
  have h1 : (2 : ℝ) ^ (2 - ((L + 2 : ℕ) : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by push_cast; linarith)
  have h2 := h.lower (L + 2) (by omega) le_top D (Or.inl rfl) _ hx _ hy fun hn => endP_far hend fun i => (hn i).trans_le h1
  have h3 := (abs_le.1 (h.bound (L + 2) (by omega) _ hx)).1
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (h2.trans (intDist_le_len hQ (hR.mono_right Cnt.ringR_sub_annA)))
  unfold uFun
  gcongr

/-- A label with `R_j ≤ r < c₀` which is certified and not in `𝒩_{ε,A}` gives a saving. -/
theorem not_noSaving {A ϱ r c₀ b₃ ε : ℝ} (hr : 0 < r) (hrc : r < c₀) (hϱ : ϱ ≤ r) (hb : 0 < b₃) (hε : 0 ≤ ε) (hε' : r * ε ≤ (c₀ - r) * b₃ / 2) {D E : ExtMetric (Space d)}
    (hlen : ∀ (Q : ℝ → Space d) (s s' : ℝ), D.IsCurve Q s s' → MapsTo Q (Icc s s') ringR → EndP (Q s) (Q s') → ENNReal.ofReal b₃ ≤ D.len Q s s')
    (hfar : ¬ IsFar ε A D E) : ¬ NoSaving A ϱ c₀ ((c₀ - r) * b₃ / 2) D E := by
  rintro ⟨Q, a, b, hQ, hR, h4, h8, hA, hns⟩
  refine hfar ⟨Q, a, b, hQ, hR, h4, h8, hA, fun s s' h1 h2 h3 hend => ?_⟩
  by_contra hno
  have hno := not_lt.1 hno
  have h5 := hlen Q s s' (Bind.isCurve_sub hQ h1 h2 h3) (hR.mono_left (Icc_subset_Icc h1 h3)) hend
  have h6 : D.len Q s s' ≠ ∞ := (((Bind.len_mono D Q h1 h3).trans hA).trans_lt ENNReal.ofReal_lt_top).ne
  have h7 : ENNReal.ofReal c₀ * D.len Q s s' < ENNReal.ofReal r * (D.len Q s s' + ENNReal.ofReal ε) + ENNReal.ofReal ((c₀ - r) * b₃ / 2) :=
    (hns s s' h1 h2 h3).trans_le (add_le_add_left (mul_le_mul' (ENNReal.ofReal_le_ofReal hϱ) hno) _)
  have hδ : 0 ≤ (c₀ - r) * b₃ / 2 := by have := sub_pos.2 hrc; positivity
  have h9 : b₃ ≤ (D.len Q s s').toReal := (ENNReal.ofReal_le_iff_le_toReal h6).1 h5
  rw [← ENNReal.ofReal_toReal h6, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hε, ← ENNReal.ofReal_mul (hr.trans hrc).le, ← ENNReal.ofReal_mul hr.le,
    ← ENNReal.ofReal_add (mul_nonneg hr.le (add_nonneg ENNReal.toReal_nonneg hε)) hδ] at h7
  have h10 := lt_of_not_ge fun h => absurd h7 (not_lt.2 (ENNReal.ofReal_le_ofReal h))
  nlinarith [mul_le_mul_of_nonneg_left h9 (sub_pos.2 hrc).le]

/-! ### Numbers of depths -/

theorem finite_depths (J : ℕ) (R : ℕ → Prop) : {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ R j}.Finite := (finite_Icc J (2 * J)).subset fun _ hj => ⟨hj.1, hj.2.1⟩

/-- Markov's inequality; the shift by `b` changes the numbers by at most `b`. -/
theorem eventually_count {f : ℕ → ℝ≥0∞} (hf : Tendsto (fun J : ℕ => (∑ j ∈ Finset.Icc J (2 * J), f j) / ((J : ℝ≥0∞) + 1)) atTop (𝓝 0)) (b : ℕ) {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞)
    {ϑ : ℝ} (hϑ : 0 < ϑ) : ∀ᶠ J : ℕ in atTop, (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ c < f (j - b)} : ℝ) ≤ ϑ * J := by
  have hϑ4 : 0 < ENNReal.ofReal (ϑ / 4) := ENNReal.ofReal_pos.2 (by positivity)
  have h1 := (tendsto_sub_atTop_nat b).eventually (ENNReal.tendsto_nhds_zero.1 hf (c * ENNReal.ofReal (ϑ / 4)) (ENNReal.mul_pos hc hϑ4.ne'))
  filter_upwards [h1, eventually_ge_atTop b, eventually_ge_atTop 1, eventually_ge_atTop ⌈2 * b / ϑ⌉₊] with J h2 h3 h4 h5
  obtain ⟨I, rfl⟩ := Nat.exists_eq_add_of_le' h3
  rw [Nat.add_sub_cancel] at h2
  classical
  set N := (Finset.Icc I (2 * I)).filter fun i => c < f i with hN
  -- Markov
  have h6 : c * (N.card : ℝ≥0∞) ≤ c * (ENNReal.ofReal (ϑ / 4) * ((I : ℝ≥0∞) + 1)) := by
    calc c * (N.card : ℝ≥0∞) = ∑ _i ∈ N, c := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ N, f i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.1 hi).2.le
      _ ≤ ∑ i ∈ Finset.Icc I (2 * I), f i := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ c * ENNReal.ofReal (ϑ / 4) * ((I : ℝ≥0∞) + 1) := (ENNReal.div_le_iff (by simp) (by finiteness)).1 h2
      _ = _ := mul_assoc _ _ _
  have h7 : (N.card : ℝ) ≤ ϑ / 4 * (I + 1) := by
    have h8 := ENNReal.toReal_mono (by finiteness) ((ENNReal.mul_le_mul_iff_right hc hc').1 h6)
    rwa [ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_natCast,
      ENNReal.toReal_one] at h8
  -- the shift
  have h8 : {j : ℕ | I + b ≤ j ∧ j ≤ 2 * (I + b) ∧ c < f (j - b)} ⊆ ((N.image (· + b) ∪ Finset.Ioc (2 * I + b) (2 * I + b + b) : Finset ℕ) : Set ℕ) := by
    rintro j ⟨e1, e2, e3⟩
    rw [Finset.coe_union, mem_union, Finset.mem_coe, Finset.mem_coe, Finset.mem_image, Finset.mem_Ioc]
    by_cases h : j ≤ 2 * I + b
    · exact Or.inl ⟨j - b, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, e3⟩, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  have h9 : Set.ncard {j : ℕ | I + b ≤ j ∧ j ≤ 2 * (I + b) ∧ c < f (j - b)} ≤ N.card + b := by
    refine (Set.ncard_le_ncard h8 (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    refine (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le ?_)
    rw [Nat.card_Ioc]; omega
  have h10 : (Set.ncard {j : ℕ | I + b ≤ j ∧ j ≤ 2 * (I + b) ∧ c < f (j - b)} : ℝ) ≤ N.card + b := by exact_mod_cast h9
  have h11 : 2 * (b : ℝ) ≤ ((I + b : ℕ) : ℝ) * ϑ := (div_le_iff₀ hϑ).1 (Nat.ceil_le.1 h5)
  have h12 : (1 : ℝ) ≤ ((I + b : ℕ) : ℝ) := by exact_mod_cast h4
  have h13 : (I : ℝ) ≤ ((I + b : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
  have h14 : ϑ / 4 * (I + 1) ≤ ϑ / 4 * (2 * ((I + b : ℕ) : ℝ)) := by gcongr; linarith
  linarith

/-- The numbers of depths in the last step of the claim. -/
theorem count_rest {J : ℕ} {A F C G : ℕ → Prop} (hA : (J : ℝ) / 2 ≤ Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ A j})
    (hF : (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ F j} : ℝ) ≤ 4 * (1 / 40) * J) (hC : (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ C j} : ℝ) ≤ 1 / 100 * J)
    (h : ∀ j, A j → ¬ F j → ¬ C j → G j) : (J : ℝ) / 4 ≤ Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ G j} := by
  have h1 : {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ A j} ⊆ ({j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ F j} ∪ {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ C j}) ∪ {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ G j} := by
    rintro j ⟨e1, e2, e3⟩
    by_cases h4 : F j
    · exact Or.inl (Or.inl ⟨e1, e2, h4⟩)
    by_cases h5 : C j
    · exact Or.inl (Or.inr ⟨e1, e2, h5⟩)
    · exact Or.inr ⟨e1, e2, h j e3 h4 h5⟩
  have h2 := (Set.ncard_le_ncard h1 (((finite_depths J F).union (finite_depths J C)).union (finite_depths J G))).trans
    ((Set.ncard_union_le _ _).trans (add_le_add_left (Set.ncard_union_le _ _) _))
  have h3 : (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ A j} : ℝ) ≤ Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ F j} + Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ C j} +
      Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ G j} := by exact_mod_cast h2
  have h4 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  linarith

/-- At least half of the ratios are `≤ r`, or at least half of the inverse ratios are `≤ r⁻¹`. -/
theorem count_half (a b : ℕ → PosReal) {r : ℝ} (hr : 0 < r) (J : ℕ) :
    (J : ℝ) / 2 ≤ Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ (b j : ℝ) / a j ≤ r} ∨ (J : ℝ) / 2 ≤ Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ (a j : ℝ) / b j ≤ r⁻¹} := by
  have hsub : Icc J (2 * J) ⊆ {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ (b j : ℝ) / a j ≤ r} ∪ {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ (a j : ℝ) / b j ≤ r⁻¹} := by
    intro j hj
    rcases le_total ((b j : ℝ) / a j) r with h | h
    · exact Or.inl ⟨hj.1, hj.2, h⟩
    · refine Or.inr ⟨hj.1, hj.2, ?_⟩
      rw [← inv_div]
      exact inv_anti₀ hr h
  have h1 := (ncard_le_ncard hsub ((finite_depths J _).union (finite_depths J _))).trans (ncard_union_le _ _)
  have h2 : (Icc J (2 * J)).ncard = J + 1 := by
    rw [← Finset.coe_Icc, ncard_coe_finset, Nat.card_Icc]; omega
  rw [h2] at h1
  have h3 : (J : ℝ) + 1 ≤ Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ (b j : ℝ) / a j ≤ r} +
      Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ (a j : ℝ) / b j ≤ r⁻¹} := by exact_mod_cast h1
  by_contra! h4
  linarith [h4.1, h4.2]

/-! ### The claim -/

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem Cstar_facts (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (S : Setup K P) (ω : S.limitSet ξ) :
    ENNReal.ofReal ((S.canon ξ).Cstar ω).toReal = (S.canon ξ).Cstar ω ∧ (∀ᵐ p ∂(S.canon ξ).law ω, LeMul ((S.canon ξ).Cstar ω).toReal p) ∧ 1 ≤ ((S.canon ξ).Cstar ω).toReal := by
  obtain ⟨C₁, hC₁, hC⟩ := optimal_constant_bounds (K := K) hd hξ hq
  have h0 : (S.canon ξ).Cstar ω ≠ 0 := ((ENNReal.ofReal_pos.2 (inv_pos.2 hC₁)).trans_le (hC S ω).1).ne'
  have h1 : (S.canon ξ).Cstar ω ≠ ∞ := ((hC S ω).2.trans_lt ENNReal.ofReal_lt_top).ne
  have h2 := (S.canon ξ).ae_le_Cstar ω h0 h1
  exact ⟨ENNReal.ofReal_toReal h1, h2, S10Cmp.one_le_of_leMul hd hξ hq S ω (ENNReal.toReal_pos h0 h1) h2⟩

/-- **The claim**: for `r < C_*(ω)` it does not happen for arbitrarily large `J` that at least half of the `R_j`, `j ∈ [J,2J]`, are at most `r`. -/
theorem not_frequently (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (S : Setup K P) (ω : S.limitSet ξ) {r : ℝ} (hr : 0 < r) (hrc : r < ((S.canon ξ).Cstar ω).toReal) :
    ¬ ∃ᶠ J : ℕ in atTop, (J : ℝ) / 2 ≤ Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ((S.canon ξ).kE j ω : ℝ) / (S.canon ξ).kD j ω ≤ r} := by
  intro hfreq
  have hA := (canonical_scaleFamily hd hξ hq S).1
  obtain ⟨hC1, hle, hC2⟩ := Cstar_facts hd hξ hq S ω
  set A := S.canon ξ with hAdef
  set c₀ := (A.Cstar ω).toReal with hc₀
  have hc₀0 : 0 < c₀ := hr.trans hrc
  -- constants
  obtain ⟨AQ, hAQ, hsav⟩ := savings_along_geodesics hd hξ hq A hA
  obtain ⟨L, Js, C', hcert⟩ := certified_labels_scaleFamily hd hξ hq A hA (1 / 100) (by norm_num) 1
  obtain ⟨b₃, hb₃, hlen⟩ := exists_length (d := d) hξ (charge K ξ) (L := L)
  have hδ : 0 < (c₀ - r) * b₃ / 2 := by have := sub_pos.2 hrc; positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min (1 / 2) ((c₀ - r) * b₃ / 2 / r) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; exact lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 / 2 := by rw [hε]; exact min_le_left _ _
  have hε2 : r * ε ≤ (c₀ - r) * b₃ / 2 := by
    have h1 : ε ≤ (c₀ - r) * b₃ / 2 / r := by rw [hε]; exact min_le_right _ _
    rw [mul_comm]; exact (le_div_iff₀ hr).1 h1
  have hden0 : 1 ≤ 8 * (ξ + 1) * (AQ + 1) := by nlinarith
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁ : ℝ, ε₁ = ε / (8 * (ξ + 1) * (AQ + 1)) := ⟨_, rfl⟩
  have hε₁0 : 0 < ε₁ := by rw [hε₁]; exact div_pos hε0 (by linarith)
  have hε₁1 : ε₁ ≤ 1 := by rw [hε₁, div_le_one (by linarith)]; linarith
  have hε₁2 : 8 * (ξ * ε₁) * (AQ + 1) ≤ ε := by
    have h1 : ε₁ * (8 * (ξ + 1) * (AQ + 1)) = ε := by rw [hε₁]; exact div_mul_cancel₀ _ (by linarith)
    have h2 : 0 ≤ 8 * ε₁ * (AQ + 1) := by positivity
    linarith
  obtain ⟨Cb, hCb, hden⟩ := label_event_density hd K
  obtain ⟨R, hR⟩ := exists_isKernelRadius K
  obtain ⟨b₀, _, -, -, -, -, hb₀⟩ := NonposCharge.Proofs.Occ.exists_base hR 0
  obtain ⟨b, hb, hb1⟩ : ∃ b : ℕ, 12 ≤ b ∧ Cb * √((b : ℝ) + b₀) / (ε₁ * (1 / 40)) ≤ (2 : ℝ) ^ b := by
    obtain ⟨δ₀, hδ₀, h⟩ := Rig.exists_consts (Cb / (ε₁ * (1 / 40))) b₀
    obtain ⟨b, h1, h2, -⟩ := h (δ₀ / 2) ⟨by linarith [hδ₀.1], by linarith [hδ₀.1]⟩
    refine ⟨b, h1, le_trans ?_ h2⟩
    rw [mul_div_right_comm]
    exact le_div_self (by positivity) (by linarith [hδ₀.1]) (by linarith [hδ₀.2])
  -- the sets of pairs
  obtain ⟨T, -, hT⟩ := exists_farSet (d := d) (by omega) ε (A := AQ) (by linarith)
  obtain ⟨T', hT'u, hT'⟩ := exists_farSet (d := d) (by omega) (ε / 2) (A := AQ + 1) (by linarith)
  have V : ∀ ω, A.Field K ω := fun ω => (hA.nonempty_field ω).some
  have h3 := hden hξ hq A hA b₀ hb₀ ε₁ ⟨hε₁0, hε₁1⟩ (1 / 40) ⟨by norm_num, by norm_num⟩ b hb hb1 T T' hT'u (fun D' E' hD hE g hg hgT hs => by
      have hw : Continuous fun x => Real.exp (ξ * g x) := Real.continuous_exp.comp (continuous_const.mul hg.continuous)
      have hpos : ∀ x, 0 < Real.exp (ξ * g x) := fun _ => Real.exp_pos _
      exact (hT' _ _ hD hE).2 (isFar_tilt hξ hε₁0.le (by linarith) hAQ hε₁2 hD hE hg.continuous hs
        ((hT _ _ (weylMet_isLocallyRegular hD hw hpos) (weylMet_isLocallyRegular hE hw hpos)).1 hgT))) V ω
  -- few exceptional depths, by Lemma 12.2
  have hclose := eventually_count (limits_close_at_most_depths hd hξ hq S V ω b (A := AQ + 1) (ε := ε / 2) (by linarith) ⟨by linarith, by linarith⟩) b
    (c := ENNReal.ofReal ((2 : ℝ) ^ (-((4 * ((d : ℝ) + 1) * ((b : ℝ) + b₀) + 1) / (1 / 40))))) (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top
    (ϑ := 1 / 40) (by norm_num)
  have hprob : ∀ ω : S.limitSet ξ, A.law ω {p' | annPair (labelMet ξ (A.kD · ω) ((V ω).1.levels p') p'.2.1 0 b) (labelMet ξ (A.kE · ω) ((V ω).1.levels p') p'.2.2 0 b) ∈ T'} ≤
      A.law ω {p | IsFar (ε / 2) (AQ + 1) (labelMet ξ (A.kD · ω) ((V ω).1.levels p) p.2.1 0 b) (labelMet ξ (A.kE · ω) ((V ω).1.levels p) p.2.2 0 b)} := fun ω => by
    refine measure_mono_ae ?_
    filter_upwards [hA.regular ω] with p hp h
    exact (hT' _ _ (affMet_isLocallyRegular hp.1 _ _ _) (affMet_isLocallyRegular hp.2 _ _ _)).1 h
  have hBC := Sav.ae_eventually_of_bound (d := d) (P := A.law ω) fun J h1 h2 => hcert ω (V ω) 0 J J h1 h2
  -- Proposition 10.11
  obtain ⟨c', hc', hfin⟩ := hsav ω (V ω) c₀ ((c₀ - r) * b₃ / 2) hc₀0 hδ hle (by
    filter_upwards [h3, hA.regular ω, hBC] with p hp hr' hce R
    refine (hfreq.and_eventually ((hp R).and (hce.and (hclose.and ((eventually_ge_atTop (2 * (b + b₀))).and (eventually_ge_atTop R)))))).mono ?_
    rintro J ⟨h4, h5, h6, h7, h8, h9⟩ x hx
    have h10 := h5 h8 (by
      refine le_trans ?_ h7
      exact Nat.cast_le.2 (Set.ncard_le_ncard (fun j hj => ⟨hj.1, hj.2.1, hj.2.2.trans_le (hprob _)⟩) (finite_depths J _))) x hx
    have h11 := not_not.1 h6 x (by
      intro i
      have h12 : (R : ℝ) ≤ J := by exact_mod_cast h9
      simpa using (hx i).trans h12)
    simp only [zero_add] at h11
    refine count_rest h4 h10 h11 fun j e1 e2 e3 => ⟨e1.trans hrc.le, ?_⟩
    exact not_noSaving hr hrc e1 hb₃ hε0.le hε2 (hlen _ _ _ (not_not.1 e3)) fun hF =>
      e2 ((hT _ _ (affMet_isLocallyRegular hr'.1 _ _ _) (affMet_isLocallyRegular hr'.2 _ _ _)).2 hF))
  refine A.not_ae_of_lt_Cstar ω (c := (1 - c') * c₀) ?_ hfin
  rw [← hC1]
  exact (ENNReal.ofReal_lt_ofReal_iff hc₀0).2 (by nlinarith [mul_pos hc'.1 hc₀0])

/-- `E ≤ D` almost surely, for every `ω ∈ 𝔒_*`. -/
theorem ae_le (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (S : Setup K P) (ω : S.limitSet ξ) : ∀ᵐ p ∂(S.canon ξ).law ω, ∀ x y : Space d, p.2.2 (x, y) ≤ p.2.1 (x, y) := by
  have h1 : ((S.canon ξ).Cstar ω).toReal ≤ 1 := by
    by_contra hn
    have hn := not_le.1 hn
    obtain ⟨r, hr1, hr2⟩ := exists_between hn
    have hr0 : 0 < r := one_pos.trans hr1
    obtain ⟨ω', -, hk⟩ := ((canonical_scaleFamily hd hξ hq S).2.2 ω).1
    have h2 := not_frequently hd hξ hq S ω hr0 hr2
    have h3 := not_frequently hd hξ hq S ω' (inv_pos.2 hr0) ((inv_lt_one_of_one_lt₀ hr1).trans_le (Cstar_facts hd hξ hq S ω').2.2)
    simp only [(hk _).1, (hk _).2] at h3
    obtain ⟨J, h4, h5⟩ := ((Filter.not_frequently.1 h2).and (Filter.not_frequently.1 h3)).exists
    exact (count_half (fun j => (S.canon ξ).kD j ω) (fun j => (S.canon ξ).kE j ω) hr0 J).elim h4 h5
  filter_upwards [(Cstar_facts hd hξ hq S ω).2.1] with p hp x y
  have h2 := hp.mono h1 x y
  rwa [ENNReal.ofReal_one, one_mul] at h2

end All12

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

/-- **Proposition 12.3** (`prop:alllimits`), all limits agree. -/
theorem all_limits_agree (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P)
    (ω : S.limitSet ξ) : ∀ᵐ p ∂(S.canon ξ).law ω, p.2.1 = p.2.2 := by
  obtain ⟨ω', hω', -⟩ := ((canonical_scaleFamily hd hξ hq S).2.2 ω).1
  have h1 := All12.ae_le hd hξ hq S ω'
  have hm : Measurable fun p : Triple d => ((p.1, p.2.2, p.2.1) : Triple d) :=
    measurable_fst.prodMk ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))
  have hi : MeasurableEmbedding fun p : Triple d => ((p.1, p.2.2, p.2.1) : Triple d) :=
    (MeasurableEquiv.mk ⟨_, fun p : Triple d => (p.1, p.2.2, p.2.1), fun _ => rfl, fun _ => rfl⟩ hm hm).measurableEmbedding
  rw [hω', hi.ae_map_iff] at h1
  filter_upwards [All12.ae_le hd hξ hq S ω, h1] with p h2 h3
  exact ExtMetric.ext fun q => le_antisymm (h3 q.1 q.2) (h2 q.1 q.2)

end NonposCharge.Proofs
