import NonposCharge.Proofs.S10LocD
import NonposCharge.Proofs.S09Cor
import NonposCharge.Proofs.S09ApxRed
import NonposCharge.Proofs.S07Lip
import NonposCharge.Proofs.S03Inv

/-!
# Theorem 10.1 (`thm:local`), fifth part: the good events

`goodEvt`: the escape distances of `h_t^♯` are not small, and most labels at each point are certified for `d_t`. `goodEvt_prob`: up to `ε` it has full probability, uniformly in `t`
(Lemma 3.4 and Corollary 9.12). `good_of_mem`: along outcomes in these events the metrics `d_{t_n}` are `Good`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S10Loc

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-- The good event at the time `t`. -/
def goodEvt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ξ : ℝ) (Lc Λ J₀ : ℕ) (v : ℕ × ℕ → ℝ) (t : ℝ≥0) : Set Ω :=
  {ω | (∀ p : ℕ × ℕ, ENNReal.ofReal (Real.exp (-v p) * S.a ξ t) ≤ escape ξ (S.sharp t ω) (cbox 0 p.1) ((2 : ℝ) ^ (-(p.2 : ℝ)))) ∧
    ∀ J : ℕ, J₀ ≤ J → ((2 * J + Λ : ℕ) : ℝ≥0) ≤ t → ∀ x ∈ cbox (0 : Space d) J, (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ Lc ∣ j ∧
      ¬ LabelCertified ξ (charge K ξ) (S.kap ξ t) (S.kap ξ t) (S.levels ω) (S.dMet ξ t ω) (S.dMet ξ t ω) Λ
        ((⌊t⌋₊ - j : ℕ) : ℕ∞) (centerAt j x) j} : ℝ) ≤ 1 / (4 * Lc) * J}

theorem tail_tendsto {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    Tendsto (fun v : ℝ => ENNReal.ofReal (C * Real.exp (-c * v ^ 2 / Real.log (v + 2)))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun v : ℝ => C * Real.exp (-(c / 2 * v))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (half_pos hc))).const_mul C
    simpa using this
  have h2 : Tendsto (fun v : ℝ => C * Real.exp (-c * v ^ 2 / Real.log (v + 2))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun v => by positivity) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv
    have hl0 : 0 < Real.log (v + 2) := Real.log_pos (by linarith)
    have hl : Real.log (v + 2) ≤ 2 * v := by have := Real.log_le_sub_one_of_pos (by linarith : 0 < v + 2); linarith
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le
    rw [div_le_iff₀ hl0]
    nlinarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ c / 2 * v)]
  have h3 := (ENNReal.continuous_ofReal.tendsto 0).comp h2
  rwa [ENNReal.ofReal_zero] at h3

theorem tendsto_rpow_neg_atTop_two : Tendsto (fun x : ℝ => (2 : ℝ) ^ (-x)) atTop (𝓝 0) := by
  have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (Real.log_pos one_lt_two))
  refine this.congr fun x => ?_
  rw [Real.rpow_def_of_pos two_pos, Function.comp_apply, id, mul_neg]

omit [NeZero d] in
theorem isBounded_cbox (y : Space d) (r : ℝ) : Bornology.IsBounded (cbox y r) := (HigherDimLFPP.Osc.isCompact_box y r).isBounded

theorem goodEvt_prob.{u} (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) :
    ∃ Lc Λ : ℕ, 1 ≤ Lc ∧ ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ (J₀ : ℕ) (v : ℕ × ℕ → ℝ), ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P)
      (t : ℝ≥0), P (goodEvt S ξ Lc Λ J₀ v t)ᶜ ≤ ε := by
  obtain ⟨Lc, hLc, h⟩ := certified_labels_approximations hd K hξ hq
  obtain ⟨C, h⟩ := h Lc le_rfl
  have hLc' : (1 : ℝ) ≤ Lc := by exact_mod_cast hLc
  obtain ⟨Λ, h⟩ := h (1 / (4 * Lc)) ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩ 1
  refine ⟨Lc, Λ, hLc, fun ε hε => ?_⟩
  have hε2 : ε / 2 ≠ 0 := by simpa using hε
  -- the labels
  have hsum : Summable fun J : ℕ => C * (J : ℝ) ^ d * (2 : ℝ) ^ (-(1 * J : ℝ)) := by
    have := (summable_pow_mul_geometric_of_norm_lt_one d (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left C
    refine this.congr fun J => ?_
    rw [one_mul, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow, mul_assoc]
  have htail := ENNReal.tendsto_sum_nat_add (fun J : ℕ => ENNReal.ofReal (C * (J : ℝ) ^ d * (2 : ℝ) ^ (-(1 * J : ℝ)))) hsum.tsum_ofReal_ne_top
  obtain ⟨J₀, hJ₀, hJ₁⟩ := ((htail.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hε2))).and (eventually_ge_atTop (2 * Lc + 1))).exists
  -- the escape distances
  obtain ⟨e, he, hesum⟩ := ENNReal.exists_pos_sum_of_countable' hε2 (ℕ × ℕ)
  have hv : ∀ p : ℕ × ℕ, ∃ v : ℝ, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0),
      P {ω | escape ξ (S.sharp t ω) (cbox 0 p.1) ((2 : ℝ) ^ (-(p.2 : ℝ))) < ENNReal.ofReal (Real.exp (-v) * S.a ξ t)} ≤ e p := fun p => by
    obtain ⟨c, C', hc, hC', h'⟩ := (inverse_tail.{u, u} hd K hξ).1 (cbox 0 p.1) ((2 : ℝ) ^ (-(p.2 : ℝ))) (isBounded_cbox _ _) (by positivity)
    obtain ⟨v, hv, hv0⟩ := (((tail_tendsto hc hC').eventually (gt_mem_nhds (he p))).and (eventually_ge_atTop 0)).exists
    exact ⟨v, fun S t => (h' S t v hv0).trans hv.le⟩
  choose v hv using hv
  refine ⟨J₀, v, fun {Ω _ P} S t => ?_⟩
  let A : ℕ × ℕ → Set Ω := fun p => {ω | escape ξ (S.sharp t ω) (cbox 0 p.1) ((2 : ℝ) ^ (-(p.2 : ℝ))) < ENNReal.ofReal (Real.exp (-v p) * S.a ξ t)}
  let B : ℕ → Set Ω := fun i => {ω | ((2 * (i + J₀) + Λ : ℕ) : ℝ≥0) ≤ t ∧ ¬ ∀ x ∈ cbox (0 : Space d) ((i + J₀ : ℕ) : ℝ), (Set.ncard {j : ℕ | (i + J₀) ≤ j ∧ j ≤ 2 * (i + J₀) ∧ Lc ∣ j ∧
      ¬ LabelCertified ξ (charge K ξ) (S.kap ξ t) (S.kap ξ t) (S.levels ω) (S.dMet ξ t ω) (S.dMet ξ t ω) Λ
        ((⌊t⌋₊ - j : ℕ) : ℕ∞) (centerAt j x) j} : ℝ) ≤ 1 / (4 * Lc) * ((i + J₀ : ℕ) : ℝ)}
  have hsub : (goodEvt S ξ Lc Λ J₀ v t)ᶜ ⊆ (⋃ p, A p) ∪ ⋃ i, B i := fun ω hω => by
    by_contra hn
    rw [mem_union, not_or, mem_iUnion, mem_iUnion, not_exists, not_exists] at hn
    refine hω ⟨fun p => not_lt.1 (hn.1 p), fun J hJ hJt => ?_⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hJ
    by_contra hbad
    exact hn.2 i ⟨hJt, hbad⟩
  have hB : ∀ i, P (B i) ≤ ENNReal.ofReal (C * ((i + J₀ : ℕ) : ℝ) ^ d * (2 : ℝ) ^ (-(1 * ((i + J₀ : ℕ) : ℝ)))) := fun i => by
    by_cases ht : ((2 * (i + J₀) + Λ : ℕ) : ℝ≥0) ≤ t
    · exact (measure_mono fun ω hω => hω.2).trans (h S (i + J₀) (i + J₀) t (by omega) (by omega) ht)
    · have : B i = ∅ := eq_empty_of_forall_notMem fun ω hω => ht hω.1
      rw [this, measure_empty]; exact zero_le
  calc P (goodEvt S ξ Lc Λ J₀ v t)ᶜ ≤ P (⋃ p, A p) + P (⋃ i, B i) := (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ∑' p, e p + ∑' i : ℕ, ENNReal.ofReal (C * ((i + J₀ : ℕ) : ℝ) ^ d * (2 : ℝ) ^ (-(1 * ((i + J₀ : ℕ) : ℝ)))) := by
        refine add_le_add ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun p => hv p S t)) ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hB))
    _ ≤ ε / 2 + ε / 2 := add_le_add hesum.le hJ₀.le
    _ = ε := ENNReal.add_halves ε

theorem le_dMet_of_escape {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {ξ : ℝ} (hξ : 0 < ξ) {t : ℝ≥0} {ω : Ω}
    {V : Set (Space d)} {ϱ v : ℝ} (hϱ : 0 < ϱ) (h : ENNReal.ofReal (Real.exp (-v) * S.a ξ t) ≤ escape ξ (S.sharp t ω) V ϱ) {x y : Space d}
    (hx : x ∈ V) (hy : y ∉ obox x ϱ) : ENNReal.ofReal (Real.exp (-v)) ≤ S.dMet ξ t ω (x, y) := by
  have ha := S.a_pos hξ t
  rw [S.dMet_apply hξ]
  have h1 : ENNReal.ofReal (Real.exp (-v) * S.a ξ t) ≤ weightedDistanceIn ξ (S.sharp t ω) univ x y :=
    h.trans (le_iInf fun Q => escape_le_of_exit hϱ Q.2.1 hx hy)
  calc ENNReal.ofReal (Real.exp (-v)) = ENNReal.ofReal (S.a ξ t)⁻¹ * ENNReal.ofReal (Real.exp (-v) * S.a ξ t) := by
        rw [← ENNReal.ofReal_mul (inv_pos.2 ha).le]; congr 1; field_simp
    _ ≤ _ := mul_le_mul' le_rfl h1

/-- Along outcomes in the good events the metrics `d_{t_n}` are `Good`. -/
theorem good_of_mem (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {Lc Λ J₀ : ℕ} (hLc : 1 ≤ Lc) {v : ℕ × ℕ → ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (S : Setup K P) {t : ℕ → ℝ≥0} (ht : Tendsto t atTop atTop) {ω : ℕ → Ω}
    (h : ∀ n, ω n ∈ goodEvt S ξ Lc Λ J₀ v (t n)) : Good fun n => S.dMet ξ (t n) (ω n) where
  reg n := Apx.dMet_isLocallyRegular S ξ (t n) (ω n)
  esc V hV ϱ hϱ := by
    obtain ⟨R, hR⟩ := hV.isBounded.exists_norm_le
    obtain ⟨N, hN⟩ := exists_nat_ge R
    have hpow : Tendsto (fun i : ℕ => (2 : ℝ) ^ (-(i : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop_two).comp tendsto_natCast_atTop_atTop
    obtain ⟨i, hi⟩ := (hpow.eventually (gt_mem_nhds hϱ)).exists
    refine ⟨ENNReal.ofReal (Real.exp (-v (N, i))), ENNReal.ofReal_pos.2 (Real.exp_pos _), fun n x hx y hy => ?_⟩
    refine le_dMet_of_escape S hξ (V := cbox 0 N) (by positivity) ((h n).1 (N, i)) (fun j => ?_) fun hy' => hy fun j => (hy' j).trans_le hi.le
    have h1 := PiLp.norm_apply_le x j
    rw [Real.norm_eq_abs] at h1
    simpa using h1.trans ((hR x hx).trans hN)
  spl V _ y r ε hr hε := by
    obtain ⟨Kc, hKc, hj⟩ := join_paths hd hξ (charge K ξ) Λ hLc
    have hpow : Tendsto (fun i : ℕ => 9 * (2 : ℝ) ^ (-(i : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop_two).comp tendsto_natCast_atTop_atTop).const_mul (9 : ℝ)
    have hdiv : Tendsto (fun J : ℕ => Kc * (12 * Lc / (J : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (12 * (Lc : ℝ))).const_mul Kc
    obtain ⟨N, hN⟩ := exists_nat_ge ‖y‖
    obtain ⟨J, ⟨h1, h2⟩, h3, h4, h5⟩ := (((hpow.eventually (gt_mem_nhds hr)).and (hdiv.eventually (gt_mem_nhds hε))).and
      ((eventually_ge_atTop J₀).and ((eventually_ge_atTop (2 * Lc)).and (eventually_ge_atTop N)))).exists
    refine ⟨(2 : ℝ) ^ (-(2 * J : ℝ)), by positivity, ?_⟩
    filter_upwards [ht.eventually (eventually_ge_atTop ((2 * J + Λ + 20 : ℕ) : ℝ≥0))] with n hn P P' a b a' b' hP _ hL hP' _ hL' q1 q2 q3 q4
    have hfl : 2 * J + Λ + 20 ≤ ⌊t n⌋₊ := Nat.le_floor hn
    have hy : y ∈ cbox (0 : Space d) J := fun j => by
      have k1 := PiLp.norm_apply_le y j
      rw [Real.norm_eq_abs] at k1
      have : (N : ℝ) ≤ J := by exact_mod_cast h5
      simpa using k1.trans (hN.trans this)
    have hc := (h n).2 J h3 (le_trans (by exact_mod_cast Nat.le_add_right _ 20) hn) y hy
    obtain ⟨s, hs, s', hs', hle⟩ := hj J h4 ⌊t n⌋₊ hfl (S.kap ξ (t n)) (S.levels (ω n)) (S.dMet ξ (t n) (ω n)) (continuous_levels S (ω n))
      (Apx.dMet_isLocallyRegular S ξ (t n) (ω n)) y hc r h1.le P P' a b a' b' hP hL hP' hL' q1 q2 q3 q4
    exact ⟨s, hs, s', hs', hle.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal h2.le) le_rfl)⟩

end NonposCharge.Proofs.S10Loc
