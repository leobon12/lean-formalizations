import NonposCharge.Proofs.S07LowArm
import NonposCharge.Proofs.S06InsLevel
import NonposCharge.Proofs.S05MtaTO
import NonposCharge.Proofs.S08Cf0
import NonposCharge.Proofs.S11ProfRoutes

/-!
# Proposition 7.6 (`prop:lowevent`): the rescaled fields

For one point `z`: the level inequality for `Ĥ_l(v) = H_{m,m+l}(z + 2^{-m}v)` from the depth `k₀` on, and the bound of `Ĥ_l` for `l < k₀`. Only the events `𝓢_k`, `𝓞_k` of Section 5
occur in the proof of the level inequality, so neither mesh points nor the good depth are needed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S07Low

open S05Mta (tl tl_pos tl_add tail_S tail_O osc_tail bigBox mem_bigBox card_bigBox sum_tail)

variable {d : ℕ}

/-- The geometry `𝖪 = C_2`, `Ω = C_3°`, `ϱ = 1/16`. -/
def geo (d : ℕ) : Geometry d where
  core := cbox 0 2
  dom := obox 0 3
  rad := 1 / 16
  isOpen_dom := HigherDimLFPP.DGZ.isOpen_obox 0 3
  isBounded_dom := (isCompact_cbox (0 : Space d) 3).isBounded.subset (HigherDimLFPP.DGZ.obox_subset_cbox 0 3)
  isConnected_dom := (HigherDimLFPP.DGZ.convex_obox (0 : Space d) 3).isConnected ⟨0, fun i => by simp⟩
  core_eq := ⟨{(0, 2)}, by simp, by simp⟩
  isConnected_core := (tn_convex_cbox (0 : Space d) 2).isConnected ⟨0, fun i => by simp⟩
  core_subset := fun x hx i => (hx i).trans_lt (by norm_num)
  rad_pos := by norm_num
  rad_lt_one := by norm_num
  dist_core := fun x hx y hy => by
    by_contra hcon
    push Not at hcon
    refine hy fun i => ?_
    have h1 := hx i; have h2 := hcon i
    simp only [PiLp.zero_apply, sub_zero] at h1 ⊢
    rw [abs_sub_comm] at h2
    linarith [abs_sub_abs_le_abs_sub (y i) (x i)]

theorem cbox_subset_domPlus : cbox (0 : Space d) 4 ⊆ (geo d).domPlus := fun x hx =>
  ⟨(1 / 2 : ℝ) • x, fun i => by
    have := hx i
    simp only [PiLp.zero_apply, sub_zero, PiLp.smul_apply, smul_eq_mul, abs_mul] at this ⊢
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith, fun i => by
    have := hx i
    simp only [PiLp.zero_apply, sub_zero] at this
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [show x i - 1 / 2 * x i = 1 / 2 * x i by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith⟩

variable [NeZero d] {K : NoiseKernel d}

/-- The parameters for the events; `C₀, m₀, 𝔅` play no role. -/
def par (d : ℕ) (P₀ : Polynomial ℝ) : DepthParam d := ⟨geo d, 1, P₀, 0, fun _ => 1⟩

/-- Proposition 5.10 for one level, with the events which its proof uses. -/
theorem level_of_events {ξ : ℝ} (hξ : 0 < ξ) {P₀ : Polynomial ℝ} (hP₀ : IsRoutePoly d P₀) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P}
    {t : ℝ≥0} {k : ℕ} (hkt : (k : ℝ≥0) ≤ t) (hk : 8 ≤ k) {ω : Ω} (hsplit : ∀ x : Space d, S.H 0 t x ω = S.H 0 k x ω + S.H k t x ω)
    (hS : S.eventS ξ (par d P₀) t k ω) (hO : S.eventO ξ (par d P₀) t k ω) {φ : Space d → ℝ} {Q : ℝ → Space d} {q q' : Space d} {x : ℝ → Space d}
    (hQ : HigherDimLFPP.IsPcwC1Path Q q q') (hx : IsSection φ Q (1 / 16) (1 / 8) (7 / 8) x) (hxD : ∀ τ ∈ Icc (1 / 8 : ℝ) (7 / 8), x τ ∈ cbox (0 : Space d) 2) :
    ∫⁻ τ in Icc (1 / 8 : ℝ) (7 / 8), ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) / 100)) * S.a ξ (t - k) * Real.exp (ξ * S.H 0 k (x τ) ω)) ≤
      5 ^ d * weightedLength ξ (S.sharp t ω) Q := by
  have hr : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have hrad : 9 * (2 : ℝ) ^ (-(k : ℝ)) < 1 / 16 := by
    have h1 : (2 : ℝ) ^ (-(k : ℝ)) ≤ (2 : ℝ) ^ (-(8 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (by exact_mod_cast hk))
    have h2 : (2 : ℝ) ^ (-(8 : ℝ)) = 1 / 256 := by rw [Real.rpow_neg two_pos.le]; norm_num
    have h3 := h1.trans_eq h2
    linarith
  rw [weightedLength_eq_lenDensity]
  refine section_lintegral_le hx hQ.continuousOn hr
    (aemeasurable_lenDensity ξ (S.sharp t ω).continuous hQ.continuousOn) fun τ hτ n hn => ?_
  refine arm_lower_bound hξ (D := par d P₀) hP₀ hkt hsplit hS hO hQ (hx.mem τ hτ) ((geo d).core_subset (hxD τ hτ)) hn ?_
  obtain ⟨y, hy, hφy⟩ := hx.subset (show τ + 1 / 16 ∈ Icc (1 / 8 - 1 / 16 : ℝ) (7 / 8 + 1 / 16) from
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
  refine ⟨y, hy, ?_⟩
  by_contra hcon
  push Not at hcon
  have h := hx.lipschitz y (x τ) _ fun i => (hcon i).le
  rw [hφy, hx.eq τ hτ, add_sub_cancel_left, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)] at h
  linarith

/-- One noise for all rescaled fields at `z`. -/
theorem exists_hat_setup (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (m : ℕ) (p : Zd d) :
    ∃ S' : Setup K P, ∀ᵐ ω ∂P, ∀ (l : ℕ) (v : Space d), hatH S m p l ω v = S'.H 0 l v ω := by
  set z := latPt ((2 : ℝ) ^ (-(m : ℝ)) / 8) p with hz
  obtain ⟨S', hS'⟩ := Setup.exists_setup (noise_scaling hd S m z (LinearIsometryEquiv.refl ℝ (Space d))).1 K
  refine ⟨S', ae_all_iff.2 fun l => ?_⟩
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · refine Eventually.of_forall fun ω v => ?_
    simp only [hatH, add_zero, Nat.cast_zero, S.band_self, S'.band_self]
  · have hl' : (0 : ℝ) < l := by exact_mod_cast hl
    have hlt : (m : ℝ) < (m + l : ℕ) := by push_cast; linarith
    have h1 := isBandVersion_sim S (m : ℝ) z (LinearIsometryEquiv.refl ℝ (Space d)) hlt
    have h2 := S'.band 0 l hl'
    rw [sub_self, show ((m + l : ℕ) : ℝ) - m = l by push_cast; ring] at h1
    rw [hS'] at h2
    exact h1.ae_eq_forall h2

/-- The tail of the failure of the level inequality at some level `k ≥ k₀`. -/
theorem tail_level (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) {P₀ : Polynomial ℝ} : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (N k₀ : ℕ),
      P {ω | ¬ ∀ k, k₀ ≤ k → k ≤ N → S.eventS ξ (par d P₀) N k ω ∧ S.eventO ξ (par d P₀) N k ω} ≤ ENNReal.ofReal (C * tl c k₀) := by
  obtain ⟨c₂, D₂, hc₂, hD₂, h₂⟩ := tail_S hd K hξ (geo d)
  obtain ⟨c₃, D₃, hc₃, hD₃, h₃⟩ := tail_O K hξ (geo d) P₀
  have hc := lt_min hc₂ hc₃
  obtain ⟨E, hE, hsum⟩ := sum_tail hc
  refine ⟨min c₂ c₃ / 2, (D₂ + D₃) * E, half_pos hc, by positivity, fun {Ω _ P} S N k₀ => ?_⟩
  have hlev : ∀ k ≤ N, P {ω | ¬ (S.eventS ξ (par d P₀) N k ω ∧ S.eventO ξ (par d P₀) N k ω)} ≤ ENNReal.ofReal ((D₂ + D₃) * tl (min c₂ c₃) k) := fun k hk => by
    have hk' : (k : ℝ≥0) ≤ N := by exact_mod_cast hk
    refine tl_add hD₂ hD₃ k ((measure_mono fun ω hω => ?_).trans (measure_union_le _ _)) (h₂ 1 P₀ 0 (fun _ => 1) S N k hk') (h₃ 1 0 (fun _ => 1) S N k hk')
    exact not_and_or.1 hω
  have hsub : {ω | ¬ ∀ k, k₀ ≤ k → k ≤ N → S.eventS ξ (par d P₀) N k ω ∧ S.eventO ξ (par d P₀) N k ω} ⊆
      ⋃ k ∈ Finset.Icc k₀ N, {ω | ¬ (S.eventS ξ (par d P₀) N k ω ∧ S.eventO ξ (par d P₀) N k ω)} := fun ω hω => by
    rw [mem_ofPred_eq] at hω
    push Not at hω
    obtain ⟨k, hk, hkt, h⟩ := hω
    exact mem_iUnion₂.2 ⟨k, Finset.mem_Icc.2 ⟨hk, hkt⟩, fun h' => h h'.1 h'.2⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun k hk => hlev k (Finset.mem_Icc.1 hk).2).trans ?_))
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => (mul_pos (by positivity) (tl_pos _ _)).le, ← Finset.mul_sum, mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hsum k₀ N) (by positivity))

/-- The Gaussian tail of `sup_{C_2} |H_l|`, `l < δ m`. -/
theorem tail_small (K : NoiseKernel d) : ∃ θ : ℝ, 0 < θ ∧ ∀ ε₁ ∈ Ioc (0 : ℝ) 1, ∀ δ ∈ Ioc (0 : ℝ) (θ * ε₁ ^ 2), ∃ m₁ : ℕ,
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (m : ℕ), m₁ ≤ m → ∀ l : ℕ, (l : ℝ) < δ * m →
      P {ω | ¬ ∀ v ∈ cbox (0 : Space d) 2, |S.H 0 l v ω| ≤ ε₁ * m} ≤ ENNReal.ofReal (2 * Real.exp (-((d + 2) * m))) := by
  obtain ⟨C₁, hC₁, h⟩ := exists_sup_cbox_gaussian_tail (d := d) K.2 (zero_le_two (α := ℝ))
  set T : ℝ := Real.sqrt (2 * d) + C₁ + 1 with hT
  have hT0 : 0 < T := by positivity
  refine ⟨min (1 / (8 * (d + 2))) (1 / (4 * T)), lt_min (by positivity) (by positivity), fun ε₁ hε δ hδ => ?_⟩
  have hε2 : ε₁ ^ 2 ≤ ε₁ := by nlinarith [hε.1, hε.2]
  have hδ1 : δ * (8 * (d + 2)) ≤ ε₁ ^ 2 := by
    have h1 : δ ≤ 1 / (8 * (d + 2)) * ε₁ ^ 2 := hδ.2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h1
    exact h1
  have hδ2 : δ * (4 * T) ≤ ε₁ := by
    have h1 : δ ≤ 1 / (4 * T) * ε₁ ^ 2 := hδ.2.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h1
    exact h1.trans hε2
  refine ⟨⌈8 * C₁ / ε₁⌉₊ + 1, fun {Ω _ P} S m hm l hl => ?_⟩
  have := S.isProbabilityMeasure
  have hm1 : 8 * C₁ / ε₁ ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hm)
  rw [div_le_iff₀ hε.1] at hm1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (Nat.succ_pos _).trans_le hm
  have hεm : 0 < ε₁ * m := mul_pos hε.1 hm0
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · have hempty : {ω | ¬ ∀ v ∈ cbox (0 : Space d) 2, |S.H 0 (0 : ℕ) v ω| ≤ ε₁ * m} = ∅ := eq_empty_of_forall_notMem fun ω hω => hω fun x _ => by
      rw [Nat.cast_zero, S.band_self, abs_zero]; exact hεm.le
    rw [hempty, measure_empty]
    exact zero_le
  have hl0' : (0 : ℝ) < l := by exact_mod_cast hl0
  have hlog : Real.log (1 / (2 : ℝ) ^ (-(l : ℝ))) = l * Real.log 2 := by
    rw [one_div, Real.log_inv, Real.log_rpow two_pos]; ring
  have hB := S.band_le (s := 0) (t := l) hl0'.le
  rw [neg_zero, Real.rpow_zero] at hB
  have hl2 := Real.log_pos one_lt_two
  have hl1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hu : 0 ≤ ε₁ * m / 2 := by positivity
  have hmain := h S.whiteNoise (scale_pos (-(l : ℝ))) (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)) hB 0 hu
  rw [hlog] at hmain
  set v : ℝ := l * Real.log 2 with hv
  have hv0 : 0 < v := by positivity
  have hv1 : v ≤ δ * m := (mul_le_of_le_one_right hl0'.le hl1).trans hl.le
  refine (measure_mono fun ω hω => ?_).trans (hmain.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two)))
  · rw [mem_ofPred_eq] at hω
    push Not at hω
    obtain ⟨x, hx, hlt⟩ := hω
    refine ⟨x, by rwa [mul_one], lt_of_le_of_lt ?_ hlt⟩
    have a1 : √v ≤ 1 + v := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have a2 : C₁ * √v ≤ C₁ * (1 + v) := mul_le_mul_of_nonneg_left a1 hC₁
    have a3 : T * v ≤ T * (δ * m) := mul_le_mul_of_nonneg_left hv1 hT0.le
    have a4 : δ * (4 * T) * m ≤ ε₁ * m := mul_le_mul_of_nonneg_right hδ2 hm0.le
    have a5 : (Real.sqrt (2 * d) + C₁) * v ≤ T * v := mul_le_mul_of_nonneg_right (by rw [hT]; linarith) hv0.le
    nlinarith
  · rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    have a1 : ((d : ℝ) + 2) * m * (2 * v) ≤ ((d : ℝ) + 2) * m * (2 * (δ * m)) := by gcongr
    have a2 : δ * (8 * (d + 2)) * (m : ℝ) ^ 2 ≤ ε₁ ^ 2 * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hδ1 (sq_nonneg _)
    nlinarith

/-- One point `z`: the failure of the properties `small`, `level` of `IsGood`. -/
theorem tail_point (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) : ∃ θ c C : ℝ, 0 < θ ∧ 0 < c ∧ 0 < C ∧
    ∀ ε₁ ∈ Ioc (0 : ℝ) 1, ∀ δ ∈ Ioc (0 : ℝ) (θ * ε₁ ^ 2), ∃ m₁ : ℕ, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (m N : ℕ), m₁ ≤ m →
      ∀ p : Zd d, P {ω | ¬ ((∀ l < ⌈δ * m⌉₊, l ≤ N → ∀ v ∈ cbox (0 : Space d) 2, |hatH S m p l ω v| ≤ ε₁ * m) ∧
        ∀ (φ : Space d → ℝ) (Q : ℝ → Space d) (q q' : Space d) (x : ℝ → Space d), HigherDimLFPP.IsPcwC1Path Q q q' →
          IsSection φ Q (1 / 16) (1 / 8) (7 / 8) x → (∀ τ ∈ Icc (1 / 8 : ℝ) (7 / 8), x τ ∈ cbox (0 : Space d) 2) → ∀ k, ⌈δ * m⌉₊ ≤ k → k ≤ N →
            ∫⁻ τ in Icc (1 / 8 : ℝ) (7 / 8), ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) / 100)) * S.a ξ ((N - k : ℕ) : ℝ≥0) * Real.exp (ξ * hatH S m p k ω (x τ))) ≤
              5 ^ d * weightedLength ξ (hatH S m p N ω) Q)} ≤
        ENNReal.ofReal (⌈δ * m⌉₊ * (2 * Real.exp (-((d + 2) * m))) + C * tl c ⌈δ * m⌉₊) := by
  obtain ⟨P₀, hP₀⟩ := good_routes hd
  obtain ⟨c, C, hc, hC, hlev⟩ := tail_level hd K hξ (P₀ := P₀)
  obtain ⟨θ, hθ, hsm⟩ := tail_small K
  refine ⟨θ, c, C, hθ, hc, hC, fun ε₁ hε δ hδ => ?_⟩
  obtain ⟨m₁, hm₁⟩ := hsm ε₁ hε δ hδ
  refine ⟨max m₁ ⌈8 / δ⌉₊, fun {Ω _ P} S m N hm p => ?_⟩
  have hm8 : 8 ≤ ⌈δ * m⌉₊ := by
    have h1 : 8 / δ ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hm)
    rw [div_le_iff₀ hδ.1] at h1
    exact_mod_cast (show (8 : ℝ) ≤ δ * m by linarith).trans (Nat.le_ceil _)
  set k₀ := ⌈δ * m⌉₊ with hk₀
  obtain ⟨S', hS'⟩ := exists_hat_setup hd S m p
  have hsub : ∀ᵐ ω ∂P, ω ∈ {ω | ¬ ((∀ l < k₀, l ≤ N → ∀ v ∈ cbox (0 : Space d) 2, |hatH S m p l ω v| ≤ ε₁ * m) ∧
        ∀ (φ : Space d → ℝ) (Q : ℝ → Space d) (q q' : Space d) (x : ℝ → Space d), HigherDimLFPP.IsPcwC1Path Q q q' →
          IsSection φ Q (1 / 16) (1 / 8) (7 / 8) x → (∀ τ ∈ Icc (1 / 8 : ℝ) (7 / 8), x τ ∈ cbox (0 : Space d) 2) → ∀ k, k₀ ≤ k → k ≤ N →
            ∫⁻ τ in Icc (1 / 8 : ℝ) (7 / 8), ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) / 100)) * S.a ξ ((N - k : ℕ) : ℝ≥0) * Real.exp (ξ * hatH S m p k ω (x τ))) ≤
              5 ^ d * weightedLength ξ (hatH S m p N ω) Q)} →
      ω ∈ (⋃ l ∈ Finset.range k₀, {ω | ¬ ∀ v ∈ cbox (0 : Space d) 2, |S'.H 0 l v ω| ≤ ε₁ * m}) ∪
        {ω | ¬ ∀ k, k₀ ≤ k → k ≤ N → S'.eventS ξ (par d P₀) N k ω ∧ S'.eventO ξ (par d P₀) N k ω} := by
    filter_upwards [hS', ae_band_split hd S' N] with ω hω hsplit hbad
    by_contra hno
    rw [mem_union, not_or, mem_iUnion₂] at hno
    obtain ⟨h1, h2⟩ := hno
    push Not at h1
    rw [mem_ofPred_eq, not_not] at h2
    refine hbad ⟨fun l hl hlN v hv => ?_, fun φ Q q q' x hQ hx hxD k hk hkN => ?_⟩
    · have h3 := h1 l (Finset.mem_range.2 hl)
      rw [hω]
      by_contra hcon
      exact h3 ⟨v, hv, not_le.1 hcon⟩
    · have hkN' : (k : ℝ≥0) ≤ N := by exact_mod_cast hkN
      obtain ⟨hS, hO⟩ := h2 k hk hkN
      have h3 := level_of_events hξ hP₀ hkN' (hm8.trans hk) (hsplit k hkN') hS hO hQ hx hxD
      have h4 : (N : ℝ≥0) - k = ((N - k : ℕ) : ℝ≥0) := by rw [Nat.cast_tsub]
      rw [h4, S'.a_eq S] at h3
      have h5 : hatH S m p N ω = S'.sharp N ω := by funext v; rw [hω]; rfl
      rw [h5]
      simp_rw [hω]
      exact h3
  refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ?_)
  rw [ENNReal.ofReal_add (by positivity) (mul_pos hC (tl_pos _ _)).le]
  refine add_le_add ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun l hl =>
    hm₁ S' m ((le_max_left _ _).trans hm) l (Nat.lt_ceil.1 (Finset.mem_range.1 hl))).trans ?_)) (hlev S' N k₀)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

end NonposCharge.Proofs.S07Low
