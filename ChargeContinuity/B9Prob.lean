import ChargeContinuity.B9Base
import ChargeContinuity.A2Main

/-!
# `StB9`, part 5: the base case, the field `X` at the place `(0,1)`, units `1`

`base_X`: `StB2`(a) for `T` and `T'`, `StB5` for `T'`, the slope of `H_k` (`StA2`(d)), all at the levels `k ≥ M₀` with the fixed accuracy `ε = 1/8`, and `base`. `c_I = 1/(8(2√(2d) + 1))` depends on `d` only.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist)
open StrongConfluence.Tkt (Reg)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.B9

/-! ### Numbers -/

theorem summable_fail {c C ε : ℝ} (hc : 0 < c) (hC : 0 < C) (hε : 0 < ε) : Summable fun k : ℕ => C * Real.exp (C * k - c * ε ^ 2 * k ^ 2 / Real.log (k + 2)) := by
  have ha : 0 < c * ε ^ 2 / (C + 1) := by positivity
  have hs : Summable fun k : ℕ => C * Real.exp (-1) ^ k := (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by norm_num))).mul_left C
  have hlim : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine hs.of_norm_bounded_eventually_nat ?_
  filter_upwards [hlim.eventually (Real.isLittleO_log_id_atTop.def (half_pos ha)), eventually_ge_atTop 2] with k hk hk2
  have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hl : 0 < Real.log ((k : ℝ) + 2) := Real.log_pos (by linarith)
  rw [id, Real.norm_of_nonneg hl.le, Real.norm_of_nonneg (by linarith)] at hk
  have h1 : Real.log ((k : ℝ) + 2) ≤ c * ε ^ 2 / (C + 1) * k := hk.trans (by nlinarith)
  have h2 : (C + 1) * k ≤ c * ε ^ 2 * k ^ 2 / Real.log (k + 2) := by
    rw [le_div_iff₀ hl]
    calc (C + 1) * k * Real.log (k + 2) ≤ (C + 1) * k * (c * ε ^ 2 / (C + 1) * k) := by gcongr
      _ = c * ε ^ 2 * k ^ 2 := by field_simp
  rw [Real.norm_of_nonneg (by positivity), ← Real.exp_nat_mul]
  gcongr; linarith

theorem summable_slope {c C : ℝ} (hc : 0 < c) : Summable fun k : ℕ => C * Real.exp (-c * k) := by
  refine ((summable_geometric_of_lt_one (Real.exp_pos (-c)).le (Real.exp_lt_one_iff.2 (by linarith))).mul_left C).congr fun k => ?_
  rw [← Real.exp_nat_mul, mul_comm (k : ℝ)]

theorem tendsto_msh : Tendsto msh atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem tendsto_poly_msh (L : ℝ) : Tendsto (fun k : ℕ => L * (k + 1) ^ 2 * msh k) atTop (𝓝 0) := by
  have h := ((tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (r := (2 : ℝ)⁻¹) (by rw [abs_of_pos] <;> norm_num)).comp (tendsto_add_atTop_nat 1)).const_mul (2 * L)
  rw [mul_zero] at h
  refine h.congr fun k => ?_
  simp only [Function.comp_apply, msh, pow_succ]; push_cast; ring

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

theorem uk_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (χ : ℝ → ℝ) (k : ℕ) (t : ℝ) (x : Space d) (ω : Ω) : uk S χ k t x ω = Real.exp (-(k * Real.log 2 * χ t) + t * S.H 0 k x ω) := by
  rw [uk, Real.rpow_def_of_pos (msh_pos k), msh, Real.log_pow, Real.log_inv, ← Real.exp_add]; congr 1; ring

/-- the number `c_I` -/
def cI (d : ℕ) : ℝ := 1 / (8 * (2 * √(2 * d) + 1))
theorem cI_pos (d : ℕ) : 0 < cI d := by unfold cI; positivity

theorem uk_ratio {χt χt' t t' H k s : ℝ} (hk : 0 ≤ k) (hs : 0 ≤ s) (hχ : |χt - χt'| ≤ s * |t - t'|) (hH : |H| ≤ (s + 1) * (k * Real.log 2)) (hc : |t - t'| ≤ 1 / (8 * (2 * s + 1))) :
    -(k * Real.log 2 * χt') + t' * H ≤ 1 / 8 * k + (-(k * Real.log 2 * χt) + t * H) := by
  have hl0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hkl : 0 ≤ k * Real.log 2 := by positivity
  have h1 : k * Real.log 2 * (χt - χt') ≤ k * Real.log 2 * (s * |t - t'|) := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hχ) hkl
  have h2 : (t' - t) * H ≤ |t - t'| * ((s + 1) * (k * Real.log 2)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_sub_comm t' t]
    exact mul_le_mul_of_nonneg_left hH (abs_nonneg _)
  have h3 : |t - t'| * (2 * s + 1) ≤ 1 / 8 := by
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans (le_of_eq ?_)
    field_simp
  have h4 : |t - t'| * (2 * s + 1) * (k * Real.log 2) ≤ 1 / 8 * k := by
    refine (mul_le_mul_of_nonneg_right h3 hkl).trans ?_
    nlinarith
  nlinarith

theorem uk_bound {χt t H k s b Λ : ℝ} (hk : 0 ≤ k) (hχ : |χt| ≤ Λ) (ht : 0 < t) (htb : t ≤ b) (hH : |H| ≤ (s + 1) * (k * Real.log 2)) :
    |-(k * Real.log 2 * χt) + t * H| ≤ k * Real.log 2 * (|Λ| + |b| * (s + 1)) := by
  have hkl : 0 ≤ k * Real.log 2 := by have := Real.log_pos one_lt_two; positivity
  have h1 : |k * Real.log 2 * χt| ≤ k * Real.log 2 * |Λ| := by rw [abs_mul, abs_of_nonneg hkl]; exact mul_le_mul_of_nonneg_left (hχ.trans (le_abs_self _)) hkl
  have h2 : |t * H| ≤ |b| * ((s + 1) * (k * Real.log 2)) := by
    rw [abs_mul, abs_of_pos ht]
    exact mul_le_mul (htb.trans (le_abs_self _)) hH (abs_nonneg _) (abs_nonneg _)
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  nlinarith

/-! ### The base case -/

theorem base_X (hB2 : StB2 d K) (hB5 : StB5 d K) (hd : 2 ≤ d) : ∃ pm : ℝ, 0 < pm ∧ ∀ (b Λ : ℝ) (σ : Sh) (a₁ b₁ b₂ a₂ ζ q θ : ℝ), 0 < b₁ → a₁ < b₁ → b₁ < b₂ → b₂ < a₂ → 0 < ζ → 0 < q → 0 < θ → θ ≤ 1 → ∃ B b₀ : ℝ, 0 < B ∧ 0 < b₀ ∧
    ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (β : ℝ) (T T' : Set ℝ) (R' : ℝ), IsPar K χ D b Λ T → IsPar K χ D b Λ T' → (∀ t ∈ T ∪ T', ∀ t' ∈ T', |χ t - χ t'| ≤ √(2 * d) * |t - t'|) → 0 ≤ β → β < √(2 * d) → 1 ≤ R' →
      Low K D T θ pm → Low K D T' θ pm → Up K χ D β T' R' pm → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P),
        Off P q fun ω => Good (fun t => (D t (S.Hfine ω)).toExtMetric) T T' (cI d) ζ B b₀ R' σ b₁ b₂ (cband σ 0 1 a₁ a₂) := by
  obtain ⟨pm₂, hpm₂, H2⟩ := hB2 hd
  obtain ⟨pm₅, hpm₅, H5⟩ := hB5 hd
  refine ⟨min pm₂ pm₅, lt_min hpm₂ hpm₅, fun b Λ σ a₁ b₁ b₂ a₂ ζ q θ hb₁ hab₁ hb hab₂ hζ hq hθ hθ1 => ?_⟩
  set F₀ : Set (Space d) := cband σ 0 1 b₁ b₂ with hF₀
  have hcomp : IsCompact F₀ := isCompact_cband σ hb₁ hb.le
  obtain ⟨R₀, hR₀, hFR⟩ : ∃ R₀ : ℝ, 0 ≤ R₀ ∧ F₀ ⊆ Metric.closedBall (0 : Space d) R₀ := by
    obtain ⟨r, hr⟩ := hcomp.isBounded.subset_closedBall (0 : Space d)
    exact ⟨max r 0, le_max_right _ _, hr.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩
  set A : ℝ := 8 * (d + 1) with hAd
  have hA : 1 ≤ A := by rw [hAd]; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  obtain ⟨c₂, C₂, Φ₂, hc₂, hC₂, -, h2⟩ := (H2 b Λ).1 F₀ hcomp.isBounded
  obtain ⟨Λ', c₅, C₅, Φ₅, hΛ', hc₅, hC₅, -, h5⟩ := H5 b Λ R₀ A hR₀ le_rfl
  obtain ⟨c₃, C₃, hc₃, hC₃, h3⟩ := A2.H_slope_tail K hcomp.isBounded one_pos
  have hη₀ : 0 < ζ * θ * (b₂ - b₁) / 2 := by have := sub_pos.2 hb; positivity
  obtain ⟨M₁, hM₁⟩ := B8.exists_tail_le (ε := 1 / 8) (lam := 1 / 8 + 1 / 8) (by linarith [Real.log_two_gt_d9]) hη₀
  set ρ : ℝ := min (b₁ - a₁) (a₂ - b₂)
  have hρ0 : 0 < ρ := lt_min (by linarith) (by linarith)
  let p₂ : ℕ → ℝ := fun k => C₂ * Real.exp (C₂ * k - c₂ * (1 / 8) ^ 2 * k ^ 2 / Real.log (k + 2))
  let p₅ : ℕ → ℝ := fun k => C₅ * Real.exp (C₅ * k - c₅ * (1 / 8) ^ 2 * k ^ 2 / Real.log (k + 2))
  let p₃ : ℕ → ℝ := fun k => C₃ * Real.exp (-c₃ * k)
  let p : ℕ → ℝ := fun k => p₂ k + (p₂ k + (p₅ k + p₃ k))
  have hp₂ : ∀ k, 0 ≤ p₂ k := fun k => by positivity
  have hp₅ : ∀ k, 0 ≤ p₅ k := fun k => by positivity
  have hp₃ : ∀ k, 0 ≤ p₃ k := fun k => by positivity
  have hp0 : ∀ k, 0 ≤ p k := fun k => add_nonneg (hp₂ k) (add_nonneg (hp₂ k) (add_nonneg (hp₅ k) (hp₃ k)))
  have hs₂ : Summable p₂ := summable_fail hc₂ hC₂ (by norm_num)
  have hsum : Summable p := hs₂.add (hs₂.add ((summable_fail hc₅ hC₅ (by norm_num)).add (summable_slope hc₃)))
  have e1 : ∀ᶠ M : ℕ in atTop, 2 * msh M ≤ b₂ - b₁ := by
    filter_upwards [tendsto_msh.eventually_lt_const (show (0 : ℝ) < (b₂ - b₁) / 2 by linarith)] with M h; linarith
  have e2 : ∀ᶠ M : ℕ in atTop, ∀ k, M ≤ k → Λ' * (k + 1) ^ 2 * msh k ≤ ρ := eventually_forall_ge_atTop.2 (((tendsto_poly_msh Λ').eventually_lt_const hρ0).mono fun _ h => h.le)
  have e3 : ∀ᶠ M : ℕ in atTop, A * (M + 1) ^ 2 * msh M ≤ ρ := ((tendsto_poly_msh A).eventually_lt_const hρ0).mono fun _ h => h.le
  have e4 : ∀ᶠ M : ℕ in atTop, ∑' k, p (k + M) ≤ q := ((tendsto_sum_nat_add p).eventually_lt_const hq).mono fun _ h => h.le
  have e5 : ∀ᶠ M : ℕ in atTop, Φ₂ (1 / (1 / 8)) ≤ M := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have e6 : ∀ᶠ M : ℕ in atTop, Φ₅ (1 / (1 / 8)) ≤ M := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  obtain ⟨M₀, g1, g2, g3, g4, g5, g6, g7⟩ := (e1.and (e2.and (e3.and (e4.and (e5.and (e6.and (eventually_ge_atTop M₁))))))).exists
  obtain ⟨N, hN⟩ := exists_rch hcomp (isPreconnected_cband hd σ hb₁) (msh_pos M₀)
  set Υ : ℝ := M₀ * Real.log 2 * (|Λ| + |b| * (√(2 * d) + 1)) with hΥ
  refine ⟨(N + 1) * Real.exp (1 / 8 * M₀ + Υ), θ * Real.exp (-(1 / 8) * M₀ - Υ), by positivity, by positivity, fun χ D β T T' R' hT hT' hχ hβ0 hβ1 hR' hL hL' hU Ω _ P S => ?_⟩
  have : IsProbabilityMeasure P := S.whiteNoise.isProbabilityMeasure
  obtain ⟨Rep, -, hRep⟩ := h5 χ D β T' R' hT' hβ0 hβ1 hR' (hU.mono Subset.rfl le_rfl (min_le_right _ _)) S
  have hev : ∀ k : ℕ, Off P (p (k + M₀)) fun ω =>
      (∀ t ∈ T, ∀ x ∈ F₀, ∀ (Q : ℝ → Space d) (v v' : ℝ), IsPath (D t (S.Hfine ω)).toExtMetric Q v v' → Q v = x → msh (k + M₀) ≤ ‖Q v' - x‖ →
        ENNReal.ofReal (θ * Real.exp (-(1 / 8) * ((k + M₀ : ℕ) : ℝ)) * uk S χ (k + M₀) t x ω) ≤ (D t (S.Hfine ω)).toExtMetric.len Q v v') ∧
      (∀ t ∈ T', ∀ x ∈ F₀, ∀ (Q : ℝ → Space d) (v v' : ℝ), IsPath (D t (S.Hfine ω)).toExtMetric Q v v' → Q v = x → msh (k + M₀) ≤ ‖Q v' - x‖ →
        ENNReal.ofReal (θ * Real.exp (-(1 / 8) * ((k + M₀ : ℕ) : ℝ)) * uk S χ (k + M₀) t x ω) ≤ (D t (S.Hfine ω)).toExtMetric.len Q v v') ∧
      (∀ x ∈ Metric.closedBall (0 : Space d) R₀, Linked (fun t => (D t (S.Hfine ω)).toExtMetric) T' (Rep ω) A Λ' (fun t => R' * Real.exp (1 / 8 * ((k + M₀ : ℕ) : ℝ)) * uk S χ (k + M₀) t x ω) (k + M₀) x) ∧
      ∀ x ∈ F₀, |S.H 0 (k + M₀ : ℕ) x ω| ≤ (√(2 * d) + 1) * ((k + M₀ : ℕ) * Real.log 2) := fun k => by
    have hk : (M₀ : ℝ) ≤ (k + M₀ : ℕ) := by exact_mod_cast Nat.le_add_left _ _
    have q1 := h2 χ D T θ hT hθ hθ1 (hL.mono Subset.rfl le_rfl (min_le_left _ _)) S S.Hfine (Or.inl rfl) (1 / 8) (k + M₀) (by norm_num) (by norm_num) (g5.trans hk)
    have q2 := h2 χ D T' θ hT' hθ hθ1 (hL'.mono Subset.rfl le_rfl (min_le_left _ _)) S S.Hfine (Or.inl rfl) (1 / 8) (k + M₀) (by norm_num) (by norm_num) (g5.trans hk)
    have q3 := hRep S.Hfine (Or.inl rfl) (1 / 8) (k + M₀) (by norm_num) (by norm_num) (g6.trans hk)
    have q4 : Off P (p₃ (k + M₀)) fun ω => ∀ x ∈ F₀, |S.H 0 (k + M₀ : ℕ) x ω| ≤ (√(2 * d) + 1) * ((k + M₀ : ℕ) * Real.log 2) := by
      refine (measure_mono fun ω hω => ?_).trans (h3 S (k + M₀))
      simp only [mem_ofPred_eq, not_forall, not_le] at hω
      obtain ⟨x, hx, h⟩ := hω
      exact ⟨x, hx, h⟩
    exact q1.and (q2.and (q3.and q4 (hp₅ _) (hp₃ _)) (hp₂ _) (add_nonneg (hp₅ _) (hp₃ _))) (hp₂ _) (add_nonneg (hp₂ _) (add_nonneg (hp₅ _) (hp₃ _)))
  have hall := (Off.all hev (fun k => hp0 _) ((summable_nat_add_iff M₀).2 hsum)).le g4
  have hadm : AllChargeCovariance.IsAdmissible S.Hfine P := by
    have h := A2.isAdmissible_Xk S 0
    rwa [show A2.Xk S 0 = S.Hfine from funext (A2.Xk_zero S)] at h
  have hreg : ∀ᵐ ω ∂P, ∀ t ∈ T ∪ T', Reg (D t (S.Hfine ω)).toExtMetric :=
    (ae_ball_iff (hT.countable.union hT'.countable)).2 fun t ht => A7.ae_reg (hT.fam t (ht.elim (hT.pos t) (hT'.pos t))) P _ hadm
  refine hall.of_ae ?_
  filter_upwards [hreg] with ω hE hω
  have hω' : ∀ k, M₀ ≤ k → _ := fun k hk => by have h := hω (k - M₀); rw [Nat.sub_add_cancel hk] at h; exact h
  have hpos : ∀ t ∈ T ∪ T', 0 < t ∧ t ≤ b ∧ |χ t| ≤ Λ := fun t ht => ht.elim (fun h => ⟨hT.pos t h, hT.le t h, hT.chi t h⟩) fun h => ⟨hT'.pos t h, hT'.le t h, hT'.chi t h⟩
  have hs0 : 0 ≤ √(2 * (d : ℝ)) := Real.sqrt_nonneg _
  have hfin := base (E := fun t => (D t (S.Hfine ω)).toExtMetric) (T := T) (T' := T') (u := fun k t x => uk S χ k t x ω) (Rep := Rep ω) (σ := σ) (a₁ := a₁) (b₁ := b₁) (b₂ := b₂) (a₂ := a₂) (cI := cI d)
    (ε := 1 / 8) (δ := 1 / 8) (θ := θ) (R' := R') (ζ := ζ) (A := A) (Λ' := Λ') (ρ := ρ) (Υ := Υ) (η₀ := ζ * θ * (b₂ - b₁) / 2) (M₀ := M₀) (N := N) hE (fun k t x => uk_pos S χ k t x ω) hθ (by linarith) hb g1
    (fun t ht k hk x hx Q v v' h1 h2 h3 => ht.elim (fun h => (hω' k hk).1 t h x hx Q v v' h1 h2 h3) fun h => (hω' k hk).2.1 t h x hx Q v v' h1 h2 h3)
    (fun k hk x hx => (hω' k hk).2.2.1 x (hFR hx))
    (fun t ht t' ht' hc k hk x hx => by
      rw [uk_eq, uk_eq, ← Real.exp_add]
      exact Real.exp_le_exp.2 (uk_ratio (Nat.cast_nonneg k) hs0 (hχ t ht t' ht') ((hω' k hk).2.2.2 x hx) hc))
    (fun t ht x hx => by
      obtain ⟨i1, i2, i3⟩ := hpos t ht
      have h := abs_le.1 (uk_bound (Nat.cast_nonneg M₀) i3 i1 i2 ((hω' M₀ le_rfl).2.2.2 x hx))
      rw [uk_eq]
      exact ⟨Real.exp_le_exp.2 h.1, Real.exp_le_exp.2 h.2⟩)
    (tendsto_poly_msh Λ') hρ0.le g2 g3 hA (min_le_left _ _) (min_le_right _ _) (hM₁ M₀ g7) (by linarith) (cI_pos d).le hN
  exact hfin.weaken le_rfl (by gcongr; linarith) le_rfl

end ChargeContinuity.B9
