import ConformalDimension.Radial.PB12Points

/-!
# The rooted product estimate at one scale ratio `α = e^{−K}` (packet PB-12, part 8; blueprint B §B11 "Assembly")

`core_bound`: given, for a metric family `Dm` and marks `L`,
* the envelope geometry `P₀`-a.s. for every `f` with `|f| ≤ 1` (the output of `EnvelopeGeometryStatement.pert` at
  `c = 1`), properness of `Dm ω f`;
* the thin-band bound at `α = e^{−K}` (`ThinBandStatement` with `(b₁, b₂, C₀) = (3b/16, 1/4, 32b)`, `L_f = 1`, `δ/3`,
  `B = q + 1`), the envelope count bound at spacing `K/ξ`, threshold `e^{εK}` (`EnvelopeCountStatement` with `ε ξ`, `δ/3`,
  `B = (q + 1)ξ`), and the decay estimate B3.5 with constant `C_*`;
* the parameter conditions `εK > ξ`, `ℓ ≥ 1`, `2^p η^p + 2^p c₁^p C_* e^{−λ'ℓ} ≤ C₆ e^{−θK}` (`c₁ = 128 e^{2c_E}`),
  `2C₆ ≤ e^{(θ(1−δ) − q)K}`;

`E_*[(∏_{j=1}^n v_j^{(b)}(Dm ω f, 0; R₀))^p] ≤ (C_TB + 2C_E + 1) α^{qn}` for all `n ≥ 1`, `R₀ > 0`, `|f| ≤ 1`.

Proof (blueprint B §B11): pointwise, outside the null set where the geometry fails and the event `Cnt` of `≥ δn` bad
indices, at least `m = ⌈(1−δ)n⌉` indices are good and the product is `≤ Σ_{|G| = m} ∏_{j ∈ G} g_j`
(`ofReal_prod_vWeight_rpow_le`); on the rest it is `≤ 1`. `Cnt` splits into three counts `≥ δn/3`
(`three_counts`): thin bands (`card_not_fStarB`), envelopes at `u⁻` and at `u⁺` (reflection `card_filter_reflect`).
The sum term is bounded by `lintegral_sum_prod_le`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ConformalDimension.Radial.PB12

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open ConformalDimension.Hull ConformalDimension.Graph

variable {d : ℕ} [NeZero d]

/-- The final exponent arithmetic: `2^n Y^m ≤ e^{−qKn}` from `0 ≤ Y ≤ C₆ e^{−θK}`, `C₆ ≥ 1`, `(1−δ)n ≤ m ≤ n`,
`2C₆ ≤ e^{(θ(1−δ) − q)K}`. -/
theorem two_pow_mul_pow_le {Y C₆ θ δ q K : ℝ} {n m : ℕ} (hY0 : 0 ≤ Y) (hY : Y ≤ C₆ * Real.exp (-(θ * K)))
    (hC₆ : 1 ≤ C₆) (hθK : 0 ≤ θ * K) (hm1 : (1 - δ) * n ≤ m) (hmn : m ≤ n)
    (hKq : 2 * C₆ ≤ Real.exp ((θ * (1 - δ) - q) * K)) :
    2 ^ n * Y ^ m ≤ Real.exp (-(K * (q * n))) := by
  have h1 : Y ^ m ≤ C₆ ^ n * Real.exp (-(θ * K * (1 - δ) * n)) := by
    calc Y ^ m ≤ (C₆ * Real.exp (-(θ * K))) ^ m := pow_le_pow_left₀ hY0 hY m
      _ = C₆ ^ m * Real.exp (m * (-(θ * K))) := by rw [mul_pow, Real.exp_nat_mul]
      _ ≤ C₆ ^ n * Real.exp (-(θ * K * (1 - δ) * n)) := by
          refine mul_le_mul (pow_le_pow_right₀ hC₆ hmn) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
            (by positivity)
          nlinarith
  calc 2 ^ n * Y ^ m ≤ 2 ^ n * (C₆ ^ n * Real.exp (-(θ * K * (1 - δ) * n))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (2 * C₆) ^ n * Real.exp (-(θ * K * (1 - δ) * n)) := by rw [mul_pow]; ring
    _ ≤ Real.exp ((θ * (1 - δ) - q) * K) ^ n * Real.exp (-(θ * K * (1 - δ) * n)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hKq n) (Real.exp_pos _).le
    _ = Real.exp (-(K * (q * n))) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring

open Classical in
/-- **The rooted product estimate at `α = e^{−K}`** (blueprint B §B11, assembled from its inputs). -/
theorem core_bound (hd0 : 0 < d) {ξ a γ : ℝ} (hξ : 0 < ξ) (ha : 0 < a) {L : DistRd d → ContMetric d}
    {Dm : envSpace d → C(Rd d, ℝ) → ContMetric d} {cE : ℝ}
    (hgeo : ∀ f : C(Rd d, ℝ), (∀ z, |f z| ≤ 1) →
      ∀ᵐ ω ∂(envLaw₀ d a (Field.residualLaw d)), ∀ u : ℝ,
        (∀ q : Rd d, Real.exp (tClock ξ a ω u + cE) ≤ ‖q‖ →
          ENNReal.ofReal (Real.exp (ξ * u)) ≤
            ENNReal.ofReal (Real.exp (ξ * 1)) * envR L a γ ξ ω u * ENNReal.ofReal ((Dm ω f).1 (0, q))) ∧
        (∀ ρ : ℝ, ENNReal.ofReal (Real.exp (ξ * 1)) * ENNReal.ofReal (Real.exp (ξ * u)) * envR L a γ ξ ω u ≤
            ENNReal.ofReal ρ →
          Metric.ball (0 : Rd d) (Real.exp (tClock ξ a ω u - cE)) ⊆ Hull.hullClosed (Dm ω f) 0 ρ))
    (hprop : ∀ f : C(Rd d, ℝ), (∀ z, |f z| ≤ 1) →
      ∀ᵐ ω ∂(envLaw₀ d a (Field.residualLaw d)), ProperSpace (Dm ω f).Space)
    {K ε ζ δ b η p q θ C₆ Cst lam CTB CE : ℝ} (hK : 0 ≤ K) (hζ : 0 ≤ ζ) (hδ : 0 ≤ δ)
    (hb : 1 ≤ b) (hη : 0 ≤ η) (hp : 0 ≤ p) (hθ : 0 ≤ θ) (hCst : 0 ≤ Cst) (hCTB : 0 ≤ CTB)
    (hCE : 0 ≤ CE) (hεK : ξ < ε * K) (hℓ1 : 1 ≤ ellB ξ ε ζ K b)
    (hY : 2 ^ p * η ^ p + 2 ^ p * (128 * Real.exp (2 * cE)) ^ p * (Cst * Real.exp (-(lam * ellB ξ ε ζ K b))) ≤
      C₆ * Real.exp (-(θ * K)))
    (hC₆ : 1 ≤ C₆) (hKq : 2 * C₆ ≤ Real.exp ((θ * (1 - δ) - q) * K))
    (hdec : ∀ (S : Finset ℕ) (b c : ℕ → ℝ), (∀ i ∈ S, b i + 1 ≤ c i) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i ≤ b j ∨ c j ≤ b i) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-p * ∑ i ∈ S, (tClock ξ a ω (c i) - tClock ξ a ω (b i))))
          ∂(palmLaw d a ξ (Field.residualLaw d)) ≤
        ∏ i ∈ S, ENNReal.ofReal (Cst * Real.exp (-(lam * (c i - b i)))))
    (hTB : ∀ n : ℕ, 1 ≤ n → ∀ R₀ : ℝ, 0 < R₀ → ∀ f : C(Rd d, ℝ), (∀ z, |f z| ≤ 1) →
      palmLaw d a ξ (Field.residualLaw d) {ω | δ / 3 * n ≤ ((Finset.range n).filter fun j : ℕ =>
          IsThinBand (Dm ω f) (Real.exp (-K)) ζ R₀ (3 * b / 16) (1 / 4) (32 * b) (j : ℤ)).card} ≤
        ENNReal.ofReal (CTB * Real.exp (-K) ^ ((q + 1) * n)))
    (hEnvC : ∀ n : ℕ, 1 ≤ n → ∀ v₀ : ℝ,
      palmLaw d a ξ (Field.residualLaw d) {ω | δ / 3 * n ≤ ((Finset.Icc 1 n).filter fun j : ℕ =>
          ENNReal.ofReal (Real.exp (ε * K)) < envR L a γ ξ ω (v₀ + j * (K / ξ))).card} ≤
        ENNReal.ofReal (CE * Real.exp (-((q + 1) * n * K))))
    (n : ℕ) (hn : 1 ≤ n) (R₀ : ℝ) (hR₀ : 0 < R₀) (f : C(Rd d, ℝ)) (hf : ∀ z, |f z| ≤ 1) :
    ∫⁻ e, ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n, vWeight (Dm e f) (Real.exp (-K)) ζ η R₀ b (j : ℤ) 0) ^ p)
        ∂(palmLaw d a ξ (Field.residualLaw d)) ≤
      ENNReal.ofReal ((CTB + 2 * CE + 1) * Real.exp (-K) ^ (q * n)) := by
  set α : ℝ := Real.exp (-K) with hα_def
  set Pst := palmLaw d a ξ (Field.residualLaw d) with hPst
  set uM : ℕ → ℝ := uMinus ξ ε K b R₀ with huM
  set uP : ℕ → ℝ := uPlus ξ ε ζ K R₀ with huP
  set ℓ := ellB ξ ε ζ K b with hℓ
  set m : ℕ := ⌈(1 - δ) * n⌉₊ with hm_def
  set A₀ : ℝ := 2 ^ p * η ^ p with hA₀
  set B₀ : ℝ := 2 ^ p * (128 * Real.exp (2 * cE)) ^ p with hB₀
  set X : ℝ≥0∞ := ENNReal.ofReal (Real.exp (ε * K)) with hX
  have hb0 : 0 < b := by linarith
  have hℓK : ℓ ≤ K / ξ := by
    have hlog : 0 ≤ Real.log (128 * b) := Real.log_nonneg (by linarith)
    exact div_le_div_of_nonneg_right (by nlinarith) hξ.le
  -- the geometry event, of full `P_*`-measure
  set Geo : Set (envSpace d) := {ω | ProperSpace (Dm ω f).Space ∧ ∀ u : ℝ,
      (∀ q : Rd d, Real.exp (tClock ξ a ω u + cE) ≤ ‖q‖ →
        ENNReal.ofReal (Real.exp (ξ * u)) ≤
          ENNReal.ofReal (Real.exp (ξ * 1)) * envR L a γ ξ ω u * ENNReal.ofReal ((Dm ω f).1 (0, q))) ∧
      (∀ ρ : ℝ, ENNReal.ofReal (Real.exp (ξ * 1)) * ENNReal.ofReal (Real.exp (ξ * u)) * envR L a γ ξ ω u ≤
          ENNReal.ofReal ρ →
        Metric.ball (0 : Rd d) (Real.exp (tClock ξ a ω u - cE)) ⊆ Hull.hullClosed (Dm ω f) 0 ρ)} with hGeo_def
  have hGeo : Pst Geoᶜ = 0 := by
    have h1 : ∀ᵐ ω ∂Pst, ω ∈ Geo := by
      filter_upwards [palmLaw_absolutelyContinuous.ae_le (hgeo f hf),
        palmLaw_absolutelyContinuous.ae_le (hprop f hf)] with ω h1 h2
      exact ⟨h2, h1⟩
    exact ae_iff.1 h1
  -- the event of many bad indices
  set Cnt : Set (envSpace d) := {ω | δ * n ≤ ((Finset.Icc 1 n).filter fun j : ℕ =>
      ¬(FStarB (Dm ω f) α ζ R₀ b (j : ℤ) 0 ∧ envR L a γ ξ ω (uM j) ≤ X ∧ envR L a γ ξ ω (uP j) ≤ X)).card}
    with hCnt_def
  -- the sum term
  set S : envSpace d → ℝ≥0∞ := fun e => ∑ G ∈ (Finset.Icc 1 n).powersetCard m, ∏ j ∈ G,
      ENNReal.ofReal (A₀ + B₀ * Real.exp (-p * (tClock ξ a e (uP j) - tClock ξ a e (uM j)))) with hS_def
  have hpt : ∀ e, ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n, vWeight (Dm e f) α ζ η R₀ b (j : ℤ) 0) ^ p) ≤
      (Geoᶜ ∪ Cnt).indicator 1 e + S e := by
    intro e
    by_cases he : e ∈ Geoᶜ ∪ Cnt
    · rw [indicator_of_mem he, Pi.one_apply]
      refine le_trans ?_ le_self_add
      exact ENNReal.ofReal_le_one.2 (Real.rpow_le_one (Finset.prod_nonneg fun j _ => vWeight_nonneg hη _ _)
        (Finset.prod_le_one₀ (fun j _ => vWeight_nonneg hη _ _) fun j _ => vWeight_le_one _ _) hp)
    · rw [indicator_of_notMem he, zero_add]
      simp only [mem_union, mem_compl_iff, not_or, not_not] at he
      obtain ⟨⟨hP, hge⟩, hc⟩ := he
      have := hP
      have hm : m ≤ ((Finset.Icc 1 n).filter fun j : ℕ => FStarB (Dm e f) α ζ R₀ b (j : ℤ) 0 ∧
          envR L a γ ξ e (uM j) ≤ X ∧ envR L a γ ξ e (uP j) ≤ X).card :=
        ceil_le_card_good (by simp) hc
      exact ofReal_prod_vWeight_rpow_le (uM := uM) (uP := uP) (tM := fun j => tClock ξ a e (uM j))
        (tP := fun j => tClock ξ a e (uP j)) (RM := fun j => envR L a γ ξ e (uM j))
        (RP := fun j => envR L a γ ξ e (uP j)) hd0 hη hp (fun j _ => (hge (uM j)).1) (fun j _ => (hge (uP j)).2)
        (fun j _ => out_cond hξ hb0 hR₀ hεK j) (fun j _ => in_cond hξ hR₀ hεK j) hm
  have hT : ∀ u : ℝ, Measurable fun e : envSpace d => tClock ξ a e u := fun u =>
    (measurable_tClock_uncurry hξ ha).comp (measurable_const.prodMk measurable_id)
  have hSm : Measurable S := by
    refine Finset.measurable_sum _ fun G _ => Finset.measurable_prod G fun j _ => ?_
    exact ENNReal.measurable_ofReal.comp (measurable_const.add (measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul ((hT _).sub (hT _))))))
  have hint : ∫⁻ e, ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n, vWeight (Dm e f) α ζ η R₀ b (j : ℤ) 0) ^ p) ∂Pst ≤
      Pst (Geoᶜ ∪ Cnt) + 2 ^ n * ENNReal.ofReal (A₀ + B₀ * (Cst * Real.exp (-(lam * ℓ)))) ^ m := by
    calc _ ≤ ∫⁻ e, ((Geoᶜ ∪ Cnt).indicator 1 e + S e) ∂Pst := lintegral_mono hpt
      _ = ∫⁻ e, (Geoᶜ ∪ Cnt).indicator 1 e ∂Pst + ∫⁻ e, S e ∂Pst := lintegral_add_right _ hSm
      _ ≤ _ := add_le_add (lintegral_indicator_one_le _)
          (lintegral_sum_prod_le hξ ha (by positivity) (by positivity) hCst
            (fun j => uPlus_sub_uMinus hb0 hR₀ j) hℓ1 (fun i j hij => uPlus_le_uMinus hξ hb0 hR₀ hℓK hK hij)
            hdec n m)
  -- the three count events
  have hα0 : 0 < α := Real.exp_pos _
  set CntTB : Set (envSpace d) := {ω | δ / 3 * n ≤ ((Finset.range n).filter fun j : ℕ =>
      IsThinBand (Dm ω f) α ζ R₀ (3 * b / 16) (1 / 4) (32 * b) (j : ℤ)).card} with hCntTB
  set AM : ℝ := (Real.log (64 * b * R₀) + 2 * ε * K) / ξ with hAM
  set AP : ℝ := (Real.log (R₀ / 2) + (1 - ζ) * K - 2 * ε * K) / ξ with hAP
  set CntM : Set (envSpace d) := {ω | δ / 3 * n ≤ ((Finset.Icc 1 n).filter fun j : ℕ =>
      ENNReal.ofReal (Real.exp (ε * K)) < envR L a γ ξ ω (AM - (n + 1) * (K / ξ) + j * (K / ξ))).card}
    with hCntM
  set CntP : Set (envSpace d) := {ω | δ / 3 * n ≤ ((Finset.Icc 1 n).filter fun j : ℕ =>
      ENNReal.ofReal (Real.exp (ε * K)) < envR L a γ ξ ω (AP - (n + 1) * (K / ξ) + j * (K / ξ))).card}
    with hCntP
  have hsub : Cnt ⊆ CntTB ∪ CntM ∪ CntP := by
    intro ω hω
    have h3 := three_counts (A := fun j : ℕ => FStarB (Dm ω f) α ζ R₀ b (j : ℤ) 0)
      (B := fun j => envR L a γ ξ ω (uM j) ≤ X) (C := fun j => envR L a γ ξ ω (uP j) ≤ X) hω
    rcases h3 with h | h | h
    · left; left
      show δ / 3 * n ≤ _
      rw [← card_not_fStarB (Dm ω f) hα0 n]
      linarith
    · left; right
      show δ / 3 * n ≤ _
      rw [← card_filter_reflect n (fun x => ENNReal.ofReal (Real.exp (ε * K)) < envR L a γ ξ ω x) AM (K / ξ)]
      have e : ((Finset.Icc 1 n).filter fun j : ℕ => ¬envR L a γ ξ ω (uM j) ≤ X) =
          (Finset.Icc 1 n).filter fun j : ℕ => ENNReal.ofReal (Real.exp (ε * K)) < envR L a γ ξ ω (AM - j * (K / ξ)) :=
        Finset.filter_congr fun j _ => by rw [not_le]; rfl
      rw [e] at h
      linarith
    · right
      show δ / 3 * n ≤ _
      rw [← card_filter_reflect n (fun x => ENNReal.ofReal (Real.exp (ε * K)) < envR L a γ ξ ω x) AP (K / ξ)]
      have e : ((Finset.Icc 1 n).filter fun j : ℕ => ¬envR L a γ ξ ω (uP j) ≤ X) =
          (Finset.Icc 1 n).filter fun j : ℕ => ENNReal.ofReal (Real.exp (ε * K)) < envR L a γ ξ ω (AP - j * (K / ξ)) :=
        Finset.filter_congr fun j _ => by rw [not_le]; rfl
      rw [e] at h
      linarith
  have hnK : 0 ≤ (n : ℝ) * K := by positivity
  have hpow1 : α ^ ((q + 1) * n) ≤ α ^ (q * n) := by
    rw [rpow_exp_neg, rpow_exp_neg]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hpow2 : Real.exp (-((q + 1) * n * K)) ≤ α ^ (q * n) := by
    rw [rpow_exp_neg]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hαq : 0 ≤ α ^ (q * n) := Real.rpow_nonneg hα0.le _
  have hPCnt : Pst (Geoᶜ ∪ Cnt) ≤ ENNReal.ofReal (CTB * α ^ (q * n)) + ENNReal.ofReal (CE * α ^ (q * n)) +
      ENNReal.ofReal (CE * α ^ (q * n)) := by
    calc Pst (Geoᶜ ∪ Cnt) ≤ Pst Geoᶜ + Pst Cnt := measure_union_le _ _
      _ = Pst Cnt := by rw [hGeo, zero_add]
      _ ≤ Pst (CntTB ∪ CntM ∪ CntP) := measure_mono hsub
      _ ≤ Pst CntTB + Pst CntM + Pst CntP :=
          (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
      _ ≤ ENNReal.ofReal (CTB * α ^ ((q + 1) * n)) + ENNReal.ofReal (CE * Real.exp (-((q + 1) * n * K))) +
          ENNReal.ofReal (CE * Real.exp (-((q + 1) * n * K))) :=
          add_le_add (add_le_add (hTB n hn R₀ hR₀ f hf) (hEnvC n hn _)) (hEnvC n hn _)
      _ ≤ _ := by
          refine add_le_add (add_le_add ?_ ?_) ?_ <;> refine ENNReal.ofReal_le_ofReal ?_
          · exact mul_le_mul_of_nonneg_left hpow1 hCTB
          · exact mul_le_mul_of_nonneg_left hpow2 hCE
          · exact mul_le_mul_of_nonneg_left hpow2 hCE
  have hY0 : 0 ≤ A₀ + B₀ * (Cst * Real.exp (-(lam * ℓ))) := by positivity
  have hfin : 2 ^ n * ENNReal.ofReal (A₀ + B₀ * (Cst * Real.exp (-(lam * ℓ)))) ^ m ≤
      ENNReal.ofReal (α ^ (q * n)) := by
    have h2 : (2 : ℝ≥0∞) ^ n = ENNReal.ofReal (2 ^ n) := by
      rw [ENNReal.ofReal_pow (by norm_num)]; simp
    rw [← ENNReal.ofReal_pow hY0, h2, ← ENNReal.ofReal_mul (by positivity), rpow_exp_neg]
    exact ENNReal.ofReal_le_ofReal (two_pow_mul_pow_le hY0 hY hC₆ (by positivity) (Nat.le_ceil _)
      (ceil_le_n hδ n) hKq)
  calc _ ≤ Pst (Geoᶜ ∪ Cnt) + 2 ^ n * ENNReal.ofReal (A₀ + B₀ * (Cst * Real.exp (-(lam * ℓ)))) ^ m := hint
    _ ≤ (ENNReal.ofReal (CTB * α ^ (q * n)) + ENNReal.ofReal (CE * α ^ (q * n)) +
        ENNReal.ofReal (CE * α ^ (q * n))) + ENNReal.ofReal (α ^ (q * n)) := add_le_add hPCnt hfin
    _ = ENNReal.ofReal ((CTB + 2 * CE + 1) * α ^ (q * n)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end ConformalDimension.Radial.PB12
