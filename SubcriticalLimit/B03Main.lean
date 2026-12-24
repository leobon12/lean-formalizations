import SubcriticalLimit.SkelT2
import SubcriticalLimit.SkelMeas
import SubcriticalLimit.A01Main
import SubcriticalLimit.B02Main
import SubcriticalLimit.A15Skel
import SubcriticalLimit.A06Main
import SubcriticalLimit.A09Main
import NonposCharge.Proofs.S11BindBasic

/-!
# Absorption

A quantile of the edge costs which is common to all rational parameters near `c`; in Section 9 of the paper this comes from Lemma 9.1.

* `edge_le`: an edge is a chain of `N` middle pieces and `2N` end pieces.
* `step`: for one Setup, `pE Λ A ≤ p ⇒ pE Λ (A/4 + A₁) ≤ p` for all `Λ ⊆ ℚ ∩ [c-a,c)` and `A > 0`; `a` and `A₁` do not depend on `Λ`, `A`.
* `absorb`: for finite `Λ` some `A` works, and the iteration leads below `2A₁`; then all finite `Λ`, then `ℚ ∩ [c-a,c)`.
* `main_of`: `StB02 d → StB03 d`; one Setup is fixed, the others follow by `A01.pE_eq`. `main`: `StB03 d`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge SubcriticalLimit.Skel
open AllChargeCovariance (IsStrongMetric)
open HigherDimLFPP.DGZ (latPt cbox)
open HigherDimLFPP.Perc (Zd LAdj)
open scoped NNReal ENNReal

namespace SubcriticalLimit.B03

variable {d : ℕ}

/-! ### One edge -/

/-- the points `(j/N) u` of an edge lie in the unit box -/
theorem pt_mem {u : Zd d} (hu : LAdj 0 u) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : t • latPt 1 u ∈ cbox (0 : Space d) 1 := fun i => by
  have h2 : |(0 : Zd d) i - u i| ≤ 1 := (Finset.single_le_sum (f := fun i => |(0 : Zd d) i - u i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans hu.le
  rw [Pi.zero_apply, zero_sub, abs_neg] at h2
  have h3 : |(u i : ℝ)| ≤ 1 := by exact_mod_cast h2
  have h4 : (t • latPt 1 u) i - (0 : Space d) i = t * u i := by
    change t * (1 * (u i : ℝ)) - 0 = _
    ring
  rw [h4, abs_mul, abs_of_nonneg h0]
  nlinarith [abs_nonneg (u i : ℝ)]

/-- **One edge**: `N` middle pieces of cost `≤ b` and `2N` end pieces of cost `≤ e`. -/
theorem edge_le (M : ExtMetric (Space d)) {U : Set (Space d)} {N : ℕ} (hN : 0 < N) {q : Space d} {b e : ℝ≥0∞} (h0 : (0 : Space d) ∈ U)
    (h : ∀ j < N, ∃ x y : Space d, intDist M U (((j : ℝ) / N) • q) x ≤ e ∧ intDist M U x y ≤ b ∧ intDist M U y ((((j + 1 : ℕ) : ℝ) / N) • q) ≤ e) :
    intDist M U 0 q ≤ N * (e + b + e) := by
  have h1 : ∀ k ≤ N, intDist M U 0 (((k : ℝ) / N) • q) ≤ k * (e + b + e) := by
    intro k
    induction k with
    | zero => intro _; simp [Proofs.Bind.intDist_self M h0]
    | succ k ih =>
      intro hk
      obtain ⟨x, y, h2, h3, h4⟩ := h k hk
      refine (Proofs.Bind.intDist_triangle M U _ (((k : ℝ) / N) • q) _).trans ((add_le_add (ih (Nat.le_of_succ_le hk))
        ((Proofs.Bind.intDist_triangle M U _ y _).trans (add_le_add ((Proofs.Bind.intDist_triangle M U _ x _).trans (add_le_add h2 h3)) h4))).trans_eq ?_)
      push_cast
      ring
  have h2 := h1 N le_rfl
  rwa [div_self (Nat.cast_ne_zero.2 hN.ne'), one_smul] at h2

/-! ### The family -/

theorem isFam_ratIn {D : ℝ → Distribution d → LSCMetric (Space d)} (hD : EpiFam D) (hc : 0 < zetaC d) {a : ℝ} (ha : a ≤ zetaC d / 2) : IsFam (ratIn d a) D := by
  have h : ratIn d a ⊆ Ioc 0 (zetaC d) := fun ζ hζ => ⟨by have := hζ.2.1; linarith, hζ.2.2.le⟩
  exact ⟨(countable_range _).mono inter_subset_left, h, fun ζ hζ => hD.strong ζ (h hζ)⟩

variable [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : ℝ → Distribution d → LSCMetric (Space d)}

theorem ec_zero (S : Setup K P) (D : ℝ → Distribution d → LSCMetric (Space d)) (ζ : ℝ) (u : Zd d) (ω : Ω) :
    ec S D ζ 0 0 u ω = intDist (D ζ (S.Hfine ω)).toExtMetric (cbox 0 2) 0 (latPt 1 u) := by
  rw [ec, Xf_zero, msh_zero, HigherDimLFPP.DGZ.latPt_zero, mul_one]

/-- **The absorption step** for one Setup. -/
theorem step (hd : 3 ≤ d) (h15 : StA15 d) (h2 : StB02 d) (K : NoiseKernel d) : ∃ p₁ : ℝ, 0 < p₁ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P)
    (D : ℝ → Distribution d → LSCMetric (Space d)), EpiFam D → ∀ p : ℝ, 0 < p → p ≤ p₁ → ∃ a A₁ : ℝ, 0 < a ∧ a ≤ zetaC d / 2 ∧ 0 < A₁ ∧
      ∀ Λ ⊆ ratIn d a, ∀ A : ℝ, 0 < A → pE S D Λ A ≤ ENNReal.ofReal p → pE S D Λ (A / 4 + A₁) ≤ ENNReal.ofReal p := by
  obtain ⟨p₁, hp₁, H⟩ := h15 K
  refine ⟨p₁, hp₁, fun {Ω} _ {P} S D hD p hp hpp => ?_⟩
  have hc : 0 < zetaC d := ST.zetaC_pos (by omega)
  have hq : 0 < Mx.qd d := Mx.qd_pos d
  have hθ : 0 < zetaC d / (8 * Mx.qd d) := by positivity
  have hθ' : zetaC d / (8 * Mx.qd d) < zetaC d / 2 / (2 * Mx.qd d) := by
    rw [div_div]; exact div_lt_div_of_pos_left hc (by positivity) (by nlinarith)
  obtain ⟨m₀, C₀, hm₀, hC₀, H1⟩ := H S 2 (zetaC d / 2) _ (p / 2) (by positivity) hθ hθ' (by positivity)
  obtain ⟨A₁, N, hA₁, hN, H2⟩ := h2 K S D hD (p / 2) (by positivity)
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set θ := zetaC d / (8 * Mx.qd d)
  -- the scale of the end pieces
  obtain ⟨m, hm, hm1, hm2⟩ : ∃ m : ℕ, m₀ ≤ m ∧ 2 * N * C₀ * (m : ℝ) ^ (-θ) ≤ 1 / 4 ∧ 10 * Real.exp (-(m : ℝ)) ≤ 1 := by
    have h3 : Tendsto (fun m : ℕ => 2 * N * C₀ * (m : ℝ) ^ (-θ)) atTop (𝓝 (2 * N * C₀ * 0)) :=
      ((tendsto_rpow_neg_atTop hθ).comp tendsto_natCast_atTop_atTop).const_mul _
    have h4 : Tendsto (fun m : ℕ => 10 * Real.exp (-(m : ℝ))) atTop (𝓝 (10 * 0)) := (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul _
    rw [mul_zero] at h3 h4
    obtain ⟨m, h5, h6, h7⟩ := ((eventually_ge_atTop m₀).and ((h3.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and (h4.eventually (ge_mem_nhds one_pos)))).exists
    exact ⟨m, h5, h6, h7⟩
  set r := Real.exp (-(m : ℝ)) with hr
  have hr0 : 0 < r := Real.exp_pos _
  obtain ⟨a, ha, ha2, E₂, -, hE₂, H3⟩ := H2 r hr0
  refine ⟨a, A₁, ha, ha2, hA₁, fun Λ hΛ A hA hpE => ?_⟩
  obtain ⟨E₁, -, hE₁, H4⟩ := H1 Λ D ((isFam_ratIn hD hc ha2).mono hΛ) (fun ζ hζ => by have := (hΛ hζ).2.1; linarith) A hA (hpE.trans (ENNReal.ofReal_le_ofReal hpp))
  have hsub : (Gd S D Λ (A / 4 + A₁) 0 0)ᶜ ⊆ E₁ᶜ ∪ E₂ᶜ := by
    rw [← compl_inter, compl_subset_compl]
    rintro ω ⟨hω1, hω2⟩ ζ hζ u hu
    rw [ec_zero, msh_zero, Real.one_rpow, mul_one]
    set e : ℝ := C₀ * A * (m : ℝ) ^ (-θ) with he
    have he0 : 0 ≤ e := by positivity
    have hU : ∀ p' ∈ cbox (0 : Space d) 1, ∀ s ≤ (1 : ℝ), cbox p' s ⊆ cbox (0 : Space d) 2 := fun p' hp' s hs w hw i => by
      have h3 := hw i
      have h4 := hp' i
      have h5 := abs_sub_le (w i) (p' i) ((0 : Space d) i)
      linarith
    -- an end piece, centred at a point of the edge
    have hend : ∀ p' ∈ cbox (0 : Space d) 1, ∀ x ∈ cbox p' r, intDist (D ζ (S.Hfine ω)).toExtMetric (cbox 0 2) p' x ≤ ENNReal.ofReal e := fun p' hp' x hx =>
      (Proofs.intDist_anti _ (hU p' hp' _ hm2) _ _).trans
        (H4 ω hω1 ζ hζ m hm p' (hU p' hp' 1 le_rfl fun i => by simp) x (hU p' hp' r (by linarith) hx) hx)
    refine (edge_le _ hN (b := ENNReal.ofReal (A₁ / N)) (e := ENNReal.ofReal e) (fun i => by simp) fun j hj => ?_).trans ?_
    · obtain ⟨x, y, hx, hy, hxy⟩ := H3 ω hω2 ζ (hΛ hζ) u hu j hj
      refine ⟨x, y, hend _ (pt_mem hu (by positivity) ?_) x hx, hxy, ?_⟩
      · exact (div_le_one hN').2 (Nat.cast_le.2 hj.le)
      · rw [Proofs.Bind.intDist_comm]
        exact hend _ (pt_mem hu (by positivity) ((div_le_one hN').2 (Nat.cast_le.2 hj))) y hy
    · rw [← ENNReal.ofReal_add he0 (by positivity), ← ENNReal.ofReal_add (by positivity) he0, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hN'.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 : (N : ℝ) * (e + A₁ / N + e) = 2 * N * C₀ * (m : ℝ) ^ (-θ) * A + A₁ := by
        rw [he]; field_simp; ring
      rw [h3]
      nlinarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add hE₁ hE₂).trans_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- **Absorption for one Setup**: the iteration for finite `Λ`, then the limit. -/
theorem absorb (hd : 3 ≤ d) (S : Setup K P) (hD : EpiFam D) {p a A₁ : ℝ} (hp : 0 < p) (ha : a ≤ zetaC d / 2) (hA₁ : 0 < A₁)
    (h : ∀ Λ ⊆ ratIn d a, ∀ A : ℝ, 0 < A → pE S D Λ A ≤ ENNReal.ofReal p → pE S D Λ (A / 4 + A₁) ≤ ENNReal.ofReal p) : pE S D (ratIn d a) (2 * A₁) ≤ ENNReal.ofReal p := by
  have hF := isFam_ratIn hD (ST.zetaC_pos (by omega)) ha
  refine pE_le_of_finite hF.countable fun Λ hfin hΛ => ?_
  have hF' := hF.mono hΛ
  obtain ⟨A₀, hA₀, hs⟩ := exists_pE_le S hF' hfin (fun ζ hζ v' hv => A16.ae_ec_lt_top hd S hF' hζ hv) (ENNReal.ofReal_pos.2 hp)
  have h1 : ∀ k : ℕ, pE S D Λ (4 * A₁ / 3 + A₀ * (1 / 4) ^ k) ≤ ENNReal.ofReal p := by
    intro k
    induction k with
    | zero => exact hs _ (by rw [pow_zero, mul_one]; linarith [div_pos hA₁ three_pos])
    | succ k ih =>
      have h2 := h Λ hΛ _ (by positivity) ih
      rwa [show (4 * A₁ / 3 + A₀ * (1 / 4) ^ k) / 4 + A₁ = 4 * A₁ / 3 + A₀ * (1 / 4) ^ (k + 1) by ring] at h2
  have h2 : Tendsto (fun k : ℕ => A₀ * (1 / 4 : ℝ) ^ k) atTop (𝓝 (A₀ * 0)) := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
  rw [mul_zero] at h2
  obtain ⟨k, hk⟩ := (h2.eventually (ge_mem_nhds (by positivity : 0 < 2 * A₁ / 3))).exists
  exact (pE_anti (by linarith)).trans (h1 k)

/-! ### The statement -/

theorem of_A15_B02 (hd : 3 ≤ d) (h15 : StA15 d) (h2 : StB02 d) : StB03 d := by
  intro K D hD p₀ hp₀
  obtain ⟨p₁, hp₁, H⟩ := step hd h15 h2 K
  obtain ⟨Ω₀, _, P₀, ⟨S₀⟩⟩ := Setup.exists_probabilitySpace (d := d) (by omega) K
  obtain ⟨a, A₁, ha, ha2, hA₁, h⟩ := H S₀ D hD (min p₀ p₁) (lt_min hp₀ hp₁) (min_le_right _ _)
  refine ⟨a, 2 * A₁, ha, ha2, by positivity, fun S => ?_⟩
  rw [A01.pE_eq hd S S₀ (isFam_ratIn hD (ST.zetaC_pos (by omega)) ha2)]
  exact (absorb hd S₀ hD (lt_min hp₀ hp₁) ha2 hA₁ h).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))

/-- **`StB03` from `StB02`.** -/
theorem main_of (hd : 3 ≤ d) (h2 : StB02 d) : StB03 d := of_A15_B02 hd (A15.of_A06_A09 hd (A06.main hd) (A09.main hd)) h2

/-- **`StB03`, absorption.** -/
theorem main (hd : 3 ≤ d) : StB03 d := main_of hd (B02.main hd)

/-- The form for `StB04`: `a` as small as one likes, with the same `A` (`pE` increases with `Λ`). -/
theorem small (h3 : StB03 d) (K : NoiseKernel d) (hD : EpiFam D) {p₀ : ℝ} (hp₀ : 0 < p₀) : ∃ A : ℝ, 0 < A ∧ ∀ δ : ℝ, 0 < δ → ∃ a : ℝ, 0 < a ∧ a ≤ δ ∧ a ≤ zetaC d / 2 ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), pE S D (ratIn d a) A ≤ ENNReal.ofReal p₀ := by
  obtain ⟨a, A, ha, ha2, hA, h⟩ := h3 K D hD p₀ hp₀
  refine ⟨A, hA, fun δ hδ => ⟨min a δ, lt_min ha hδ, min_le_right _ _, (min_le_left _ _).trans ha2, fun S => (pE_mono ?_).trans (h S)⟩⟩
  exact fun ζ hζ => ⟨hζ.1, (sub_le_sub_left (min_le_left a δ) _).trans hζ.2.1, hζ.2.2⟩

end SubcriticalLimit.B03
