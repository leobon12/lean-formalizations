import MinkowskiContent.Moments.PointMoment
import MinkowskiContent.Coarse.ScalingTilt
import MinkowskiContent.Coarse.CoverBorel
import HigherDimLQGMetric.Select.Internal

/-!
# Point distances at scale `r`: (4.7), and the covering exponent (blueprint A §A4.7, §A4.9; packet MA-3)

Source: [MC] §4.3 (4.7) and §4.4; blueprint `blueprint/A.md` §A4.7, §A4.9; part B's interface I-A4.

* **(4.7)** `exists_lintegral_internal_scale_le`: for a bounded connected open template `V`, `u, v ∈ V` and
  `0 < s < 2Q/ξ` there is `C` with `E[D_X(z + ru, z + rv; z + rV)^s] ≤ C r^{χ(s)}` for all `z` and `r ∈ (0, 1]`,
  `χ(s) = ξQs − ξ²s²/2` (MA-2's scaling–tilt lemma with `Φ(D) = D(u, v; V)` and (4.6) for `X`).
* **(A4.9)** with `Q = d/γ + γ/2` and `Δ = γ/ξ`: `chi_div_eq` (`χ(Δ) = d`), `hasDerivAt_chi` and `deriv_chi_div`
  (`χ′(Δ) = ξ(Q − γ) = ξδ`), `hasDerivAt_chi_div`, `chi_sub_eq` (`χ(q) − d = −(ξ²/2)(q − Δ)(q − q⁺)`,
  `q⁺ = 2Q/ξ − Δ`), `lt_chi_of_mem` (`χ > d` on `(Δ, q⁺)`), `sub_gamma_nonneg`/`sub_gamma_pos` (`δ ≥ 0` for
  `γ² ≤ 2d`, `> 0` for `γ < √(2d)`),
  `div_lt_two_mul_div` (`Δ < 2Q/ξ`) and **`one_lt_gamma_div_xi`** (`Δ > 1` whenever a strong metric exists at `(ξ, Q)`,
  `d ≥ 2`): if `Δ ≤ 1`, split `[0, e₁]` into `m` steps of length `1/m`; (4.7) at `s = Δ` and subadditivity of
  `t ↦ t^Δ` give `E D_X(0, e₁)^Δ ≤ m C m^{-d} ≤ C/m → 0`, contradicting `D_X(0, e₁) > 0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology
open scoped ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (DistRd ContMetric IsStrongExpMetric)
open MinkowskiContent.Coarse (chi)
open MinkowskiContent.Field (fieldX)

namespace MinkowskiContent.Moments

variable {d : ℕ}

/-! ## (4.7) -/

/-- **(4.7)** (blueprint A4.7, part B's I-A4): for a strong metric `D` at `(ξ, Q)` (`d ≥ 2`, `ξ > 0`), the fine field `X`
of a white noise, a bounded connected open template `V`, `u, v ∈ V` and `0 < s < 2Q/ξ`, there is `C ≥ 0` with
`E[D_X(r u + z, r v + z; r V + z)^s] ≤ C r^{χ(s)}` for every `z` and every `r ∈ (0, 1]`. -/
theorem exists_lintegral_internal_scale_le [NeZero d] (hd : 2 ≤ d) {ξ Q : ℝ} (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ Q D) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) {V : Set (Rd d)} (hV : IsOpen V)
    (hVc : IsConnected V) (hVb : Bornology.IsBounded V) {u v : Rd d} (hu : u ∈ V) (hv : v ∈ V) {s : ℝ}
    (hs : 0 < s) (hs' : s < 2 * Q / ξ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ z : Rd d,
      ∫⁻ ω, (D (fieldX P W ω)).internal ((fun x => r • x + z) '' V) (r • u + z) (r • v + z) ^ s ∂P ≤
        ENNReal.ofReal (C * r ^ chi ξ Q s) := by
  have hΦ : ∃ Φ' : ContMetric d → ℝ≥0∞, Measurable Φ' ∧
      ∀ D₀ : ContMetric d, D₀.IsLength → D₀.internal V u v = Φ' D₀ :=
    ⟨fun D₀ => D₀.chainInf V u v,
      (HigherDimLQGMetric.ContMetric.measurable_chainInf V).comp
        (f := fun D₀ : ContMetric d => (D₀, u, v)) (measurable_id.prodMk measurable_const),
      fun D₀ hL => D₀.internal_eq_chainInf hL hV u v⟩
  obtain ⟨C, hC0, hC⟩ := MinkowskiContent.Coarse.scaling_tilt (Φ := fun D₀ => D₀.internal V u v) hD hξ hW hV hVb
    ⟨u, hu⟩ hΦ (fun D₁ D₂ _ _ b h => h u hu v hv)
    (fun D₀ _ c hc => HigherDimLQGMetric.ContMetric.internal_smul hc D₀ V u v) hs
  set E : ℝ≥0∞ := ∫⁻ ω, (D (fieldX P W ω)).internal V u v ^ s ∂P with hEdef
  have hE : E ≠ ⊤ := (lintegral_internal_fieldX_rpow_lt_top hd hξ hD hW hV hVc hu hv hs hs').ne
  refine ⟨C * E.toReal, mul_nonneg hC0 ENNReal.toReal_nonneg, fun r hr hr1 z => ?_⟩
  have ht0 : 0 ≤ -Real.log r := neg_nonneg.2 (Real.log_nonpos hr.le hr1)
  have hexp : Real.exp (-(-Real.log r)) = r := by rw [neg_neg, Real.exp_log hr]
  calc ∫⁻ ω, (D (fieldX P W ω)).internal ((fun x => r • x + z) '' V) (r • u + z) (r • v + z) ^ s ∂P
      = ∫⁻ ω, ((D (fieldX P W ω)).affine (Real.exp (-(-Real.log r))) (Real.exp_pos _).ne' z).internal V u v ^ s
          ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [HigherDimLQGMetric.ContMetric.internal_affine, hexp]
    _ ≤ ENNReal.ofReal (C * Real.exp (-(-Real.log r * chi ξ Q s))) * E := hC (-Real.log r) ht0 z
    _ = ENNReal.ofReal (C * E.toReal * r ^ chi ξ Q s) := by
        rw [← ENNReal.ofReal_toReal hE, ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal
          ENNReal.toReal_nonneg, Real.rpow_def_of_pos hr]
        congr 1
        rw [show -(-Real.log r * chi ξ Q s) = Real.log r * chi ξ Q s by ring]
        ring

/-- Internal distances of `D_X` on open sets are a.e.-measurable (they agree a.s. with HDM's Borel chain formula). -/
theorem aemeasurable_internal_fieldX [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ Q D) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    (hW : IsWhiteNoise P W) {V : Set (Rd d)} (hV : IsOpen V) (a b : Rd d) :
    AEMeasurable (fun ω => (D (fieldX P W ω)).internal V a b) P :=
  ((HigherDimLQGMetric.ContMetric.measurable_chainInf V).comp
      (f := fun ω => (D (fieldX P W ω), a, b))
      ((hD.measurable.comp (MinkowskiContent.Field.measurable_fieldX hW)).prodMk measurable_const)).aemeasurable.congr
    ((MinkowskiContent.Field.ae_isLength_fieldX hD hW).mono fun ω hω =>
      ((D (fieldX P W ω)).internal_eq_chainInf hω hV a b).symm)

/-! ## The covering exponent (A4.9) -/

/-- **`χ(Δ) = d`** for `Q = d/γ + γ/2` and `Δ = γ/ξ`. -/
theorem chi_div_eq (d : ℕ) {γ ξ : ℝ} (hγ : γ ≠ 0) (hξ : ξ ≠ 0) :
    chi ξ ((d : ℝ) / γ + γ / 2) (γ / ξ) = d := by
  unfold chi
  field_simp
  ring

/-- `χ′(s) = ξQ − ξ²s`. -/
theorem hasDerivAt_chi (ξ Q s : ℝ) : HasDerivAt (fun s => chi ξ Q s) (ξ * Q - ξ ^ 2 * s) s := by
  have h3 : HasDerivAt (fun x => ξ * Q * x - ξ ^ 2 * x ^ 2 / 2)
      (ξ * Q * 1 - ξ ^ 2 * (((2 : ℕ) : ℝ) * s ^ (2 - 1)) / 2) s :=
    ((hasDerivAt_id s).const_mul (ξ * Q)).sub (((hasDerivAt_pow 2 s).const_mul (ξ ^ 2)).div_const 2)
  exact h3.congr_deriv (by norm_num; ring)

/-- **`χ′(Δ) = ξ(Q − γ) = ξδ`** at `Δ = γ/ξ`. -/
theorem deriv_chi_div (ξ Q γ : ℝ) (hξ : ξ ≠ 0) : ξ * Q - ξ ^ 2 * (γ / ξ) = ξ * (Q - γ) := by
  field_simp

/-- **`χ′(Δ) = ξδ`** as a derivative statement: `HasDerivAt χ (ξ(Q − γ)) (γ/ξ)`. -/
theorem hasDerivAt_chi_div (ξ Q γ : ℝ) (hξ : ξ ≠ 0) :
    HasDerivAt (fun s => chi ξ Q s) (ξ * (Q - γ)) (γ / ξ) := by
  rw [← deriv_chi_div ξ Q γ hξ]
  exact hasDerivAt_chi ξ Q (γ / ξ)

/-- **Factorization of `χ − d`** (part B's F0 (ii)): for `Q = d/γ + γ/2`, `Δ = γ/ξ` and `q⁺ = 2Q/ξ − Δ`,
`χ(q) − d = −(ξ²/2)(q − Δ)(q − q⁺)`. -/
theorem chi_sub_eq (d : ℕ) {γ ξ : ℝ} (hγ : γ ≠ 0) (hξ : ξ ≠ 0) (q : ℝ) :
    chi ξ ((d : ℝ) / γ + γ / 2) q - d =
      -(ξ ^ 2 / 2) * (q - γ / ξ) * (q - (2 * ((d : ℝ) / γ + γ / 2) / ξ - γ / ξ)) := by
  unfold chi
  field_simp
  ring

/-- **`χ > d` on `(Δ, q⁺)`** (part B's F0 (ii)). -/
theorem lt_chi_of_mem (d : ℕ) {γ ξ q : ℝ} (hγ : γ ≠ 0) (hξ : ξ ≠ 0) (h1 : γ / ξ < q)
    (h2 : q < 2 * ((d : ℝ) / γ + γ / 2) / ξ - γ / ξ) : (d : ℝ) < chi ξ ((d : ℝ) / γ + γ / 2) q := by
  have h := chi_sub_eq d hγ hξ q
  have hξ2 : 0 < ξ ^ 2 / 2 := by positivity
  have : 0 < -(ξ ^ 2 / 2) * (q - γ / ξ) * (q - (2 * ((d : ℝ) / γ + γ / 2) / ξ - γ / ξ)) := by
    have ha : 0 < q - γ / ξ := sub_pos.2 h1
    have hb : q - (2 * ((d : ℝ) / γ + γ / 2) / ξ - γ / ξ) < 0 := sub_neg.2 h2
    nlinarith [mul_pos hξ2 ha]
  linarith

/-- `δ = Q − γ = d/γ − γ/2 ≥ 0` when `γ² ≤ 2d`. -/
theorem sub_gamma_nonneg {γ : ℝ} (hγ : 0 < γ) (h : γ ^ 2 ≤ 2 * d) : 0 ≤ (d : ℝ) / γ + γ / 2 - γ := by
  have e : (d : ℝ) / γ + γ / 2 - γ = (2 * d - γ ^ 2) / (2 * γ) := by field_simp; ring
  rw [e]
  exact div_nonneg (by linarith) (by positivity)

/-- `δ = Q − γ > 0` in the subcritical regime `γ < √(2d)`. -/
theorem sub_gamma_pos {γ : ℝ} (hγ : 0 < γ) (h : γ < Real.sqrt (2 * d)) : 0 < (d : ℝ) / γ + γ / 2 - γ := by
  have h2 : γ ^ 2 < 2 * d := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * d by positivity)
    nlinarith [Real.sqrt_nonneg (2 * (d : ℝ))]
  have e : (d : ℝ) / γ + γ / 2 - γ = (2 * d - γ ^ 2) / (2 * γ) := by field_simp; ring
  rw [e]
  exact div_pos (by linarith) (by positivity)

/-- **`Δ < 2Q/ξ`** for `Q = d/γ + γ/2` (`d ≥ 1`, `γ, ξ > 0`). -/
theorem div_lt_two_mul_div (hd : 0 < d) {γ ξ : ℝ} (hγ : 0 < γ) (hξ : 0 < ξ) :
    γ / ξ < 2 * ((d : ℝ) / γ + γ / 2) / ξ := by
  rw [div_lt_div_iff_of_pos_right hξ]
  have : 0 < (d : ℝ) / γ := div_pos (by exact_mod_cast hd) hγ
  linarith

/-- `(Σ_{i<n} aᵢ)^p ≤ Σ_{i<n} aᵢ^p` for `0 < p ≤ 1`. -/
theorem rpow_sum_range_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (a : ℕ → ℝ≥0∞) (n : ℕ) :
    (∑ i ∈ Finset.range n, a i) ^ p ≤ ∑ i ∈ Finset.range n, a i ^ p := by
  induction n with
  | zero => simp [ENNReal.zero_rpow_of_pos hp0]
  | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      exact (ENNReal.rpow_add_le_add_rpow _ _ hp0.le hp1).trans (add_le_add ih le_rfl)

/-- The triangle inequality along a finite chain, for `D(·,·; ℝ^d)`. -/
theorem internal_univ_le_sum_range (D : ContMetric d) (x : ℕ → Rd d) (n : ℕ) :
    D.internal univ (x 0) (x n) ≤ ∑ i ∈ Finset.range n, D.internal univ (x i) (x (i + 1)) := by
  induction n with
  | zero => simp [D.internal_self (mem_univ (x 0))]
  | succ n ih =>
      rw [Finset.sum_range_succ]
      exact (D.internal_triangle univ _ _ _).trans (add_le_add ih le_rfl)

/-- **`Δ > 1`** (blueprint A4.9): if a strong metric exists at `(ξ, Q)` with `Q = d/γ + γ/2`, `d ≥ 2`, `γ, ξ > 0`, then
`γ/ξ > 1`. -/
theorem one_lt_gamma_div_xi (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hξ : 0 < ξ) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D) : 1 < γ / ξ := by
  have : NeZero d := ⟨by omega⟩
  by_contra hle
  push Not at hle
  set Δ : ℝ := γ / ξ with hΔdef
  set Q : ℝ := (d : ℝ) / γ + γ / 2 with hQdef
  have hΔ0 : 0 < Δ := div_pos hγ hξ
  have hΔQ : Δ < 2 * Q / ξ := div_lt_two_mul_div (by omega) hγ hξ
  have hχ : chi ξ Q Δ = d := chi_div_eq d hγ.ne' hξ.ne'
  have hW : IsWhiteNoise LQGDimension.ExistAsm.stdP (ConformalDimension.Field.stdWN d) :=
    ConformalDimension.Field.isWhiteNoise_stdWN
  have hP := hW.isProbabilityMeasure
  set P := LQGDimension.ExistAsm.stdP with hPdef
  set W := ConformalDimension.Field.stdWN d with hWdef
  set e : Rd d := EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ) with hedef
  have he : ‖e‖ = 1 := by simp [hedef]
  have he0 : (0 : Rd d) ≠ e := fun h => by
    have := congrArg norm h
    rw [norm_zero, he] at this
    norm_num at this
  obtain ⟨C, hC0, hC⟩ := exists_lintegral_internal_scale_le hd hξ hD hW (V := ball (0 : Rd d) 2) isOpen_ball
    (isConnected_ball (by norm_num)) isBounded_ball (u := 0) (v := e) (mem_ball_self (by norm_num))
    (by rw [mem_ball, dist_zero_right, he]; norm_num) hΔ0 hΔQ
  set F : (ℕ → ℝ) → ℝ≥0∞ := fun ω => ENNReal.ofReal ((D (fieldX P W ω)).1 (0, e)) with hFdef
  have hFm : Measurable F :=
    (MinkowskiContent.Coarse.measurable_ofReal_apply 0 e).comp
      (hD.measurable.comp (MinkowskiContent.Field.measurable_fieldX hW))
  have hFpos : ∀ ω, 0 < F ω ^ Δ := fun ω =>
    ENNReal.rpow_pos (ENNReal.ofReal_pos.2 ((D (fieldX P W ω)).apply_pos he0)) ENNReal.ofReal_ne_top
  have hEpos : 0 < ∫⁻ ω, F ω ^ Δ ∂P := by
    rw [lintegral_pos_iff_support (hFm.pow_const Δ)]
    have hsupp : Function.support (fun ω => F ω ^ Δ) = univ :=
      eq_univ_of_forall fun ω => (hFpos ω).ne'
    rw [hsupp, measure_univ]
    exact one_pos
  -- splitting `[0, e]` into `m` steps
  have hbound : ∀ m : ℕ, 1 ≤ m → ∫⁻ ω, F ω ^ Δ ∂P ≤ ENNReal.ofReal (C / m) := by
    intro m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    set r : ℝ := 1 / m with hrdef
    have hr : 0 < r := by positivity
    have hr1 : r ≤ 1 := by rw [hrdef, div_le_one hm0]; exact_mod_cast hm
    set x : ℕ → Rd d := fun i => ((i : ℝ) / m) • e with hxdef
    have hx0 : x 0 = 0 := by simp [hxdef]
    have hxm : x m = e := by simp only [hxdef]; rw [div_self hm0.ne', one_smul]
    have hxs : ∀ i, x (i + 1) = r • e + x i := fun i => by
      simp only [hxdef, hrdef]
      rw [← add_smul]
      congr 1
      push_cast
      ring
    have hx0' : ∀ i, x i = r • (0 : Rd d) + x i := fun i => by rw [smul_zero, zero_add]
    have hpt : ∀ ω, F ω ^ Δ ≤ ∑ i ∈ Finset.range m,
        (D (fieldX P W ω)).internal ((fun y => r • y + x i) '' ball 0 2) (r • 0 + x i) (r • e + x i) ^ Δ := by
      intro ω
      have h1 : F ω ≤ ∑ i ∈ Finset.range m,
          (D (fieldX P W ω)).internal ((fun y => r • y + x i) '' ball 0 2) (r • 0 + x i) (r • e + x i) := by
        calc F ω ≤ (D (fieldX P W ω)).internal univ (x 0) (x m) := by
              rw [hx0, hxm]; exact (D (fieldX P W ω)).ofReal_le_internal univ 0 e
          _ ≤ ∑ i ∈ Finset.range m, (D (fieldX P W ω)).internal univ (x i) (x (i + 1)) :=
              internal_univ_le_sum_range _ x m
          _ ≤ _ := Finset.sum_le_sum fun i _ => by
              rw [← hx0' i, ← hxs i]
              exact (D (fieldX P W ω)).internal_anti (subset_univ _) _ _
      exact (ENNReal.rpow_le_rpow h1 hΔ0.le).trans (rpow_sum_range_le hΔ0 hle _ m)
    calc ∫⁻ ω, F ω ^ Δ ∂P
        ≤ ∫⁻ ω, ∑ i ∈ Finset.range m, (D (fieldX P W ω)).internal ((fun y => r • y + x i) '' ball 0 2)
            (r • 0 + x i) (r • e + x i) ^ Δ ∂P := lintegral_mono hpt
      _ = ∑ i ∈ Finset.range m, ∫⁻ ω, (D (fieldX P W ω)).internal ((fun y => r • y + x i) '' ball 0 2)
            (r • 0 + x i) (r • e + x i) ^ Δ ∂P :=
          lintegral_finsetSum' _ fun i _ => (aemeasurable_internal_fieldX hD hW
            (MinkowskiContent.Field.isOpen_image_affine hr.ne' (x i) isOpen_ball) _ _).pow_const Δ
      _ ≤ ∑ _i ∈ Finset.range m, ENNReal.ofReal (C * r ^ chi ξ Q Δ) :=
          Finset.sum_le_sum fun i _ => hC r hr hr1 (x i)
      _ = ENNReal.ofReal (m * (C * r ^ (d : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hχ, ENNReal.ofReal_mul hm0.le,
            ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (C / m) := by
          apply ENNReal.ofReal_le_ofReal
          rw [Real.rpow_natCast]
          have h2 : r ^ d ≤ r ^ 2 := pow_le_pow_of_le_one hr.le hr1 hd
          calc (m : ℝ) * (C * r ^ d) ≤ m * (C * r ^ 2) := by gcongr
            _ = C / m := by rw [hrdef]; field_simp
  -- contradiction
  set E := ∫⁻ ω, F ω ^ Δ ∂P with hEdef
  have hEtop : E ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound 1 le_rfl)
  have hEr : 0 < E.toReal := ENNReal.toReal_pos hEpos.ne' hEtop
  obtain ⟨m, hm⟩ := exists_nat_gt (C / E.toReal)
  have hlt : C / ((m + 1 : ℕ) : ℝ) < E.toReal := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hEr] at hm
    push_cast
    nlinarith
  have h := (hbound (m + 1) (by omega)).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 hlt)
  rw [ENNReal.ofReal_toReal hEtop] at h
  exact lt_irrefl _ h

end MinkowskiContent.Moments
