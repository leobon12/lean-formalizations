import SmallParameterAllDim.G.Lower.Isonormal
import GaussianLQG.Probability.Gaussian

/-!
# G (9.6): the maximum-likelihood bound (packet G2-P9h of PLAN-G)

G §9, proof of Proposition 9.1, Step 4 (p. 29) uses `E sup_{|b| ≤ 1} L_b ≤ C_d` (9.6) for the Cameron–Martin likelihoods
`L_b = exp(W(f_{b,R}) − ½‖f_{b,R}‖²)` of the bend drifts. Only a *finite* maximum `E max_{k ≤ N} L_{b_k} ≤ C_d`, uniform in
`N` and in the configuration, is used (flaw F9.3 of `blueprint/G2.md`), and that is what is proved here, by a finite dyadic
chaining in exponential form.

Main results (namespace `SmallParameterAllDim.G`):
* `lintegral_max_likelihood_le` (**G2-P9h**): `∃ C > 0` (depending on `d`, `K` only) with
  `∫⁻ max_k ofReal (cmLik hh (g (b k))) ≤ ofReal C` for every whole-space LGF `h` on any probability space, every drift
  family `g` with `IsCMLipFamily g S K` on `S ⊆ B̄(0,1)`, and all `b : Fin N → Rd d` with values in `S`;
  explicit constant `C = exp (chainConst d K) = exp (1 + 6d + 2(10d + 1)K²)` (`lintegral_iSup_fin_cmLik_le`).
* `IsCMLipFamily g S K`: the content of (9.4) (packet G2-P9f, `bendDrift_isCMBounded`, still being proved) at one scale:
  `IsCMBounded (g b) K` and `IsCMBounded (g b − g b') (K ‖b − b'‖)` on `S`. `BendDriftCMBound g S` is PLAN-G's planned
  two-parameter form `∃ C_d R_d, ∀ Q ≥ 1, ∀ R ∈ (0, R_d], IsCMLipFamily (g Q R) S (C_d Q R^{3/2})`, and
  `lintegral_max_likelihood_le_of_bendDrift` is the consumer form (`Q R^{3/2} ≤ κ`).
* `cmY`, `cmLik`: `Y_F` = `cmIsonormal` (G2-P9g) extended by `0` off `cmSpace d`, and `L_F = exp(Y_F − ½ E Y_F²)`;
  `lgf_cameronMartin_cmLik` is G (9.5) in this notation (from `lgf_cameronMartin_isonormal`).
* `lintegral_iSup_exp_abs_le`: the abstract chaining bound — `Y_p` (`p ∈ S ⊆ B̄(0,1) ⊂ ℝ^d`) centred Gaussian with
  `Var Y_p ≤ A²` and `Var(Y_p − Y_q) ≤ A²‖p − q‖²` give `E max_{x ∈ T} exp |Y_x| ≤ exp (chainConst d A)` for finite `T ⊆ S`.

Route. Dyadic cells `dyCell n x = (⌊2ⁿ x_i⌋)_i`, one representative point of `T` per cell (`dyPick`), and a level `L` at
which the cells separate `T` (`exists_dySep`); then `Y_x = Σ_{m ≤ L} Z_{m, c_m(x)}` with `Z_0` the level-0 representative
and `Z_m` the difference of the representatives at levels `m`, `m − 1` (`|p − q|² ≤ 10 d 4^{−m}`), at most `e^{2d(m+2)}`
variables per level. Instead of `Lᵖ` norms and a moment series (G's `‖sup_b |Z_b|‖_p ≤ C_d √p`), the levels are combined by
Jensen for `exp` with weights `w_m = 2^{−(m+1)}` (`exp_wsum_le`) and shifts `a_m = w_m(1 + log D_m) + σ_m²/(2w_m)`, so that
each level contributes `E Σ_c exp((|Z_c| − a_m)/w_m) ≤ 1` (`lintegral_level_le_one`, from the Gaussian moment generating
function) and `E max exp |Y| ≤ exp(Σ a_m)` (`lintegral_iSup_exp_chain`). Finally `L_b ≤ exp |Y_b|`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace SmallParameterAllDim.G

theorem exp_wsum_le {ι : Type*} (s : Finset ι) (w y : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i ≤ 1) :
    Real.exp (∑ i ∈ s, w i * y i) ≤ ∑ i ∈ s, w i * Real.exp (y i) + (1 - ∑ i ∈ s, w i) := by
  classical
  have key := convexOn_exp.map_sum_le (t := Finset.insertNone s)
    (w := fun o => o.elim (1 - ∑ i ∈ s, w i) w) (p := fun o => o.elim 0 y) ?_ ?_ ?_
  · simp only [Finset.sum_insertNone, Option.elim, smul_eq_mul, mul_zero, zero_add,
      Real.exp_zero, mul_one] at key
    linarith
  · intro o ho
    cases o with
    | none => simpa using hw1
    | some i => simpa using hw i (by simpa using ho)
  · simp [Finset.sum_insertNone]
  · intro o _; exact Set.mem_univ _

section Gauss

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

theorem lintegral_exp_mul_abs_le {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P)
    (t : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * |X ω|)) ∂P ≤ ENNReal.ofReal (2 * Real.exp (v * t ^ 2 / 2)) := by
  have h1 := GaussianLQG.integrable_exp_mul_of_hasLaw_gaussianReal hX t
  have h2 := GaussianLQG.integrable_exp_mul_of_hasLaw_gaussianReal hX (-t)
  have hpt : ∀ ω, Real.exp (t * |X ω|) ≤ Real.exp (t * X ω) + Real.exp ((-t) * X ω) := by
    intro ω
    rcases abs_cases (X ω) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; linarith [Real.exp_pos ((-t) * X ω)]
    · rw [h, neg_mul_comm]; linarith [Real.exp_pos (t * X ω)]
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (t * |X ω|)) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω) + Real.exp ((-t) * X ω)) ∂P :=
        lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hpt ω)
    _ = ENNReal.ofReal (∫ ω, Real.exp (t * X ω) + Real.exp ((-t) * X ω) ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal (h1.add h2)
          (Eventually.of_forall fun ω => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).symm
    _ = ENNReal.ofReal (2 * Real.exp (v * t ^ 2 / 2)) := by
        rw [integral_add h1 h2, GaussianLQG.integral_exp_mul_of_hasLaw_gaussianReal hX,
          GaussianLQG.integral_exp_mul_of_hasLaw_gaussianReal hX, neg_sq]
        ring_nf

/-- One chaining level: `E Σ_{c ∈ I} exp((|Z_c| − a)/w) ≤ 1` for `a = w (1 + log D) + σ²/(2w)`, `#I ≤ D`. -/
theorem lintegral_level_le_one {κ : Type*} (I : Finset κ) (Z : κ → Ω → ℝ) {s w D : ℝ}
    (hZ : ∀ c ∈ I, ∃ v : ℝ≥0, (v : ℝ) ≤ s ∧ HasLaw (Z c) (gaussianReal 0 v) P)
    (hw : 0 < w) (hD : 0 < D) (hI : (I.card : ℝ) ≤ D) :
    ∫⁻ ω, ∑ c ∈ I, ENNReal.ofReal
        (Real.exp ((|Z c ω| - (w * (1 + Real.log D) + s / (2 * w))) / w)) ∂P ≤ 1 := by
  set a := w * (1 + Real.log D) + s / (2 * w) with ha
  have hterm : ∀ c ∈ I, ∫⁻ ω, ENNReal.ofReal (Real.exp ((|Z c ω| - a) / w)) ∂P ≤
      ENNReal.ofReal (2 / (Real.exp 1 * D)) := by
    intro c hc
    obtain ⟨v, hvs, hZc⟩ := hZ c hc
    have hsplit : ∀ ω, Real.exp ((|Z c ω| - a) / w) =
        Real.exp (-(a / w)) * Real.exp (w⁻¹ * |Z c ω|) := by
      intro ω; rw [← Real.exp_add]; congr 1; field_simp; ring
    simp_rw [hsplit, ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal (Real.exp (-(a / w))) * ∫⁻ ω, ENNReal.ofReal (Real.exp (w⁻¹ * |Z c ω|)) ∂P
        ≤ ENNReal.ofReal (Real.exp (-(a / w))) * ENNReal.ofReal (2 * Real.exp (v * w⁻¹ ^ 2 / 2)) :=
          by gcongr; exact lintegral_exp_mul_abs_le hZc _
      _ = ENNReal.ofReal (Real.exp (-(a / w)) * (2 * Real.exp (v * w⁻¹ ^ 2 / 2))) :=
          (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
      _ ≤ ENNReal.ofReal (2 / (Real.exp 1 * D)) := by
          apply ENNReal.ofReal_le_ofReal
          have e1 : Real.exp (-(a / w)) * (2 * Real.exp (v * w⁻¹ ^ 2 / 2)) =
              2 * Real.exp (-(a / w) + v * w⁻¹ ^ 2 / 2) := by
            rw [Real.exp_add]; ring
          have e2 : 2 / (Real.exp 1 * D) = 2 * Real.exp (-(1 + Real.log D)) := by
            rw [Real.exp_neg, Real.exp_add, Real.exp_log hD]; field_simp
          rw [e1, e2]
          gcongr
          have : (v : ℝ) * w⁻¹ ^ 2 / 2 ≤ s * w⁻¹ ^ 2 / 2 := by gcongr
          have ew : a / w = (1 + Real.log D) + s * w⁻¹ ^ 2 / 2 := by
            rw [ha]; field_simp
          linarith
  rw [lintegral_finsetSum' _ fun c hc => ?_]
  swap
  · obtain ⟨v, -, hZc⟩ := hZ c hc
    exact (Real.measurable_exp.comp_aemeasurable
      (((continuous_abs.measurable.comp_aemeasurable hZc.aemeasurable).sub_const a).div_const w)).ennreal_ofReal
  calc ∑ c ∈ I, ∫⁻ ω, ENNReal.ofReal (Real.exp ((|Z c ω| - a) / w)) ∂P
      ≤ ∑ c ∈ I, ENNReal.ofReal (2 / (Real.exp 1 * D)) := Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (I.card * (2 / (Real.exp 1 * D))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal 1 := by
        apply ENNReal.ofReal_le_ofReal
        have he : 2 < Real.exp 1 := by
          have := Real.add_one_lt_exp (x := 1) one_ne_zero; linarith
        rw [mul_div_assoc', div_le_one (by positivity)]
        nlinarith [Real.exp_pos 1]
    _ = 1 := ENNReal.ofReal_one


/-- **Generic chaining in exponential form.** If every `|X_k|` is bounded by a sum over levels `m ≤ L` of `|Z_{m,c}|`
with `c ∈ I_m`, and each level satisfies `E Σ_{c ∈ I_m} exp((|Z_{m,c}| − a_m)/w_m) ≤ 1` with weights `w_m > 0`,
`Σ w_m ≤ 1`, then `E sup_k exp |X_k| ≤ exp (Σ a_m)`. -/
theorem lintegral_iSup_exp_chain [IsProbabilityMeasure P] {ι κ : Type*} (L : ℕ) (I : ℕ → Finset κ)
    (Z : ℕ → κ → Ω → ℝ) (a w : ℕ → ℝ) (hw : ∀ m, 0 < w m)
    (hw1 : ∑ m ∈ Finset.range (L + 1), w m ≤ 1)
    (hmeas : ∀ m ∈ Finset.range (L + 1), ∀ c ∈ I m, AEMeasurable (Z m c) P)
    (hlev : ∀ m ∈ Finset.range (L + 1),
      ∫⁻ ω, ∑ c ∈ I m, ENNReal.ofReal (Real.exp ((|Z m c ω| - a m) / w m)) ∂P ≤ 1)
    (X : ι → Ω → ℝ) (cidx : ℕ → ι → κ) (hc : ∀ m ∈ Finset.range (L + 1), ∀ k, cidx m k ∈ I m)
    (hX : ∀ k ω, |X k ω| ≤ ∑ m ∈ Finset.range (L + 1), |Z m (cidx m k) ω|) :
    ∫⁻ ω, ⨆ k, ENNReal.ofReal (Real.exp |X k ω|) ∂P ≤
      ENNReal.ofReal (Real.exp (∑ m ∈ Finset.range (L + 1), a m)) := by
  set s := Finset.range (L + 1)
  set A := ∑ m ∈ s, a m
  set W := ∑ m ∈ s, w m
  let G : ℕ → Ω → ℝ := fun m ω => ∑ c ∈ I m, Real.exp ((|Z m c ω| - a m) / w m)
  have hG0 : ∀ m ω, 0 ≤ G m ω := fun m ω => Finset.sum_nonneg fun c _ => (Real.exp_pos _).le
  -- real pointwise bound, uniform in `k`
  have hpt : ∀ k ω, Real.exp |X k ω| ≤ Real.exp A * (∑ m ∈ s, w m * G m ω + (1 - W)) := by
    intro k ω
    set y : ℕ → ℝ := fun m => (|Z m (cidx m k) ω| - a m) / w m
    have hsum : ∑ m ∈ s, |Z m (cidx m k) ω| = A + ∑ m ∈ s, w m * y m := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [y]; field_simp [(hw m).ne']; ring
    have hy : ∀ m ∈ s, Real.exp (y m) ≤ G m ω := fun m hm =>
      Finset.single_le_sum (f := fun c => Real.exp ((|Z m c ω| - a m) / w m))
        (fun c _ => (Real.exp_pos _).le) (hc m hm k)
    calc Real.exp |X k ω| ≤ Real.exp (A + ∑ m ∈ s, w m * y m) := by
          rw [← hsum]; exact Real.exp_le_exp.2 (hX k ω)
      _ = Real.exp A * Real.exp (∑ m ∈ s, w m * y m) := Real.exp_add _ _
      _ ≤ Real.exp A * (∑ m ∈ s, w m * Real.exp (y m) + (1 - W)) := by
          gcongr; exact exp_wsum_le s w y (fun m _ => (hw m).le) hw1
      _ ≤ Real.exp A * (∑ m ∈ s, w m * G m ω + (1 - W)) := by
          gcongr with m hm
          · exact (hw m).le
          · exact hy m hm
  -- the ENNReal majorant
  let H : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp A) *
    (∑ m ∈ s, ENNReal.ofReal (w m) *
      ∑ c ∈ I m, ENNReal.ofReal (Real.exp ((|Z m c ω| - a m) / w m)) + ENNReal.ofReal (1 - W))
  have hW : 0 ≤ 1 - W := sub_nonneg.2 hw1
  have hH : ∀ ω, ENNReal.ofReal (Real.exp A * (∑ m ∈ s, w m * G m ω + (1 - W))) = H ω := by
    intro ω
    simp only [H]
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_add (Finset.sum_nonneg fun m _ => mul_nonneg (hw m).le (hG0 m ω)) hW,
      ENNReal.ofReal_sum_of_nonneg fun m _ => mul_nonneg (hw m).le (hG0 m ω)]
    congr 2
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ENNReal.ofReal_mul (hw m).le,
      ENNReal.ofReal_sum_of_nonneg fun c _ => (Real.exp_pos _).le]
  have hle : ∀ ω, ⨆ k, ENNReal.ofReal (Real.exp |X k ω|) ≤ H ω := fun ω =>
    iSup_le fun k => (ENNReal.ofReal_le_ofReal (hpt k ω)).trans (hH ω).le
  have hmeasG : ∀ m ∈ s, AEMeasurable (fun ω => ENNReal.ofReal (w m) *
      ∑ c ∈ I m, ENNReal.ofReal (Real.exp ((|Z m c ω| - a m) / w m))) P := by
    intro m hm
    refine aemeasurable_const.mul (Finset.aemeasurable_fun_sum _ fun c hc => ?_)
    exact (Real.measurable_exp.comp_aemeasurable
      (((continuous_abs.measurable.comp_aemeasurable (hmeas m hm c hc)).sub_const _).div_const
        _)).ennreal_ofReal
  calc ∫⁻ ω, ⨆ k, ENNReal.ofReal (Real.exp |X k ω|) ∂P ≤ ∫⁻ ω, H ω ∂P := lintegral_mono hle
    _ = ENNReal.ofReal (Real.exp A) * (∑ m ∈ s, ENNReal.ofReal (w m) *
          ∫⁻ ω, ∑ c ∈ I m, ENNReal.ofReal (Real.exp ((|Z m c ω| - a m) / w m)) ∂P +
          ENNReal.ofReal (1 - W)) := by
        simp only [H]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_finsetSum' _ hmeasG]
        congr 2
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (Real.exp A) * (∑ m ∈ s, ENNReal.ofReal (w m) * 1 + ENNReal.ofReal (1 - W)) := by
        gcongr with m hm
        exact hlev m hm
    _ = ENNReal.ofReal (Real.exp A) := by
        simp only [mul_one]
        rw [← ENNReal.ofReal_sum_of_nonneg fun m _ => (hw m).le, ← ENNReal.ofReal_add
          (Finset.sum_nonneg fun m _ => (hw m).le) hW]
        simp [W]

end Gauss


section Dyadic

open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The dyadic cell of `x` at level `n`: the integer parts of `2ⁿ x_i`. -/
def dyCell (n : ℕ) (x : Rd d) : Fin d → ℤ := fun i => ⌊(2 : ℝ) ^ n * x i⌋

theorem abs_sub_lt_of_dyCell_eq {n : ℕ} {x y : Rd d} (h : dyCell n x = dyCell n y) (i : Fin d) :
    |x i - y i| < (1 / 2 : ℝ) ^ n := by
  have hi : ⌊(2 : ℝ) ^ n * x i⌋ = ⌊(2 : ℝ) ^ n * y i⌋ := congrFun h i
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor hi
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity)] at h1
  rw [one_div_pow, lt_div_iff₀ (by positivity)]
  linarith [mul_comm ((2 : ℝ) ^ n) |x i - y i|]

theorem norm_sub_sq_le_of_dyCell_eq {n : ℕ} {x y : Rd d} (h : dyCell n x = dyCell n y) :
    ‖x - y‖ ^ 2 ≤ d * ((1 / 2 : ℝ) ^ n) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  calc ∑ i, ‖(x - y) i‖ ^ 2 ≤ ∑ _i : Fin d, ((1 / 2 : ℝ) ^ n) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Real.norm_eq_abs, PiLp.sub_apply]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_lt_of_dyCell_eq h i).le 2
    _ = d * ((1 / 2 : ℝ) ^ n) ^ 2 := by simp

/-- The box of cells of the closed unit ball at level `n`. -/
def dyBox (d n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-((2 : ℤ) ^ n)) ((2 : ℤ) ^ n)

theorem dyCell_mem_dyBox {n : ℕ} {x : Rd d} (hx : ‖x‖ ≤ 1) : dyCell n x ∈ dyBox d n := by
  rw [dyBox, Fintype.mem_piFinset]
  intro i
  have hxi : |x i| ≤ 1 := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i : |x i| ≤ ‖x‖).trans hx
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hlo : -(2 : ℝ) ^ n ≤ 2 ^ n * x i := by nlinarith [neg_abs_le (x i)]
  have hhi : (2 : ℝ) ^ n * x i ≤ 2 ^ n := by nlinarith [le_abs_self (x i)]
  rw [Finset.mem_Icc]
  constructor
  · rw [dyCell, Int.le_floor]; push_cast; exact hlo
  · rw [dyCell]
    have := Int.floor_le ((2 : ℝ) ^ n * x i)
    have h3 : ((⌊(2 : ℝ) ^ n * x i⌋ : ℤ) : ℝ) ≤ ((2 ^ n : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast h3

theorem card_dyBox_le (d n : ℕ) : (dyBox d n).card ≤ 2 ^ ((n + 2) * d) := by
  rw [dyBox, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    pow_mul]
  apply Nat.pow_le_pow_left
  rw [Int.card_Icc, Int.toNat_le]
  push_cast
  have : (1 : ℤ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  rw [pow_add]
  nlinarith

/-- A point of `T` in the cell `c` (if there is one). -/
def dyPick (T : Finset (Rd d)) (n : ℕ) (c : Fin d → ℤ) : Rd d :=
  if h : ∃ x ∈ T, dyCell n x = c then h.choose else 0

theorem dyPick_spec {T : Finset (Rd d)} (n : ℕ) {x : Rd d} (hx : x ∈ T) :
    dyPick T n (dyCell n x) ∈ T ∧ dyCell n (dyPick T n (dyCell n x)) = dyCell n x := by
  have h : ∃ y ∈ T, dyCell n y = dyCell n x := ⟨x, hx, rfl⟩
  simp only [dyPick, h, ↓reduceDIte]
  exact h.choose_spec

/-- A level at which the cells separate the points of `T`. -/
theorem exists_dySep (T : Finset (Rd d)) :
    ∃ L : ℕ, ∀ x ∈ T, ∀ y ∈ T, dyCell L x = dyCell L y → x = y := by
  have ht : Tendsto (fun n : ℕ => (d : ℝ) * ((1 / 2 : ℝ) ^ n) ^ 2) atTop (nhds 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    simpa using (h0.pow 2).const_mul (d : ℝ)
  have hev : ∀ᶠ n in atTop, ∀ p ∈ T ×ˢ T, p.1 ≠ p.2 →
      (d : ℝ) * ((1 / 2 : ℝ) ^ n) ^ 2 < ‖p.1 - p.2‖ ^ 2 := by
    rw [Filter.eventually_all_finset]
    intro p _
    by_cases hp : p.1 = p.2
    · exact Eventually.of_forall fun _ h => absurd hp h
    · have hpos : 0 < ‖p.1 - p.2‖ ^ 2 := by
        have : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hp)
        positivity
      exact (ht.eventually (gt_mem_nhds hpos)).mono fun n hn _ => hn
  obtain ⟨L, hL⟩ := hev.exists
  refine ⟨L, fun x hx y hy hxy => ?_⟩
  by_contra hne
  have h1 := hL (x, y) (Finset.mk_mem_product hx hy) hne
  have h2 := norm_sub_sq_le_of_dyCell_eq hxy
  exact absurd h2 (not_le.2 h1)

end Dyadic


section Chain

open HigherDimLFPP (Rd)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}

/-- The constant of the chaining bound: `E sup exp |Y| ≤ exp (chainConst d A)`. -/
def chainConst (d : ℕ) (A : ℝ) : ℝ := 1 + 6 * d + 2 * (10 * d + 1) * A ^ 2

theorem sum_range_half_le (n : ℕ) : ∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ (m + 1) ≤ 1 := by
  have h := sum_geometric_two_le n
  have e : ∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ (m + 1) = (1 / 2) * ∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ m := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
  rw [e]; linarith

theorem sum_range_mul_half_eq (n : ℕ) :
    ∑ m ∈ Finset.range n, ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ (m + 1) = 3 - ((n : ℝ) + 3) * (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    rw [pow_succ]
    ring

theorem sum_range_mul_half_le (n : ℕ) :
    ∑ m ∈ Finset.range n, ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ (m + 1) ≤ 3 := by
  rw [sum_range_mul_half_eq]
  have : 0 ≤ ((n : ℝ) + 3) * (1 / 2 : ℝ) ^ n := by positivity
  linarith

/-- **Gaussian chaining on the unit ball of `ℝ^d`** (G (9.6) in the finite form of flaw F9.3). Let `Y_p` (`p ∈ S`,
`S` in the closed unit ball) be centred Gaussian with `Var Y_p ≤ A²`, and let every increment `Y_p − Y_q` be centred
Gaussian with `Var(Y_p − Y_q) ≤ A² ‖p − q‖²`. Then for every finite `T ⊆ S`,
`E max_{x ∈ T} exp |Y_x| ≤ exp (1 + 6d + 2(10d + 1)A²)`, uniformly in `T`. -/
theorem lintegral_iSup_exp_abs_le [IsProbabilityMeasure P] {A : ℝ} {S : Set (Rd d)}
    (hS : S ⊆ Metric.closedBall 0 1) (Y : Rd d → Ω → ℝ)
    (h0 : ∀ p ∈ S, ∃ v : ℝ≥0, (v : ℝ) ≤ A ^ 2 ∧ HasLaw (Y p) (gaussianReal 0 v) P)
    (h1 : ∀ p ∈ S, ∀ q ∈ S, ∃ v : ℝ≥0, (v : ℝ) ≤ A ^ 2 * ‖p - q‖ ^ 2 ∧
      HasLaw (fun ω => Y p ω - Y q ω) (gaussianReal 0 v) P)
    (T : Finset (Rd d)) (hT : ∀ x ∈ T, x ∈ S) :
    ∫⁻ ω, ⨆ x : T, ENNReal.ofReal (Real.exp |Y x ω|) ∂P ≤
      ENNReal.ofReal (Real.exp (chainConst d A)) := by
  obtain ⟨L, hL⟩ := exists_dySep T
  -- the chaining data
  let I : ℕ → Finset ((Fin d → ℤ) × (Fin d → ℤ)) := fun m =>
    T.image fun x => (dyCell m x, dyCell (m - 1) x)
  let Z : ℕ → ((Fin d → ℤ) × (Fin d → ℤ)) → Ω → ℝ := fun m c =>
    if m = 0 then Y (dyPick T 0 c.1) else fun ω => Y (dyPick T m c.1) ω - Y (dyPick T (m - 1) c.2) ω
  let w : ℕ → ℝ := fun m => (1 / 2 : ℝ) ^ (m + 1)
  let sv : ℕ → ℝ := fun m => (10 * d + 1) * A ^ 2 * ((1 / 2 : ℝ) ^ m) ^ 2
  let D : ℕ → ℝ := fun m => Real.exp (2 * d * ((m : ℝ) + 2))
  let a : ℕ → ℝ := fun m => w m * (1 + Real.log (D m)) + sv m / (2 * w m)
  let cidx : ℕ → T → (Fin d → ℤ) × (Fin d → ℤ) := fun m x => (dyCell m x.1, dyCell (m - 1) x.1)
  have hw : ∀ m, 0 < w m := fun m => by positivity
  -- the Gaussian law of each chaining variable
  have hlaw : ∀ m, ∀ c ∈ I m, ∃ v : ℝ≥0, (v : ℝ) ≤ sv m ∧ HasLaw (Z m c) (gaussianReal 0 v) P := by
    intro m c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨hp1, hp2⟩ := dyPick_spec (T := T) m hx
    by_cases hm : m = 0
    · subst hm
      obtain ⟨v, hv, hlv⟩ := h0 _ (hT _ hp1)
      refine ⟨v, ?_, by simpa [Z] using hlv⟩
      have : A ^ 2 ≤ sv 0 := by
        simp only [sv, pow_zero, one_pow, mul_one]
        nlinarith [sq_nonneg A, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
      linarith
    · obtain ⟨hq1, hq2⟩ := dyPick_spec (T := T) (m - 1) hx
      obtain ⟨v, hv, hlv⟩ := h1 _ (hT _ hp1) _ (hT _ hq1)
      refine ⟨v, hv.trans ?_, by simpa [Z, hm] using hlv⟩
      set p := dyPick T m (dyCell m x)
      set q := dyPick T (m - 1) (dyCell (m - 1) x)
      have e1 := norm_sub_sq_le_of_dyCell_eq hp2
      have e2 := norm_sub_sq_le_of_dyCell_eq hq2
      have hm1 : (1 / 2 : ℝ) ^ (m - 1) = 2 * (1 / 2 : ℝ) ^ m := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
        simp only [Nat.succ_sub_one, pow_succ]; ring
      rw [hm1] at e2
      have htri : ‖p - q‖ ^ 2 ≤ 2 * ‖p - x‖ ^ 2 + 2 * ‖q - x‖ ^ 2 := by
        have : ‖p - q‖ ≤ ‖p - x‖ + ‖q - x‖ := by
          calc ‖p - q‖ = ‖(p - x) - (q - x)‖ := by congr 1; abel
            _ ≤ ‖p - x‖ + ‖q - x‖ := norm_sub_le _ _
        have h2 := pow_le_pow_left₀ (norm_nonneg _) this 2
        nlinarith [sq_nonneg (‖p - x‖ - ‖q - x‖)]
      have hdist : ‖p - q‖ ^ 2 ≤ 10 * d * ((1 / 2 : ℝ) ^ m) ^ 2 := by nlinarith
      simp only [sv]
      have hA := sq_nonneg A
      have hpos : 0 ≤ ((1 / 2 : ℝ) ^ m) ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hdist hA]
  -- cardinality of the levels
  have hcard : ∀ m, ((I m).card : ℝ) ≤ D m := by
    intro m
    have hsub : I m ⊆ dyBox d m ×ˢ dyBox d (m - 1) := by
      intro c hc
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
      have hx1 : ‖x‖ ≤ 1 := by simpa using hS (hT x hx)
      exact Finset.mk_mem_product (dyCell_mem_dyBox hx1) (dyCell_mem_dyBox hx1)
    have hc1 : (I m).card ≤ 2 ^ ((m + 2) * d) * 2 ^ ((m - 1 + 2) * d) :=
      (Finset.card_le_card hsub).trans (by
        rw [Finset.card_product]
        exact Nat.mul_le_mul (card_dyBox_le d m) (card_dyBox_le d (m - 1)))
    have hc2 : 2 ^ ((m + 2) * d) * 2 ^ ((m - 1 + 2) * d) ≤ 2 ^ (2 * d * (m + 2)) := by
      rw [← pow_add]
      apply Nat.pow_le_pow_right (by norm_num)
      have : m - 1 + 2 ≤ m + 2 := by omega
      nlinarith
    calc ((I m).card : ℝ) ≤ ((2 ^ (2 * d * (m + 2)) : ℕ) : ℝ) := by exact_mod_cast hc1.trans hc2
      _ = (2 : ℝ) ^ (2 * d * (m + 2)) := by push_cast; ring
      _ ≤ (Real.exp 1) ^ (2 * d * (m + 2)) := by
          gcongr
          have := Real.add_one_lt_exp (x := 1) one_ne_zero; linarith
      _ = D m := by
          simp only [D]; rw [← Real.exp_nat_mul]; push_cast; ring_nf
  -- telescoping along the chain, and separation at level `L`
  have htel : ∀ x ∈ T, ∀ ω, ∀ n, ∑ m ∈ Finset.range (n + 1), Z m (dyCell m x, dyCell (m - 1) x) ω =
      Y (dyPick T n (dyCell n x)) ω := by
    intro x hx ω n
    induction n with
    | zero => simp [Z]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp [Z]
  have hX : ∀ (k : T) ω, |Y k ω| ≤ ∑ m ∈ Finset.range (L + 1), |Z m (cidx m k) ω| := by
    intro k ω
    have hsep : dyPick T L (dyCell L k.1) = k.1 := by
      obtain ⟨h1', h2'⟩ := dyPick_spec (T := T) L k.2
      exact hL _ h1' _ k.2 h2'
    have := htel k.1 k.2 ω L
    rw [hsep] at this
    rw [← this]
    exact Finset.abs_sum_le_sum_abs _ _
  -- apply the generic chaining lemma
  have hmain := lintegral_iSup_exp_chain (P := P) L I Z a w hw (sum_range_half_le (L + 1))
    (fun m _ c hc => by obtain ⟨v, -, hv⟩ := hlaw m c hc; exact hv.aemeasurable)
    (fun m _ => lintegral_level_le_one (I m) (Z m) (hlaw m) (hw m) (Real.exp_pos _) (hcard m))
    (fun (k : T) ω => Y k.1 ω) cidx (fun m _ k => Finset.mem_image_of_mem _ k.2) hX
  refine hmain.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  -- the sum of the shifts
  have ha : ∀ m, a m = (1 / 2 : ℝ) ^ (m + 1) + 2 * d * (((m : ℝ) + 2) * (1 / 2 : ℝ) ^ (m + 1)) +
      (10 * d + 1) * A ^ 2 * (1 / 2 : ℝ) ^ m := by
    intro m
    simp only [a, w, sv, D, Real.log_exp]
    rw [pow_succ]
    field_simp
  simp only [ha, Finset.sum_add_distrib, ← Finset.mul_sum]
  have g1 := sum_range_half_le (L + 1)
  have g2 := sum_range_mul_half_le (L + 1)
  have g3 := sum_geometric_two_le (L + 1)
  have hA : 0 ≤ (10 * (d : ℝ) + 1) * A ^ 2 := by positivity
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  simp only [chainConst]
  nlinarith [mul_le_mul_of_nonneg_left g3 hA, mul_le_mul_of_nonneg_left g2 (by positivity : (0 : ℝ) ≤ 2 * d)]

end Chain


section Likelihood

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

theorem isCMBounded_mono {F : Rd d → ℝ} {C C' : ℝ} (hF : IsCMBounded F C) (hC : C ≤ C') :
    IsCMBounded F C' := fun φ =>
  (hF φ).trans (mul_le_mul_of_nonneg_right hC (logNorm_nonneg _))

/-- **The planned content of (9.4)** (packet G2-P9f, `bendDrift_isCMBounded`) at one bend scale, as used by (9.6):
on the index set `S` every drift `g b` has the dual Cameron–Martin bound `K`, and `b ↦ g b` is `K`-Lipschitz for the
dual Cameron–Martin bound (`K = C_d Q R^{3/2}` in G). -/
def IsCMLipFamily (g : Rd d → C(Rd d, ℝ)) (S : Set (Rd d)) (K : ℝ) : Prop :=
  ∀ b ∈ S, ∀ b' ∈ S, IsCMBounded (g b) K ∧ IsCMBounded (g b - g b') (K * ‖b - b'‖)

theorem IsCMLipFamily.mono {g : Rd d → C(Rd d, ℝ)} {S : Set (Rd d)} {K K' : ℝ}
    (hg : IsCMLipFamily g S K) (hK : K ≤ K') : IsCMLipFamily g S K' := fun b hb b' hb' =>
  ⟨isCMBounded_mono (hg b hb b' hb').1 hK,
    isCMBounded_mono (hg b hb b' hb').2 (mul_le_mul_of_nonneg_right hK (norm_nonneg _))⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

open scoped Classical in
/-- `Y_F` for every continuous `F`: the isonormal variable `cmIsonormal` on the Cameron–Martin space, `0` off it. -/
def cmY (hh : IsWholeSpaceLGF h P) (F : C(Rd d, ℝ)) : Ω → ℝ :=
  if hF : F ∈ cmSpace d then (cmIsonormal hh ⟨F, hF⟩ : Ω → ℝ) else 0

/-- The Cameron–Martin likelihood ratio `L_F = exp(Y_F − ½ E Y_F²)` of G (9.5). -/
def cmLik (hh : IsWholeSpaceLGF h P) (F : C(Rd d, ℝ)) (ω : Ω) : ℝ :=
  Real.exp (cmY hh F ω - (∫ ω', cmY hh F ω' ^ 2 ∂P) / 2)

theorem cmY_of_mem (hh : IsWholeSpaceLGF h P) {F : C(Rd d, ℝ)} (hF : F ∈ cmSpace d) :
    cmY hh F = (cmIsonormal hh ⟨F, hF⟩ : Ω → ℝ) := by
  simp [cmY, hF]

/-- G (9.5) with `L_F = cmLik hh F`: `E Φ(h + F) = E[Φ(h) L_F]` for `F` in the Cameron–Martin space. -/
theorem lgf_cameronMartin_cmLik (hh : IsWholeSpaceLGF h P) {F : C(Rd d, ℝ)} (hF : F ∈ cmSpace d) :
    ∀ Φ : (TestRd0 d → ℝ) → ℝ≥0∞, Measurable Φ →
      ∫⁻ ω, Φ (pair0Rd (addFun (h ω) F)) ∂P =
        ∫⁻ ω, Φ (pair0Rd (h ω)) * ENNReal.ofReal (cmLik hh F ω) ∂P := by
  intro Φ hΦ
  rw [lgf_cameronMartin_isonormal hh ⟨F, hF⟩ Φ hΦ]
  simp only [cmLik, cmY_of_mem hh hF]

/-- `Y_F` is a centred Gaussian with variance at most `C²` when `IsCMBounded F C`. -/
theorem hasLaw_cmY (hh : IsWholeSpaceLGF h P) {F : C(Rd d, ℝ)} {C : ℝ} (hF : IsCMBounded F C) :
    ∃ v : ℝ≥0, (v : ℝ) ≤ C ^ 2 ∧ HasLaw (cmY hh F) (gaussianReal 0 v) P := by
  have hmem : F ∈ cmSpace d := mem_cmSpace_of_isCMBounded hF
  rw [cmY_of_mem hh hmem]
  set Fm : cmSpace d := ⟨F, hmem⟩
  have hg : HasGaussianLaw (cmIsonormal hh Fm : Ω → ℝ) P :=
    (isGaussianProcess_cmIsonormal hh).hasGaussianLaw_eval (Sum.inl Fm)
  have h0 := integral_cmIsonormal hh Fm
  refine ⟨(Var[(cmIsonormal hh Fm : Ω → ℝ); P]).toNNReal, ?_,
    GaussianLQG.hasLaw_of_hasGaussianLaw hg h0⟩
  rw [Real.coe_toNNReal _ (variance_nonneg _ _),
    variance_of_integral_eq_zero (measurable_cmIsonormal hh Fm).aemeasurable h0]
  exact integral_cmIsonormal_sq_le hh Fm hF

/-- The increments `Y_F − Y_G` are centred Gaussians with variance at most `C²` when `IsCMBounded (F − G) C`. -/
theorem hasLaw_cmY_sub (hh : IsWholeSpaceLGF h P) {F G : C(Rd d, ℝ)} (hF : F ∈ cmSpace d)
    (hG : G ∈ cmSpace d) {C : ℝ} (hFG : IsCMBounded (F - G) C) :
    ∃ v : ℝ≥0, (v : ℝ) ≤ C ^ 2 ∧ HasLaw (fun ω => cmY hh F ω - cmY hh G ω) (gaussianReal 0 v) P := by
  obtain ⟨v, hv, hlaw⟩ := hasLaw_cmY hh hFG
  refine ⟨v, hv, hlaw.congr ?_⟩
  have hFGm : F - G ∈ cmSpace d := sub_mem hF hG
  rw [cmY_of_mem hh hFGm, cmY_of_mem hh hF, cmY_of_mem hh hG]
  have e : (⟨F - G, hFGm⟩ : cmSpace d) = ⟨F, hF⟩ - ⟨G, hG⟩ := rfl
  rw [e]
  exact (cmIsonormal_sub_ae hh _ _).symm

theorem cmLik_le_exp_abs (hh : IsWholeSpaceLGF h P) (F : C(Rd d, ℝ)) (ω : Ω) :
    cmLik hh F ω ≤ Real.exp |cmY hh F ω| := by
  apply Real.exp_le_exp.2
  have : 0 ≤ ∫ ω', cmY hh F ω' ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  linarith [le_abs_self (cmY hh F ω)]

/-- **G (9.6), finite form (flaw F9.3)**: for a drift family with the (9.4) bounds on `S ⊆ B̄(0,1)`,
`E max_{b ∈ T} L_{g_b} ≤ exp (1 + 6d + 2(10d + 1)K²)` for every finite `T ⊆ S`. -/
theorem lintegral_iSup_cmLik_le (hh : IsWholeSpaceLGF h P) {g : Rd d → C(Rd d, ℝ)} {S : Set (Rd d)}
    {K : ℝ} (hS : S ⊆ Metric.closedBall 0 1) (hg : IsCMLipFamily g S K) (T : Finset (Rd d))
    (hT : ∀ x ∈ T, x ∈ S) :
    ∫⁻ ω, ⨆ x : T, ENNReal.ofReal (cmLik hh (g x) ω) ∂P ≤
      ENNReal.ofReal (Real.exp (chainConst d K)) := by
  have hmem : ∀ b ∈ S, g b ∈ cmSpace d := fun b hb =>
    mem_cmSpace_of_isCMBounded (hg b hb b hb).1
  have hY := lintegral_iSup_exp_abs_le (P := P) (A := K) hS (fun p => cmY hh (g p))
    (fun p hp => hasLaw_cmY hh (hg p hp p hp).1)
    (fun p hp q hq => by
      obtain ⟨v, hv, hl⟩ := hasLaw_cmY_sub hh (hmem p hp) (hmem q hq) (hg p hp q hq).2
      exact ⟨v, hv.trans_eq (by ring), hl⟩)
    T hT
  refine le_trans (lintegral_mono fun ω => ?_) hY
  exact iSup_mono fun x => ENNReal.ofReal_le_ofReal (cmLik_le_exp_abs hh _ ω)

/-- `E max_{k < N} L_{g_{b_k}} ≤ exp (1 + 6d + 2(10d + 1)K²)` for any points `b_k ∈ S` (explicit constant). -/
theorem lintegral_iSup_fin_cmLik_le (hh : IsWholeSpaceLGF h P) {g : Rd d → C(Rd d, ℝ)}
    {S : Set (Rd d)} {K : ℝ} (hS : S ⊆ Metric.closedBall 0 1) (hg : IsCMLipFamily g S K) {N : ℕ}
    (b : Fin N → Rd d) (hb : ∀ k, b k ∈ S) :
    ∫⁻ ω, ⨆ k, ENNReal.ofReal (cmLik hh (g (b k)) ω) ∂P ≤
      ENNReal.ofReal (Real.exp (chainConst d K)) := by
  classical
  set T : Finset (Rd d) := Finset.univ.image b
  have hT : ∀ x ∈ T, x ∈ S := by
    intro x hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
    exact hb k
  refine le_trans (lintegral_mono fun ω => ?_) (lintegral_iSup_cmLik_le hh hS hg T hT)
  exact iSup_le fun k =>
    le_iSup_of_le (⟨b k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩ : T) le_rfl

end Likelihood

/-! ## The packet's statement -/

section Main

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

/-- **G2-P9h. The maximum-likelihood bound** (G (9.6) in the finite form of flaw F9.3 of `blueprint/G2.md`): for each
dimension `d` and drift bound `K` there is `C` such that, for every whole-space log-correlated field `h` on any
probability space, every drift family `g` satisfying the (9.4) bounds `IsCMLipFamily g S K` on an index set `S` in the
closed unit ball, and every finite configuration `b_1, …, b_N ∈ S`,
`E max_k L_{b_k} ≤ C`, where `L_b = exp(Y_{g_b} − ½ E Y_{g_b}²)` is the Cameron–Martin likelihood of
`lgf_cameronMartin_cmLik`. The constant is `C = exp (1 + 6d + 2(10d + 1)K²)`; it does not depend on `N`, `b`, `S`, `g`
or the probability space. -/
theorem lintegral_max_likelihood_le (d : ℕ) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d) (hh : IsWholeSpaceLGF h P) (g : Rd d → C(Rd d, ℝ)) (S : Set (Rd d)),
      S ⊆ Metric.closedBall 0 1 → IsCMLipFamily g S K →
      ∀ (N : ℕ) (b : Fin N → Rd d), (∀ k, b k ∈ S) →
        ∫⁻ ω, ⨆ k, ENNReal.ofReal (cmLik hh (g (b k)) ω) ∂P ≤ ENNReal.ofReal C :=
  ⟨Real.exp (chainConst d K), Real.exp_pos _, by
    intro Ω _ P _ h hh g S hS hg N b hb
    exact lintegral_iSup_fin_cmLik_le hh hS hg b hb⟩

/-- **The planned statement of G2-P9f** (`bendDrift_isCMBounded`, G (9.4); PLAN-G Layer F), for a drift family
`g Q R b` indexed by the bend parameter `b ∈ S` (G: the transverse unit ball): there are `C_d` and `R_d > 0` with
`IsCMBounded (g_{b,R}) (C_d Q R^{3/2})` and `IsCMBounded (g_{b,R} − g_{b',R}) (C_d Q R^{3/2} ‖b − b'‖)` for all `Q ≥ 1`,
`0 < R ≤ R_d` and `b, b' ∈ S`. -/
def BendDriftCMBound {d : ℕ} (g : ℝ → ℝ → Rd d → C(Rd d, ℝ)) (S : Set (Rd d)) : Prop :=
  ∃ C R₀ : ℝ, 0 < R₀ ∧ ∀ Q : ℝ, 1 ≤ Q → ∀ R ∈ Ioc (0 : ℝ) R₀,
    IsCMLipFamily (g Q R) S (C * Q * R ^ (3 / 2 : ℝ))

/-- **G (9.6) for the bends** (consumer form, conditional on G2-P9f): under `BendDriftCMBound g S`, for every `κ` there
is `C` such that `E max_k L_{g_{Q,R,b_k}} ≤ C` whenever `Q ≥ 1`, `0 < R ≤ R_d` and `Q R^{3/2} ≤ κ` (G: `R = c Q^{−2/3}`,
`Q R^{3/2} = c^{3/2}`). -/
theorem lintegral_max_likelihood_le_of_bendDrift {d : ℕ} {g : ℝ → ℝ → Rd d → C(Rd d, ℝ)}
    {S : Set (Rd d)} (hS : S ⊆ Metric.closedBall 0 1) (hg : BendDriftCMBound g S) (κ : ℝ) :
    ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧ ∀ Q : ℝ, 1 ≤ Q → ∀ R ∈ Ioc (0 : ℝ) R₀, Q * R ^ (3 / 2 : ℝ) ≤ κ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd d) (hh : IsWholeSpaceLGF h P) (N : ℕ) (b : Fin N → Rd d), (∀ k, b k ∈ S) →
        ∫⁻ ω, ⨆ k, ENNReal.ofReal (cmLik hh (g Q R (b k)) ω) ∂P ≤ ENNReal.ofReal C := by
  obtain ⟨C₀, R₀, hR₀, hC₀⟩ := hg
  refine ⟨Real.exp (chainConst d (|C₀| * κ)), R₀, Real.exp_pos _, hR₀, ?_⟩
  intro Q hQ R hR hκ Ω _ P _ h hh N b hb
  have hK : C₀ * Q * R ^ (3 / 2 : ℝ) ≤ |C₀| * κ := by
    have hpos : 0 ≤ Q * R ^ (3 / 2 : ℝ) := mul_nonneg (by linarith) (Real.rpow_nonneg hR.1.le _)
    calc C₀ * Q * R ^ (3 / 2 : ℝ) = C₀ * (Q * R ^ (3 / 2 : ℝ)) := by ring
      _ ≤ |C₀| * (Q * R ^ (3 / 2 : ℝ)) := mul_le_mul_of_nonneg_right (le_abs_self _) hpos
      _ ≤ |C₀| * κ := mul_le_mul_of_nonneg_left hκ (abs_nonneg _)
  exact lintegral_iSup_fin_cmLik_le hh hS ((hC₀ Q hQ R hR).mono hK) b hb

end Main

end SmallParameterAllDim.G
