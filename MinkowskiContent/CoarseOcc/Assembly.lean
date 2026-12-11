import MinkowskiContent.CoarseOcc.Mellin

/-!
# Occupation with the coarse profile: the window decomposition and the error sums (blueprint C.12.1 Steps 1–3, 5)

Source: [MC] §12, proof of Theorem 12.1; blueprint `blueprint/C.md` **C.12.1** Steps 1, 2, 3, 5.

* `firstGens` — the first `m` generations, `e^{−γT} Σ_{n<m} ∫ e^{dt_n}|v||φ(Y − T, g, Z)| dx` (`[0, ∞]`);
* `pastErr` — the omitted past over the retained generations, `e^{−γT} Σ_{n≥m} ∫ e^{dt_n}|v||φ(·, g, ·) − φ(·, g^{[L]}, ·)| dx`;
* **`abs_profOcc_sub_occJ_le`** — **the window decomposition on `E_a(K)`** (deterministic): for `L = mℓ`,
  `|S_T − J_T(ψ_L)| ≤ firstGens + pastErr`, `J_T(ψ_L)` MC-4's occupation of the window characteristic with the window marks;
* `lintegral_firstGens_le` (12.5′), `lintegral_pastErr_le` (12.4′), `lintegral_tsum_absGen_le` ((i), every real `T`),
  `lintegral_gen_le` (one generation);
* `ae_tendsto_zero_of_tsum_lintegral_ne_top'` (summed Borel–Cantelli in `[0, ∞]`), `summable_sq_mul_exp_neg`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (wnsSigma)
open MinkowskiContent.Filtration (height)
open MinkowskiContent.Chaos (IsParam barrier)
open MinkowskiContent.Profile (PBall prof winProf ProfChar)
open MinkowskiContent.Occupation (IsMarks occKappa occJ occJW markOcc markVar sumConst)

namespace MinkowskiContent.CoarseOcc

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
  {𝒵 : Type*} [MeasurableSpace 𝒵] {ρ : ℝ}

/-! ## Definitions -/

/-- **The first `m` generations** (blueprint C.12.1 Step 2): `e^{−γT} Σ_{n<m} ∫ e^{dt_n}|v||φ(Y − T, g, Z)| dx`. -/
def firstGens (P : Measure Ω) (W : WN d → Ω → ℝ) (γ Q a ρ t₀ ℓ T : ℝ) (φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ)
    (Z : ℕ → Rd d → Ω → 𝒵) (v : Rd d → ℝ) (m : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(γ * T))) * ∑ n ∈ Finset.range m, absGen P W Q a ρ (t₀ + n * ℓ) T φ (Z n) v ω

/-- **The omitted past** (blueprint C.12.1 Step 1, `R_{T,L}`, `L = mℓ`):
`e^{−γT} Σ_{n ≥ m} ∫ e^{dt_n}|v||φ(Y − T, g, Z) − φ(Y − T, g^{[L]}, Z)| dx` (no killing). -/
def pastErr (P : Measure Ω) (W : WN d → Ω → ℝ) (γ Q a ρ t₀ ℓ T : ℝ) (φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ)
    (Z : ℕ → Rd d → Ω → 𝒵) (v : Rd d → ℝ) (m : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(γ * T))) *
    ∑' k : ℕ, difGen P W Q a ρ (m * ℓ) (t₀ + ((k + m : ℕ) : ℝ) * ℓ) T φ (Z (k + m)) v ω

/-! ## Elementary bounds -/

/-- `|c ∫ f| ≤ (∫⁻ ofReal (c |f|)).toReal` (`c ≥ 0`). -/
theorem abs_mul_integral_le_toReal {c : ℝ} (hc : 0 ≤ c) {f : Rd d → ℝ} (hf : Measurable f) :
    |c * ∫ x, f x| ≤ (∫⁻ x, ENNReal.ofReal (c * |f x|)).toReal := by
  calc |c * ∫ x, f x| = c * |∫ x, f x| := by rw [abs_mul, abs_of_nonneg hc]
    _ ≤ c * ∫ x, |f x| := mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hc
    _ = ∫ x, c * |f x| := (integral_const_mul _ _).symm
    _ = (∫⁻ x, ENNReal.ofReal (c * |f x|)).toReal :=
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => by positivity)
          (hf.abs.const_mul c).aestronglyMeasurable

/-- A measurable `f` with `∫⁻ ofReal (c |f|) < ∞` (`c > 0`) is integrable. -/
theorem integrable_of_lintegral_ne_top {c : ℝ} (hc : 0 < c) {f : Rd d → ℝ} (hf : Measurable f)
    (h : ∫⁻ x, ENNReal.ofReal (c * |f x|) ≠ ⊤) : Integrable f := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  calc ∫⁻ x, ‖f x‖ₑ = ∫⁻ x, ENNReal.ofReal c⁻¹ * ENNReal.ofReal (c * |f x|) := lintegral_congr fun x => by
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hc.le), ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul,
          Real.enorm_eq_ofReal_abs]
    _ = ENNReal.ofReal c⁻¹ * ∫⁻ x, ENNReal.ofReal (c * |f x|) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.lt_top

/-- **Summed Borel–Cantelli in `[0, ∞]`**: `Σ_k E X_k < ∞ ⇒ X_k → 0` a.s. -/
theorem ae_tendsto_zero_of_tsum_lintegral_ne_top' {X : ℕ → Ω → ℝ≥0∞} (hX : ∀ k, AEMeasurable (X k) P)
    (h : ∑' k, ∫⁻ ω, X k ω ∂P ≠ ⊤) : ∀ᵐ ω ∂P, Tendsto (fun k => X k ω) atTop (𝓝 0) := by
  have hint : ∫⁻ ω, ∑' k, X k ω ∂P ≠ ⊤ := by rwa [lintegral_tsum hX]
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hX) hint] with ω hω
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne

/-- `T_k = √(k + ⌈b₀²⌉) + b₀ ≥ 0`. -/
theorem sqrt_add_nonneg (b₀ : ℝ) (k : ℕ) : 0 ≤ √((k + ⌈b₀ ^ 2⌉₊ : ℕ) : ℝ) + b₀ := by
  have h1 : |b₀| ≤ √((k + ⌈b₀ ^ 2⌉₊ : ℕ) : ℝ) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_left _ k))
  linarith [neg_abs_le b₀]

/-- `Σ_k (1 + T_k)² e^{−cT_k} < ∞` along `T_k = √(k + ⌈b₀²⌉) + b₀` (`c > 0`). -/
theorem summable_sq_mul_exp_neg {c : ℝ} (hc : 0 < c) (b₀ : ℝ) :
    Summable fun k : ℕ => (1 + (√((k + ⌈b₀ ^ 2⌉₊ : ℕ) : ℝ) + b₀)) ^ 2 *
      Real.exp (-(c * (√((k + ⌈b₀ ^ 2⌉₊ : ℕ) : ℝ) + b₀))) := by
  set j₀ := ⌈b₀ ^ 2⌉₊
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((MinkowskiContent.Occupation.summable_exp_neg_mul_sqrt (by positivity : 0 < c / 2)).mul_left
      ((2 + 16 / c ^ 2) * Real.exp (-(c * b₀ / 2))))
  have hT := sqrt_add_nonneg b₀ k
  have h1 := MinkowskiContent.Occupation.one_add_rpow_mul_exp_le hc hT (p := 2) le_rfl
  rw [Real.rpow_two] at h1
  have hsk : √(k : ℝ) ≤ √((k + j₀ : ℕ) : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_add_right k j₀)
  refine h1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith

/-! ## The window decomposition on the barrier -/

/-- **The window decomposition** (blueprint C.12.1 Steps 3 and 5; deterministic): on `E_a(K)`, for `w` vanishing off `K`,
if the absolute series converges and the omitted past is finite, then
`|S_T(w) − J_T(ψ_L)| ≤ (firstGens + pastErr).toReal`, `L = mℓ`, `J_T(ψ_L)` MC-4's occupation with the window marks. -/
theorem abs_profOcc_sub_occJ_le {γ Q a t₀ ℓ T : ℝ} {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ}
    (hφ : Measurable fun p : ℝ × C(PBall d ρ, ℝ) × 𝒵 => φ p.1 p.2.1 p.2.2) {Z : ℕ → Rd d → Ω → 𝒵}
    (hZ : ∀ n, Measurable fun p : Rd d × Ω => Z n p.1 p.2) {K : Set (Rd d)} {w : Rd d → ℝ} (hwm : Measurable w)
    (hwK : ∀ x, x ∉ K → w x = 0) (m : ℕ) {ω : Ω} (hω : ω ∈ barrier P W Q a K)
    (hA : ∑' n : ℕ, absGen P W Q a ρ (t₀ + n * ℓ) T φ (Z n) w ω ≠ ⊤)
    (hR : pastErr P W γ Q a ρ t₀ ℓ T φ Z w m ω ≠ ⊤) :
    |profOcc P W γ Q a ρ t₀ ℓ T φ Z (fun _ => w) ω -
        occJ P W γ Q a t₀ ℓ T (psiW d Q (m * ℓ) φ) (winMk P W ρ t₀ ℓ m Z) w ω| ≤
      (firstGens P W γ Q a ρ t₀ ℓ T φ Z w m ω + pastErr P W γ Q a ρ t₀ ℓ T φ Z w m ω).toReal := by
  set e : ℕ → ℝ := fun n => Real.exp (d * (t₀ + n * ℓ)) with he
  set pv : ℕ → Rd d → ℝ := fun n x =>
    φ (height P W Q a (t₀ + n * ℓ) x ω - T) (prof P W ρ (t₀ + n * ℓ) x ω) (Z n x ω) with hpv
  set wv : ℕ → Rd d → ℝ := fun n x =>
    φ (height P W Q a (t₀ + n * ℓ) x ω - T) (winProf P W ρ (m * ℓ) (t₀ + n * ℓ) x ω) (Z n x ω) with hwv
  set A : ℕ → ℝ≥0∞ := fun n => absGen P W Q a ρ (t₀ + n * ℓ) T φ (Z n) w ω with hAdef
  set D : ℕ → ℝ≥0∞ := fun k => difGen P W Q a ρ (m * ℓ) (t₀ + ((k + m : ℕ) : ℝ) * ℓ) T φ (Z (k + m)) w ω
    with hDdef
  have hpvm : ∀ n, Measurable (pv n) := fun n =>
    (measurable_pval_uncurry hφ Q a (t₀ + n * ℓ) T (hZ n)).comp measurable_prodMk_right
  have hwvm : ∀ n, Measurable (wv n) := fun n =>
    (measurable_wval_uncurry hφ Q a (m * ℓ) (t₀ + n * ℓ) T (hZ n)).comp measurable_prodMk_right
  have he0 : ∀ n, 0 < e n := fun n => Real.exp_pos _
  -- the finite quantities
  have hAn : ∀ n, A n ≠ ⊤ := fun n => ne_top_of_le_ne_top hA (ENNReal.le_tsum n)
  have hDsum : ∑' k, D k ≠ ⊤ := by
    intro h
    apply hR
    simp only [pastErr]
    rw [← hDdef, h, ENNReal.mul_top (by simp [Real.exp_pos])]
  have hDk : ∀ k, D k ≠ ⊤ := fun k => ne_top_of_le_ne_top hDsum (ENNReal.le_tsum k)
  have hAeq : ∀ n, A n = ∫⁻ x, ENNReal.ofReal (e n * |w x * pv n x|) := fun n =>
    lintegral_congr fun x => by rw [abs_mul, ← mul_assoc]
  have hDeq : ∀ k, D k = ∫⁻ x, ENNReal.ofReal (e (k + m) * |w x * (pv (k + m) x - wv (k + m) x)|) := fun k =>
    lintegral_congr fun x => by simp only [he, hpv, hwv]; rw [abs_mul, ← mul_assoc]
  -- integrability
  have hint1 : ∀ n, Integrable fun x => w x * pv n x := fun n =>
    integrable_of_lintegral_ne_top (he0 n) (hwm.mul (hpvm n)) (by rw [← hAeq]; exact hAn n)
  have hint2 : ∀ k, Integrable fun x => w x * (pv (k + m) x - wv (k + m) x) := fun k =>
    integrable_of_lintegral_ne_top (he0 (k + m)) (hwm.mul ((hpvm _).sub (hwvm _))) (by rw [← hDeq]; exact hDk k)
  have hint3 : ∀ k, Integrable fun x => w x * wv (k + m) x := fun k =>
    ((hint1 (k + m)).sub (hint2 k)).congr (Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring)
  -- the generations
  set av : ℕ → ℝ := fun n => e n * ∫ x, w x * pv n x with hav
  set bv : ℕ → ℝ := fun k => e (k + m) * ∫ x, w x * wv (k + m) x with hbv
  set dv : ℕ → ℝ := fun k => e (k + m) * ∫ x, w x * (pv (k + m) x - wv (k + m) x) with hdv
  have hab : ∀ k, av (k + m) - bv k = dv k := fun k => by
    simp only [hav, hbv, hdv]
    rw [← mul_sub, ← integral_sub (hint1 (k + m)) (hint3 k)]
    congr 2; funext x; ring
  have habs_a : ∀ n, |av n| ≤ (A n).toReal := fun n => by
    rw [hAeq]; exact abs_mul_integral_le_toReal (he0 n).le (hwm.mul (hpvm n))
  have habs_d : ∀ k, |dv k| ≤ (D k).toReal := fun k => by
    rw [hDeq]; exact abs_mul_integral_le_toReal (he0 _).le (hwm.mul ((hpvm _).sub (hwvm _)))
  have hsA : Summable fun n => (A n).toReal := ENNReal.summable_toReal hA
  have hsD : Summable fun k => (D k).toReal := ENNReal.summable_toReal hDsum
  have hsa : Summable av := Summable.of_norm_bounded hsA fun n => by rw [Real.norm_eq_abs]; exact habs_a n
  have hsd : Summable dv := Summable.of_norm_bounded hsD fun k => by rw [Real.norm_eq_abs]; exact habs_d k
  have hsa' : Summable fun k => av (k + m) := (summable_nat_add_iff m).2 hsa
  have hsb : Summable bv := (hsa'.sub hsd).congr fun k => by rw [← hab k]; ring
  -- the two occupations
  have hS : profOcc P W γ Q a ρ t₀ ℓ T φ Z (fun _ => w) ω = Real.exp (-(γ * T)) * ∑' n, av n := rfl
  have hJ : occJ P W γ Q a t₀ ℓ T (psiW d Q (m * ℓ) φ) (winMk P W ρ t₀ ℓ m Z) w ω =
      Real.exp (-(γ * T)) * ∑' k, bv k := by
    simp only [occJ, occJW]
    congr 1
    refine tsum_congr fun k => ?_
    simp only [markOcc, hbv, he]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ K
    · simp only
      rw [markVar_psiW_winMk m k hω hx]
      simp only [hwv]
      ring
    · simp [hwK x hx]
  have hsplit : ∑' n, av n = (∑ n ∈ Finset.range m, av n) + ∑' k, av (k + m) :=
    (hsa.sum_add_tsum_nat_add m).symm
  have hdiff : ∑' k, av (k + m) - ∑' k, bv k = ∑' k, dv k := by
    rw [← hsa'.tsum_sub hsb]
    exact tsum_congr hab
  rw [hS, hJ, ← mul_sub, hsplit, add_sub_assoc, hdiff, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 : |(∑ n ∈ Finset.range m, av n) + ∑' k, dv k| ≤
      (∑ n ∈ Finset.range m, (A n).toReal) + ∑' k, (D k).toReal := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => habs_a n)
    · refine (norm_tsum_le_tsum_norm (f := dv) (by simpa [Real.norm_eq_abs] using hsd.abs)).trans ?_
      exact hsd.abs.tsum_le_tsum (fun k => by simpa [Real.norm_eq_abs] using habs_d k) hsD
  refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans (le_of_eq ?_)
  have hfin1 : ∑ n ∈ Finset.range m, A n ≠ ⊤ := ENNReal.sum_ne_top.2 fun n _ => hAn n
  simp only [firstGens, pastErr]
  rw [← hAdef, ← hDdef, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin1)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDsum), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_sum (fun n _ => hAn n),
    ENNReal.tsum_toReal_eq hDk, mul_add]

/-! ## The expected errors -/

section Expect

variable {γ δ Q a t₀ ℓ : ℝ} {R : ℝ} {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵} {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ}

/-- `ofReal(e^{−γT}) * (X * ofReal(K e^{γ(T−a)} Y)) = X * ofReal(K e^{−γa} Y)`. -/
theorem ofReal_exp_mul_mul_eq (X : ℝ≥0∞) (K Y T : ℝ) :
    ENNReal.ofReal (Real.exp (-(γ * T))) * (X * ENNReal.ofReal (K * Real.exp (γ * (T - a)) * Y)) =
      X * ENNReal.ofReal (K * Real.exp (-(γ * a)) * Y) := by
  rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 2
  have : Real.exp (-(γ * T)) * Real.exp (γ * (T - a)) = Real.exp (-(γ * a)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-(γ * T)) * (K * Real.exp (γ * (T - a)) * Y)
      = K * (Real.exp (-(γ * T)) * Real.exp (γ * (T - a))) * Y := by ring
    _ = K * Real.exp (-(γ * a)) * Y := by rw [this]

/-- **(12.5′), the first generations**: `E firstGens ≤ (∫|v|) · m K e^{−γa} e^{−ηT + ηa + (ηδ+η²)(t₀ + mℓ)}`. -/
theorem lintegral_firstGens_le (hW : IsWhiteNoise P W) (hp : IsParam d γ δ Q) (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ)
    (hZ : IsMarks P W R t₀ ℓ Z ν) (hφ : Measurable fun p : ℝ × C(PBall d ρ, ℝ) × 𝒵 => φ p.1 p.2.1 p.2.2)
    {η K : ℝ} (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hpt : ∀ (t T : ℝ) (x : Rd d) {S : Set (Rd d)} {Zx : Ω → 𝒵}, 0 ≤ t →
      Measurable[wnsSigma P W S (Real.exp (-t))] Zx → P.map Zx = ν →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (d * t) *
          |φ (height P W Q a t x ω - T) (prof P W ρ t x ω) (Zx ω)|) ∂P ≤
        ENNReal.ofReal (K * Real.exp (γ * (T - a))) * occKappa δ a (2 * η) t T ^ (1 / 2 : ℝ))
    {v : Rd d → ℝ} (hv : Measurable v) (T : ℝ) (m : ℕ) :
    ∫⁻ ω, firstGens P W γ Q a ρ t₀ ℓ T φ Z v m ω ∂P ≤
      (∫⁻ x, ENNReal.ofReal |v x|) * ENNReal.ofReal (K * Real.exp (-(γ * a)) *
        (m * Real.exp (-(η * T) + η * a + (η * δ + η ^ 2) * (t₀ + m * ℓ)))) := by
  have := hW.isProbabilityMeasure
  have hδ := hp.δ_pos
  set G : ℝ := Real.exp (-(η * T) + η * a + (η * δ + η ^ 2) * (t₀ + m * ℓ)) with hG
  have hgen : ∀ n ∈ Finset.range m, ∫⁻ ω, absGen P W Q a ρ (t₀ + n * ℓ) T φ (Z n) v ω ∂P ≤
      (∫⁻ x, ENNReal.ofReal |v x|) * ENNReal.ofReal (K * Real.exp (γ * (T - a)) * G) := by
    intro n hn
    have htn : 0 ≤ t₀ + n * ℓ := by positivity
    refine (lintegral_absGen_le hφ (hZ.meas n) hv fun x => hpt _ T x htn (hZ.loc n x) (hZ.law n x)).trans ?_
    refine mul_le_mul' le_rfl ?_
    rw [ENNReal.ofReal_mul (p := K * Real.exp (γ * (T - a))) (by positivity)]
    refine mul_le_mul' le_rfl ((occKappa_sqrt_le_exp hη htn T).trans (ENNReal.ofReal_le_ofReal ?_))
    rw [hG, Real.exp_le_exp]
    have hnm : (n : ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.1 hn).le
    have h1 : t₀ + n * ℓ ≤ t₀ + m * ℓ := by nlinarith
    have h2 : 0 ≤ η * δ + η ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  unfold firstGens
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ (fun n _ =>
    measurable_absGen hφ Q a _ T (hZ.meas n) hv)]
  calc ENNReal.ofReal (Real.exp (-(γ * T))) * ∑ n ∈ Finset.range m, ∫⁻ ω, absGen P W Q a ρ (t₀ + n * ℓ) T φ (Z n) v ω ∂P
      ≤ ENNReal.ofReal (Real.exp (-(γ * T))) * ∑ n ∈ Finset.range m,
          (∫⁻ x, ENNReal.ofReal |v x|) * ENNReal.ofReal (K * Real.exp (γ * (T - a)) * G) :=
        mul_le_mul' le_rfl (Finset.sum_le_sum hgen)
    _ = ENNReal.ofReal (Real.exp (-(γ * T))) * ((∫⁻ x, ENNReal.ofReal |v x|) *
          ENNReal.ofReal (K * Real.exp (γ * (T - a)) * (m * G))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_left_comm (m : ℝ≥0∞),
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 3
        ring
    _ = _ := ofReal_exp_mul_mul_eq _ K (m * G) T

/-- **(12.4′), the omitted past**: `E pastErr ≤ (∫|v|) K e^{−κL} e^{−γa} C_Σ (1 + T)` (`L = mℓ`, `T ≥ 0`). -/
theorem lintegral_pastErr_le (hW : IsWhiteNoise P W) (hp : IsParam d γ δ Q) (ha : 0 < a) (ht₀ : 0 ≤ t₀)
    (hℓ : 0 < ℓ) (hZ : IsMarks P W R t₀ ℓ Z ν)
    (hφ : Measurable fun p : ℝ × C(PBall d ρ, ℝ) × 𝒵 => φ p.1 p.2.1 p.2.2) {η κ K : ℝ} (hη : 0 < η) (hK : 0 ≤ K)
    (hpt : ∀ (t L T : ℝ) (x : Rd d) {S : Set (Rd d)} {Zx : Ω → 𝒵}, 0 ≤ L → L ≤ t →
      Measurable[wnsSigma P W S (Real.exp (-t))] Zx → P.map Zx = ν →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (d * t) *
          |φ (height P W Q a t x ω - T) (prof P W ρ t x ω) (Zx ω) -
            φ (height P W Q a t x ω - T) (winProf P W ρ L t x ω) (Zx ω)|) ∂P ≤
        ENNReal.ofReal (K * Real.exp (-(κ * L)) * Real.exp (γ * (T - a))) *
          occKappa δ a (2 * η) t T ^ (1 / 2 : ℝ))
    {v : Rd d → ℝ} (hv : Measurable v) {T : ℝ} (hT : 0 ≤ T) (m : ℕ) :
    ∫⁻ ω, pastErr P W γ Q a ρ t₀ ℓ T φ Z v m ω ∂P ≤
      (∫⁻ x, ENNReal.ofReal |v x|) * ENNReal.ofReal (K * Real.exp (-(γ * a)) *
        (Real.exp (-(κ * (m * ℓ))) * (sumConst δ ℓ (2 * η) 2 * (1 + T)))) := by
  have := hW.isProbabilityMeasure
  have hδ := hp.δ_pos
  have hL : 0 ≤ (m : ℝ) * ℓ := by positivity
  set Bv := ∫⁻ x, ENNReal.ofReal |v x|
  have hgen : ∀ k : ℕ, ∫⁻ ω, difGen P W Q a ρ (m * ℓ) (t₀ + ((k + m : ℕ) : ℝ) * ℓ) T φ (Z (k + m)) v ω ∂P ≤
      Bv * (ENNReal.ofReal (K * Real.exp (-(κ * (m * ℓ))) * Real.exp (γ * (T - a))) *
        occKappa δ a (2 * η) (t₀ + m * ℓ + k * ℓ) T ^ (1 / 2 : ℝ)) := by
    intro k
    have hLt : (m : ℝ) * ℓ ≤ t₀ + ((k + m : ℕ) : ℝ) * ℓ := by
      rw [grid_add]; nlinarith [mul_nonneg (Nat.cast_nonneg k) hℓ.le]
    have h := lintegral_difGen_le hφ (hZ.meas (k + m)) hv fun x =>
      hpt _ (m * ℓ) T x hL hLt (hZ.loc (k + m) x) (hZ.law (k + m) x)
    have e : t₀ + ((k + m : ℕ) : ℝ) * ℓ = t₀ + m * ℓ + k * ℓ := by rw [grid_add]; ring
    rw [e] at h ⊢
    exact h
  unfold pastErr
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_tsum (fun k =>
    (measurable_difGen hφ Q a _ _ T (hZ.meas (k + m)) hv).aemeasurable)]
  calc ENNReal.ofReal (Real.exp (-(γ * T))) * ∑' k : ℕ,
        ∫⁻ ω, difGen P W Q a ρ (m * ℓ) (t₀ + ((k + m : ℕ) : ℝ) * ℓ) T φ (Z (k + m)) v ω ∂P
      ≤ ENNReal.ofReal (Real.exp (-(γ * T))) * ∑' k : ℕ, Bv *
          (ENNReal.ofReal (K * Real.exp (-(κ * (m * ℓ))) * Real.exp (γ * (T - a))) *
            occKappa δ a (2 * η) (t₀ + m * ℓ + k * ℓ) T ^ (1 / 2 : ℝ)) :=
        mul_le_mul' le_rfl (ENNReal.tsum_le_tsum hgen)
    _ = ENNReal.ofReal (Real.exp (-(γ * T))) * (Bv *
          (ENNReal.ofReal (K * Real.exp (-(κ * (m * ℓ))) * Real.exp (γ * (T - a))) *
            ∑' k : ℕ, occKappa δ a (2 * η) (t₀ + m * ℓ + k * ℓ) T ^ (1 / 2 : ℝ))) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal (Real.exp (-(γ * T))) * (Bv *
          (ENNReal.ofReal (K * Real.exp (-(κ * (m * ℓ))) * Real.exp (γ * (T - a))) *
            ENNReal.ofReal (sumConst δ ℓ (2 * η) 2 * (1 + T)))) := by
        gcongr
        exact tsum_occKappa_sqrt_le hδ hℓ (by positivity) (by positivity) ha hT
    _ = ENNReal.ofReal (Real.exp (-(γ * T))) * (Bv * ENNReal.ofReal (K * Real.exp (γ * (T - a)) *
          (Real.exp (-(κ * (m * ℓ))) * (sumConst δ ℓ (2 * η) 2 * (1 + T))))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 3
        ring
    _ = _ := ofReal_exp_mul_mul_eq _ K _ T

/-- **(i), the absolute series**: `E Σ_n ∫ e^{dt_n}|w_n||φ(Y − T, g, Z)| ≤ B K e^{γ(T−a)} e^{η|T|} C_Σ` (every real `T`). -/
theorem lintegral_tsum_absGen_le (hW : IsWhiteNoise P W) (hp : IsParam d γ δ Q) (ha : 0 < a) (ht₀ : 0 ≤ t₀)
    (hℓ : 0 < ℓ) (hZ : IsMarks P W R t₀ ℓ Z ν)
    (hφ : Measurable fun p : ℝ × C(PBall d ρ, ℝ) × 𝒵 => φ p.1 p.2.1 p.2.2) {η K : ℝ} (hη : 0 < η) (hK : 0 ≤ K)
    (hpt : ∀ (t T : ℝ) (x : Rd d) {S : Set (Rd d)} {Zx : Ω → 𝒵}, 0 ≤ t →
      Measurable[wnsSigma P W S (Real.exp (-t))] Zx → P.map Zx = ν →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (d * t) *
          |φ (height P W Q a t x ω - T) (prof P W ρ t x ω) (Zx ω)|) ∂P ≤
        ENNReal.ofReal (K * Real.exp (γ * (T - a))) * occKappa δ a (2 * η) t T ^ (1 / 2 : ℝ))
    {ws : ℕ → Rd d → ℝ} (hws : ∀ n, Measurable (ws n)) {B : ℝ≥0∞}
    (hB : ∀ n, ∫⁻ x, ENNReal.ofReal |ws n x| ≤ B) (T : ℝ) :
    ∫⁻ ω, ∑' n : ℕ, absGen P W Q a ρ (t₀ + n * ℓ) T φ (Z n) (ws n) ω ∂P ≤
      B * ENNReal.ofReal (K * Real.exp (γ * (T - a)) * (Real.exp (η * |T|) * sumConst δ ℓ (2 * η) 2)) := by
  have := hW.isProbabilityMeasure
  have hδ := hp.δ_pos
  have hshift : ∀ t : ℝ, occKappa δ a (2 * η) t T ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.exp (η * |T|)) * occKappa δ a (2 * η) t 0 ^ (1 / 2 : ℝ) := by
    intro t
    refine (ENNReal.rpow_le_rpow (occKappa_le_shift (by positivity) T) (by norm_num)).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le
      (by norm_num), ← Real.exp_mul]
    congr 3
    ring
  have hgen : ∀ n : ℕ, ∫⁻ ω, absGen P W Q a ρ (t₀ + n * ℓ) T φ (Z n) (ws n) ω ∂P ≤
      B * (ENNReal.ofReal (K * Real.exp (γ * (T - a)) * Real.exp (η * |T|)) *
        occKappa δ a (2 * η) (t₀ + n * ℓ) 0 ^ (1 / 2 : ℝ)) := by
    intro n
    have htn : 0 ≤ t₀ + n * ℓ := by positivity
    refine (lintegral_absGen_le hφ (hZ.meas n) (hws n) fun x => hpt _ T x htn (hZ.loc n x) (hZ.law n x)).trans ?_
    refine mul_le_mul' (hB n) ?_
    rw [ENNReal.ofReal_mul (p := K * Real.exp (γ * (T - a))) (by positivity), mul_assoc]
    exact mul_le_mul' le_rfl (hshift _)
  rw [lintegral_tsum (fun n => (measurable_absGen hφ Q a _ T (hZ.meas n) (hws n)).aemeasurable)]
  calc ∑' n : ℕ, ∫⁻ ω, absGen P W Q a ρ (t₀ + n * ℓ) T φ (Z n) (ws n) ω ∂P
      ≤ ∑' n : ℕ, B * (ENNReal.ofReal (K * Real.exp (γ * (T - a)) * Real.exp (η * |T|)) *
          occKappa δ a (2 * η) (t₀ + n * ℓ) 0 ^ (1 / 2 : ℝ)) := ENNReal.tsum_le_tsum hgen
    _ = B * (ENNReal.ofReal (K * Real.exp (γ * (T - a)) * Real.exp (η * |T|)) *
          ∑' n : ℕ, occKappa δ a (2 * η) (t₀ + n * ℓ) 0 ^ (1 / 2 : ℝ)) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ ≤ B * (ENNReal.ofReal (K * Real.exp (γ * (T - a)) * Real.exp (η * |T|)) *
          ENNReal.ofReal (sumConst δ ℓ (2 * η) 2 * (1 + 0))) := by
        gcongr
        exact tsum_occKappa_sqrt_le hδ hℓ ht₀ (by positivity) ha le_rfl
    _ = B * ENNReal.ofReal (K * Real.exp (γ * (T - a)) * (Real.exp (η * |T|) * sumConst δ ℓ (2 * η) 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring

/-- **One generation** (blueprint C.12.1 Step 6): `E[e^{−γT} ∫ e^{dt_n}|v||φ(Y − T, g, Z)|] ≤
(∫|v|) K e^{−γa} e^{−ηT + η(a + δt_n) + η²t_n}` (every real `T`). -/
theorem lintegral_gen_le (hW : IsWhiteNoise P W) (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) (hZ : IsMarks P W R t₀ ℓ Z ν)
    (hφ : Measurable fun p : ℝ × C(PBall d ρ, ℝ) × 𝒵 => φ p.1 p.2.1 p.2.2) {η K : ℝ} (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hpt : ∀ (t T : ℝ) (x : Rd d) {S : Set (Rd d)} {Zx : Ω → 𝒵}, 0 ≤ t →
      Measurable[wnsSigma P W S (Real.exp (-t))] Zx → P.map Zx = ν →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (d * t) *
          |φ (height P W Q a t x ω - T) (prof P W ρ t x ω) (Zx ω)|) ∂P ≤
        ENNReal.ofReal (K * Real.exp (γ * (T - a))) * occKappa δ a (2 * η) t T ^ (1 / 2 : ℝ))
    {v : Rd d → ℝ} (hv : Measurable v) (T : ℝ) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-(γ * T))) * absGen P W Q a ρ (t₀ + n * ℓ) T φ (Z n) v ω ∂P ≤
      (∫⁻ x, ENNReal.ofReal |v x|) * ENNReal.ofReal (K * Real.exp (-(γ * a)) *
        Real.exp (-(η * T) + (η * (a + δ * (t₀ + n * ℓ)) + η ^ 2 * (t₀ + n * ℓ)))) := by
  have := hW.isProbabilityMeasure
  have htn : 0 ≤ t₀ + n * ℓ := by positivity
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h := (lintegral_absGen_le hφ (hZ.meas n) hv fun x => hpt _ T x htn (hZ.loc n x) (hZ.law n x)).trans
    (mul_le_mul' le_rfl (mul_le_mul' le_rfl (occKappa_sqrt_le_exp (δ := δ) (a := a) hη htn T)))
  rw [← ENNReal.ofReal_mul (by positivity)] at h
  exact (mul_le_mul' le_rfl h).trans (le_of_eq (ofReal_exp_mul_mul_eq _ K _ T))

end Expect

end MinkowskiContent.CoarseOcc
