import MinkowskiContent.CoarseOcc.Assembly

/-!
# Theorem 12.1, subcritical form (blueprint C.12.1; packet MC-6)

Source: [MC] §12, Theorem 12.1; blueprint `blueprint/C.md` **C.12.1** (Steps 0–7). Notation as in `CoarseOcc.Defs`.

* **`theorem12_1_fixed`** — **fixed weight** (Steps 0–5): a.s. on `E_a(K)`,
  `e^{−γT_j} Σ_n e^{dt_n} ∫ w(x) φ(Y^a_{t_n}(x) − T_j, g_{t_n,x}, Z_n(x)) dx → c_φ H^a_∞(w)`, `T_j = √j + b₀`,
  `c_φ = cPhi ℓ γ (profLaw d ρ γ) ν φ`.

**[CHANGED: window length]** The window is `L(T) = ℓ⌊εT/ℓ⌋` (linear in `T`, with a small `ε > 0` fixed in Step 0) instead
of the blueprint's `ℓ⌈b log(2 + T)/ℓ⌉`: every error term is then `≤ C(1 + T)² e^{−cT}` for one rate `c > 0`
(`e^{−κL} ≤ e^{κℓ}e^{−κεT}`; the envelope constants `e^{v₀L}` of `ψ_L` are absorbed by `ε v₀ ≤ c₀/2`), which is summable
along `T_j = √j + b₀`. Only `L(T) → ∞` and the summability are used.

Step 0 (`theorem12_1_fixed`): `p = min(P, 2)`, `η₀ = η/2`, `R' = max(R, ρ + 1)`, `ε`, `c`; Steps 1–2: `lintegral_pastErr_le`,
`lintegral_firstGens_le`; Step 3: `abs_profOcc_sub_occJ_le` with the window marks (`isMarks_winMk`) and MC-4's (B)
(`exists_theorem11_2_B`, constants independent of the characteristic and the marks) for `ψ_L` (`isEnvelope_psiW`);
Step 4: `charConst_psiW` and MC-5's (G*4) `ProfChar.exists_abs_cPhi_winLaw_sub_le`; Step 5: summed Borel–Cantelli.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (wnsSigma)
open MinkowskiContent.Filtration (height)
open MinkowskiContent.Chaos (IsParam barrier harmLim)
open MinkowskiContent.Profile (PBall prof winProf ProfChar refPairLaw winLaw profLaw cPhi)
open MinkowskiContent.Occupation (IsMarks IsEnvelope occKappa occJ occJW charConst sumConst)

namespace MinkowskiContent.CoarseOcc

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
  {𝒵 : Type*} [MeasurableSpace 𝒵] {ρ : ℝ}

/-! ## Real inequalities for Step 5 -/

/-- The window length `L = ℓ⌊εT/ℓ⌋`: `εT − ℓ ≤ L ≤ εT` and `⌊εT/ℓ⌋ ≤ εT/ℓ` (`ε, T ≥ 0`, `ℓ > 0`). -/
theorem floor_window_bounds {ε ℓ T : ℝ} (hε : 0 ≤ ε) (hℓ : 0 < ℓ) (hT : 0 ≤ T) :
    (⌊ε * T / ℓ⌋₊ : ℝ) ≤ ε * T / ℓ ∧ (⌊ε * T / ℓ⌋₊ : ℝ) * ℓ ≤ ε * T ∧ ε * T - ℓ ≤ (⌊ε * T / ℓ⌋₊ : ℝ) * ℓ := by
  have h0 : 0 ≤ ε * T / ℓ := by positivity
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one (ε * T / ℓ)
  refine ⟨h1, ?_, ?_⟩
  · calc (⌊ε * T / ℓ⌋₊ : ℝ) * ℓ ≤ ε * T / ℓ * ℓ := mul_le_mul_of_nonneg_right h1 hℓ.le
      _ = ε * T := by field_simp
  · have h3 : ε * T / ℓ * ℓ = ε * T := by field_simp
    nlinarith

/-- `T ≤ (1 + T)²`, `1 + T ≤ (1 + T)²`, `1 ≤ (1 + T)²` (`T ≥ 0`). -/
theorem le_one_add_sq {T : ℝ} (hT : 0 ≤ T) : T ≤ (1 + T) ^ 2 ∧ 1 + T ≤ (1 + T) ^ 2 ∧ 1 ≤ (1 + T) ^ 2 := by
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- The first generations, real form: `K m e^{−ηT + ηa + (ηδ+η²)(t₀ + mℓ)} ≤ K e^{ηa + (ηδ+η²)t₀}(ε/ℓ)(1 + T)² e^{−cT}`. -/
theorem firstGens_real_le {K η δ a t₀ ℓ ε c T m : ℝ} (hK : 0 ≤ K) (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hℓ : 0 < ℓ)
    (hT : 0 ≤ T) (hm0 : 0 ≤ m) (hε0 : 0 ≤ ε) (hm : m ≤ ε * T / ℓ) (hmL : m * ℓ ≤ ε * T)
    (hε : (η * δ + η ^ 2) * ε ≤ η / 2) (hc : c ≤ η / 2) :
    K * (m * Real.exp (-(η * T) + η * a + (η * δ + η ^ 2) * (t₀ + m * ℓ))) ≤
      K * Real.exp (η * a + (η * δ + η ^ 2) * t₀) * (ε / ℓ) * ((1 + T) ^ 2 * Real.exp (-(c * T))) := by
  have hv : 0 ≤ η * δ + η ^ 2 := by positivity
  have hm' : m ≤ ε / ℓ * (1 + T) ^ 2 := by
    have hεℓ : 0 ≤ ε / ℓ := div_nonneg hε0 hℓ.le
    calc m ≤ ε * T / ℓ := hm
      _ = ε / ℓ * T := by ring
      _ ≤ ε / ℓ * (1 + T) ^ 2 := mul_le_mul_of_nonneg_left (le_one_add_sq hT).1 hεℓ
  have hE : Real.exp (-(η * T) + η * a + (η * δ + η ^ 2) * (t₀ + m * ℓ)) ≤
      Real.exp (η * a + (η * δ + η ^ 2) * t₀) * Real.exp (-(c * T)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h1 : (η * δ + η ^ 2) * (m * ℓ) ≤ (η * δ + η ^ 2) * (ε * T) := mul_le_mul_of_nonneg_left hmL hv
    have h2 : (η * δ + η ^ 2) * (ε * T) ≤ η / 2 * T := by nlinarith
    nlinarith
  have hpos : 0 ≤ Real.exp (-(η * T) + η * a + (η * δ + η ^ 2) * (t₀ + m * ℓ)) := (Real.exp_pos _).le
  calc K * (m * Real.exp (-(η * T) + η * a + (η * δ + η ^ 2) * (t₀ + m * ℓ)))
      ≤ K * (ε / ℓ * (1 + T) ^ 2 * (Real.exp (η * a + (η * δ + η ^ 2) * t₀) * Real.exp (-(c * T)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul hm' hE hpos ?_) hK
        exact (hm0.trans hm')
    _ = K * Real.exp (η * a + (η * δ + η ^ 2) * t₀) * (ε / ℓ) * ((1 + T) ^ 2 * Real.exp (-(c * T))) := by ring

/-- The omitted past, real form: `K e^{−κL} S (1 + T) ≤ K e^{κℓ} S (1 + T)² e^{−cT}` for `L ≥ εT − ℓ`, `c ≤ κε`. -/
theorem pastErr_real_le {K κ ε ℓ c S T L : ℝ} (hK : 0 ≤ K) (hκ : 0 < κ) (hLge : ε * T - ℓ ≤ L) (hc : c ≤ κ * ε)
    (hT : 0 ≤ T) (hS : 0 ≤ S) :
    K * (Real.exp (-(κ * L)) * (S * (1 + T))) ≤ K * Real.exp (κ * ℓ) * S * ((1 + T) ^ 2 * Real.exp (-(c * T))) := by
  have hE : Real.exp (-(κ * L)) ≤ Real.exp (κ * ℓ) * Real.exp (-(c * T)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith
  have h1 : S * (1 + T) ≤ S * (1 + T) ^ 2 := mul_le_mul_of_nonneg_left (le_one_add_sq hT).2.1 hS
  calc K * (Real.exp (-(κ * L)) * (S * (1 + T)))
      ≤ K * ((Real.exp (κ * ℓ) * Real.exp (-(c * T))) * (S * (1 + T) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hE h1 (by positivity) (by positivity)) hK
    _ = K * Real.exp (κ * ℓ) * S * ((1 + T) ^ 2 * Real.exp (-(c * T))) := by ring

/-- The window, real form of MC-4's (B) bound with `A₁ = K e^{v₁L}`, `A_p = K e^{v_pL}`, `L ≤ εT`. -/
theorem windowB_real_le {CB K v₁ vp c₀ p γ ε c T L : ℝ} (hCB : 0 ≤ CB) (hK : 0 ≤ K) (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hT : 0 ≤ T) (hLle : L ≤ ε * T) (hv₁ : 0 ≤ v₁) (hvp : 0 ≤ vp) (h1 : v₁ * ε ≤ c₀ / 2)
    (h2 : vp * ε ≤ (p - 1) * γ / 2) (hc1 : c ≤ p * c₀ / 2) (hc2 : c ≤ (p - 1) * γ / 2) :
    CB * ((K * Real.exp (v₁ * L)) ^ p * Real.exp (-(c₀ * p * T)) +
        K * Real.exp (vp * L) * (1 + T) ^ p * Real.exp (-((p - 1) * γ * T))) ≤
      CB * (K ^ p + K) * ((1 + T) ^ 2 * Real.exp (-(c * T))) := by
  have hp0 : 0 < p := by linarith
  have hsq := le_one_add_sq hT
  have hA : (K * Real.exp (v₁ * L)) ^ p * Real.exp (-(c₀ * p * T)) ≤ K ^ p * ((1 + T) ^ 2 * Real.exp (-(c * T))) := by
    rw [Real.mul_rpow hK (Real.exp_pos _).le, ← Real.exp_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hK _)
    rw [← Real.exp_add]
    calc Real.exp (v₁ * L * p + -(c₀ * p * T)) ≤ Real.exp (-(c * T)) := by
          rw [Real.exp_le_exp]
          have h3 : v₁ * L ≤ v₁ * (ε * T) := mul_le_mul_of_nonneg_left hLle hv₁
          have h4 : v₁ * (ε * T) ≤ c₀ / 2 * T := by nlinarith
          nlinarith
      _ ≤ (1 + T) ^ 2 * Real.exp (-(c * T)) := le_mul_of_one_le_left (Real.exp_pos _).le hsq.2.2
  have hB : K * Real.exp (vp * L) * (1 + T) ^ p * Real.exp (-((p - 1) * γ * T)) ≤
      K * ((1 + T) ^ 2 * Real.exp (-(c * T))) := by
    have h5 : (1 + T) ^ p ≤ (1 + T) ^ 2 := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hp2
    have h6 : Real.exp (vp * L) * Real.exp (-((p - 1) * γ * T)) ≤ Real.exp (-(c * T)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h3 : vp * L ≤ vp * (ε * T) := mul_le_mul_of_nonneg_left hLle hvp
      have h4 : vp * (ε * T) ≤ (p - 1) * γ / 2 * T := by nlinarith
      nlinarith
    calc K * Real.exp (vp * L) * (1 + T) ^ p * Real.exp (-((p - 1) * γ * T))
        = K * ((1 + T) ^ p * (Real.exp (vp * L) * Real.exp (-((p - 1) * γ * T)))) := by ring
      _ ≤ K * ((1 + T) ^ 2 * Real.exp (-(c * T))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul h5 h6 (by positivity) (by positivity)) hK
  calc CB * ((K * Real.exp (v₁ * L)) ^ p * Real.exp (-(c₀ * p * T)) +
        K * Real.exp (vp * L) * (1 + T) ^ p * Real.exp (-((p - 1) * γ * T)))
      ≤ CB * (K ^ p * ((1 + T) ^ 2 * Real.exp (-(c * T))) + K * ((1 + T) ^ 2 * Real.exp (-(c * T)))) :=
        mul_le_mul_of_nonneg_left (add_le_add hA hB) hCB
    _ = CB * (K ^ p + K) * ((1 + T) ^ 2 * Real.exp (-(c * T))) := by ring

/-- A summable bound `Σ_k B · ofReal(C f_k) < ∞` (`B ≠ ∞`, `f ≥ 0` summable). -/
theorem tsum_mul_ofReal_ne_top {B : ℝ≥0∞} (hB : B ≠ ⊤) {C : ℝ} (hC : 0 ≤ C) {f : ℕ → ℝ} (hf0 : ∀ k, 0 ≤ f k)
    (hf : Summable f) : ∑' k, B * ENNReal.ofReal (C * f k) ≠ ⊤ := by
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg hC (hf0 k)) (hf.mul_left C)]
  exact ENNReal.mul_ne_top hB ENNReal.ofReal_ne_top

/-- `x * (A / (2 (x + 1))) ≤ A / 2` for `x ≥ 0`, `A ≥ 0`. -/
theorem mul_div_two_mul_add_one_le {x A : ℝ} (hx : 0 ≤ x) (hA : 0 ≤ A) : x * (A / (2 * (x + 1))) ≤ A / 2 := by
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
  nlinarith

/-! ## Theorem 12.1 with a fixed weight -/

/-- **Theorem 12.1, fixed weight** (blueprint C.12.1 Steps 0–5; [MC] Theorem 12.1): for marks with (Z1)–(Z3), a
characteristic with (12.1)–(12.2) at `r = 1` and `r = P > 1`, `a > 0`, a bounded Borel weight `w` vanishing off the
compact `K` and every real `b₀`: a.s. on `E_a(K)`,
`e^{−γT_j} Σ_n e^{dt_n} ∫ w(x) φ(Y^a_{t_n}(x) − T_j, g_{t_n,x}, Z_n(x)) dx → c_φ H^a_∞(w)`, `T_j = √j + b₀`. -/
theorem theorem12_1_fixed [NeZero d] (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) (hρ : 0 < ρ)
    {R t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵} [IsProbabilityMeasure ν]
    (hZ : IsMarks P W R t₀ ℓ Z ν) {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ} {η κ C P' : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    (hC : 0 ≤ C) (hP' : 1 < P') (hφ1 : ProfChar ν φ γ η κ C 1) (hφP : ProfChar ν φ γ η κ C P') {a : ℝ}
    (ha : 0 < a) {K : Set (Rd d)} (hK : IsCompact K) {w : Rd d → ℝ} (hwm : Measurable w) {Cw : ℝ}
    (hCw : ∀ x, |w x| ≤ Cw) (hwK : ∀ x, x ∉ K → w x = 0) (b₀ : ℝ) :
    ∀ᵐ ω ∂P, ω ∈ barrier P W Q a K →
      Tendsto (fun j : ℕ => profOcc P W γ Q a ρ t₀ ℓ (√(j : ℝ) + b₀) φ Z (fun _ => w) ω) atTop
        (𝓝 (cPhi ℓ γ (profLaw d ρ γ) ν φ * harmLim P W γ δ Q a w ω)) := by
  have := hW.isProbabilityMeasure
  have hγ := hp.γ_pos
  have hδ := hp.δ_pos
  have hwc : HasCompactSupport w := HasCompactSupport.intro hK hwK
  have hφm := hφ1.measurable
  -- the mass of the weight
  set Bw : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal |w x| with hBwdef
  have hBw : Bw ≠ ⊤ := by
    have h := (MinkowskiContent.Occupation.integrable_of_compact hwm hwc hCw).2
    rw [HasFiniteIntegral] at h
    simp_rw [Real.enorm_eq_ofReal_abs] at h
    exact h.ne
  /- Step 0: the exponents, the rates and the window length. -/
  set p : ℝ := min P' 2 with hpdef
  have hp1 : 1 < p := lt_min hP' one_lt_two
  have hp2 : p ≤ 2 := min_le_right _ _
  have hpP : p ≤ P' := min_le_left _ _
  have hp0 : 0 < p := by linarith
  have hp10 : 0 < p - 1 := by linarith
  set η₀ : ℝ := η / 2 with hη₀def
  have hη₀ : 0 < η₀ := by positivity
  have hη₀η : η₀ ≤ η := by linarith
  set R' : ℝ := max R (ρ + 1) with hR'def
  obtain ⟨Kenv, hKenv0, hKenv⟩ := isEnvelope_psiW hp hρ hφ1 hφP hC hp1.le hpP hη₀.le hη₀η
  obtain ⟨CB, c₀, hCB0, hc₀, hB⟩ := MinkowskiContent.Occupation.exists_theorem11_2_B
    (𝒵 := (ℝ × C(PBall d ρ, ℝ)) × 𝒵) hW hp ha ht₀ hℓ R' hp1 hp2 hη₀ hwm hwc hCw
  obtain ⟨K₂, hK₂0, hK₂⟩ := exists_point_le (P := P) hW hp hρ.le hφ1 hC
  obtain ⟨K₁, hK₁0, hK₁⟩ := exists_point_diff_le (P := P) hW hp hρ.le hφ1 hC hκ
  obtain ⟨C4, hC4⟩ := hφ1.exists_abs_cPhi_winLaw_sub_le hC hη hκ hρ ℓ
  have hC40 : 0 ≤ C4 := by
    have h := hC4 0 le_rfl
    rw [mul_zero, neg_zero, Real.exp_zero, mul_one] at h
    exact (abs_nonneg _).trans h
  set v₁ : ℝ := η₀ * δ + 2 * η₀ ^ 2 with hv₁def
  set vp : ℝ := d * (p - 1) + η₀ * δ + 2 * η₀ ^ 2 with hvpdef
  have hv₁ : 0 ≤ v₁ := by positivity
  have hvp : 0 ≤ vp := by positivity
  set ε : ℝ := min (c₀ / (2 * (v₁ + 1))) (min ((p - 1) * γ / (2 * (vp + 1)))
    (η / (2 * ((η * δ + η ^ 2) + 1)))) with hεdef
  have hε0 : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hε1 : v₁ * ε ≤ c₀ / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hv₁).trans (mul_div_two_mul_add_one_le hv₁ hc₀.le)
  have hε2 : vp * ε ≤ (p - 1) * γ / 2 :=
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hvp).trans
      (mul_div_two_mul_add_one_le hvp (by positivity))
  have hε3 : (η * δ + η ^ 2) * ε ≤ η / 2 :=
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)).trans
      (mul_div_two_mul_add_one_le (by positivity) hη.le)
  set c : ℝ := min (κ * ε) (min (η / 2) (min (p * c₀ / 2) ((p - 1) * γ / 2))) with hcdef
  have hc : 0 < c := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hcκ : c ≤ κ * ε := min_le_left _ _
  have hcη : c ≤ η / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hc₀' : c ≤ p * c₀ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcγ : c ≤ (p - 1) * γ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the sequence `T_k = √(k + j₀) + b₀ ≥ 0` and the windows `L_k = m_k ℓ`, `m_k = ⌊εT_k/ℓ⌋`
  set j₀ := ⌈b₀ ^ 2⌉₊ with hj₀
  set Tk : ℕ → ℝ := fun k => √((k + j₀ : ℕ) : ℝ) + b₀ with hTkdef
  have hTk : ∀ k, 0 ≤ Tk k := fun k => sqrt_add_nonneg b₀ k
  set mk : ℕ → ℕ := fun k => ⌊ε * Tk k / ℓ⌋₊ with hmkdef
  have hwin : ∀ k, ((mk k : ℝ) ≤ ε * Tk k / ℓ) ∧ (mk k : ℝ) * ℓ ≤ ε * Tk k ∧ ε * Tk k - ℓ ≤ (mk k : ℝ) * ℓ :=
    fun k => floor_window_bounds hε0.le hℓ (hTk k)
  have hsum : Summable fun k => (1 + Tk k) ^ 2 * Real.exp (-(c * Tk k)) := summable_sq_mul_exp_neg hc b₀
  have hsum0 : ∀ k, 0 ≤ (1 + Tk k) ^ 2 * Real.exp (-(c * Tk k)) := fun k => by positivity
  /- Steps 1–2: the omitted past and the first generations. -/
  have hE1 : ∀ k, ∫⁻ ω, firstGens P W γ Q a ρ t₀ ℓ (Tk k) φ Z w (mk k) ω ∂P ≤
      Bw * ENNReal.ofReal ((K₂ * Real.exp (-(γ * a)) * Real.exp (η * a + (η * δ + η ^ 2) * t₀) * (ε / ℓ)) *
        ((1 + Tk k) ^ 2 * Real.exp (-(c * Tk k)))) := by
    intro k
    refine (lintegral_firstGens_le hW hp ht₀ hℓ hZ hφm hη.le hK₂0
      (fun t T x _ _ ht hZx hlaw => hK₂ t a T x ht hZx hlaw) hwm (Tk k) (mk k)).trans ?_
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
    exact firstGens_real_le (by positivity) hη.le hδ.le hℓ (hTk k) (Nat.cast_nonneg _) hε0.le (hwin k).1
      (hwin k).2.1 hε3 hcη
  have hE2 : ∀ k, ∫⁻ ω, pastErr P W γ Q a ρ t₀ ℓ (Tk k) φ Z w (mk k) ω ∂P ≤
      Bw * ENNReal.ofReal ((K₁ * Real.exp (-(γ * a)) * Real.exp (κ * ℓ) * sumConst δ ℓ (2 * η) 2) *
        ((1 + Tk k) ^ 2 * Real.exp (-(c * Tk k)))) := by
    intro k
    refine (lintegral_pastErr_le hW hp ha ht₀ hℓ hZ hφm hη hK₁0
      (fun t L T x _ _ hL hLt hZx hlaw => hK₁ t L a T x hL hLt hZx hlaw) hwm (hTk k) (mk k)).trans ?_
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
    exact pastErr_real_le (by positivity) hκ (hwin k).2.2 hcκ (hTk k)
      (MinkowskiContent.Occupation.sumConst_nonneg hδ hℓ (by positivity) two_pos)
  /- Step 3: the retained window, MC-4's (B) for `ψ_L` with the window marks. -/
  have hZk : ∀ k, IsMarks P W R' t₀ ℓ (winMk P W ρ t₀ ℓ (mk k) Z) ((refPairLaw d ρ (mk k * ℓ)).prod ν) :=
    fun k => isMarks_winMk hW hρ.le ht₀ hℓ hZ (le_max_right _ _) (le_max_left _ _) (mk k)
  have hE3 : ∀ k, ∫⁻ ω, ‖occJ P W γ Q a t₀ ℓ (Tk k) (psiW d Q (mk k * ℓ) φ) (winMk P W ρ t₀ ℓ (mk k) Z) w ω -
      charConst γ ℓ ((refPairLaw d ρ (mk k * ℓ)).prod ν) (psiW d Q (mk k * ℓ) φ) *
        harmLim P W γ δ Q a w ω‖ₑ ^ p ∂P ≤
      ENNReal.ofReal ((CB * (Kenv ^ p + Kenv)) * ((1 + Tk k) ^ 2 * Real.exp (-(c * Tk k)))) := by
    intro k
    have hL : 0 ≤ (mk k : ℝ) * ℓ := by positivity
    refine (hB _ _ _ _ _ (hZk k) (hKenv _ hL) (by positivity) (by positivity) (Tk k) (hTk k)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    exact windowB_real_le hCB0 hKenv0 hp1 hp2 (hTk k) (hwin k).2.1 hv₁ hvp hε1 hε2 hc₀' hcγ
  /- Step 5: summed Borel–Cantelli. -/
  have hA1 : ∀ᵐ ω ∂P, Tendsto (fun k => firstGens P W γ Q a ρ t₀ ℓ (Tk k) φ Z w (mk k) ω) atTop (𝓝 0) := by
    refine ae_tendsto_zero_of_tsum_lintegral_ne_top' (fun k => ?_) ?_
    · exact (measurable_const.mul (Finset.measurable_fun_sum _ fun n _ =>
        measurable_absGen hφm Q a _ _ (hZ.meas n) hwm)).aemeasurable
    · exact ne_top_of_le_ne_top (tsum_mul_ofReal_ne_top hBw (by positivity) hsum0 hsum)
        (ENNReal.tsum_le_tsum hE1)
  have hA2 : ∀ᵐ ω ∂P, Tendsto (fun k => pastErr P W γ Q a ρ t₀ ℓ (Tk k) φ Z w (mk k) ω) atTop (𝓝 0) := by
    refine ae_tendsto_zero_of_tsum_lintegral_ne_top' (fun k => ?_) ?_
    · exact (measurable_const.mul (Measurable.tsum fun n =>
        measurable_difGen hφm Q a _ _ _ (hZ.meas _) hwm)).aemeasurable
    · refine ne_top_of_le_ne_top (tsum_mul_ofReal_ne_top hBw ?_ hsum0 hsum) (ENNReal.tsum_le_tsum hE2)
      have := MinkowskiContent.Occupation.sumConst_nonneg hδ hℓ (by positivity : (0 : ℝ) < 2 * η) two_pos
      positivity
  have hA3 : ∀ᵐ ω ∂P, Tendsto (fun k => occJ P W γ Q a t₀ ℓ (Tk k) (psiW d Q (mk k * ℓ) φ)
      (winMk P W ρ t₀ ℓ (mk k) Z) w ω - charConst γ ℓ ((refPairLaw d ρ (mk k * ℓ)).prod ν)
        (psiW d Q (mk k * ℓ) φ) * harmLim P W γ δ Q a w ω) atTop (𝓝 0) := by
    refine MinkowskiContent.Occupation.ae_tendsto_zero_of_tsum_lintegral_ne_top hp0 (fun k => ?_) ?_
    · have hL : 0 ≤ (mk k : ℝ) * ℓ := by positivity
      exact ((MinkowskiContent.Occupation.measurable_occJW Q a ht₀ hℓ γ _ (hKenv _ hL).meas (hZk k).meas
        fun _ => hwm).sub (measurable_const.mul (MinkowskiContent.Chaos.measurable_harmLim γ δ Q a hwm))).aemeasurable
    · refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hE3)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (by positivity) (hsum0 k))
        (hsum.mul_left _)]
      exact ENNReal.ofReal_ne_top
  have hA4 : ∀ᵐ ω ∂P, ∀ k, ∑' n : ℕ, absGen P W Q a ρ (t₀ + n * ℓ) (Tk k) φ (Z n) w ω ≠ ⊤ := by
    refine ae_all_iff.2 fun k => ?_
    have h := lintegral_tsum_absGen_le hW hp ha ht₀ hℓ hZ hφm hη hK₂0
      (fun t T x _ _ ht hZx hlaw => hK₂ t a T x ht hZx hlaw) (ws := fun _ => w) (fun _ => hwm) (B := Bw)
      (fun _ => le_rfl) (Tk k)
    have hm : AEMeasurable (fun ω => ∑' n : ℕ, absGen P W Q a ρ (t₀ + n * ℓ) (Tk k) φ (Z n) w ω) P :=
      (Measurable.tsum fun n => measurable_absGen hφm Q a _ _ (hZ.meas n) hwm).aemeasurable
    filter_upwards [ae_lt_top' hm (ne_top_of_le_ne_top (ENNReal.mul_ne_top hBw ENNReal.ofReal_ne_top) h)]
      with ω hω
    exact hω.ne
  /- Step 4: the constants of the windows converge to `c_φ`. -/
  have hTlim : Tendsto Tk atTop atTop :=
    tendsto_atTop_add_const_right _ b₀ (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat j₀)))
  have hcconv : Tendsto (fun k => charConst γ ℓ ((refPairLaw d ρ (mk k * ℓ)).prod ν) (psiW d Q (mk k * ℓ) φ))
      atTop (𝓝 (cPhi ℓ γ (profLaw d ρ γ) ν φ)) := by
    have hck : ∀ k, charConst γ ℓ ((refPairLaw d ρ (mk k * ℓ)).prod ν) (psiW d Q (mk k * ℓ) φ) =
        cPhi ℓ γ (winLaw d ρ γ (mk k * ℓ)) ν φ := fun k => charConst_psiW hp hρ hφ1 hC hη ℓ (by positivity)
    simp_rw [hck]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim0 : Tendsto (fun k => C4 * Real.exp (κ * ℓ) * Real.exp (-(κ * ε * Tk k))) atTop (𝓝 0) := by
      have h := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (hTlim.const_mul_atTop (by positivity : 0 < κ * ε))))
      have h2 := h.const_mul (C4 * Real.exp (κ * ℓ))
      rw [mul_zero] at h2
      refine h2.congr fun k => ?_
      simp only [Function.comp_apply]
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hlim0
    rw [Real.norm_eq_abs]
    refine (hC4 _ (by positivity)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC40
    rw [← Real.exp_add, Real.exp_le_exp]
    have := (hwin k).2.2
    nlinarith
  /- Conclusion on `E_a(K)`. -/
  filter_upwards [hA1, hA2, hA3, hA4] with ω h1 h2 h3 h4 hω
  have hev : ∀ᶠ k in atTop, pastErr P W γ Q a ρ t₀ ℓ (Tk k) φ Z w (mk k) ω ≠ ⊤ :=
    (h2.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))).mono fun k hk => (hk.trans ENNReal.one_lt_top).ne
  have hdec : ∀ᶠ k in atTop, ‖profOcc P W γ Q a ρ t₀ ℓ (Tk k) φ Z (fun _ => w) ω -
      occJ P W γ Q a t₀ ℓ (Tk k) (psiW d Q (mk k * ℓ) φ) (winMk P W ρ t₀ ℓ (mk k) Z) w ω‖ ≤
      (firstGens P W γ Q a ρ t₀ ℓ (Tk k) φ Z w (mk k) ω +
        pastErr P W γ Q a ρ t₀ ℓ (Tk k) φ Z w (mk k) ω).toReal :=
    hev.mono fun k hk => by
      rw [Real.norm_eq_abs]
      exact abs_profOcc_sub_occJ_le hφm hZ.meas hwm hwK (mk k) hω (h4 k) hk
  have herr : Tendsto (fun k => (firstGens P W γ Q a ρ t₀ ℓ (Tk k) φ Z w (mk k) ω +
      pastErr P W γ Q a ρ t₀ ℓ (Tk k) φ Z w (mk k) ω).toReal) atTop (𝓝 0) := by
    have h12 := h1.add h2
    rw [add_zero] at h12
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h12
    rw [ENNReal.toReal_zero] at this
    exact this
  have hSJ := squeeze_zero_norm' hdec herr
  have hlim : Tendsto (fun k => profOcc P W γ Q a ρ t₀ ℓ (Tk k) φ Z (fun _ => w) ω) atTop
      (𝓝 (cPhi ℓ γ (profLaw d ρ γ) ν φ * harmLim P W γ δ Q a w ω)) := by
    have h := (hSJ.add h3).add (hcconv.mul_const (harmLim P W γ δ Q a w ω))
    rw [zero_add, zero_add] at h
    exact h.congr fun k => by ring
  rw [← tendsto_add_atTop_iff_nat j₀]
  exact hlim

end MinkowskiContent.CoarseOcc
