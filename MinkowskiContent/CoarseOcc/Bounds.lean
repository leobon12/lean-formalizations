import MinkowskiContent.CoarseOcc.Defs

/-!
# Occupation with the coarse profile: the omitted past and the first generations (blueprint C.12.1 Steps 1–2)

Source: [MC] §12, proof of Theorem 12.1 ((12.4), (12.5)); blueprint `blueprint/C.md` **C.12.1** Steps 1, 2 and (i)
(**[CHANGED: no (6.2)/(6.3)]**, δ > 0). For one point `x` and one time `t` (marks `Zx` of the fine noise after `t`, law `ν`):

* `exists_point_le` — **(12.1) at one point**: `E[e^{dt}|φ(Y − T, g, Z)|] ≤ K e^{γ(T−a)} κ_t(T)^{1/2}`;
* `exists_point_diff_le` — **(12.2) at one point (the omitted past)**: for `0 ≤ L ≤ t`,
  `E[e^{dt}|φ(Y − T, g, Z) − φ(Y − T, g^{[L]}, Z)|] ≤ K e^{−κL} e^{γ(T−a)} κ_t(T)^{1/2}`;

with `κ_t(T) = occKappa δ a (2η) t T = E e^{−2η|a + δt + B_t − T|}`: freeze the mark (S0), (12.1)/(12.2) with `r = 1`, the
tilt (P3) by `γ` (`e^{dt}e^{−γ(Y−T)} = e^{γ(T−a)}e^{γX_t − γ²t/2}`, the height becomes `a + δt − X_t`), Cauchy–Schwarz,
and the uniform exponential moments (P4) of `g`, `g^{[L]}`, `e^L R`. Summing over the generations:

* `lintegral_absGen_le`, `lintegral_difGen_le` — one generation with a weight `v`;
* `tsum_occKappa_sqrt_le` — `Σ_n κ_{t_n}(T)^{1/2} ≤ C_Σ(1 + T)` (MC-4's time sum with `p = 2`); `occKappa_le_shift`;
* `occKappa_sqrt_le_exp` — `κ_t(T)^{1/2} ≤ e^{−ηT + η(a + δt) + η²t}` (Gaussian moment generating function).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (wnsSigma)
open ConformalDimension.Chaos (bandField)
open MinkowskiContent.Filtration (height)
open MinkowskiContent.Chaos (IsParam)
open MinkowskiContent.Profile (PBall prof winProf pastProf meanTC ProfChar kkC)
open MinkowskiContent.Occupation (driftExp occKappa sumConst)

namespace MinkowskiContent.CoarseOcc

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
  {𝒵 : Type*} [MeasurableSpace 𝒵] {ρ : ℝ}

/-! ## The time sums -/

/-- `κ_t(T) ≤ e^{η|T|} κ_t(0)` (`η ≥ 0`). -/
theorem occKappa_le_shift {δ a η t : ℝ} (hη : 0 ≤ η) (T : ℝ) :
    occKappa δ a η t T ≤ ENNReal.ofReal (Real.exp (η * |T|)) * occKappa δ a η t 0 := by
  unfold occKappa
  rw [← MinkowskiContent.Occupation.driftExp_const_mul δ a t _
    (MinkowskiContent.Occupation.measurable_exp_neg_abs_sub η 0)]
  refine MinkowskiContent.Occupation.driftExp_mono δ a t fun y => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h1 : |y - 0| ≤ |y - T| + |T| := by
    rw [sub_zero]
    calc |y| = |(y - T) + T| := by ring_nf
      _ ≤ |y - T| + |T| := abs_add_le _ _
  nlinarith [mul_le_mul_of_nonneg_left h1 hη]

/-- **The time sum** in `[0, ∞]` (MC-4's `summable_and_tsum_occKappa_rpow_le` with `p = 2`):
`Σ_n κ_{t₀+nℓ}(T)^{1/2} ≤ C_Σ (1 + T)` for `T ≥ 0`. -/
theorem tsum_occKappa_sqrt_le {δ ℓ t₀ η a : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ) (ht₀ : 0 ≤ t₀) (hη : 0 < η)
    (ha : 0 < a) {T : ℝ} (hT : 0 ≤ T) :
    ∑' n : ℕ, occKappa δ a η (t₀ + n * ℓ) T ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (sumConst δ ℓ η 2 * (1 + T)) := by
  obtain ⟨hs, hle⟩ := MinkowskiContent.Occupation.summable_and_tsum_occKappa_rpow_le hδ hℓ ht₀ hη two_pos ha hT
  have e : ∀ n : ℕ, occKappa δ a η (t₀ + n * ℓ) T ^ (1 / 2 : ℝ) =
      ENNReal.ofReal ((occKappa δ a η (t₀ + n * ℓ) T).toReal ^ (1 / 2 : ℝ)) := by
    intro n
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
      ENNReal.ofReal_toReal (MinkowskiContent.Occupation.occKappa_ne_top _ _ _ _ _ hη.le)]
  simp_rw [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => Real.rpow_nonneg ENNReal.toReal_nonneg _) hs]
  exact ENNReal.ofReal_le_ofReal hle

/-- `κ_t(T)^{1/2} ≤ e^{−ηT + η(a + δt) + η²t}` for `κ = occKappa δ a (2η) t T` (`η ≥ 0`, `t ≥ 0`). -/
theorem occKappa_sqrt_le_exp {δ a η t : ℝ} (hη : 0 ≤ η) (ht : 0 ≤ t) (T : ℝ) :
    occKappa δ a (2 * η) t T ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.exp (-(η * T) + (η * (a + δ * t) + η ^ 2 * t))) := by
  have h := MinkowskiContent.Occupation.occKappa_le_exp_neg (δ := δ) (a := a) (by positivity : 0 ≤ 2 * η) ht T
  refine (ENNReal.rpow_le_rpow h (by norm_num)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num), ← Real.exp_mul]
  congr 2
  ring

/-! ## One point: (12.1) and (12.2) after the tilt -/

/-- `‖γ m_t‖ ≤ c = |γ| C_k ρ²/2`. -/
theorem norm_smul_meanTC_le (γ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖(γ • meanTC ρ t : C(PBall d ρ, ℝ))‖ ≤ |γ| * (kkC d * ρ ^ 2 / 2) := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (MinkowskiContent.Profile.norm_meanTC_le ht) (abs_nonneg _)

/-- **(12.1) at one point** (blueprint C.12.1 Step 2 and (i)): for `t ≥ 0` and a mark `Zx` of the fine noise after `t`
with law `ν`, `E[e^{dt}|φ(Y^a_t(x) − T, g_{t,x}, Zx)|] ≤ K e^{γ(T−a)} κ_t(T)^{1/2}`, `K` uniform in `t, x, a, T`. -/
theorem exists_point_le (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) (hρ : 0 ≤ ρ)
    {ν : Measure 𝒵} {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ} {η κ C : ℝ} (hφ : ProfChar ν φ γ η κ C 1) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (t a T : ℝ) (x : Rd d) {S : Set (Rd d)} {Zx : Ω → 𝒵}, 0 ≤ t →
      Measurable[wnsSigma P W S (Real.exp (-t))] Zx → P.map Zx = ν →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (d * t) *
          |φ (height P W Q a t x ω - T) (prof P W ρ t x ω) (Zx ω)|) ∂P ≤
        ENNReal.ofReal (K * Real.exp (γ * (T - a))) * occKappa δ a (2 * η) t T ^ (1 / 2 : ℝ) := by
  obtain ⟨K₂, hK₂, hK₂b⟩ := MinkowskiContent.Profile.exists_lintegral_exp_norm_prof_le (P := P) hW hρ (2 * C)
  set c : ℝ := |γ| * (kkC d * ρ ^ 2 / 2) with hc
  have hc0 : 0 ≤ c := by have := MinkowskiContent.Profile.kkC_nonneg (d := d); positivity
  set K : ℝ := (C ^ 2 * Real.exp (2 * C * c) * K₂) ^ (1 / 2 : ℝ) with hK
  refine ⟨K, Real.rpow_nonneg (by positivity) _, ?_⟩
  intro t a T x S Zx ht hZ hlaw
  have hφm := hφ.measurable
  have hΨ : Measurable fun q : (ℝ × C(PBall d ρ, ℝ) × C(PBall d ρ, ℝ)) × 𝒵 =>
      ENNReal.ofReal (Real.exp (d * t) * |φ (a + Q * t - q.1.1 - T) q.1.2.1 q.2|) :=
    (measurable_const.mul (hφm.comp ((((measurable_const.sub measurable_fst.fst).sub_const T)).prodMk
      (measurable_fst.snd.fst.prodMk measurable_snd))).abs).ennreal_ofReal
  have h1 := lintegral_freeze_prof (P := P) hW ρ (le_refl (0 : ℝ)) x hZ hΨ
  rw [hlaw] at h1
  have hH : Measurable fun q : C(PBall d ρ, ℝ) × C(PBall d ρ, ℝ) =>
      ENNReal.ofReal (C * Real.exp (C * ‖q.1‖)) :=
    (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul
      (continuous_norm.measurable.comp measurable_fst)))).ennreal_ofReal
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (d * t) *
          |φ (height P W Q a t x ω - T) (prof P W ρ t x ω) (Zx ω)|) ∂P
      = ∫⁻ ω, ∫⁻ z, ENNReal.ofReal (Real.exp (d * t) *
          |φ (height P W Q a t x ω - T) (prof P W ρ t x ω) z|) ∂ν ∂P := h1
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (d * t) *
          Real.exp (-(γ * (height P W Q a t x ω - T)) - η * |height P W Q a t x ω - T|)) *
          ENNReal.ofReal (C * Real.exp (C * ‖(prof P W ρ t x ω, winProf P W ρ 0 t x ω).1‖)) ∂P := by
        refine lintegral_mono fun ω => ?_
        set u := height P W Q a t x ω - T
        set g := prof P W ρ t x ω
        have hm : Measurable fun z => ENNReal.ofReal (|φ u g z| ^ (1 : ℝ)) :=
          ((hφ.measurable_apply u g).abs.pow_const _).ennreal_ofReal
        have e : ∀ z, ENNReal.ofReal (Real.exp (d * t) * |φ u g z|) =
            ENNReal.ofReal (Real.exp (d * t)) * ENNReal.ofReal (|φ u g z| ^ (1 : ℝ)) := fun z => by
          rw [Real.rpow_one, ENNReal.ofReal_mul (Real.exp_pos _).le]
        simp_rw [e]
        rw [lintegral_const_mul _ hm]
        refine (mul_le_mul' le_rfl (hφ.bound u g)).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    _ ≤ ENNReal.ofReal (Real.exp (γ * (T - a))) *
          ((∫⁻ ω, ENNReal.ofReal (C * Real.exp (C * ‖(prof P W ρ t x ω + γ • meanTC ρ t,
            winProf P W ρ 0 t x ω + γ • meanTC ρ 0).1‖)) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) *
            occKappa δ a (2 * η) t T ^ (1 / 2 : ℝ)) :=
        lintegral_tilt_cs_le hW hp ρ le_rfl ht x a T η hH
    _ ≤ ENNReal.ofReal (Real.exp (γ * (T - a))) *
          (ENNReal.ofReal K * occKappa δ a (2 * η) t T ^ (1 / 2 : ℝ)) := by
        refine mul_le_mul' le_rfl (mul_le_mul' ?_ le_rfl)
        rw [hK, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        calc ∫⁻ ω, ENNReal.ofReal (C * Real.exp (C * ‖(prof P W ρ t x ω + γ • meanTC ρ t,
              winProf P W ρ 0 t x ω + γ • meanTC ρ 0).1‖)) ^ (2 : ℝ) ∂P
            ≤ ∫⁻ ω, ENNReal.ofReal (C ^ 2 * Real.exp (2 * C * c)) *
                ENNReal.ofReal (Real.exp (2 * C * ‖prof P W ρ t x ω‖)) ∂P := by
              refine lintegral_mono fun ω => ?_
              rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two,
                ← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hn : ‖prof P W ρ t x ω + γ • meanTC ρ t‖ ≤ ‖prof P W ρ t x ω‖ + c :=
                (norm_add_le _ _).trans (by linarith [norm_smul_meanTC_le (ρ := ρ) (d := d) γ ht])
              have h2 : (C * Real.exp (C * ‖prof P W ρ t x ω + γ • meanTC ρ t‖)) ^ 2 =
                  C ^ 2 * Real.exp (2 * C * ‖prof P W ρ t x ω + γ • meanTC ρ t‖) := by
                rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
              simp only
              rw [h2, mul_assoc (C ^ 2), ← Real.exp_add]
              gcongr
              nlinarith
          _ = ENNReal.ofReal (C ^ 2 * Real.exp (2 * C * c)) *
                ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * C * ‖prof P W ρ t x ω‖)) ∂P :=
              lintegral_const_mul _ (Real.measurable_exp.comp (measurable_const.mul (continuous_norm.measurable.comp
                (MinkowskiContent.Profile.measurable_prof ρ t x)))).ennreal_ofReal
          _ ≤ ENNReal.ofReal (C ^ 2 * Real.exp (2 * C * c)) * ENNReal.ofReal K₂ := mul_le_mul' le_rfl (hK₂b t x)
          _ = ENNReal.ofReal (C ^ 2 * Real.exp (2 * C * c) * K₂) := (ENNReal.ofReal_mul (by positivity)).symm
    _ = ENNReal.ofReal (K * Real.exp (γ * (T - a))) * occKappa δ a (2 * η) t T ^ (1 / 2 : ℝ) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm (Real.exp _)]

/-- The real pointwise bound behind (12.4′): with `D ≤ e^{−L}(r + c)`, `N ≤ n + r + c`, `N' ≤ n + c`
(`r = e^L‖R‖`, `n = ‖g^{[L]}‖`), `(C D^κ e^{C(N + N')})² ≤ C² e^{−2κL} e^{2κc + 4Cc} (e^{4(κ+C) r} + e^{8C n})`. -/
theorem sq_lip_le {C κ L c r n D N N' : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hD0 : 0 ≤ D) (hD : D ≤ Real.exp (-L) * (r + c)) (hN : N ≤ n + r + c) (hN' : N' ≤ n + c) :
    (C * D ^ κ * Real.exp (C * (N + N'))) ^ 2 ≤
      C ^ 2 * Real.exp (-(2 * κ * L)) * Real.exp (2 * κ * c + 4 * C * c) *
        (Real.exp (4 * (κ + C) * r) + Real.exp (8 * C * n)) := by
  have h1 : D ^ κ ≤ Real.exp (-(κ * L)) * Real.exp (κ * (r + c)) := by
    calc D ^ κ ≤ (Real.exp (-L) * (r + c)) ^ κ := Real.rpow_le_rpow hD0 hD hκ.le
      _ = Real.exp (-L) ^ κ * (r + c) ^ κ := Real.mul_rpow (Real.exp_pos _).le (by linarith)
      _ ≤ Real.exp (-(κ * L)) * Real.exp (κ * (r + c)) := by
          rw [← Real.exp_mul, show -L * κ = -(κ * L) by ring]
          exact mul_le_mul_of_nonneg_left (MinkowskiContent.Profile.rpow_le_exp_mul (by linarith) hκ)
            (Real.exp_pos _).le
  have h2 : Real.exp (C * (N + N')) ≤ Real.exp (C * (2 * n + r + 2 * c)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hC)
  have h3 : C * D ^ κ * Real.exp (C * (N + N')) ≤
      C * Real.exp (-(κ * L)) * Real.exp (κ * c + 2 * C * c) * Real.exp ((κ + C) * r + 2 * C * n) := by
    calc C * D ^ κ * Real.exp (C * (N + N'))
        ≤ C * (Real.exp (-(κ * L)) * Real.exp (κ * (r + c))) * Real.exp (C * (2 * n + r + 2 * c)) := by
          gcongr
      _ = C * Real.exp (-(κ * L) + κ * (r + c) + C * (2 * n + r + 2 * c)) := by
          rw [Real.exp_add, Real.exp_add]; ring
      _ = C * Real.exp (-(κ * L)) * Real.exp (κ * c + 2 * C * c) * Real.exp ((κ + C) * r + 2 * C * n) := by
          rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
          congr 2
          ring
  have h0 : 0 ≤ C * D ^ κ * Real.exp (C * (N + N')) := by
    have := Real.rpow_nonneg hD0 κ
    positivity
  have h4 := exp_add_le_exp_two_mul_add' (2 * ((κ + C) * r)) (2 * (2 * C * n))
  calc (C * D ^ κ * Real.exp (C * (N + N'))) ^ 2
      ≤ (C * Real.exp (-(κ * L)) * Real.exp (κ * c + 2 * C * c) * Real.exp ((κ + C) * r + 2 * C * n)) ^ 2 :=
        pow_le_pow_left₀ h0 h3 2
    _ = C ^ 2 * Real.exp (-(2 * κ * L)) * Real.exp (2 * κ * c + 4 * C * c) *
          Real.exp (2 * ((κ + C) * r) + 2 * (2 * C * n)) := by
        simp only [mul_pow, ← Real.exp_nat_mul]
        push_cast
        ring_nf
    _ ≤ C ^ 2 * Real.exp (-(2 * κ * L)) * Real.exp (2 * κ * c + 4 * C * c) *
          (Real.exp (4 * (κ + C) * r) + Real.exp (8 * C * n)) := by
        refine mul_le_mul_of_nonneg_left (h4.trans (le_of_eq ?_)) (by positivity)
        congr 1 <;> congr 1 <;> ring
  where
    exp_add_le_exp_two_mul_add' (a b : ℝ) : Real.exp (a + b) ≤ Real.exp (2 * a) + Real.exp (2 * b) :=
      MinkowskiContent.Profile.exp_add_le_exp_two_mul_add a b

/-- **(12.2) at one point: the omitted past** (blueprint C.12.1 Step 1, (12.4′)): for `0 ≤ L ≤ t` and a mark `Zx` of the
fine noise after `t` with law `ν`,
`E[e^{dt}|φ(Y − T, g_{t,x}, Zx) − φ(Y − T, g^{[L]}_{t,x}, Zx)|] ≤ K e^{−κL} e^{γ(T−a)} κ_t(T)^{1/2}`, `K` uniform. -/
theorem exists_point_diff_le (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) (hρ : 0 ≤ ρ)
    {ν : Measure 𝒵} {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ} {η κ C : ℝ} (hφ : ProfChar ν φ γ η κ C 1) (hC : 0 ≤ C)
    (hκ : 0 < κ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (t L a T : ℝ) (x : Rd d) {S : Set (Rd d)} {Zx : Ω → 𝒵}, 0 ≤ L → L ≤ t →
      Measurable[wnsSigma P W S (Real.exp (-t))] Zx → P.map Zx = ν →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (d * t) *
          |φ (height P W Q a t x ω - T) (prof P W ρ t x ω) (Zx ω) -
            φ (height P W Q a t x ω - T) (winProf P W ρ L t x ω) (Zx ω)|) ∂P ≤
        ENNReal.ofReal (K * Real.exp (-(κ * L)) * Real.exp (γ * (T - a))) *
          occKappa δ a (2 * η) t T ^ (1 / 2 : ℝ) := by
  obtain ⟨KR, hKR, hKRb⟩ := MinkowskiContent.Profile.exists_lintegral_exp_norm_pastProf_le (P := P) hW hρ
    (4 * (κ + C))
  obtain ⟨KW, hKW, hKWb⟩ := MinkowskiContent.Profile.exists_lintegral_exp_norm_winProf_le (P := P) hW hρ
    (by positivity : (0 : ℝ) ≤ 8 * C)
  set c : ℝ := |γ| * (kkC d * ρ ^ 2 / 2) with hc
  have hc0 : 0 ≤ c := by have := MinkowskiContent.Profile.kkC_nonneg (d := d); positivity
  set K : ℝ := (C ^ 2 * Real.exp (2 * κ * c + 4 * C * c) * (KR + KW)) ^ (1 / 2 : ℝ) with hK
  have hK0 : 0 ≤ K := Real.rpow_nonneg (by positivity) _
  refine ⟨K, hK0, ?_⟩
  intro t L a T x S Zx hL hLt hZ hlaw
  have ht : 0 ≤ t := hL.trans hLt
  have hφm := hφ.measurable
  have hΨ : Measurable fun q : (ℝ × C(PBall d ρ, ℝ) × C(PBall d ρ, ℝ)) × 𝒵 =>
      ENNReal.ofReal (Real.exp (d * t) * |φ (a + Q * t - q.1.1 - T) q.1.2.1 q.2 -
        φ (a + Q * t - q.1.1 - T) q.1.2.2 q.2|) := by
    have hu : Measurable fun q : (ℝ × C(PBall d ρ, ℝ) × C(PBall d ρ, ℝ)) × 𝒵 => a + Q * t - q.1.1 - T :=
      (measurable_const.sub measurable_fst.fst).sub_const T
    exact (measurable_const.mul ((hφm.comp (hu.prodMk (measurable_fst.snd.fst.prodMk measurable_snd))).sub
      (hφm.comp (hu.prodMk (measurable_fst.snd.snd.prodMk measurable_snd)))).abs).ennreal_ofReal
  have h1 := lintegral_freeze_prof (P := P) hW ρ hL x hZ hΨ
  rw [hlaw] at h1
  have hH : Measurable fun q : C(PBall d ρ, ℝ) × C(PBall d ρ, ℝ) =>
      ENNReal.ofReal (C * ‖q.1 - q.2‖ ^ κ * Real.exp (C * (‖q.1‖ + ‖q.2‖))) :=
    ((measurable_const.mul ((continuous_norm.measurable.comp (measurable_fst.sub measurable_snd)).pow_const κ)).mul
      (Real.measurable_exp.comp (measurable_const.mul ((continuous_norm.measurable.comp measurable_fst).add
        (continuous_norm.measurable.comp measurable_snd))))).ennreal_ofReal
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (d * t) *
          |φ (height P W Q a t x ω - T) (prof P W ρ t x ω) (Zx ω) -
            φ (height P W Q a t x ω - T) (winProf P W ρ L t x ω) (Zx ω)|) ∂P
      = ∫⁻ ω, ∫⁻ z, ENNReal.ofReal (Real.exp (d * t) *
          |φ (height P W Q a t x ω - T) (prof P W ρ t x ω) z -
            φ (height P W Q a t x ω - T) (winProf P W ρ L t x ω) z|) ∂ν ∂P := h1
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (d * t) *
          Real.exp (-(γ * (height P W Q a t x ω - T)) - η * |height P W Q a t x ω - T|)) *
          ENNReal.ofReal (C * ‖(prof P W ρ t x ω, winProf P W ρ L t x ω).1 -
            (prof P W ρ t x ω, winProf P W ρ L t x ω).2‖ ^ κ *
            Real.exp (C * (‖(prof P W ρ t x ω, winProf P W ρ L t x ω).1‖ +
              ‖(prof P W ρ t x ω, winProf P W ρ L t x ω).2‖))) ∂P := by
        refine lintegral_mono fun ω => ?_
        set u := height P W Q a t x ω - T
        set g := prof P W ρ t x ω
        set g' := winProf P W ρ L t x ω
        have hm : Measurable fun z => ENNReal.ofReal (|φ u g z - φ u g' z| ^ (1 : ℝ)) :=
          (((hφ.measurable_apply u g).sub (hφ.measurable_apply u g')).abs.pow_const _).ennreal_ofReal
        have e : ∀ z, ENNReal.ofReal (Real.exp (d * t) * |φ u g z - φ u g' z|) =
            ENNReal.ofReal (Real.exp (d * t)) * ENNReal.ofReal (|φ u g z - φ u g' z| ^ (1 : ℝ)) := fun z => by
          rw [Real.rpow_one, ENNReal.ofReal_mul (Real.exp_pos _).le]
        simp_rw [e]
        rw [lintegral_const_mul _ hm]
        refine (mul_le_mul' le_rfl (hφ.lip u g g')).trans (le_of_eq ?_)
        have h0 : 0 ≤ C * ‖g - g'‖ ^ κ * Real.exp (C * (‖g‖ + ‖g'‖)) := by
          have := Real.rpow_nonneg (norm_nonneg (g - g')) κ
          positivity
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    _ ≤ ENNReal.ofReal (Real.exp (γ * (T - a))) *
          ((∫⁻ ω, ENNReal.ofReal (C * ‖(prof P W ρ t x ω + γ • meanTC ρ t,
            winProf P W ρ L t x ω + γ • meanTC ρ L).1 - (prof P W ρ t x ω + γ • meanTC ρ t,
            winProf P W ρ L t x ω + γ • meanTC ρ L).2‖ ^ κ * Real.exp (C * (‖(prof P W ρ t x ω + γ • meanTC ρ t,
            winProf P W ρ L t x ω + γ • meanTC ρ L).1‖ + ‖(prof P W ρ t x ω + γ • meanTC ρ t,
            winProf P W ρ L t x ω + γ • meanTC ρ L).2‖))) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) *
            occKappa δ a (2 * η) t T ^ (1 / 2 : ℝ)) :=
        lintegral_tilt_cs_le hW hp ρ hL hLt x a T η hH
    _ ≤ ENNReal.ofReal (Real.exp (γ * (T - a))) *
          (ENNReal.ofReal (Real.exp (-(κ * L)) * K) * occKappa δ a (2 * η) t T ^ (1 / 2 : ℝ)) := by
        refine mul_le_mul' le_rfl (mul_le_mul' ?_ le_rfl)
        have hK' : Real.exp (-(κ * L)) * K =
            (Real.exp (-(2 * κ * L)) * (C ^ 2 * Real.exp (2 * κ * c + 4 * C * c) * (KR + KW))) ^ (1 / 2 : ℝ) := by
          rw [Real.mul_rpow (Real.exp_pos _).le (by positivity), ← Real.exp_mul, hK]
          congr 2
          ring
        rw [hK', ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        set A : ℝ := C ^ 2 * Real.exp (-(2 * κ * L)) * Real.exp (2 * κ * c + 4 * C * c) with hA
        have hA0 : 0 ≤ A := by positivity
        calc ∫⁻ ω, ENNReal.ofReal (C * ‖(prof P W ρ t x ω + γ • meanTC ρ t,
              winProf P W ρ L t x ω + γ • meanTC ρ L).1 - (prof P W ρ t x ω + γ • meanTC ρ t,
              winProf P W ρ L t x ω + γ • meanTC ρ L).2‖ ^ κ * Real.exp (C * (‖(prof P W ρ t x ω + γ • meanTC ρ t,
              winProf P W ρ L t x ω + γ • meanTC ρ L).1‖ + ‖(prof P W ρ t x ω + γ • meanTC ρ t,
              winProf P W ρ L t x ω + γ • meanTC ρ L).2‖))) ^ (2 : ℝ) ∂P
            ≤ ∫⁻ ω, ENNReal.ofReal A * (ENNReal.ofReal (Real.exp (4 * (κ + C) *
                (Real.exp L * ‖pastProf P W ρ L t x ω‖))) +
                ENNReal.ofReal (Real.exp (8 * C * ‖winProf P W ρ L t x ω‖))) ∂P := by
              refine lintegral_mono fun ω => ?_
              set gw := winProf P W ρ L t x ω
              set R := pastProf P W ρ L t x ω
              have hg : prof P W ρ t x ω = gw + R := MinkowskiContent.Profile.prof_eq_add P W ρ L t x ω
              simp only
              rw [hg]
              have hmt : ‖(γ • meanTC ρ t : C(PBall d ρ, ℝ))‖ ≤ c := norm_smul_meanTC_le γ ht
              have hmL : ‖(γ • meanTC ρ L : C(PBall d ρ, ℝ))‖ ≤ c := norm_smul_meanTC_le γ hL
              have hmd : ‖(γ • (meanTC ρ t - meanTC ρ L) : C(PBall d ρ, ℝ))‖ ≤ c * Real.exp (-2 * L) := by
                rw [norm_smul, Real.norm_eq_abs, hc]
                have := MinkowskiContent.Profile.norm_meanTC_sub_meanTC_le (ρ := ρ) (d := d) hL hLt
                have h0 := abs_nonneg γ
                calc |γ| * ‖meanTC ρ t - meanTC ρ L‖ ≤ |γ| * (kkC d * ρ ^ 2 * Real.exp (-2 * L) / 2) :=
                      mul_le_mul_of_nonneg_left this h0
                  _ = |γ| * (kkC d * ρ ^ 2 / 2) * Real.exp (-2 * L) := by ring
              have he : Real.exp (-2 * L) ≤ Real.exp (-L) := Real.exp_le_exp.2 (by linarith)
              have heL : 1 ≤ Real.exp L := Real.one_le_exp hL
              have hR : ‖R‖ ≤ Real.exp L * ‖R‖ := le_mul_of_one_le_left (norm_nonneg _) heL
              have hdiff : gw + R + γ • meanTC ρ t - (gw + γ • meanTC ρ L) = R + γ • (meanTC ρ t - meanTC ρ L) := by
                rw [smul_sub]; abel
              have hD : ‖gw + R + γ • meanTC ρ t - (gw + γ • meanTC ρ L)‖ ≤
                  Real.exp (-L) * (Real.exp L * ‖R‖ + c) := by
                rw [hdiff]
                refine (norm_add_le _ _).trans ?_
                have e1 : Real.exp (-L) * (Real.exp L * ‖R‖) = ‖R‖ := by
                  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
                have e2 : c * Real.exp (-2 * L) ≤ Real.exp (-L) * c := by
                  rw [mul_comm]; exact mul_le_mul_of_nonneg_right he hc0
                nlinarith
              have hN : ‖gw + R + γ • meanTC ρ t‖ ≤ ‖gw‖ + Real.exp L * ‖R‖ + c := by
                refine (norm_add_le _ _).trans ?_
                have := norm_add_le gw R
                linarith
              have hN' : ‖gw + γ • meanTC ρ L‖ ≤ ‖gw‖ + c := (norm_add_le _ _).trans (by linarith)
              have hsq := sq_lip_le (C := C) (κ := κ) (L := L) hC hκ hc0
                (mul_nonneg (Real.exp_pos L).le (norm_nonneg R)) (norm_nonneg _) hD hN hN'
              rw [ENNReal.ofReal_rpow_of_nonneg (by
                have := Real.rpow_nonneg (norm_nonneg (gw + R + γ • meanTC ρ t - (gw + γ • meanTC ρ L))) κ
                positivity) (by norm_num), Real.rpow_two, ← ENNReal.ofReal_add (Real.exp_pos _).le
                (Real.exp_pos _).le, ← ENNReal.ofReal_mul hA0]
              exact ENNReal.ofReal_le_ofReal (hsq.trans (le_of_eq (by rw [hA])))
          _ = ENNReal.ofReal A * (∫⁻ ω, ENNReal.ofReal (Real.exp (4 * (κ + C) *
                (Real.exp L * ‖pastProf P W ρ L t x ω‖))) ∂P +
                ∫⁻ ω, ENNReal.ofReal (Real.exp (8 * C * ‖winProf P W ρ L t x ω‖)) ∂P) := by
              have hm1 : Measurable fun ω => ENNReal.ofReal (Real.exp (4 * (κ + C) *
                  (Real.exp L * ‖pastProf P W ρ L t x ω‖))) :=
                (Real.measurable_exp.comp (measurable_const.mul (measurable_const.mul (continuous_norm.measurable.comp
                  (MinkowskiContent.Profile.measurable_pastProf ρ L t x))))).ennreal_ofReal
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm1]
          _ ≤ ENNReal.ofReal A * (ENNReal.ofReal KR + ENNReal.ofReal KW) :=
              mul_le_mul' le_rfl (add_le_add (hKRb L t x) (hKWb L t x hL))
          _ = ENNReal.ofReal (Real.exp (-(2 * κ * L)) *
                (C ^ 2 * Real.exp (2 * κ * c + 4 * C * c) * (KR + KW))) := by
              rw [← ENNReal.ofReal_add hKR hKW, ← ENNReal.ofReal_mul hA0, hA]
              congr 1
              ring
    _ = ENNReal.ofReal (K * Real.exp (-(κ * L)) * Real.exp (γ * (T - a))) *
          occKappa δ a (2 * η) t T ^ (1 / 2 : ℝ) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 2
        ring

/-! ## One generation with a weight -/

/-- One generation (`absGen`): `E ∫ e^{dt}|v||φ(Y − T, g, Z)| ≤ (∫|v|) B` from a uniform one-point bound `B`. -/
theorem lintegral_absGen_le [SFinite P] {Q a t T : ℝ} {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ}
    (hφ : Measurable fun p : ℝ × C(PBall d ρ, ℝ) × 𝒵 => φ p.1 p.2.1 p.2.2) {Zx : Rd d → Ω → 𝒵}
    (hZ : Measurable fun p : Rd d × Ω => Zx p.1 p.2) {v : Rd d → ℝ} (hv : Measurable v) {B : ℝ≥0∞}
    (hB : ∀ x, ∫⁻ ω, ENNReal.ofReal (Real.exp (d * t) *
      |φ (height P W Q a t x ω - T) (prof P W ρ t x ω) (Zx x ω)|) ∂P ≤ B) :
    ∫⁻ ω, absGen P W Q a ρ t T φ Zx v ω ∂P ≤ (∫⁻ x, ENNReal.ofReal |v x|) * B := by
  unfold absGen
  rw [lintegral_lintegral_ofReal_mul hv (measurable_pval_uncurry hφ Q a t T hZ).abs]
  calc ∫⁻ x, ENNReal.ofReal |v x| * ∫⁻ ω, ENNReal.ofReal (Real.exp (d * t) *
        |φ (height P W Q a t x ω - T) (prof P W ρ t x ω) (Zx x ω)|) ∂P
      ≤ ∫⁻ x, ENNReal.ofReal |v x| * B := lintegral_mono fun x => mul_le_mul' le_rfl (hB x)
    _ = (∫⁻ x, ENNReal.ofReal |v x|) * B := lintegral_mul_const _ hv.abs.ennreal_ofReal

/-- One generation of the omitted past (`difGen`): `E difGen ≤ (∫|v|) B` from a uniform one-point bound `B`. -/
theorem lintegral_difGen_le [SFinite P] {Q a L t T : ℝ} {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ}
    (hφ : Measurable fun p : ℝ × C(PBall d ρ, ℝ) × 𝒵 => φ p.1 p.2.1 p.2.2) {Zx : Rd d → Ω → 𝒵}
    (hZ : Measurable fun p : Rd d × Ω => Zx p.1 p.2) {v : Rd d → ℝ} (hv : Measurable v) {B : ℝ≥0∞}
    (hB : ∀ x, ∫⁻ ω, ENNReal.ofReal (Real.exp (d * t) *
      |φ (height P W Q a t x ω - T) (prof P W ρ t x ω) (Zx x ω) -
        φ (height P W Q a t x ω - T) (winProf P W ρ L t x ω) (Zx x ω)|) ∂P ≤ B) :
    ∫⁻ ω, difGen P W Q a ρ L t T φ Zx v ω ∂P ≤ (∫⁻ x, ENNReal.ofReal |v x|) * B := by
  unfold difGen
  rw [lintegral_lintegral_ofReal_mul hv
    ((measurable_pval_uncurry hφ Q a t T hZ).sub (measurable_wval_uncurry hφ Q a L t T hZ)).abs]
  calc ∫⁻ x, ENNReal.ofReal |v x| * ∫⁻ ω, ENNReal.ofReal (Real.exp (d * t) *
        |φ (height P W Q a t x ω - T) (prof P W ρ t x ω) (Zx x ω) -
          φ (height P W Q a t x ω - T) (winProf P W ρ L t x ω) (Zx x ω)|) ∂P
      ≤ ∫⁻ x, ENNReal.ofReal |v x| * B := lintegral_mono fun x => mul_le_mul' le_rfl (hB x)
    _ = (∫⁻ x, ENNReal.ofReal |v x|) * B := lintegral_mul_const _ hv.abs.ennreal_ofReal

end MinkowskiContent.CoarseOcc
