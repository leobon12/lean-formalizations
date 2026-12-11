import MinkowskiContent.CoarseOcc.Bounds

/-!
# Occupation with the coarse profile: the retained window (blueprint C.12.1 Step 3)

Source: [MC] §12, proof of Theorem 12.1 ("The retained window"); blueprint `blueprint/C.md` **C.12.1** Step 3, C.12.M (M4).
Reindex `t = s + L` (`L = mℓ`, `s_n = t₀ + nℓ`) and use the window marks `Z^{(L)}_n(x) = ((B_L, g^{[L]}), Z_{n+m}(x))`:

* `isMarks_winMk` — **the window marks satisfy (Z1)–(Z3)** of Theorem 11.2 on the grid `s_n`, radius `R' ≥ max(R, ρ + 1)`,
  law `ν^{(L)} = refPairLaw d ρ L ⊗ ν` (the pair is `𝓕_{s+L}`-measurable, the mark is independent of `𝓕_{s+L}`);
* `isEnvelope_psiW` — **the envelope (11.2) of `ψ_L`** with `η₀ ≤ η` and `A_r(L) = K e^{(d(r−1) + η₀δ + 2η₀²)L}`,
  `r ∈ {1, p}` (conditioning on the pair, (12.1), the tilt `e^{γB_L − γ²L/2}` of the pair law (G*3), `e^{−η|v + δL − B|} ≤
  e^{−η₀|v|}e^{η₀δL}e^{η₀|B|}`, the moments of `g^{[L]}_*` and the Gaussian moment generating function of `B ~ N(0, L)`);
* `markVar_psiW_winMk` — **on `E_a(K)` the retained generations are exactly `J_T(ψ_L)`**: `e^{ds}ψ_L(Y_s − T, Z^{(L)}) =
  e^{d(s+L)}φ(Y_{s+L} − T, g^{[L]}_{s+L,x}, Z_{s+L})`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (wnsSigma)
open ConformalDimension.Chaos (bandField)
open MinkowskiContent.Filtration (height alive)
open MinkowskiContent.Chaos (IsParam barrier)
open MinkowskiContent.Profile (PBall prof winProf winIncr pastProf meanTC ProfChar kkC refPairLaw tiltPairLaw
  refIncr gWin stdP)
open MinkowskiContent.Occupation (IsMarks IsEnvelope markVar)

namespace MinkowskiContent.CoarseOcc

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
  {𝒵 : Type*} [MeasurableSpace 𝒵] {ρ : ℝ}

/-! ## The window marks -/

/-- **The window marks satisfy (Z1)–(Z3)** (blueprint C.12.M (M4) for abstract marks): on the grid `s_n = t₀ + nℓ`, with
radius `R' ≥ max(R, ρ + 1)` and law `refPairLaw d ρ L ⊗ ν`, `L = mℓ`. -/
theorem isMarks_winMk [NeZero d] (hW : IsWhiteNoise P W) (hρ : 0 ≤ ρ) {R R' t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀)
    (hℓ : 0 < ℓ) {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵} (hZ : IsMarks P W R t₀ ℓ Z ν) (hR' : ρ + 1 ≤ R')
    (hRR' : R ≤ R') (m : ℕ) :
    IsMarks P W R' t₀ ℓ (winMk P W ρ t₀ ℓ m Z) ((refPairLaw d ρ (m * ℓ)).prod ν) where
  meas n := ((MinkowskiContent.Profile.measurable_winIncr_uncurry _ _).prodMk
    (MinkowskiContent.Profile.measurable_winProf_uncurry ρ _ _)).prodMk (hZ.meas (n + m))
  loc n x := by
    have hs : 0 ≤ t₀ + n * ℓ := by positivity
    have hL : 0 ≤ (m : ℝ) * ℓ := by positivity
    have hpair := MinkowskiContent.Profile.measurable_winPair_wnsSigma hW hs hL x hρ hR'
    have hmark : Measurable[wnsSigma P W (Metric.ball x (R' * Real.exp (-(t₀ + n * ℓ))))
        (Real.exp (-(t₀ + n * ℓ)))] (Z (n + m) x) := by
      have hle : t₀ + n * ℓ ≤ t₀ + ((n + m : ℕ) : ℝ) * ℓ := by
        rw [grid_add]; linarith
      have he : Real.exp (-(t₀ + ((n + m : ℕ) : ℝ) * ℓ)) ≤ Real.exp (-(t₀ + n * ℓ)) :=
        Real.exp_le_exp.2 (by linarith)
      refine (hZ.loc (n + m) x).mono (MinkowskiContent.Profile.wnsSigma_mono_scale
        (Metric.ball_subset_ball ?_) he) le_rfl
      have hR'0 : 0 ≤ R' := by linarith
      rcases le_or_gt 0 R with hR0 | hR0
      · calc R * Real.exp (-(t₀ + ((n + m : ℕ) : ℝ) * ℓ)) ≤ R * Real.exp (-(t₀ + n * ℓ)) :=
            mul_le_mul_of_nonneg_left he hR0
          _ ≤ R' * Real.exp (-(t₀ + n * ℓ)) := mul_le_mul_of_nonneg_right hRR' (Real.exp_pos _).le
      · have h1 : R * Real.exp (-(t₀ + ((n + m : ℕ) : ℝ) * ℓ)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hR0.le (Real.exp_pos _).le
        exact h1.trans (mul_nonneg hR'0 (Real.exp_pos _).le)
    exact Measurable.prodMk (m := wnsSigma P W (Metric.ball x (R' * Real.exp (-(t₀ + n * ℓ))))
      (Real.exp (-(t₀ + n * ℓ)))) hpair hmark
  law n x := by
    have := hW.isProbabilityMeasure
    have hs : 0 ≤ t₀ + n * ℓ := by positivity
    have hL : 0 ≤ (m : ℝ) * ℓ := by positivity
    have hpairf := MinkowskiContent.Profile.measurable_winPair_filt hW ρ hL
      (le_of_eq (grid_add t₀ ℓ n m).symm) x (P := P)
    have hpair : Measurable fun ω => (winIncr P W (m * ℓ) (t₀ + n * ℓ + m * ℓ) x ω,
        winProf P W ρ (m * ℓ) (t₀ + n * ℓ + m * ℓ) x ω) :=
      hpairf.mono (MinkowskiContent.Field.filt_le _) le_rfl
    have hZm : Measurable (Z (n + m) x) := MinkowskiContent.Occupation.measurable_of_wnsSigma (hZ.loc (n + m) x)
    have hind := MinkowskiContent.Occupation.indep_filt_comap_of_wnsSigma hW (hZ.loc (n + m) x)
    have hVZ : IndepFun (fun ω => (winIncr P W (m * ℓ) (t₀ + n * ℓ + m * ℓ) x ω,
        winProf P W ρ (m * ℓ) (t₀ + n * ℓ + m * ℓ) x ω)) (Z (n + m) x) P := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_left hind hpairf.comap_le
    have hmap := (indepFun_iff_map_prod_eq_prod_map_map hpair.aemeasurable hZm.aemeasurable).1 hVZ
    rw [MinkowskiContent.Profile.map_winPair hW ρ hs hL x, hZ.law (n + m) x] at hmap
    exact hmap

/-! ## The envelope of `ψ_L` -/

/-- The Gaussian moment generating function of `B⁰_L ~ N(0, L)`: `E e^{λ B⁰_L} = e^{Lλ²/2}`. -/
theorem lintegral_exp_mul_refIncr [NeZero d] {L : ℝ} (hL : 0 ≤ L) (lam : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * refIncr (ConformalDimension.Field.stdWN d) L ω)) ∂stdP =
      ENNReal.ofReal (Real.exp (L * lam ^ 2 / 2)) := by
  have hX := MinkowskiContent.Profile.hasLaw_refIncr ConformalDimension.Field.isWhiteNoise_stdWN (d := d) hL
  have hm : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (lam * y)) :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).ennreal_ofReal
  rw [← lintegral_map hm (MinkowskiContent.Profile.measurable_refIncr ConformalDimension.Field.isWhiteNoise_stdWN L),
    hX.map_eq, ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal lam)
      (Eventually.of_forall fun y => (Real.exp_pos _).le)]
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := L.toNNReal)) lam
  simp only [mgf, id] at h
  rw [h, Real.coe_toNNReal _ hL]
  congr 2
  ring

/-- `E e^{c|B⁰_L|} ≤ 2 e^{L c²/2}`. -/
theorem lintegral_exp_abs_refIncr_le [NeZero d] {L : ℝ} (hL : 0 ≤ L) (c : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (c * |refIncr (ConformalDimension.Field.stdWN d) L ω|)) ∂stdP ≤
      2 * ENNReal.ofReal (Real.exp (L * c ^ 2 / 2)) := by
  have hB := MinkowskiContent.Profile.measurable_refIncr ConformalDimension.Field.isWhiteNoise_stdWN (d := d) L
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (c * |refIncr (ConformalDimension.Field.stdWN d) L ω|)) ∂stdP
      ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp (c * refIncr (ConformalDimension.Field.stdWN d) L ω)) +
          ENNReal.ofReal (Real.exp ((-c) * refIncr (ConformalDimension.Field.stdWN d) L ω))) ∂stdP := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        rcases le_total 0 (refIncr (ConformalDimension.Field.stdWN d) L ω) with h | h
        · rw [abs_of_nonneg h]; linarith [Real.exp_pos ((-c) * refIncr (ConformalDimension.Field.stdWN d) L ω)]
        · rw [abs_of_nonpos h, show c * -refIncr (ConformalDimension.Field.stdWN d) L ω =
            (-c) * refIncr (ConformalDimension.Field.stdWN d) L ω by ring]
          linarith [Real.exp_pos (c * refIncr (ConformalDimension.Field.stdWN d) L ω)]
    _ = ENNReal.ofReal (Real.exp (L * c ^ 2 / 2)) + ENNReal.ofReal (Real.exp (L * (-c) ^ 2 / 2)) := by
        have hm1 : Measurable fun ω =>
            ENNReal.ofReal (Real.exp (c * refIncr (ConformalDimension.Field.stdWN d) L ω)) :=
          (Real.measurable_exp.comp (measurable_const.mul hB)).ennreal_ofReal
        rw [lintegral_add_left hm1, lintegral_exp_mul_refIncr hL, lintegral_exp_mul_refIncr hL]
    _ = 2 * ENNReal.ofReal (Real.exp (L * c ^ 2 / 2)) := by rw [neg_sq, two_mul]

/-- `x^p ≤ x + x^P` in `[0, ∞]` for `1 ≤ p ≤ P` (interpolation of (12.1) between `r = 1` and `r = P`). -/
theorem rpow_le_add_rpow {x : ℝ≥0∞} {p P : ℝ} (hp : 1 ≤ p) (hpP : p ≤ P) : x ^ p ≤ x + x ^ P := by
  rcases le_total x 1 with hx | hx
  · calc x ^ p ≤ x ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_ge hx hp
      _ = x := ENNReal.rpow_one x
      _ ≤ x + x ^ P := le_self_add
  · calc x ^ p ≤ x ^ P := ENNReal.rpow_le_rpow_of_exponent_le hx hpP
      _ ≤ x + x ^ P := le_add_self

/-- The uniform moment of the windows: `sup_{L ≥ 0} E e^{l‖g^{[L]}_*‖} < ∞` (MC-5's `lintegral_exp_norm_gWin_le`). -/
theorem exists_lintegral_exp_norm_gWin_le [NeZero d] (hρ : 0 < ρ) (γ : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 0 ≤ L →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (l * ‖gWin stdP (ConformalDimension.Field.stdWN d) ρ γ L ω‖)) ∂stdP ≤
        ENNReal.ofReal K := by
  refine ⟨Real.exp (l * (|γ| * (kkC d * ρ ^ 2 / 2))) * (2 * MinkowskiContent.Profile.gsupConst d
    (MinkowskiContent.Profile.wnsL d) (2 * l * ρ)), ?_, fun L hL =>
      MinkowskiContent.Profile.lintegral_exp_norm_gWin_le ConformalDimension.Field.isWhiteNoise_stdWN hρ γ hl hL⟩
  have := MinkowskiContent.Profile.gsupConst_nonneg d (MinkowskiContent.Profile.wnsL d) (2 * l * ρ)
  positivity

/-- **The envelope computation for `ψ_L`** at exponent `r ≥ 0`: if `∫‖φ(u, g, ·)‖ₑ^r dν ≤ C_r e^{C‖g‖}e^{−γu−η|u|}` then
`∫‖ψ_L(v, ·)‖ₑ^r dν^{(L)} ≤ C_r (K_g + 2) e^{(d(r−1) + η₀δ + 2η₀²)L} e^{−γv − η₀|v|}` (`0 ≤ η₀ ≤ η`, `L ≥ 0`). -/
theorem lintegral_psiW_rpow_le [NeZero d] {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {ν : Measure 𝒵} [SFinite ν]
    {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ} (hφm : Measurable fun p : ℝ × C(PBall d ρ, ℝ) × 𝒵 => φ p.1 p.2.1 p.2.2)
    {r Cr C η Kg : ℝ} (hr : 0 ≤ r) (hCr : 0 ≤ Cr) (hKg0 : 0 ≤ Kg)
    (hKg : ∀ L : ℝ, 0 ≤ L →
      ∫⁻ ω, ENNReal.ofReal (Real.exp ((2 * C) * ‖gWin stdP (ConformalDimension.Field.stdWN d) ρ γ L ω‖)) ∂stdP ≤
        ENNReal.ofReal Kg)
    (hb : ∀ u g, ∫⁻ z, ‖φ u g z‖ₑ ^ r ∂ν ≤
      ENNReal.ofReal (Cr * Real.exp (C * ‖g‖) * Real.exp (-(γ * u) - η * |u|)))
    {η₀ : ℝ} (hη₀ : 0 ≤ η₀) (hη₀η : η₀ ≤ η) {L : ℝ} (hL : 0 ≤ L) (v : ℝ) :
    ∫⁻ q, ‖psiW d Q L φ v q‖ₑ ^ r ∂((refPairLaw d ρ L).prod ν) ≤
      ENNReal.ofReal (Cr * (Kg + 2) * Real.exp ((d * (r - 1) + η₀ * δ + 2 * η₀ ^ 2) * L) *
        Real.exp (-(γ * v) - η₀ * |v|)) := by
  have hδ := hp.δ_pos
  set W₀ := ConformalDimension.Field.stdWN d
  -- the integrand as a function of the pair, after integrating out the mark
  set F : ℝ × C(PBall d ρ, ℝ) → ℝ≥0∞ := fun q1 =>
    ENNReal.ofReal (Real.exp (r * (d * L)) * Cr * Real.exp (-(γ * v) - γ * Q * L + γ ^ 2 * L / 2)) *
      ENNReal.ofReal (Real.exp (C * ‖q1.2‖) * Real.exp (-(η * |v + Q * L - q1.1|))) with hFdef
  have hFm : Measurable F :=
    measurable_const.mul ((Real.measurable_exp.comp (measurable_const.mul
      (continuous_norm.measurable.comp measurable_snd))).mul (Real.measurable_exp.comp
      ((measurable_const.mul ((measurable_const.sub measurable_fst).abs)).neg))).ennreal_ofReal
  have hψm : Measurable fun q : (ℝ × C(PBall d ρ, ℝ)) × 𝒵 => ‖psiW d Q L φ v q‖ₑ ^ r :=
    ((measurable_const.mul (hφm.comp (((measurable_const.sub measurable_fst.fst)).prodMk
      (measurable_fst.snd.prodMk measurable_snd)))).enorm).pow_const r
  calc ∫⁻ q, ‖psiW d Q L φ v q‖ₑ ^ r ∂((refPairLaw d ρ L).prod ν)
      = ∫⁻ q1, ∫⁻ z, ‖psiW d Q L φ v (q1, z)‖ₑ ^ r ∂ν ∂(refPairLaw d ρ L) :=
        lintegral_prod _ hψm.aemeasurable
    _ ≤ ∫⁻ q1, F q1 * ENNReal.ofReal (Real.exp (γ * q1.1 - γ ^ 2 * L / 2)) ∂(refPairLaw d ρ L) := by
        refine lintegral_mono fun q1 => ?_
        have e : ∀ z, ‖psiW d Q L φ v (q1, z)‖ₑ ^ r =
            ENNReal.ofReal (Real.exp (r * (d * L))) * ‖φ (v + Q * L - q1.1) q1.2 z‖ₑ ^ r := fun z => by
          rw [psiW, enorm_mul, Real.enorm_of_nonneg (Real.exp_pos _).le, ENNReal.mul_rpow_of_nonneg _ _ hr,
            ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hr, ← Real.exp_mul, mul_comm (d * L) r]
        simp_rw [e]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (mul_le_mul' le_rfl (hb _ _)).trans (le_of_eq ?_)
        simp only [hFdef]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have e1 : Real.exp (-(γ * (v + Q * L - q1.1)) - η * |v + Q * L - q1.1|) =
            Real.exp (-(γ * v) - γ * Q * L + γ ^ 2 * L / 2) * Real.exp (-(η * |v + Q * L - q1.1|)) *
              Real.exp (γ * q1.1 - γ ^ 2 * L / 2) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [e1]
        ring
    _ = ∫⁻ q1, F q1 ∂(tiltPairLaw d ρ γ L) := MinkowskiContent.Profile.lintegral_tilt_refPairLaw ρ hL γ hFm
    _ = ∫⁻ ω, F (refIncr W₀ L ω + γ * L, gWin stdP W₀ ρ γ L ω) ∂stdP := by
        rw [tiltPairLaw, lintegral_map hFm (MinkowskiContent.Profile.measurable_tiltPair ρ γ L)]
        rfl
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (r * (d * L)) * Cr * Real.exp (-(γ * v) - γ * Q * L + γ ^ 2 * L / 2)) *
          (ENNReal.ofReal (Real.exp (-(η₀ * |v|)) * Real.exp (η₀ * δ * L)) *
            (ENNReal.ofReal (Real.exp ((2 * C) * ‖gWin stdP W₀ ρ γ L ω‖)) +
              ENNReal.ofReal (Real.exp ((2 * η₀) * |refIncr W₀ L ω|)))) ∂stdP := by
        refine lintegral_mono fun ω => mul_le_mul' le_rfl ?_
        set B := refIncr W₀ L ω
        set g := gWin stdP W₀ ρ γ L ω
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hQ : v + Q * L - (B + γ * L) = v + δ * L - B := by rw [hp.Q_eq]; ring
        simp only
        rw [hQ]
        -- `e^{−η|v + δL − B|} ≤ e^{−η₀|v|} e^{η₀δL} e^{η₀|B|}`
        have h1 : -(η * |v + δ * L - B|) ≤ -(η₀ * |v|) + η₀ * δ * L + η₀ * |B| := by
          have h2 : |v| ≤ |v + δ * L - B| + δ * L + |B| := by
            calc |v| = |(v + δ * L - B) + (-(δ * L)) + B| := by ring_nf
              _ ≤ |v + δ * L - B| + |-(δ * L)| + |B| := abs_add_three _ _ _
              _ = |v + δ * L - B| + δ * L + |B| := by
                  rw [abs_neg, abs_of_nonneg (mul_nonneg hδ.le hL)]
          have h3 : η₀ * |v + δ * L - B| ≤ η * |v + δ * L - B| :=
            mul_le_mul_of_nonneg_right hη₀η (abs_nonneg _)
          nlinarith [mul_le_mul_of_nonneg_left h2 hη₀]
        have h4 := MinkowskiContent.Profile.exp_add_le_exp_two_mul_add (C * ‖g‖) (η₀ * |B|)
        calc Real.exp (C * ‖g‖) * Real.exp (-(η * |v + δ * L - B|))
            ≤ Real.exp (C * ‖g‖) * (Real.exp (-(η₀ * |v|) + η₀ * δ * L) * Real.exp (η₀ * |B|)) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
              rw [← Real.exp_add]
              exact Real.exp_le_exp.2 h1
          _ = Real.exp (-(η₀ * |v|)) * Real.exp (η₀ * δ * L) * Real.exp (C * ‖g‖ + η₀ * |B|) := by
              rw [Real.exp_add, Real.exp_add]; ring
          _ ≤ Real.exp (-(η₀ * |v|)) * Real.exp (η₀ * δ * L) *
                (Real.exp (2 * C * ‖g‖) + Real.exp (2 * η₀ * |B|)) := by
              refine mul_le_mul_of_nonneg_left (h4.trans (le_of_eq ?_)) (by positivity)
              ring_nf
    _ = ENNReal.ofReal (Real.exp (r * (d * L)) * Cr * Real.exp (-(γ * v) - γ * Q * L + γ ^ 2 * L / 2)) *
          (ENNReal.ofReal (Real.exp (-(η₀ * |v|)) * Real.exp (η₀ * δ * L)) *
            (∫⁻ ω, ENNReal.ofReal (Real.exp ((2 * C) * ‖gWin stdP W₀ ρ γ L ω‖)) ∂stdP +
              ∫⁻ ω, ENNReal.ofReal (Real.exp ((2 * η₀) * |refIncr W₀ L ω|)) ∂stdP)) := by
        have hm1 : Measurable fun ω =>
            ENNReal.ofReal (Real.exp ((2 * C) * ‖gWin stdP W₀ ρ γ L ω‖)) :=
          (Real.measurable_exp.comp (measurable_const.mul (continuous_norm.measurable.comp
            (MinkowskiContent.Profile.measurable_gWin ρ γ L)))).ennreal_ofReal
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left hm1]
    _ ≤ ENNReal.ofReal (Real.exp (r * (d * L)) * Cr * Real.exp (-(γ * v) - γ * Q * L + γ ^ 2 * L / 2)) *
          (ENNReal.ofReal (Real.exp (-(η₀ * |v|)) * Real.exp (η₀ * δ * L)) *
            (ENNReal.ofReal Kg + 2 * ENNReal.ofReal (Real.exp (L * (2 * η₀) ^ 2 / 2)))) := by
        gcongr
        · exact hKg L hL
        · exact lintegral_exp_abs_refIncr_le hL _
    _ ≤ ENNReal.ofReal (Cr * (Kg + 2) * Real.exp ((d * (r - 1) + η₀ * δ + 2 * η₀ ^ 2) * L) *
          Real.exp (-(γ * v) - η₀ * |v|)) := by
        have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
        rw [h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add hKg0 (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hd : (d : ℝ) = γ * Q - γ ^ 2 / 2 := by have := hp.hd; linarith
        have e1 : Real.exp (r * (d * L)) * Real.exp (-(γ * v) - γ * Q * L + γ ^ 2 * L / 2) =
            Real.exp (d * (r - 1) * L) * Real.exp (-(γ * v)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hd]; ring
        have e2 : L * (2 * η₀) ^ 2 / 2 = 2 * η₀ ^ 2 * L := by ring
        rw [e2]
        have h3 : Kg + 2 * Real.exp (2 * η₀ ^ 2 * L) ≤ (Kg + 2) * Real.exp (2 * η₀ ^ 2 * L) := by
          have := Real.one_le_exp (by positivity : 0 ≤ 2 * η₀ ^ 2 * L)
          nlinarith
        calc Real.exp (r * (d * L)) * Cr * Real.exp (-(γ * v) - γ * Q * L + γ ^ 2 * L / 2) *
              (Real.exp (-(η₀ * |v|)) * Real.exp (η₀ * δ * L) * (Kg + 2 * Real.exp (2 * η₀ ^ 2 * L)))
            = Cr * (Real.exp (r * (d * L)) * Real.exp (-(γ * v) - γ * Q * L + γ ^ 2 * L / 2)) *
                (Real.exp (-(η₀ * |v|)) * Real.exp (η₀ * δ * L) * (Kg + 2 * Real.exp (2 * η₀ ^ 2 * L))) := by ring
          _ ≤ Cr * (Real.exp (d * (r - 1) * L) * Real.exp (-(γ * v))) *
                (Real.exp (-(η₀ * |v|)) * Real.exp (η₀ * δ * L) * ((Kg + 2) * Real.exp (2 * η₀ ^ 2 * L))) := by
              rw [e1]; gcongr
          _ = Cr * (Kg + 2) * (Real.exp (d * (r - 1) * L) * Real.exp (η₀ * δ * L) * Real.exp (2 * η₀ ^ 2 * L)) *
                (Real.exp (-(γ * v)) * Real.exp (-(η₀ * |v|))) := by ring
          _ = Cr * (Kg + 2) * Real.exp ((d * (r - 1) + η₀ * δ + 2 * η₀ ^ 2) * L) *
                Real.exp (-(γ * v) - η₀ * |v|) := by
              rw [show ((d : ℝ) * (r - 1) + η₀ * δ + 2 * η₀ ^ 2) * L =
                  d * (r - 1) * L + η₀ * δ * L + 2 * η₀ ^ 2 * L by ring,
                show -(γ * v) - η₀ * |v| = -(γ * v) + -(η₀ * |v|) by ring]
              simp only [Real.exp_add]

/-- **The envelope (11.2) of the window characteristic** (blueprint C.12.1 Step 3): for `1 ≤ p ≤ P`, `0 < η₀ ≤ η`, there
is `K ≥ 0` with, for every `L ≥ 0`, `ψ_L` satisfying (11.2) against `ν^{(L)} = refPairLaw d ρ L ⊗ ν` with exponent `p`,
rate `η₀` and `A₁ = K e^{(η₀δ + 2η₀²)L}`, `A_p = K e^{(d(p−1) + η₀δ + 2η₀²)L}`. -/
theorem isEnvelope_psiW [NeZero d] {γ δ Q : ℝ} (hp : IsParam d γ δ Q) (hρ : 0 < ρ) {ν : Measure 𝒵} [SFinite ν]
    {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ} {η κ C P' : ℝ} (hφ1 : ProfChar ν φ γ η κ C 1)
    (hφP : ProfChar ν φ γ η κ C P') (hC : 0 ≤ C) {p : ℝ} (hp1 : 1 ≤ p) (hpP : p ≤ P') {η₀ : ℝ} (hη₀ : 0 ≤ η₀)
    (hη₀η : η₀ ≤ η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 0 ≤ L →
      IsEnvelope ((refPairLaw d ρ L).prod ν) (psiW d Q L φ) γ η₀ p
        (K * Real.exp ((η₀ * δ + 2 * η₀ ^ 2) * L)) (K * Real.exp ((d * (p - 1) + η₀ * δ + 2 * η₀ ^ 2) * L)) := by
  obtain ⟨Kg, hKg0, hKg⟩ := exists_lintegral_exp_norm_gWin_le (d := d) hρ γ (by positivity : (0 : ℝ) ≤ 2 * C)
  have hb1 : ∀ u g, ∫⁻ z, ‖φ u g z‖ₑ ^ (1 : ℝ) ∂ν ≤
      ENNReal.ofReal (C * Real.exp (C * ‖g‖) * Real.exp (-(γ * u) - η * |u|)) := by
    intro u g
    refine le_trans (le_of_eq (lintegral_congr fun z => ?_)) (hφ1.bound u g)
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_one]
  have hbp : ∀ u g, ∫⁻ z, ‖φ u g z‖ₑ ^ p ∂ν ≤
      ENNReal.ofReal ((2 * C) * Real.exp (C * ‖g‖) * Real.exp (-(γ * u) - η * |u|)) := by
    intro u g
    have hP0 : 0 ≤ P' := by linarith
    have hm : Measurable fun z => ‖φ u g z‖ₑ := (hφ1.measurable_apply u g).enorm
    calc ∫⁻ z, ‖φ u g z‖ₑ ^ p ∂ν ≤ ∫⁻ z, (‖φ u g z‖ₑ ^ (1 : ℝ) + ‖φ u g z‖ₑ ^ P') ∂ν :=
          lintegral_mono fun z => by rw [ENNReal.rpow_one]; exact rpow_le_add_rpow hp1 hpP
      _ = ∫⁻ z, ‖φ u g z‖ₑ ^ (1 : ℝ) ∂ν + ∫⁻ z, ‖φ u g z‖ₑ ^ P' ∂ν :=
          lintegral_add_left (hm.pow_const _) _
      _ ≤ ENNReal.ofReal (C * Real.exp (C * ‖g‖) * Real.exp (-(γ * u) - η * |u|)) +
            ENNReal.ofReal (C * Real.exp (C * ‖g‖) * Real.exp (-(γ * u) - η * |u|)) := by
          refine add_le_add (hb1 u g) (le_trans (le_of_eq (lintegral_congr fun z => ?_)) (hφP.bound u g))
          rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hP0]
      _ = ENNReal.ofReal ((2 * C) * Real.exp (C * ‖g‖) * Real.exp (-(γ * u) - η * |u|)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  refine ⟨2 * C * (Kg + 2), by positivity, fun L hL => ?_⟩
  have hφm := hφ1.measurable
  refine ⟨?_, fun v => ?_, fun v => ?_⟩
  · exact measurable_const.mul (hφm.comp (((measurable_fst.add_const _).sub measurable_snd.fst.fst).prodMk
      (measurable_snd.fst.snd.prodMk measurable_snd.snd)))
  · have h := lintegral_psiW_rpow_le hp hφm zero_le_one hC hKg0 hKg hb1 hη₀ hη₀η hL v
    simp only [ENNReal.rpow_one, sub_self, mul_zero, zero_add] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have h0 : 0 ≤ C * (Kg + 2) * Real.exp ((η₀ * δ + 2 * η₀ ^ 2) * L) * Real.exp (-(γ * v) - η₀ * |v|) := by
      positivity
    nlinarith
  · exact lintegral_psiW_rpow_le hp hφm (by linarith) (by positivity) hKg0 hKg hbp hη₀ hη₀η hL v

/-! ## On the barrier: the retained generations are `J_T(ψ_L)` -/

/-- `Y_s − T + QL − B_L(s + L) = Y_{s+L} − T`. -/
theorem height_sub_add_sub_winIncr (P : Measure Ω) (W : WN d → Ω → ℝ) (Q a s L T : ℝ) (x : Rd d) (ω : Ω) :
    height P W Q a s x ω - T + Q * L - winIncr P W L (s + L) x ω = height P W Q a (s + L) x ω - T := by
  simp only [height, winIncr, add_sub_cancel_right]
  ring

omit [MeasurableSpace 𝒵] in
/-- **On `E_a(K)`, the window generation `n` is the original generation `n + m`** (blueprint C.12.1 Step 3): for `x ∈ K`,
`markVar_{s_n}(ψ_L, Z^{(L)}_n)(x) = e^{d t_{n+m}} φ(Y_{t_{n+m}}(x) − T, g^{[L]}_{t_{n+m},x}, Z_{n+m}(x))`. -/
theorem markVar_psiW_winMk {Q a t₀ ℓ T : ℝ} {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ} {Z : ℕ → Rd d → Ω → 𝒵} (m n : ℕ)
    {K : Set (Rd d)} {ω : Ω} (hω : ω ∈ barrier P W Q a K) {x : Rd d} (hx : x ∈ K) :
    markVar P W Q a (t₀ + n * ℓ) T (psiW d Q (m * ℓ) φ) (winMk P W ρ t₀ ℓ m Z n) x ω =
      Real.exp (d * (t₀ + ((n + m : ℕ) : ℝ) * ℓ)) *
        φ (height P W Q a (t₀ + ((n + m : ℕ) : ℝ) * ℓ) x ω - T)
          (winProf P W ρ (m * ℓ) (t₀ + ((n + m : ℕ) : ℝ) * ℓ) x ω) (Z (n + m) x ω) := by
  rw [markVar, Set.indicator_of_mem (MinkowskiContent.Chaos.mem_alive_of_mem_barrier hω hx _)]
  simp only [psiW, winMk]
  rw [height_sub_add_sub_winIncr, ← mul_assoc, ← Real.exp_add, grid_add]
  congr 2
  ring

end MinkowskiContent.CoarseOcc
