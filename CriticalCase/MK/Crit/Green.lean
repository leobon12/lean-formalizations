import CriticalCase.MK.Crit.OscTilt
import MinkowskiContent.Killed.Sampled

/-!
# (6.3♯) and (6.3): the sampled killed Green sum (packet GS, nodes `eq6.3`, `eq6.3#shifted-killed-sum`)

Source: MK (6.3), l. 623–691; blueprint `blueprint/MK-B.md` §3.2 (Y-units: the paper's height `V = γ Y`, `a = γ b`;
`t_n = (n + 1) h`, `n ≥ 0`; one base point `x_n` per time, the blueprint's replacement of the "stationarity" of l. 768 by
uniformity in `x`, MK-B I2). Everything is conditional on the headlines of the predecessor packets OT (`hOT`) and KC-A
(`hKC`), copied verbatim (plan rule D-6, ruling CR16 (b)).

* `tsum_setLIntegral_survSet_le_of` (**`eq6.3#shifted-killed-sum`**, needs only `hKC`): for the driftless Brownian motion
  killed at `0` from `y > 0`, `Σ_{n ≥ 1} E[g(y + w_{nh}); survival] ≤ (2√2/h) ∫_0^∞ 2 min(y, z) g(z) dz`. Route: K1
  (`Killed.setLIntegral_survSet_eq`), the δ-free interval comparison `p⁺_{t_n} ≤ 2√2 p⁺_s` on `[t_n, t_n + h)`
  (`Killed.killedDens_le_two_sqrt_two_mul`, `ofReal_le_div_mul_setLIntegral_Ico`, `tsum_ite_le_mul_setLIntegral`), Tonelli,
  K1 backwards, KC-A's headline at `γ = d = 0` (Green density `G₀(y, z) = 2 min(y, z)`).
* `tsum_lintegral_killed_closed_le_of`: (6.3♯) with the paper's closed barrier `min_{s ≤ t_n} Y_s ≥ 0`. Proof: the tilt
  identity `e^{d t} e^{−γ Y^b_t} = e^{−γ b} e^{γ X_t − γ² t/2}` (`γ² = 2d`), `lintegral_oscTilt_closed_le_of`
  (`#apply-6.2`), barrier `A = A₁ + 1`, `y = b + A`, `tsum_setLIntegral_survSet_le_of`, translation `z ↦ z − A`;
  `C = 4√2 C₁/h`.
* **`tsum_lintegral_killed_le_of`**: the plan headline `tsum_lintegral_killed_le` (statement unchanged, strict `alive`),
  conditional; from the closed form by monotonicity.
* `tsum_lintegral_exp_killed_le_of` (**`eq6.3`**, the paper's statement in Y-units): with `f(z) = e^{−γ(α−1) z}`,
  `Σ_n e^{d t_n} E[e^{−αγ Y_{t_n}} e^{l O_n} 1{min Y ≥ 0}] ≤ C e^{−γ b}`, uniformly in `b ≥ 0` and the points.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.MK.Crit

open MinkowskiContent
open MinkowskiContent.Filtration (height alive)
open ConformalDimension.Chaos (bandField)

variable {d : ℕ}

set_option linter.unusedVariables false in
/-- **`eq6.3#shifted-killed-sum`** (MK l. 660–691 at `μ = 0`, Wiener form, conditional on KC-A's headline `hKC`, plan
rule D-6): for the driftless Brownian motion `y + w` killed at `0` (`y > 0`) and every Borel `g ≥ 0`,
`Σ_{n ≥ 1} E[g(y + w_{nh}); survival up to nh] ≤ (2√2/h) ∫_0^∞ 2 min(y, z) g(z) dz`.
Route: K1 (`Killed.setLIntegral_survSet_eq`), the interval comparison `p⁺_{t_n} ≤ 2√2 p⁺_s` on `[t_n, t_n + h)`
(`Killed.killedDens_le_two_sqrt_two_mul`, `ofReal_le_div_mul_setLIntegral_Ico`, `tsum_ite_le_mul_setLIntegral`; all
δ-free), Tonelli, K1 backwards, and KC-A's headline at `γ = d = 0` (the Green density `G₀(y, z) = 2 min(y, z)`). -/
theorem tsum_setLIntegral_survSet_le_of
    (hKC : ∀ {γ d : ℝ} (hγd : γ ^ 2 - 2 * d = 0) {y : ℝ} (hy : 0 ≤ y) {f : ℝ → ℝ≥0∞} (hf : Measurable f),
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (d * t)) *
          ∫⁻ w in MinkowskiContent.Killed.survSet y γ t.toNNReal, f (y + γ * t + w t.toNNReal)
            ∂BouRabeeGwynne.realWienerLaw =
        ∫⁻ z in Ioi 0, ENNReal.ofReal (Real.exp (γ * (z - y)) * (2 * min y z)) * f z)
    {h : ℝ} (hh : 0 < h) {y : ℝ} (hy : 0 < y) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∑' n : ℕ, ∫⁻ w in Killed.survSet y 0 (((n : ℝ) + 1) * h).toNNReal,
        g (y + w (((n : ℝ) + 1) * h).toNNReal) ∂BouRabeeGwynne.realWienerLaw ≤
      ENNReal.ofReal (2 * √2 / h) * ∫⁻ z in Ioi 0, ENNReal.ofReal (2 * min y z) * g z := by
  have e : ∀ n : ℕ, ∫⁻ w in Killed.survSet y 0 (((n : ℝ) + 1) * h).toNNReal,
      g (y + w (((n : ℝ) + 1) * h).toNNReal) ∂BouRabeeGwynne.realWienerLaw =
        ∫⁻ z in Ioi 0, g z * ENNReal.ofReal (Killed.killedDens (((n : ℝ) + 1) * h) y z) := fun n => by
    have ht : 0 < ((n : ℝ) + 1) * h := by positivity
    rw [Killed.setLIntegral_survSet_eq hy (Real.toNNReal_pos.2 ht) hg, Real.coe_toNNReal _ ht.le]
  rw [tsum_congr e]
  have hmk : ∀ n : ℕ, Measurable fun z => g z * ENNReal.ofReal (Killed.killedDens (((n : ℝ) + 1) * h) y z) :=
    fun n => hg.mul (Killed.measurable_killedDens _ _).ennreal_ofReal
  rw [← lintegral_tsum fun n => (hmk n).aemeasurable]
  simp_rw [ENNReal.tsum_mul_left]
  have hgreen : ∀ z ∈ Ioi (0 : ℝ), ∑' n : ℕ, ENNReal.ofReal (Killed.killedDens (((n : ℝ) + 1) * h) y z) ≤
      ENNReal.ofReal (2 * √2 / h) * ∫⁻ s in Ioi 0, ENNReal.ofReal (Killed.killedDens s y z) := by
    intro z hz
    have hif : ∀ n : ℕ, h ≤ h + n * h := fun n => by
      have : (0 : ℝ) ≤ n * h := by positivity
      linarith
    have h1 := Killed.tsum_ite_le_mul_setLIntegral (t₀ := h) hh.le hh
      (F := fun s => ENNReal.ofReal (Killed.killedDens s y z)) (C := ENNReal.ofReal (2 * √2 / h))
      (a := fun n => ENNReal.ofReal (Killed.killedDens (h + n * h) y z)) (fun n _ =>
        Killed.ofReal_le_div_mul_setLIntegral_Ico hh (by positivity) fun s hs =>
          Killed.killedDens_le_two_sqrt_two_mul (by positivity) hs.1 (by linarith [hs.2, hif n]) hy.le
            (le_of_lt hz))
    simp only [hif, ↓reduceIte] at h1
    refine le_of_eq_of_le (tsum_congr fun n => ?_) h1
    congr 2
    ring
  have hmeas2 : AEMeasurable (Function.uncurry fun (z s : ℝ) => g z * ENNReal.ofReal (Killed.killedDens s y z))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    ((hg.comp measurable_fst).mul ((Killed.measurable_killedDens_uncurry.comp
      (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))).ennreal_ofReal)).aemeasurable
  have hKC0 := hKC (γ := 0) (d := 0) (by norm_num) hy.le hg
  simp only [zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul, add_zero] at hKC0
  have hstep : ∫⁻ z in Ioi 0, g z * ∑' n : ℕ, ENNReal.ofReal (Killed.killedDens (((n : ℝ) + 1) * h) y z) ≤
      ENNReal.ofReal (2 * √2 / h) * ∫⁻ z in Ioi 0, ENNReal.ofReal (2 * min y z) * g z := by
    calc ∫⁻ z in Ioi 0, g z * ∑' n : ℕ, ENNReal.ofReal (Killed.killedDens (((n : ℝ) + 1) * h) y z)
        ≤ ∫⁻ z in Ioi 0, g z * (ENNReal.ofReal (2 * √2 / h) *
            ∫⁻ s in Ioi 0, ENNReal.ofReal (Killed.killedDens s y z)) :=
          setLIntegral_mono' measurableSet_Ioi fun z hz => mul_le_mul' le_rfl (hgreen z hz)
      _ = ENNReal.ofReal (2 * √2 / h) * ∫⁻ z in Ioi 0, ∫⁻ s in Ioi 0,
            g z * ENNReal.ofReal (Killed.killedDens s y z) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun z => ?_
          have hk : Measurable fun s : ℝ => ENNReal.ofReal (Killed.killedDens s y z) :=
            (Killed.measurable_killedDens_uncurry.comp
              (measurable_id.prodMk (measurable_const.prodMk measurable_const))).ennreal_ofReal
          rw [lintegral_const_mul (g z) hk]
          ring
      _ = ENNReal.ofReal (2 * √2 / h) * ∫⁻ s in Ioi 0, ∫⁻ z in Ioi 0,
            g z * ENNReal.ofReal (Killed.killedDens s y z) := by
          rw [lintegral_lintegral_swap hmeas2]
      _ = ENNReal.ofReal (2 * √2 / h) * ∫⁻ s in Ioi (0 : ℝ), ∫⁻ w in Killed.survSet y 0 s.toNNReal,
            g (y + w s.toNNReal) ∂BouRabeeGwynne.realWienerLaw := by
          congr 1
          refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
          rw [Killed.setLIntegral_survSet_eq hy (Real.toNNReal_pos.2 hs) hg, Real.coe_toNNReal _ (le_of_lt hs)]
      _ = ENNReal.ofReal (2 * √2 / h) * ∫⁻ z in Ioi 0, ENNReal.ofReal (2 * min y z) * g z := by
          rw [hKC0]
  exact hstep

set_option linter.unusedVariables false in
/-- **(6.3♯) with the closed barrier** (MK's `1{min_{s ≤ t_n} V_s ≥ 0}`; step 2 is `tsum_setLIntegral_survSet_le_of`),
conditional on the headlines of OT (`hOT`) and KC-A (`hKC`), plan rule D-6. -/
theorem tsum_lintegral_killed_closed_le_of
    (hOT : ∀ (k : ℕ) (V : Fin k → Set (Rd d)) (hV : ∀ i, IsCompact (V i)) (σ μd Cc M₀ : ℝ)
      (hσ : 0 < σ) {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c),
      ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Bm : ℝ≥0 → Ω → ℝ) (G : Fin k → Rd d → Ω → ℝ) (m : Fin k → Rd d → ℝ) (z₀ : Fin k → Rd d) (f : ℝ → ℝ)
        (a : ℝ) (T : ℝ≥0), 0 ≤ a → 0 < T → IsBrownianReal Bm P →
        IsGaussianProcess (fun (i : ℝ≥0 ⊕ (Fin k × Rd d)) ω => Sum.elim (fun t => Bm t ω) (fun p => G p.1 p.2 ω) i) P →
        (∀ i z, ∫ ω, G i z ω ∂P = 0) → (∀ i ω, ContinuousOn (fun z => G i z ω) (V i)) → (∀ i, z₀ i ∈ V i) →
        (∀ i z w, z ∈ V i → w ∈ V i → ∫ ω, (G i z ω - G i w ω) ^ 2 ∂P ≤ Cc * dist z w ^ 2) →
        (∀ i z w (t : ℝ≥0), z ∈ V i → w ∈ V i → t ≤ T → |∫ ω, Bm t ω * (G i z ω - G i w ω) ∂P| ≤ Cc * dist z w) →
        (∀ i, ∫ ω, G i (z₀ i) ω ^ 2 ∂P ≤ Cc) → (∀ i (t : ℝ≥0), t ≤ T → |∫ ω, Bm t ω * G i (z₀ i) ω ∂P| ≤ Cc) →
        (∀ i z, z ∈ V i → |m i z| ≤ M₀) → (∀ y, 0 < f y) →
        (∀ y y', |Real.log (f y) - Real.log (f y')| ≤ c * |y - y'|) →
        ∫⁻ ω, {ω | ∀ t ≤ T, 0 ≤ a + σ * Bm t ω + μd * t}.indicator
            (fun ω => (∏ i, ⨆ z ∈ V i, ENNReal.ofReal (Real.exp (lam * |G i z ω + m i z|))) *
              ENNReal.ofReal (f (a + σ * Bm T ω + μd * T))) ω ∂P ≤
          ENNReal.ofReal C * ∫⁻ ω, {ω | ∀ t ≤ T, -A ≤ a + σ * Bm t ω + μd * t}.indicator
            (fun ω => ENNReal.ofReal (f (a + σ * Bm T ω + μd * T))) ω ∂P)
    (hKC : ∀ {γ d : ℝ} (hγd : γ ^ 2 - 2 * d = 0) {y : ℝ} (hy : 0 ≤ y) {f : ℝ → ℝ≥0∞} (hf : Measurable f),
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (d * t)) *
          ∫⁻ w in MinkowskiContent.Killed.survSet y γ t.toNNReal, f (y + γ * t + w t.toNNReal)
            ∂BouRabeeGwynne.realWienerLaw =
        ∫⁻ z in Ioi 0, ENNReal.ofReal (Real.exp (γ * (z - y)) * (2 * min y z)) * f z)
    {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {V₀ : Set (Rd d)}
    (hV₀ : Bornology.IsBounded V₀) {l c h : ℝ} (hl : 0 ≤ l) (hc : 0 ≤ c) (hh : 0 < h) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ),
      IsWhiteNoise P W → ∀ (b : ℝ) (x : ℕ → Rd d) (f : ℝ → ℝ), 0 ≤ b → Measurable f → (∀ y, 0 < f y) →
        (∀ y z, |Real.log (f y) - Real.log (f z)| ≤ c * |y - z|) →
        ∑' n : ℕ, ∫⁻ ω in {ω | ∀ u ∈ Icc (0 : ℝ) ((n + 1) * h), 0 ≤ height P W γ b u (x n) ω},
            ENNReal.ofReal (Real.exp (d * ((n + 1) * h)) * Real.exp (-(γ * height P W γ b ((n + 1) * h) (x n) ω)) *
              f (height P W γ b ((n + 1) * h) (x n) ω)) * oscExp P W l V₀ ((n + 1) * h) (x n) ω ∂P ≤
          ENNReal.ofReal (C * Real.exp (-(γ * b))) *
            ∫⁻ z in Ioi (-A), ENNReal.ofReal (min (b + A) (z + A) * f z) := by
  obtain ⟨A₁, C₁, hA₁, hC₁, hosc⟩ := lintegral_oscTilt_closed_le_of hOT hγ hV₀ hl hc
  refine ⟨A₁ + 1, C₁ * (2 * √2 / h) * 2, by linarith, by positivity, ?_⟩
  intro Ω _ P W hW b x f hb hf hfpos hflip
  set A : ℝ := A₁ + 1 with hAdef
  set y : ℝ := b + A with hydef
  have hA : 0 ≤ A := by rw [hAdef]; linarith
  have hy : 0 < y := by rw [hydef, hAdef]; linarith
  set g : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (f (z - A)) with hgdef
  have hg : Measurable g := ENNReal.measurable_ofReal.comp (hf.comp (measurable_id.sub_const A))
  set E : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(γ * b))) * ENNReal.ofReal C₁ with hE
  have hd : (d : ℝ) = γ ^ 2 / 2 := by rw [hγd]; ring
  -- step 1 (`eq6.3#apply-6.2` + tilt identity `e^{dt}e^{-γY} = e^{-γb}e^{γX − γ²t/2}`): one term
  have hterm : ∀ n : ℕ, ∫⁻ ω in {ω | ∀ u ∈ Icc (0 : ℝ) ((n + 1) * h), 0 ≤ height P W γ b u (x n) ω},
      ENNReal.ofReal (Real.exp (d * ((n + 1) * h)) * Real.exp (-(γ * height P W γ b ((n + 1) * h) (x n) ω)) *
        f (height P W γ b ((n + 1) * h) (x n) ω)) * oscExp P W l V₀ ((n + 1) * h) (x n) ω ∂P ≤
      E * ∫⁻ w in Killed.survSet y 0 (((n : ℝ) + 1) * h).toNNReal,
          g (y + w (((n : ℝ) + 1) * h).toNNReal) ∂BouRabeeGwynne.realWienerLaw := by
    intro n
    have ht : 0 < ((n : ℝ) + 1) * h := by positivity
    have hT : 0 < (((n : ℝ) + 1) * h).toNNReal := Real.toNNReal_pos.2 ht
    have e : ∀ ω, ENNReal.ofReal (Real.exp (d * ((n + 1) * h)) *
        Real.exp (-(γ * height P W γ b ((n + 1) * h) (x n) ω)) * f (height P W γ b ((n + 1) * h) (x n) ω)) *
          oscExp P W l V₀ ((n + 1) * h) (x n) ω =
        ENNReal.ofReal (Real.exp (-(γ * b))) * (ENNReal.ofReal (Real.exp (γ * bandField P W ((n + 1) * h) (x n) ω -
          γ ^ 2 * ((n + 1) * h) / 2) * f (height P W γ b ((n + 1) * h) (x n) ω)) *
            oscExp P W l V₀ ((n + 1) * h) (x n) ω) := by
      intro ω
      have hexp : Real.exp (d * ((n + 1) * h)) * Real.exp (-(γ * height P W γ b ((n + 1) * h) (x n) ω)) =
          Real.exp (-(γ * b)) * Real.exp (γ * bandField P W ((n + 1) * h) (x n) ω - γ ^ 2 * ((n + 1) * h) / 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        simp only [height, hd]
        ring
      rw [hexp, mul_assoc (Real.exp (-(γ * b))), ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
    rw [lintegral_congr e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hE, mul_assoc]
    refine mul_le_mul' le_rfl ((hosc P W hW b (((n : ℝ) + 1) * h) (x n) f ht.le hf hfpos hflip).trans ?_)
    refine mul_le_mul' le_rfl ?_
    have hsub : Killed.survSet (b + A₁) 0 (((n : ℝ) + 1) * h).toNNReal ⊆
        Killed.survSet y 0 (((n : ℝ) + 1) * h).toNNReal := by
      intro w hw u hu
      have := hw u hu
      rw [hydef, hAdef]
      linarith
    refine (lintegral_mono_set hsub).trans (le_of_eq (lintegral_congr fun w => ?_))
    simp only [hgdef, hydef]
    rw [show b + A + w (((n : ℝ) + 1) * h).toNNReal - A = b + w (((n : ℝ) + 1) * h).toNNReal by ring]
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  -- step 2 (`eq6.3#shifted-killed-sum`)
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul' le_rfl (tsum_setLIntegral_survSet_le_of hKC hh hy hg)).trans ?_
  -- step 3: translate `z ↦ z − A` and collect constants
  have hcv : ∫⁻ z in Ioi 0, ENNReal.ofReal (2 * min y z) * g z =
      ∫⁻ z in Ioi (-A), ENNReal.ofReal (2 * min y (z + A)) * ENNReal.ofReal (f z) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    refine (lintegral_add_right_eq_self _ A).symm.trans (lintegral_congr fun z => ?_)
    by_cases hz : z ∈ Ioi (-A)
    · have hz' : z + A ∈ Ioi (0 : ℝ) := by
        simp only [mem_Ioi] at hz ⊢
        linarith
      rw [indicator_of_mem hz', indicator_of_mem hz]
      simp only [hgdef, add_sub_cancel_right]
    · have hz' : z + A ∉ Ioi (0 : ℝ) := by
        simp only [mem_Ioi, not_lt] at hz ⊢
        linarith
      rw [indicator_of_notMem hz', indicator_of_notMem hz]
  have hpt : ∫⁻ z in Ioi (-A), ENNReal.ofReal (2 * min y (z + A)) * ENNReal.ofReal (f z) =
      ENNReal.ofReal 2 * ∫⁻ z in Ioi (-A), ENNReal.ofReal (min (b + A) (z + A) * f z) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
    have hz' : 0 ≤ z + A := by simp only [mem_Ioi] at hz; linarith
    have hm : 0 ≤ min (b + A) (z + A) := le_min (by linarith) hz'
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num), hydef]
    congr 1
    ring
  rw [hcv, hpt, hE, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine le_of_eq ?_
  congr 2
  ring

set_option linter.unusedVariables false in
/-- **GS, conditional form (plan rule D-6)**: (6.3♯), the sampled killed Green sum along `t_n = n h` with one base point
per time (the plan headline `tsum_lintegral_killed_le`, statement unchanged), under the headlines of the predecessor
packets OT (`hOT`) and KC-A (`hKC`), copied verbatim. From the closed-barrier form (`alive` is smaller). -/
theorem tsum_lintegral_killed_le_of
    (hOT : ∀ (k : ℕ) (V : Fin k → Set (Rd d)) (hV : ∀ i, IsCompact (V i)) (σ μd Cc M₀ : ℝ)
      (hσ : 0 < σ) {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c),
      ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Bm : ℝ≥0 → Ω → ℝ) (G : Fin k → Rd d → Ω → ℝ) (m : Fin k → Rd d → ℝ) (z₀ : Fin k → Rd d) (f : ℝ → ℝ)
        (a : ℝ) (T : ℝ≥0), 0 ≤ a → 0 < T → IsBrownianReal Bm P →
        IsGaussianProcess (fun (i : ℝ≥0 ⊕ (Fin k × Rd d)) ω => Sum.elim (fun t => Bm t ω) (fun p => G p.1 p.2 ω) i) P →
        (∀ i z, ∫ ω, G i z ω ∂P = 0) → (∀ i ω, ContinuousOn (fun z => G i z ω) (V i)) → (∀ i, z₀ i ∈ V i) →
        (∀ i z w, z ∈ V i → w ∈ V i → ∫ ω, (G i z ω - G i w ω) ^ 2 ∂P ≤ Cc * dist z w ^ 2) →
        (∀ i z w (t : ℝ≥0), z ∈ V i → w ∈ V i → t ≤ T → |∫ ω, Bm t ω * (G i z ω - G i w ω) ∂P| ≤ Cc * dist z w) →
        (∀ i, ∫ ω, G i (z₀ i) ω ^ 2 ∂P ≤ Cc) → (∀ i (t : ℝ≥0), t ≤ T → |∫ ω, Bm t ω * G i (z₀ i) ω ∂P| ≤ Cc) →
        (∀ i z, z ∈ V i → |m i z| ≤ M₀) → (∀ y, 0 < f y) →
        (∀ y y', |Real.log (f y) - Real.log (f y')| ≤ c * |y - y'|) →
        ∫⁻ ω, {ω | ∀ t ≤ T, 0 ≤ a + σ * Bm t ω + μd * t}.indicator
            (fun ω => (∏ i, ⨆ z ∈ V i, ENNReal.ofReal (Real.exp (lam * |G i z ω + m i z|))) *
              ENNReal.ofReal (f (a + σ * Bm T ω + μd * T))) ω ∂P ≤
          ENNReal.ofReal C * ∫⁻ ω, {ω | ∀ t ≤ T, -A ≤ a + σ * Bm t ω + μd * t}.indicator
            (fun ω => ENNReal.ofReal (f (a + σ * Bm T ω + μd * T))) ω ∂P)
    (hKC : ∀ {γ d : ℝ} (hγd : γ ^ 2 - 2 * d = 0) {y : ℝ} (hy : 0 ≤ y) {f : ℝ → ℝ≥0∞} (hf : Measurable f),
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (d * t)) *
          ∫⁻ w in MinkowskiContent.Killed.survSet y γ t.toNNReal, f (y + γ * t + w t.toNNReal)
            ∂BouRabeeGwynne.realWienerLaw =
        ∫⁻ z in Ioi 0, ENNReal.ofReal (Real.exp (γ * (z - y)) * (2 * min y z)) * f z)
    {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {V₀ : Set (Rd d)}
    (hV₀ : Bornology.IsBounded V₀) {l c h : ℝ} (hl : 0 ≤ l) (hc : 0 ≤ c) (hh : 0 < h) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ),
      IsWhiteNoise P W → ∀ (b : ℝ) (x : ℕ → Rd d) (f : ℝ → ℝ), 0 ≤ b → Measurable f → (∀ y, 0 < f y) →
        (∀ y z, |Real.log (f y) - Real.log (f z)| ≤ c * |y - z|) →
        ∑' n : ℕ, ∫⁻ ω in alive P W γ b ((n + 1) * h) (x n),
            ENNReal.ofReal (Real.exp (d * ((n + 1) * h)) * Real.exp (-(γ * height P W γ b ((n + 1) * h) (x n) ω)) *
              f (height P W γ b ((n + 1) * h) (x n) ω)) * oscExp P W l V₀ ((n + 1) * h) (x n) ω ∂P ≤
          ENNReal.ofReal (C * Real.exp (-(γ * b))) *
            ∫⁻ z in Ioi (-A), ENNReal.ofReal (min (b + A) (z + A) * f z) := by
  obtain ⟨A, C, hA, hC, hcl⟩ := tsum_lintegral_killed_closed_le_of hOT hKC hγ hγd hV₀ hl hc hh
  refine ⟨A, C, hA, hC, ?_⟩
  intro Ω _ P W hW b x f hb hf hfpos hflip
  refine le_trans (ENNReal.tsum_le_tsum fun n => lintegral_mono_set fun ω hω u hu => (hω u hu).le)
    (hcl P W hW b x f hb hf hfpos hflip)

set_option linter.unusedVariables false in
/-- **(6.3)** (MK l. 623–633; node `eq6.3`) in Y-units (`V = γ Y`, `a = γ b`, `λ O_n = l · sup|…|` with `l = λγ`):
for every `h > 0`, bounded box `V₀`, `α > 1` and `l ≥ 0` there is `C` with
`Σ_{n ≥ 1} e^{d t_n} E[e^{−α γ Y^b_{t_n}(x_n)} e^{l O_n} 1{min_{s ≤ t_n} Y^b_s(x_n) ≥ 0}] ≤ C e^{−γ b}` for all `b ≥ 0`
and all base points `x_n` (uniform in `b` and in the points). From the closed-barrier (6.3♯) with
`f(z) = e^{−γ(α − 1) z}` and `∫_{−A}^∞ (z + A) e^{−κ z} dz < ∞`. Conditional on OT and KC-A (plan rule D-6). -/
theorem tsum_lintegral_exp_killed_le_of
    (hOT : ∀ (k : ℕ) (V : Fin k → Set (Rd d)) (hV : ∀ i, IsCompact (V i)) (σ μd Cc M₀ : ℝ)
      (hσ : 0 < σ) {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c),
      ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Bm : ℝ≥0 → Ω → ℝ) (G : Fin k → Rd d → Ω → ℝ) (m : Fin k → Rd d → ℝ) (z₀ : Fin k → Rd d) (f : ℝ → ℝ)
        (a : ℝ) (T : ℝ≥0), 0 ≤ a → 0 < T → IsBrownianReal Bm P →
        IsGaussianProcess (fun (i : ℝ≥0 ⊕ (Fin k × Rd d)) ω => Sum.elim (fun t => Bm t ω) (fun p => G p.1 p.2 ω) i) P →
        (∀ i z, ∫ ω, G i z ω ∂P = 0) → (∀ i ω, ContinuousOn (fun z => G i z ω) (V i)) → (∀ i, z₀ i ∈ V i) →
        (∀ i z w, z ∈ V i → w ∈ V i → ∫ ω, (G i z ω - G i w ω) ^ 2 ∂P ≤ Cc * dist z w ^ 2) →
        (∀ i z w (t : ℝ≥0), z ∈ V i → w ∈ V i → t ≤ T → |∫ ω, Bm t ω * (G i z ω - G i w ω) ∂P| ≤ Cc * dist z w) →
        (∀ i, ∫ ω, G i (z₀ i) ω ^ 2 ∂P ≤ Cc) → (∀ i (t : ℝ≥0), t ≤ T → |∫ ω, Bm t ω * G i (z₀ i) ω ∂P| ≤ Cc) →
        (∀ i z, z ∈ V i → |m i z| ≤ M₀) → (∀ y, 0 < f y) →
        (∀ y y', |Real.log (f y) - Real.log (f y')| ≤ c * |y - y'|) →
        ∫⁻ ω, {ω | ∀ t ≤ T, 0 ≤ a + σ * Bm t ω + μd * t}.indicator
            (fun ω => (∏ i, ⨆ z ∈ V i, ENNReal.ofReal (Real.exp (lam * |G i z ω + m i z|))) *
              ENNReal.ofReal (f (a + σ * Bm T ω + μd * T))) ω ∂P ≤
          ENNReal.ofReal C * ∫⁻ ω, {ω | ∀ t ≤ T, -A ≤ a + σ * Bm t ω + μd * t}.indicator
            (fun ω => ENNReal.ofReal (f (a + σ * Bm T ω + μd * T))) ω ∂P)
    (hKC : ∀ {γ d : ℝ} (hγd : γ ^ 2 - 2 * d = 0) {y : ℝ} (hy : 0 ≤ y) {f : ℝ → ℝ≥0∞} (hf : Measurable f),
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (d * t)) *
          ∫⁻ w in MinkowskiContent.Killed.survSet y γ t.toNNReal, f (y + γ * t + w t.toNNReal)
            ∂BouRabeeGwynne.realWienerLaw =
        ∫⁻ z in Ioi 0, ENNReal.ofReal (Real.exp (γ * (z - y)) * (2 * min y z)) * f z)
    {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {V₀ : Set (Rd d)}
    (hV₀ : Bornology.IsBounded V₀) {h α l : ℝ} (hh : 0 < h) (hα : 1 < α) (hl : 0 ≤ l) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ),
      IsWhiteNoise P W → ∀ (b : ℝ) (x : ℕ → Rd d), 0 ≤ b →
        ∑' n : ℕ, ∫⁻ ω in {ω | ∀ u ∈ Icc (0 : ℝ) ((n + 1) * h), 0 ≤ height P W γ b u (x n) ω},
            ENNReal.ofReal (Real.exp (d * ((n + 1) * h)) *
              Real.exp (-(α * (γ * height P W γ b ((n + 1) * h) (x n) ω)))) *
              oscExp P W l V₀ ((n + 1) * h) (x n) ω ∂P ≤
          ENNReal.ofReal (C * Real.exp (-(γ * b))) := by
  set κ : ℝ := γ * (α - 1) with hκ
  have hκ0 : 0 < κ := mul_pos hγ (by linarith)
  obtain ⟨A, C₁, hA, hC₁, hcl⟩ := tsum_lintegral_killed_closed_le_of hOT hKC hγ hγd hV₀ hl hκ0.le hh
  set fκ : ℝ → ℝ := fun z => Real.exp (-(κ * z)) with hfκ
  -- the endpoint integral is finite and independent of `b`
  set J : ℝ≥0∞ := ∫⁻ z in Ioi (-A), ENNReal.ofReal ((z + A) * fκ z) with hJ
  have hJfin : J ≠ ⊤ := by
    have hint : IntegrableOn (fun z => 2 / κ * Real.exp (κ * A / 2) * Real.exp (-(κ / 2) * z)) (Ioi (-A)) :=
      (exp_neg_integrableOn_Ioi (-A) (by positivity : 0 < κ / 2)).const_mul _
    refine ne_top_of_le_ne_top (hint.lintegral_lt_top).ne (setLIntegral_mono' measurableSet_Ioi fun z hz => ?_)
    refine ENNReal.ofReal_le_ofReal ?_
    have hz : 0 ≤ z + A := by simp only [mem_Ioi] at hz; linarith
    -- `u ≤ (2/κ) e^{κu/2}` for `u = z + A ≥ 0`
    have h1 : z + A ≤ 2 / κ * Real.exp (κ * (z + A) / 2) := by
      have := Real.add_one_le_exp (κ * (z + A) / 2)
      rw [div_mul_eq_mul_div, le_div_iff₀ hκ0]
      nlinarith
    have h2 : Real.exp (κ * (z + A) / 2) * Real.exp (-(κ * z)) = Real.exp (κ * A / 2) * Real.exp (-(κ / 2) * z) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc (z + A) * fκ z ≤ 2 / κ * Real.exp (κ * (z + A) / 2) * Real.exp (-(κ * z)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 2 / κ * Real.exp (κ * A / 2) * Real.exp (-(κ / 2) * z) := by rw [mul_assoc, h2]; ring
  refine ⟨C₁ * J.toReal, mul_nonneg hC₁ ENNReal.toReal_nonneg, ?_⟩
  intro Ω _ P W hW b x hb
  have hfm : Measurable fκ := Real.measurable_exp.comp (measurable_const.mul measurable_id).neg
  have hfpos : ∀ y, 0 < fκ y := fun y => Real.exp_pos _
  have hflip : ∀ y z, |Real.log (fκ y) - Real.log (fκ z)| ≤ κ * |y - z| := by
    intro y z
    simp only [hfκ, Real.log_exp]
    rw [show -(κ * y) - -(κ * z) = κ * (z - y) by ring, abs_mul, abs_of_pos hκ0, abs_sub_comm]
  have hsum := hcl P W hW b x fκ hb hfm hfpos hflip
  have e : ∀ n : ℕ, ∀ ω, ENNReal.ofReal (Real.exp (d * ((n + 1) * h)) *
      Real.exp (-(α * (γ * height P W γ b ((n + 1) * h) (x n) ω)))) =
      ENNReal.ofReal (Real.exp (d * ((n + 1) * h)) * Real.exp (-(γ * height P W γ b ((n + 1) * h) (x n) ω)) *
        fκ (height P W γ b ((n + 1) * h) (x n) ω)) := by
    intro n ω
    congr 1
    have hH : Real.exp (-(α * (γ * height P W γ b ((n + 1) * h) (x n) ω))) =
        Real.exp (-(γ * height P W γ b ((n + 1) * h) (x n) ω)) * fκ (height P W γ b ((n + 1) * h) (x n) ω) := by
      simp only [hfκ, hκ, ← Real.exp_add]
      congr 1
      ring
    rw [hH]
    ring
  simp_rw [e]
  refine hsum.trans ?_
  have hJle : ∫⁻ z in Ioi (-A), ENNReal.ofReal (min (b + A) (z + A) * fκ z) ≤ J :=
    setLIntegral_mono' measurableSet_Ioi fun z hz =>
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right _ _) (hfpos z).le)
  calc ENNReal.ofReal (C₁ * Real.exp (-(γ * b))) * ∫⁻ z in Ioi (-A), ENNReal.ofReal (min (b + A) (z + A) * fκ z)
      ≤ ENNReal.ofReal (C₁ * Real.exp (-(γ * b))) * ENNReal.ofReal J.toReal := by
        rw [ENNReal.ofReal_toReal hJfin]; exact mul_le_mul' le_rfl hJle
    _ = ENNReal.ofReal (C₁ * J.toReal * Real.exp (-(γ * b))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

end CriticalCase.MK.Crit
