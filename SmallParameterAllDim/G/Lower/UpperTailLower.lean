import SmallParameterAllDim.G.Lower.Windows
import SmallParameterAllDim.G.Geodesic.Unique
import SmallParameterAllDim.Conformal.Extension
import SmallParameterAllDim.Frozen.G.Defs.MaxDev
import HigherDimLQGMetric.CM.Holder

/-!
# G (9.8): the lower bound of the upper tail from the conformal identity (packet G2-P9l of PLAN-G)

G §9.1, Proposition 9.2 (p. 30): at a parameter with the strong axioms and an a.s. unique global geodesic `0 → e₁`,
`P[M > r] ≥ ¼ exp(−C_d Q² r³)` for `0 < r < c_d`, with dimensional constants (9.8).

Main result (namespace `SmallParameterAllDim.G`):
* `upperTailLower_of_mobCov` (**G2-P9l**): for `2 ≤ d` and under the named input `BendDriftInput d` (the single-bend
  content of G (9.4), packet G2-P9f, still being proved), there are `c, C > 0` such that for every subcritical `ξ` with
  `Q = distExp d ξ ≥ 1`, every strong assignment `D` with the conformal identity `Mob.MobCovRd d ξ Q D` (consumed as a
  hypothesis), every normalized LGF `h` on any probability space and every a.s. family `η` of constant-speed geodesics
  `0 → e₁` of `D_h`: `P{r < maxDev d η} ≥ ¼ exp(−C Q² r³)` for `0 < r < c`.

Route (G p. 30 with flaw F9.1's window events, as planned in `blueprint/G2.md` §9.2):
1. `R = 100 r`, one transverse `u` with `|u| = R`; `U = U_R = slabU d 200 R`; windows `S₀ = (U ∩ H) ∖ B̄((1/2)e₁, 2r)`
   and `S_u = (U ∩ H) ∖ B̄((1/2)e₁ + u, 2r)`.
2. On `{maxDev ≤ r}` the unique geodesic lies in `T_r`, so the internal metric `D_h(·,·;U)` has the window event of
   `S₀` (`winEventRd_of_geod_subset_tube` with `u = 0`). The two windows cannot both occur (`not_winEventRd_and`).
3. On the coupling extension of C4 (`Mob.exists_mobCoupling_extension'`), the conformal identity (`MobCovRd`) and
   `winEventRd_of_mobMetric` give: on `{maxDev ≤ r}`, the shifted field `h̄ + (G − c)` has the window event of `S_u`.
4. C7's σ₀-functional (`Mob.exists_isSigma0MetricRd`) writes that window event, up to null sets, as
   `{pair0Rd (h̄ + F) ∈ A}` with one measurable `A`, where `F` is the bend drift of G2-P9f (equal to `G` on `U`).
5. `HigherDimLQGMetric.lemma71_pair0_reverse` (`p_H = 2`, Cauchy–Schwarz): `P{h + F ∈ A} ≤ e^{K²/2} P{h ∈ A}^{1/2}`,
   `K = C_F Q R^{3/2}`; with `{h ∈ A} ⊆ {r < maxDev}` a.s. (step 2) this is `1 − q ≤ e^{K²/2} √q`, `q = P{r < maxDev}`,
   hence `q ≥ ¼ e^{−K²}` (`quarter_le_of_one_sub_le`), `K² = C_F² 10⁶ Q² r³`.
No measurability of `maxDev ∘ η` is needed (outer measures; `toMeasurable`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace

namespace SmallParameterAllDim.G

open HigherDimLFPP (Rd e₁)
open HigherDimLFPP.Lower (horiz transv)
open HigherDimLQGMetric
open HigherDimLQGContinuity (subcritSet)

variable {d : ℕ}

/-! ## 0. The named input (packet G2-P9f, still being proved) -/

/-- **The planned content of G (9.4) for one bend** (packet G2-P9f, `bendDrift_isCMBounded`; PLAN-G Layer F and
`blueprint/G2.md` §14: "drift `g_{b,R} = Q log σ_{ψ_{Rb}}` on `U_R`, bound `C_d Q R^{3/2}`"), at the bend parameter
`b = u/R` (`|b| ≤ 1`): there are `C_d` and `R_d > 0` such that for all `Q ≥ 1`, `0 < R ≤ R_d` and every transverse `u` with
`|u| ≤ R` some continuous drift `F` equals `Q log σ_{ψ_u}` on `U_R = slabU d 200 R` and has Cameron–Martin bound
`C_d Q R^{3/2}`. (The Lipschitz-in-`b` clause of (9.4) is not needed for (9.8).) -/
def BendDriftInput (d : ℕ) : Prop :=
  ∃ C R₀ : ℝ, 0 < R₀ ∧ ∀ Q : ℝ, 1 ≤ Q → ∀ R ∈ Ioc (0 : ℝ) R₀, ∀ u : Rd d, ⟪u, e₁ d⟫ = 0 → ‖u‖ ≤ R →
    ∃ F : C(Rd d, ℝ), (∀ x ∈ slabU d 200 R, F x = Q * Real.log (bendPsiScale u x)) ∧
      IsCMBounded (F : Rd d → ℝ) (C * Q * R ^ (3 / 2 : ℝ))

/-! ## 1. Deterministic helpers -/

/-- the elementary inequality behind G's last line: `1 − x ≤ a √x`, `a ≥ 1`, `0 ≤ x` give `x ≥ 1/(4a²)` -/
theorem quarter_le_of_one_sub_le {x a : ℝ} (hx : 0 ≤ x) (ha : 1 ≤ a) (h : 1 - x ≤ a * Real.sqrt x) :
    1 / 4 * (a ^ 2)⁻¹ ≤ x := by
  have ha0 : 0 < a := by linarith
  have hs := Real.sqrt_nonneg x
  have hsx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have ha2 : 0 < a ^ 2 := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ ha2]
  by_cases hx2 : 1 / 2 ≤ x
  · nlinarith
  · have hx2 := lt_of_not_ge hx2
    have h1 : 1 / 2 ≤ a * Real.sqrt x := by linarith
    have h2 : 1 / 4 ≤ (a * Real.sqrt x) ^ 2 := by nlinarith
    nlinarith

/-- a unit vector orthogonal to `e₁` (`2 ≤ d`) -/
theorem exists_transverse_unit (hd : 2 ≤ d) : ∃ v : Rd d, ⟪v, e₁ d⟫ = 0 ∧ ‖v‖ = 1 := by
  refine ⟨EuclideanSpace.single (⟨1, by omega⟩ : Fin d) (1 : ℝ), ?_, by simp⟩
  rw [EuclideanSpace.inner_single_left]
  simp [HigherDimLFPP.e₁]

/-- the internal metric's window event only sees the values at `0`, `e₁` and the window points -/
theorem winEventRd_congr {D D' : Rd d → Rd d → ℝ≥0∞} {S : Set (Rd d)} (h0 : D 0 (e₁ d) = D' 0 (e₁ d))
    (hS : ∀ q : Fin d → ℚ, hPt d q ∈ S →
      D 0 (hPt d q) = D' 0 (hPt d q) ∧ D (hPt d q) (e₁ d) = D' (hPt d q) (e₁ d)) :
    winEventRd D S ↔ winEventRd D' S := by
  unfold winEventRd
  rw [h0]
  refine and_congr_right fun _ => exists_congr fun δ => and_congr_right fun _ =>
    forall_congr' fun q => ?_
  refine ⟨fun H hq => ?_, fun H hq => ?_⟩
  · rw [← (hS q hq).1, ← (hS q hq).2]; exact H hq
  · rw [(hS q hq).1, (hS q hq).2]; exact H hq

/-- restriction of a mean-zero pairing vector to the tests supported in `U` -/
def resU (U : Set (Rd d)) (v : TestRd0 d → ℝ) : Mob.TestRd0On U → ℝ := fun φ => v φ.1

theorem measurable_resU (U : Set (Rd d)) : Measurable (resU (d := d) U) :=
  measurable_pi_iff.mpr fun φ => measurable_pi_apply φ.1

theorem pair0OnRd_eq_resU (U : Set (Rd d)) (x : DistRd d) : Mob.pair0OnRd U x = resU U (pair0Rd x) := rfl

theorem measurable_pair0Rd' : Measurable (pair0Rd (d := d)) :=
  measurable_pi_iff.mpr fun φ => measurable_distOn_apply φ.1

/-- the σ₀ coordinates of `h̄ + c + G` on `U` are those of `h̄ + F` whenever `F = G` on `U` (constants and the values
off `U` are invisible to mean-zero tests supported in `U`) -/
theorem pair0OnRd_shift_eq {U : Set (Rd d)} {F : C(Rd d, ℝ)} {G : TestRd d} (hFG : ∀ y ∈ U, F y = G y)
    (x : DistRd d) (c : ℝ) :
    Mob.pair0OnRd U (addFun (addConst x c) (Mob.testContRd G)) = resU U (pair0Rd (addFun x F)) := by
  funext φ
  simp only [Mob.pair0OnRd, resU, pair0Rd]
  rw [addFun_apply, addConst_apply_testRd0 x c φ.1, addFun_apply]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ U
  · simp only [Mob.testContRd_apply', hFG y hy]
  · have : φ.1.1 y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (φ.2 h)
    simp [this]

/-- the window event of `A`-coordinates: `{v | Win(dm(v|_U), S)}` -/
def winSet {U : Set (Rd d)} (dm : (Mob.TestRd0On U → ℝ) → Rd d → Rd d → ℝ≥0∞) (S : Set (Rd d)) :
    Set (TestRd0 d → ℝ) :=
  {v | winEventRd (dm (resU U v)) S}

theorem measurableSet_winSet {U : Set (Rd d)} {dm : (Mob.TestRd0On U → ℝ) → Rd d → Rd d → ℝ≥0∞}
    (hdm : Measurable dm) (S : Set (Rd d)) : MeasurableSet (winSet dm S) := by
  refine measurableSet_winEventRd (fun v => dm (resU U v)) (fun z w => ?_) S
  have h1 : Measurable fun v => dm (resU U v) := hdm.comp (measurable_resU U)
  exact (measurable_pi_apply w).comp ((measurable_pi_apply z).comp h1)

/-- **σ₀ transfer of window events**: for `S ⊆ U ∋ 0, e₁`, a.s. the window event of `D_{h+g}(·,·;U)` is that of the
σ₀-functional `dm` of C7 read on the mean-zero `U`-pairings of `h + g` -/
theorem ae_winEventRd_iff {D : DistRd d → ContMetric d} {U : Set (Rd d)}
    {dm : (Mob.TestRd0On U → ℝ) → Rd d → Rd d → ℝ≥0∞} (hdm : Mob.IsSigma0MetricRd D U dm)
    {S : Set (Rd d)} (hSU : S ⊆ U) (h0 : (0 : Rd d) ∈ U) (h1 : e₁ d ∈ U)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d)
    (hh : IsWholeSpaceLGF h P) (g : TestRd d) :
    ∀ᵐ ω ∂P, winEventRd ((D (addFun (h ω) (Mob.testContRd g))).internal U) S ↔
      winEventRd (dm (Mob.pair0OnRd U (addFun (h ω) (Mob.testContRd g)))) S := by
  filter_upwards [hdm.2 P h g hh] with ω ⟨c, hc0, hct, hc⟩
  rw [winEventRd_congr (D' := fun z w => c * dm (Mob.pair0OnRd U (addFun (h ω) (Mob.testContRd g))) z w)
    (hc 0 h0 _ h1) fun q hq => ⟨hc 0 h0 _ (hSU hq), hc _ (hSU hq) _ h1⟩]
  exact winEventRd_smul_iff _ S hc0.ne' hct.ne

/-! ## 2. Proposition 9.2, (9.8) -/

/-- **G (9.8)** (Proposition 9.2, p. 30; packet G2-P9l), conditional on the conformal identity `MobCovRd` (a
hypothesis by design: it is discharged by C15/C17) and on the single-bend drift bound `BendDriftInput d` (packet G2-P9f).
Dimensional constants `c, C > 0` (they depend on `d` only through the constants of `BendDriftInput d`): for every
subcritical `ξ` with `Q = distExp d ξ ≥ 1`, every strong assignment `D` with `MobCovRd d ξ Q D`, every normalized LGF `h`
on any probability space, every a.s. family `η` of constant-speed `D_h`-geodesics `0 → e₁`, and `0 < r < c`:
`P{r < maxDev d η} ≥ ¼ exp(−C Q² r³)`. -/
theorem upperTailLower_of_mobCov (hd : 2 ≤ d) (hB : BendDriftInput d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ξ ∈ subcritSet d, 1 ≤ distExp d ξ →
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      Mob.MobCovRd d ξ (distExp d ξ) D →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsNormalizedLGF h P → ∀ η : Ω → C(unitInterval, Rd d),
        (∀ᵐ ω ∂P, IsConstSpeedGeod (D (h ω)) 0 (e₁ d) (η ω)) →
        ∀ r : ℝ, 0 < r → r < c →
          ENNReal.ofReal (1 / 4 * Real.exp (-(C * distExp d ξ ^ 2 * r ^ 3))) ≤
            P {ω | r < STG.maxDev d (η ω)} := by
  obtain ⟨C₀, R₀, hR₀, hB⟩ := hB
  obtain ⟨v, hv, hv1⟩ := exists_transverse_unit hd
  have hd0 : 0 < d := by omega
  have hd1 : 1 ≤ d := by omega
  refine ⟨min R₀ (1 / 1000) / 100, C₀ ^ 2 * 10 ^ 6 + 1, by positivity, by positivity, ?_⟩
  intro ξ hξ hQ D hD hMob Ω _ P _ h hh η hη r hr hrc
  set Q := distExp d ξ with hQdef
  set R : ℝ := 100 * r with hRdef
  have hR0 : 0 < R := by positivity
  have hRm : R < min R₀ (1 / 1000) := by rw [hRdef]; linarith
  have hRR₀ : R ≤ R₀ := hRm.le.trans (min_le_left _ _)
  have hR1 : R ≤ 1 / 1000 := hRm.le.trans (min_le_right _ _)
  have hrR : r ≤ R := by rw [hRdef]; linarith
  set u : Rd d := R • v with hudef
  have hu : ⟪u, e₁ d⟫ = 0 := by rw [hudef, real_inner_smul_left, hv, mul_zero]
  have hunorm : ‖u‖ = R := by rw [hudef, norm_smul, hv1, mul_one, Real.norm_of_nonneg hR0.le]
  have hu1 : ‖u‖ ≤ 1 / 1000 := hunorm ▸ hR1
  obtain ⟨F, hFU, hFcm⟩ := hB Q hQ R ⟨hR0, hRR₀⟩ u hu hunorm.le
  set U := slabU d 200 R with hUdef
  have hUo : IsOpen U := isOpen_slabU d 200 R
  have hKR0 : (0 : ℝ) < 200 * R := by positivity
  have hKR : (200 : ℝ) * R ≤ 1 / 4 := by linarith
  have h0U : (0 : Rd d) ∈ U := zero_mem_slabU hKR0
  have h1U : e₁ d ∈ U := e₁_mem_slabU hd0 hKR0
  obtain ⟨dm, hdm⟩ := Mob.exists_isSigma0MetricRd hd1 hD hUo
  set S₀ := (U ∩ midH d) \ Metric.closedBall ((1 / 2 : ℝ) • e₁ d) (2 * r) with hS₀
  set Su := (U ∩ midH d) \ Metric.closedBall ((1 / 2 : ℝ) • e₁ d + u) (2 * r) with hSu
  have hSuU : Su ⊆ U := fun x hx => hx.1.1
  set A := winSet dm Su with hAdef
  have hA : MeasurableSet A := measurableSet_winSet hdm.1 Su
  -- almost-sure facts on the original space
  have hhc : IsLGFPlusCont h P := hh.1.isLGFPlusBddCont.isLGFPlusCont
  have hgeoP : ∀ᵐ ω ∂P, ∀ z w : Rd d, ∃ γ, IsConstSpeedGeod (D (h ω)) z w γ := by
    filter_upwards [ConformalDimension.strong_proper hd hξ.1 hξ.2 hD P h hh.1, hD.length P h hhc] with ω hp hl
    exact fun z w => sec8_exists_constSpeedGeod (D (h ω)) hl z w
  have huniqP := ae_existsUnique_constSpeedGeod hd hξ hD P hh
  have hlenP := hD.length P h hhc
  have hwin0 := ae_winEventRd_iff hdm hSuU h0U h1U P h hh.1 0
  have hdom0 : bendDom (0 : Rd d) 200 R = U := by
    ext x
    simp only [bendDom, mem_ofPred_eq, bendPhi_zero_left]
    exact ⟨fun hx => hx.2, fun hx => ⟨by linarith [norm_le_of_mem_slabU hd0 hx], hx⟩⟩
  have hsep : 2 * (2 * r) < ‖(1 / 2 : ℝ) • e₁ d - ((1 / 2 : ℝ) • e₁ d + u)‖ := by
    rw [show (1 / 2 : ℝ) • e₁ d - ((1 / 2 : ℝ) • e₁ d + u) = -u by abel, norm_neg, hunorm, hRdef]
    linarith
  -- step 2: `{h ∈ A} ⊆ {r < maxDev}` almost surely
  have hclaimP : ∀ᵐ ω ∂P, pair0Rd (h ω) ∈ A → r < STG.maxDev d (η ω) := by
    filter_upwards [hgeoP, huniqP, hη, hlenP, hwin0] with ω hg hu' hηω hl hw
    intro hA'
    by_contra hle
    have hle' := not_lt.1 hle
    have hPT : ∀ t, η ω t ∈ tubeRd d r := (iSup_infDist_le_iff (η ω) r).1 hle'
    have huniq : ∀ γ, IsConstSpeedGeod (D (h ω)) 0 (e₁ d) γ → γ = η ω := fun γ hγ => hu'.unique hγ hηω
    have hW0 : winEventRd ((D (h ω)).internal U) S₀ := by
      have := winEventRd_of_geod_subset_tube hd0 (D (h ω)) hg hηω huniq hR0 hR1 (u := 0) (by simp)
        (by simpa using hR0.le) hr hrR hPT one_ne_zero ENNReal.one_ne_top (d' := (D (h ω)).internal U)
        (by
          intro z _ w _
          rw [hdom0, bendPhi_zero_left, bendPhi_zero_left, one_mul])
      simpa only [add_zero] using this
    have hWu : winEventRd ((D (h ω)).internal U) Su := by
      have e : addFun (h ω) (Mob.testContRd 0) = h ω := by
        have : Mob.testContRd (0 : TestRd d) = 0 := by ext; rfl
        rw [this, addFun_zero]
      rw [e] at hw
      exact hw.2 (by rw [pair0OnRd_eq_resU]; exact hA')
    exact not_winEventRd_and hd0 (D (h ω)) hl hKR0 hsep ⟨hW0, hWu⟩
  -- step 3: the coupling extension of C4 and the conformal identity
  have hϕ := isMobNbhd_bendDom hd0 hu hu1 200 R
  obtain ⟨P', G, c, hP', hfst, -, hfstG, hsnd, hsndl, hcm, -, hGval, hcoup⟩ :=
    Mob.exists_mobCoupling_extension' hϕ Q P hh.1
  have := hP'
  have hfm : Measurable fun p : Ω × DistRd d => Mob.testContRd G - ContinuousMap.const (Rd d) (c p) :=
    ((continuous_const.sub ContinuousMap.continuous_const').measurable).comp hcm
  have hMC' := hMob (bendPhi u) (bendScale u) (bendReg u) (bendDom u 200 R) hϕ P' (fun p => h p.1)
    (fun p => p.2) (fun p => Mob.testContRd G - ContinuousMap.const (Rd d) (c p)) hfstG hsnd hfm hcoup
  have hlift : ∀ {q : Ω → Prop}, (∀ᵐ ω ∂P, q ω) → ∀ᵐ p ∂P', q p.1 := by
    intro q hq
    rw [← hfst] at hq
    exact ae_of_ae_map measurable_fst.aemeasurable hq
  have hwinU := ae_winEventRd_iff hdm hSuU h0U h1U P' (fun p => addConst p.2 (-c p))
    (hsnd.addConst hcm.neg) G
  -- the drift of G2-P9f agrees with C4's drift on `U`
  have hFG : ∀ y ∈ U, F y = G y := by
    intro y hy
    have hyim : y ∈ bendPhi u '' bendDom u 200 R := by
      rw [bendPhi_image_bendDom hd0 hu hu1 hKR]; exact hy
    rw [hGval (bendPsi u) (fun x hx => bendPsi_bendPhi u hx.ne') y hyim, hFU y hy]
    have hy3 : ‖y‖ ≤ 3 := by linarith [norm_le_of_mem_slabU hd0 hy]
    have hpos := bendDen_neg_bendA_pos hd0 hu hu1 hy3
    have hne : Mob.bendDen (-bendA u) ((bendRot u).symm y) ≠ 0 :=
      (lt_of_lt_of_le (by norm_num) hpos).ne'
    rw [bendScale, bendDen_bendPsi u hne, inv_inv, bendPsiScale, Real.log_inv]
    ring
  -- the shifted field has the `u`-window on `{maxDev ≤ r}`
  have hclaimP' : ∀ᵐ p ∂P', STG.maxDev d (η p.1) ≤ r → pair0Rd (addFun p.2 F) ∈ A := by
    filter_upwards [hlift hgeoP, hlift huniqP, hlift hη, hMC', hwinU] with p hg hu' hηω hmc hw
    intro hle
    have hPT : ∀ t, η p.1 t ∈ tubeRd d r := (iSup_infDist_le_iff (η p.1) r).1 hle
    have huniq : ∀ γ, IsConstSpeedGeod (D (h p.1)) 0 (e₁ d) γ → γ = η p.1 :=
      fun γ hγ => hu'.unique hγ hηω
    have hW := winEventRd_of_mobMetric hd0 (D (h p.1)) hg hηω huniq hR0 hR1 hu hunorm.le hr hrR hPT D p.2 _ hmc
    have e : addFun p.2 (Mob.testContRd G - ContinuousMap.const (Rd d) (c p)) =
        addFun (addConst p.2 (-c p)) (Mob.testContRd G) := by
      rw [addConst, addFun_addFun]
      congr 1
      ext y
      simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.const_apply]
      ring
    rw [e] at hW
    have h2 := hw.1 hW
    rw [pair0OnRd_shift_eq hFG] at h2
    exact h2
  -- step 5: the measure computation
  set q := P {ω | r < STG.maxDev d (η ω)} with hqdef
  set T := toMeasurable P {ω | r < STG.maxDev d (η ω)} with hTdef
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  have hPT : P T = q := measure_toMeasurable _
  have hsub : {ω | r < STG.maxDev d (η ω)} ⊆ T := subset_toMeasurable _ _
  set B : Set (DistRd d) := {x | pair0Rd (addFun x F) ∈ A} with hBdef
  have hBm : MeasurableSet B := by
    have hm : Measurable fun x : DistRd d => pair0Rd (addFun x F) := by
      have e : (fun x : DistRd d => pair0Rd (addFun x F)) = cmShiftPath F ∘ pair0Rd := by
        funext x; exact (cmShiftPath_pair0 x F).symm
      rw [e]; exact (measurable_cmShiftPath F).comp measurable_pair0Rd'
    exact hA.preimage hm
  have s1 : 1 - q ≤ P' (Prod.fst ⁻¹' Tᶜ) := by
    rw [← Measure.map_apply measurable_fst hT.compl, hfst, prob_compl_eq_one_sub hT, hPT]
  have s2 : P' (Prod.fst ⁻¹' Tᶜ) ≤ P' (Prod.snd ⁻¹' B) := by
    apply measure_mono_ae
    filter_upwards [hclaimP'] with p hp hpT
    exact hp (not_lt.1 fun hlt => hpT (hsub hlt))
  have s3 : P' (Prod.snd ⁻¹' B) = P {ω | pair0Rd (addFun (h ω) F) ∈ A} := by
    rw [← Measure.map_apply measurable_snd hBm, hsndl, Measure.map_apply hh.1.measurable hBm]
    rfl
  have s4 := lemma71_pair0_reverse hh.1 F hFcm (pH := 2) one_lt_two A hA
  have s5 : P {ω | pair0Rd (h ω) ∈ A} ≤ q := by
    apply measure_mono_ae
    filter_upwards [hclaimP] with ω hω h'
    exact hω h'
  set K : ℝ := C₀ * Q * R ^ (3 / 2 : ℝ) with hKdef
  set a : ℝ := Real.exp ((2 - 1) / 2 * K ^ 2) with hadef
  have hmain : 1 - q ≤ ENNReal.ofReal a * q ^ (1 - (2 : ℝ)⁻¹) :=
    s1.trans (s2.trans (s3.le.trans (s4.trans (by gcongr))))
  have hq1 : q ≤ 1 := prob_le_one
  have hqt : q ≠ ⊤ := measure_ne_top _ _
  have hreal : 1 - q.toReal ≤ a * Real.sqrt q.toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hqt)) hmain
    rw [ENNReal.toReal_sub_of_le hq1 ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, ← ENNReal.toReal_rpow] at this
    rw [Real.sqrt_eq_rpow]
    convert this using 3
    norm_num
  have ha1 : 1 ≤ a := Real.one_le_exp (by positivity)
  have hquart := quarter_le_of_one_sub_le ENNReal.toReal_nonneg ha1 hreal
  have ha2 : (a ^ 2)⁻¹ = Real.exp (-K ^ 2) := by
    rw [hadef, ← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    push_cast
    ring
  have hK2 : K ^ 2 ≤ (C₀ ^ 2 * 10 ^ 6 + 1) * Q ^ 2 * r ^ 3 := by
    have hR32 : (R ^ (3 / 2 : ℝ)) ^ 2 = R ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
      norm_num
    have e : K ^ 2 = C₀ ^ 2 * 10 ^ 6 * Q ^ 2 * r ^ 3 := by
      rw [hKdef, mul_pow, mul_pow, hR32, hRdef]
      ring
    rw [e]
    nlinarith [sq_nonneg Q, pow_pos hr 3, mul_nonneg (sq_nonneg Q) (pow_pos hr 3).le]
  rw [ENNReal.ofReal_le_iff_le_toReal hqt]
  calc 1 / 4 * Real.exp (-((C₀ ^ 2 * 10 ^ 6 + 1) * Q ^ 2 * r ^ 3))
      ≤ 1 / 4 * Real.exp (-K ^ 2) := by
        gcongr
    _ = 1 / 4 * (a ^ 2)⁻¹ := by rw [ha2]
    _ ≤ q.toReal := hquart

end SmallParameterAllDim.G
