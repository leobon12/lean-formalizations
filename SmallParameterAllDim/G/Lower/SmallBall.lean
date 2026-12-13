import SmallParameterAllDim.G.Lower.Windows
import SmallParameterAllDim.G.Lower.MaxLikelihood
import SmallParameterAllDim.G.Lower.Drift
import SmallParameterAllDim.Conformal.Extension
import SmallParameterAllDim.G.Geodesic.Unique
import SmallParameterAllDim.Frozen.G.Defs.MaxDev
import ConformalDimension.Inputs.Proper

/-!
# G (9.1): the small-ball bound from the conformal identity (packet G2-P9k of `planning/PLAN-G.md`)

G (`source/transverse-geodesics-every-dimension-2026-10-26.pdf`), §9, Proposition 9.1 (pp. 27–30):
`P[M ≤ r] ≤ C_d (Q^{2/3} r)^{d−1}` for every `r > 0`, with `C_d` independent of the parameter, when `Q ≥ 1`.

The conformal identity (1.3) enters as the hypothesis `Mob.MobCovRd d ξ (distExp d ξ) D` (consumed by design; it is proved
by the C-track, C15/C17). The bend drift of G (9.4) (packet G2-P9f, still being proved) enters as the named hypothesis
`BendDriftFamilyInput d`, whose content is exactly what G2-P9f's draft proves (`bendDrift`, `contDiff_bendDrift`,
`hasCompactSupport_bendDrift`, `bendDrift_eq_log`, `bendDrift_isCMBounded`).

Route (G's Step 4, with the window events of flaw F9.1 and the finite maximum of F9.3):
* `measure_tube_le_lintegral_win` (one bend `ϕ_u`): `P[η ⊂ T_r] ≤ E[1_{E_u} L_u]`, where `E_u` is the window event of the
  `σ₀(U_R)` functional `dm` (C7) read on the pairings of `h` and `L_u` the Cameron–Martin likelihood of the drift. Chain:
  the coupling of `h ∘ ψ_u + Q log σ_{ψ_u}` with a fresh LGF `h̄` on an extension (C4 `exists_extension_mobPull`, which
  also identifies the pairings of `h̄` on `U_R` with those of `h` — this makes the event measurable on `Ω`), the covariance
  `MobCovRd`, the window lemma `winEventRd_of_mobMetric` (P9c), the `σ₀` functional for the coupled field, the law of `h̄`,
  and Cameron–Martin `lgf_cameronMartin_cmLik` (P9h).
* `ae_win_disjoint`: a.s. the events `E_u` of windows at distance `> 4r` are disjoint (`dm` is a.s. a positive multiple of
  `D_h(·,·;U_R)`, and `not_winEventRd_and`).
* `smallBall_of_mobCov` (**G2-P9k**): a transverse lattice of spacing `5r` in `B_R`, `R = Q^{−2/3}/1000`, gives
  `N ≥ (R/(10 (d−1) r))^{d−1}` disjoint events, so `N P[M ≤ r] ≤ E max L ≤ C` (P9h `lintegral_iSup_cmLik_le`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped ENNReal RealInnerProductSpace

namespace SmallParameterAllDim.G

open HigherDimLFPP (Rd e₁)
open HigherDimLFPP.Lower (horiz transv)
open HigherDimLQGMetric HigherDimLQGContinuity
open SmallParameterAllDim.Mob (IsMobNbhd IsMobCoupling MobCovRd mobMetric IsSigma0MetricRd pair0OnRd testContRd
  TestRd0On)

variable {d : ℕ}

/-! ## 1. The named input of G2-P9f -/

/-- **The planned content of G2-P9f** (`bendDrift_isCMBounded`, G (9.4), p. 28, with the drift of G p. 28): a family of
smooth functions `g Q R b` (G's `g_{b,R}` at coefficient `Q`), compactly supported for `R > 0`, equal on `U_R`
(`slabU d 200 R`) to the conformal coordinate drift `Q log σ_{ψ_{Rb}}` for transverse `|b| ≤ 1` and `R ≤ 1/1000`, with
the dual Cameron–Martin bounds `IsCMBounded g_{b,R} (C Q R^{3/2})` and
`IsCMBounded (g_{b,R} − g_{b',R}) (C Q R^{3/2} |b − b'|)`. Discharged by G2-P9f's `bendDrift` with `contDiff_bendDrift`,
`hasCompactSupport_bendDrift`, `bendDrift_eq_log`, `bendDrift_isCMBounded`. -/
def BendDriftFamilyInput (d : ℕ) : Prop :=
  ∃ (g : ℝ → ℝ → Rd d → Rd d → ℝ) (C : ℝ), 0 < C ∧
    (∀ Q R : ℝ, ∀ b : Rd d, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g Q R b)) ∧
    (∀ Q R : ℝ, 0 < R → ∀ b : Rd d, HasCompactSupport (g Q R b)) ∧
    (∀ Q R : ℝ, 0 < R → R ≤ 1 / 1000 → ∀ b : Rd d, ⟪b, e₁ d⟫ = 0 → ‖b‖ ≤ 1 →
      ∀ x ∈ slabU d 200 R, g Q R b x = Q * Real.log (bendPsiScale (R • b) x)) ∧
    (∀ Q R : ℝ, 0 ≤ Q → 0 < R → R ≤ 1 / 1000 → ∀ b b' : Rd d,
      ⟪b, e₁ d⟫ = 0 → ⟪b', e₁ d⟫ = 0 → ‖b‖ ≤ 1 → ‖b'‖ ≤ 1 →
      IsCMBounded (g Q R b) (C * Q * R ^ (3 / 2 : ℝ)) ∧
      IsCMBounded (fun x => g Q R b x - g Q R b' x) (C * Q * R ^ (3 / 2 : ℝ) * ‖b - b'‖))

/-! ## 2. Small helpers -/

/-- the midline window set of the bend `ϕ_u`: `(U_R ∩ H) ∖ B̄((1/2, u), 2r)` -/
def winSetRd (d : ℕ) (R r : ℝ) (u : Rd d) : Set (Rd d) :=
  (slabU d 200 R ∩ midH d) \ Metric.closedBall ((1 / 2 : ℝ) • e₁ d + u) (2 * r)

theorem winSetRd_subset (R r : ℝ) (u : Rd d) : winSetRd d R r u ⊆ slabU d 200 R := fun _ hz => hz.1.1

/-- the window event only reads `D` on `U × U` when `0, e₁ ∈ U` and `S ⊆ U` -/
theorem winEventRd_congr_on {D₁ D₂ : Rd d → Rd d → ℝ≥0∞} {U S : Set (Rd d)} (h0 : (0 : Rd d) ∈ U)
    (h1 : e₁ d ∈ U) (hS : S ⊆ U) (hD : ∀ z ∈ U, ∀ w ∈ U, D₁ z w = D₂ z w) :
    winEventRd D₁ S ↔ winEventRd D₂ S := by
  unfold winEventRd
  rw [hD 0 h0 _ h1]
  refine and_congr_right fun _ => exists_congr fun δ => and_congr_right fun _ =>
    forall_congr' fun q => imp_congr_right fun hq => ?_
  rw [hD 0 h0 _ (hS hq), hD _ (hS hq) _ h1]

/-- `x + (−a) + G = x + (G − a)` -/
theorem addFun_addConst_neg (x : DistRd d) (a : ℝ) (F : C(Rd d, ℝ)) :
    addFun (addConst x (-a)) F = addFun x (F - ContinuousMap.const (Rd d) a) := by
  rw [← addFun_const, addFun_addFun]
  congr 1
  ext y
  simp only [ContinuousMap.add_apply, ContinuousMap.const_apply, ContinuousMap.sub_apply]
  ring

/-- mean-zero pairings do not see additive constants -/
theorem pair0OnRd_addFun_addConst (U : Set (Rd d)) (x : DistRd d) (a : ℝ) (F : C(Rd d, ℝ)) :
    pair0OnRd U (addFun (addConst x a) F) = pair0OnRd U (addFun x F) := by
  funext φ
  simp only [pair0OnRd, addFun_apply, addConst_apply_of_integral_eq_zero x a φ.1.2]

theorem measurable_pair0OnRd_addFun (U : Set (Rd d)) (F : C(Rd d, ℝ)) :
    Measurable fun x : DistRd d => pair0OnRd U (addFun x F) := by
  refine measurable_pi_iff.2 fun φ => ?_
  have e : (fun x : DistRd d => pair0OnRd U (addFun x F) φ) =
      fun x => x φ.1.1 + ∫ y, φ.1.1 y * F y := by
    funext x; simp only [pair0OnRd, addFun_apply]
  rw [e]
  exact (measurable_distOn_apply _).add_const _

/-- the window event of a `σ₀(U)` functional, as a measurable set of pairing vectors -/
theorem measurableSet_winEventRd_dm {U : Set (Rd d)} {dm : (TestRd0On U → ℝ) → Rd d → Rd d → ℝ≥0∞}
    (hdm : Measurable dm) (S : Set (Rd d)) : MeasurableSet {v : TestRd0On U → ℝ | winEventRd (dm v) S} :=
  measurableSet_winEventRd dm (fun z w => (measurable_pi_apply w).comp ((measurable_pi_apply z).comp hdm)) S

/-- the drift test function -/
def driftTest (g : Rd d → ℝ) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hc : HasCompactSupport g) : TestRd d :=
  ⟨g, hg, hc, subset_univ _⟩

theorem coe_testContRd_driftTest (g : Rd d → ℝ) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (hc : HasCompactSupport g) : ⇑(testContRd (driftTest g hg hc)) = g := rfl

/-- on `U_R`, `Q log σ_{ψ_u} = −Q log σ_ϕ ∘ ψ` for the left inverse `invFunOn ϕ_u W_u` -/
theorem log_bendPsiScale_eq (hd : 0 < d) {u : Rd d} (hu : ⟪u, e₁ d⟫ = 0) (hu1 : ‖u‖ ≤ 1 / 1000)
    {R : ℝ} (hKR : 200 * R ≤ 1 / 4) (Q : ℝ) {y : Rd d} (hy : y ∈ slabU d 200 R) :
    Q * Real.log (bendPsiScale u y) =
      -Q * Real.log (bendScale u (invFunOn (bendPhi u) (bendReg u) y)) := by
  have hy3 : ‖y‖ ≤ 3 := by linarith [norm_le_of_mem_slabU hd hy]
  have hpos : 0 < Mob.bendDen (-bendA u) ((bendRot u).symm y) :=
    lt_of_lt_of_le (by norm_num) (bendDen_neg_bendA_pos hd hu hu1 hy3)
  have hψ : ∀ x ∈ bendReg u, bendPsi u (bendPhi u x) = x := fun x hx => bendPsi_bendPhi u (ne_of_gt hx)
  have hψ₀ : ∀ x ∈ bendReg u, invFunOn (bendPhi u) (bendReg u) (bendPhi u x) = x :=
    fun x hx => (isMobNbhd_bendDom hd hu hu1 200 R).injOn.leftInvOn_invFunOn hx
  obtain ⟨hyV, hyφ, -⟩ := bendPsi_mem_bendDom hd hu hu1 hKR hy
  have hyW : y ∈ bendPhi u '' bendReg u :=
    ⟨bendPsi u y, (closure_bendDom_subset hd hu hu1 200 R) (subset_closure hyV), hyφ⟩
  rw [Mob.leftInv_eq_leftInv hψ₀ hψ hyW, bendScale, bendDen_bendPsi u hpos.ne', inv_inv, bendPsiScale,
    Real.log_inv]
  ring

/-! ## 3. One bend: `P[η ⊂ T_r] ≤ E[1_{E_u} L_u]` -/

/-- **G §9 Step 4 for one bend `ϕ_u`** (p. 29, "`A(h) ⟹ B_k(h̃_k + g_{b_k,R})`, `p ≤ P[B_k(h + f_{b_k,R})] = E[1_{B_k(h)} L_{b_k}]`",
with the window events of flaw F9.1). Let `D` be strong at a subcritical `ξ` and satisfy the conformal identity (1.3)
`MobCovRd`, `h` a normalized LGF, `η` an a.s. geodesic `0 → e₁`, `0 < r ≤ R ≤ 1/1000`, `u ⊥ e₁` with `|u| ≤ R`, `G` a
test function equal to `Q log σ_{ψ_u}` on `U_R` and in the Cameron–Martin space, and `dm` a `σ₀(U_R)` functional (C7).
Then `P[η ⊂ T_r] ≤ E[1_{E_u} L_G]` with `E_u = {Win(dm(h|_{U_R}), (U_R ∩ H) ∖ B̄((1/2, u), 2r))}`. -/
theorem measure_tube_le_lintegral_win (hd : 2 ≤ d) {ξ : ℝ} (hξ : ξ ∈ subcritSet d)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (distExp d ξ) D)
    (hMC : MobCovRd d ξ (distExp d ξ) D)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsNormalizedLGF h P) {η : Ω → C(unitInterval, Rd d)}
    (hη : ∀ᵐ ω ∂P, IsConstSpeedGeod (D (h ω)) 0 (e₁ d) (η ω))
    {R r : ℝ} (hR0 : 0 < R) (hR : R ≤ 1 / 1000) (hr : 0 < r) (hrR : r ≤ R) {u : Rd d}
    (hu : ⟪u, e₁ d⟫ = 0) (huR : ‖u‖ ≤ R)
    (G : TestRd d) (hG : ∀ x ∈ slabU d 200 R, G x = distExp d ξ * Real.log (bendPsiScale u x))
    (hGcm : testContRd G ∈ cmSpace d)
    {dm : (TestRd0On (slabU d 200 R) → ℝ) → Rd d → Rd d → ℝ≥0∞}
    (hdm : IsSigma0MetricRd D (slabU d 200 R) dm) :
    P {ω | ∀ t, η ω t ∈ tubeRd d r} ≤
      ∫⁻ ω, {ω | winEventRd (dm (pair0OnRd (slabU d 200 R) (h ω))) (winSetRd d R r u)}.indicator 1 ω *
        ENNReal.ofReal (cmLik hh.1 (testContRd G) ω) ∂P := by
  set Q := distExp d ξ with hQdef
  set S := winSetRd d R r u with hSdef
  have hd0 : 0 < d := by omega
  have hu1 : ‖u‖ ≤ 1 / 1000 := huR.trans hR
  have hKR : (200 : ℝ) * R ≤ 1 / 4 := by linarith
  have hKR0 : (0 : ℝ) < 200 * R := by linarith
  have h0U : (0 : Rd d) ∈ (slabU d 200 R) := zero_mem_slabU hKR0
  have h1U : e₁ d ∈ (slabU d 200 R) := e₁_mem_slabU hd0 hKR0
  have hSU : S ⊆ (slabU d 200 R) := winSetRd_subset R r u
  have hϕ := isMobNbhd_bendDom hd0 hu hu1 200 R
  have himg : bendPhi u '' bendDom u 200 R = (slabU d 200 R) := bendPhi_image_bendDom hd0 hu hu1 hKR
  obtain ⟨P', hP', hfst, htr, hsndl, hsnd, hae⟩ := Mob.exists_extension_mobPull hϕ P hh.1
  -- recentring: `c p = h̄(ρ) − h(τρ)` for a test `ρ` of integral one supported in `U_R`
  have hUo : IsOpen (bendPhi u '' bendDom u 200 R) := himg ▸ isOpen_slabU d 200 R
  obtain ⟨ρ, hρU, hρ⟩ := Mob.exists_testRd_integral_eq_one hUo ⟨0, himg ▸ h0U⟩
  have hρW : tsupport (ρ : Rd d → ℝ) ⊆ bendPhi u '' bendReg u := hρU.trans hϕ.image_subset
  set c : Ω × DistRd d → ℝ := fun p => p.2 ρ - h p.1 (Mob.mobPullTest hϕ ρ hρW) with hcdef
  have hcm : Measurable c :=
    ((measurable_distOn_apply ρ).comp measurable_snd).sub
      ((measurable_distOn_apply _).comp (hh.1.measurable.comp measurable_fst))
  have hfstG : IsWholeSpaceLGF (fun p : Ω × DistRd d => h p.1) P' := by
    refine w3b_isWholeSpaceLGF_of_map_pairProc_eq hh.1 (hh.1.measurable.comp measurable_fst) ?_
    have e1 : pairProc (fun p : Ω × DistRd d => h p.1) = pairProc h ∘ Prod.fst := rfl
    rw [e1, ← Measure.map_map (measurable_pairProc hh.1.measurable) measurable_fst, hfst]
  -- the drift in the form of C4
  have hG₀ : ∀ y ∈ bendPhi u '' bendDom u 200 R,
      G y = -Q * Real.log (bendScale u (invFunOn (bendPhi u) (bendReg u) y)) := by
    intro y hy
    rw [himg] at hy
    rw [hG y hy, log_bendPsiScale_eq hd0 hu hu1 hKR Q hy]
  -- the coupling `(h ∘ fst, h̄, G − c)`
  set f : Ω × DistRd d → C(Rd d, ℝ) := fun p => testContRd G - ContinuousMap.const (Rd d) (c p) with hfdef
  have hfm : Measurable f := by
    have hcont : Continuous fun a : ℝ => testContRd G - ContinuousMap.const (Rd d) a :=
      continuous_const.sub ContinuousMap.continuous_const'
    exact hcont.measurable.comp hcm
  have hcoup : ∀ᵐ p ∂P', IsMobCoupling Q (bendPhi u) (bendScale u) (bendReg u) (bendDom u 200 R) (h p.1) p.2
      (f p) := by
    filter_upwards [hae] with p hp
    refine Mob.isMobCoupling_of_apply_eq hϕ Q hG₀ _ fun g hg => ?_
    set a : ℝ := ∫ y, g y with hadef
    set g₀ : TestRd d := g - a • ρ with hg₀def
    have hg₀0 : ∫ y, g₀ y = 0 := integral_sub_smul_eq_zero hρ g
    have hg₀U : tsupport (g₀ : Rd d → ℝ) ⊆ bendPhi u '' bendDom u 200 R :=
      (Mob.tsupport_sub_smul_subsetRd _ _ _).trans (union_subset hg hρU)
    have h₀ := hp g₀ hg₀U hg₀0
    have hsplit : Mob.mobPullTest hϕ g₀ (hg₀U.trans hϕ.image_subset) =
        Mob.mobPullTest hϕ g (hg.trans hϕ.image_subset) - a • Mob.mobPullTest hϕ ρ hρW :=
      Mob.mobPullTest_sub_smul hϕ a _ _ _
    have hτg : Mob.mobPullTest hϕ g (hg.trans hϕ.image_subset) =
        Mob.mobPullTest hϕ g₀ (hg₀U.trans hϕ.image_subset) + a • Mob.mobPullTest hϕ ρ hρW := by
      rw [hsplit, sub_add_cancel]
    rw [hτg, map_add, map_smul, ← h₀, hg₀def, map_sub, map_smul]
    simp only [hcdef, smul_eq_mul]
    ring
  -- the conformal identity (1.3) on the extension
  have hcov := hMC (bendPhi u) (bendScale u) (bendReg u) (bendDom u 200 R) hϕ P' (fun p => h p.1) (fun p => p.2) f
    hfstG hsnd hfm hcoup
  -- a.s. facts about `h` on `P`, transported to `P'`
  have hfwd : ∀ {q : Ω → Prop}, (∀ᵐ ω ∂P, q ω) → ∀ᵐ p ∂P', q p.1 := by
    intro q hq
    rw [← hfst] at hq
    exact ae_of_ae_map measurable_fst.aemeasurable hq
  have hgood : ∀ᵐ ω ∂P, (∀ z w : Rd d, ∃ η', IsConstSpeedGeod (D (h ω)) z w η') ∧
      IsConstSpeedGeod (D (h ω)) 0 (e₁ d) (η ω) ∧
      ∀ η', IsConstSpeedGeod (D (h ω)) 0 (e₁ d) η' → η' = η ω := by
    filter_upwards [hD.length P h hh.1.isLGFPlusCont, ConformalDimension.strong_proper hd hξ.1 hξ.2 hD P h hh.1,
      ae_existsUnique_constSpeedGeod hd hξ hD P hh, hη] with ω hlen hprop huniq hηω
    exact ⟨fun z w => sec8_exists_constSpeedGeod (D (h ω)) hlen z w, hηω,
      fun η' hη' => huniq.unique hη' hηω⟩
  -- the `σ₀` functional for the coupled field `h̄ − c + G`
  have hσ := hdm.2 P' (fun p => addConst p.2 (-c p)) G (hsnd.addConst hcm.neg)
  -- the pairings of `h̄ + G` on `U_R` are read off `h`
  have hsub : ∀ φ : TestRd0On (slabU d 200 R), tsupport (φ.1.1 : Rd d → ℝ) ⊆ bendPhi u '' bendReg u := fun φ =>
    (show tsupport (φ.1.1 : Rd d → ℝ) ⊆ bendPhi u '' bendDom u 200 R by rw [himg]; exact φ.2).trans
      hϕ.image_subset
  set X : Ω → TestRd0On (slabU d 200 R) → ℝ := fun ω φ =>
    h ω (Mob.mobPullTest hϕ φ.1.1 (hsub φ)) + ∫ y, φ.1.1 y * testContRd G y with hXdef
  have hXm : Measurable X := measurable_pi_iff.2 fun φ =>
    ((measurable_distOn_apply _).comp hh.1.measurable).add_const _
  have hpairX : ∀ᵐ p ∂P', pair0OnRd (slabU d 200 R) (addFun p.2 (testContRd G)) = X p.1 := by
    filter_upwards [hae] with p hp
    funext φ
    have hφU : tsupport (φ.1.1 : Rd d → ℝ) ⊆ bendPhi u '' bendDom u 200 R := by rw [himg]; exact φ.2
    simp only [pair0OnRd, addFun_apply, hXdef]
    rw [hp φ.1.1 hφU φ.1.2]
  set E' : Set Ω := {ω | winEventRd (dm (X ω)) S} with hE'def
  have hE' : MeasurableSet E' := hXm (measurableSet_winEventRd_dm hdm.1 S)
  -- Step 4: on `{η ⊂ T_r}` the window event holds
  have hstep : ∀ᵐ p ∂P', (∀ t, η p.1 t ∈ tubeRd d r) → p.1 ∈ E' := by
    filter_upwards [hfwd hgood, hcov, hσ, hpairX] with p ⟨hgeo, hηp, hun⟩ hcovp ⟨c', hc'0, hc'top, hc'⟩ hpx hA
    have hwin := winEventRd_of_mobMetric hd0 (D (h p.1)) hgeo hηp hun hR0 hR hu huR hr hrR hA D p.2 (f p) hcovp
    show winEventRd (dm (X p.1)) S
    rw [← hpx, ← pair0OnRd_addFun_addConst (slabU d 200 R) p.2 (-c p), ← winEventRd_smul_iff _ _ hc'0.ne' hc'top.ne,
      ← winEventRd_congr_on h0U h1U hSU hc', addFun_addConst_neg]
    exact hwin
  have hAE : P {ω | ∀ t, η ω t ∈ tubeRd d r} ≤ P E' :=
    measure_mono_ae (htr (fun ω => (∀ t, η ω t ∈ tubeRd d r) → ω ∈ E') hstep)
  -- the law of `h̄`, then Cameron–Martin
  set B : Set (DistRd d) := {x | winEventRd (dm (pair0OnRd (slabU d 200 R) (addFun x (testContRd G)))) S} with hBdef
  have hB : MeasurableSet B := measurable_pair0OnRd_addFun (slabU d 200 R) _ (measurableSet_winEventRd_dm hdm.1 S)
  have e1 : P E' = P' (Prod.snd ⁻¹' B) := by
    rw [← hfst, Measure.map_apply measurable_fst hE']
    refine measure_congr ?_
    filter_upwards [hpairX] with p hp
    change (winEventRd (dm (X p.1)) S) = (winEventRd (dm (pair0OnRd (slabU d 200 R) (addFun p.2 (testContRd G)))) S)
    rw [hp]
  have e2 : P' (Prod.snd ⁻¹' B) = P (h ⁻¹' B) := by
    rw [← Measure.map_apply measurable_snd hB, hsndl, Measure.map_apply hh.1.measurable hB]
  set Bv : Set (TestRd0 d → ℝ) := {v | winEventRd (dm (fun φ : TestRd0On (slabU d 200 R) => v φ.1)) S} with hBvdef
  have hres : Measurable fun (v : TestRd0 d → ℝ) (φ : TestRd0On (slabU d 200 R)) => v φ.1 :=
    measurable_pi_iff.2 fun φ => measurable_pi_apply φ.1
  have hBv : MeasurableSet Bv := hres (measurableSet_winEventRd_dm hdm.1 S)
  have hΦ : Measurable (Bv.indicator (1 : (TestRd0 d → ℝ) → ℝ≥0∞)) := measurable_one.indicator hBv
  have e3 : P (h ⁻¹' B) = ∫⁻ ω, Bv.indicator 1 (pair0Rd (addFun (h ω) (testContRd G))) ∂P := by
    rw [← lintegral_indicator_one (hh.1.measurable hB)]
    rfl
  have hCM := lgf_cameronMartin_cmLik hh.1 hGcm _ hΦ
  calc P {ω | ∀ t, η ω t ∈ tubeRd d r} ≤ P E' := hAE
    _ = ∫⁻ ω, Bv.indicator 1 (pair0Rd (h ω)) * ENNReal.ofReal (cmLik hh.1 (testContRd G) ω) ∂P := by
      rw [e1, e2, e3, hCM]
    _ = _ := rfl

/-! ## 4. Disjointness of the window events -/

/-- **Disjointness** (G p. 29, "the events `B_k` are pairwise disjoint", in the deterministic form of flaw F9.1): almost
surely, for all `u, u'` with `|u − u'| > 4r`, the window events of the `σ₀(U_R)` functional for the windows around
`(1/2, u)` and `(1/2, u')` do not both hold (`dm` is a.s. a positive multiple of `D_h(·,·;U_R)`; `not_winEventRd_and`). -/
theorem ae_win_disjoint (hd : 2 ≤ d) {ξ Q : ℝ} {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ Q D)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsWholeSpaceLGF h P) {R r : ℝ} (hR0 : 0 < R)
    {dm : (TestRd0On (slabU d 200 R) → ℝ) → Rd d → Rd d → ℝ≥0∞}
    (hdm : IsSigma0MetricRd D (slabU d 200 R) dm) :
    ∀ᵐ ω ∂P, ∀ u u' : Rd d, 4 * r < ‖u - u'‖ →
      ¬ (winEventRd (dm (pair0OnRd (slabU d 200 R) (h ω))) (winSetRd d R r u) ∧
        winEventRd (dm (pair0OnRd (slabU d 200 R) (h ω))) (winSetRd d R r u')) := by
  have hd0 : 0 < d := by omega
  have hKR0 : (0 : ℝ) < 200 * R := by linarith
  have h0U : (0 : Rd d) ∈ slabU d 200 R := zero_mem_slabU hKR0
  have h1U : e₁ d ∈ slabU d 200 R := e₁_mem_slabU hd0 hKR0
  have e0 : testContRd (0 : TestRd d) = 0 := ContinuousMap.ext fun _ => rfl
  filter_upwards [hdm.2 P h 0 hh, hD.length P h hh.isLGFPlusCont] with ω ⟨c, hc0, hct, hc⟩ hlen
  rw [e0, addFun_zero] at hc
  have hiff : ∀ v : Rd d, winEventRd (dm (pair0OnRd (slabU d 200 R) (h ω))) (winSetRd d R r v) ↔
      winEventRd ((D (h ω)).internal (slabU d 200 R)) (winSetRd d R r v) := fun v => by
    rw [← winEventRd_smul_iff _ _ hc0.ne' hct.ne]
    exact winEventRd_congr_on h0U h1U (winSetRd_subset R r v) fun z hz w hw => (hc z hz w hw).symm
  intro u u' huu ⟨h1, h2⟩
  rw [hiff] at h1 h2
  have hcc : 2 * (2 * r) < ‖((1 / 2 : ℝ) • e₁ d + u) - ((1 / 2 : ℝ) • e₁ d + u')‖ := by
    rw [add_sub_add_left_eq_sub]; linarith
  exact not_winEventRd_and hd0 (D (h ω)) hlen hKR0 hcc ⟨h1, h2⟩

/-! ## 5. Finite sums and the transverse lattice -/

theorem sum_lintegral_le_lintegral_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {ι : Type*}
    (s : Finset ι) (f : ι → Ω → ℝ≥0∞) :
    ∑ k ∈ s, ∫⁻ ω, f k ω ∂μ ≤ ∫⁻ ω, ∑ k ∈ s, f k ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hks ih =>
    rw [Finset.sum_insert hks]
    calc (∫⁻ ω, f k ω ∂μ) + ∑ j ∈ s, ∫⁻ ω, f j ω ∂μ ≤ ∫⁻ ω, f k ω ∂μ + ∫⁻ ω, ∑ j ∈ s, f j ω ∂μ :=
          add_le_add le_rfl ih
      _ ≤ ∫⁻ ω, (f k ω + ∑ j ∈ s, f j ω) ∂μ := le_lintegral_add _ _
      _ = ∫⁻ ω, ∑ j ∈ insert k s, f j ω ∂μ := by simp_rw [Finset.sum_insert hks]

/-- if at most one event holds, the sum of `1_{E_i} L_i` is at most `max L_i` -/
theorem sum_indicator_mul_le_iSup {ι : Type*} [Fintype ι] {Ω : Type*} (Es : ι → Set Ω) (L : ι → ℝ≥0∞) (ω : Ω)
    (hdis : ∀ i j, i ≠ j → ¬ (ω ∈ Es i ∧ ω ∈ Es j)) :
    ∑ i, (Es i).indicator 1 ω * L i ≤ ⨆ i, L i := by
  classical
  by_cases hex : ∃ j, ω ∈ Es j
  · obtain ⟨j, hj⟩ := hex
    rw [Finset.sum_eq_single j (fun i _ hij => by
        rw [indicator_of_notMem (fun hi => hdis i j hij ⟨hi, hj⟩), zero_mul])
      (fun h => absurd (Finset.mem_univ j) h)]
    rw [indicator_of_mem hj, Pi.one_apply, one_mul]
    exact le_iSup L j
  · simp only [not_exists] at hex
    simp [indicator_of_notMem (hex _)]

/-- the lattice point `a (k₁, …, k_m)` of `ℝ^m` -/
def latPt (m n : ℕ) (a : ℝ) (k : Fin m → Fin n) : Rd m := a • WithLp.toLp 2 (fun i => ((k i : ℕ) : ℝ))

theorem latPt_apply (m n : ℕ) (a : ℝ) (k : Fin m → Fin n) (i : Fin m) :
    latPt m n a k i = a * ((k i : ℕ) : ℝ) := rfl

theorem norm_latPt_le {m n : ℕ} {a : ℝ} (ha : 0 ≤ a) (k : Fin m → Fin n) :
    ‖latPt m n a k‖ ≤ a * n * m := by
  rw [EuclideanSpace.norm_eq]
  have hb : 0 ≤ a * n * m := by positivity
  rw [Real.sqrt_le_left hb]
  have hm : (m : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero m
  calc ∑ i, ‖latPt m n a k i‖ ^ 2 ≤ ∑ _i : Fin m, (a * n) ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [latPt_apply, Real.norm_eq_abs, sq_abs]
        have hk : ((k i : ℕ) : ℝ) ≤ n := by exact_mod_cast (k i).isLt.le
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hk ha) 2
    _ = (a * n) ^ 2 * m := by simp [mul_comm]
    _ ≤ (a * n) ^ 2 * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = (a * n * m) ^ 2 := by ring

theorem le_norm_latPt_sub {m n : ℕ} {a : ℝ} (ha : 0 ≤ a) {k k' : Fin m → Fin n} (hk : k ≠ k') :
    a ≤ ‖latPt m n a k - latPt m n a k'‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
  refine le_trans ?_ (PiLp.norm_apply_le _ i)
  have hne : ((k i : ℕ)) ≠ (k' i : ℕ) := fun h => hi (Fin.ext h)
  have h1 : (1 : ℝ) ≤ |((k i : ℕ) : ℝ) - ((k' i : ℕ) : ℝ)| := by
    rcases lt_or_gt_of_ne hne with h | h
    · have : ((k i : ℕ) : ℝ) + 1 ≤ ((k' i : ℕ) : ℝ) := by exact_mod_cast h
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · have : ((k' i : ℕ) : ℝ) + 1 ≤ ((k i : ℕ) : ℝ) := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
  have e : (latPt m n a k - latPt m n a k') i = a * (((k i : ℕ) : ℝ) - ((k' i : ℕ) : ℝ)) := by
    rw [PiLp.sub_apply, latPt_apply, latPt_apply]; ring
  rw [e, Real.norm_eq_abs, abs_mul, abs_of_nonneg ha]
  exact le_mul_of_one_le_right ha h1

/-- the closed transverse unit ball, the index set of the bends `b = u/R` -/
def transvBall (d : ℕ) : Set (Rd d) := {b | ‖b‖ ≤ 1 ∧ ⟪b, e₁ d⟫ = 0}

theorem transvBall_subset (d : ℕ) : transvBall d ⊆ Metric.closedBall 0 1 := fun b hb => by
  simpa using hb.1

/-! ## 6. Proposition 9.1 -/

/-- **G2-P9k. The small-ball bound (9.1)** (G, Proposition 9.1, p. 27): for every `d ≥ 2` there is `C` such that for
every subcritical `ξ` with `Q = distExp d ξ ≥ 1`, every strong assignment `D` at `(ξ, Q)` satisfying the conformal
identity (1.3) `MobCovRd d ξ Q D`, every normalized LGF `h` on any probability space, every a.s. `D_h`-geodesic `η` from
`0` to `e₁` and every `r > 0`, `P[M ≤ r] ≤ C (Q^{2/3} r)^{d−1}`, `M = maxDev d η`.
Conditional on the named input `BendDriftFamilyInput d` (G (9.4), packet G2-P9f). -/
theorem smallBall_of_mobCov (hd : 2 ≤ d) (hdrift : BendDriftFamilyInput d) :
    ∃ C : ℝ, ∀ ξ ∈ subcritSet d, 1 ≤ distExp d ξ → ∀ D : DistRd d → ContMetric d,
      IsStrongExpMetric d ξ (distExp d ξ) D → MobCovRd d ξ (distExp d ξ) D →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsNormalizedLGF h P →
      ∀ η : Ω → C(unitInterval, Rd d), (∀ᵐ ω ∂P, IsConstSpeedGeod (D (h ω)) 0 (e₁ d) (η ω)) →
      ∀ r : ℝ, 0 < r →
        P {ω | STG.maxDev d (η ω) ≤ r} ≤
          ENNReal.ofReal (C * (distExp d ξ ^ (2 / 3 : ℝ) * r) ^ ((d : ℝ) - 1)) := by
  obtain ⟨g, Cg, hCg, hgcd, hgcs, hglog, hgcm⟩ := hdrift
  have hd0 : 0 < d := by omega
  set m : ℕ := d - 1 with hmdef
  have hm1 : 1 ≤ m := by omega
  set CL : ℝ := Real.exp (chainConst d Cg) with hCLdef
  set A : ℝ := 10000 * m with hAdef
  have hA0 : 0 < A := by positivity
  refine ⟨max CL 1 * A ^ m, ?_⟩
  intro ξ hξ hQ1 D hD hMC Ω _ P _ h hh η hη r hr
  set Q := distExp d ξ with hQdef
  have hQ0 : 0 < Q := by linarith
  set x : ℝ := Q ^ (2 / 3 : ℝ) * r with hxdef
  have hx0 : 0 < x := by positivity
  have hexp : ((d : ℝ) - 1) = (m : ℝ) := by rw [hmdef, Nat.cast_sub (by omega), Nat.cast_one]
  rw [hexp, Real.rpow_natCast]
  have hset : {ω | STG.maxDev d (η ω) ≤ r} = {ω | ∀ t, η ω t ∈ tubeRd d r} := by
    ext ω; exact iSup_infDist_le_iff (η ω) r
  rw [hset]
  have hCpos : 0 ≤ max CL 1 := le_trans zero_le_one (le_max_right _ _)
  by_cases hbig : 1 ≤ A * x
  · -- the trivial range `r ≳ R`
    calc P {ω | ∀ t, η ω t ∈ tubeRd d r} ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          calc (1 : ℝ) ≤ (A * x) ^ m := one_le_pow₀ hbig
            _ ≤ max CL 1 * (A * x) ^ m := le_mul_of_one_le_left (by positivity) (le_max_right _ _)
            _ = max CL 1 * A ^ m * x ^ m := by rw [mul_pow]; ring)
  push Not at hbig
  -- the bend scale `R = Q^{−2/3}/1000` and the lattice spacing `5r`
  have hQp : 1 ≤ Q ^ (2 / 3 : ℝ) := Real.one_le_rpow hQ1 (by norm_num)
  set R : ℝ := (1 / 1000) / Q ^ (2 / 3 : ℝ) with hRdef
  have hR0 : 0 < R := by positivity
  have hR : R ≤ 1 / 1000 := div_le_self (by norm_num) hQp
  set a : ℝ := 5 * r with hadef
  have ha0 : 0 < a := by positivity
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hRam : R / (a * m) = 2 / (A * x) := by
    rw [hRdef, hadef, hAdef, hxdef]; field_simp; ring
  have ht2 : 2 < R / (a * m) := by
    rw [hRam, lt_div_iff₀ (by positivity)]; linarith
  set n : ℕ := ⌊R / (a * m)⌋₊ with hndef
  have hnlow : R / (a * m) / 2 ≤ n := by
    have := Nat.sub_one_lt_floor (R / (a * m))
    linarith
  have hn1 : 1 ≤ (n : ℝ) := by linarith
  have hnA : 1 ≤ A * x * n := by
    have e2 : 2 / (A * x) / 2 = 1 / (A * x) := by ring
    have h1 : 1 / (A * x) ≤ n := by rw [hRam, e2] at hnlow; exact hnlow
    rw [div_le_iff₀ (by positivity)] at h1; linarith
  have hnR : (n : ℝ) * (a * m) ≤ R := by
    have ham : (0 : ℝ) < a * m := by positivity
    have := Nat.floor_le (div_pos hR0 ham).le
    rw [← hndef, le_div_iff₀ ham] at this
    exact this
  have hrR : r ≤ R := by
    have ham : (0 : ℝ) < a * m := by positivity
    have : 2 * (a * m) < R := by rw [lt_div_iff₀ ham] at ht2; linarith
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have : a ≤ a * m := le_mul_of_one_le_right ha0.le hm'
    linarith
  -- the transverse lattice `u_k = embedT (5r k)`, `k ∈ {0, …, n−1}^{d−1}`
  set y : (Fin m → Fin n) → Rd m := fun k => latPt m n a k with hydef
  set u : (Fin m → Fin n) → Rd d := fun k => HigherDimLFPP.Lower.embedT (y k) with hudef
  set b : (Fin m → Fin n) → Rd d := fun k => R⁻¹ • u k with hbdef
  have hu_orth : ∀ k, ⟪u k, e₁ d⟫ = 0 := fun k => by
    rw [real_inner_comm]; exact HigherDimLFPP.Lower.horiz_embedT hd0 (y k)
  have hu_norm : ∀ k, ‖u k‖ ≤ R := fun k => by
    rw [hudef]; simp only
    rw [HigherDimLFPP.Lower.norm_embedT]
    refine (norm_latPt_le ha0.le k).trans ?_
    calc a * n * m = n * (a * m) := by ring
      _ ≤ R := hnR
  have hu_sep : ∀ k k', k ≠ k' → 4 * r < ‖u k - u k'‖ := fun k k' hkk => by
    rw [hudef]; simp only
    rw [← HigherDimLFPP.Lower.embedT_sub, HigherDimLFPP.Lower.norm_embedT]
    have := le_norm_latPt_sub ha0.le hkk
    linarith
  have hRu : ∀ k, R • b k = u k := fun k => by
    rw [hbdef]; simp only; rw [smul_smul, mul_inv_cancel₀ hR0.ne', one_smul]
  have hb_mem : ∀ k, b k ∈ transvBall d := fun k => by
    refine ⟨?_, ?_⟩
    · rw [hbdef]; simp only
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR0, inv_mul_le_iff₀ hR0, mul_one]
      exact hu_norm k
    · rw [hbdef]; simp only; rw [inner_smul_left, hu_orth k]; simp
  -- the drift family at this scale
  set gC : Rd d → C(Rd d, ℝ) := fun b' => testContRd (driftTest (g Q R b') (hgcd Q R b') (hgcs Q R hR0 b'))
    with hgCdef
  have hK : Cg * Q * R ^ (3 / 2 : ℝ) ≤ Cg := by
    have hQR : Q * R ^ (3 / 2 : ℝ) ≤ 1 := by
      have e : R ^ (3 / 2 : ℝ) = (1 / 1000 : ℝ) ^ (3 / 2 : ℝ) / Q := by
        rw [hRdef, Real.div_rpow (by norm_num) (by positivity), ← Real.rpow_mul hQ0.le]
        norm_num
      rw [e, mul_div_cancel₀ _ hQ0.ne']
      exact Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    calc Cg * Q * R ^ (3 / 2 : ℝ) = Cg * (Q * R ^ (3 / 2 : ℝ)) := by ring
      _ ≤ Cg * 1 := mul_le_mul_of_nonneg_left hQR hCg.le
      _ = Cg := mul_one _
  have hLip : IsCMLipFamily gC (transvBall d) Cg := by
    refine IsCMLipFamily.mono (K := Cg * Q * R ^ (3 / 2 : ℝ)) (fun b₁ hb₁ b₂ hb₂ => ?_) hK
    exact hgcm Q R hQ0.le hR0 hR b₁ b₂ hb₁.2 hb₂.2 hb₁.1 hb₂.1
  -- the per-bend bound
  obtain ⟨dm, hdm⟩ := Mob.exists_isSigma0MetricRd (by omega : 1 ≤ d) hD (isOpen_slabU d 200 R)
  set Es : (Fin m → Fin n) → Set Ω :=
    fun k => {ω | winEventRd (dm (pair0OnRd (slabU d 200 R) (h ω))) (winSetRd d R r (u k))} with hEsdef
  set L : (Fin m → Fin n) → Ω → ℝ≥0∞ := fun k ω => ENNReal.ofReal (cmLik hh.1 (gC (b k)) ω) with hLdef
  have hk : ∀ k, P {ω | ∀ t, η ω t ∈ tubeRd d r} ≤ ∫⁻ ω, (Es k).indicator 1 ω * L k ω ∂P := fun k => by
    have hG : ∀ z ∈ slabU d 200 R, (driftTest (g Q R (b k)) (hgcd Q R (b k)) (hgcs Q R hR0 (b k))) z =
        Q * Real.log (bendPsiScale (u k) z) := fun z hz => by
      rw [← hRu k]
      exact hglog Q R hR0 hR (b k) (hb_mem k).2 (hb_mem k).1 z hz
    have hGcm : gC (b k) ∈ cmSpace d :=
      mem_cmSpace_of_isCMBounded (hLip (b k) (hb_mem k) (b k) (hb_mem k)).1
    exact measure_tube_le_lintegral_win hd hξ hD hMC hh hη hR0 hR hr hrR (hu_orth k) (hu_norm k) _ hG hGcm hdm
  -- disjointness and the maximum of the likelihoods
  have hdis := ae_win_disjoint (r := r) hd hD hh.1 hR0 hdm
  have hpt : ∀ᵐ ω ∂P, ∑ k, (Es k).indicator 1 ω * L k ω ≤ ⨆ k, L k ω := by
    filter_upwards [hdis] with ω hω
    exact sum_indicator_mul_le_iSup Es (fun k => L k ω) ω fun i j hij => hω (u i) (u j) (hu_sep i j hij)
  have hmax : ∫⁻ ω, ⨆ k, L k ω ∂P ≤ ENNReal.ofReal CL := by
    classical
    set T : Finset (Rd d) := Finset.univ.image b
    have hT : ∀ z ∈ T, z ∈ transvBall d := by
      intro z hz
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
      exact hb_mem k
    refine le_trans (lintegral_mono fun ω => ?_) (lintegral_iSup_cmLik_le hh.1 (transvBall_subset d) hLip T hT)
    exact iSup_le fun k => le_iSup_of_le (⟨b k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩ : T) le_rfl
  have hsum : ((n ^ m : ℕ) : ℝ≥0∞) * P {ω | ∀ t, η ω t ∈ tubeRd d r} ≤ ENNReal.ofReal CL := by
    have hcard : Fintype.card (Fin m → Fin n) = n ^ m := by simp
    calc ((n ^ m : ℕ) : ℝ≥0∞) * P {ω | ∀ t, η ω t ∈ tubeRd d r}
        = ∑ _k : Fin m → Fin n, P {ω | ∀ t, η ω t ∈ tubeRd d r} := by
          rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      _ ≤ ∑ k, ∫⁻ ω, (Es k).indicator 1 ω * L k ω ∂P := Finset.sum_le_sum fun k _ => hk k
      _ ≤ ∫⁻ ω, ∑ k, (Es k).indicator 1 ω * L k ω ∂P := sum_lintegral_le_lintegral_sum P _ _
      _ ≤ ∫⁻ ω, ⨆ k, L k ω ∂P := lintegral_mono_ae hpt
      _ ≤ ENNReal.ofReal CL := hmax
  -- arithmetic: `CL ≤ n^m · max(CL, 1) (A x)^m`
  have hnm0 : ((n ^ m : ℕ) : ℝ≥0∞) ≠ 0 := by
    have : 1 ≤ n := by exact_mod_cast hn1
    exact_mod_cast (pow_pos (by omega) m).ne'
  have hnmt : ((n ^ m : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hreal : CL ≤ ((n ^ m : ℕ) : ℝ) * (max CL 1 * A ^ m * x ^ m) := by
    have h1 : 1 ≤ (A * x * n) ^ m := one_le_pow₀ hnA
    calc CL ≤ max CL 1 := le_max_left _ _
      _ ≤ max CL 1 * (A * x * n) ^ m := le_mul_of_one_le_right hCpos h1
      _ = ((n ^ m : ℕ) : ℝ) * (max CL 1 * A ^ m * x ^ m) := by push_cast; ring
  rw [← ENNReal.mul_le_mul_iff_right hnm0 hnmt]
  refine hsum.trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

/-! ## 7. Discharge of the named input by G2-P9f (landed) -/

/-- **`BendDriftFamilyInput d` holds** (G2-P9f, `G/Lower/Drift.lean`): the bend drift `bendDrift` is smooth, compactly
supported, equals `Q log σ_{ψ_{Rb}}` on `U_R`, and satisfies (9.4). -/
theorem bendDriftFamilyInput_holds (hd : 1 ≤ d) : BendDriftFamilyInput d := by
  obtain ⟨C, hC, hcm⟩ := bendDrift_isCMBounded hd
  exact ⟨bendDrift, C, hC, contDiff_bendDrift, fun Q R hR b => hasCompactSupport_bendDrift hd hR b,
    fun Q R hR0 hR b hb hb1 x hx => bendDrift_eq_log hd hR0 hR hb hb1 hx, hcm⟩

/-- **G2-P9k, unconditional on G2-P9f** (G (9.1)): `smallBall_of_mobCov` with `BendDriftFamilyInput d` discharged. The
conformal identity `MobCovRd` remains a hypothesis by design (C15 for `d ≥ 3`, C17 for `d = 2`). -/
theorem smallBall_of_mobCov' (hd : 2 ≤ d) :
    ∃ C : ℝ, ∀ ξ ∈ subcritSet d, 1 ≤ distExp d ξ → ∀ D : DistRd d → ContMetric d,
      IsStrongExpMetric d ξ (distExp d ξ) D → MobCovRd d ξ (distExp d ξ) D →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsNormalizedLGF h P →
      ∀ η : Ω → C(unitInterval, Rd d), (∀ᵐ ω ∂P, IsConstSpeedGeod (D (h ω)) 0 (e₁ d) (η ω)) →
      ∀ r : ℝ, 0 < r →
        P {ω | STG.maxDev d (η ω) ≤ r} ≤
          ENNReal.ofReal (C * (distExp d ξ ^ (2 / 3 : ℝ) * r) ^ ((d : ℝ) - 1)) :=
  smallBall_of_mobCov hd (bendDriftFamilyInput_holds (by omega))

end SmallParameterAllDim.G
