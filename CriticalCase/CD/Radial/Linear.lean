import CriticalCase.CD.Radial.PathMeasure
import CriticalCase.Prob.LaplaceFwdY
import MinkowskiContent.Killed.Semigroup

/-!
# R3c: `N(M < L) = κ L` and the `J`-marginal of `N` (CD-R R3.3–R3.5; CD (7.2))

Packet R3c of `planning/PACKETS-CD.md` (blueprint `blueprint/CD-R.md` §R3, Lemmas R3.3, R3.4). Owned file
`CriticalCase/CD/Radial/Linear.lean`. Closes `cd.lem.7.1#J-marginal`.

Notation: `N = J · critPastLaw ξ` on past paths (the paper's factor `ξ/2` is dropped in the headline),
`J(X) = ∫_0^∞ e^{ξX}`
(`critJ`), `{M < L} = {X | ∃ m < L, ∀ s, X s ≤ m}` (`supLt`), `G(L) = N(M < L)` (`critG`).

Route (CD-R R3.3–R3.4, with the gambler's-ruin step replaced by an analytic argument on the killed heat kernel).
1. **Regeneration** (CD-R R3.2) from the R3b headline, in joint form:
   `N(K(X|_T, X_{T+·} − X_T)) = N(E_W[K(B|_T, ·)])` (`lintegral_critN_regen`, R3b's joint-form argument re-run under
   the hypothesis `hR3b`).
2. Since `{M < L} = {max_{[0,T]} X < L} ∩ {M(X_{T+·} − X_T) < L − X_T}`, regeneration and the killed reflection density
   K1 (MinkowskiContent `Killed.setLIntegral_survSet_eq`) give, for `L, T > 0`,
   `G(L) = ∫_0^∞ G(z) p⁺_T(L, z) dz` (`critG_eq_killed`).
3. **Finiteness** (CD-R R3.3 (a)): `J(critPast q B) = 1/q` and, if `max_{[0,T]} B ≥ m := L + (2/ξ) log 2` with
   `T = e^{−ξ m}/q`, then `X` reaches `L` at the first passage of `B` at `m`; reflection gives
   `P(M < L | q) ≤ C √q`, integrable against `q^{−1} Exp(2/ξ²)`.
4. **Linearity** (replaces the gambler's ruin of CD-R R3.4): a finite nondecreasing `G ≥ 0` with
   `G(L) = ∫ G p⁺_T(L, ·)` for all `L, T > 0` is linear. (a) `G(y)/y` is nondecreasing: `p⁺_T(y,z)/y ≤
   e^{(y'^2 − y^2)/2T} p⁺_T(y',z)/y'` (convexity of `sinh` on `[0,∞)`), let `T → ∞`. (b) `G(y) ≥ (G(M)/M) y` for
   `M ≥ y`: `G(z) ≥ (G(M)/M) z` on `z ≥ M`, `∫_0^∞ z p⁺_T(y,z) dz = y` and `∫_0^M z p⁺_T(y, z) dz ≤ M²/√(2πT)`.
5. **Positivity** (CD-R R3.3 (b)): `R = e^{ξX} + (ξ²/2q)/(1 + qA)` is a nonnegative supermartingale (its Itô
   generator is `−2q e^{2ξB}(1+qA)^{−3} ≤ 0`; InteractingSLE's localized Itô formula as in R2a), so
   `P(sup e^{ξX} ≥ λ) ≤ (1 + ξ²/2q)/λ` and `P(M < L | q) > 0` for large `L`.

## Main results
* `CriticalCase.CD.Radial.exists_critN_sup_lt_eq_of` — the R3c headline, conditional on the R3b headline (plan rule
  D-6; distinct name).
* `CriticalCase.CD.Radial.Linear.critN_J_marginal` — node `cd.lem.7.1#J-marginal` (direct computation, `J = 1/q`,
  `q ∼ Exp(2/ξ²)`).
* `CriticalCase.CD.Radial.exists_critN_prefix_of` — CD-R R3.5 (prefix densities) with the headline's `κ`, for R3d.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace CriticalCase.CD.Radial

open ConformalDimension ConformalDimension.Radial HigherDimLQGMetric

namespace Linear

/-! ### Objects -/

/-- The weight `J(X) = ∫_0^∞ e^{ξ X_s} ds` of `N` (as in the R3c headline). -/
def critJ (ξ : ℝ) (X : C(ℝ≥0, ℝ)) : ℝ≥0∞ := ENNReal.ofReal (∫ s in Ioi (0 : ℝ), Real.exp (ξ * X s.toNNReal))

theorem measurable_critJ (ξ : ℝ) : Measurable (critJ ξ) := PathMeasure.measurable_critJ ξ

theorem critJ_ne_top (ξ : ℝ) (X : C(ℝ≥0, ℝ)) : critJ ξ X ≠ ⊤ := ENNReal.ofReal_ne_top

/-- The event `{M < L}` of the R3c headline. -/
def supLt (L : ℝ) : Set C(ℝ≥0, ℝ) := {X | ∃ m < L, ∀ s, X s ≤ m}

/-- `G(L) = N(M < L)`. -/
def critG (ξ L : ℝ) : ℝ≥0∞ := ∫⁻ X, critJ ξ X * (supLt L).indicator 1 X ∂(critPastLaw ξ)

theorem exists_lt_iff_rat {Y : C(ℝ≥0, ℝ)} {c : ℝ} :
    (∃ m < c, ∀ s, Y s ≤ m) ↔ ∃ r : ℚ, (r : ℝ) < c ∧ ∀ s, Y s ≤ r := by
  constructor
  · rintro ⟨m, hm, h⟩
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hm
    exact ⟨r, hr2, fun s => (h s).trans hr1.le⟩
  · rintro ⟨r, hr, h⟩
    exact ⟨r, hr, h⟩

theorem isClosed_forall_le (r : ℝ) : IsClosed {Y : C(ℝ≥0, ℝ) | ∀ s, Y s ≤ r} := by
  have e : {Y : C(ℝ≥0, ℝ) | ∀ s, Y s ≤ r} = ⋂ s, {Y | Y s ≤ r} := by ext; simp
  rw [e]
  exact isClosed_iInter fun s => isClosed_le (continuous_eval_const s) continuous_const

theorem measurableSet_supLt (L : ℝ) : MeasurableSet (supLt L) := by
  have e : supLt L = ⋃ r : ℚ, ⋃ (_ : (r : ℝ) < L), {Y : C(ℝ≥0, ℝ) | ∀ s, Y s ≤ r} := by
    ext Y
    simp only [supLt, mem_ofPred_eq, mem_iUnion, exists_prop]
    exact exists_lt_iff_rat
  rw [e]
  exact MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ => (isClosed_forall_le r).measurableSet

theorem measurableSet_supLt_shift (T : ℝ≥0) (L : ℝ) :
    MeasurableSet {p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) | p.2 ∈ supLt (L - p.1 T)} := by
  have e : {p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) | p.2 ∈ supLt (L - p.1 T)} =
      ⋃ r : ℚ, {x : C(ℝ≥0, ℝ) | (r : ℝ) < L - x T} ×ˢ {Y : C(ℝ≥0, ℝ) | ∀ s, Y s ≤ r} := by
    ext p
    simp only [supLt, mem_ofPred_eq, mem_iUnion, mem_prod]
    exact exists_lt_iff_rat
  rw [e]
  refine MeasurableSet.iUnion fun r => MeasurableSet.prod ?_ (isClosed_forall_le r).measurableSet
  exact measurableSet_lt measurable_const (measurable_const.sub (continuous_eval_const T).measurable)

theorem supLt_mono {L L' : ℝ} (h : L ≤ L') : supLt L ⊆ supLt L' := fun _ ⟨m, hm, hX⟩ =>
  ⟨m, lt_of_lt_of_le hm h, hX⟩

theorem critG_mono (ξ : ℝ) : Monotone (critG ξ) := fun L L' h =>
  lintegral_mono fun X => by
    gcongr
    exact supLt_mono h

theorem measurable_critG (ξ : ℝ) : Measurable (critG ξ) := (critG_mono ξ).measurable

/-! ### Regeneration (CD-R R3.2) from the R3b headline -/

section Regen

/-- **CD-R Lemma R3.2 (regeneration of `N`), joint form, from the R3b headline.** For measurable `K ≥ 0`,
`N(K(X|_T, X_{T+·} − X_T)) = ∫ N(dX) ∫ W(dB) K(B|_T, X)`. The proof is that of R3b's `lintegral_critN_regen_of`
(`CriticalCase/CD/Radial/PathMeasure.lean`), with the R3b headline `hR3b` in place of `lintegral_envFlow_critN_of hR2d`
(the R3b helpers `PathMeasure.revStop`, `jInt_glueEnv_zero`, … are reused). -/
theorem lintegral_critN_regen
    (hR3b : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ (s : ℝ) {f : envSpace d → ℝ≥0∞}, Measurable f →
        ∫⁻ ω, ENNReal.ofReal (jInt ξ ω 0) * f (envFlow s ω) ∂(critLaw d ξ μG) =
          ∫⁻ ω, ENNReal.ofReal (jInt ξ ω 0) * f ω ∂(critLaw d ξ μG))
    {ξ : ℝ} (hξ : 0 < ξ) (T : ℝ≥0) {K : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ X, critJ ξ X * K (stopAt T X, LBMHigherDim.DMS.realShift T X) ∂(critPastLaw ξ) =
      ∫⁻ X, critJ ξ X * ∫⁻ B, K (stopAt T B, X) ∂BouRabeeGwynne.realWienerLaw ∂(critPastLaw ξ) := by
  classical
  have := isProbabilityMeasure_critPastLaw hξ
  set Jf : C(ℝ≥0, ℝ) → ℝ≥0∞ := critJ ξ with hJf_def
  have hJf : Measurable Jf := measurable_critJ ξ
  set fO : envSpace 1 → ℝ≥0∞ := fun ω => K (PathMeasure.revStop T (fwdPath ω.1), pastHalf ω.1) with hfO_def
  have hfO : Measurable fO :=
    hK.comp (((PathMeasure.measurable_revStop T).comp (measurable_fwdPath.comp measurable_fst)).prodMk
      (measurable_pastHalf.comp measurable_fst))
  have hmain := hR3b hξ (PathMeasure.isDilationInvariant_dirac_zero 1) (-(T : ℝ)) hfO
  have hin : critLaw 1 ξ (Measure.dirac (0 : DistRd 1)) =
      ((BouRabeeGwynne.realWienerLaw.prod (critPastLaw ξ)).prod
        ((Measure.dirac (0 : DistRd 1)).prod circleLaw)).map glueEnv := rfl
  have hmJ : Measurable fun ω : envSpace 1 => ENNReal.ofReal (jInt ξ ω 0) :=
    ENNReal.measurable_ofReal.comp (measurable_jInt ξ 0)
  rw [hin, lintegral_map (f := fun ω : envSpace 1 => ENNReal.ofReal (jInt ξ ω 0) * fO (envFlow (-(T : ℝ)) ω))
    (hmJ.mul (hfO.comp (measurable_envFlow_const _))) measurable_glueEnv,
    lintegral_map (f := fun ω : envSpace 1 => ENNReal.ofReal (jInt ξ ω 0) * fO ω) (hmJ.mul hfO)
      measurable_glueEnv] at hmain
  have hae : ∀ᵐ p ∂((BouRabeeGwynne.realWienerLaw.prod (critPastLaw ξ)).prod
      ((Measure.dirac (0 : DistRd 1)).prod circleLaw)), p.1.2 0 = 0 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae (PathMeasure.ae_critPastLaw_zero hξ))
  have hsh : Measurable (LBMHigherDim.DMS.realShift T) :=
    LBMHigherDim.DMS.measurable_realShift_uncurry.comp (measurable_const.prodMk measurable_id)
  have hL : ∫⁻ p, ENNReal.ofReal (jInt ξ (glueEnv p) 0) * fO (envFlow (-(T : ℝ)) (glueEnv p))
      ∂((BouRabeeGwynne.realWienerLaw.prod (critPastLaw ξ)).prod ((Measure.dirac (0 : DistRd 1)).prod circleLaw)) =
      ∫⁻ X, Jf X * K (stopAt T X, LBMHigherDim.DMS.realShift T X) ∂(critPastLaw ξ) := by
    rw [← PathMeasure.lintegral_comp_snd_fst (μ₁ := BouRabeeGwynne.realWienerLaw)
      (ν := (Measure.dirac (0 : DistRd 1)).prod circleLaw)
      (g := fun X => Jf X * K (stopAt T X, LBMHigherDim.DMS.realShift T X))
      (hJf.mul (hK.comp ((PathMeasure.measurable_stopAt T).prodMk hsh)))]
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with p hp
    obtain ⟨⟨B, X⟩, x⟩ := p
    simp only at hp ⊢
    simp only [hfO_def]
    rw [PathMeasure.jInt_glueEnv_zero ξ hp x, PathMeasure.revStop_fwdPath_envFlow_glueEnv T B hp x,
      PathMeasure.pastHalf_envFlow_glueEnv T B X x]
    rfl
  have hg : Measurable fun z : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => Jf z.2 * K (PathMeasure.revStop T z.1, z.2) :=
    (hJf.comp measurable_snd).mul
      (hK.comp (((PathMeasure.measurable_revStop T).comp measurable_fst).prodMk measurable_snd))
  have hR : ∫⁻ p, ENNReal.ofReal (jInt ξ (glueEnv p) 0) * fO (glueEnv p)
      ∂((BouRabeeGwynne.realWienerLaw.prod (critPastLaw ξ)).prod ((Measure.dirac (0 : DistRd 1)).prod circleLaw)) =
      ∫⁻ X, Jf X * ∫⁻ B, K (stopAt T B, X) ∂BouRabeeGwynne.realWienerLaw ∂(critPastLaw ξ) := by
    calc _ = ∫⁻ p, (fun z : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => Jf z.2 * K (PathMeasure.revStop T z.1, z.2)) p.1
            ∂((BouRabeeGwynne.realWienerLaw.prod (critPastLaw ξ)).prod
              ((Measure.dirac (0 : DistRd 1)).prod circleLaw)) := by
          refine lintegral_congr_ae ?_
          filter_upwards [hae] with p hp
          obtain ⟨⟨B, X⟩, x⟩ := p
          simp only at hp ⊢
          simp only [hfO_def]
          rw [PathMeasure.jInt_glueEnv_zero ξ hp x, PathMeasure.revStop_fwdPath_glueEnv T B X x,
            PathMeasure.pastHalf_glueEnv B hp x]
          rfl
      _ = ∫⁻ z, Jf z.2 * K (PathMeasure.revStop T z.1, z.2)
            ∂(BouRabeeGwynne.realWienerLaw.prod (critPastLaw ξ)) := PathMeasure.lintegral_comp_fst_prob hg
      _ = ∫⁻ X, ∫⁻ B, Jf X * K (PathMeasure.revStop T B, X) ∂BouRabeeGwynne.realWienerLaw ∂(critPastLaw ξ) :=
          lintegral_prod_symm _ hg.aemeasurable
      _ = _ := by
          refine lintegral_congr fun X => ?_
          rw [lintegral_const_mul (f := fun B => K (PathMeasure.revStop T B, X)) _
              (hK.comp ((PathMeasure.measurable_revStop T).prodMk measurable_const)),
            PathMeasure.lintegral_revStop_realWienerLaw T (F := fun b => K (b, X))
              (hK.comp (measurable_id.prodMk measurable_const))]
  rw [hL, hR] at hmain
  exact hmain

end Regen

/-! ### The functional equation `G(L) = ∫ G(z) p⁺_T(L, z) dz` -/

section FunEq

/-- `{M < L}` splits at time `T`: `max_{[0,T]} X < L` and `M(X_{T+·} − X_T) < L − X_T`. -/
theorem mem_supLt_iff (T : ℝ≥0) (L : ℝ) (X : C(ℝ≥0, ℝ)) :
    X ∈ supLt L ↔ stopAt T X ∈ supLt L ∧ LBMHigherDim.DMS.realShift T X ∈ supLt (L - X T) := by
  constructor
  · rintro ⟨m, hm, h⟩
    refine ⟨⟨m, hm, fun r => h _⟩, ⟨m - X T, by linarith, fun s => ?_⟩⟩
    rw [LBMHigherDim.DMS.realShift_apply]
    linarith [h (T + s)]
  · rintro ⟨⟨m₁, hm₁, h₁⟩, ⟨m₂, hm₂, h₂⟩⟩
    refine ⟨max m₁ (m₂ + X T), max_lt hm₁ (by linarith), fun s => ?_⟩
    rcases le_total s T with hs | hs
    · have h := h₁ s
      rw [stopAt_apply, min_eq_left hs] at h
      exact h.trans (le_max_left _ _)
    · have h := h₂ (s - T)
      rw [LBMHigherDim.DMS.realShift_apply, add_tsub_cancel_of_le hs] at h
      exact (by linarith : X s ≤ m₂ + X T).trans (le_max_right _ _)

/-- **The regeneration identity for `G`**: `G(L) = E_W[1{max_{[0,T]} B < L} G(L − B_T)]`. -/
theorem critG_eq_lintegral_W
    (hR3b : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ (s : ℝ) {f : envSpace d → ℝ≥0∞}, Measurable f →
        ∫⁻ ω, ENNReal.ofReal (jInt ξ ω 0) * f (envFlow s ω) ∂(critLaw d ξ μG) =
          ∫⁻ ω, ENNReal.ofReal (jInt ξ ω 0) * f ω ∂(critLaw d ξ μG))
    {ξ : ℝ} (hξ : 0 < ξ) (T : ℝ≥0) (L : ℝ) :
    critG ξ L = ∫⁻ B, (supLt L).indicator 1 (stopAt T B) * critG ξ (L - B T) ∂BouRabeeGwynne.realWienerLaw := by
  classical
  set S := {p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) | p.2 ∈ supLt (L - p.1 T)}
  set Φ : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) → ℝ≥0∞ := fun p => (supLt L).indicator 1 p.1 * S.indicator 1 p with hΦ
  have hΦm : Measurable Φ :=
    ((measurable_one.indicator (measurableSet_supLt L)).comp measurable_fst).mul
      (measurable_one.indicator (measurableSet_supLt_shift T L))
  have hpt : ∀ X : C(ℝ≥0, ℝ), (supLt L).indicator 1 X = Φ (stopAt T X, LBMHigherDim.DMS.realShift T X) := by
    intro X
    have hT : (stopAt T X) T = X T := by rw [stopAt_apply, min_self]
    have hmem : (stopAt T X, LBMHigherDim.DMS.realShift T X) ∈ S ↔
        LBMHigherDim.DMS.realShift T X ∈ supLt (L - X T) := by
      show LBMHigherDim.DMS.realShift T X ∈ supLt (L - (stopAt T X) T) ↔ _
      rw [hT]
    by_cases h1 : stopAt T X ∈ supLt L <;> by_cases h2 : LBMHigherDim.DMS.realShift T X ∈ supLt (L - X T)
    · have hX : X ∈ supLt L := (mem_supLt_iff T L X).2 ⟨h1, h2⟩
      simp [hΦ, indicator_of_mem hX, indicator_of_mem h1, indicator_of_mem (hmem.2 h2)]
    · have hX : X ∉ supLt L := fun h => h2 ((mem_supLt_iff T L X).1 h).2
      simp [hΦ, indicator_of_notMem hX, indicator_of_notMem (fun h => h2 (hmem.1 h))]
    · have hX : X ∉ supLt L := fun h => h1 ((mem_supLt_iff T L X).1 h).1
      simp [hΦ, indicator_of_notMem hX, indicator_of_notMem h1]
    · have hX : X ∉ supLt L := fun h => h1 ((mem_supLt_iff T L X).1 h).1
      simp [hΦ, indicator_of_notMem hX, indicator_of_notMem h1]
  have h1 : critG ξ L = ∫⁻ X, critJ ξ X * Φ (stopAt T X, LBMHigherDim.DMS.realShift T X) ∂(critPastLaw ξ) := by
    unfold critG
    refine lintegral_congr fun X => ?_
    rw [hpt X]
  rw [h1, lintegral_critN_regen hR3b hξ T hΦm]
  have hΦ2 : Measurable fun z : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => critJ ξ z.1 * Φ (stopAt T z.2, z.1) :=
    ((measurable_critJ ξ).comp measurable_fst).mul
      (hΦm.comp (((PathMeasure.measurable_stopAt T).comp measurable_snd).prodMk measurable_fst))
  have hsw : ∫⁻ X, critJ ξ X * ∫⁻ B, Φ (stopAt T B, X) ∂BouRabeeGwynne.realWienerLaw ∂(critPastLaw ξ) =
      ∫⁻ B, ∫⁻ Y, critJ ξ Y * Φ (stopAt T B, Y) ∂(critPastLaw ξ) ∂BouRabeeGwynne.realWienerLaw := by
    have := isProbabilityMeasure_critPastLaw hξ
    have e : ∀ X, critJ ξ X * ∫⁻ B, Φ (stopAt T B, X) ∂BouRabeeGwynne.realWienerLaw =
        ∫⁻ B, critJ ξ X * Φ (stopAt T B, X) ∂BouRabeeGwynne.realWienerLaw := fun X =>
      (lintegral_const_mul _ (hΦm.comp ((PathMeasure.measurable_stopAt T).prodMk measurable_const))).symm
    simp_rw [e]
    exact lintegral_lintegral_swap hΦ2.aemeasurable
  rw [hsw]
  refine lintegral_congr fun B => ?_
  have hT : (stopAt T B) T = B T := by rw [stopAt_apply, min_self]
  have e : ∀ Y : C(ℝ≥0, ℝ), critJ ξ Y * Φ (stopAt T B, Y) =
      (supLt L).indicator 1 (stopAt T B) * (critJ ξ Y * (supLt (L - B T)).indicator 1 Y) := by
    intro Y
    have hS : S.indicator (1 : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) → ℝ≥0∞) (stopAt T B, Y) =
        (supLt (L - B T)).indicator 1 Y := by
      by_cases hY : Y ∈ supLt (L - B T)
      · have : (stopAt T B, Y) ∈ S := by show Y ∈ supLt (L - (stopAt T B) T); rw [hT]; exact hY
        simp [indicator_of_mem hY, indicator_of_mem this]
      · have : (stopAt T B, Y) ∉ S := by show Y ∉ supLt (L - (stopAt T B) T); rw [hT]; exact hY
        simp [indicator_of_notMem hY, indicator_of_notMem this]
    simp only [hΦ, hS]
    ring
  simp_rw [e]
  rw [lintegral_const_mul (f := fun Y => critJ ξ Y * (supLt (L - B T)).indicator 1 Y) _
    ((measurable_critJ ξ).mul (measurable_one.indicator (measurableSet_supLt _)))]
  rfl

/-- **The regeneration identity with a prefix weight**:
`N(F(X|_T) 1{M < L}) = E_W[F(B|_T) 1{max_{[0,T]} B < L} G(L − B_T)]`. -/
theorem lintegral_critN_prefix_W
    (hR3b : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ (s : ℝ) {f : envSpace d → ℝ≥0∞}, Measurable f →
        ∫⁻ ω, ENNReal.ofReal (jInt ξ ω 0) * f (envFlow s ω) ∂(critLaw d ξ μG) =
          ∫⁻ ω, ENNReal.ofReal (jInt ξ ω 0) * f ω ∂(critLaw d ξ μG))
    {ξ : ℝ} (hξ : 0 < ξ) (T : ℝ≥0) (L : ℝ) {F : C(ℝ≥0, ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ X, critJ ξ X * (F (stopAt T X) * (supLt L).indicator 1 X) ∂(critPastLaw ξ) =
      ∫⁻ B, F (stopAt T B) * ((supLt L).indicator 1 (stopAt T B) * critG ξ (L - B T))
        ∂BouRabeeGwynne.realWienerLaw := by
  classical
  set S := {p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) | p.2 ∈ supLt (L - p.1 T)}
  set Φ : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) → ℝ≥0∞ := fun p => F p.1 * ((supLt L).indicator 1 p.1 * S.indicator 1 p)
    with hΦ
  have hΦm : Measurable Φ :=
    (hF.comp measurable_fst).mul (((measurable_one.indicator (measurableSet_supLt L)).comp measurable_fst).mul
      (measurable_one.indicator (measurableSet_supLt_shift T L)))
  have hpt : ∀ X : C(ℝ≥0, ℝ), F (stopAt T X) * (supLt L).indicator 1 X =
      Φ (stopAt T X, LBMHigherDim.DMS.realShift T X) := by
    intro X
    have hT : (stopAt T X) T = X T := by rw [stopAt_apply, min_self]
    have hmem : (stopAt T X, LBMHigherDim.DMS.realShift T X) ∈ S ↔
        LBMHigherDim.DMS.realShift T X ∈ supLt (L - X T) := by
      show LBMHigherDim.DMS.realShift T X ∈ supLt (L - (stopAt T X) T) ↔ _
      rw [hT]
    by_cases h1 : stopAt T X ∈ supLt L <;> by_cases h2 : LBMHigherDim.DMS.realShift T X ∈ supLt (L - X T)
    · have hX : X ∈ supLt L := (mem_supLt_iff T L X).2 ⟨h1, h2⟩
      simp [hΦ, indicator_of_mem hX, indicator_of_mem h1, indicator_of_mem (hmem.2 h2)]
    · have hX : X ∉ supLt L := fun h => h2 ((mem_supLt_iff T L X).1 h).2
      simp [hΦ, indicator_of_notMem hX, indicator_of_notMem (fun h => h2 (hmem.1 h))]
    · have hX : X ∉ supLt L := fun h => h1 ((mem_supLt_iff T L X).1 h).1
      simp [hΦ, indicator_of_notMem hX, indicator_of_notMem h1]
    · have hX : X ∉ supLt L := fun h => h1 ((mem_supLt_iff T L X).1 h).1
      simp [hΦ, indicator_of_notMem hX, indicator_of_notMem h1]
  have h1 : ∫⁻ X, critJ ξ X * (F (stopAt T X) * (supLt L).indicator 1 X) ∂(critPastLaw ξ) =
      ∫⁻ X, critJ ξ X * Φ (stopAt T X, LBMHigherDim.DMS.realShift T X) ∂(critPastLaw ξ) := by
    refine lintegral_congr fun X => ?_
    rw [hpt X]
  rw [h1, lintegral_critN_regen hR3b hξ T hΦm]
  have hΦ2 : Measurable fun z : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => critJ ξ z.1 * Φ (stopAt T z.2, z.1) :=
    ((measurable_critJ ξ).comp measurable_fst).mul
      (hΦm.comp (((PathMeasure.measurable_stopAt T).comp measurable_snd).prodMk measurable_fst))
  have hsw : ∫⁻ X, critJ ξ X * ∫⁻ B, Φ (stopAt T B, X) ∂BouRabeeGwynne.realWienerLaw ∂(critPastLaw ξ) =
      ∫⁻ B, ∫⁻ Y, critJ ξ Y * Φ (stopAt T B, Y) ∂(critPastLaw ξ) ∂BouRabeeGwynne.realWienerLaw := by
    have := isProbabilityMeasure_critPastLaw hξ
    have e : ∀ X, critJ ξ X * ∫⁻ B, Φ (stopAt T B, X) ∂BouRabeeGwynne.realWienerLaw =
        ∫⁻ B, critJ ξ X * Φ (stopAt T B, X) ∂BouRabeeGwynne.realWienerLaw := fun X =>
      (lintegral_const_mul _ (hΦm.comp ((PathMeasure.measurable_stopAt T).prodMk measurable_const))).symm
    simp_rw [e]
    exact lintegral_lintegral_swap hΦ2.aemeasurable
  rw [hsw]
  refine lintegral_congr fun B => ?_
  have hT : (stopAt T B) T = B T := by rw [stopAt_apply, min_self]
  have e : ∀ Y : C(ℝ≥0, ℝ), critJ ξ Y * Φ (stopAt T B, Y) =
      (F (stopAt T B) * (supLt L).indicator 1 (stopAt T B)) * (critJ ξ Y * (supLt (L - B T)).indicator 1 Y) := by
    intro Y
    have hS : S.indicator (1 : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) → ℝ≥0∞) (stopAt T B, Y) =
        (supLt (L - B T)).indicator 1 Y := by
      by_cases hY : Y ∈ supLt (L - B T)
      · have : (stopAt T B, Y) ∈ S := by show Y ∈ supLt (L - (stopAt T B) T); rw [hT]; exact hY
        simp [indicator_of_mem hY, indicator_of_mem this]
      · have : (stopAt T B, Y) ∉ S := by show Y ∉ supLt (L - (stopAt T B) T); rw [hT]; exact hY
        simp [indicator_of_notMem hY, indicator_of_notMem this]
    simp only [hΦ, hS]
    ring
  simp_rw [e]
  rw [lintegral_const_mul (f := fun Y => critJ ξ Y * (supLt (L - B T)).indicator 1 Y) _
    ((measurable_critJ ξ).mul (measurable_one.indicator (measurableSet_supLt _))), mul_assoc]
  rfl

/-- On continuous paths: `max_{[0,T]}(−w) < L` iff `L + w > 0` on `[0, T]` (compactness of `[0, T]`). -/
theorem stopAt_negPath_mem_supLt_iff (T : ℝ≥0) (L : ℝ) (w : C(ℝ≥0, ℝ)) :
    stopAt T (LBMHigherDim.DMS.negPath w) ∈ supLt L ↔ w ∈ MinkowskiContent.Killed.survSet L 0 T := by
  constructor
  · rintro ⟨m, hm, h⟩ u hu
    have h' := h u
    rw [stopAt_apply, min_eq_left hu, LBMHigherDim.DMS.negPath_apply] at h'
    simp only [zero_mul, add_zero]
    linarith
  · intro h
    obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_isMinOn
      (nonempty_Icc.2 zero_le) (w.continuous.continuousOn (s := Icc 0 T))
    have hδ : 0 < L + w u₀ := by simpa using h u₀ hu₀.2
    refine ⟨-w u₀, by linarith, fun r => ?_⟩
    rw [stopAt_apply, LBMHigherDim.DMS.negPath_apply]
    have : w u₀ ≤ w (min r T) := hmin ⟨zero_le, min_le_right r T⟩
    linarith

/-- **K1 for the indicator of `{max_{[0,T]} B < L}`**:
`E_W[1{max_{[0,T]} B < L} g(L − B_T)] = ∫_0^∞ g(z) p⁺_T(L, z) dz`. -/
theorem lintegral_supLt_stopAt_eq {L : ℝ} (hL : 0 < L) {T : ℝ≥0} (hT : 0 < T) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ B, (supLt L).indicator 1 (stopAt T B) * g (L - B T) ∂BouRabeeGwynne.realWienerLaw =
      ∫⁻ z in Ioi 0, g z * ENNReal.ofReal (MinkowskiContent.Killed.killedDens T L z) := by
  have hstop : Measurable (stopAt T) := PathMeasure.measurable_stopAt T
  have hm : Measurable fun B : C(ℝ≥0, ℝ) => (supLt L).indicator 1 (stopAt T B) * g (L - B T) :=
    ((measurable_one.indicator (measurableSet_supLt L)).comp hstop).mul
      (hg.comp (measurable_const.sub (continuous_eval_const T).measurable))
  have hS := MinkowskiContent.Killed.measurableSet_survSet L 0 T
  rw [← LBMHigherDim.DMS.map_negPath_realWienerLaw, lintegral_map hm LBMHigherDim.DMS.measurable_negPath,
    ← MinkowskiContent.Killed.setLIntegral_survSet_eq hL hT hg,
    ← lintegral_indicator hS]
  refine lintegral_congr fun w => ?_
  by_cases h : w ∈ MinkowskiContent.Killed.survSet L 0 T
  · rw [indicator_of_mem ((stopAt_negPath_mem_supLt_iff T L w).2 h), indicator_of_mem h,
      LBMHigherDim.DMS.negPath_apply]
    simp [sub_neg_eq_add]
  · rw [indicator_of_notMem (fun h' => h ((stopAt_negPath_mem_supLt_iff T L w).1 h')), indicator_of_notMem h]
    simp

/-- **The functional equation** (CD-R R3.4, analytic form): for `L, T > 0`, `G(L) = ∫_0^∞ G(z) p⁺_T(L, z) dz`. -/
theorem critG_eq_killed
    (hR3b : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ (s : ℝ) {f : envSpace d → ℝ≥0∞}, Measurable f →
        ∫⁻ ω, ENNReal.ofReal (jInt ξ ω 0) * f (envFlow s ω) ∂(critLaw d ξ μG) =
          ∫⁻ ω, ENNReal.ofReal (jInt ξ ω 0) * f ω ∂(critLaw d ξ μG))
    {ξ : ℝ} (hξ : 0 < ξ) {L : ℝ} (hL : 0 < L) {T : ℝ≥0} (hT : 0 < T) :
    critG ξ L = ∫⁻ z in Ioi 0, critG ξ z * ENNReal.ofReal (MinkowskiContent.Killed.killedDens T L z) := by
  rw [critG_eq_lintegral_W hR3b hξ T L, lintegral_supLt_stopAt_eq hL hT (measurable_critG ξ)]

end FunEq

/-! ### Linearity of nonnegative harmonic functions of killed Brownian motion (replaces CD-R R3.4's gambler's ruin) -/

section Harmonic

open MinkowskiContent.Killed

theorem convexOn_sinh : ConvexOn ℝ (Ici 0) Real.sinh := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) Real.continuous_sinh.continuousOn
    Real.differentiable_sinh.differentiableOn ?_
  rw [Real.deriv_sinh, interior_Ici]
  intro a ha b hb hab
  exact Real.cosh_le_cosh.2 (by rw [abs_of_pos ha, abs_of_pos hb]; exact hab)

/-- `sinh(c x) ≤ c sinh x` for `c ∈ [0, 1]`, `x ≥ 0` (convexity, `sinh 0 = 0`). -/
theorem sinh_mul_le {c x : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hx : 0 ≤ x) : Real.sinh (c * x) ≤ c * Real.sinh x := by
  have h := convexOn_sinh.2 (mem_Ici.2 hx) (mem_Ici.2 le_rfl) hc0 (sub_nonneg.2 hc1) (by ring)
  simpa [smul_eq_mul, Real.sinh_zero] using h

theorem heatDens_le_inv_sqrt {t : ℝ} (ht : 0 < t) (x : ℝ) : heatDens t x ≤ (√(2 * Real.pi * t))⁻¹ := by
  unfold heatDens
  refine mul_le_of_le_one_right (inv_nonneg.2 (Real.sqrt_nonneg _)) (Real.exp_le_one_iff.2 ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg x)) (by positivity)

/-- `p⁺_t(y, z) = 2 p_t(z) e^{−y²/2t} sinh(yz/t)`. -/
theorem killedDens_eq_sinh {t : ℝ} (ht : 0 < t) (y z : ℝ) :
    killedDens t y z = 2 * heatDens t z * Real.exp (-(y ^ 2) / (2 * t)) * Real.sinh (y * z / t) := by
  unfold killedDens heatDens
  rw [Real.sinh_eq]
  have e1 : -(z - y) ^ 2 / (2 * t) = -z ^ 2 / (2 * t) + -(y ^ 2) / (2 * t) + y * z / t := by
    field_simp; ring
  have e2 : -(z + y) ^ 2 / (2 * t) = -z ^ 2 / (2 * t) + -(y ^ 2) / (2 * t) + -(y * z / t) := by
    field_simp; ring
  rw [e1, e2, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
  ring

/-- **Kernel comparison**: `p⁺_t(y, z) y' ≤ e^{(y'² − y²)/2t} p⁺_t(y', z) y` for `0 < y ≤ y'`, `z ≥ 0`. -/
theorem killedDens_mul_le {t y y' z : ℝ} (ht : 0 < t) (hy : 0 < y) (hyy : y ≤ y') (hz : 0 ≤ z) :
    killedDens t y z * y' ≤ Real.exp ((y' ^ 2 - y ^ 2) / (2 * t)) * killedDens t y' z * y := by
  have hy' : 0 < y' := hy.trans_le hyy
  rw [killedDens_eq_sinh ht, killedDens_eq_sinh ht]
  have hs : Real.sinh (y * z / t) * y' ≤ Real.sinh (y' * z / t) * y := by
    have h := sinh_mul_le (c := y / y') (x := y' * z / t) (div_nonneg hy.le hy'.le) ((div_le_one hy').2 hyy)
      (by positivity)
    have e : y / y' * (y' * z / t) = y * z / t := by field_simp
    rw [e] at h
    calc Real.sinh (y * z / t) * y' ≤ y / y' * Real.sinh (y' * z / t) * y' :=
          mul_le_mul_of_nonneg_right h hy'.le
      _ = Real.sinh (y' * z / t) * y := by field_simp
  have he : Real.exp ((y' ^ 2 - y ^ 2) / (2 * t)) * Real.exp (-(y' ^ 2) / (2 * t)) =
      Real.exp (-(y ^ 2) / (2 * t)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have hh := heatDens_nonneg t z
  calc 2 * heatDens t z * Real.exp (-(y ^ 2) / (2 * t)) * Real.sinh (y * z / t) * y'
      = 2 * heatDens t z * Real.exp (-(y ^ 2) / (2 * t)) * (Real.sinh (y * z / t) * y') := by ring
    _ ≤ 2 * heatDens t z * Real.exp (-(y ^ 2) / (2 * t)) * (Real.sinh (y' * z / t) * y) := by gcongr
    _ = _ := by rw [← he]; ring

theorem integrable_mul_heatDens {t : ℝ} (ht : 0 < t) : Integrable fun w : ℝ => w * heatDens t w := by
  have h := (integrable_mul_exp_neg_mul_sq (b := 1 / (2 * t)) (by positivity)).const_mul (√(2 * Real.pi * t))⁻¹
  refine h.congr (ae_of_all _ fun w => ?_)
  show (√(2 * Real.pi * t))⁻¹ * (w * Real.exp (-(1 / (2 * t)) * w ^ 2)) =
    w * ((√(2 * Real.pi * t))⁻¹ * Real.exp (-w ^ 2 / (2 * t)))
  rw [show -(1 / (2 * t)) * w ^ 2 = -w ^ 2 / (2 * t) by ring]
  ring

theorem integral_mul_heatDens (t : ℝ) : ∫ w : ℝ, w * heatDens t w = 0 := by
  have h := integral_neg_eq_self (fun w : ℝ => w * heatDens t w) volume
  simp only [heatDens_neg, neg_mul, integral_neg] at h
  linarith

theorem integrable_mul_heatDens_sub {t : ℝ} (ht : 0 < t) (y : ℝ) :
    Integrable fun z : ℝ => z * heatDens t (z - y) := by
  have h := ((integrable_mul_heatDens ht).comp_sub_right y).add ((integrable_heatDens_sub ht y).const_mul y)
  refine h.congr (ae_of_all _ fun z => ?_)
  simp only [Pi.add_apply]
  ring

/-- The Gaussian mean: `∫ z p_t(z − y) dz = y`. -/
theorem integral_mul_heatDens_sub {t : ℝ} (ht : 0 < t) (y : ℝ) : ∫ z, z * heatDens t (z - y) = y := by
  have h := integral_add_right_eq_self (μ := volume) (fun z => z * heatDens t (z - y)) y
  rw [← h]
  simp only [add_sub_cancel_right, add_mul]
  rw [integral_add (integrable_mul_heatDens ht) ((integrable_heatDens_sub ht 0).const_mul y |>.congr
    (ae_of_all _ fun z => by simp only [sub_zero])), integral_mul_heatDens t, integral_const_mul]
  have h1 := integral_heatDens_sub ht 0
  simp only [sub_zero] at h1
  rw [h1]
  ring

theorem mul_killedDens_eq (t y z : ℝ) :
    z * killedDens t y z = z * heatDens t (z - y) + -z * heatDens t (-z - y) := by
  have e : heatDens t (-z - y) = heatDens t (z + y) := by rw [← heatDens_neg]; ring_nf
  rw [e, killedDens]
  ring

/-- **The identity is harmonic for killed Brownian motion**: `∫_0^∞ z p⁺_t(y, z) dz = y`. -/
theorem integral_Ioi_mul_killedDens {t : ℝ} (ht : 0 < t) (y : ℝ) :
    ∫ z in Ioi (0 : ℝ), z * killedDens t y z = y := by
  simp_rw [mul_killedDens_eq t y]
  rw [integral_Ioi_add_comp_neg (F := fun z => z * heatDens t (z - y)) (integrable_mul_heatDens_sub ht y),
    integral_mul_heatDens_sub ht]

theorem integrableOn_Ioi_mul_killedDens {t : ℝ} (ht : 0 < t) (y : ℝ) :
    IntegrableOn (fun z => z * killedDens t y z) (Ioi 0) := by
  simp_rw [mul_killedDens_eq t y]
  exact integrableOn_Ioi_add_comp_neg (F := fun z => z * heatDens t (z - y)) (integrable_mul_heatDens_sub ht y)

theorem lintegral_Ioi_mul_killedDens {t : ℝ} (ht : 0 < t) {y : ℝ} (hy : 0 ≤ y) :
    ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (z * killedDens t y z) = ENNReal.ofReal y := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun z => z * killedDens t y z := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun z hz => ?_)
    exact mul_nonneg (mem_Ioi.1 hz).le (killedDens_nonneg t hy (mem_Ioi.1 hz).le)
  have h := ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_mul_killedDens ht y) hnn
  rw [integral_Ioi_mul_killedDens ht y] at h
  exact h.symm

theorem tendsto_exp_div_nat (c : ℝ) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (c / (2 * ((n : ℝ) + 1))))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => c / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (c / 2)
    simp only [mul_zero] at this
    refine this.congr fun n => ?_
    field_simp
  have h2 := (Real.continuous_exp.tendsto 0).comp h1
  rw [Real.exp_zero] at h2
  have h3 := ENNReal.tendsto_ofReal h2
  rwa [ENNReal.ofReal_one] at h3

theorem tendsto_inv_sqrt_nat :
    Tendsto (fun n : ℕ => (√(2 * Real.pi * ((n : ℝ) + 1)))⁻¹) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => 2 * Real.pi * ((n : ℝ) + 1)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h1)

variable {G : ℝ → ℝ≥0∞}

/-- **Step (a): `G(y)/y` is nondecreasing.** -/
theorem harmonic_ratio_mono (hfin : ∀ z, G z ≠ ⊤)
    (hG : ∀ L, 0 < L → ∀ T : ℝ≥0, 0 < T → G L = ∫⁻ z in Ioi 0, G z * ENNReal.ofReal (killedDens T L z))
    {y y' : ℝ} (hy : 0 < y) (hyy : y ≤ y') : G y * ENNReal.ofReal y' ≤ G y' * ENNReal.ofReal y := by
  have hy' : 0 < y' := hy.trans_le hyy
  have hn : ∀ n : ℕ, G y * ENNReal.ofReal y' ≤
      ENNReal.ofReal (Real.exp ((y' ^ 2 - y ^ 2) / (2 * ((n : ℝ) + 1)))) * (G y' * ENNReal.ofReal y) := by
    intro n
    set T : ℝ≥0 := (n : ℝ≥0) + 1 with hTdef
    have hT : 0 < T := by positivity
    have hTr : (T : ℝ) = (n : ℝ) + 1 := by simp [hTdef]
    set e : ℝ := Real.exp ((y' ^ 2 - y ^ 2) / (2 * ((n : ℝ) + 1))) with he
    have he0 : 0 ≤ e := (Real.exp_pos _).le
    rw [hG y hy T hT, hG y' hy' T hT, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioi fun z hz => ?_
    have hz0 : 0 ≤ z := le_of_lt hz
    have hk := killedDens_mul_le (t := T) (z := z) (by positivity) hy hyy hz0
    rw [hTr] at hk
    rw [hTr]
    have hk0 : 0 ≤ killedDens ((n : ℝ) + 1) y z := killedDens_nonneg _ hy.le hz0
    have hk0' : 0 ≤ killedDens ((n : ℝ) + 1) y' z := killedDens_nonneg _ hy'.le hz0
    calc G z * ENNReal.ofReal (killedDens ((n : ℝ) + 1) y z) * ENNReal.ofReal y'
        = G z * ENNReal.ofReal (killedDens ((n : ℝ) + 1) y z * y') := by
          rw [mul_assoc, ENNReal.ofReal_mul hk0]
      _ ≤ G z * ENNReal.ofReal (e * killedDens ((n : ℝ) + 1) y' z * y) := by gcongr
      _ = ENNReal.ofReal e * (G z * ENNReal.ofReal (killedDens ((n : ℝ) + 1) y' z) * ENNReal.ofReal y) := by
          rw [ENNReal.ofReal_mul (mul_nonneg he0 hk0'), ENNReal.ofReal_mul he0]
          ring
  have hlim := ENNReal.Tendsto.mul_const (tendsto_exp_div_nat (y' ^ 2 - y ^ 2))
    (Or.inr (ENNReal.mul_ne_top (hfin y') ENNReal.ofReal_ne_top) : (1 : ℝ≥0∞) ≠ 0 ∨ G y' * ENNReal.ofReal y ≠ ⊤)
  rw [one_mul] at hlim
  exact ge_of_tendsto' hlim hn

/-- **Step (b): `G(y) ≥ (G(M)/M) y` for `0 < y ≤ M`.** -/
theorem harmonic_ratio_anti (hfin : ∀ z, G z ≠ ⊤)
    (hG : ∀ L, 0 < L → ∀ T : ℝ≥0, 0 < T → G L = ∫⁻ z in Ioi 0, G z * ENNReal.ofReal (killedDens T L z))
    {y M : ℝ} (hy : 0 < y) (hyM : y ≤ M) : G M * ENNReal.ofReal y ≤ G y * ENNReal.ofReal M := by
  have hM : 0 < M := hy.trans_le hyM
  have hn : ∀ n : ℕ, G M * ENNReal.ofReal (y - M * M * (√(2 * Real.pi * ((n : ℝ) + 1)))⁻¹) ≤
      G y * ENNReal.ofReal M := by
    intro n
    set T : ℝ≥0 := (n : ℝ≥0) + 1 with hTdef
    have hT : 0 < T := by positivity
    have hTr : (T : ℝ) = (n : ℝ) + 1 := by simp [hTdef]
    have hTr0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    set c : ℝ := (√(2 * Real.pi * ((n : ℝ) + 1)))⁻¹ with hc
    have hc0 : 0 ≤ c := inv_nonneg.2 (Real.sqrt_nonneg _)
    -- the mass of `z p⁺` on `(0, M]` is at most `M² c`
    have hsmall : ∫⁻ z in Ioc 0 M, ENNReal.ofReal (z * killedDens ((n : ℝ) + 1) y z) ≤
        ENNReal.ofReal (M * M * c) := by
      calc ∫⁻ z in Ioc 0 M, ENNReal.ofReal (z * killedDens ((n : ℝ) + 1) y z)
          ≤ ∫⁻ _z in Ioc 0 M, ENNReal.ofReal (M * c) := by
            refine setLIntegral_mono' measurableSet_Ioc fun z hz => ENNReal.ofReal_le_ofReal ?_
            have hk := killedDens_le_heatDens ((n : ℝ) + 1) y z
            have hh := heatDens_le_inv_sqrt hTr0 (z - y)
            have hk0 := killedDens_nonneg ((n : ℝ) + 1) hy.le (le_of_lt hz.1)
            exact mul_le_mul hz.2 (hk.trans hh) hk0 hM.le
        _ = ENNReal.ofReal (M * M * c) := by
            rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
            ring_nf
    have hsplit : ENNReal.ofReal y = (∫⁻ z in Ioc 0 M, ENNReal.ofReal (z * killedDens ((n : ℝ) + 1) y z)) +
        ∫⁻ z in Ioi M, ENNReal.ofReal (z * killedDens ((n : ℝ) + 1) y z) := by
      rw [← lintegral_Ioi_mul_killedDens hTr0 hy.le, ← Ioc_union_Ioi_eq_Ioi hM.le,
        lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    have hbig : ENNReal.ofReal (y - M * M * c) ≤
        ∫⁻ z in Ioi M, ENNReal.ofReal (z * killedDens ((n : ℝ) + 1) y z) := by
      rw [ENNReal.ofReal_sub _ (by positivity), tsub_le_iff_left]
      calc ENNReal.ofReal y = _ := hsplit
        _ ≤ _ := by gcongr
    calc G M * ENNReal.ofReal (y - M * M * c)
        ≤ G M * ∫⁻ z in Ioi M, ENNReal.ofReal (z * killedDens ((n : ℝ) + 1) y z) := by gcongr
      _ = ∫⁻ z in Ioi M, G M * ENNReal.ofReal z * ENNReal.ofReal (killedDens ((n : ℝ) + 1) y z) := by
          rw [← lintegral_const_mul' _ _ (hfin M)]
          refine setLIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
          rw [ENNReal.ofReal_mul (hM.le.trans (le_of_lt hz)), mul_assoc]
      _ ≤ ∫⁻ z in Ioi M, G z * ENNReal.ofReal M * ENNReal.ofReal (killedDens ((n : ℝ) + 1) y z) := by
          refine setLIntegral_mono' measurableSet_Ioi fun z hz => ?_
          gcongr ?_ * _
          exact harmonic_ratio_mono hfin hG hM (le_of_lt hz)
      _ ≤ ∫⁻ z in Ioi 0, G z * ENNReal.ofReal M * ENNReal.ofReal (killedDens ((n : ℝ) + 1) y z) :=
          lintegral_mono_set (Ioi_subset_Ioi hM.le)
      _ = G y * ENNReal.ofReal M := by
          rw [hG y hy T hT, hTr, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
          ring
  have hlim : Tendsto (fun n : ℕ => G M * ENNReal.ofReal (y - M * M * (√(2 * Real.pi * ((n : ℝ) + 1)))⁻¹))
      atTop (𝓝 (G M * ENNReal.ofReal y)) := by
    refine ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal ?_) (Or.inr (hfin M))
    have := (tendsto_inv_sqrt_nat.const_mul (M * M)).const_sub y
    simpa using this
  exact le_of_tendsto' hlim hn

/-- **Positive harmonic functions of killed Brownian motion are linear**: a finite `G` with
`G(L) = ∫_0^∞ G(z) p⁺_T(L, z) dz` for all `L, T > 0` satisfies `G(L) = G(1) L` for `L > 0`. -/
theorem harmonic_linear (hfin : ∀ z, G z ≠ ⊤)
    (hG : ∀ L, 0 < L → ∀ T : ℝ≥0, 0 < T → G L = ∫⁻ z in Ioi 0, G z * ENNReal.ofReal (killedDens T L z))
    {L : ℝ} (hL : 0 < L) : G L = G 1 * ENNReal.ofReal L := by
  rcases le_total L 1 with h | h
  · have h1 := harmonic_ratio_mono hfin hG hL h
    have h2 := harmonic_ratio_anti hfin hG hL h
    rw [ENNReal.ofReal_one, mul_one] at h1 h2
    exact le_antisymm h1 h2
  · have h1 := harmonic_ratio_mono hfin hG one_pos h
    have h2 := harmonic_ratio_anti hfin hG one_pos h
    rw [ENNReal.ofReal_one, mul_one] at h1 h2
    exact le_antisymm h2 h1

end Harmonic

/-! ### `J = 1/q`, the `J`-marginal (node `cd.lem.7.1#J-marginal`) and finiteness (CD-R R3.3) -/

section Marginal

/-- The real exponential functional `J(X) = ∫_0^∞ e^{ξ X_s} ds`. -/
def critJr (ξ : ℝ) (X : C(ℝ≥0, ℝ)) : ℝ := ∫ s in Ioi (0 : ℝ), Real.exp (ξ * X s.toNNReal)

theorem measurable_critJr (ξ : ℝ) : Measurable (critJr ξ) := by
  have hc : Continuous fun p : C(ℝ≥0, ℝ) × ℝ => Real.exp (ξ * p.1 p.2.toNNReal) := by fun_prop
  exact (hc.measurable.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

theorem critJ_eq (ξ : ℝ) (X : C(ℝ≥0, ℝ)) : critJ ξ X = ENNReal.ofReal (critJr ξ X) := rfl

/-- **`J = 1/q` pathwise** (CD-R R1.2 (a)): for a good path `B`, `∫_0^∞ e^{ξ X_s} ds = 1/q`, `X = critPast ξ q B`. -/
theorem critJr_critPast {ξ q : ℝ} (hξ : 0 < ξ) (hq : 0 < q) {B : C(ℝ≥0, ℝ)} (hB : IsGoodPath ξ B) :
    critJr ξ (critPast ξ q B) = 1 / q := by
  have hX0 : critPast ξ q B 0 = 0 := by rw [critPast_zero, hB.zero]
  rw [critJr, ← PathMeasure.jInt_glueEnv_zero (d := 1) ξ (B := B) hX0 ((0 : DistRd 1), (0 : UnitAddCircle))]
  exact jInt_glue_zero hξ hq hB hB _

/-- Disintegration of `critPastLaw` over `q`. -/
theorem lintegral_critPastLaw (ξ : ℝ) {Ψ : C(ℝ≥0, ℝ) → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ X, Ψ X ∂(critPastLaw ξ) =
      ∫⁻ q, ∫⁻ B, Ψ (critPast ξ q B) ∂BouRabeeGwynne.realWienerLaw ∂(qLaw ξ) := by
  rw [critPastLaw, lintegral_map hΨ (measurable_critPast ξ),
    lintegral_prod (fun p : ℝ × C(ℝ≥0, ℝ) => Ψ (critPast ξ p.1 p.2)) (hΨ.comp (measurable_critPast ξ)).aemeasurable]

/-- `E[J Ψ(X)] = E_q[q⁻¹ E_W Ψ(X^{q,B})]`. -/
theorem lintegral_critJ_mul {ξ : ℝ} (hξ : 0 < ξ) {Ψ : C(ℝ≥0, ℝ) → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ X, critJ ξ X * Ψ X ∂(critPastLaw ξ) =
      ∫⁻ q, ENNReal.ofReal (1 / q) * ∫⁻ B, Ψ (critPast ξ q B) ∂BouRabeeGwynne.realWienerLaw ∂(qLaw ξ) := by
  rw [lintegral_critPastLaw ξ (Ψ := fun X => critJ ξ X * Ψ X) ((measurable_critJ ξ).mul hΨ)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_pos_qLaw hξ] with q hq
  have hm : Measurable fun B => Ψ (critPast ξ q B) :=
    hΨ.comp ((measurable_critPast ξ).comp (measurable_const.prodMk measurable_id))
  rw [← lintegral_const_mul _ hm]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_isGoodPath hξ] with B hB
  rw [critJ_eq, critJr_critPast hξ hq hB]

/-- `E[F(J)] = E_q[F(1/q)]`. -/
theorem lintegral_comp_critJr {ξ : ℝ} (hξ : 0 < ξ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ X, F (critJr ξ X) ∂(critPastLaw ξ) = ∫⁻ q, F (1 / q) ∂(qLaw ξ) := by
  rw [lintegral_critPastLaw ξ (Ψ := fun X => F (critJr ξ X)) (hF.comp (measurable_critJr ξ))]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_pos_qLaw hξ] with q hq
  have h : ∀ᵐ B ∂BouRabeeGwynne.realWienerLaw, F (critJr ξ (critPast ξ q B)) = F (1 / q) := by
    filter_upwards [ae_isGoodPath hξ] with B hB
    rw [critJr_critPast hξ hq hB]
  rw [lintegral_congr_ae h, lintegral_const, measure_univ, mul_one]

/-- The law of `q`: density `(2/ξ²) e^{−2q/ξ²}` on `(0, ∞)`. -/
theorem lintegral_qLaw (ξ : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ q, g q ∂(qLaw ξ) =
      ∫⁻ q in Ioi 0, ENNReal.ofReal (2 / ξ ^ 2 * Real.exp (-(2 / ξ ^ 2 * q))) * g q := by
  have hd : Measurable (gammaPDF 1 (2 / ξ ^ 2)) := (measurable_gammaPDFReal 1 _).ennreal_ofReal
  have hsupp : Function.support (gammaPDF 1 (2 / ξ ^ 2) * g) ⊆ Ici 0 := by
    intro q hq
    by_contra h
    rw [mem_Ici, not_le] at h
    exact hq (by simp [gammaPDF_of_neg h])
  rw [qLaw, expMeasure, gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ hd hg,
    ← setLIntegral_eq_of_support_subset hsupp,
    setLIntegral_congr (Ioi_ae_eq_Ici (a := (0 : ℝ)) (μ := volume)).symm]
  refine setLIntegral_congr_fun measurableSet_Ioi fun q hq => ?_
  show exponentialPDF _ q * g q = _
  rw [exponentialPDF_of_nonneg (le_of_lt hq)]

theorem image_inv_Ioi_zero : (fun q : ℝ => q⁻¹) '' Ioi 0 = Ioi 0 := by
  ext j
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact mem_Ioi.2 (inv_pos.2 (mem_Ioi.1 hq))
  · intro hj
    exact ⟨j⁻¹, mem_Ioi.2 (inv_pos.2 (mem_Ioi.1 hj)), inv_inv j⟩

/-- **Node `cd.lem.7.1#J-marginal`** (contract `cd.lem.7.1#J-marginal@crit-1`; CD l. 1070–1076, proof l. 1101–1107).
For the measure `N = (ξ/2) J · P_*⁻` on past paths (`P_*⁻ = critPastLaw ξ`, `J = ∫_0^∞ e^{ξ X_s} ds`):
* the marginal of `J` under `N` is `N(J ∈ dj) = ξ⁻¹ j⁻¹ e^{−2/(ξ² j)} dj` on `(0, ∞)` (the marginal in (7.2));
* `N(J⁻¹) = ξ/2`, so `(2/ξ) J⁻¹ dN = P_*⁻` is a probability law.
Proved by direct computation (packet card): `J = 1/q` almost surely (`critJr_critPast`, CD-R R1.2 (a)) with
`q ∼ Exp(2/ξ²)`, and the change of variables `j = 1/q`. The source's Laplace inversion through `K₀`
(`ext.std.modified-bessel-I0-K0`, `ext.std.laplace-uniqueness`) is bypassed. -/
theorem critN_J_marginal {ξ : ℝ} (hξ : 0 < ξ) :
    (∀ f : ℝ → ℝ≥0∞, Measurable f →
      ∫⁻ X, ENNReal.ofReal (ξ / 2 * ∫ s in Ioi (0 : ℝ), Real.exp (ξ * X s.toNNReal)) *
          f (∫ s in Ioi (0 : ℝ), Real.exp (ξ * X s.toNNReal)) ∂(critPastLaw ξ) =
        ∫⁻ j in Ioi (0 : ℝ), f j * ENNReal.ofReal (ξ⁻¹ * j⁻¹ * Real.exp (-(2 / (ξ ^ 2 * j))))) ∧
    ∫⁻ X, ENNReal.ofReal (ξ / 2 * ∫ s in Ioi (0 : ℝ), Real.exp (ξ * X s.toNNReal)) *
        ENNReal.ofReal (∫ s in Ioi (0 : ℝ), Real.exp (ξ * X s.toNNReal))⁻¹ ∂(critPastLaw ξ) =
      ENNReal.ofReal (ξ / 2) := by
  have := isProbabilityMeasure_qLaw hξ
  refine ⟨fun f hf => ?_, ?_⟩
  · have hF : Measurable fun j : ℝ => ENNReal.ofReal (ξ / 2 * j) * f j :=
      (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_id)).mul hf
    refine (lintegral_comp_critJr hξ hF).trans ?_
    have hG : Measurable fun q : ℝ => ENNReal.ofReal (ξ / 2 * (1 / q)) * f (1 / q) :=
      hF.comp (measurable_const.div measurable_id)
    rw [lintegral_qLaw ξ hG]
    have hcv := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (fun q hq => (hasDerivAt_inv (ne_of_gt (mem_Ioi.1 hq))).hasDerivWithinAt) inv_injective.injOn
      (fun j => f j * ENNReal.ofReal (ξ⁻¹ * j⁻¹ * Real.exp (-(2 / (ξ ^ 2 * j)))))
    rw [image_inv_Ioi_zero] at hcv
    rw [hcv]
    refine setLIntegral_congr_fun measurableSet_Ioi fun q hq => ?_
    have hq0 : 0 < q := hq
    rw [one_div, abs_neg, abs_of_pos (by positivity : 0 < (q ^ 2)⁻¹), inv_inv, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), mul_comm (f q⁻¹), ← mul_assoc (ENNReal.ofReal (q ^ 2)⁻¹),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    have e : 2 / (ξ ^ 2 * q⁻¹) = 2 / ξ ^ 2 * q := by field_simp
    rw [e]
    field_simp
  · have hF : Measurable fun j : ℝ => ENNReal.ofReal (ξ / 2 * j) * ENNReal.ofReal j⁻¹ :=
      (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_id)).mul
        (ENNReal.measurable_ofReal.comp measurable_inv)
    refine (lintegral_comp_critJr hξ hF).trans ?_
    have h : ∀ᵐ q ∂(qLaw ξ), ENNReal.ofReal (ξ / 2 * (1 / q)) * ENNReal.ofReal (1 / q)⁻¹ =
        ENNReal.ofReal (ξ / 2) := by
      filter_upwards [ae_pos_qLaw hξ] with q hq
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    rw [lintegral_congr_ae h, lintegral_const, measure_univ, mul_one]

/-- `G(L) = 0` for `L ≤ 0` (`X₀ = 0`). -/
theorem critG_of_nonpos {ξ : ℝ} (hξ : 0 < ξ) {L : ℝ} (hL : L ≤ 0) : critG ξ L = 0 := by
  have h : ∀ᵐ X ∂(critPastLaw ξ), critJ ξ X * (supLt L).indicator 1 X = 0 := by
    filter_upwards [PathMeasure.ae_critPastLaw_zero hξ] with X hX
    rw [indicator_of_notMem, mul_zero]
    rintro ⟨m, hm, h⟩
    have := h 0
    rw [hX] at this
    linarith
  rw [critG, lintegral_congr_ae h, lintegral_zero]

/-- The time `T = e^{−ξ m}/q` of the first-passage argument. -/
def fpTime (ξ q m : ℝ) : ℝ≥0 := (Real.exp (-(ξ * m)) / q).toNNReal

/-- If `max_{[0,T]} B < m` fails, `B_u ≥ m` for some `u ≤ T`. -/
theorem exists_le_of_stopAt_notMem {T : ℝ≥0} {m : ℝ} {B : C(ℝ≥0, ℝ)} (h : stopAt T B ∉ supLt m) :
    ∃ u ≤ T, m ≤ B u := by
  by_contra hc
  push Not at hc
  obtain ⟨u₀, hu₀, hmax⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_isMaxOn
    (nonempty_Icc.2 zero_le) (B.continuous.continuousOn (s := Icc 0 T))
  refine h ⟨B u₀, hc u₀ hu₀.2, fun r => ?_⟩
  rw [stopAt_apply]
  exact hmax ⟨zero_le, min_le_right r T⟩

/-- **First passage** (CD-R R3.3 (a), repaired: the blueprint's argmax bound is replaced by the first passage time of
`B` at `m = L + (2/ξ) log 2`): if `B` reaches `m` before `T = e^{−ξ m}/q`, then `X = critPast ξ q B` reaches `L`. -/
theorem le_critPast_of_hit {ξ q L : ℝ} (hξ : 0 < ξ) (hq : 0 < q) {B : C(ℝ≥0, ℝ)}
    (h : ∃ u ≤ fpTime ξ q (L + 2 / ξ * Real.log 2), L + 2 / ξ * Real.log 2 ≤ B u) :
    ∃ s, L ≤ critPast ξ q B s := by
  set m := L + 2 / ξ * Real.log 2 with hm
  set T := fpTime ξ q m with hT
  obtain ⟨u, huT, hu⟩ := h
  set K : Set ℝ≥0 := Icc 0 T ∩ {s | m ≤ B s} with hK
  have hKc : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_const B.continuous)
  have hKne : K.Nonempty := ⟨u, ⟨zero_le, huT⟩, hu⟩
  set s₁ := sInf K with hs₁def
  have hs₁ : s₁ ∈ K := hKc.sInf_mem hKne
  have hbelow : ∀ v : ℝ≥0, v < s₁ → B v < m := by
    intro v hv
    by_contra hc
    push Not at hc
    have hvK : v ∈ K := ⟨⟨zero_le, hv.le.trans hs₁.1.2⟩, hc⟩
    exact absurd (csInf_le hKc.bddBelow hvK) (not_le.2 hv)
  have hA : fwdA ξ B s₁ ≤ 1 / q := by
    have h1 : fwdA ξ B s₁ ≤ (s₁ : ℝ) * Real.exp (ξ * m) := by
      have h0 : ∀ x ∈ Ioo (0 : ℝ) s₁, Real.exp (ξ * B x.toNNReal) ≤ Real.exp (ξ * m) := by
        intro x hx
        have hx' : x.toNNReal < s₁ := (Real.toNNReal_lt_iff_lt_coe hx.1.le).2 hx.2
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hbelow _ hx').le hξ.le)
      have := intervalIntegral.integral_mono_on_of_le_Ioo s₁.2
        ((continuous_expFwd ξ B).intervalIntegrable _ _)
        (intervalIntegrable_const (μ := volume) (c := Real.exp (ξ * m))) h0
      simpa [fwdA] using this
    have h2 : (s₁ : ℝ) ≤ Real.exp (-(ξ * m)) / q := by
      have : (s₁ : ℝ) ≤ T := hs₁.1.2
      rwa [hT, fpTime, Real.coe_toNNReal _ (by positivity)] at this
    calc fwdA ξ B s₁ ≤ (s₁ : ℝ) * Real.exp (ξ * m) := h1
      _ ≤ Real.exp (-(ξ * m)) / q * Real.exp (ξ * m) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = 1 / q := by rw [div_mul_eq_mul_div, ← Real.exp_add]; simp
  refine ⟨s₁, ?_⟩
  rw [critPast_apply_of_nonneg hq.le]
  have hpos := one_add_mul_fwdA_pos (ξ := ξ) hq.le B s₁.2
  have hqA : q * fwdA ξ B s₁ ≤ 1 := by
    have := (le_div_iff₀ hq).1 hA
    linarith [mul_comm q (fwdA ξ B s₁)]
  have hlog : Real.log (1 + q * fwdA ξ B s₁) ≤ Real.log 2 := Real.log_le_log hpos (by linarith)
  have hB : m ≤ B s₁ := hs₁.2
  have : 2 / ξ * Real.log (1 + q * fwdA ξ B s₁) ≤ 2 / ξ * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  linarith

/-- Reflection principle (R1, `measure_lt_killTime_le`): `W(max_{[0,T]} B < m) ≤ 2m/√(2πT)`. -/
theorem measure_stopAt_supLt_le {m : ℝ} (hm : 0 < m) {T : ℝ≥0} (hT : 0 < T) :
    BouRabeeGwynne.realWienerLaw {B | stopAt T B ∈ supLt m} ≤
      ENNReal.ofReal ((√(2 * Real.pi * T))⁻¹ * (2 * m)) := by
  have hS : MeasurableSet {B : C(ℝ≥0, ℝ) | stopAt T B ∈ supLt m} :=
    PathMeasure.measurable_stopAt T (measurableSet_supLt m)
  rw [← LBMHigherDim.DMS.map_negPath_realWienerLaw, Measure.map_apply LBMHigherDim.DMS.measurable_negPath hS]
  have e : LBMHigherDim.DMS.negPath ⁻¹' {B | stopAt T B ∈ supLt m} = MinkowskiContent.Killed.survSet m 0 T := by
    ext w
    exact stopAt_negPath_mem_supLt_iff T m w
  rw [e, MinkowskiContent.Killed.survSet_zero_eq]
  exact CriticalCase.Prob.measure_lt_killTime_le hm hT

/-- The constant of the tail bound. -/
def fpConst (ξ L : ℝ) : ℝ :=
  2 * (L + 2 / ξ * Real.log 2) / √(2 * Real.pi * Real.exp (-(ξ * (L + 2 / ξ * Real.log 2))))

theorem fpConst_nonneg {ξ L : ℝ} (hξ : 0 < ξ) (hL : 0 < L) : 0 ≤ fpConst ξ L := by
  have : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold fpConst
  positivity

/-- **The tail bound** (CD-R R3.3 (a)): `W(sup X^{q,B} < L) ≤ C_L √q`. -/
theorem lintegral_supLt_critPast_le {ξ q L : ℝ} (hξ : 0 < ξ) (hq : 0 < q) (hL : 0 < L) :
    ∫⁻ B, (supLt L).indicator 1 (critPast ξ q B) ∂BouRabeeGwynne.realWienerLaw ≤
      ENNReal.ofReal (fpConst ξ L * √q) := by
  set m := L + 2 / ξ * Real.log 2 with hmdef
  have hm : 0 < m := by have : 0 < Real.log 2 := Real.log_pos one_lt_two; positivity
  set T := fpTime ξ q m with hTdef
  have hTc : (T : ℝ) = Real.exp (-(ξ * m)) / q := Real.coe_toNNReal _ (by positivity)
  have hT : 0 < T := by rw [← NNReal.coe_pos, hTc]; positivity
  have hS : MeasurableSet {B : C(ℝ≥0, ℝ) | stopAt T B ∈ supLt m} :=
    PathMeasure.measurable_stopAt T (measurableSet_supLt m)
  calc ∫⁻ B, (supLt L).indicator 1 (critPast ξ q B) ∂BouRabeeGwynne.realWienerLaw
      ≤ ∫⁻ B, {B | stopAt T B ∈ supLt m}.indicator 1 B ∂BouRabeeGwynne.realWienerLaw := by
        refine lintegral_mono fun B => ?_
        by_cases h : critPast ξ q B ∈ supLt L
        · have hmem : B ∈ {B | stopAt T B ∈ supLt m} := by
            by_contra hc
            obtain ⟨s, hs⟩ := le_critPast_of_hit hξ hq (exists_le_of_stopAt_notMem hc)
            obtain ⟨m', hm', hX⟩ := h
            linarith [hX s]
          rw [indicator_of_mem h, indicator_of_mem hmem]
          exact le_rfl
        · rw [indicator_of_notMem h]
          exact zero_le
    _ = BouRabeeGwynne.realWienerLaw {B | stopAt T B ∈ supLt m} := lintegral_indicator_one hS
    _ ≤ ENNReal.ofReal ((√(2 * Real.pi * T))⁻¹ * (2 * m)) := measure_stopAt_supLt_le hm hT
    _ = ENNReal.ofReal (fpConst ξ L * √q) := by
        congr 1
        rw [hTc, fpConst, ← hmdef, show 2 * Real.pi * (Real.exp (-(ξ * m)) / q) =
          2 * Real.pi * Real.exp (-(ξ * m)) / q by ring, Real.sqrt_div' _ hq.le, inv_div]
        ring

/-- **Finiteness** (CD-R R3.3 (a)): `G(L) < ∞` for `L > 0`. -/
theorem critG_lt_top {ξ : ℝ} (hξ : 0 < ξ) {L : ℝ} (hL : 0 < L) : critG ξ L < ⊤ := by
  have := isProbabilityMeasure_qLaw hξ
  set C := fpConst ξ L with hCdef
  have hC : 0 ≤ C := fpConst_nonneg hξ hL
  set h : ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (C * q ^ (-(1 / 2 : ℝ))) with hhdef
  have hhm : Measurable h :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const _))
  have hbound : ∀ q : ℝ, 0 < q → ENNReal.ofReal (1 / q) *
      ∫⁻ B, (supLt L).indicator 1 (critPast ξ q B) ∂BouRabeeGwynne.realWienerLaw ≤
      (Ioc (0 : ℝ) 1).indicator h q + 1 := by
    intro q hq
    by_cases hq1 : q ≤ 1
    · refine le_trans ?_ le_self_add
      rw [indicator_of_mem (show q ∈ Ioc (0 : ℝ) 1 from ⟨hq, hq1⟩)]
      calc ENNReal.ofReal (1 / q) *
            ∫⁻ B, (supLt L).indicator 1 (critPast ξ q B) ∂BouRabeeGwynne.realWienerLaw
          ≤ ENNReal.ofReal (1 / q) * ENNReal.ofReal (C * √q) := by
            gcongr
            exact lintegral_supLt_critPast_le hξ hq hL
        _ = h q := by
            rw [← ENNReal.ofReal_mul (by positivity), hhdef]
            congr 1
            rw [Real.rpow_neg hq.le, ← Real.sqrt_eq_rpow]
            have hs : √q * √q = q := Real.mul_self_sqrt hq.le
            have hs0 : 0 < √q := Real.sqrt_pos.2 hq
            field_simp
            linear_combination C * hs
    · refine le_trans ?_ le_add_self
      have h1 : ENNReal.ofReal (1 / q) ≤ 1 :=
        ENNReal.ofReal_le_one.2 ((div_le_one hq).2 (le_of_lt (not_le.1 hq1)))
      have h2 : ∫⁻ B, (supLt L).indicator 1 (critPast ξ q B) ∂BouRabeeGwynne.realWienerLaw ≤ 1 := by
        calc ∫⁻ B, (supLt L).indicator 1 (critPast ξ q B) ∂BouRabeeGwynne.realWienerLaw
            ≤ ∫⁻ _, 1 ∂BouRabeeGwynne.realWienerLaw :=
              lintegral_mono fun B => indicator_le_self (supLt L) (1 : C(ℝ≥0, ℝ) → ℝ≥0∞) _
          _ = 1 := by simp
      calc ENNReal.ofReal (1 / q) *
            ∫⁻ B, (supLt L).indicator 1 (critPast ξ q B) ∂BouRabeeGwynne.realWienerLaw ≤ 1 * 1 :=
            mul_le_mul' h1 h2
        _ = 1 := one_mul 1
  have hfin : ∫⁻ q, (Ioc (0 : ℝ) 1).indicator h q + 1 ∂(qLaw ξ) < ⊤ := by
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    refine ENNReal.add_lt_top.2 ⟨?_, ENNReal.one_lt_top⟩
    have hi : IntegrableOn (fun q : ℝ => C * q ^ (-(1 / 2 : ℝ))) (Ioc 0 1) :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by norm_num : (-1 : ℝ) < -(1 / 2))).1).const_mul C
    have hi' : ∫⁻ q in Ioc (0 : ℝ) 1, h q < ⊤ := hi.lintegral_lt_top
    rw [lintegral_qLaw ξ (hhm.indicator measurableSet_Ioc)]
    calc ∫⁻ q in Ioi 0, ENNReal.ofReal (2 / ξ ^ 2 * Real.exp (-(2 / ξ ^ 2 * q))) * (Ioc (0 : ℝ) 1).indicator h q
        ≤ ∫⁻ q, ENNReal.ofReal (2 / ξ ^ 2) * (Ioc (0 : ℝ) 1).indicator h q := by
          refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun q => ?_)
          by_cases hq : q ∈ Ioc (0 : ℝ) 1
          · gcongr
            refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
            have : 0 ≤ 2 / ξ ^ 2 * q := mul_nonneg (by positivity) hq.1.le
            linarith
          · simp [indicator_of_notMem hq]
      _ = ENNReal.ofReal (2 / ξ ^ 2) * ∫⁻ q in Ioc (0 : ℝ) 1, h q := by
          rw [lintegral_const_mul _ (hhm.indicator measurableSet_Ioc), lintegral_indicator measurableSet_Ioc]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hi'
  rw [critG, lintegral_critJ_mul hξ (measurable_one.indicator (measurableSet_supLt L))]
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hfin
  filter_upwards [ae_pos_qLaw hξ] with q hq using hbound q hq

/-- `G(L) < ∞` for every `L`. -/
theorem critG_ne_top {ξ : ℝ} (hξ : 0 < ξ) (L : ℝ) : critG ξ L ≠ ⊤ :=
  ne_top_of_le_ne_top (critG_lt_top hξ (lt_max_of_lt_right one_pos : (0 : ℝ) < max L 1)).ne
    (critG_mono ξ (le_max_left L 1))

end Marginal

/-! ### Positivity of `κ` (CD-R R3.3 (b)): a supermartingale maximal inequality

`Φ_q(a, v) = e^{ξ v}(1 + q a)⁻² + (ξ²/(2q))(1 + q a)⁻¹` has generator
`e^{ξ v} ∂_a Φ_q + ½ ∂²_v Φ_q = −2q e^{2ξ v}(1 + q a)⁻³ ≤ 0`, so `Φ_q(A_t(B), B_t)` is a nonnegative supermartingale
started at `1 + ξ²/(2q)` (InteractingSLE's localized Itô formula, as in R2a). Since `e^{ξ X_s} ≤ Φ_q(A_s, B_s)`,
`W(sup X ≥ L) ≤ (1 + ξ²/(2q)) e^{−ξ(L−1)}`; for `q ≥ 1` and `L` large this is `≤ 1/2`, whence `G(L) > 0`. -/

section Positivity

open LBMHigherDim.DMS CriticalCase.Prob

/-- `Φ_q(a, v) = e^{ξ v}(1 + q a)⁻² + (ξ²/(2q))(1 + q a)⁻¹`. -/
def supPhi (ξ q : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (ξ * p.2) * ((1 + q * p.1)⁻¹) ^ 2 + ξ ^ 2 / (2 * q) * (1 + q * p.1)⁻¹

/-- A globally continuous version of `Φ_q` (equal to it for `a, q ≥ 0`), used in the localizing path. -/
def supPhiC (ξ q : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (ξ * p.2) * ((max 1 (1 + q * p.1))⁻¹) ^ 2 + ξ ^ 2 / (2 * q) * (max 1 (1 + q * p.1))⁻¹

/-- The open set `{1 + q a > 0}` where `Φ_q` is smooth. -/
def supU (q : ℝ) : Set (ℝ × ℝ) := {p | 0 < 1 + q * p.1}

variable {ξ q : ℝ}

theorem isOpen_supU : IsOpen (supU q) :=
  isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_fst))

theorem mem_supU (hq : 0 ≤ q) {p : ℝ × ℝ} (hp : 0 ≤ p.1) : p ∈ supU q := by
  show 0 < 1 + q * p.1
  have := mul_nonneg hq hp
  linarith

theorem contDiffOn_supPhi : ContDiffOn ℝ 3 (supPhi ξ q) (supU q) := by
  have hD : ContDiff ℝ 3 fun p : ℝ × ℝ => 1 + q * p.1 := contDiff_const.add (contDiff_const.mul contDiff_fst)
  have hinv : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => (1 + q * p.1)⁻¹) (supU q) :=
    hD.contDiffOn.inv fun p hp => ne_of_gt hp
  have hexp : ContDiff ℝ 3 fun p : ℝ × ℝ => Real.exp (ξ * p.2) := (contDiff_const.mul contDiff_snd).exp
  exact (hexp.contDiffOn.mul (hinv.pow 2)).add (contDiffOn_const.mul hinv)

theorem continuous_supPhiC : Continuous (supPhiC ξ q) := by
  have hm : Continuous fun p : ℝ × ℝ => max 1 (1 + q * p.1) :=
    continuous_const.max (continuous_const.add (continuous_const.mul continuous_fst))
  have hi : Continuous fun p : ℝ × ℝ => (max 1 (1 + q * p.1))⁻¹ :=
    hm.inv₀ fun p => ne_of_gt (lt_of_lt_of_le one_pos (le_max_left _ _))
  exact ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul (hi.pow 2)).add
    (continuous_const.mul hi)

theorem supPhiC_eq (hq : 0 ≤ q) {a : ℝ} (ha : 0 ≤ a) (v : ℝ) : supPhiC ξ q (a, v) = supPhi ξ q (a, v) := by
  have : max 1 (1 + q * a) = 1 + q * a := max_eq_right (le_add_of_nonneg_right (mul_nonneg hq ha))
  simp only [supPhiC, supPhi, this]

theorem supPhi_nonneg (hq : 0 ≤ q) {a : ℝ} (ha : 0 ≤ a) (v : ℝ) : 0 ≤ supPhi ξ q (a, v) := by
  have h1 : 0 < (1 + q * a)⁻¹ := inv_pos.2 (mem_supU (p := (a, v)) hq ha)
  have h2 : 0 ≤ ξ ^ 2 / (2 * q) := div_nonneg (sq_nonneg ξ) (by linarith)
  exact add_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg h1.le 2)) (mul_nonneg h2 h1.le)

theorem supPhi_zero (ξ q : ℝ) : supPhi ξ q (0, 0) = 1 + ξ ^ 2 / (2 * q) := by
  simp [supPhi]

/-- `∂_a Φ_q = −2q e^{ξ v} u³ − (ξ²/2) u²`, `u = (1 + q a)⁻¹`. -/
theorem hasDerivAt_supPhi_fst (hq : 0 < q) {a v : ℝ} (ha : 0 < 1 + q * a) :
    HasDerivAt (fun s => supPhi ξ q (s, v))
      (-(2 * q * Real.exp (ξ * v) * ((1 + q * a)⁻¹) ^ 3) - ξ ^ 2 / 2 * ((1 + q * a)⁻¹) ^ 2) a := by
  have hD : HasDerivAt (fun s => 1 + q * s) (q * 1) a := ((hasDerivAt_id a).const_mul q).const_add 1
  have hu := hD.inv (ne_of_gt ha)
  have h := ((hu.pow 2).const_mul (Real.exp (ξ * v))).add (hu.const_mul (ξ ^ 2 / (2 * q)))
  refine h.congr_deriv ?_
  have hne : 1 + q * a ≠ 0 := ne_of_gt ha
  have hq0 : q ≠ 0 := ne_of_gt hq
  norm_num
  field_simp
  ring

/-- `∂_v Φ_q = ξ e^{ξ v} u²`. -/
theorem hasDerivAt_supPhi_snd (a v : ℝ) :
    HasDerivAt (fun r => supPhi ξ q (a, r)) (ξ * Real.exp (ξ * v) * ((1 + q * a)⁻¹) ^ 2) v := by
  have he : HasDerivAt (fun r => Real.exp (ξ * r)) (Real.exp (ξ * v) * (ξ * 1)) v :=
    ((hasDerivAt_id v).const_mul ξ).exp
  have h := (he.mul_const (((1 + q * a)⁻¹) ^ 2)).add_const (ξ ^ 2 / (2 * q) * (1 + q * a)⁻¹)
  refine h.congr_deriv ?_
  ring

/-- `∂²_v Φ_q = ξ² e^{ξ v} u²`. -/
theorem hasDerivAt_supPhi_snd_snd (a v : ℝ) :
    HasDerivAt (fun r => ξ * Real.exp (ξ * r) * ((1 + q * a)⁻¹) ^ 2)
      (ξ ^ 2 * Real.exp (ξ * v) * ((1 + q * a)⁻¹) ^ 2) v := by
  have he : HasDerivAt (fun r => Real.exp (ξ * r)) (Real.exp (ξ * v) * (ξ * 1)) v :=
    ((hasDerivAt_id v).const_mul ξ).exp
  have h := (he.const_mul ξ).mul_const (((1 + q * a)⁻¹) ^ 2)
  refine h.congr_deriv ?_
  ring

theorem differentiableAt_supPhi {p : ℝ × ℝ} (hp : p ∈ supU q) : DifferentiableAt ℝ (supPhi ξ q) p :=
  (contDiffOn_supPhi.contDiffAt (isOpen_supU.mem_nhds hp)).differentiableAt (by norm_num)

/-- **The generator**: `e^{ξ v} ∂_a Φ_q + ½ ∂²_v Φ_q = −2q e^{2ξ v}(1 + q a)⁻³`. -/
theorem itoGen_supPhi (hq : 0 < q) {p : ℝ × ℝ} (hp : p ∈ supU q) :
    InteractingSLE.Ito.itoGen (supPhi ξ q) p (Real.exp (ξ * p.2)) =
      -(2 * q * Real.exp (ξ * p.2) ^ 2 * ((1 + q * p.1)⁻¹) ^ 3) := by
  obtain ⟨a, v⟩ := p
  have hU : ∀ t : ℝ, ((a, t) : ℝ × ℝ) ∈ supU q := fun t => hp
  have h1 : InteractingSLE.Ito.partialFst (supPhi ξ q) (a, v) (Real.exp (ξ * v)) =
      Real.exp (ξ * v) *
        (-(2 * q * Real.exp (ξ * v) * ((1 + q * a)⁻¹) ^ 3) - ξ ^ 2 / 2 * ((1 + q * a)⁻¹) ^ 2) := by
    rw [InteractingSLE.Ito.partialFst_apply]
    have e : ((Real.exp (ξ * v), (0 : ℝ)) : ℝ × ℝ) = Real.exp (ξ * v) • ((1 : ℝ), (0 : ℝ)) := by simp
    rw [e, ContinuousLinearMap.map_smul, smul_eq_mul,
      fderiv_apply_one_zero (differentiableAt_supPhi hp) (hasDerivAt_supPhi_fst hq hp)]
  have hC : ContDiffAt ℝ 3 (supPhi ξ q) (a, v) := contDiffOn_supPhi.contDiffAt (isOpen_supU.mem_nhds hp)
  have hc : DifferentiableAt ℝ (fderiv ℝ (supPhi ξ q)) (a, v) :=
    (hC.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hev : HasFDerivAt (fun p => fderiv ℝ (supPhi ξ q) p ((0 : ℝ), (1 : ℝ)))
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ (supPhi ξ q)) (a, v)))
      (a, v) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (a, v) hc.hasFDerivAt
  have hcurve : HasDerivAt (fun t : ℝ => ((a, t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) v :=
    (hasDerivAt_const v a).prodMk (hasDerivAt_id v)
  have h2a := hev.comp_hasDerivAt v hcurve
  have hfun : ((fun p => fderiv ℝ (supPhi ξ q) p ((0 : ℝ), (1 : ℝ))) ∘ fun t : ℝ => ((a, t) : ℝ × ℝ)) =
      fun t => ξ * Real.exp (ξ * t) * ((1 + q * a)⁻¹) ^ 2 := by
    funext t
    exact fderiv_apply_zero_one (differentiableAt_supPhi (hU t)) (hasDerivAt_supPhi_snd a t)
  rw [hfun] at h2a
  have h2 := h2a.unique (hasDerivAt_supPhi_snd_snd a v)
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.apply_apply] at h2
  unfold InteractingSLE.Ito.itoGen InteractingSLE.Ito.partialSndSnd
  rw [h1, h2]
  ring

theorem itoGen_supPhi_nonpos (hq : 0 < q) {p : ℝ × ℝ} (hp : p ∈ supU q) :
    InteractingSLE.Ito.itoGen (supPhi ξ q) p (Real.exp (ξ * p.2)) ≤ 0 := by
  rw [itoGen_supPhi hq hp, neg_nonpos]
  have : 0 < (1 + q * p.1)⁻¹ := inv_pos.2 hp
  positivity

/-- `min(n − |v|, n − a, λ − Φ_q(a, v))`. -/
def supLocFun (ξ q lam : ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  min (min ((n : ℝ) - |p.2|) ((n : ℝ) - p.1)) (lam - supPhiC ξ q p)

theorem continuous_supLocFun (lam : ℝ) (n : ℕ) : Continuous (supLocFun ξ q lam n) := by
  unfold supLocFun
  exact ((continuous_const.sub (continuous_abs.comp continuous_snd)).min
    (continuous_const.sub continuous_fst)).min (continuous_const.sub continuous_supPhiC)

/-- The localizing path `u ↦ supLocFun(A_u(V), V_u)`, `V = w − w₀`. -/
def supLoc (ξ q lam : ℝ) (n : ℕ) (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun u => supLocFun ξ q lam n (fwdA ξ (zpath w) u, zpath w u),
    (continuous_supLocFun lam n).comp
      (((continuous_fwdA ξ (zpath w)).comp NNReal.continuous_coe).prodMk (zpath w).continuous)⟩

@[simp] theorem supLoc_apply (ξ q lam : ℝ) (n : ℕ) (w : C(ℝ≥0, ℝ)) (u : ℝ≥0) :
    supLoc ξ q lam n w u = supLocFun ξ q lam n (fwdA ξ (zpath w) u, zpath w u) := rfl

/-- The first time the localizing path is `≤ 0`. -/
def supHit (ξ q lam : ℝ) (n : ℕ) (w : C(ℝ≥0, ℝ)) : ℝ≥0∞ :=
  hitLeAfter (supLoc ξ q lam n) 0 (fun _ => ((0 : ℝ≥0) : ℝ≥0∞)) w

/-- `σ = t ∧ supHit`. -/
def supStop (ξ q lam : ℝ) (n t : ℕ) (w : C(ℝ≥0, ℝ)) : ℝ≥0 := (min (t : ℝ≥0∞) (supHit ξ q lam n w)).toNNReal

variable {lam : ℝ} {n t : ℕ}

theorem coe_supStop (w : C(ℝ≥0, ℝ)) :
    ((supStop ξ q lam n t w : ℝ≥0) : ℝ≥0∞) = min (t : ℝ≥0∞) (supHit ξ q lam n w) :=
  ENNReal.coe_toNNReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top t) (min_le_left _ _))

theorem supStop_le (w : C(ℝ≥0, ℝ)) : supStop ξ q lam n t w ≤ t := by
  have h := coe_supStop (ξ := ξ) (q := q) (lam := lam) (n := n) (t := t) w
  have h2 : ((supStop ξ q lam n t w : ℝ≥0) : ℝ≥0∞) ≤ ((t : ℝ≥0) : ℝ≥0∞) := by
    rw [h]; exact (min_le_left _ _).trans (by simp)
  exact_mod_cast h2

theorem supStop_le_supHit (w : C(ℝ≥0, ℝ)) :
    ((supStop ξ q lam n t w : ℝ≥0) : ℝ≥0∞) ≤ supHit ξ q lam n w := by
  rw [coe_supStop]; exact min_le_right _ _

theorem isAdaptedPath_supLoc : IsAdaptedPath (supLoc ξ q lam n) := fun u => by
  have hz : Measurable[realFilt u] fun w : C(ℝ≥0, ℝ) => zpath w u :=
    (measurable_eval_realFilt le_rfl).comp (measurable_zpath_realFilt u)
  have hA : Measurable[realFilt u] fun w : C(ℝ≥0, ℝ) => fwdA ξ (zpath w) u :=
    (measurable_fwdA_realFilt ξ u).comp (measurable_zpath_realFilt u)
  exact (continuous_supLocFun lam n).measurable.comp (hA.prodMk hz)

theorem isStoppingTime_supStop :
    IsStoppingTime realFilt fun w => ((supStop ξ q lam n t w : ℝ≥0) : WithTop ℝ≥0) := by
  have h1 := isStoppingTime_hitLeAfter (isAdaptedPath_supLoc (ξ := ξ) (q := q) (lam := lam) (n := n)) 0
    (isStoppingTime_const realFilt (0 : ℝ≥0))
  have h2 := (isStoppingTime_const realFilt (t : ℝ≥0)).min h1
  convert h2 using 1
  funext w
  exact coe_supStop w

theorem supLoc_zero (hq : 0 ≤ q) (hlam : 1 + ξ ^ 2 / (2 * q) ≤ lam) (w : C(ℝ≥0, ℝ)) :
    0 ≤ supLoc ξ q lam n w 0 := by
  have h0 : supPhiC ξ q (0, 0) = 1 + ξ ^ 2 / (2 * q) := by
    rw [supPhiC_eq hq le_rfl, supPhi_zero]
  simp only [supLoc_apply, zpath_zero, NNReal.coe_zero, fwdA_zero, supLocFun, abs_zero, sub_zero, h0]
  exact le_min (le_min (Nat.cast_nonneg n) (Nat.cast_nonneg n)) (by linarith)

/-- Up to the hitting time, the localizing path is nonnegative. -/
theorem supLoc_nonneg (hq : 0 ≤ q) (hlam : 1 + ξ ^ 2 / (2 * q) ≤ lam) {w : C(ℝ≥0, ℝ)} {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) ≤ supHit ξ q lam n w) : 0 ≤ supLoc ξ q lam n w s := by
  by_contra hneg
  rw [not_le] at hneg
  have h0 := supLoc_zero (n := n) hq hlam w
  obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' (zero_le : (0 : ℝ≥0) ≤ s)
    ((supLoc ξ q lam n w).continuous.continuousOn) ⟨hneg.le, h0⟩
  have hus : u ≠ s := fun h => by rw [h] at hu0; linarith
  have hlt : u < s := lt_of_le_of_ne hu.2 hus
  have hle : supHit ξ q lam n w ≤ u := hitLeAfter_le (by simp) hu0.le
  have : (s : ℝ≥0∞) ≤ u := hs.trans hle
  exact absurd (ENNReal.coe_le_coe.1 this) (not_le.2 hlt)

theorem abs_zpath_le_of_supHit (hq : 0 ≤ q) (hlam : 1 + ξ ^ 2 / (2 * q) ≤ lam) {w : C(ℝ≥0, ℝ)} {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) ≤ supHit ξ q lam n w) : |zpath w s| ≤ n := by
  have h := supLoc_nonneg hq hlam hs
  simp only [supLoc_apply, supLocFun] at h
  have := (le_min_iff.1 (le_min_iff.1 h).1).1
  linarith

theorem fwdA_le_of_supHit (hq : 0 ≤ q) (hlam : 1 + ξ ^ 2 / (2 * q) ≤ lam) {w : C(ℝ≥0, ℝ)} {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) ≤ supHit ξ q lam n w) : fwdA ξ (zpath w) s ≤ n := by
  have h := supLoc_nonneg hq hlam hs
  simp only [supLoc_apply, supLocFun] at h
  have := (le_min_iff.1 (le_min_iff.1 h).1).2
  linarith

/-- **Optional stopping for the supermartingale**: there is an integrable `M ≥ Φ_q(A_σ, V_σ)` with
`E M = Φ_q(0, 0) = 1 + ξ²/(2q)` (`M` is the localized Itô martingale at time `t`; the generator is `≤ 0`). -/
theorem exists_supPhi_supStop_le (hξ : 0 < ξ) (hq : 0 < q) (hlam : 1 + ξ ^ 2 / (2 * q) ≤ lam) (n t : ℕ) :
    ∃ M : C(ℝ≥0, ℝ) → ℝ, Integrable M BouRabeeGwynne.realWienerLaw ∧
      ∫ w, M w ∂BouRabeeGwynne.realWienerLaw = 1 + ξ ^ 2 / (2 * q) ∧
      ∀ w, supPhi ξ q (fwdA ξ (zpath w) (supStop ξ q lam n t w), zpath w (supStop ξ q lam n t w)) ≤ M w := by
  set Φ := supPhi ξ q with hΦ
  set σ : C(ℝ≥0, ℝ) → ℝ≥0 := supStop ξ q lam n t with hσdef
  set Λ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun s w => fwdA ξ (zpath w) s with hΛdef
  set lamf : ℝ → C(ℝ≥0, ℝ) → ℝ := fun s w => Real.exp (ξ * zpath w s.toNNReal) with hlamdef
  set Kc : Set (ℝ × ℝ) := Icc 0 (n : ℝ) ×ˢ Icc (-(n : ℝ)) n with hKcdef
  have hKc : IsCompact Kc := isCompact_Icc.prod isCompact_Icc
  have hKU : Kc ⊆ supU q := fun p hp => mem_supU hq.le hp.1.1
  have hσle : ∀ w (s : ℝ≥0), s ≤ σ w → (s : ℝ≥0∞) ≤ supHit ξ q lam n w := fun w s hs =>
    (ENNReal.coe_le_coe.2 hs).trans (supStop_le_supHit w)
  have hK : ∀ w (s : ℝ≥0), s ≤ σ w → (Λ s w, zeroBM s w) ∈ Kc := by
    intro w s hs
    refine ⟨⟨fwdA_nonneg ξ _ s.2, fwdA_le_of_supHit hq.le hlam (hσle w s hs)⟩, ?_⟩
    exact abs_le.1 (abs_zpath_le_of_supHit hq.le hlam (hσle w s hs))
  have hσ := isStoppingTime_supStop (ξ := ξ) (q := q) (lam := lam) (n := n) (t := t)
  have hΛm : ∀ s, Measurable[realFilt s] fun w => Λ (min s (σ w)) w := by
    intro s
    have hu : StronglyAdapted realFilt Λ := fun s =>
      ((measurable_fwdA_realFilt ξ s).comp (measurable_zpath_realFilt s)).stronglyMeasurable
    have hcont : ∀ w, Continuous fun s : ℝ≥0 => Λ s w := fun w =>
      (continuous_fwdA ξ (zpath w)).comp NNReal.continuous_coe
    have h := ((hu.stoppedProcess hcont hσ) s).measurable
    convert h using 1
    funext w
    simp only [stoppedProcess, ← WithTop.coe_min]
    rfl
  have hlamI : ∀ w, IntervalIntegrable (lamf · w) volume 0 (σ w) := fun w =>
    (continuous_expFwd ξ (zpath w)).intervalIntegrable _ _
  have hΛ : ∀ w (s : ℝ≥0), s ≤ σ w → Λ s w = Λ 0 w + ∫ r in (0 : ℝ)..s, lamf r w := by
    intro w s _
    simp only [hΛdef, hlamdef, NNReal.coe_zero, fwdA_zero, zero_add]
    rfl
  have hKb : ∀ w, ∫ r in (0 : ℝ)..(σ w), ‖lamf r w‖ ≤ t * Real.exp (ξ * n) := by
    intro w
    have hb : ∀ r ∈ Icc (0 : ℝ) (σ w), ‖lamf r w‖ ≤ Real.exp (ξ * n) := by
      intro r hr
      have hr' : r.toNNReal ≤ σ w := Real.toNNReal_le_iff_le_coe.2 hr.2
      have h1 := abs_zpath_le_of_supHit hq.le hlam (hσle w _ hr')
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1) hξ.le)
    calc ∫ r in (0 : ℝ)..(σ w), ‖lamf r w‖ ≤ ∫ r in (0 : ℝ)..(σ w), Real.exp (ξ * n) :=
          intervalIntegral.integral_mono_on (σ w).2 (hlamI w).norm intervalIntegrable_const hb
      _ = (σ w) * Real.exp (ξ * n) := by simp
      _ ≤ t * Real.exp (ξ * n) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact_mod_cast supStop_le w
  have hM : Martingale (fun s w => Φ (Λ (min s (σ w)) w, zeroBM (min s (σ w)) w) -
      ∫ r in (0 : ℝ)..(min s (σ w) : ℝ≥0), InteractingSLE.Ito.itoGen Φ (Λ r.toNNReal w, zeroBM r.toNNReal w)
        (lamf r w)) realFilt BouRabeeGwynne.realWienerLaw :=
    InteractingSLE.Ito.martingale_itoLocalized isFilteredBrownianReal_zeroBM
      (fun w => (zpath w).continuous) isOpen_supU contDiffOn_supPhi hKc hKU hσ hΛm hlamI hΛ hKb hK
  have hgen : ∀ w, ∫ r in (0 : ℝ)..(σ w : ℝ), InteractingSLE.Ito.itoGen Φ
      (Λ r.toNNReal w, zeroBM r.toNNReal w) (lamf r w) ≤ 0 := by
    intro w
    have h0 : ∀ r ∈ Icc (0 : ℝ) (σ w), 0 ≤ -InteractingSLE.Ito.itoGen Φ
        (Λ r.toNNReal w, zeroBM r.toNNReal w) (lamf r w) := by
      intro r hr
      have hr' : r.toNNReal ≤ σ w := Real.toNNReal_le_iff_le_coe.2 hr.2
      exact neg_nonneg.2 (itoGen_supPhi_nonpos hq (hKU (hK w _ hr')))
    have h := intervalIntegral.integral_nonneg (μ := volume) (NNReal.coe_nonneg (σ w)) h0
    rw [intervalIntegral.integral_neg] at h
    linarith
  have hF0 : ∀ w, (Φ (Λ (min (0 : ℝ≥0) (σ w)) w, zeroBM (min (0 : ℝ≥0) (σ w)) w) -
      ∫ r in (0 : ℝ)..(min (0 : ℝ≥0) (σ w) : ℝ≥0), InteractingSLE.Ito.itoGen Φ
        (Λ r.toNNReal w, zeroBM r.toNNReal w) (lamf r w)) = 1 + ξ ^ 2 / (2 * q) := by
    intro w
    simp only [zero_le, min_eq_left, NNReal.coe_zero, intervalIntegral.integral_same, sub_zero, hΛdef,
      fwdA_zero, zeroBM, zpath_zero, hΦ, supPhi_zero]
  refine ⟨fun w => Φ (Λ (min (t : ℝ≥0) (σ w)) w, zeroBM (min (t : ℝ≥0) (σ w)) w) -
      ∫ r in (0 : ℝ)..(min (t : ℝ≥0) (σ w) : ℝ≥0), InteractingSLE.Ito.itoGen Φ
        (Λ r.toNNReal w, zeroBM r.toNNReal w) (lamf r w), hM.integrable t, ?_, fun w => ?_⟩
  · have hint := hM.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ t) MeasurableSet.univ
    simp only [Measure.restrict_univ] at hint
    rw [← hint, integral_congr_ae (Eventually.of_forall hF0)]
    simp
  · have hmin : min (t : ℝ≥0) (σ w) = σ w := min_eq_right (supStop_le w)
    show Φ (Λ (σ w) w, zeroBM (σ w) w) ≤ Φ (Λ (min (t : ℝ≥0) (σ w)) w, zeroBM (min (t : ℝ≥0) (σ w)) w) -
      ∫ r in (0 : ℝ)..(min (t : ℝ≥0) (σ w) : ℝ≥0), InteractingSLE.Ito.itoGen Φ
        (Λ r.toNNReal w, zeroBM r.toNNReal w) (lamf r w)
    rw [hmin]
    have := hgen w
    linarith

/-- The localized event `{Φ_q ≥ λ before t} ∩ {|V|, A < n on [0, t]}`. -/
def supH (ξ q lam : ℝ) (t n : ℕ) : Set C(ℝ≥0, ℝ) :=
  {w | (∃ u ≤ (t : ℝ≥0), lam ≤ supPhi ξ q (fwdA ξ (zpath w) u, zpath w u)) ∧
    ∀ u ≤ (t : ℝ≥0), |zpath w u| < n ∧ fwdA ξ (zpath w) u < n}

/-- The event `{Φ_q ≥ λ before t}`. -/
def supE (ξ q lam : ℝ) (t : ℕ) : Set C(ℝ≥0, ℝ) :=
  {w | ∃ u ≤ (t : ℝ≥0), lam ≤ supPhi ξ q (fwdA ξ (zpath w) u, zpath w u)}

/-- Maximal inequality on the localized event (Markov at `σ`). -/
theorem measure_supH_le (hξ : 0 < ξ) (hq : 0 < q) (hlam : 1 + ξ ^ 2 / (2 * q) ≤ lam) (n t : ℕ) :
    BouRabeeGwynne.realWienerLaw (supH ξ q lam t n) ≤ ENNReal.ofReal ((1 + ξ ^ 2 / (2 * q)) / lam) := by
  have hc : 0 ≤ ξ ^ 2 / (2 * q) := div_nonneg (sq_nonneg ξ) (by linarith)
  have hlam0 : 0 < lam := by linarith
  obtain ⟨M, hMi, hMint, hMle⟩ := exists_supPhi_supStop_le hξ hq hlam n t
  have hMnn : ∀ w, 0 ≤ M w := fun w =>
    (supPhi_nonneg hq.le (fwdA_nonneg ξ _ (supStop ξ q lam n t w).2) _).trans (hMle w)
  have hsub : supH ξ q lam t n ⊆ {w | 1 ≤ ENNReal.ofReal (M w / lam)} := by
    rintro w ⟨⟨u₀, hu₀t, hu₀⟩, hb⟩
    have hloc : supLoc ξ q lam n w u₀ ≤ 0 := by
      rw [supLoc_apply, supLocFun, supPhiC_eq hq.le (fwdA_nonneg ξ _ u₀.coe_nonneg)]
      exact (min_le_right _ _).trans (sub_nonpos.2 hu₀)
    have hhit : supHit ξ q lam n w ≤ u₀ := hitLeAfter_le (by simp) hloc
    have hne : supHit ξ q lam n w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hhit
    have hspec := (hitLeAfter_spec hne).2
    set τ := (supHit ξ q lam n w).toNNReal with hτ
    have hτu : τ ≤ u₀ := by
      have := ENNReal.toNNReal_mono ENNReal.coe_ne_top hhit
      simpa using this
    have hut : (u₀ : ℝ≥0∞) ≤ (t : ℝ≥0∞) := by exact_mod_cast hu₀t
    have hσ : supStop ξ q lam n t w = τ := by
      rw [supStop, min_eq_right (hhit.trans hut)]
    obtain ⟨hV, hA⟩ := hb τ (hτu.trans hu₀t)
    have hΦ : lam ≤ supPhi ξ q (fwdA ξ (zpath w) τ, zpath w τ) := by
      have h : supLocFun ξ q lam n (fwdA ξ (zpath w) τ, zpath w τ) ≤ 0 := hspec
      rw [supLocFun, supPhiC_eq hq.le (fwdA_nonneg ξ _ τ.coe_nonneg)] at h
      rcases min_le_iff.1 h with h' | h'
      · rcases min_le_iff.1 h' with h'' | h'' <;> (try simp only at h'') <;> linarith
      · linarith
    have h1 := hMle w
    rw [hσ] at h1
    rw [mem_ofPred_eq, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((one_le_div hlam0).2 (hΦ.trans h1))
  calc BouRabeeGwynne.realWienerLaw (supH ξ q lam t n)
      ≤ BouRabeeGwynne.realWienerLaw {w | 1 ≤ ENNReal.ofReal (M w / lam)} := measure_mono hsub
    _ = 1 * BouRabeeGwynne.realWienerLaw {w | 1 ≤ ENNReal.ofReal (M w / lam)} := (one_mul _).symm
    _ ≤ ∫⁻ w, ENNReal.ofReal (M w / lam) ∂BouRabeeGwynne.realWienerLaw :=
        mul_meas_ge_le_lintegral₀ (hMi.div_const lam).aemeasurable.ennreal_ofReal 1
    _ = ENNReal.ofReal (∫ w, M w / lam ∂BouRabeeGwynne.realWienerLaw) :=
        (ofReal_integral_eq_lintegral_ofReal (hMi.div_const lam)
          (Eventually.of_forall fun w => div_nonneg (hMnn w) hlam0.le)).symm
    _ = ENNReal.ofReal ((1 + ξ ^ 2 / (2 * q)) / lam) := by rw [integral_div, hMint]

/-- Maximal inequality up to time `t` (`n → ∞`). -/
theorem measure_supE_le (hξ : 0 < ξ) (hq : 0 < q) (hlam : 1 + ξ ^ 2 / (2 * q) ≤ lam) (t : ℕ) :
    BouRabeeGwynne.realWienerLaw (supE ξ q lam t) ≤ ENNReal.ofReal ((1 + ξ ^ 2 / (2 * q)) / lam) := by
  have hmono : Monotone (supH ξ q lam t) := by
    intro n n' hnn' w hw
    simp only [supH, mem_ofPred_eq] at hw ⊢
    have : (n : ℝ) ≤ n' := by exact_mod_cast hnn'
    exact ⟨hw.1, fun u hu => ⟨(hw.2 u hu).1.trans_le this, (hw.2 u hu).2.trans_le this⟩⟩
  have hU : supE ξ q lam t = ⋃ n, supH ξ q lam t n := by
    ext w
    simp only [mem_iUnion, supE, supH, mem_ofPred_eq]
    constructor
    · intro h
      obtain ⟨u₀, -, hmax⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := (t : ℝ≥0))).exists_isMaxOn
        (nonempty_Icc.2 zero_le)
        ((continuous_abs.comp (zpath w).continuous).add
          ((continuous_fwdA ξ (zpath w)).comp NNReal.continuous_coe)).continuousOn
      obtain ⟨N, hN⟩ := exists_nat_gt (|zpath w u₀| + fwdA ξ (zpath w) u₀)
      refine ⟨N, h, fun u hu => ?_⟩
      have hu' : |zpath w u| + fwdA ξ (zpath w) u ≤ |zpath w u₀| + fwdA ξ (zpath w) u₀ := hmax ⟨zero_le, hu⟩
      have h1 := fwdA_nonneg ξ (zpath w) u.coe_nonneg
      have h2 := abs_nonneg (zpath w u)
      constructor <;> linarith
    · rintro ⟨n, h, -⟩
      exact h
  rw [hU, hmono.measure_iUnion]
  exact iSup_le fun n => measure_supH_le hξ hq hlam n t

/-- **The supermartingale maximal inequality**: `W(∃ u, Φ_q(A_u, V_u) ≥ λ) ≤ (1 + ξ²/(2q))/λ` (`t → ∞`). -/
theorem measure_supPhi_le (hξ : 0 < ξ) (hq : 0 < q) (hlam : 1 + ξ ^ 2 / (2 * q) ≤ lam) :
    BouRabeeGwynne.realWienerLaw {w | ∃ u : ℝ≥0, lam ≤ supPhi ξ q (fwdA ξ (zpath w) u, zpath w u)} ≤
      ENNReal.ofReal ((1 + ξ ^ 2 / (2 * q)) / lam) := by
  have hmono : Monotone (supE ξ q lam) := by
    intro t t' htt' w hw
    simp only [supE, mem_ofPred_eq] at hw ⊢
    obtain ⟨u, hu, h⟩ := hw
    exact ⟨u, hu.trans (by exact_mod_cast htt'), h⟩
  have hU : {w | ∃ u : ℝ≥0, lam ≤ supPhi ξ q (fwdA ξ (zpath w) u, zpath w u)} = ⋃ t, supE ξ q lam t := by
    ext w
    simp only [mem_iUnion, supE, mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨t, ht⟩ := exists_nat_ge u
      exact ⟨t, u, ht, hu⟩
    · rintro ⟨t, u, -, hu⟩
      exact ⟨u, hu⟩
  rw [hU, hmono.measure_iUnion]
  exact iSup_le fun t => measure_supE_le hξ hq hlam t

/-- `e^{ξ X_s} ≤ Φ_q(A_s(B), B_s)`. -/
theorem exp_critPast_le_supPhi (hξ : 0 < ξ) (hq : 0 < q) (B : C(ℝ≥0, ℝ)) (s : ℝ≥0) :
    Real.exp (ξ * critPast ξ q B s) ≤ supPhi ξ q (fwdA ξ B s, B s) := by
  have h1 : 0 < (1 + q * fwdA ξ B s)⁻¹ := inv_pos.2 (one_add_mul_fwdA_pos hq.le B s.2)
  have h2 : 0 ≤ ξ ^ 2 / (2 * q) * (1 + q * fwdA ξ B s)⁻¹ :=
    mul_nonneg (div_nonneg (sq_nonneg ξ) (by linarith)) h1.le
  rw [exp_critPast hξ hq.le]
  simp only [supPhi]
  rw [div_eq_mul_inv, inv_pow]
  linarith

/-- **`W(sup X^{q,B} ≥ L) ≤ (1 + ξ²/(2q)) e^{−ξ(L−1)}`** (CD-R R3.3 (b), supermartingale form). -/
theorem measure_not_supLt_le (hξ : 0 < ξ) (hq : 0 < q) {L : ℝ}
    (hL : 1 + ξ ^ 2 / (2 * q) ≤ Real.exp (ξ * (L - 1))) :
    BouRabeeGwynne.realWienerLaw {B | critPast ξ q B ∉ supLt L} ≤
      ENNReal.ofReal ((1 + ξ ^ 2 / (2 * q)) / Real.exp (ξ * (L - 1))) := by
  refine le_trans (measure_mono_ae ?_) (measure_supPhi_le hξ hq hL)
  filter_upwards [LBMHigherDim.DMS.ae_realWiener_zero] with B hB0 hB
  have hB' : critPast ξ q B ∉ supLt L := hB
  have hz : zpath B = B := zpath_of_zero hB0
  obtain ⟨s, hs⟩ : ∃ s, L - 1 < critPast ξ q B s := by
    by_contra hc
    push Not at hc
    exact hB' ⟨L - 1, by linarith, hc⟩
  show ∃ u : ℝ≥0, Real.exp (ξ * (L - 1)) ≤ supPhi ξ q (fwdA ξ (zpath B) u, zpath B u)
  refine ⟨s, ?_⟩
  rw [hz]
  exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.le hξ.le)).trans (exp_critPast_le_supPhi hξ hq B s)

/-- For `q ≥ 1` and `e^{ξ(L−1)} ≥ 2(1 + ξ²/2)`: `W(sup X^{q,B} < L) ≥ 1/2`. -/
theorem half_le_lintegral_supLt (hξ : 0 < ξ) (hq : 1 ≤ q) {L : ℝ}
    (hL : 2 * (1 + ξ ^ 2 / 2) ≤ Real.exp (ξ * (L - 1))) :
    ENNReal.ofReal (1 / 2) ≤
      ∫⁻ B, (supLt L).indicator 1 (critPast ξ q B) ∂BouRabeeGwynne.realWienerLaw := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hΦ : 1 + ξ ^ 2 / (2 * q) ≤ 1 + ξ ^ 2 / 2 := by
    have : ξ ^ 2 / (2 * q) ≤ ξ ^ 2 / 2 :=
      div_le_div_of_nonneg_left (sq_nonneg ξ) two_pos (by linarith)
    linarith
  have hexp := Real.exp_pos (ξ * (L - 1))
  have hpos : 0 ≤ ξ ^ 2 / (2 * q) := div_nonneg (sq_nonneg ξ) (by linarith)
  have hlam : 1 + ξ ^ 2 / (2 * q) ≤ Real.exp (ξ * (L - 1)) := by nlinarith
  set S : Set C(ℝ≥0, ℝ) := {B | critPast ξ q B ∈ supLt L} with hSdef
  have hS : MeasurableSet S :=
    ((measurable_critPast ξ).comp (measurable_const.prodMk measurable_id)) (measurableSet_supLt L)
  have hint : ∫⁻ B, (supLt L).indicator 1 (critPast ξ q B) ∂BouRabeeGwynne.realWienerLaw =
      BouRabeeGwynne.realWienerLaw S := by
    rw [← lintegral_indicator_one hS]
    rfl
  have hc : BouRabeeGwynne.realWienerLaw Sᶜ ≤ ENNReal.ofReal (1 / 2) := by
    refine (measure_not_supLt_le hξ hq0 hlam).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_iff₀ hexp]
    linarith
  have htot := measure_add_measure_compl (μ := BouRabeeGwynne.realWienerLaw) hS
  rw [measure_univ] at htot
  rw [hint]
  have h2 : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  refine ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal (1 / 2)) ENNReal.ofReal_ne_top ?_
  calc ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := h2
    _ = BouRabeeGwynne.realWienerLaw S + BouRabeeGwynne.realWienerLaw Sᶜ := htot.symm
    _ ≤ BouRabeeGwynne.realWienerLaw S + ENNReal.ofReal (1 / 2) := by gcongr

/-- **Positivity** (CD-R R3.3 (b)): `G(L) > 0` for some `L > 0`. -/
theorem exists_critG_pos (hξ : 0 < ξ) : ∃ L : ℝ, 0 < L ∧ 0 < critG ξ L := by
  have := isProbabilityMeasure_qLaw hξ
  set L : ℝ := 1 + Real.log (2 * (1 + ξ ^ 2 / 2)) / ξ with hLdef
  have hlog : 0 < Real.log (2 * (1 + ξ ^ 2 / 2)) := Real.log_pos (by nlinarith [sq_nonneg ξ])
  have hL0 : 0 < L := by positivity
  have hL : 2 * (1 + ξ ^ 2 / 2) ≤ Real.exp (ξ * (L - 1)) := by
    rw [hLdef, add_sub_cancel_left, mul_div_cancel₀ _ (ne_of_gt hξ), Real.exp_log (by positivity)]
  refine ⟨L, hL0, ?_⟩
  set g : ℝ → ℝ≥0∞ := (Ioi (1 : ℝ)).indicator (fun q => ENNReal.ofReal (1 / q) * ENNReal.ofReal (1 / 2)) with hg
  have hgm : Measurable g :=
    ((ENNReal.measurable_ofReal.comp (measurable_const.div measurable_id)).mul measurable_const).indicator
      measurableSet_Ioi
  have hle : ∫⁻ q, g q ∂(qLaw ξ) ≤ critG ξ L := by
    rw [critG, lintegral_critJ_mul hξ (measurable_one.indicator (measurableSet_supLt L))]
    refine lintegral_mono fun q => ?_
    by_cases hq : q ∈ Ioi (1 : ℝ)
    · rw [hg, indicator_of_mem hq]
      gcongr
      exact half_le_lintegral_supLt hξ (le_of_lt hq) hL
    · rw [hg, indicator_of_notMem hq]
      exact zero_le
  refine lt_of_lt_of_le ?_ hle
  rw [lintegral_pos_iff_support hgm]
  have hsupp : Ioi (1 : ℝ) ⊆ Function.support g := by
    intro q hq
    have hq0 : 0 < q := lt_trans one_pos hq
    rw [Function.mem_support, hg, indicator_of_mem hq]
    exact mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' (ENNReal.ofReal_pos.2 (by norm_num)).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsupp)
  have hr : (0 : ℝ) < 2 / ξ ^ 2 := by positivity
  have hIic : qLaw ξ (Iic 1) = ENNReal.ofReal (1 - Real.exp (-(2 / ξ ^ 2 * 1))) := by
    rw [← ofReal_cdf, qLaw, cdf_expMeasure_eq hr]
    simp
  rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, hIic]
  refine tsub_pos_of_lt ?_
  rw [ENNReal.ofReal_lt_one]
  have := Real.exp_pos (-(2 / ξ ^ 2 * 1))
  linarith

end Positivity

end Linear

/-! ### The headline (conditional on R3b) -/

section Headline

open Linear MinkowskiContent.Killed

/-- `G(L) = G(1) L` for `L > 0` (linearity, under the R3b headline). -/
theorem Linear.critG_eq_mul_of
    (hR3b : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ (s : ℝ) {f : envSpace d → ℝ≥0∞}, Measurable f →
        ∫⁻ ω, ENNReal.ofReal (jInt ξ ω 0) * f (envFlow s ω) ∂(critLaw d ξ μG) =
          ∫⁻ ω, ENNReal.ofReal (jInt ξ ω 0) * f ω ∂(critLaw d ξ μG))
    {ξ : ℝ} (hξ : 0 < ξ) {L : ℝ} (hL : 0 < L) : critG ξ L = critG ξ 1 * ENNReal.ofReal L :=
  harmonic_linear (critG_ne_top hξ) (fun _ hL' _ hT => critG_eq_killed hR3b hξ hL' hT) hL

/-- `0 < G(1) < ∞` (under the R3b headline). -/
theorem Linear.critG_one_pos_of
    (hR3b : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ (s : ℝ) {f : envSpace d → ℝ≥0∞}, Measurable f →
        ∫⁻ ω, ENNReal.ofReal (jInt ξ ω 0) * f (envFlow s ω) ∂(critLaw d ξ μG) =
          ∫⁻ ω, ENNReal.ofReal (jInt ξ ω 0) * f ω ∂(critLaw d ξ μG))
    {ξ : ℝ} (hξ : 0 < ξ) : 0 < (critG ξ 1).toReal := by
  obtain ⟨L₀, hL₀, hpos⟩ := exists_critG_pos hξ
  refine ENNReal.toReal_pos (fun h0 => ?_) (critG_ne_top hξ 1)
  rw [Linear.critG_eq_mul_of hR3b hξ hL₀, h0, zero_mul] at hpos
  exact lt_irrefl _ hpos

/-- **CD-R Proposition R3.2, Lemma 7.1's identity `N(M < L) = κ L`** (conditional form; packet P-CD-R3c).
For `ξ > 0` there is `κ > 0` with `E_{P_*⁻}[J · 1{sup X < L}] = κ L` for every `L ≥ 0` (`J = ∫_0^∞ e^{ξ X_s} ds`).
The extra hypothesis `hR3b` is the headline of R3b (`CriticalCase.CD.Radial.lintegral_envFlow_critN`, the
`J`-weighted stationarity of `P_*`); R2b's headline is not used by this route. `κ = G(1)`
(`(Linear.critG ξ 1).toReal`). -/
theorem exists_critN_sup_lt_eq_of
    (hR3b : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ (s : ℝ) {f : envSpace d → ℝ≥0∞}, Measurable f →
        ∫⁻ ω, ENNReal.ofReal (jInt ξ ω 0) * f (envFlow s ω) ∂(critLaw d ξ μG) =
          ∫⁻ ω, ENNReal.ofReal (jInt ξ ω 0) * f ω ∂(critLaw d ξ μG))
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ L : ℝ, 0 ≤ L →
      ∫⁻ X, ENNReal.ofReal (∫ s in Ioi (0 : ℝ), Real.exp (ξ * X s.toNNReal)) *
          {X : C(ℝ≥0, ℝ) | ∃ m < L, ∀ s, X s ≤ m}.indicator (1 : C(ℝ≥0, ℝ) → ℝ≥0∞) X ∂(critPastLaw ξ) =
        ENNReal.ofReal (κ * L) := by
  refine ⟨(critG ξ 1).toReal, Linear.critG_one_pos_of hR3b hξ, fun L hL => ?_⟩
  show critG ξ L = _
  rcases hL.lt_or_eq with hL' | hL'
  · rw [Linear.critG_eq_mul_of hR3b hξ hL', ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (critG_ne_top hξ 1)]
  · subst hL'
    rw [critG_of_nonpos hξ le_rfl, mul_zero, ENNReal.ofReal_zero]

/-- **CD-R Lemma R3.5 (prefix densities)**, conditional on the R3b headline, with the same `κ` as the headline:
`N(M < L) = κ L` and `N(F(X|_T) 1{M < L}) = κ E_W[F(B|_T) 1{max_{[0,T]} B < L} (L − B_T)]` for `T ≥ 0`, all `L`, and
measurable `F ≥ 0` (`N = J · critPastLaw ξ`). For R3d (`Q_L := (κ L)⁻¹ N|_{M < L}`). -/
theorem exists_critN_prefix_of
    (hR3b : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ (s : ℝ) {f : envSpace d → ℝ≥0∞}, Measurable f →
        ∫⁻ ω, ENNReal.ofReal (jInt ξ ω 0) * f (envFlow s ω) ∂(critLaw d ξ μG) =
          ∫⁻ ω, ENNReal.ofReal (jInt ξ ω 0) * f ω ∂(critLaw d ξ μG))
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ κ : ℝ, 0 < κ ∧
      (∀ L : ℝ, 0 ≤ L →
        ∫⁻ X, ENNReal.ofReal (∫ s in Ioi (0 : ℝ), Real.exp (ξ * X s.toNNReal)) *
            {X : C(ℝ≥0, ℝ) | ∃ m < L, ∀ s, X s ≤ m}.indicator (1 : C(ℝ≥0, ℝ) → ℝ≥0∞) X ∂(critPastLaw ξ) =
          ENNReal.ofReal (κ * L)) ∧
      ∀ (T : ℝ≥0) (L : ℝ) {F : C(ℝ≥0, ℝ) → ℝ≥0∞}, Measurable F →
        ∫⁻ X, ENNReal.ofReal (∫ s in Ioi (0 : ℝ), Real.exp (ξ * X s.toNNReal)) *
            (F (stopAt T X) *
              {X : C(ℝ≥0, ℝ) | ∃ m < L, ∀ s, X s ≤ m}.indicator (1 : C(ℝ≥0, ℝ) → ℝ≥0∞) X) ∂(critPastLaw ξ) =
          ENNReal.ofReal κ * ∫⁻ B, F (stopAt T B) *
            ({X : C(ℝ≥0, ℝ) | ∃ m < L, ∀ s, X s ≤ m}.indicator (1 : C(ℝ≥0, ℝ) → ℝ≥0∞) (stopAt T B) *
              ENNReal.ofReal (L - B T)) ∂BouRabeeGwynne.realWienerLaw := by
  obtain ⟨κ, hκ, hlin⟩ := exists_critN_sup_lt_eq_of hR3b hξ
  have hκe : κ = (critG ξ 1).toReal := by
    have h := hlin 1 zero_le_one
    rw [mul_one] at h
    change critG ξ 1 = _ at h
    rw [h, ENNReal.toReal_ofReal hκ.le]
  refine ⟨κ, hκ, hlin, fun T L F hF => ?_⟩
  have hm : Measurable fun B : C(ℝ≥0, ℝ) => F (stopAt T B) *
      ((supLt L).indicator 1 (stopAt T B) * ENNReal.ofReal (L - B T)) :=
    (hF.comp (PathMeasure.measurable_stopAt T)).mul
      (((measurable_one.indicator (measurableSet_supLt L)).comp (PathMeasure.measurable_stopAt T)).mul
        (ENNReal.measurable_ofReal.comp (measurable_const.sub (continuous_eval_const T).measurable)))
  change ∫⁻ X, critJ ξ X * (F (stopAt T X) * (supLt L).indicator 1 X) ∂(critPastLaw ξ) = _
  rw [lintegral_critN_prefix_W hR3b hξ T L hF]
  change _ = ENNReal.ofReal κ * ∫⁻ B, F (stopAt T B) *
    ((supLt L).indicator 1 (stopAt T B) * ENNReal.ofReal (L - B T)) ∂BouRabeeGwynne.realWienerLaw
  rw [← lintegral_const_mul _ hm]
  refine lintegral_congr fun B => ?_
  by_cases hB : stopAt T B ∈ supLt L
  · have hBT : 0 < L - B T := by
      obtain ⟨m, hm, h⟩ := hB
      have h' := h T
      rw [stopAt_apply, min_self] at h'
      linarith
    rw [indicator_of_mem hB, Linear.critG_eq_mul_of hR3b hξ hBT, hκe, ENNReal.ofReal_toReal (critG_ne_top hξ 1)]
    simp only [Pi.one_apply, one_mul]
    ring
  · rw [indicator_of_notMem hB]
    simp

end Headline

end CriticalCase.CD.Radial
