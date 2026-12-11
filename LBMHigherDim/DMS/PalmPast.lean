import LBMHigherDim.DMS.PalmFuture

/-!
# The past of the record–Palm law is [DMS21]'s conditioned process (block DMS)

Blueprint L5B, Lemma L5B.11 and Proposition L5B.13. The point reflection `𝖨ω(t) = −ω(−t)` preserves `W₂` and turns the first
passage `σ_y(𝖨ω)` into minus the last exit `ρ_y(ω)` (`firstPassage_pathRev_tsp`); the reversed past of `θ_{σ_y} 𝖨ω` is
`y − X_{ρ+·}` (`zPath_recenter_pathRev`). With the window `(−1, 0]` (GMCTilings' `lintegral_palmMass`, every Borel window),
`P⋆(ϑ_{τ_ε} Z ∈ Γ)` becomes an integral over `y` of Lemma L5B.7(b) with `A = 1{ρ < 1}`, whence (C3) for `Law_{P⋆}(Z)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim
namespace DMS

open GMCTilings GMCTilings.Cone BouRabeeGwynne

theorem isSublinear_pathRev {S : C(ℝ, ℝ)} (hS : IsSublinear S) : IsSublinear (pathRev S) := fun ε hε => by
  obtain ⟨C, hC⟩ := hS ε hε
  refine ⟨C, fun t => ?_⟩
  have := hC (-t)
  simpa [pathRev, abs_neg] using this

/-- `s ↦ y − X_{ρ+s}`: the path after the last exit, reflected. -/
noncomputable def zAfter (κ y : ℝ) (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun s => y - drPath κ w (lastExit κ y w + s), by fun_prop⟩

section Det

variable {κ y ε : ℝ} {w₁ w₂ : C(ℝ≥0, ℝ)} {k : ℕ}

theorem hitTime_zAfter (hε : 0 < ε) (hk : downT κ y ε k w₁ ≠ ⊤ ∧ upT κ y ε (k + 1) w₁ = ⊤) :
    hitTime ε (zAfter κ y w₁) = (((downT κ y ε k w₁).toNNReal - lastExit κ y w₁ : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨-, hρD, -, -, hgt⟩ := lastExit_spec hε hk
  set ρ := lastExit κ y w₁
  set D := (downT κ y ε k w₁).toNNReal
  have hXD := drPath_downT_eq hε hk.1
  have hval : zAfter κ y w₁ (D - ρ) = ε := by
    show y - drPath κ w₁ (ρ + (D - ρ)) = ε
    rw [add_tsub_cancel_of_le hρD.le, hXD]; ring
  unfold hitTime
  refine le_antisymm (iInf₂_le (D - ρ) hval) (le_iInf₂ fun t ht => ?_)
  by_contra hlt
  have hlt' : t < D - ρ := by exact_mod_cast not_le.1 hlt
  have h1 : ρ + t < D := by
    have := add_lt_add_right hlt' ρ
    rwa [add_tsub_cancel_of_le hρD.le] at this
  have := hgt (ρ + t) le_self_add h1
  change y - drPath κ w₁ (ρ + t) = ε at ht
  linarith

theorem shiftAtHit_zAfter (hε : 0 < ε) (hk : downT κ y ε k w₁ ≠ ⊤ ∧ upT κ y ε (k + 1) w₁ = ⊤) :
    shiftAtHit ε (zAfter κ y w₁) = reflectE ε (postY κ y ε w₁) := by
  obtain ⟨-, hρD, -, -, -⟩ := lastExit_spec hε hk
  have hτ := hitTime_zAfter hε hk
  have hXD := drPath_downT_eq hε hk.1
  have hlt : hitTime ε (zAfter κ y w₁) < ⊤ := by rw [hτ]; exact ENNReal.coe_lt_top
  ext v
  simp only [shiftAtHit, hlt, ↓reduceIte]
  rw [hτ, ENNReal.toNNReal_coe, postY_eq hε hk]
  simp only [shiftNN, ContinuousMap.coe_mk, reflectE, zAfter, drPath_apply, realShift_apply]
  rw [← add_assoc, add_tsub_cancel_of_le hρD.le]
  simp only [drPath_apply] at hXD
  simp only [NNReal.coe_add]
  linarith

/-- If `w₁ − κ·` never reaches `y`, the first passage of `𝖨ω` at `y` is positive. -/
theorem firstPassage_pathRev_pos (hκ : 0 < κ) (h1 : w₁ 0 = 0) (h2 : w₂ 0 = 0)
    (hS : IsSublinear (GMCTilings.twoSidedPath (w₁, w₂))) (h0 : upT κ y ε 0 w₁ = ⊤) :
    0 < firstPassage κ (pathRev (GMCTilings.twoSidedPath (w₁, w₂))) y := by
  have hX := (isLeast_firstPassage hκ (isSublinear_pathRev hS) y).1
  set σ := firstPassage κ (pathRev (GMCTilings.twoSidedPath (w₁, w₂))) y
  by_contra hle
  rw [not_lt] at hle
  set u : ℝ≥0 := (-σ).toNNReal
  have hu : (u : ℝ) = -σ := Real.coe_toNNReal _ (by linarith)
  simp only [mem_ofPred_eq, pathRev, ContinuousMap.coe_mk] at hX
  rw [← neg_neg σ, ← hu, neg_neg, tsp_coe h1 h2] at hX
  have hle' : upT κ y ε 0 w₁ ≤ u := by
    refine hitLeAfter_le (V := ndrPath κ) (S := fun _ => 0) bot_le ?_
    simp only [ndrPath_apply]
    linarith
  exact (ne_top_of_le_ne_top ENNReal.coe_ne_top hle') h0

/-- **Lemma L5B.11(b)** (blueprint L5B): `σ_y(𝖨ω) = −ρ_y(ω)` on the event of the `k`-th last downcrossing. -/
theorem firstPassage_pathRev_tsp (hκ : 0 < κ) (hε : 0 < ε) (h1 : w₁ 0 = 0) (h2 : w₂ 0 = 0)
    (hS : IsSublinear (GMCTilings.twoSidedPath (w₁, w₂)))
    (hk : downT κ y ε k w₁ ≠ ⊤ ∧ upT κ y ε (k + 1) w₁ = ⊤) :
    firstPassage κ (pathRev (GMCTilings.twoSidedPath (w₁, w₂))) y = -(lastExit κ y w₁ : ℝ) := by
  obtain ⟨-, -, hXρ, hafter, -⟩ := lastExit_spec hε hk
  set ρ := lastExit κ y w₁
  have hleast : IsLeast {t | pathRev (GMCTilings.twoSidedPath (w₁, w₂)) t - κ * t = -y} (-(ρ : ℝ)) := by
    refine ⟨?_, fun t ht => ?_⟩
    · simp only [mem_ofPred_eq, pathRev, ContinuousMap.coe_mk, neg_neg, tsp_coe h1 h2]
      simp only [drPath_apply] at hXρ
      linarith
    · simp only [mem_ofPred_eq, pathRev, ContinuousMap.coe_mk] at ht
      rcases le_or_gt t 0 with htn | htp
      · set u : ℝ≥0 := (-t).toNNReal
        have hu : (u : ℝ) = -t := Real.coe_toNNReal _ (by linarith)
        rw [← neg_neg t, ← hu, neg_neg, tsp_coe h1 h2] at ht
        have hXu : drPath κ w₁ u = y := by simp only [drPath_apply]; linarith
        have : u ≤ ρ := not_lt.1 fun hlt => by have := hafter u hlt; linarith
        have : (u : ℝ) ≤ ρ := by exact_mod_cast this
        linarith
      · linarith [ρ.2]
  exact (isLeast_firstPassage hκ (isSublinear_pathRev hS) y).unique hleast

/-- The reversed past of `θ_{σ_y} 𝖨ω` is `y − X_{ρ+·}` (proof of Proposition L5B.13). -/
theorem zPath_recenter_pathRev (hκ : 0 < κ) (hε : 0 < ε) (h1 : w₁ 0 = 0) (h2 : w₂ 0 = 0)
    (hS : IsSublinear (GMCTilings.twoSidedPath (w₁, w₂)))
    (hk : downT κ y ε k w₁ ≠ ⊤ ∧ upT κ y ε (k + 1) w₁ = ⊤) :
    zPath κ (recenter κ y (pathRev (GMCTilings.twoSidedPath (w₁, w₂)))) = zAfter κ y w₁ := by
  obtain ⟨-, -, hXρ, -, -⟩ := lastExit_spec hε hk
  rw [recenter, firstPassage_pathRev_tsp hκ hε h1 h2 hS hk]
  ext s
  simp only [zPath_apply, pathShift_apply, pathRev, ContinuousMap.coe_mk, zAfter, drPath_apply]
  rw [show -(-(lastExit κ y w₁ : ℝ) + -(s : ℝ)) = ((lastExit κ y w₁ + s : ℝ≥0) : ℝ) by push_cast; ring,
    show -(-(lastExit κ y w₁ : ℝ)) = ((lastExit κ y w₁ : ℝ≥0) : ℝ) by ring, tsp_coe h1 h2, tsp_coe h1 h2]
  simp only [drPath_apply] at hXρ
  push_cast
  linarith

end Det

/-! ### The history `1{ρ < 1}` is `𝓕_{D_k}`-measurable on `{N = k}` -/

/-- `u ↦ f(u) − κ (u ∧ D)`: the drift path of a path stopped at `D`. -/
noncomputable def stopDr (κ : ℝ) (D : ℝ≥0∞) (f : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun u => f u - κ * stopTime D u, by
    have := (continuous_stopTime D)
    fun_prop⟩

theorem measurable_stopDr_uncurry (κ : ℝ) : Measurable fun p : ℝ≥0∞ × C(ℝ≥0, ℝ) => stopDr κ p.1 p.2 := by
  refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
  have ht : Measurable fun p : ℝ≥0∞ × C(ℝ≥0, ℝ) => stopTime p.1 u :=
    ENNReal.measurable_toNNReal.comp (measurable_const.min measurable_fst)
  exact ((ContinuousMap.measurable_eval u).comp measurable_snd).sub
    (measurable_const.mul (measurable_coe_nnreal_real.comp ht))

/-- `{h : h(u) < y for all u ≥ 1}`. -/
def belowAfterOne (y : ℝ) : Set C(ℝ≥0, ℝ) := {h | ∀ u : ℝ≥0, 1 ≤ u → h u < y}

theorem measurableSet_belowAfterOne (y : ℝ) : MeasurableSet (belowAfterOne y) := by
  have e : belowAfterOne y = ⋂ n : ℕ, {h : C(ℝ≥0, ℝ) | MapsTo h (Icc 1 (n : ℝ≥0)) (Iio y)} := by
    ext h
    simp only [belowAfterOne, mem_ofPred_eq, mem_iInter, MapsTo, mem_Icc, mem_Iio]
    refine ⟨fun hh n u hu => hh u hu.1, fun hh u hu => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_ge u
    exact hh n ⟨hu, hn⟩
  rw [e]
  exact MeasurableSet.iInter fun n => (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc isOpen_Iio).measurableSet

/-- The `𝓕_{D_k}`-measurable version of `1{ρ < 1}`. -/
noncomputable def rhoGerm (κ y ε : ℝ) (k : ℕ) (w : C(ℝ≥0, ℝ)) : ℝ≥0∞ :=
  (belowAfterOne y).indicator 1 (stopDr κ (downT κ y ε k w) (stopR (downT κ y ε k w) w))

theorem measurable_rhoGerm (κ y ε : ℝ) (k : ℕ) :
    Measurable[(isStoppingTime_downT κ y ε k).measurableSpace] (rhoGerm κ y ε k) := by
  have hT := isStoppingTime_downT κ y ε k
  have hpair : Measurable[hT.measurableSpace] fun w => (downT κ y ε k w, stopR (downT κ y ε k w) w) :=
    hT.measurable.prodMk (measurable_stopR hT)
  exact ((measurable_one.indicator (measurableSet_belowAfterOne y)).comp (measurable_stopDr_uncurry κ)).comp hpair

theorem rhoGerm_eq {κ y ε : ℝ} (hε : 0 < ε) {k : ℕ} {w : C(ℝ≥0, ℝ)}
    (hk : downT κ y ε k w ≠ ⊤ ∧ upT κ y ε (k + 1) w = ⊤) :
    {w | lastExit κ y w < 1}.indicator 1 w = rhoGerm κ y ε k w := by
  obtain ⟨-, hρD, hXρ, hafter, -⟩ := lastExit_spec hε hk
  have hXD := drPath_downT_eq hε hk.1
  set D := downT κ y ε k w
  have hDu : D = ((D.toNNReal : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_toNNReal hk.1).symm
  have hst : ∀ u, stopTime D u = min u D.toNNReal := fun u => by
    conv_lhs => rw [hDu]
    exact stopTime_coe _ _
  have hval : ∀ u : ℝ≥0, stopDr κ D (stopR D w) u = drPath κ w (min u D.toNNReal) := by
    intro u
    simp only [stopDr, ContinuousMap.coe_mk, stopR_apply, drPath_apply, hst]
  have hiff : lastExit κ y w < 1 ↔ stopDr κ D (stopR D w) ∈ belowAfterOne y := by
    simp only [belowAfterOne, mem_ofPred_eq, hval]
    constructor
    · intro hρ u hu
      rcases le_total u D.toNNReal with huD | hDu'
      · rw [min_eq_left huD]; exact hafter u (lt_of_lt_of_le hρ hu)
      · rw [min_eq_right hDu', hXD]; linarith
    · intro h
      by_contra hc
      have := h (lastExit κ y w) (not_lt.1 hc)
      rw [min_eq_left hρD.le, hXρ] at this
      exact lt_irrefl _ this
  unfold rhoGerm
  by_cases h : lastExit κ y w < 1
  · rw [Set.indicator_of_mem (show w ∈ {w | lastExit κ y w < 1} from h), Set.indicator_of_mem (hiff.1 h)]
    rfl
  · rw [Set.indicator_of_notMem (show w ∉ {w | lastExit κ y w < 1} from h),
      Set.indicator_of_notMem (fun hm => h (hiff.2 hm))]

/-! ### Proposition L5B.13: (C3) for the reversed past of `P⋆` -/

/-- Lemma L5B.10 for the reflected path (proof of Lemma L5B.11(d)). -/
theorem palm_level_rev {κ : ℝ} (hκ : 0 < κ) {A : Set ℝ} (hA : MeasurableSet A) {S : Set C(ℝ, ℝ)}
    (hS : MeasurableSet S) :
    ENNReal.ofReal κ * palmStar κ S * volume A =
      ∫⁻ y, ∫⁻ w₂, ∫⁻ w₁, (palmEvent κ A S).indicator (1 : ℝ × C(ℝ, ℝ) → ℝ≥0∞)
        (y, pathRev (GMCTilings.twoSidedPath (w₁, w₂))) ∂realWienerLaw ∂realWienerLaw := by
  have hE := measurableSet_palmEvent hκ hA hS
  rw [← (recordLaw_twoSidedWienerLaw hκ).lintegral_palmMass hA hS]
  have h1 : ∀ ω, palmMass κ A S ω = ∫⁻ y, (palmEvent κ A S).indicator (1 : ℝ × C(ℝ, ℝ) → ℝ≥0∞) (y, ω) :=
    fun ω => by
      rw [palmMass, ← lintegral_indicator_one (measurable_prodMk_right hE)]
      rfl
  simp_rw [h1]
  have hm : Measurable (Function.uncurry fun (ω : C(ℝ, ℝ)) (y : ℝ) =>
      (palmEvent κ A S).indicator (1 : ℝ × C(ℝ, ℝ) → ℝ≥0∞) (y, ω)) :=
    (measurable_one.indicator hE).comp measurable_swap
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun y => ?_
  have hG : Measurable fun ω => (palmEvent κ A S).indicator (1 : ℝ × C(ℝ, ℝ) → ℝ≥0∞) (y, ω) :=
    (measurable_one.indicator hE).comp measurable_prodMk_left
  rw [← map_pathRev_twoSidedWienerLaw, lintegral_map hG measurable_pathRev]
  exact lintegral_twoSidedWienerLaw (hG.comp measurable_pathRev)

theorem measurableSet_shiftAtHit_zPath (κ ε : ℝ) {Γ : Set C(ℝ≥0, ℝ)} (hΓ : MeasurableSet Γ) :
    MeasurableSet {ω : C(ℝ, ℝ) | shiftAtHit ε (zPath κ ω) ∈ Γ} :=
  ((measurable_shiftAtHit ε).comp (measurable_zPath κ)) hΓ

/-- The pointwise identity behind Proposition L5B.13. -/
theorem palmEvent_rev_indicator_eq {κ y ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) {w₁ w₂ : C(ℝ≥0, ℝ)} (h1 : w₁ 0 = 0)
    (h2 : w₂ 0 = 0) (hS : IsSublinear (GMCTilings.twoSidedPath (w₁, w₂)))
    (hX : Tendsto (drPath κ w₁) atTop atBot) (Γ : Set C(ℝ≥0, ℝ)) :
    (palmEvent κ (Ioc (-1) 0) {ω | shiftAtHit ε (zPath κ ω) ∈ Γ}).indicator (1 : ℝ × C(ℝ, ℝ) → ℝ≥0∞)
        (y, pathRev (GMCTilings.twoSidedPath (w₁, w₂))) =
      {w | upT κ y ε 0 w ≠ ⊤}.indicator
        (fun w => {w | lastExit κ y w < 1}.indicator 1 w * Γ.indicator 1 (reflectE ε (postY κ y ε w))) w₁ := by
  have hS' := isSublinear_pathRev hS
  have hmem : (y, pathRev (GMCTilings.twoSidedPath (w₁, w₂))) ∈
      palmEvent κ (Ioc (-1) 0) {ω | shiftAtHit ε (zPath κ ω) ∈ Γ} ↔
      firstPassage κ (pathRev (GMCTilings.twoSidedPath (w₁, w₂))) y ∈ Ioc (-1) 0 ∧
        shiftAtHit ε (zPath κ (recenter κ y (pathRev (GMCTilings.twoSidedPath (w₁, w₂))))) ∈ Γ := by
    show fpM κ (y, _) ∈ Ioc (-1) 0 ∧ recenterM κ (y, _) ∈ {ω | shiftAtHit ε (zPath κ ω) ∈ Γ} ↔ _
    rw [fpM_of_sublinear hS', recenterM_of_sublinear hS']
    rfl
  by_cases h0 : upT κ y ε 0 w₁ = ⊤
  · have hpos := firstPassage_pathRev_pos (w₂ := w₂) hκ h1 h2 hS h0
    rw [Set.indicator_of_notMem (show w₁ ∉ {w | upT κ y ε 0 w ≠ ⊤} from fun h => h h0),
      Set.indicator_of_notMem (fun h => absurd (hmem.1 h).1.2 (not_le.2 hpos))]
  · obtain ⟨k, hk⟩ := exists_last hε hX h0
    have hfp := firstPassage_pathRev_tsp hκ hε h1 h2 hS hk
    have hz := zPath_recenter_pathRev hκ hε h1 h2 hS hk
    rw [hz, shiftAtHit_zAfter hε hk, hfp] at hmem
    have hρ0 : (0 : ℝ) ≤ lastExit κ y w₁ := (lastExit κ y w₁).2
    have hIoc : -(lastExit κ y w₁ : ℝ) ∈ Ioc (-1) 0 ↔ lastExit κ y w₁ < 1 := by
      rw [mem_Ioc]
      constructor
      · rintro ⟨h, -⟩
        exact_mod_cast (show (lastExit κ y w₁ : ℝ) < 1 by linarith)
      · intro h
        have : (lastExit κ y w₁ : ℝ) < 1 := by exact_mod_cast h
        exact ⟨by linarith, by linarith⟩
    rw [hIoc] at hmem
    rw [Set.indicator_of_mem (show w₁ ∈ {w | upT κ y ε 0 w ≠ ⊤} from h0)]
    by_cases hr : lastExit κ y w₁ < 1 <;> by_cases hg : reflectE ε (postY κ y ε w₁) ∈ Γ <;>
      simp [hmem, hr, hg]

/-- For fixed `(y, w₂)`: Lemma L5B.7(b) with `A = 1{ρ < 1}`. -/
theorem lintegral_w₁_rev {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (y : ℝ) {w₂ : C(ℝ≥0, ℝ)} (h2 : w₂ 0 = 0)
    (hsub : ∀ᵐ w₁ ∂realWienerLaw, IsSublinear (GMCTilings.twoSidedPath (w₁, w₂)))
    {Γ : Set C(ℝ≥0, ℝ)} (hΓ : MeasurableSet Γ) :
    ∫⁻ w₁, (palmEvent κ (Ioc (-1) 0) {ω | shiftAtHit ε (zPath κ ω) ∈ Γ}).indicator (1 : ℝ × C(ℝ, ℝ) → ℝ≥0∞)
        (y, pathRev (GMCTilings.twoSidedPath (w₁, w₂))) ∂realWienerLaw =
      (∫⁻ w₁ in {w | upT κ y ε 0 w ≠ ⊤}, {w | lastExit κ y w < 1}.indicator 1 w₁ ∂realWienerLaw) *
        condDriftLaw κ ε Γ := by
  have hE : MeasurableSet {w : C(ℝ≥0, ℝ) | upT κ y ε 0 w ≠ ⊤} := by
    have hm : Measurable (upT κ y ε 0) := (isStoppingTime_upT κ y ε 0).measurable'
    exact (measurableSet_eq_fun hm measurable_const).compl
  rw [lintegral_congr_ae (by
    filter_upwards [ae_realWiener_zero, hsub, ae_tendsto_drPath hκ] with w₁ h1 hS hX
    exact palmEvent_rev_indicator_eq hκ hε h1 h2 hS hX Γ), lintegral_indicator hE]
  have hb : Measurable fun f => Γ.indicator (1 : C(ℝ≥0, ℝ) → ℝ≥0∞) (reflectE ε f) :=
    (measurable_one.indicator hΓ).comp (measurable_reflectE ε)
  rw [lintegral_postY hε (A' := rhoGerm κ y ε) (measurable_rhoGerm κ y ε) (fun k w hD hU => rhoGerm_eq hε ⟨hD, hU⟩)
    (ae_tendsto_drPath hκ) (map_drPath_belowPaths_ne_zero hκ hε) hb]
  congr 1
  rw [← map_reflectE_cond, Measure.map_apply (measurable_reflectE ε) hΓ, ← lintegral_indicator_one
    ((measurable_reflectE ε) hΓ)]
  rfl

/-- **Proposition L5B.13, (C3)** (blueprint L5B): `P⋆(ϑ_{τ_ε} Z ∈ Γ) = 𝐂^ε_κ(Γ)`. -/
theorem palm_shiftAtHit {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) {Γ : Set C(ℝ≥0, ℝ)} (hΓ : MeasurableSet Γ) :
    palmStar κ {ω | shiftAtHit ε (zPath κ ω) ∈ Γ} = condDriftLaw κ ε Γ := by
  have key : ∀ Γ' : Set C(ℝ≥0, ℝ), MeasurableSet Γ' →
      ENNReal.ofReal κ * palmStar κ {ω | shiftAtHit ε (zPath κ ω) ∈ Γ'} =
        (∫⁻ y, ∫⁻ w₂, ∫⁻ w₁ in {w | upT κ y ε 0 w ≠ ⊤}, {w | lastExit κ y w < 1}.indicator 1 w₁
          ∂realWienerLaw ∂realWienerLaw) * condDriftLaw κ ε Γ' := by
    intro Γ' hΓ'
    have h := palm_level_rev hκ (measurableSet_Ioc (a := (-1 : ℝ)) (b := 0)) (measurableSet_shiftAtHit_zPath κ ε hΓ')
    rw [Real.volume_Ioc, sub_neg_eq_add, zero_add, ENNReal.ofReal_one, mul_one] at h
    have hfin : condDriftLaw κ ε Γ' ≠ ⊤ := by
      rw [condDriftLaw, ProbabilityTheory.cond_apply measurableSet_posPaths]
      exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (driftBMLaw_posPaths_pos hκ hε).ne')
        (measure_ne_top_of_subset (inter_subset_left) (by
          rw [driftBMLaw, Measure.map_apply (measurable_driftPath κ ε) measurableSet_posPaths]
          exact measure_ne_top _ _))
    rw [h, ← lintegral_mul_const' _ _ hfin]
    refine lintegral_congr fun y => ?_
    rw [← lintegral_mul_const' _ _ hfin]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_good_w₂ hκ] with w₂ hw₂
    exact lintegral_w₁_rev hκ hε y hw₂.1 hw₂.2 hΓ'
  have h1 := key Γ hΓ
  have h2 := key univ MeasurableSet.univ
  have hprob : IsProbabilityMeasure (palmStar κ) := (recordLaw_twoSidedWienerLaw hκ).isProbabilityMeasure_palmLaw
  have hD : IsProbabilityMeasure (driftBMLaw κ ε) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_driftPath κ ε).aemeasurable).2 inferInstance
  have hC : IsProbabilityMeasure (condDriftLaw κ ε) := by
    rw [condDriftLaw]
    exact ProbabilityTheory.cond_isProbabilityMeasure (driftBMLaw_posPaths_pos hκ hε).ne'
  simp only [mem_univ, ofPred_true, measure_univ, mul_one] at h2
  have hκ0 : ENNReal.ofReal κ ≠ 0 := by simpa using hκ
  refine (ENNReal.mul_right_inj hκ0 ENNReal.ofReal_ne_top).1 ?_
  rw [h1, ← h2]

end DMS
end LBMHigherDim
