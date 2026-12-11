import GMCTilings.Prototype.Bridges
import GMCTilings.Prototype.LBM

/-!
# Item 16 (`ae_targetPath_eq_stopped_lbmPath`): the deterministic part (worker GST-SPEC)

Bridge 3 of ruling G9, second half, path by path. Fix a Wiener path `ω` whose clock `F = clock ν ω` is strictly increasing and unbounded,
and suppose PW's PCAF of `2ν|_D` is the killed clock `pwClock ν D` along `f = startAt 0 ω` (item 15). Then:
* `σ = ginv F`, `σ t = inf {s | t < F s}`, is monotone, onto, hence continuous, with `σ 0 = 0` and `σ (F s) = s`;
* the LBM path is `ω ∘ σ` (`inverseTime univ` has exit time `⊤`);
* `f s = ω (2 s)`, `halfSpeed f = ω`, `2 τ_D(f) = τ_D(ω)`, and PW's inverse time satisfies `2 ι(t) = min (σ t) τ_D(ω)`; so PW's path is
  `t ↦ ω (min (σ t) τ_D(ω))`;
* both paths have the same exit time from `U ⊆ D` and agree up to it (`D` open, intermediate values of `σ`), so the stopped paths agree.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

namespace Spec

/-! ### The generalized inverse of a clock -/

/-- `σ t = inf {s | t < F s}`. -/
noncomputable def ginv (F : ℝ≥0 → ℝ≥0) (t : ℝ≥0) : ℝ≥0 := sInf {s | t < F s}

variable {F : ℝ≥0 → ℝ≥0}

theorem nonempty_lt_apply (hFt : Tendsto F atTop atTop) (t : ℝ≥0) : {s | t < F s}.Nonempty :=
  (hFt.eventually_gt_atTop t).exists

theorem ginv_le {t s : ℝ≥0} (h : t < F s) : ginv F t ≤ s := csInf_le (OrderBot.bddBelow _) h

theorem lt_apply_of_ginv_lt (hF : Monotone F) (hFt : Tendsto F atTop atTop) {t s : ℝ≥0} (h : ginv F t < s) : t < F s := by
  obtain ⟨u, hu, hus⟩ := (csInf_lt_iff (OrderBot.bddBelow _) (nonempty_lt_apply hFt t)).1 h
  exact lt_of_lt_of_le hu (hF hus.le)

theorem ginv_apply (hF : StrictMono F) (s₀ : ℝ≥0) : ginv F (F s₀) = s₀ := by
  have : {s | F s₀ < F s} = Ioi s₀ := by
    ext s
    exact hF.lt_iff_lt
  rw [ginv, this, csInf_Ioi]

theorem monotone_ginv (hFt : Tendsto F atTop atTop) : Monotone (ginv F) := fun _ t' htt' =>
  csInf_le_csInf (OrderBot.bddBelow _) (nonempty_lt_apply hFt t') fun _ hs => lt_of_le_of_lt htt' hs

theorem ginv_zero (hF : StrictMono F) (hFt : Tendsto F atTop atTop) : ginv F 0 = 0 :=
  le_antisymm ((monotone_ginv hFt (by simp : (0 : ℝ≥0) ≤ F 0)).trans (ginv_apply hF 0).le) (by simp)

theorem continuous_ginv (hF : StrictMono F) (hFt : Tendsto F atTop atTop) : Continuous (ginv F) :=
  (monotone_ginv hFt).continuous_of_surjective fun s => ⟨F s, ginv_apply hF s⟩

theorem iInf_lt_apply_eq_ginv (hFt : Tendsto F atTop atTop) (t : ℝ≥0) :
    (⨅ s ∈ {s : ℝ≥0 | t < F s}, (s : ℝ≥0∞)) = ginv F t :=
  (ENNReal.coe_sInf (nonempty_lt_apply hFt t)).symm

/-! ### The LBM path -/

theorem pathExitTime_univ (y : C(ℝ≥0, Euc d)) : pathExitTime Set.univ y = ⊤ := by
  have : IsEmpty {t : ℝ≥0 // 0 + y t ∉ (Set.univ : Set (Euc d))} := ⟨fun t => t.2 (Set.mem_univ _)⟩
  exact iInf_of_empty _

theorem inverseTime_univ {A : BrownianPath d → ℝ≥0 → ℝ≥0} {ω : BrownianPath d} (hFt : Tendsto (A ω) atTop atTop)
    (t : ℝ≥0) : inverseTime Set.univ A ω t = ginv (A ω) t := by
  rw [inverseTime, pathExitTime_univ, min_top_right, iInf_lt_apply_eq_ginv hFt]

theorem timeChangedPath_univ {A : BrownianPath d → ℝ≥0 → ℝ≥0} {ω : BrownianPath d} (hF : StrictMono (A ω))
    (hFt : Tendsto (A ω) atTop atTop) (t : ℝ≥0) : timeChangedPath Set.univ A ω t = ω (ginv (A ω) t) := by
  have e : (fun t : ℝ≥0 => ω (inverseTime Set.univ A ω t).toNNReal) = fun t => ω (ginv (A ω) t) := by
    funext t
    rw [inverseTime_univ hFt t, ENNReal.toNNReal_coe]
  have hc : Continuous fun t : ℝ≥0 => ω (inverseTime Set.univ A ω t).toNNReal := by
    rw [e]
    exact ω.continuous.comp (continuous_ginv hF hFt)
  rw [timeChangedPath]
  simp only [hc, ↓reduceDIte]
  exact congrFun e t

/-! ### PW's inverse time of the killed clock -/

/-- PW's inverse time of `s ↦ F (2 (s ∧ τ))`, doubled, is `min (σ t) (2 τ)`. -/
theorem two_mul_min_iInf (hF : StrictMono F) (hFt : Tendsto F atTop atTop) (τ : ℝ≥0∞) (t : ℝ≥0) :
    2 * min (⨅ s ∈ {s : ℝ≥0 | t < F (2 * (min (s : ℝ≥0∞) τ).toNNReal)}, (s : ℝ≥0∞)) τ =
      min (ginv F t : ℝ≥0∞) (2 * τ) := by
  set g := ginv F t with hg
  set S := {s : ℝ≥0 | t < F (2 * (min (s : ℝ≥0∞) τ).toNNReal)} with hS
  have key1 : ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ τ → (min (s : ℝ≥0∞) τ).toNNReal = s := fun s hs => by
    rw [min_eq_left hs, ENNReal.toNNReal_coe]
  have mem_of : ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ τ → g < 2 * s → s ∈ S := fun s hs h => by
    show t < F (2 * (min (s : ℝ≥0∞) τ).toNNReal)
    rw [key1 s hs]
    exact lt_apply_of_ginv_lt hF.monotone hFt h
  have le_of_mem : ∀ s ∈ S, (s : ℝ≥0∞) ≤ τ → g ≤ 2 * s := fun s hsS hs => by
    have h1 : t < F (2 * (min (s : ℝ≥0∞) τ).toNNReal) := hsS
    rw [key1 s hs] at h1
    exact ginv_le h1
  have two_coe : ∀ x : ℝ≥0, (2 : ℝ≥0∞) * (x : ℝ≥0∞) = ((2 * x : ℝ≥0) : ℝ≥0∞) := fun x => by push_cast; rfl
  rcases le_or_gt (g : ℝ≥0∞) (2 * τ) with hA | hB
  · have hg2 : ((g / 2 : ℝ≥0) : ℝ≥0∞) ≤ τ := by
      have e : (g : ℝ≥0∞) = 2 * ((g / 2 : ℝ≥0) : ℝ≥0∞) := by
        rw [two_coe]; congr 1; ring
      rw [e] at hA
      exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 hA
    have hmin : min (⨅ s ∈ S, (s : ℝ≥0∞)) τ = ((g / 2 : ℝ≥0) : ℝ≥0∞) := by
      apply le_antisymm
      · by_contra hlt
        push Not at hlt
        obtain ⟨a, ha1, ha2⟩ := exists_between hlt
        have ha_top : a ≠ ⊤ := ne_top_of_lt ha2
        have hsa : ((a.toNNReal : ℝ≥0) : ℝ≥0∞) = a := ENNReal.coe_toNNReal ha_top
        have hsτ : ((a.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ τ := by rw [hsa]; exact ha2.le.trans (min_le_right _ _)
        have hgs : g < 2 * a.toNNReal := by
          have h1 : g / 2 < a.toNNReal := by rw [← hsa] at ha1; exact_mod_cast ha1
          have h2 : g = 2 * (g / 2) := by ring
          rw [h2]
          exact mul_lt_mul_of_pos_left h1 two_pos
        have hI : (⨅ s ∈ S, (s : ℝ≥0∞)) ≤ (a.toNNReal : ℝ≥0∞) := biInf_le _ (mem_of _ hsτ hgs)
        rw [hsa] at hI
        exact absurd (lt_of_le_of_lt ((min_le_left _ _).trans hI) ha2) (lt_irrefl _)
      · refine le_min (le_iInf₂ fun s hs => ?_) hg2
        by_cases hsτ : (s : ℝ≥0∞) ≤ τ
        · have h1 := le_of_mem s hs hsτ
          have h2 : g / 2 ≤ s := by
            rw [div_le_iff₀ two_pos]
            linarith [h1]
          exact_mod_cast h2
        · exact hg2.trans (not_le.1 hsτ).le
    rw [hmin, min_eq_left hA, two_coe]
    congr 1
    ring
  · have hmin : min (⨅ s ∈ S, (s : ℝ≥0∞)) τ = τ := by
      refine min_eq_right (le_iInf₂ fun s hs => ?_)
      by_contra h
      push Not at h
      have h1 := le_of_mem s hs h.le
      have h2 : (g : ℝ≥0∞) ≤ 2 * (s : ℝ≥0∞) := by rw [two_coe]; exact_mod_cast h1
      have h3 : 2 * (s : ℝ≥0∞) < 2 * τ := ENNReal.mul_lt_mul_right two_ne_zero ENNReal.ofNat_ne_top h
      exact absurd (h2.trans_lt (h3.trans hB)) (lt_irrefl _)
    rw [hmin, min_eq_right hB.le]

/-! ### The speed-two path from `0` -/

theorem startAt_zero_apply (ω : BrownianPath d) (s : ℝ≥0) : startAt 0 ω s = ω (2 * s) := by
  simp [startAt, speedTwo]

theorem halfSpeed_startAt_zero (ω : BrownianPath d) : halfSpeed (startAt 0 ω) = ω := by
  ext1 t
  simp only [halfSpeed, ContinuousMap.comp_apply, ContinuousMap.coe_mk, startAt_zero_apply]
  congr 1
  rw [mul_div_cancel₀ t two_ne_zero]

theorem two_mul_pathExitTime_startAt_zero (D : Set (Euc d)) (ω : BrownianPath d) :
    2 * pathExitTime D (startAt 0 ω) = pathExitTime D ω := by
  simp only [pathExitTime, continuousExitTime]
  rw [ENNReal.mul_iInf_of_ne two_ne_zero ENNReal.ofNat_ne_top]
  apply le_antisymm
  · refine le_iInf fun u => ?_
    have hu : 0 + startAt 0 ω (u.1 / 2) ∉ D := by
      rw [startAt_zero_apply, mul_div_cancel₀ _ two_ne_zero]
      exact u.2
    refine (iInf_le _ ⟨u.1 / 2, hu⟩).trans (le_of_eq ?_)
    show (2 : ℝ≥0∞) * ((u.1 / 2 : ℝ≥0) : ℝ≥0∞) = (u.1 : ℝ≥0∞)
    have e2 : ((2 : ℝ≥0) * (u.1 / 2) : ℝ≥0) = u.1 := mul_div_cancel₀ _ two_ne_zero
    calc (2 : ℝ≥0∞) * ((u.1 / 2 : ℝ≥0) : ℝ≥0∞) = (((2 : ℝ≥0) * (u.1 / 2) : ℝ≥0) : ℝ≥0∞) := by
          rw [ENNReal.coe_mul, ENNReal.coe_ofNat]
      _ = (u.1 : ℝ≥0∞) := by rw [e2]
  · refine le_iInf fun t => ?_
    have ht : 0 + ω (2 * t.1) ∉ D := by
      have := t.2
      rwa [startAt_zero_apply] at this
    exact (iInf_le _ ⟨2 * t.1, ht⟩).trans (le_of_eq (by push_cast; rfl))

/-- PW's inverse time of the killed clock along `startAt 0 ω`, doubled. -/
theorem two_mul_inverseTime_pwClock {ν : Measure (Euc d)} {D : Set (Euc d)} {ω : BrownianPath d}
    (hF : StrictMono (clock ν ω)) (hFt : Tendsto (clock ν ω) atTop atTop) (t : ℝ≥0) :
    2 * inverseTime D (pwClock ν D) (startAt 0 ω) t = min (ginv (clock ν ω) t : ℝ≥0∞) (pathExitTime D ω) := by
  rw [← two_mul_pathExitTime_startAt_zero D ω, ← two_mul_min_iInf hF hFt]
  simp only [inverseTime, pwClock, halfSpeed_startAt_zero]

/-- `t ↦ (min (σ t) τ).toNNReal` is continuous. -/
theorem continuous_cap {σ : ℝ≥0 → ℝ≥0} (hσ : Continuous σ) (τ : ℝ≥0∞) :
    Continuous fun t => (min (σ t : ℝ≥0∞) τ).toNNReal := by
  rcases eq_or_ne τ ⊤ with rfl | hτ
  · simpa only [min_top_right, ENNReal.toNNReal_coe] using hσ
  · have e : (fun t => (min (σ t : ℝ≥0∞) τ).toNNReal) = fun t => min (σ t) τ.toNNReal := by
      funext t
      rw [← ENNReal.coe_toNNReal hτ, ← ENNReal.coe_min, ENNReal.toNNReal_coe, ENNReal.toNNReal_coe]
    rw [e]
    exact hσ.min continuous_const

theorem timeChangedPath_pwClock_apply {ν : Measure (Euc d)} {D : Set (Euc d)} {ω : BrownianPath d}
    (hF : StrictMono (clock ν ω)) (hFt : Tendsto (clock ν ω) atTop atTop) (t : ℝ≥0) :
    timeChangedPath D (pwClock ν D) (startAt 0 ω) t =
      ω (min (ginv (clock ν ω) t : ℝ≥0∞) (pathExitTime D ω)).toNNReal := by
  have e : (fun t : ℝ≥0 => startAt 0 ω (inverseTime D (pwClock ν D) (startAt 0 ω) t).toNNReal) =
      fun t => ω (min (ginv (clock ν ω) t : ℝ≥0∞) (pathExitTime D ω)).toNNReal := by
    funext t
    rw [startAt_zero_apply, ← two_mul_inverseTime_pwClock hF hFt t, ENNReal.toNNReal_mul]
    rfl
  have hc : Continuous fun t : ℝ≥0 => startAt 0 ω (inverseTime D (pwClock ν D) (startAt 0 ω) t).toNNReal := by
    rw [e]
    exact ω.continuous.comp (continuous_cap (continuous_ginv hF hFt) _)
  rw [timeChangedPath]
  simp only [hc, ↓reduceDIte]
  exact congrFun e t

/-! ### Exit times and stopped paths -/

theorem pathExitTime_le {D : Set (Euc d)} {y : C(ℝ≥0, Euc d)} {u : ℝ≥0} (hu : y u ∉ D) : pathExitTime D y ≤ u :=
  iInf_le_of_le ⟨u, by simpa using hu⟩ le_rfl

theorem le_pathExitTime {D : Set (Euc d)} {y : C(ℝ≥0, Euc d)} {a : ℝ≥0∞} (h : ∀ u : ℝ≥0, y u ∉ D → a ≤ u) :
    a ≤ pathExitTime D y :=
  le_iInf fun u => h u.1 (by simpa using u.2)

/-- For open `D`, a path that leaves `D` is outside `D` at its exit time. -/
theorem notMem_at_pathExitTime {D : Set (Euc d)} (hD : IsOpen D) {y : C(ℝ≥0, Euc d)} (h : pathExitTime D y ≠ ⊤) :
    y (pathExitTime D y).toNNReal ∉ D := by
  set E : Set ℝ≥0 := {u | y u ∉ D} with hE
  have hne : E.Nonempty := by
    by_contra hemp
    exact h (top_le_iff.1 (le_pathExitTime fun u hu => absurd ⟨u, hu⟩ hemp))
  have hcl : IsClosed E := hD.isClosed_compl.preimage y.continuous
  have hmem : sInf E ∈ E := hcl.csInf_mem hne (OrderBot.bddBelow _)
  have heq : pathExitTime D y = (sInf E : ℝ≥0) := le_antisymm (pathExitTime_le hmem)
    (le_pathExitTime fun u hu => by exact_mod_cast csInf_le (OrderBot.bddBelow _) hu)
  rw [heq, ENNReal.toNNReal_coe]
  exact hmem

/-- Two paths, `X = ω ∘ σ` and `Y = ω ∘ min(σ, τ_D(ω))`, stopped at their exit from `U ⊆ D`, agree. -/
theorem stoppedPath_eq_of_cap {U D : Set (Euc d)} (hUD : U ⊆ D) (hD : IsOpen D) (ω : BrownianPath d)
    {σ : ℝ≥0 → ℝ≥0} (hσ : Continuous σ) (hσ0 : σ 0 = 0) {X Y : C(ℝ≥0, Euc d)} (hX : ∀ t, X t = ω (σ t))
    (hY : ∀ t, Y t = ω (min (σ t : ℝ≥0∞) (pathExitTime D ω)).toNNReal) :
    stoppedPath U Y = stoppedPath U X := by
  set τ := pathExitTime D ω with hτ
  set T := pathExitTime U X with hT
  have key : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ T → (σ t : ℝ≥0∞) ≤ τ := by
    intro t ht
    by_contra hlt
    push Not at hlt
    have hτt : τ ≠ ⊤ := ne_top_of_lt hlt
    have hτ₀ : ((τ.toNNReal : ℝ≥0) : ℝ≥0∞) = τ := ENNReal.coe_toNNReal hτt
    have hlt' : τ.toNNReal < σ t := by rw [← hτ₀] at hlt; exact_mod_cast hlt
    obtain ⟨t', ht', hσt'⟩ : τ.toNNReal ∈ σ '' Icc 0 t :=
      intermediate_value_Icc (by simp : (0 : ℝ≥0) ≤ t) hσ.continuousOn ⟨by rw [hσ0]; simp, hlt'.le⟩
    have hXt' : X t' ∉ U := fun hm => notMem_at_pathExitTime hD hτt (by rw [hX, hσt'] at hm; exact hUD hm)
    have hTt' : T ≤ t' := pathExitTime_le hXt'
    have htt : (t' : ℝ≥0∞) = t := le_antisymm (by exact_mod_cast ht'.2) (ht.trans hTt')
    have htt' : t' = t := by exact_mod_cast htt
    rw [htt'] at hσt'
    exact absurd hlt' (by rw [hσt']; exact lt_irrefl _)
  have agree : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ T → Y t = X t := fun t ht => by
    rw [hY, hX, min_eq_left (key t ht), ENNReal.toNNReal_coe]
  have hTY : pathExitTime U Y = T := by
    apply le_antisymm
    · refine le_pathExitTime fun u hu => ?_
      by_cases hστ : (σ u : ℝ≥0∞) ≤ τ
      · refine pathExitTime_le ?_
        rwa [hY, min_eq_left hστ, ENNReal.toNNReal_coe, ← hX]
      · refine pathExitTime_le ?_
        rw [hY, min_eq_right (not_le.1 hστ).le]
        exact fun hm => notMem_at_pathExitTime hD (ne_top_of_lt (not_le.1 hστ)) (hUD hm)
    · refine le_pathExitTime fun u hu => ?_
      by_cases huT : (u : ℝ≥0∞) ≤ T
      · exact pathExitTime_le (by rwa [← agree u huT])
      · exact (not_le.1 huT).le
  have hstop : stopAt Y T = stopAt X T := by
    unfold stopAt
    split_ifs with hT'
    · ext1 t
      exact agree t (by rw [hT']; exact le_top)
    · ext1 t
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      refine agree _ ?_
      calc ((min t T.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ (T.toNNReal : ℝ≥0∞) := by exact_mod_cast min_le_right _ _
        _ = T := ENNReal.coe_toNNReal hT'
  unfold stoppedPath
  rw [hTY, hstop]

/-- **Item 16, path by path.** If PW's PCAF of `2ν|_D` is the killed clock along `startAt 0 ω`, and the clock of `ω` is strictly increasing
and unbounded, then PW's target path is the LBM path stopped at its exit from `U ⊆ D`. -/
theorem targetPath_eq_stopped_lbmPath_of {U D : Set (Euc d)} (hUD : U ⊆ D) (hD : IsOpen D) {ν : Measure (Euc d)}
    {A : BrownianPath d → ℝ≥0 → ℝ≥0} {ω : BrownianPath d}
    (hA : ∀ s, A (startAt 0 ω) s = pwClock ν D (startAt 0 ω) s)
    (hF : StrictMono (clock ν ω)) (hFt : Tendsto (clock ν ω) atTop atTop) :
    targetPath U D A 0 ω = stoppedPath U (lbmPath ν ω).path := by
  have hAf : A (startAt 0 ω) = pwClock ν D (startAt 0 ω) := funext hA
  have e1 : timeChangedPath D A (startAt 0 ω) = timeChangedPath D (pwClock ν D) (startAt 0 ω) := by
    unfold timeChangedPath inverseTime
    rw [hAf]
  rw [targetPath, e1]
  exact stoppedPath_eq_of_cap hUD hD ω (continuous_ginv hF hFt) (ginv_zero hF hFt)
    (fun t => timeChangedPath_univ hF hFt t) (fun t => timeChangedPath_pwClock_apply hF hFt t)

end Spec

end GMCTilings
