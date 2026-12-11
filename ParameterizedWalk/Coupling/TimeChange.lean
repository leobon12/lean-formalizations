import ParameterizedWalk.Brownian.SpeedTwo
import ParameterizedWalk.Path.PathSpaceLaws
import ParameterizedWalk.Frozen.HasFullSupport
import ParameterizedWalk.Frozen.TargetPath
import ParameterizedWalk.Frozen.TargetLaw

/-!
# The time-changed process (Paper Lemma 1.5(v))

Blueprint W1 Lemma 1.5(v), W4 *Setup* of §7: for a strict PCAF `A` of full support, almost surely `A` is strictly increasing on `[0, τ_D]`, the inverse `τ_t` is continuous, and
`X_t = B_{τ_t}` is a continuous process with `X_{A_s} = B_s` for `s ≤ τ_D`.

* `IsClock`, `clockInverse`: the deterministic inverse of a clock;
* `ae_isClock`: almost surely `A` is a clock (Lemma 1.5(v));
* `timeChangedPath_apply_of_isClock`, `timeChangedPath_clock`: the time change along a clock;
* `aemeasurable_continuousMap_of_eval`: a random continuous path whose values at a dense set of times are a.e. measurable is a.e. measurable;
* `aemeasurable_timeChangedPath`, `aemeasurable_targetPath`: the first clause of `UniformWalkConvergence`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal

open BouRabeeGwynne

namespace ParameterizedWalk

/-! ### The inverse of a clock -/

/-- A clock with lifetime `T`: a continuous nondecreasing function, null at `0`, strictly increasing on `[0, T]` and constant after `T`. -/
structure IsClock (g : ℝ≥0 → ℝ≥0) (T : ℝ≥0) : Prop where
  zero : g 0 = 0
  mono : Monotone g
  cont : Continuous g
  strict : StrictMonoOn g (Iic T)
  const : ∀ t, T ≤ t → g t = g T

/-- The inverse `τ_t = inf {s : g s > t} ∧ T`. -/
noncomputable def clockInverse (g : ℝ≥0 → ℝ≥0) (T : ℝ≥0) (t : ℝ≥0) : ℝ≥0∞ :=
  min (⨅ s ∈ {s : ℝ≥0 | t < g s}, (s : ℝ≥0∞)) T

namespace IsClock

variable {g : ℝ≥0 → ℝ≥0} {T : ℝ≥0}

/-- The strictly increasing extension of a clock. -/
private noncomputable def ext (g : ℝ≥0 → ℝ≥0) (T : ℝ≥0) (s : ℝ≥0) : ℝ≥0 := g s + (s - T)

private lemma ext_of_le {s : ℝ≥0} (hs : s ≤ T) : ext g T s = g s := by
  simp [ext, tsub_eq_zero_of_le hs]

private lemma ext_strictMono (h : IsClock g T) : StrictMono (ext g T) := by
  intro s s' hss'
  rcases le_or_gt s' T with hs' | hs'
  · rw [ext_of_le (hss'.le.trans hs'), ext_of_le hs']
    exact h.strict (mem_Iic.2 (hss'.le.trans hs')) (mem_Iic.2 hs') hss'
  · have h₁ : g s ≤ g s' := h.mono hss'.le
    have h₂ : s - T < s' - T := by
      rcases le_total s T with hs | hs
      · rw [tsub_eq_zero_of_le hs]
        exact tsub_pos_of_lt hs'
      · exact tsub_lt_tsub_right_of_le hs hss'
    exact add_lt_add_of_le_of_lt h₁ h₂

private lemma ext_continuous (h : IsClock g T) : Continuous (ext g T) :=
  h.cont.add (continuous_id.sub continuous_const)

private lemma ext_surjective (h : IsClock g T) : Function.Surjective (ext g T) := by
  intro y
  have hy : y ≤ ext g T (T + y) := by
    simp only [ext, add_tsub_cancel_left]
    exact le_add_self
  have h0 : ext g T 0 ≤ y := by simp [ext, h.zero]
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (zero_le) (ext_continuous h).continuousOn ⟨h0, hy⟩
  exact ⟨s, hs⟩

/-- The inverse of a clock: continuous, nondecreasing, with values in `[0, T]`, and a two-sided inverse of the clock on `[0, T]` and `[0, g T]`. -/
theorem exists_inverse (h : IsClock g T) :
    ∃ σ : ℝ≥0 → ℝ≥0, Continuous σ ∧ Monotone σ ∧ (∀ t, clockInverse g T t = σ t) ∧ (∀ t, σ t ≤ T) ∧
      (∀ s ≤ T, σ (g s) = s) ∧ ∀ t ≤ g T, g (σ t) = t := by
  let Φ : ℝ≥0 ≃o ℝ≥0 := (ext_strictMono h).orderIsoOfSurjective _ (ext_surjective h)
  have hΦ : ∀ s, Φ s = ext g T s := fun _ => rfl
  have hgle : ∀ s, g s ≤ g T := fun s => by
    rcases le_total s T with hs | hs
    · exact h.mono hs
    · exact (h.const s hs).le
  have hsymm : ∀ s ≤ T, Φ.symm (g s) = s := by
    intro s hs
    rw [OrderIso.symm_apply_eq, hΦ, ext_of_le hs]
  have hval : ∀ t ≤ g T, Φ.symm t ≤ T ∧ g (Φ.symm t) = t := by
    intro t ht
    have h₁ : Φ.symm t ≤ T := by
      rw [OrderIso.symm_apply_le, hΦ, ext_of_le le_rfl]
      exact ht
    refine ⟨h₁, ?_⟩
    have h₂ := Φ.apply_symm_apply t
    rwa [hΦ, ext_of_le h₁] at h₂
  refine ⟨fun t => min (Φ.symm t) T, Φ.symm.continuous.min continuous_const, fun t t' htt' =>
    min_le_min_right _ (Φ.symm.monotone htt'), ?_, fun t => min_le_right _ _, ?_, ?_⟩
  · intro t
    rw [clockInverse]
    by_cases ht : t < g T
    · obtain ⟨hs₀, hgs₀⟩ := hval t ht.le
      set s₀ := Φ.symm t with hs₀def
      have hlt : s₀ < T := by
        refine lt_of_le_of_ne hs₀ fun heq => ?_
        rw [heq] at hgs₀
        exact ht.ne' hgs₀
      have hinf : (⨅ s ∈ {s : ℝ≥0 | t < g s}, (s : ℝ≥0∞)) = s₀ := by
        refine le_antisymm ?_ (le_iInf₂ fun s hs => ?_)
        · by_contra hcon
          obtain ⟨r, hr₁, hr₂⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (not_le.1 hcon)
          have hr₁' : s₀ < r := ENNReal.coe_lt_coe.1 hr₁
          have hmem : min r T ∈ {s : ℝ≥0 | t < g s} := by
            change t < g (min r T)
            rw [← hgs₀]
            exact h.strict (mem_Iic.2 hs₀) (mem_Iic.2 (min_le_right _ _)) (lt_min hr₁' hlt)
          have hle := iInf₂_le (f := fun (s : ℝ≥0) (_ : s ∈ {s : ℝ≥0 | t < g s}) => (s : ℝ≥0∞)) _ hmem
          exact absurd (hr₂.trans_le (hle.trans (ENNReal.coe_le_coe.2 (min_le_left _ _)))) (lt_irrefl _)
        · refine ENNReal.coe_le_coe.2 ?_
          by_contra hcon
          have hle := h.mono (not_le.1 hcon).le
          rw [hgs₀] at hle
          exact absurd hs (not_lt.2 hle)
      change _ = ((min (Φ.symm t) T : ℝ≥0) : ℝ≥0∞)
      rw [hinf, min_eq_left (ENNReal.coe_le_coe.2 hs₀), min_eq_left hs₀]
    · have hempty : ∀ s, ¬ t < g s := fun s hs => ht (hs.trans_le (hgle s))
      have hinf : (⨅ s ∈ {s : ℝ≥0 | t < g s}, (s : ℝ≥0∞)) = ⊤ := by
        simp [hempty]
      have hTle : T ≤ Φ.symm t := by
        rw [OrderIso.le_symm_apply, hΦ, ext_of_le le_rfl]
        exact not_lt.1 ht
      change _ = ((min (Φ.symm t) T : ℝ≥0) : ℝ≥0∞)
      rw [hinf, min_eq_right le_top, min_eq_right hTle]
  · intro s hs
    change min (Φ.symm (g s)) T = s
    rw [hsymm s hs, min_eq_left hs]
  · intro t ht
    obtain ⟨h₁, h₂⟩ := hval t ht
    change g (min (Φ.symm t) T) = t
    rw [min_eq_left h₁, h₂]

end IsClock

/-- The inverse of a clock, as a finite time. -/
noncomputable def clockTime (g : ℝ≥0 → ℝ≥0) (T : ℝ≥0) (t : ℝ≥0) : ℝ≥0 := (clockInverse g T t).toNNReal

namespace IsClock

variable {g : ℝ≥0 → ℝ≥0} {T : ℝ≥0}

lemma coe_clockTime (h : IsClock g T) (t : ℝ≥0) : (clockTime g T t : ℝ≥0∞) = clockInverse g T t := by
  obtain ⟨σ, -, -, h₁, -⟩ := h.exists_inverse
  simp [clockTime, h₁]

lemma continuous_clockTime (h : IsClock g T) : Continuous (clockTime g T) := by
  obtain ⟨σ, h₀, -, h₁, -⟩ := h.exists_inverse
  have : clockTime g T = σ := by
    ext t
    simp [clockTime, h₁]
  rwa [this]

lemma monotone_clockTime (h : IsClock g T) : Monotone (clockTime g T) := by
  obtain ⟨σ, -, h₀, h₁, -⟩ := h.exists_inverse
  have : clockTime g T = σ := by
    ext t
    simp [clockTime, h₁]
  rwa [this]

lemma clockTime_le (h : IsClock g T) (t : ℝ≥0) : clockTime g T t ≤ T := by
  obtain ⟨σ, -, -, h₁, h₂, -⟩ := h.exists_inverse
  simpa [clockTime, h₁] using h₂ t

lemma clockTime_clock (h : IsClock g T) {s : ℝ≥0} (hs : s ≤ T) : clockTime g T (g s) = s := by
  obtain ⟨σ, -, -, h₁, -, h₂, -⟩ := h.exists_inverse
  simpa [clockTime, h₁] using h₂ s hs

lemma clock_clockTime (h : IsClock g T) {t : ℝ≥0} (ht : t ≤ g T) : g (clockTime g T t) = t := by
  obtain ⟨σ, -, -, h₁, -, -, h₂⟩ := h.exists_inverse
  simpa [clockTime, h₁] using h₂ t ht

/-- The inverse maps `[g a, g b]` to `[a, b]`. -/
lemma clockTime_mem_Icc (h : IsClock g T) {a b t : ℝ≥0} (hb : b ≤ T) (ha : g a ≤ t) (hab : a ≤ b) (ht : t ≤ g b) :
    clockTime g T t ∈ Icc a b := by
  have ha' : a ≤ T := hab.trans hb
  constructor
  · calc a = clockTime g T (g a) := (h.clockTime_clock ha').symm
      _ ≤ clockTime g T t := h.monotone_clockTime ha
  · calc clockTime g T t ≤ clockTime g T (g b) := h.monotone_clockTime ht
      _ = b := h.clockTime_clock hb

end IsClock

variable {d : ℕ} {D U : Set (Euc d)} {μ : Measure (Euc d)} {A : BrownianPath d → ℝ≥0 → ℝ≥0}

/-! ### The PCAF is a clock -/

lemma measurable_shiftPath_const (q : ℝ≥0) : Measurable (shiftPath (d := d) q) :=
  ContinuousMap.measurable_iff_eval.2 fun t => (continuous_eval_const (q + t)).measurable

/-- `valueUpTo` at a finite time, for a nondecreasing function. -/
lemma valueUpTo_eq_coe_of_monotone {a : ℝ≥0 → ℝ≥0} (ha : Monotone a) (T : ℝ≥0) : valueUpTo a T = a T := by
  refine le_antisymm (iSup_le fun t => ?_) ?_
  · split_ifs with ht
    · exact ENNReal.coe_le_coe.2 (ha (ENNReal.coe_le_coe.1 ht))
    · exact zero_le
  · refine le_trans ?_ (le_iSup _ T)
    simp

/-- After a fixed time before `τ_D`, the PCAF of the shifted path is positive (the Markov property of `B` and the full support of `A`). -/
theorem ae_clock_shift_pos (hDo : IsOpen D) (hA : IsRevuzPCAF D μ A) (hF : HasFullSupport D A) (x : Euc d) (q : ℝ≥0)
    {r : ℝ≥0} (hr : 0 < r) :
    ∀ᵐ ω ∂euclideanWienerLaw d, (q : ℝ≥0∞) < pathExitTime D (startAt x ω) → 0 < A (shiftPath q (startAt x ω)) r := by
  classical
  have hτ := isStoppingTime_const (speedTwoFiltration d) q
  have hS : MeasurableSet[speedTwoFiltration d q] {ω | (q : ℝ≥0∞) < pathExitTime D (startAt x ω)} := by
    have hset : {ω | (q : ℝ≥0∞) < pathExitTime D (startAt x ω)} = {ω | pathExitTime D (startAt x ω) ≤ (q : ℝ≥0∞)}ᶜ := by
      ext ω
      exact (not_le (a := pathExitTime D (startAt x ω)) (b := (q : ℝ≥0∞))).symm
    rw [hset]
    exact (isStoppingTime_pathExitTime hDo x q).compl
  have hg : Measurable[hτ.measurableSpace] (({ω | (q : ℝ≥0∞) < pathExitTime D (startAt x ω)}).indicator (1 : BrownianPath d → ℝ≥0∞)) := by
    rw [IsStoppingTime.measurableSpace_const]
    exact Measurable.indicator (f := (1 : BrownianPath d → ℝ≥0∞)) (@measurable_const ℝ≥0∞ _ _ (speedTwoFiltration d q) 1) hS
  have hZ : MeasurableSet {f : BrownianPath d | A f r = 0} := (hA.measurable r) (measurableSet_singleton 0)
  have hFm : Measurable (({f : BrownianPath d | A f r = 0}).indicator (1 : BrownianPath d → ℝ≥0∞)) :=
    measurable_one.indicator hZ
  have key := lintegral_mul_shift_startAt (τ := fun _ => (q : ℝ≥0∞)) hτ (ae_of_all _ fun _ => ENNReal.coe_ne_top) x hg hFm
  have hzero : ∀ y ∈ D, brownianLIntegral y (({f : BrownianPath d | A f r = 0}).indicator 1) = 0 := by
    intro y hy
    rw [brownianLIntegral]
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
    filter_upwards [hF y hy] with ω hω
    have : A (startAt y ω) r ≠ 0 := (hω r hr).ne'
    simp [this]
  have hRHS : ∫⁻ ω, ({ω | (q : ℝ≥0∞) < pathExitTime D (startAt x ω)}).indicator (1 : BrownianPath d → ℝ≥0∞) ω *
      brownianLIntegral (startAt x ω ((q : ℝ≥0∞).toNNReal)) (({f : BrownianPath d | A f r = 0}).indicator 1)
      ∂euclideanWienerLaw d = 0 := by
    refine (lintegral_congr (g := fun _ => 0) fun ω => ?_).trans lintegral_zero
    by_cases hω : (q : ℝ≥0∞) < pathExitTime D (startAt x ω)
    · have hy : startAt x ω q ∈ D := mem_of_lt_pathExitTime hω
      simp only [ENNReal.toNNReal_coe]
      rw [hzero _ hy, mul_zero]
    · simp [indicator_of_notMem (show ω ∉ {ω | (q : ℝ≥0∞) < pathExitTime D (startAt x ω)} from hω)]
  rw [hRHS] at key
  have hSm : MeasurableSet {ω | (q : ℝ≥0∞) < pathExitTime D (startAt x ω)} := (speedTwoFiltration d).le q _ hS
  have hmeas : Measurable fun ω => ({ω | (q : ℝ≥0∞) < pathExitTime D (startAt x ω)}).indicator (1 : BrownianPath d → ℝ≥0∞) ω *
      ({f : BrownianPath d | A f r = 0}).indicator 1 (shiftPath (q : ℝ≥0∞).toNNReal (startAt x ω)) := by
    refine (measurable_one.indicator hSm).mul (hFm.comp ?_)
    exact (measurable_shiftPath_const _).comp (measurable_startAt x)
  filter_upwards [(lintegral_eq_zero_iff hmeas).1 key] with ω hω hlt
  by_contra hcon
  have hA0 : A (shiftPath q (startAt x ω)) r = 0 := by simpa using hcon
  have : ({ω | (q : ℝ≥0∞) < pathExitTime D (startAt x ω)}).indicator (1 : BrownianPath d → ℝ≥0∞) ω *
      ({f : BrownianPath d | A f r = 0}).indicator 1 (shiftPath (q : ℝ≥0∞).toNNReal (startAt x ω)) = 1 := by
    rw [indicator_of_mem (show ω ∈ {ω | (q : ℝ≥0∞) < pathExitTime D (startAt x ω)} from hlt),
      indicator_of_mem (by simpa using hA0)]
    simp
  have h0 := hω
  simp only [Pi.zero_apply] at h0
  rw [h0] at this
  exact zero_ne_one this

/-- **Paper Lemma 1.5(v).** Almost surely, `τ_D < ∞` and the PCAF is a clock with lifetime `τ_D`: strictly increasing on `[0, τ_D]`. -/
theorem ae_isClock (hd : 1 ≤ d) (hDo : IsOpen D) (hDb : Bornology.IsBounded D) (hA : IsRevuzPCAF D μ A)
    (hF : HasFullSupport D A) {x : Euc d} (hx : x ∈ D) :
    ∀ᵐ ω ∂euclideanWienerLaw d, pathExitTime D (startAt x ω) ≠ ⊤ ∧
      IsClock (A (startAt x ω)) (pathExitTime D (startAt x ω)).toNNReal := by
  let u : ℕ → ℝ≥0 := denseSeq ℝ≥0
  have hu : DenseRange u := denseRange_denseSeq ℝ≥0
  let r : ℕ → ℝ≥0 := fun k => 1 / (k + 1 : ℝ≥0)
  have hr : ∀ k, 0 < r k := fun k => by simp only [r]; positivity
  have hshift : ∀ᵐ ω ∂euclideanWienerLaw d, ∀ i k, (u i : ℝ≥0∞) < pathExitTime D (startAt x ω) →
      0 < A (shiftPath (u i) (startAt x ω)) (r k) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun k => ae_clock_shift_pos hDo hA hF x (u i) (hr k)
  filter_upwards [hA.pathwise x hx, ae_pathExitTime_ne_top hd hDb x, hshift] with ω hpath hT hshiftω
  obtain ⟨h0, hmono, hcont, hconst, hadd⟩ := hpath
  set f := startAt x ω with hf
  set T := (pathExitTime D f).toNNReal with hTdef
  have hTcoe : (T : ℝ≥0∞) = pathExitTime D f := ENNReal.coe_toNNReal hT
  refine ⟨hT, h0, hmono, hcont, ?_, ?_⟩
  · intro s _ s' hs' hss'
    have hs'T : s' ≤ T := hs'
    obtain ⟨i, hi⟩ := hu.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hss')
    have hqs : s < u i := hi.1
    have hqs' : u i < s' := hi.2
    have hqT : (u i : ℝ≥0∞) < pathExitTime D f := by
      rw [← hTcoe]
      exact ENNReal.coe_lt_coe.2 (hqs'.trans_le hs'T)
    -- a small step `r k ≤ s' - u i`
    obtain ⟨k, hk⟩ : ∃ k, r k ≤ s' - u i := by
      have hpos : 0 < s' - u i := tsub_pos_of_lt hqs'
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
      exact ⟨k, hk.le⟩
    have hle : u i + r k ≤ s' := by
      calc u i + r k ≤ u i + (s' - u i) := by gcongr
        _ = s' := add_tsub_cancel_of_le hqs'.le
    calc A f s ≤ A f (u i) := hmono hqs.le
      _ < A f (u i) + A (shiftPath (u i) f) (r k) := lt_add_of_pos_right _ (hshiftω i k hqT)
      _ = A f (u i + r k) := (hadd (u i) (r k) hqT).symm
      _ ≤ A f s' := hmono hle
  · intro t ht
    have h₁ := hconst t (by rw [← hTcoe]; exact ENNReal.coe_le_coe.2 ht)
    rw [← hTcoe, valueUpTo_eq_coe_of_monotone hmono] at h₁
    exact ENNReal.coe_inj.1 h₁

/-! ### The time change along a clock -/

lemma inverseTime_eq_clockInverse {f : BrownianPath d} (hT : pathExitTime D f ≠ ⊤) (t : ℝ≥0) :
    inverseTime D A f t = clockInverse (A f) (pathExitTime D f).toNNReal t := by
  rw [inverseTime, clockInverse, ENNReal.coe_toNNReal hT]

/-- Along a clock, `X_t = f(τ_t)`. -/
theorem timeChangedPath_apply_of_isClock {f : BrownianPath d} (hT : pathExitTime D f ≠ ⊤)
    (hc : IsClock (A f) (pathExitTime D f).toNNReal) (t : ℝ≥0) :
    timeChangedPath D A f t = f (clockTime (A f) (pathExitTime D f).toNNReal t) := by
  have hfun : (fun t : ℝ≥0 => f (inverseTime D A f t).toNNReal) =
      fun t => f (clockTime (A f) (pathExitTime D f).toNNReal t) := by
    ext1 t
    rw [inverseTime_eq_clockInverse hT]
    rfl
  have hcont : Continuous fun t : ℝ≥0 => f (inverseTime D A f t).toNNReal := by
    rw [hfun]
    exact f.continuous.comp hc.continuous_clockTime
  rw [timeChangedPath, dite_eq_left_of_eq_true (eq_true hcont)]
  exact congrFun hfun t

/-- `X_{A_s} = B_s` for `s ≤ τ_D`. -/
theorem timeChangedPath_clock {f : BrownianPath d} (hT : pathExitTime D f ≠ ⊤)
    (hc : IsClock (A f) (pathExitTime D f).toNNReal) {s : ℝ≥0} (hs : s ≤ (pathExitTime D f).toNNReal) :
    timeChangedPath D A f (A f s) = f s := by
  rw [timeChangedPath_apply_of_isClock hT hc, hc.clockTime_clock hs]

/-! ### Measurability -/

/-- A random continuous path is a.e. measurable if its values at the times of a dense sequence are. -/
theorem aemeasurable_continuousMap_of_eval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → C(ℝ≥0, Euc d)}
    (h : ∀ i, AEMeasurable (fun ω => Z ω (denseSeq ℝ≥0 i)) P) : AEMeasurable Z P := by
  classical
  let u : ℕ → ℝ≥0 := denseSeq ℝ≥0
  have hu : DenseRange u := denseRange_denseSeq ℝ≥0
  choose g hg hgeq using h
  have hall : ∀ᵐ ω ∂P, ∀ i, Z ω (u i) = g i ω := ae_all_iff.2 hgeq
  let N : Set Ω := toMeasurable P {ω | ¬ ∀ i, Z ω (u i) = g i ω}
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : P N = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 hall
  have hNsub : ∀ ω, ω ∉ N → ∀ i, Z ω (u i) = g i ω := by
    intro ω hω
    by_contra hcon
    exact hω (subset_toMeasurable _ _ hcon)
  let Z' : Ω → C(ℝ≥0, Euc d) := fun ω => if ω ∈ N then 0 else Z ω
  have hZ'i : ∀ i, Measurable fun ω => Z' ω (u i) := by
    intro i
    have : (fun ω => Z' ω (u i)) = fun ω => if ω ∈ N then 0 else g i ω := by
      ext1 ω
      by_cases hω : ω ∈ N
      · simp [Z', hω]
      · simp [Z', hω, hNsub ω hω i]
    rw [this]
    exact Measurable.ite hNm measurable_const (hg i)
  have hZ' : Measurable Z' := by
    refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
    obtain ⟨w, hw, hwt⟩ := mem_closure_iff_seq_limit.1 (hu t)
    choose v hv using hw
    have hv' : Tendsto (fun k => u (v k)) atTop (𝓝 t) := by simpa only [hv] using hwt
    refine measurable_of_tendsto_metrizable (f := fun k ω => Z' ω (u (v k))) (fun k => hZ'i (v k)) ?_
    refine tendsto_pi_nhds.2 fun ω => ?_
    exact (Z' ω).continuous.continuousAt.tendsto.comp hv'
  refine ⟨Z', hZ', ?_⟩
  have hNc : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  filter_upwards [hNc] with ω hω
  simp [Z', hω]

/-- The inverse of `A` read along the times of a dense sequence: a measurable functional. -/
noncomputable def denseInverse (A : BrownianPath d → ℝ≥0 → ℝ≥0) (D : Set (Euc d)) (f : BrownianPath d) (t : ℝ≥0) : ℝ≥0∞ :=
  open Classical in
  min (⨅ i, if t < A f (denseSeq ℝ≥0 i) then ((denseSeq ℝ≥0 i : ℝ≥0) : ℝ≥0∞) else ⊤) (pathExitTime D f)

lemma measurable_denseInverse (hA : ∀ t, Measurable fun f => A f t) (hDo : IsOpen D) (t : ℝ≥0) :
    Measurable fun f => denseInverse A D f t := by
  classical
  refine Measurable.min (Measurable.iInf fun i => ?_) (measurable_pathExitTime hDo)
  exact Measurable.ite (measurableSet_lt measurable_const (hA _)) measurable_const measurable_const

lemma denseInverse_eq_inverseTime {f : BrownianPath d} (hc : Continuous (A f)) (t : ℝ≥0) :
    denseInverse A D f t = inverseTime D A f t := by
  classical
  rw [denseInverse, inverseTime]
  congr 1
  refine le_antisymm ?_ (le_iInf fun i => ?_)
  · refine le_iInf₂ fun s hs => ?_
    refine le_of_forall_gt fun r hr => ?_
    obtain ⟨r', hr₁, hr₂⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hr
    have hopen : IsOpen ({s : ℝ≥0 | t < A f s} ∩ Iio r') :=
      (isOpen_lt continuous_const hc).inter isOpen_Iio
    obtain ⟨i, hi⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open hopen ⟨s, hs, ENNReal.coe_lt_coe.1 hr₁⟩
    refine lt_of_le_of_lt (iInf_le _ i) ?_
    have hlt : t < A f (denseSeq ℝ≥0 i) := hi.1
    simp only [hlt, ↓reduceIte]
    exact (ENNReal.coe_lt_coe.2 hi.2).trans hr₂
  · split_ifs with hi
    · exact iInf₂_le (f := fun (s : ℝ≥0) (_ : s ∈ {s : ℝ≥0 | t < A f s}) => (s : ℝ≥0∞)) _ hi
    · exact le_top

/-- The time-changed path is a.e. measurable. -/
theorem aemeasurable_timeChangedPath (hd : 1 ≤ d) (hDo : IsOpen D) (hDb : Bornology.IsBounded D) (hA : IsRevuzPCAF D μ A)
    (hF : HasFullSupport D A) {x : Euc d} (hx : x ∈ D) :
    AEMeasurable (fun ω => timeChangedPath D A (startAt x ω)) (euclideanWienerLaw d) := by
  refine aemeasurable_continuousMap_of_eval fun i => ?_
  set t := denseSeq ℝ≥0 i
  have hmeas : Measurable fun ω => startAt x ω (denseInverse A D (startAt x ω) t).toNNReal := by
    have hc : Continuous fun q : BrownianPath d × ℝ≥0 => q.1 q.2 := continuous_eval
    refine hc.measurable.comp ((measurable_startAt x).prodMk ?_)
    exact ENNReal.measurable_toNNReal.comp ((measurable_denseInverse hA.measurable hDo t).comp (measurable_startAt x))
  refine ⟨_, hmeas, ?_⟩
  filter_upwards [ae_isClock hd hDo hDb hA hF hx] with ω ⟨hT, hc⟩
  rw [timeChangedPath_apply_of_isClock hT hc, denseInverse_eq_inverseTime hc.cont, inverseTime_eq_clockInverse hT]
  rfl

/-- **The first clause of `UniformWalkConvergence`**: the target path is a.e. measurable. -/
theorem aemeasurable_targetPath (hd : 1 ≤ d) (hUo : IsOpen U) (hDo : IsOpen D) (hDb : Bornology.IsBounded D)
    (hA : IsRevuzPCAF D μ A) (hF : HasFullSupport D A) {z : Euc d} (hz : z ∈ D) :
    AEMeasurable (targetPath U D A z) (euclideanWienerLaw d) :=
  (measurable_stoppedPath hUo).comp_aemeasurable (aemeasurable_timeChangedPath hd hDo hDb hA hF hz)

end ParameterizedWalk
