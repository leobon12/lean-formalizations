import ParameterizedWalk.Walk.LocalStopped
import ReflectedWalk.UniquenessGeneralSide

/-!
# The resolvent of the stopped walk (PW-WP3C)

For a reflected walk and `S ⊆ V`, let `margin 𝓧 S z v t = P_z[walkStoppedAt S t = v]`, the one-time marginal of the walk stopped at the
hitting time `T` of `Sᶜ`. Its Laplace transform in `t` is expressed through hitting laws:

* `lintegral_stoppedOccupation`: `E_z[Ψ_v] = ∫_0^∞ e^{-λ t} margin 𝓧 S z v t dt` (Tonelli), `Ψ_v = stoppedOccupation S λ v`;
* `lintegral_occupation_of_notMem`: for `v ∉ S`, `E_z[Ψ_v] = E_z[1_{X_T = v} e^{-λ T}] ∫_0^∞ e^{-λ t} dt`;
* `lintegral_occupation_hit`: for `y ∈ S`, `E_z[Ψ_y] = E_z[1_{X_{T'} = y} e^{-λ T'}] E_y[Ψ_y]`, `T'` the hitting time of
  `(S \ {y})ᶜ` (strong Markov at `T'`);
* `lintegral_occupation_exit`: for `y ∈ S`, the first step from `y`: `E_y[Ψ_y] = E_y[∫_0^σ e^{-λ t} dt] +
  ∑_{v ∈ S} E_y[1_{X_σ = v} e^{-λσ}] E_v[Ψ_y]`, `σ` the exit time from `y` (strong Markov at `σ`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

universe u

namespace ParameterizedWalk

open ReflectedWalk Theorem16

variable {V : Type u} {S : Set V}

/-! ## Pathwise identities -/

section Pathwise

variable {γ : Trajectory V}

open Classical in
/-- The occupation indicator. -/
noncomputable def occIndicator (S : Set V) (v : V) (γ : Trajectory V) (t : ℝ≥0) : ℝ≥0∞ :=
  if walkStoppedAt S t γ = some v then 1 else 0

lemma occIndicator_le_one (S : Set V) (v : V) (γ : Trajectory V) (t : ℝ≥0) : occIndicator S v γ t ≤ 1 := by
  classical
  unfold occIndicator
  split_ifs <;> simp

/-- A first visit identifies the hitting time. -/
lemma hitT_eq_of_first {A : Set V} {t : ℝ≥0} (h1 : γ t ∈ some '' A) (h2 : ∀ r < t, γ r ∉ some '' A) :
    hitT A γ = t := by
  refine le_antisymm (hitT_le_of_mem_image h1) ?_
  cases hs : hitT A γ with
  | top => exact le_top
  | coe s =>
    refine WithTop.coe_le_coe.2 (not_lt.1 fun hst => ?_)
    obtain ⟨r, -, r2, h3⟩ := exists_hit_lt hs (tsub_pos_of_lt hst)
    rw [add_tsub_cancel_of_le hst.le] at r2
    exact h2 r r2 h3

/-- **Renewal at the hitting time of `(S \ {y})ᶜ`, pathwise.** -/
theorem laplaceInt_occIndicator_hit (hreg : RightRegular γ) {y : V} (hy : y ∈ S) (lam : ℝ) :
    laplaceInt lam (occIndicator S y γ) =
      (stopEvent (fun t (γ : Trajectory V) => γ t) (hitT (S \ {y})ᶜ) y).indicator
        (fun γ => ENNReal.ofReal (Real.exp (-lam * ((hitT (S \ {y})ᶜ γ).untopA : ℝ≥0))) *
          laplaceInt lam (occIndicator S y (shiftTraj (hitT (S \ {y})ᶜ γ).untopA γ))) γ := by
  classical
  set A : Set V := (S \ {y})ᶜ with hA
  have hyA : y ∈ A := by simp [hA]
  have hSA : ∀ p, p ∉ S → p ∈ A := fun p hp hp' => hp hp'.1
  have hAy : ∀ p ∈ A, p ≠ y → p ∉ S := fun p hp hne hS => hp ⟨hS, hne⟩
  have hzero : ∀ (h : ∀ t, occIndicator S y γ t = 0), laplaceInt lam (occIndicator S y γ) = 0 := fun h => by
    rw [laplaceInt_congr h, laplaceInt_zero]
  have hval : ∀ t, walkStoppedAt S t γ = some y → (∀ r ≤ t, γ r ∉ some '' Sᶜ) ∧ γ t = some y := fun t ht =>
    (stoppedAt_eq_some_of_mem hreg hy).1 ht
  cases hT : hitT A γ with
  | top =>
    have hnot : γ ∉ stopEvent (fun t (γ : Trajectory V) => γ t) (hitT A) y := fun h => h.1 hT
    rw [indicator_of_notMem hnot, hzero]
    intro t
    simp only [occIndicator]
    rw [ite_eq_right_iff]
    intro ht
    exact absurd ⟨y, hyA, (hval t ht).2.symm⟩ (hitT_eq_top_iff.1 hT t)
  | coe a =>
    have hun : (hitT A γ).untopA = a := by rw [hT]; rfl
    by_cases hγa : γ a = some y
    · have hmem : γ ∈ stopEvent (fun t (γ : Trajectory V) => γ t) (hitT A) y := by
        refine ⟨by rw [hT]; exact WithTop.coe_ne_top, ?_⟩
        show γ (hitT A γ).untopA = some y
        rw [hun, hγa]
      rw [indicator_of_mem hmem, hun]
      have hlow : ∀ r < a, γ r ∉ some '' A := fun r hr =>
        notMem_of_lt_hitT (by rw [hT]; exact WithTop.coe_lt_coe.2 hr)
      have halive : ∀ r ≤ a, γ r ∉ some '' Sᶜ := by
        intro r hr
        rcases hr.eq_or_lt with rfl | hlt
        · rintro ⟨p, hp, hpv⟩
          rw [hγa] at hpv
          exact hp (Option.some.inj hpv ▸ hy)
        · rintro ⟨p, hp, hpv⟩
          exact hlow r hlt ⟨p, hSA p hp, hpv⟩
      rw [laplaceInt_eq_of_lt_eq_zero lam (a := a)]
      · refine congrArg _ (laplaceInt_congr fun s => ?_)
        simp only [occIndicator, stoppedAt_shift hreg halive s]
      · intro t ht
        simp only [occIndicator]
        rw [ite_eq_right_iff]
        intro hs
        exact absurd ⟨y, hyA, (hval t hs).2.symm⟩ (hlow t ht)
    · have hnot : γ ∉ stopEvent (fun t (γ : Trajectory V) => γ t) (hitT A) y := by
        rintro ⟨-, h⟩
        apply hγa
        have : γ (hitT A γ).untopA = some y := h
        rwa [hun] at this
      rw [indicator_of_notMem hnot, hzero]
      intro t
      simp only [occIndicator]
      rw [ite_eq_right_iff]
      intro hs
      obtain ⟨h1, h2⟩ := hval t hs
      have hat : a ≤ t := WithTop.coe_le_coe.1 (hT ▸ hitT_le_of_mem_image ⟨y, hyA, h2.symm⟩)
      rcases hit_or_none_of_hitT_eq hreg hT with ⟨p, hp, hpv⟩ | hnone
      · have hpy : p ≠ y := fun h => hγa (by rw [← hpv, h])
        exact absurd ⟨p, hAy p hp hpy, hpv⟩ (h1 a hat)
      · have hlt : a < t := by
          refine lt_of_le_of_ne hat fun h => ?_
          rw [← h, hnone] at h2
          exact absurd h2 (by simp)
        obtain ⟨ε, hε, hav⟩ := hreg.2 a hnone y
        obtain ⟨r, r1, r2, p, hp, hpv⟩ := exists_hit_lt hT (lt_min hε (tsub_pos_of_lt hlt))
        have hrε : r < a + ε := r2.trans_le (by gcongr; exact min_le_left _ _)
        have hrt : r < t := by
          have : r < a + (t - a) := r2.trans_le (by gcongr; exact min_le_right _ _)
          rwa [add_tsub_cancel_of_le hat] at this
        have har : a < r := by
          refine lt_of_le_of_ne r1 fun h => ?_
          rw [← h, hnone] at hpv
          exact absurd hpv (by simp)
        have hpy : p ≠ y := fun h => hav r ⟨har, hrε⟩ (by rw [← hpv, h])
        exact absurd ⟨p, hAy p hp hpy, hpv⟩ (h1 r hrt.le)

/-- **The stopped value off `S`, pathwise.** -/
theorem laplaceInt_occIndicator_of_notMem (hreg : RightRegular γ) {v : V} (hv : v ∉ S) (lam : ℝ) :
    laplaceInt lam (occIndicator S v γ) =
      (stopEvent (fun t (γ : Trajectory V) => γ t) (hitT Sᶜ) v).indicator
        (fun γ => ENNReal.ofReal (Real.exp (-lam * ((hitT Sᶜ γ).untopA : ℝ≥0))) * laplaceInt lam (fun _ => 1)) γ := by
  classical
  have hval : ∀ t, walkStoppedAt S t γ = some v → ∃ t' ≤ t, γ t' = some v ∧ ∀ r < t', γ r ∉ some '' Sᶜ := fun t ht =>
    (stoppedAt_eq_some_of_notMem hreg hv).1 ht
  by_cases hex : ∃ a, γ a = some v ∧ ∀ r < a, γ r ∉ some '' Sᶜ
  · obtain ⟨a, h1, h2⟩ := hex
    have hT : hitT Sᶜ γ = a := hitT_eq_of_first ⟨v, hv, h1.symm⟩ h2
    have hun : (hitT Sᶜ γ).untopA = a := by rw [hT]; rfl
    have hmem : γ ∈ stopEvent (fun t (γ : Trajectory V) => γ t) (hitT Sᶜ) v := by
      refine ⟨by rw [hT]; exact WithTop.coe_ne_top, ?_⟩
      show γ (hitT Sᶜ γ).untopA = some v
      rw [hun, h1]
    rw [indicator_of_mem hmem, hun, laplaceInt_eq_of_lt_eq_zero lam (a := a)]
    · refine congrArg _ (laplaceInt_congr fun s => ?_)
      have : walkStoppedAt S (s + a) γ = some v :=
        (stoppedAt_eq_some_of_notMem hreg hv).2 ⟨a, le_add_self, h1, h2⟩
      simp [occIndicator, this]
    · intro t ht
      simp only [occIndicator]
      rw [ite_eq_right_iff]
      intro hs
      obtain ⟨t', ht', h3, h4⟩ := hval t hs
      exact (h2 t' (ht'.trans_lt ht) ⟨v, hv, h3.symm⟩).elim
  · have hnot : γ ∉ stopEvent (fun t (γ : Trajectory V) => γ t) (hitT Sᶜ) v := by
      rintro ⟨h1, h2⟩
      cases hT : hitT Sᶜ γ with
      | top => exact h1 hT
      | coe a =>
        refine hex ⟨a, ?_, fun r hr => notMem_of_lt_hitT (by rw [hT]; exact WithTop.coe_lt_coe.2 hr)⟩
        have : γ (hitT Sᶜ γ).untopA = some v := h2
        rw [hT] at this
        exact this
    rw [indicator_of_notMem hnot, laplaceInt_congr (g := fun _ => 0), laplaceInt_zero]
    intro t
    simp only [occIndicator]
    rw [ite_eq_right_iff]
    intro hs
    obtain ⟨t', -, h3, h4⟩ := hval t hs
    exact absurd ⟨t', h3, h4⟩ hex

/-- **Renewal at the exit from `y`, pathwise.** The trajectory sits at `y ∈ S` on `[0, a)` and is at the vertex `v` at time `a`. -/
theorem laplaceInt_occIndicator_exit (hreg : RightRegular γ) {y v : V} (hy : y ∈ S) {a : ℝ≥0}
    (hstay : ∀ r < a, γ r = some y) (hv : γ a = some v) (lam : ℝ) :
    laplaceInt lam (occIndicator S y γ) = laplaceUpTo lam a + (open Classical in if v ∈ S then
      ENNReal.ofReal (Real.exp (-lam * a)) * laplaceInt lam (occIndicator S y (shiftTraj a γ)) else 0) := by
  classical
  have hlow : ∀ r < a, γ r ∉ some '' Sᶜ := by
    rintro r hr ⟨p, hp, hpv⟩
    rw [hstay r hr] at hpv
    exact hp (Option.some.inj hpv ▸ hy)
  rw [laplaceInt_split lam _ a]
  congr 1
  · refine laplaceInt_congr fun t => ?_
    by_cases ht : t < a
    · have hs : walkStoppedAt S t γ = some y :=
        (stoppedAt_eq_some_of_mem hreg hy).2 ⟨fun r hr => hlow r (hr.trans_lt ht), hstay t ht⟩
      simp [occIndicator, ht, hs]
    · simp [ht]
  · by_cases hvS : v ∈ S
    · have halive : ∀ r ≤ a, γ r ∉ some '' Sᶜ := by
        intro r hr
        rcases hr.eq_or_lt with rfl | hlt
        · rintro ⟨p, hp, hpv⟩
          rw [hv] at hpv
          exact hp (Option.some.inj hpv ▸ hvS)
        · exact hlow r hlt
      simp only [hvS, ↓reduceIte]
      refine congrArg _ (laplaceInt_congr fun s => ?_)
      simp only [occIndicator, stoppedAt_shift hreg halive s]
    · simp only [hvS, ↓reduceIte]
      rw [laplaceInt_congr (g := fun _ => 0), laplaceInt_zero, mul_zero]
      intro s
      simp only [occIndicator]
      rw [ite_eq_right_iff]
      intro hs
      have := (stoppedAt_eq_some_of_mem hreg hy).1 hs
      exact absurd ⟨v, hvS, hv.symm⟩ (this.1 a le_add_self)

end Pathwise

/-! ## Integrated forms -/

section Integrated

variable [Countable V] {G : ConductanceGraph V} {w : V → ℝ} {hmin : G.EnergyMinimizer} {𝓧 : ProcessFamily V}

/-- The one-time marginal of the stopped walk. -/
noncomputable def margin (𝓧 : ProcessFamily V) (S : Set V) (z v : V) (t : ℝ≥0) : ℝ≥0∞ :=
  𝓧.P z {ω | walkStoppedAt S t (𝓧.trajectory ω) = some v}

omit [Countable V] in
lemma measurable_trajectory (𝓧 : ProcessFamily V) : Measurable 𝓧.trajectory :=
  measurable_pi_iff.mpr fun t => 𝓧.measurable_X t

omit [Countable V] in
lemma margin_le_one (𝓧 : ProcessFamily V) (S : Set V) (z v : V) (t : ℝ≥0) : margin 𝓧 S z v t ≤ 1 :=
  prob_le_one

/-- The section of the jointly measurable set is the event of `margin`. -/
lemma law_stoppedJoint_section (h : IsReflectedWalk G w hmin 𝓧) (z v : V) (t : ℝ≥0) :
    𝓧.law z {γ | (γ, t) ∈ stoppedJoint S v} = margin 𝓧 S z v t := by
  have hms : MeasurableSet {γ : Trajectory V | (γ, t) ∈ stoppedJoint S v} :=
    measurable_prodMk_right (measurableSet_stoppedJoint S v)
  rw [ProcessFamily.law, Measure.map_apply (measurable_trajectory 𝓧) hms, margin]
  refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [ae_rightRegular h z] with ω hω
  exact stoppedJoint_iff hω

lemma measurable_margin (h : IsReflectedWalk G w hmin 𝓧) (z v : V) : Measurable (margin 𝓧 S z v) := by
  have h1 : margin 𝓧 S z v = fun t => 𝓧.law z ((fun γ => (γ, t)) ⁻¹' stoppedJoint S v) := by
    funext t
    exact (law_stoppedJoint_section h z v t).symm
  rw [h1]
  exact measurable_measure_prodMk_right (measurableSet_stoppedJoint S v)

/-- **Tonelli**: the expected occupation is the Laplace transform of the marginal. -/
theorem lintegral_stoppedOccupation (h : IsReflectedWalk G w hmin 𝓧) (lam : ℝ) (z v : V) :
    ∫⁻ γ, stoppedOccupation S lam v γ ∂𝓧.law z = laplaceInt lam (margin 𝓧 S z v) := by
  classical
  have hm : Measurable (Function.uncurry fun (γ : Trajectory V) (x : ℝ) =>
      ENNReal.ofReal (Real.exp (-lam * x)) * (if (γ, x.toNNReal) ∈ stoppedJoint S v then (1 : ℝ≥0∞) else 0)) := by
    refine Measurable.mul (by fun_prop) (Measurable.ite ?_ measurable_const measurable_const)
    exact (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd))
      (measurableSet_stoppedJoint S v)
  simp only [stoppedOccupation, laplaceInt]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  have hms : MeasurableSet {γ : Trajectory V | (γ, x.toNNReal) ∈ stoppedJoint S v} :=
    measurable_prodMk_right (measurableSet_stoppedJoint S v)
  rw [← law_stoppedJoint_section h z v x.toNNReal, ← lintegral_indicator_one hms]
  refine lintegral_congr fun γ => ?_
  simp [indicator_apply]

omit [Countable V] in
/-- `Ψ` in terms of the occupation indicator. -/
lemma stoppedOccupation_eq_laplaceInt {γ : Trajectory V} (hreg : RightRegular γ) (lam : ℝ) (v : V) :
    stoppedOccupation S lam v γ = laplaceInt lam (occIndicator S v γ) :=
  stoppedOccupation_eq hreg lam v

omit [Countable V] in
lemma lintegral_law_eq (z : V) {Ψ : Trajectory V → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ γ, Ψ γ ∂𝓧.law z = ∫⁻ ω, Ψ (𝓧.trajectory ω) ∂𝓧.P z :=
  lintegral_map hΨ (measurable_trajectory 𝓧)

/-- **For `v ∉ S`**: `E_z[Ψ_v] = E_z[1_{X_T = v} e^{-λT}] ∫_0^∞ e^{-λt} dt`, `T` the hitting time of `Sᶜ`. -/
theorem lintegral_occupation_of_notMem (h : IsReflectedWalk G w hmin 𝓧) {lam : ℝ} (hlam : 0 < lam) (z : V) {v : V}
    (hv : v ∉ S) :
    ∫⁻ γ, stoppedOccupation S lam v γ ∂𝓧.law z =
      (∫⁻ ω in stopEvent 𝓧.X (fun ω => hitT Sᶜ (𝓧.trajectory ω)) v,
        discountAt lam (fun ω => hitT Sᶜ (𝓧.trajectory ω)) ω ∂𝓧.P z) * laplaceInt lam (fun _ => 1) := by
  set τ : 𝓧.Ω → WithTop ℝ≥0 := fun ω => hitT Sᶜ (𝓧.trajectory ω) with hτ
  have hE := nullMeasurableSet_stopEvent' h z (aemeasurable_hitT h z Sᶜ) v
  rw [lintegral_law_eq z (measurable_stoppedOccupation S lam v),
    ← lintegral_mul_const' _ _ (laplaceInt_lt_top hlam fun _ => le_rfl).ne]
  · rw [← lintegral_indicator₀ hE]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_rightRegular h z] with ω hω
    rw [stoppedOccupation_eq_laplaceInt hω, laplaceInt_occIndicator_of_notMem hω hv lam]
    by_cases hm : ω ∈ stopEvent 𝓧.X τ v
    · rw [indicator_of_mem hm, indicator_of_mem (show 𝓧.trajectory ω ∈ _ from hm)]
      rfl
    · rw [indicator_of_notMem hm, indicator_of_notMem (show 𝓧.trajectory ω ∉ _ from hm)]

/-- **For `y ∈ S`**, strong Markov at the hitting time `T'` of `(S \ {y})ᶜ`:
`E_z[Ψ_y] = E_z[1_{X_{T'} = y} e^{-λT'}] E_y[Ψ_y]`. -/
theorem lintegral_occupation_hit (h : IsReflectedWalk G w hmin 𝓧) (lam : ℝ) (z : V) {y : V} (hy : y ∈ S) :
    ∫⁻ γ, stoppedOccupation S lam y γ ∂𝓧.law z =
      (∫⁻ ω in stopEvent 𝓧.X (fun ω => hitT (S \ {y})ᶜ (𝓧.trajectory ω)) y,
        discountAt lam (fun ω => hitT (S \ {y})ᶜ (𝓧.trajectory ω)) ω ∂𝓧.P z) *
        ∫⁻ γ, stoppedOccupation S lam y γ ∂𝓧.law y := by
  set τ : 𝓧.Ω → WithTop ℝ≥0 := fun ω => hitT (S \ {y})ᶜ (𝓧.trajectory ω) with hτ
  have hτm : AEMeasurable τ (𝓧.P z) := aemeasurable_hitT h z _
  have hE := nullMeasurableSet_stopEvent' h z hτm y
  have hΨ := measurable_stoppedOccupation S lam y (V := V)
  rw [← lintegral_future_eq h z hτm (isAEStoppingTime_hitT h z _) lam y hΨ, lintegral_law_eq z hΨ,
    ← lintegral_indicator₀ hE]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_rightRegular h z] with ω hω
  rw [stoppedOccupation_eq_laplaceInt hω, laplaceInt_occIndicator_hit hω hy lam]
  by_cases hm : ω ∈ stopEvent 𝓧.X τ y
  · rw [indicator_of_mem hm, indicator_of_mem (show 𝓧.trajectory ω ∈ _ from hm),
      show futureAt 𝓧.X τ ω = shiftTraj (hitT (S \ {y})ᶜ (𝓧.trajectory ω)).untopA (𝓧.trajectory ω) from rfl,
      stoppedOccupation_eq_laplaceInt (rightRegular_shiftTraj hω _)]
    rfl
  · rw [indicator_of_notMem hm, indicator_of_notMem (show 𝓧.trajectory ω ∉ _ from hm)]

/-! ## The first step -/

/-- The law of the exit time from a vertex of rate `r`. -/
noncomputable def expExitLaw (r : ℝ) : Measure (WithTop ℝ≥0) := (expMeasure r).map toWithTop

/-- `E[e^{-λσ}]` for the exit time `σ` of rate `r`. -/
noncomputable def exitDiscount (r lam : ℝ) : ℝ≥0∞ :=
  ∫⁻ a, ENNReal.ofReal (Real.exp (-lam * (a.untopA : ℝ≥0))) ∂expExitLaw r

/-- `E[∫_0^σ e^{-λt} dt]` for the exit time `σ` of rate `r`. -/
noncomputable def exitUpTo (r lam : ℝ) : ℝ≥0∞ :=
  ∫⁻ a, laplaceUpTo lam a.untopA ∂expExitLaw r

lemma measurable_discountFn (lam : ℝ) :
    Measurable fun a : WithTop ℝ≥0 => ENNReal.ofReal (Real.exp (-lam * (a.untopA : ℝ≥0))) := by
  have h : Measurable fun a : ℝ≥0 => ENNReal.ofReal (Real.exp (-lam * a)) := by fun_prop
  exact h.comp WithTop.measurable_untopA

omit [Countable V] in
lemma lintegral_exit_upTo (h : IsReflectedWalk G w hmin 𝓧) (y : V) (lam : ℝ) :
    ∫⁻ ω, laplaceUpTo lam (exitTime 𝓧.X y ω).untopA ∂𝓧.P y = exitUpTo (w y) lam := by
  obtain ⟨hmeas, -, -, hlaw, -⟩ := (h y).2.2.2.2.1
  have hm : Measurable fun a : WithTop ℝ≥0 => laplaceUpTo lam a.untopA :=
    (measurable_laplaceUpTo lam).comp WithTop.measurable_untopA
  rw [exitUpTo, expExitLaw, ← hlaw, lintegral_map' hm.aemeasurable hmeas]

/-- `E_y[1_{X_σ = v} e^{-λσ}] = E[e^{-λσ}] c(y,v)/π(y)` by property (iii). -/
theorem setLIntegral_exit_discount (h : IsReflectedWalk G w hmin 𝓧) (y v : V) (lam : ℝ) :
    ∫⁻ ω in stopEvent 𝓧.X (exitTime 𝓧.X y) v, discountAt lam (exitTime 𝓧.X y) ω ∂𝓧.P y =
      exitDiscount (w y) lam * ENNReal.ofReal (G.c y v / G.pi y) := by
  classical
  obtain ⟨hmeas, hZ, hind, hlaw, hval⟩ := (h y).2.2.2.2.1
  set σ := exitTime 𝓧.X y with hσ
  set Z := stoppedValue 𝓧.X σ with hZdef
  let ψ : Option V → ℝ≥0∞ := ({some v} : Set (Option V)).indicator 1
  have hψ : Measurable ψ := measurable_one.indicator (Theorem16.measurableSet_option _)
  have hφ := measurable_discountFn lam
  have hmul := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
    (hφ.comp_aemeasurable hmeas) (hψ.comp_aemeasurable hZ) (hind.comp hφ hψ)
  have hEnull := nullMeasurableSet_stopEvent' h y hmeas v
  have htop : ∀ᵐ ω ∂𝓧.P y, σ ω ≠ ⊤ := by
    rw [ae_iff]
    simpa [hσ] using measure_exitTime_eq_top h y
  rw [← lintegral_indicator₀ hEnull]
  have h1 : ∫⁻ ω, (stopEvent 𝓧.X σ v).indicator (discountAt lam σ) ω ∂𝓧.P y =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-lam * ((σ ω).untopA : ℝ≥0))) * ψ (Z ω) ∂𝓧.P y := by
    refine lintegral_congr_ae ?_
    filter_upwards [htop] with ω hω
    by_cases hz : Z ω = some v
    · have hm : ω ∈ stopEvent 𝓧.X σ v := ⟨hω, hz⟩
      rw [indicator_of_mem hm]
      simp [ψ, hz, discountAt]
    · have hm : ω ∉ stopEvent 𝓧.X σ v := fun hc => hz hc.2
      rw [indicator_of_notMem hm]
      simp [ψ, hz]
  have h2 : ∫⁻ ω, ENNReal.ofReal (Real.exp (-lam * ((σ ω).untopA : ℝ≥0))) ∂𝓧.P y = exitDiscount (w y) lam := by
    rw [exitDiscount, expExitLaw, ← hlaw, lintegral_map' hφ.aemeasurable hmeas]
  have h3 : ∫⁻ ω, ψ (Z ω) ∂𝓧.P y = ENNReal.ofReal (G.c y v / G.pi y) := by
    rw [← hval v, ← lintegral_map' hψ.aemeasurable hZ, lintegral_indicator_one (measurableSet_singleton _),
      Measure.map_apply_of_aemeasurable hZ (measurableSet_singleton _)]
    rfl
  rw [h1, ← h2, ← h3]
  exact hmul

/-- **For `y ∈ S`, the first step from `y`.** -/
theorem lintegral_occupation_exit (hG : G.toSimpleGraph.Connected) [Nontrivial V] (h : IsReflectedWalk G w hmin 𝓧)
    (lam : ℝ) {y : V} (hy : y ∈ S) :
    open Classical in ∫⁻ γ, stoppedOccupation S lam y γ ∂𝓧.law y = exitUpTo (w y) lam +
      ∑' v, if v ∈ S then exitDiscount (w y) lam * ENNReal.ofReal (G.c y v / G.pi y) *
        ∫⁻ γ, stoppedOccupation S lam y γ ∂𝓧.law v else 0 := by
  classical
  obtain ⟨hstart, -, hii, hR, ⟨hσm, -⟩, -⟩ := h y
  set σ := exitTime 𝓧.X y with hσ
  have hστ := isAEStoppingTime_exitTime 𝓧.measurable_X hii hR y
  have hΨ := measurable_stoppedOccupation S lam y (V := V)
  have htop : ∀ᵐ ω ∂𝓧.P y, σ ω ≠ ⊤ := by
    rw [ae_iff]
    simpa [hσ] using measure_exitTime_eq_top h y
  have hE : ∀ v, NullMeasurableSet (stopEvent 𝓧.X σ v) (𝓧.P y) := fun v => nullMeasurableSet_stopEvent' h y hσm v
  have hfut := aemeasurable_futureAt' h y hσm
  have hdm : AEMeasurable (discountAt lam σ) (𝓧.P y) := (measurable_discountFn lam).comp_aemeasurable hσm
  -- the pathwise formula
  have hpath : ∀ᵐ ω ∂𝓧.P y, stoppedOccupation S lam y (𝓧.trajectory ω) =
      laplaceUpTo lam (σ ω).untopA + ∑' v, if v ∈ S then
        (stopEvent 𝓧.X σ v).indicator (fun ω => discountAt lam σ ω * stoppedOccupation S lam y (futureAt 𝓧.X σ ω)) ω
        else 0 := by
    filter_upwards [ae_rightRegular h y, htop, ae_exists_stoppedValue_exitTime h hG y] with ω hreg hω hval
    obtain ⟨v₀, hv₀⟩ := hval
    cases hs : σ ω with
    | top => exact absurd hs hω
    | coe a =>
      have hun : (σ ω).untopA = a := by rw [hs]; rfl
      have hstay : ∀ r < a, 𝓧.trajectory ω r = some y := fun r hr =>
        eq_of_lt_exitTime (by rw [← hσ, hs]; exact WithTop.coe_lt_coe.2 hr)
      have hγa : 𝓧.trajectory ω a = some v₀ := by
        have : stoppedValue 𝓧.X σ ω = 𝓧.X (σ ω).untopA ω := rfl
        rw [this, hun] at hv₀
        exact hv₀
      have hmem : ω ∈ stopEvent 𝓧.X σ v₀ := ⟨hω, hv₀⟩
      have hsingle : (∑' v, if v ∈ S then
          (stopEvent 𝓧.X σ v).indicator (fun ω => discountAt lam σ ω * stoppedOccupation S lam y (futureAt 𝓧.X σ ω)) ω
          else 0) = if v₀ ∈ S then discountAt lam σ ω * stoppedOccupation S lam y (futureAt 𝓧.X σ ω) else 0 := by
        rw [tsum_eq_single v₀]
        · by_cases hvS : v₀ ∈ S
          · simp only [hvS, ↓reduceIte, indicator_of_mem hmem]
          · simp only [hvS, ↓reduceIte]
        · intro v hv
          have hnot : ω ∉ stopEvent 𝓧.X σ v := by
            rintro ⟨-, hc⟩
            rw [hv₀] at hc
            exact hv (Option.some.inj hc).symm
          simp [hnot]
      have hfutEq : futureAt 𝓧.X σ ω = shiftTraj a (𝓧.trajectory ω) := by
        funext s
        simp only [futureAt, shiftTraj, hun]
        rfl
      have hA : (a : WithTop ℝ≥0).untopA = a := rfl
      rw [hsingle, hA, stoppedOccupation_eq_laplaceInt hreg, laplaceInt_occIndicator_exit hreg hy hstay hγa lam,
        hfutEq, stoppedOccupation_eq_laplaceInt (rightRegular_shiftTraj hreg a)]
      congr 1
      by_cases hvS : v₀ ∈ S
      · simp only [hvS, ↓reduceIte, discountAt, hun]
      · simp only [hvS, ↓reduceIte]
  rw [lintegral_law_eq y hΨ, lintegral_congr_ae hpath, lintegral_add_left' (by
      exact ((measurable_laplaceUpTo lam).comp WithTop.measurable_untopA).comp_aemeasurable hσm),
    lintegral_exit_upTo h y lam, lintegral_tsum]
  · congr 1
    refine tsum_congr fun v => ?_
    by_cases hvS : v ∈ S
    · simp only [hvS, ↓reduceIte]
      rw [lintegral_indicator₀ (hE v), lintegral_future_eq h y hσm hστ lam v hΨ,
        setLIntegral_exit_discount h y v lam]
    · simp only [hvS, ↓reduceIte, lintegral_zero]
  · intro v
    by_cases hvS : v ∈ S
    · simp only [hvS, ↓reduceIte]
      exact (hdm.mul (hΨ.comp_aemeasurable hfut)).indicator₀ (hE v)
    · simp only [hvS, ↓reduceIte]
      exact aemeasurable_const

omit [Countable V] in
/-- `E[∫_0^σ e^{-λt} dt] ≠ 0`. -/
lemma exitUpTo_ne_zero (h : IsReflectedWalk G w hmin 𝓧) (y : V) (lam : ℝ) : exitUpTo (w y) lam ≠ 0 := by
  obtain ⟨hstart, -, -, -, ⟨hσm, -⟩, -⟩ := h y
  have hm : AEMeasurable (fun ω => laplaceUpTo lam (exitTime 𝓧.X y ω).untopA) (𝓧.P y) :=
    ((measurable_laplaceUpTo lam).comp WithTop.measurable_untopA).comp_aemeasurable hσm
  rw [← lintegral_exit_upTo h y lam, Ne, lintegral_eq_zero_iff' hm]
  intro hae
  have htop : ∀ᵐ ω ∂𝓧.P y, exitTime 𝓧.X y ω ≠ ⊤ := by
    rw [ae_iff]
    simpa using measure_exitTime_eq_top h y
  have hfalse : ∀ᵐ ω ∂𝓧.P y, False := by
    filter_upwards [hae, htop, hstart, ae_rightRegular h y] with ω h0 h1 h2 hreg
    cases hs : exitTime 𝓧.X y ω with
    | top => exact h1 hs
    | coe a =>
      have ha : 0 < a := by
        obtain ⟨ε, hε, hc⟩ := hreg.1 0 ⟨y, h2⟩
        by_contra ha
        have ha0 : a = 0 := le_antisymm (not_lt.1 ha) zero_le
        have hmem := Theorem16.mem_of_hittingAfter_eq_of_rightRegular (X := 𝓧.X) (ω := ω) ⟨hreg.1, hreg.2⟩
          (admissibleTarget_ne y) (t₀ := 0) (j := a) hs
        rw [ha0] at hmem
        exact hmem h2
      apply laplaceUpTo_ne_zero lam ha
      have : laplaceUpTo lam (exitTime 𝓧.X y ω).untopA = 0 := h0
      rwa [hs] at this
  have := (ae_iff.1 hfalse)
  simp at this

end Integrated

end ParameterizedWalk
