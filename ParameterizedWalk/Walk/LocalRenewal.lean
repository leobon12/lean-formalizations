import ParameterizedWalk.Walk.LocalHit
import ReflectedWalk.UniquenessSkeleton

/-!
# Laplace integrals in time and the renewal formula at stopping times (PW-WP3C)

Tools for the resolvent of the stopped walk in the proof of Paper Lemma 2.22:

* `laplaceInt`: the Laplace transform `∫_0^∞ e^{-λ t} f(t) dt` of `f : [0,∞) → [0,∞]`, `laplaceInt_split`: splitting it at a
  time `a` (Lebesgue measure is translation invariant);
* `lintegral_future_eq`: the **renewal formula**
  `E_z[1_{τ < ∞, X_τ = x} e^{-λτ} Ψ(X_{τ+·})] = E_z[1_{τ < ∞, X_τ = x} e^{-λτ}] E_x[Ψ]`, the strong Markov property
  [GS25, Lemma 3.10] (`Theorem16.strongMarkov_of_aemeasurable`) tested against functions of `τ`;
* `isAEStoppingTime_hitT`, `aemeasurable_hitT`: the hitting time of an ARBITRARY set of vertices is a stopping time up to null
  sets. (RW only treats finite and cofinite targets; for an infinite target right continuity of `X_s ∈ A` in `s` can fail at
  `∞`-times, but a fixed time is almost surely not an `∞`-time.)
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

universe u

namespace ParameterizedWalk

open ReflectedWalk

/-! ## Laplace integrals -/

/-- The Laplace transform `∫_0^∞ e^{-λ t} f(t) dt`. -/
noncomputable def laplaceInt (lam : ℝ) (f : ℝ≥0 → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-lam * x)) * f x.toNNReal

lemma laplaceInt_congr {lam : ℝ} {f g : ℝ≥0 → ℝ≥0∞} (h : ∀ t, f t = g t) : laplaceInt lam f = laplaceInt lam g := by
  simp_rw [laplaceInt, h]

lemma laplaceInt_zero (lam : ℝ) : laplaceInt lam (fun _ => 0) = 0 := by
  simp [laplaceInt]

/-- **Splitting at a time `a`.** -/
theorem laplaceInt_split (lam : ℝ) (f : ℝ≥0 → ℝ≥0∞) (a : ℝ≥0) :
    laplaceInt lam f = laplaceInt lam (fun t => if t < a then f t else 0) +
      ENNReal.ofReal (Real.exp (-lam * a)) * laplaceInt lam (fun s => f (s + a)) := by
  classical
  set F : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-lam * x)) * f x.toNNReal with hF
  have ha0 : (0 : ℝ) ≤ a := a.coe_nonneg
  -- the piece after `a`, by translation
  have hshift : ∫⁻ x in Ici (a : ℝ), F x =
      ENNReal.ofReal (Real.exp (-lam * a)) * laplaceInt lam (fun s => f (s + a)) := by
    rw [laplaceInt, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ici,
      ← lintegral_add_right_eq_self _ (a : ℝ)]
    refine lintegral_congr fun s => ?_
    by_cases hs : 0 ≤ s
    · have h1 : s + a ∈ Ici (a : ℝ) := by simpa using hs
      have h2 : s ∈ Ici (0 : ℝ) := hs
      rw [indicator_of_mem h1, indicator_of_mem h2, hF]
      have hnn : (s + a).toNNReal = s.toNNReal + a := by
        rw [Real.toNNReal_add hs ha0, Real.toNNReal_coe]
      simp only [hnn]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 3
      ring
    · have h1 : s + a ∉ Ici (a : ℝ) := by simpa using hs
      have h2 : s ∉ Ici (0 : ℝ) := hs
      rw [indicator_of_notMem h1, indicator_of_notMem h2]
  -- the piece before `a`
  have hpre : ∫⁻ x in Ici (0 : ℝ) ∩ (Ici (a : ℝ))ᶜ, F x =
      laplaceInt lam (fun t => if t < a then f t else 0) := by
    rw [laplaceInt, ← lintegral_indicator (measurableSet_Ici.inter measurableSet_Ici.compl),
      ← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr fun x => ?_
    by_cases hx : 0 ≤ x
    · have h2 : x ∈ Ici (0 : ℝ) := hx
      rw [indicator_of_mem h2]
      by_cases hxa : x < a
      · have h1 : x ∈ Ici (0 : ℝ) ∩ (Ici (a : ℝ))ᶜ := ⟨hx, by simpa using hxa⟩
        have h3 : x.toNNReal < a := Real.toNNReal_lt_iff_lt_coe hx |>.2 hxa
        rw [indicator_of_mem h1]
        simp [hF, h3]
      · have h1 : x ∉ Ici (0 : ℝ) ∩ (Ici (a : ℝ))ᶜ := fun h => hxa (by simpa using h.2)
        have h3 : ¬ x.toNNReal < a := fun h => hxa ((Real.toNNReal_lt_iff_lt_coe hx).1 h)
        rw [indicator_of_notMem h1]
        simp [h3]
    · have h1 : x ∉ Ici (0 : ℝ) ∩ (Ici (a : ℝ))ᶜ := fun h => hx h.1
      have h2 : x ∉ Ici (0 : ℝ) := hx
      rw [indicator_of_notMem h1, indicator_of_notMem h2]
  have hsub : Ici (0 : ℝ) ∩ Ici (a : ℝ) = Ici (a : ℝ) :=
    inter_eq_right.2 (Ici_subset_Ici.2 ha0)
  have hadd := lintegral_inter_add_sdiff (μ := (volume : Measure ℝ)) F (Ici (0 : ℝ)) (measurableSet_Ici (a := (a : ℝ)))
  rw [hsub] at hadd
  rw [← hshift, ← hpre, sdiff_eq] at *
  rw [laplaceInt, ← hadd, add_comm]

/-- The Laplace integral of `f` that vanishes before `a`. -/
lemma laplaceInt_eq_of_lt_eq_zero (lam : ℝ) {f : ℝ≥0 → ℝ≥0∞} {a : ℝ≥0} (h : ∀ t < a, f t = 0) :
    laplaceInt lam f = ENNReal.ofReal (Real.exp (-lam * a)) * laplaceInt lam (fun s => f (s + a)) := by
  rw [laplaceInt_split lam f a]
  have : (fun t => if t < a then f t else 0) = fun _ => 0 := by
    funext t
    by_cases ht : t < a
    · simp [ht, h t ht]
    · simp [ht]
  rw [this, laplaceInt_zero, zero_add]

/-- A bound: `∫_0^∞ e^{-λ t} f(t) dt ≤ ∫_0^∞ e^{-λ t} dt < ∞` for `f ≤ 1`, `λ > 0`. -/
lemma laplaceInt_lt_top {lam : ℝ} (hlam : 0 < lam) {f : ℝ≥0 → ℝ≥0∞} (hf : ∀ t, f t ≤ 1) : laplaceInt lam f < ⊤ := by
  have hle : laplaceInt lam f ≤ ∫⁻ x in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-lam * x)) := by
    refine lintegral_mono fun x => ?_
    calc _ ≤ ENNReal.ofReal (Real.exp (-lam * x)) * 1 := by gcongr; exact hf _
      _ = _ := mul_one _
  refine hle.trans_lt ?_
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-lam * x)) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by simp)).2 (exp_neg_integrableOn_Ioi 0 hlam)
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)).1 hint.2

/-- `∫_0^a e^{-λ t} dt`, as a function of `a`. -/
noncomputable def laplaceUpTo (lam : ℝ) (a : ℝ≥0) : ℝ≥0∞ :=
  laplaceInt lam fun t => if t < a then 1 else 0

lemma monotone_laplaceUpTo (lam : ℝ) : Monotone (laplaceUpTo lam) := by
  intro a b hab
  refine lintegral_mono fun x => ?_
  by_cases h : x.toNNReal < a
  · simp [h, h.trans_le hab]
  · simp [h]

lemma measurable_laplaceUpTo (lam : ℝ) : Measurable (laplaceUpTo lam) :=
  (monotone_laplaceUpTo lam).measurable

lemma laplaceUpTo_ne_zero (lam : ℝ) {a : ℝ≥0} (ha : 0 < a) : laplaceUpTo lam a ≠ 0 := by
  have hm : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-lam * x)) *
      (if x.toNNReal < a then (1 : ℝ≥0∞) else 0) := by
    refine Measurable.mul (by fun_prop) (Measurable.ite ?_ measurable_const measurable_const)
    exact measurableSet_lt measurable_real_toNNReal measurable_const
  rw [laplaceUpTo, laplaceInt, Ne, lintegral_eq_zero_iff hm]
  intro hae
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ici] at hae
  have hnull : (volume : Measure ℝ) (Ioo 0 (a : ℝ)) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hae)
    simp only [mem_ofPred_eq, not_forall]
    refine ⟨hx.1.le, ?_⟩
    have h3 : x.toNNReal < a := (Real.toNNReal_lt_iff_lt_coe hx.1.le).2 hx.2
    simp only [h3, ↓reduceIte, mul_one, Pi.zero_apply]
    simpa using Real.exp_pos (-lam * x)
  rw [Real.volume_Ioo] at hnull
  simp only [sub_zero, ENNReal.ofReal_eq_zero] at hnull
  exact absurd (NNReal.coe_pos.2 ha) (not_lt.2 hnull)

/-! ## The renewal formula -/

section Renewal

variable {V : Type u} [Countable V] {G : ConductanceGraph V} {w : V → ℝ} {hmin : G.EnergyMinimizer}
  {𝓧 : ProcessFamily V}

open Theorem16

/-- `e^{-λτ}`, on the event `τ < ∞`. -/
noncomputable def discountAt (lam : ℝ) (τ : 𝓧.Ω → WithTop ℝ≥0) (ω : 𝓧.Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-lam * ((τ ω).untopA : ℝ≥0)))

lemma aemeasurable_futureAt' (h : IsReflectedWalk G w hmin 𝓧) (z : V) {τ : 𝓧.Ω → WithTop ℝ≥0}
    (hτm : AEMeasurable τ (𝓧.P z)) : AEMeasurable (futureAt 𝓧.X τ) (𝓧.P z) := by
  obtain ⟨-, -, hii, hR, -⟩ := h z
  refine (aemeasurable_futureAt 𝓧.measurable_X hii hR hτm.measurable_mk).congr ?_
  filter_upwards [hτm.ae_eq_mk] with ω hω
  funext s
  simp only [futureAt, hω]

lemma nullMeasurableSet_stopEvent' (h : IsReflectedWalk G w hmin 𝓧) (z : V) {τ : 𝓧.Ω → WithTop ℝ≥0}
    (hτm : AEMeasurable τ (𝓧.P z)) (x : V) : NullMeasurableSet (stopEvent 𝓧.X τ x) (𝓧.P z) := by
  obtain ⟨-, -, hii, hR, -⟩ := h z
  refine (nullMeasurableSet_stopEvent 𝓧.measurable_X hii hR hτm.measurable_mk x).congr
    (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [hτm.ae_eq_mk] with ω hω
  simp only [stopEvent, stoppedValue, mem_ofPred_eq, hω]

/-- **The renewal formula**: the strong Markov property at `τ`, tested against `e^{-λτ}` and a measurable functional `Ψ` of
the future. -/
theorem lintegral_future_eq (h : IsReflectedWalk G w hmin 𝓧) (z : V) {τ : 𝓧.Ω → WithTop ℝ≥0}
    (hτm : AEMeasurable τ (𝓧.P z)) (hτ : IsAEStoppingTime 𝓧.naturalFiltration (𝓧.P z) τ) (lam : ℝ) (x : V)
    {Ψ : Trajectory V → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ ω in stopEvent 𝓧.X τ x, discountAt lam τ ω * Ψ (futureAt 𝓧.X τ ω) ∂𝓧.P z =
      (∫⁻ ω in stopEvent 𝓧.X τ x, discountAt lam τ ω ∂𝓧.P z) * ∫⁻ γ, Ψ γ ∂𝓧.law x := by
  classical
  obtain ⟨-, -, hii, hR, -⟩ := h z
  set P := 𝓧.P z with hP
  set E := stopEvent 𝓧.X τ x with hE
  set fut := futureAt 𝓧.X τ with hfut
  set τr : 𝓧.Ω → ℝ≥0 := fun ω => (τ ω).untopA with hτr
  have hτrm : AEMeasurable τr P := WithTop.measurable_untopA.comp_aemeasurable hτm
  have hfutm : AEMeasurable fut P := aemeasurable_futureAt' h z hτm
  have hEn : NullMeasurableSet E P := nullMeasurableSet_stopEvent' h z hτm x
  have hφ : Measurable fun a : ℝ≥0 => ENNReal.ofReal (Real.exp (-lam * a)) := by fun_prop
  have hdm : AEMeasurable (discountAt lam τ) P := hφ.comp_aemeasurable hτrm
  have hcoe : ∀ ω ∈ E, τ ω = (τr ω : WithTop ℝ≥0) := by
    intro ω hω
    cases hτω : τ ω with
    | top => exact absurd hτω hω.1
    | coe a =>
      simp only [hτr, hτω]
      rfl
  -- the strong Markov property on `{τ ≤ a}`
  have hsm : ∀ (B : Set (Trajectory V)), MeasurableSet B → ∀ a : ℝ≥0,
      P (τr ⁻¹' Iic a ∩ (E ∩ fut ⁻¹' B)) = P (τr ⁻¹' Iic a ∩ E) * 𝓧.law x B := by
    intro B hB a
    have hF : AEMeasurableSetStopped 𝓧.naturalFiltration P τ {ω | τ ω ≤ (a : WithTop ℝ≥0)} := by
      intro t
      obtain ⟨G', hG', hGe⟩ := hτ (min a t)
      refine ⟨G', 𝓧.naturalFiltration.mono (min_le_right a t) _ hG', ?_⟩
      have : {ω | τ ω ≤ (a : WithTop ℝ≥0)} ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)} =
          {ω | τ ω ≤ ((min a t : ℝ≥0) : WithTop ℝ≥0)} := by
        ext ω
        simp only [mem_inter_iff, mem_ofPred_eq, WithTop.coe_min, le_inf_iff]
      rw [this]
      exact hGe
    have hsm := strongMarkov_completed h z hR hτm hτ x hF hB
    have h1 : τr ⁻¹' Iic a ∩ E = {ω | τ ω ≤ (a : WithTop ℝ≥0)} ∩ E := by
      ext ω
      refine and_congr_left fun hω => ?_
      rw [mem_ofPred_eq, hcoe ω hω, WithTop.coe_le_coe]
      rfl
    have h2 : τr ⁻¹' Iic a ∩ (E ∩ fut ⁻¹' B) = {ω | τ ω ≤ (a : WithTop ℝ≥0)} ∩ E ∩ fut ⁻¹' B := by
      rw [← inter_assoc, h1]
    rw [h1, h2]
    exact hsm
  -- the same with the weight `e^{-λτ}`
  have hweight : ∀ B : Set (Trajectory V), MeasurableSet B →
      ∫⁻ ω in E ∩ fut ⁻¹' B, discountAt lam τ ω ∂P = 𝓧.law x B * ∫⁻ ω in E, discountAt lam τ ω ∂P := by
    intro B hB
    have hEB : NullMeasurableSet (E ∩ fut ⁻¹' B) P := hEn.inter (hfutm.nullMeasurableSet_preimage hB)
    have hν : (P.restrict (E ∩ fut ⁻¹' B)).map τr = 𝓧.law x B • (P.restrict E).map τr := by
      have hfm : IsFiniteMeasure ((P.restrict (E ∩ fut ⁻¹' B)).map τr) := by
        have := Measure.isFiniteMeasure_map (P.restrict (E ∩ fut ⁻¹' B)) τr
        exact this
      refine Measure.ext_of_Iic _ _ fun a => ?_
      rw [Measure.map_apply_of_aemeasurable hτrm.restrict measurableSet_Iic, Measure.smul_apply,
        Measure.map_apply_of_aemeasurable hτrm.restrict measurableSet_Iic, Measure.restrict_apply₀' hEB,
        Measure.restrict_apply₀' hEn, hsm B hB a, smul_eq_mul, mul_comm]
    calc ∫⁻ ω in E ∩ fut ⁻¹' B, discountAt lam τ ω ∂P
        = ∫⁻ a, ENNReal.ofReal (Real.exp (-lam * a)) ∂(P.restrict (E ∩ fut ⁻¹' B)).map τr :=
          (lintegral_map' hφ.aemeasurable hτrm.restrict).symm
      _ = 𝓧.law x B * ∫⁻ a, ENNReal.ofReal (Real.exp (-lam * a)) ∂(P.restrict E).map τr := by
          rw [hν, lintegral_smul_measure, smul_eq_mul]
      _ = _ := by rw [lintegral_map' hφ.aemeasurable hτrm.restrict]; rfl
  -- the law of the future under the weight
  set M := (P.restrict E).withDensity (discountAt lam τ) with hM
  have hac : M ≪ P := (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  have hκ : M.map fut = (∫⁻ ω in E, discountAt lam τ ω ∂P) • 𝓧.law x := by
    ext B hB
    rw [Measure.map_apply_of_aemeasurable (hfutm.mono_ac hac) hB, hM, withDensity_apply', Measure.smul_apply,
      Measure.restrict_restrict₀' hEn, inter_comm, hweight B hB, smul_eq_mul, mul_comm]
  have hint : ∫⁻ ω in E, discountAt lam τ ω * Ψ (fut ω) ∂P = ∫⁻ ω, Ψ (fut ω) ∂M := by
    rw [hM, lintegral_withDensity_eq_lintegral_mul₀ hdm.restrict
      (show AEMeasurable (fun ω => Ψ (fut ω)) (P.restrict E) from hΨ.comp_aemeasurable hfutm.restrict)]
    rfl
  rw [hint, ← lintegral_map' hΨ.aemeasurable (hfutm.mono_ac hac), hκ, lintegral_smul_measure, smul_eq_mul]

end Renewal

/-! ## The hitting time of an arbitrary set -/

section Hit

variable {V : Type u} {G : ConductanceGraph V} {w : V → ℝ} {hmin : G.EnergyMinimizer} {𝓧 : ProcessFamily V}

open Theorem16

/-- At a fixed time at a vertex, the event "`A` is hit by time `t`" is read off the dyadic times before `t` and `t`. -/
lemma hitT_le_iff_of_rightRegular {A : Set V} {γ : Trajectory V} (hreg : RightRegular γ) {t : ℝ≥0}
    (ht : ∃ v, γ t = some v) :
    hitT A γ ≤ (t : WithTop ℝ≥0) ↔
      γ t ∈ some '' A ∨ ∃ k j, dyadicTime k j < t ∧ γ (dyadicTime k j) ∈ some '' A := by
  constructor
  · intro hle
    cases hs : hitT A γ with
    | top => rw [hs] at hle; exact absurd hle (not_le.2 (WithTop.coe_lt_top t))
    | coe s =>
      have hst : s ≤ t := WithTop.coe_le_coe.1 (hs ▸ hle)
      rcases hst.eq_or_lt with rfl | hlt
      · rcases hit_or_none_of_hitT_eq hreg hs with h | h
        · exact Or.inl h
        · obtain ⟨v, hv⟩ := ht
          rw [hv] at h
          exact absurd h (by simp)
      · right
        obtain ⟨r, h1, h2, y, hy, hyr⟩ := exists_hit_lt hs (tsub_pos_of_lt hlt)
        have hrt : r < t := by rwa [add_tsub_cancel_of_le hst] at h2
        obtain ⟨k, j, -, h3, h4⟩ := exists_dyadic_right_of_some hreg hrt hyr.symm
        exact ⟨k, j, h3, y, hy, h4.symm⟩
  · rintro (h | ⟨k, j, h1, h2⟩)
    · exact hitT_le_of_mem_image h
    · exact (hitT_le_of_mem_image h2).trans (WithTop.coe_le_coe.2 h1.le)

/-- **The hitting time of an arbitrary set of vertices is a stopping time up to null sets.** -/
theorem isAEStoppingTime_hitT (h : IsReflectedWalk G w hmin 𝓧) (z : V) (A : Set V) :
    IsAEStoppingTime 𝓧.naturalFiltration (𝓧.P z) (fun ω => hitT A (𝓧.trajectory ω)) := by
  intro t
  obtain ⟨-, hdef, -⟩ := h z
  refine ⟨{ω | 𝓧.X t ω ∈ some '' A} ∪ ⋃ k : ℕ, ⋃ j : {j : ℕ // dyadicTime k j < t},
    {ω | 𝓧.X (dyadicTime k j.1) ω ∈ some '' A}, ?_, ?_⟩
  · refine MeasurableSet.union (measurableSet_pastSigma_eval t _) (MeasurableSet.iUnion fun k =>
      MeasurableSet.iUnion fun j => ?_)
    exact pastSigma_mono 𝓧.X j.2.le _ (measurableSet_pastSigma_eval _ _)
  · refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [ae_rightRegular h z, hdef t] with ω hreg hω
    have := hitT_le_iff_of_rightRegular (A := A) hreg (t := t) hω.1
    simp only [mem_ofPred_eq, mem_union, mem_iUnion, Subtype.exists, exists_prop]
    exact this

/-- **The hitting time of an arbitrary set of vertices is a random variable.** -/
theorem aemeasurable_hitT (h : IsReflectedWalk G w hmin 𝓧) (z : V) (A : Set V) :
    AEMeasurable (fun ω => hitT A (𝓧.trajectory ω)) (𝓧.P z) := by
  classical
  let D : Set ℝ≥0 := range fun p : ℕ × ℕ => dyadicTime p.1 p.2
  have hD : D.Countable := countable_range _
  refine ⟨denseHitAfter 𝓧.X (some '' A) (fun _ => ((0 : ℝ≥0) : WithTop ℝ≥0)) D,
    measurable_denseHitAfter 𝓧.measurable_X measurable_const hD, ?_⟩
  filter_upwards [ae_rightRegular h z] with ω hreg
  have hle0 : ∀ d : ℝ≥0, ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ (d : WithTop ℝ≥0) := fun d => WithTop.coe_le_coe.2 zero_le
  refine le_antisymm (le_iInf fun d => ?_) ?_
  · by_cases hd : 𝓧.X d.1 ω ∈ some '' A
    · simp only [hle0, true_and, hd, ↓reduceIte]
      exact hitT_le_of_mem_image hd
    · simp only [hd, and_false, ↓reduceIte, le_top]
  · cases hs : hitT A (𝓧.trajectory ω) with
    | top => exact le_top
    | coe s =>
      refine WithTop.le_coe_of_forall_lt fun c hc => ?_
      obtain ⟨r, h1, h2, y, hy, hyr⟩ := exists_hit_lt hs (tsub_pos_of_lt hc)
      have hrc : r < c := by rwa [add_tsub_cancel_of_le hc.le] at h2
      obtain ⟨k, j, -, h3, h4⟩ := exists_dyadic_right_of_some hreg hrc hyr.symm
      refine (iInf_le _ (⟨dyadicTime k j, ⟨(k, j), rfl⟩⟩ : D)).trans ?_
      have hmem : 𝓧.X (dyadicTime k j) ω ∈ some '' A := ⟨y, hy, h4.symm⟩
      simp only [hle0, true_and, hmem, ↓reduceIte]
      exact WithTop.coe_le_coe.2 h3.le

end Hit

end ParameterizedWalk
