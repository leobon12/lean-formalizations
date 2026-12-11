import ParameterizedWalk.Revised.S6Lebesgue
import ParameterizedWalk.Walk.LocalRenewal

/-!
# Lemma 6.12 of the revised paper (packet PW2-S6)

Revised paper of 7 Dec 2026, §6.1.2 and Lemma 6.12 (PDF pp. 43–44): for the minimisers `u_n` of (6.26) on `V̄_n[B]` with data
`g ∈ C^∞`, `lim_n sup_{v ∈ V_n[B]} |u_n(v) - E_v[g(X^n_{S^n}) e^{-λS^n}]| = 0` (6.27), where `δ_n` is fixed in §6.1.2:

* **finite tilings** (any admissible `µ`): any `δ_n ↓ 0` with `δ_n max_{v ∈ ∂V_n[B]} π(v)/µ(P_v) → 0`. The paper's one-jump
  argument: at `T^n` the walk is at a vertex `x ∈ ∂V_n[B]`; by the strong Markov property at `T^n`
  (`strongMarkov_completed`, `T^n` an a.e. stopping time: `isAEStoppingTime_hitT`) and the exponential holding time
  (`lawLeave_le`), the walk leaves `x` within time `δ_n` with probability `≤ δ_n π(x)/µ(P_x)`; otherwise `X^n_{S^n} = X^n_{T^n}`
  since `0 ≤ S^n - T^n < δ_n`. With Lemma 2.18 (`IsParamWalk.eq_integral_hitFunctional`, finite boundary):
  `|u_n(v) - E_v[g(X_{S^n}) e^{-λS^n}]| ≤ ‖g‖ λ δ_n + 2‖g‖ δ_n max π/µ(P)` (`abs_integral_hitFunctional_sub_sample_le`);
* **`µ = λ_d`** (infinite tilings): any `δ_n → 0` with (6.25), through the window bound (the old core
  `eventually_abs_ballMinimizer_sub_walkSample_le`, threshold `δ_n^{1/4}`).

Both use the identification of the printed minimiser with the outer one (`extendCells_eq_of_isPrintedMinimizer`) and a smooth
cut-off of `g` outside a ball containing the reference graphs.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal ContDiff

namespace ParameterizedWalk.Revised.S6

open BouRabeeGwynne ParameterizedWalk ReflectedWalk ReflectedWalk.Theorem16

variable {d : ℕ}

/-! ## Pathwise: no jump on the dyadic times means no jump -/

section Pathwise

variable {V : Type*}

/-- If a right-regular trajectory (constant on `[t, t+ε)` after a vertex, and avoiding each vertex on `(t, t+ε)` after `∞`)
is at `x` at all the dyadic times `T + q`, `q < δ`, then it is at `x` at all times `T + s`, `s < δ`. -/
theorem eq_some_of_forall_dyadic {γ : Trajectory V}
    (hrc : ∀ t : ℝ≥0, (∃ x : V, γ t = some x) → ∃ ε : ℝ≥0, 0 < ε ∧ ∀ s ∈ Ico t (t + ε), γ s = γ t)
    (hrci : ∀ t : ℝ≥0, γ t = none → ∀ y : V, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ s ∈ Ioo t (t + ε), γ s ≠ some y)
    {T δ : ℝ≥0} {x : V} (hdy : ∀ k j, dyadicTime k j < δ → γ (dyadicTime k j + T) = some x) {s : ℝ≥0} (hs : s < δ) :
    γ (s + T) = some x := by
  cases hγ : γ (s + T) with
  | none =>
    obtain ⟨ε, hε, hne⟩ := hrci (s + T) hγ x
    obtain ⟨k, j, h₁, h₂⟩ := exists_dyadicTime_mem_Ioo (lt_min (lt_add_of_pos_right s hε) hs)
    have h₂' : dyadicTime k j < s + ε := h₂.trans_le (min_le_left _ _)
    refine absurd (hdy k j (h₂.trans_le (min_le_right _ _))) (hne _ ⟨?_, ?_⟩)
    · gcongr
    · calc dyadicTime k j + T < s + ε + T := by gcongr
        _ = s + T + ε := by ring
  | some y =>
    obtain ⟨ε, hε, hconst⟩ := hrc (s + T) ⟨y, hγ⟩
    obtain ⟨k, j, h₁, h₂⟩ := exists_dyadicTime_mem_Ioo (lt_min (lt_add_of_pos_right s hε) hs)
    have h₂' : dyadicTime k j < s + ε := h₂.trans_le (min_le_left _ _)
    have hmem : dyadicTime k j + T ∈ Ico (s + T) (s + T + ε) := by
      refine ⟨by gcongr, ?_⟩
      calc dyadicTime k j + T < s + ε + T := by gcongr
        _ = s + T + ε := by ring
    have h1 := hconst _ hmem
    rw [hdy k j (h₂.trans_le (min_le_right _ _)), hγ] at h1
    exact h1.symm

end Pathwise

/-! ## An integral bound -/

/-- `|E[F]| ≤ a + b P(J)` if `|F| ≤ b` everywhere and `|F| ≤ a` a.s. off `J` (outer measure). -/
theorem abs_integral_le_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → ℝ}
    (hF : AEStronglyMeasurable F P) {a b : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b) (hbound : ∀ ζ, |F ζ| ≤ b) {J : Set Ω}
    (hgood : ∀ᵐ ζ ∂P, ζ ∉ J → |F ζ| ≤ a) : |∫ ζ, F ζ ∂P| ≤ a + b * (P J).toReal := by
  set J' := toMeasurable P J with hJ'
  have hJ'm : MeasurableSet J' := measurableSet_toMeasurable P J
  have hpt : ∀ᵐ ζ ∂P, |F ζ| ≤ a + b * J'.indicator (fun _ => (1 : ℝ)) ζ := by
    filter_upwards [hgood] with ζ hζ
    by_cases hζJ : ζ ∈ J'
    · rw [indicator_of_mem hζJ, mul_one]
      linarith [hbound ζ]
    · rw [indicator_of_notMem hζJ, mul_zero, add_zero]
      exact hζ fun h => hζJ (subset_toMeasurable P J h)
  have hint : Integrable (fun ζ => a + b * J'.indicator (fun _ => (1 : ℝ)) ζ) P :=
    (integrable_const a).add ((integrable_const (1 : ℝ)).indicator hJ'm |>.const_mul b)
  calc |∫ ζ, F ζ ∂P| ≤ ∫ ζ, |F ζ| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ζ, (a + b * J'.indicator (fun _ => (1 : ℝ)) ζ) ∂P := by
        refine integral_mono_ae ?_ hint hpt
        exact Integrable.of_bound hF.norm b (Eventually.of_forall fun ζ => by
          rw [Real.norm_eq_abs, abs_abs]
          exact hbound ζ)
    _ = a + b * (P J).toReal := by
        rw [integral_add (integrable_const a) ((integrable_const (1 : ℝ)).indicator hJ'm |>.const_mul b),
          integral_const, integral_const_mul, integral_indicator hJ'm, setIntegral_const, probReal_univ, one_smul,
          smul_eq_mul, mul_one, measureReal_def, measure_toMeasurable]

/-! ## The one-jump bound (finite boundary) -/

section Jump

variable {V : Type} [Countable V] {G : ConductanceGraph V} {w : V → ℝ} {hmin : G.EnergyMinimizer}
  {𝓧 : ProcessFamily V}

/-- **The one-jump argument of §6.1.2**: for a reflected walk, a finite non-empty boundary set `F ∌ v`, `δ > 0`, and a bounded
continuous `g`, `|E_v[g(X_T) e^{-λT}] - E_v[g(X_S) e^{-λS}]| ≤ M λ δ + 2 M c`, where `T` is the hitting time of `F`,
`S = δ⌈T/δ⌉`, `|g| ≤ M`, and `c ≥ w(x) δ` for every `x ∈ F` (the probability of a jump in `[T, T + δ)`). -/
theorem abs_integral_hitFunctional_sub_sample_le (h : IsReflectedWalk G w hmin 𝓧) (pos : V → Euc d) {F : Finset V}
    (hF : F.Nonempty) {v : V} (hv : v ∉ (↑F : Set V)) {δ : ℝ≥0} (hδ : 0 < δ) {g : Euc d → ℝ} {M : ℝ}
    (hgc : Continuous g) (hgM : ∀ a, |g a| ≤ M) (lam : ℝ≥0) {c : ℝ≥0∞} (hctop : c ≠ ⊤)
    (hc : ∀ x ∈ F, ENNReal.ofReal (w x * δ) ≤ c) :
    |∫ ζ, hitFunctional (↑F : Set V) (fun z => g (pos z)) lam (𝓧.trajectory ζ) ∂𝓧.P v -
        ∫ ζ, g (samplePair pos (↑F : Set V) δ (𝓧.trajectory ζ)).1 *
          Real.exp (-lam * (samplePair pos (↑F : Set V) δ (𝓧.trajectory ζ)).2) ∂𝓧.P v| ≤
      M * lam * δ + 2 * M * c.toReal := by
  classical
  have hM : 0 ≤ M := (abs_nonneg _).trans (hgM 0)
  set τ : 𝓧.Ω → WithTop ℝ≥0 := fun ζ => hitT (↑F : Set V) (𝓧.trajectory ζ) with hτdef
  have hτm : AEMeasurable τ (𝓧.P v) := aemeasurable_hitT h v _
  have hτ : IsAEStoppingTime 𝓧.naturalFiltration (𝓧.P v) τ := isAEStoppingTime_hitT h v _
  obtain ⟨-, -, hrc, hrci, -⟩ := h v
  -- the jump event
  set J : Set 𝓧.Ω := ⋃ x ∈ F, stopEvent 𝓧.X τ x ∩ futureAt 𝓧.X τ ⁻¹' leaveEvent x δ with hJ
  have hJle : 𝓧.P v J ≤ c := by
    have hstep : ∀ x ∈ F, 𝓧.P v (stopEvent 𝓧.X τ x ∩ futureAt 𝓧.X τ ⁻¹' leaveEvent x δ) ≤
        𝓧.P v (stopEvent 𝓧.X τ x) * c := by
      intro x hx
      have hsm := strongMarkov_completed h v hrci hτm hτ x (aemeasurableSetStopped_univ hτ)
        (measurableSet_leaveEvent x δ)
      rw [univ_inter] at hsm
      rw [hsm]
      exact mul_le_mul_right ((lawLeave_le h x δ).trans (hc x hx)) _
    have hsum : ∑ x ∈ F, 𝓧.P v (stopEvent 𝓧.X τ x) ≤ 1 := by
      have hdisj : Set.Pairwise (↑F : Set V) (Function.onFun (AEDisjoint (𝓧.P v)) fun x => stopEvent 𝓧.X τ x) := by
        intro x _ y _ hxy
        refine Disjoint.aedisjoint (Set.disjoint_left.2 fun ζ hx hy => hxy ?_)
        have h₁ := hx.2
        have h₂ := hy.2
        rw [h₁] at h₂
        exact Option.some.inj h₂
      rw [← measure_biUnion_finset₀ hdisj fun x _ => ReflectedWalk.Theorem16.nullMeasurableSet_stopEvent' 𝓧.measurable_X hrc hrci hτm x]
      exact prob_le_one
    calc 𝓧.P v J ≤ ∑ x ∈ F, 𝓧.P v (stopEvent 𝓧.X τ x ∩ futureAt 𝓧.X τ ⁻¹' leaveEvent x δ) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ x ∈ F, 𝓧.P v (stopEvent 𝓧.X τ x) * c := Finset.sum_le_sum hstep
      _ = (∑ x ∈ F, 𝓧.P v (stopEvent 𝓧.X τ x)) * c := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * c := by gcongr
      _ = c := one_mul c
  -- integrability
  let _ : MeasurableSpace V := ⊤
  have _ : MeasurableSingletonClass V := ⟨fun _ => trivial⟩
  have hm₁ : AEStronglyMeasurable (fun ζ => hitFunctional (↑F : Set V) (fun z => g (pos z)) lam (𝓧.trajectory ζ))
      (𝓧.P v) := aestronglyMeasurable_hitFunctional h v hF _ _
  have hFc : Continuous fun q : Euc d × ℝ≥0 => g q.1 * Real.exp (-lam * q.2) := by fun_prop
  have hm₂ : AEStronglyMeasurable (fun ζ => g (samplePair pos (↑F : Set V) δ (𝓧.trajectory ζ)).1 *
      Real.exp (-lam * (samplePair pos (↑F : Set V) δ (𝓧.trajectory ζ)).2)) (𝓧.P v) := by
    refine ((hFc.measurable.comp ((measurable_walkVal pos (↑F : Set V) δ).comp 𝓧.measurable_trajectory)).aestronglyMeasurable).congr
      ?_
    filter_upwards [ae_samplePair_eq_walkVal h pos (Finset.coe_nonempty.2 hF) hδ hv] with ζ hζ
    simp only [Function.comp, hζ]
  have hb₁ : ∀ ζ, |hitFunctional (↑F : Set V) (fun z => g (pos z)) lam (𝓧.trajectory ζ)| ≤ M := fun ζ =>
    abs_hitFunctional_le hM (fun z => hgM (pos z)) lam _
  have hb₂ : ∀ q : Euc d × ℝ≥0, |g q.1 * Real.exp (-lam * q.2)| ≤ M := fun q => by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (-lam * q.2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [lam.coe_nonneg, q.2.coe_nonneg])
    calc |g q.1| * Real.exp (-lam * q.2) ≤ M * 1 := mul_le_mul (hgM _) h1 (Real.exp_pos _).le hM
      _ = M := mul_one M
  have hi₁ : Integrable (fun ζ => hitFunctional (↑F : Set V) (fun z => g (pos z)) lam (𝓧.trajectory ζ)) (𝓧.P v) :=
    Integrable.of_bound hm₁ M (Eventually.of_forall fun ζ => (Real.norm_eq_abs _).le.trans (hb₁ ζ))
  have hi₂ : Integrable (fun ζ => g (samplePair pos (↑F : Set V) δ (𝓧.trajectory ζ)).1 *
      Real.exp (-lam * (samplePair pos (↑F : Set V) δ (𝓧.trajectory ζ)).2)) (𝓧.P v) :=
    Integrable.of_bound hm₂ M (Eventually.of_forall fun ζ => (Real.norm_eq_abs _).le.trans (hb₂ _))
  rw [← integral_sub hi₁ hi₂]
  have hJr : (𝓧.P v J).toReal ≤ c.toReal := ENNReal.toReal_mono hctop hJle
  refine (abs_integral_le_of_ae (a := M * lam * δ) (b := 2 * M) (hm₁.sub hm₂) (by positivity) (by positivity)
    (fun ζ => ?_) (J := J) ?_).trans (by gcongr)
  · calc |hitFunctional (↑F : Set V) (fun z => g (pos z)) lam (𝓧.trajectory ζ) -
          g (samplePair pos (↑F : Set V) δ (𝓧.trajectory ζ)).1 *
            Real.exp (-lam * (samplePair pos (↑F : Set V) δ (𝓧.trajectory ζ)).2)|
        ≤ |hitFunctional (↑F : Set V) (fun z => g (pos z)) lam (𝓧.trajectory ζ)| +
            |g (samplePair pos (↑F : Set V) δ (𝓧.trajectory ζ)).1 *
              Real.exp (-lam * (samplePair pos (↑F : Set V) δ (𝓧.trajectory ζ)).2)| := abs_sub _ _
      _ ≤ M + M := add_le_add (hb₁ ζ) (hb₂ _)
      _ = 2 * M := by ring
  · -- off the jump event
    filter_upwards [hrc, hrci, ae_hitT_attained h v hF, ae_sampling_bounds h hv hδ] with ζ hζrc hζrci hatt hbds hζJ
    obtain ⟨t, ht, x, hxF, hxt⟩ := hatt
    obtain ⟨h₁, h₂, h₃⟩ := hbds t ht
    have hτζ : τ ζ = (t : WithTop ℝ≥0) := ht
    -- the walk does not leave `x` on `[t, t + δ)`
    have hstop : ζ ∈ stopEvent 𝓧.X τ x := by
      refine ⟨by rw [hτζ]; exact WithTop.coe_ne_top, ?_⟩
      simp only [stoppedValue, hτζ]
      exact hxt
    have hnoleave : futureAt 𝓧.X τ ζ ∉ leaveEvent x δ := fun hl =>
      hζJ (mem_biUnion hxF ⟨hstop, hl⟩)
    have hfut : futureAt 𝓧.X τ ζ = fun s => 𝓧.trajectory ζ (s + t) := by
      funext s
      simp only [futureAt, hτζ]
      rfl
    have hdy : ∀ k j, dyadicTime k j < δ → 𝓧.trajectory ζ (dyadicTime k j + t) = some x := by
      intro k j hkj
      by_contra hne
      refine hnoleave ⟨k, j, hkj, ?_⟩
      rw [hfut]
      exact hne
    have hS : samplingTime (↑F : Set V) δ (𝓧.trajectory ζ) = (gridCeil δ t : WithTop ℝ≥0) := by
      rw [samplingTime, ht]
      rfl
    have hSt : sampleTime (↑F : Set V) δ (𝓧.trajectory ζ) = gridCeil δ t := by
      rw [sampleTime, hS, WithTop.untopD_coe]
    have h₄ : gridCeil δ t < t + δ := (tsub_lt_iff_right h₃).1 h₁
    have hlt : gridCeil δ t - t < δ := (tsub_lt_iff_left h₂.le).2 h₄
    have hxS : 𝓧.trajectory ζ (gridCeil δ t) = some x := by
      have := eq_some_of_forall_dyadic hζrc hζrci hdy hlt
      rwa [tsub_add_cancel_of_le h₂.le] at this
    have hval₁ : hitFunctional (↑F : Set V) (fun z => g (pos z)) lam (𝓧.trajectory ζ) =
        g (pos x) * Real.exp (-lam * t) := by
      rw [hitFunctional, ht, laplaceTop_coe]
      have : (𝓧.trajectory ζ) ((t : WithTop ℝ≥0).untopA) = some x := hxt
      rw [this]
      rfl
    have hval₂ : samplePair pos (↑F : Set V) δ (𝓧.trajectory ζ) = (pos x, gridCeil δ t) := by
      simp only [samplePair, hSt, hxS]
      rfl
    show |hitFunctional (↑F : Set V) (fun z => g (pos z)) lam (𝓧.trajectory ζ) -
      g (samplePair pos (↑F : Set V) δ (𝓧.trajectory ζ)).1 *
        Real.exp (-lam * (samplePair pos (↑F : Set V) δ (𝓧.trajectory ζ)).2)| ≤ M * lam * δ
    rw [hval₁, hval₂]
    simp only
    rw [← mul_sub, abs_mul]
    have hexp := abs_exp_neg_mul_sub_le lam.coe_nonneg t.coe_nonneg (NNReal.coe_le_coe.2 h₂.le)
    have hSδ : ((gridCeil δ t : ℝ≥0) : ℝ) - t ≤ δ := by
      have := NNReal.coe_lt_coe.2 hlt
      rw [NNReal.coe_sub h₂.le] at this
      exact this.le
    calc |g (pos x)| * |Real.exp (-lam * t) - Real.exp (-lam * (gridCeil δ t : ℝ≥0))|
        ≤ M * (lam * (((gridCeil δ t : ℝ≥0) : ℝ) - t)) := mul_le_mul (hgM _) hexp (abs_nonneg _) hM
      _ ≤ M * (lam * δ) := by gcongr
      _ = M * lam * δ := by ring

end Jump

/-! ## Lemma 6.12 -/

section Lemma612

variable {x₀ : Euc d} {R : ℝ} {U D : Set (Euc d)} {μ : Measure (Euc d)} {G : ℕ → OrthogonalTiling d}

/-- **(6.27)** for `B = B_R(x₀)`, the time meshes `δ_n`, functions `u_n : V̄_n[B] → ℝ`, `g` and `λ ≥ 0`:
`lim_n sup_{v ∈ V_n[B]} |u_n(v) - E_v[g(X^n_{S^n}) e^{-λS^n}]| = 0` (supremum in `[0, ∞]`). -/
def Eq627 (G : ℕ → OrthogonalTiling d) (U : Set (Euc d)) (x₀ : Euc d) (R : ℝ)
    (𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) U)) (δ : ℕ → ℝ≥0)
    (u : (n : ℕ) → closedCellsMeeting (G n) (ball x₀ R) → ℝ) (g : Euc d → ℝ) (lam : ℝ≥0) : Prop :=
  Tendsto (fun n => ⨆ v ∈ ballCells (G n) U (ball x₀ R),
      ENNReal.ofReal |Revised.extendCells (G n) (ball x₀ R) (u n) (v : (G n).V) -
        ∫ ζ, g (samplePair (fun w : closedCellsMeeting (G n) U => (G n).pos w) (ballBoundary (G n) U (ball x₀ R)) (δ n)
            ((𝓧 n).trajectory ζ)).1 *
          Real.exp (-lam * (samplePair (fun w : closedCellsMeeting (G n) U => (G n).pos w)
            (ballBoundary (G n) U (ball x₀ R)) (δ n) ((𝓧 n).trajectory ζ)).2) ∂(𝓧 n).P v|) atTop (𝓝 0)

/-- A printed minimiser only depends on the data at the positions of `∂V[B]`. -/
theorem isPrintedMinimizer_congr {T : OrthogonalTiling d} {B : Set (Euc d)} {ν : Measure (Euc d)} {g g' : Euc d → ℝ}
    {u : closedCellsMeeting T B → ℝ} (h : ∀ v ∈ boundaryCellsMeeting T B, g (T.pos v) = g' (T.pos v))
    (hu : Revised.IsPrintedMinimizer ν g u) : Revised.IsPrintedMinimizer ν g' u :=
  ⟨fun v hv => (hu.1 v hv).trans (h v hv), fun f hf => hu.2 f fun v hv => (hf v hv).trans (h v hv).symm⟩

/-- **The preparation of Lemma 6.12**: a smooth compactly supported `g'` equal to `g` near the reference graphs, the outer
minimisers `w_n` with data `g'`, and, for large `n` and `v ∈ V_n[B]`, `u_n(v) = w_n(v)` and
`E_v[g(X_S) e^{-λS}] = E_v[g'(X_S) e^{-λS}]`. -/
theorem exists_outer_of_isPrintedMinimizer (hS : Setup d x₀ R U D) (hμD : μ Dᶜ = 0) {δd Cd : ℝ}
    (hdec : DecayCondition D μ δd Cd) (hG : IsTilingSequenceFor G D)
    (𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) U)) (δ : ℕ → ℝ≥0) {g : Euc d → ℝ}
    (hg : ContDiff ℝ ∞ g) (lam : ℝ≥0) (u : (n : ℕ) → closedCellsMeeting (G n) (ball x₀ R) → ℝ)
    (hu : ∀ᶠ n in atTop, Revised.IsPrintedMinimizer ((lam : ℝ≥0∞) • μ) g (u n)) :
    ∃ (g' : Euc d → ℝ) (w : ∀ n, closedCellsMeeting (G n) U → ℝ), ContDiff ℝ ∞ g' ∧ HasCompactSupport g' ∧
      (∀ᶠ n in atTop, IsKilledMinimizer (refGraph (G n) (hG.locallyFinite n) U) (fun v => lam * refKilling (G n) U μ v)
        (ballBoundary (G n) U (ball x₀ R)) (fun v => g' ((G n).pos v)) (w n)) ∧
      ∀ᶠ n in atTop, ∀ v ∈ ballCells (G n) U (ball x₀ R),
        Revised.extendCells (G n) (ball x₀ R) (u n) (v : (G n).V) = w n v ∧
        ∫ ζ, g (samplePair (fun w : closedCellsMeeting (G n) U => (G n).pos w) (ballBoundary (G n) U (ball x₀ R)) (δ n)
            ((𝓧 n).trajectory ζ)).1 * Real.exp (-lam * (samplePair (fun w : closedCellsMeeting (G n) U => (G n).pos w)
              (ballBoundary (G n) U (ball x₀ R)) (δ n) ((𝓧 n).trajectory ζ)).2) ∂(𝓧 n).P v =
          ∫ ζ, g' (samplePair (fun w : closedCellsMeeting (G n) U => (G n).pos w) (ballBoundary (G n) U (ball x₀ R))
            (δ n) ((𝓧 n).trajectory ζ)).1 * Real.exp (-lam * (samplePair (fun w : closedCellsMeeting (G n) U =>
              (G n).pos w) (ballBoundary (G n) U (ball x₀ R)) (δ n) ((𝓧 n).trajectory ζ)).2) ∂(𝓧 n).P v := by
  have hd := hS.two_le
  have hBU := hS.ball_subset_U
  have hSb : Bornology.IsBounded (insert (0 : Euc d) U) := hS.bounded_U.insert 0
  obtain ⟨g', hg', hg'c, hg'eq⟩ := exists_smooth_compactSupport_eqOn hg hSb
  obtain ⟨L, M, hL0, hM, hgL, hgM⟩ := exists_lipschitz_bound_of_contDiff hg' hg'c
  have hconn := hG.connected_refGraph hd hS.isOpen_U hS.isConnected_U hS.U_subset_D
  have hbdne := hG.eventually_ballBoundary_nonempty hd hS.isOpen_D hS.radius_pos hS.closure_ball_subset_D hBU
  classical
  let w : ∀ n, closedCellsMeeting (G n) U → ℝ := fun n =>
    if h : ∃ w, IsKilledMinimizer (refGraph (G n) (hG.locallyFinite n) U) (fun v => lam * refKilling (G n) U μ v)
      (ballBoundary (G n) U (ball x₀ R)) (fun v => g' ((G n).pos v)) w then h.choose else 0
  have hw : ∀ᶠ n in atTop, IsKilledMinimizer (refGraph (G n) (hG.locallyFinite n) U)
      (fun v => lam * refKilling (G n) U μ v) (ballBoundary (G n) U (ball x₀ R)) (fun v => g' ((G n).pos v)) (w n) := by
    filter_upwards [hbdne] with n hn
    have hex := exists_isKilledMinimizer_of_lipschitz (by omega) (hG.locallyFinite n) (hG.bounded n) (hconn n) hn
      (summable_mul_refKilling hdec hμD (by omega) hS.bounded_D (G n) U lam) hgL hgM
    simp only [w, dite_eq_left hex]
    exact hex.choose_spec
  have hfinμ : ∀ᶠ n in atTop, ∀ v ∈ cellsMeeting (G n) (ball x₀ R), μ ((G n).cell v).carrier ≠ ⊤ := by
    filter_upwards [hG.eventually_cell_subset hS.isOpen_D hS.bounded_U hS.closure_U_subset] with n hn v hv
    exact ((measure_mono (hn v (Or.inl (cellsMeeting_mono (G n) hBU hv)))).trans_lt
      (measure_lt_top_of_isBounded hdec hS.bounded_D)).ne
  refine ⟨g', w, hg', hg'c, hw, ?_⟩
  filter_upwards [hw, hu, hfinμ, eventually_cellsAccessible hS hG, hG.eventually_mesh_lt (ε := 1 / 2) (by norm_num)]
    with n hwn hun hfn hacc hmesh v hv
  -- positions of the outer graph lie where `g = g'`
  have hpos : ∀ y ∈ closedCellsMeeting (G n) U, (G n).pos y ∈ cthickening 1 (insert (0 : Euc d) U) := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := exists_dist_le_two_mesh_of_mem_closedCellsMeeting (G n) hy hmesh.1
      (interior_subset ((G n).pos_mem_interior y))
    exact mem_cthickening_of_dist_le _ x 1 _ (mem_insert_of_mem _ hx) (by linarith [hmesh.2])
  have hun' : Revised.IsPrintedMinimizer ((lam : ℝ≥0∞) • μ) g' (u n) := by
    refine isPrintedMinimizer_congr (fun y hy => (hg'eq _ (hpos y ?_)).symm) hun
    obtain ⟨-, z, hz, hadj⟩ := hy
    exact mem_closedCellsMeeting_of_adj (G n) (cellsMeeting_mono (G n) hBU hz) hadj
  refine ⟨?_, ?_⟩
  · have heq := extendCells_eq_of_isPrintedMinimizer (hG.locallyFinite n) hBU hfn hacc hwn hun' (v : (G n).V)
      (Or.inl hv)
    rw [heq, ParameterizedWalk.extendCells_coe]
  · refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    simp only [samplePair]
    cases (𝓧 n).trajectory ζ (sampleTime (ballBoundary (G n) U (ball x₀ R)) (δ n) ((𝓧 n).trajectory ζ)) with
    | none => simp only [Option.elim_none, hg'eq 0 (self_subset_cthickening _ (mem_insert _ _))]
    | some y => simp only [Option.elim_some, hg'eq _ (hpos y y.2)]

/-- **Lemma 6.12, finite tilings** (any admissible `µ`): if every `G_n` is finite and `δ_n > 0`, `δ_n → 0` with
`δ_n max_{v ∈ ∂V_n[B]} π(v)/µ(P_v) → 0` (the rate `refRate`, maximum as a supremum in `[0, ∞]`), then (6.27) holds for every
family of minimisers `u_n` of (6.26) and every `g ∈ C^∞`, `λ ≥ 0`. The one-jump argument
(`abs_integral_hitFunctional_sub_sample_le`) and Lemma 2.18 with finite boundary. -/
theorem eq627_finite (hS : Setup d x₀ R U D) (hμ : IsAdmissible D μ) (hG : IsTilingSequenceFor G D)
    (hfin : ∀ n, Finite (G n).V) (𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) U))
    (h𝓧 : ∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) U μ (𝓧 n)) (δ : ℕ → ℝ≥0) (hδpos : ∀ n, 0 < δ n)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hrate : Tendsto (fun n => (δ n : ℝ≥0∞) * ⨆ v ∈ ballBoundary (G n) U (ball x₀ R),
      ENNReal.ofReal (refRate (G n) (hG.locallyFinite n) U μ v)) atTop (𝓝 0))
    {g : Euc d → ℝ} (hg : ContDiff ℝ ∞ g) (lam : ℝ≥0) (u : (n : ℕ) → closedCellsMeeting (G n) (ball x₀ R) → ℝ)
    (hu : ∀ᶠ n in atTop, Revised.IsPrintedMinimizer ((lam : ℝ≥0∞) • μ) g (u n)) :
    Eq627 G U x₀ R 𝓧 δ u g lam := by
  obtain ⟨hμD, ⟨δd, Cd, hdec⟩, -⟩ := hμ
  obtain ⟨g', w, hg', hg'c, hw, hprep⟩ := exists_outer_of_isPrintedMinimizer hS hμD hdec hG 𝓧 δ hg lam u hu
  obtain ⟨L, M, hL0, hM, hgL, hgM⟩ := exists_lipschitz_bound_of_contDiff hg' hg'c
  have hconn := hG.connected_refGraph hS.two_le hS.isOpen_U hS.isConnected_U hS.U_subset_D
  have hbdne := hG.eventually_ballBoundary_nonempty hS.two_le hS.isOpen_D hS.radius_pos hS.closure_ball_subset_D
    hS.ball_subset_U
  refine tendsto_zero_of_forall_eventually_le fun η hη => ?_
  have hδ' : Tendsto (fun n => M * lam * (δ n : ℝ)) atTop (𝓝 0) := by
    have := (NNReal.tendsto_coe.2 hδ).const_mul (M * lam)
    simpa using this
  have hsmall₁ : ∀ᶠ n in atTop, M * lam * (δ n : ℝ) ≤ η / 2 := hδ'.eventually (ge_mem_nhds (by positivity))
  have hsmall₂ : ∀ᶠ n in atTop, (δ n : ℝ≥0∞) * ⨆ v ∈ ballBoundary (G n) U (ball x₀ R),
      ENNReal.ofReal (refRate (G n) (hG.locallyFinite n) U μ v) ≤ ENNReal.ofReal (η / (4 * (M + 1))) :=
    hrate.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 (by positivity)))
  filter_upwards [hprep, hw, h𝓧, hbdne, hsmall₁, hsmall₂] with n hn hwn hX hbn hs₁ hs₂
  refine iSup₂_le fun v hv => ENNReal.ofReal_le_ofReal ?_
  obtain ⟨hu_eq, hint_eq⟩ := hn v hv
  rw [hu_eq, hint_eq]
  have := hfin n
  have hFfin : (ballBoundary (G n) U (ball x₀ R)).Finite := Set.toFinite _
  set F := hFfin.toFinset with hF
  have hFcoe : (↑F : Set (closedCellsMeeting (G n) U)) = ballBoundary (G n) U (ball x₀ R) := hFfin.coe_toFinset
  have hFne : F.Nonempty := by
    rw [← Finset.coe_nonempty, hFcoe]
    exact hbn
  have hs : Summable fun v : closedCellsMeeting (G n) U => cellMass (G n) μ v := Summable.of_finite
  have hwF : IsKilledMinimizer (refGraph (G n) (hG.locallyFinite n) U) (fun v => lam * refKilling (G n) U μ v) (↑F)
      (fun v => g' ((G n).pos v)) (w n) := by
    rw [hFcoe]
    exact hwn
  rw [hX.eq_integral_hitFunctional (hconn n) hs lam hFne hwF v]
  obtain ⟨hmin, hrw⟩ := hX
  set c : ℝ≥0∞ := (δ n : ℝ≥0∞) * ⨆ v ∈ ballBoundary (G n) U (ball x₀ R),
    ENNReal.ofReal (refRate (G n) (hG.locallyFinite n) U μ v) with hc
  have hctop : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs₂
  have hcle : c.toReal ≤ η / (4 * (M + 1)) := ENNReal.toReal_le_of_le_ofReal (by positivity) hs₂
  have hcx : ∀ x ∈ F, ENNReal.ofReal (refRate (G n) (hG.locallyFinite n) U μ x * δ n) ≤ c := by
    intro x hx
    rw [hFfin.mem_toFinset] at hx
    have hr0 : 0 ≤ refRate (G n) (hG.locallyFinite n) U μ x := (rate_pos_of_isReflectedWalk hrw x).le
    rw [ENNReal.ofReal_mul hr0, ENNReal.ofReal_coe_nnreal, hc, mul_comm]
    exact mul_le_mul' le_rfl (le_iSup₂ (f := fun v (_ : v ∈ ballBoundary (G n) U (ball x₀ R)) =>
      ENNReal.ofReal (refRate (G n) (hG.locallyFinite n) U μ v)) x hx)
  have hvF : v ∉ (↑F : Set (closedCellsMeeting (G n) U)) := by
    rw [hFcoe]
    exact notMem_ballBoundary_of_mem hv
  have hjump := abs_integral_hitFunctional_sub_sample_le hrw (fun w : closedCellsMeeting (G n) U => (G n).pos w) hFne
    hvF (hδpos n) hg'.continuous hgM lam hctop hcx
  rw [hFcoe] at hjump ⊢
  calc _ ≤ M * lam * δ n + 2 * M * c.toReal := hjump
    _ ≤ η / 2 + 2 * M * (η / (4 * (M + 1))) := by gcongr
    _ ≤ η := by
        have : 2 * M * (η / (4 * (M + 1))) ≤ η / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        linarith

/-- **Lemma 6.12, `µ = λ_d`**: if `δ_n > 0`, `δ_n → 0` satisfy (6.25) (the sequence of Corollary 6.11), then (6.27) holds
for every family of minimisers `u_n` of (6.26) and every `g ∈ C^∞`, `λ ≥ 0`. The old core
`eventually_abs_ballMinimizer_sub_walkSample_le` with the window threshold `δ_n^{1/4}` (`{Win > δ_n^{1/4}}` lies in the
printed event of (6.25)). -/
theorem eq627_lebesgue (hS : Setup d x₀ R U D) (hG : IsTilingSequenceFor G D)
    (𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) U))
    (h𝓧 : ∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) U (volume.restrict D) (𝓧 n)) (δ : ℕ → ℝ≥0)
    (hδpos : ∀ n, 0 < δ n) (hδ : Tendsto δ atTop (𝓝 0)) (h625 : Eq625 G U x₀ R 𝓧 δ) {g : Euc d → ℝ}
    (hg : ContDiff ℝ ∞ g) (lam : ℝ≥0) (u : (n : ℕ) → closedCellsMeeting (G n) (ball x₀ R) → ℝ)
    (hu : ∀ᶠ n in atTop, Revised.IsPrintedMinimizer ((lam : ℝ≥0∞) • volume.restrict D) g (u n)) :
    Eq627 G U x₀ R 𝓧 δ u g lam := by
  have hμD := volume_restrict_compl D hS.isOpen_D.measurableSet
  have hdec := decayCondition_volume_restrict (d := d) D
  obtain ⟨g', w, hg', hg'c, hw, hprep⟩ := exists_outer_of_isPrintedMinimizer hS hμD hdec hG 𝓧 δ hg lam u hu
  have hr : Tendsto (fun n => ((δ n : ℝ≥0) : ℝ) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ((δ n : ℝ≥0) : ℝ)) atTop (𝓝 0) := by simpa using NNReal.tendsto_coe.2 hδ
    have h2 := (Real.continuousAt_rpow_const 0 (1 / 4 : ℝ) (Or.inr (by norm_num))).tendsto.comp h1
    rwa [Real.zero_rpow (by norm_num)] at h2
  have hwin : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ v ∈ ballCells (G n) U (ball x₀ R),
      (𝓧 n).P v {ζ | WindowExceeds (fun v : closedCellsMeeting (G n) U => (G n).pos v)
        (ballBoundary (G n) U (ball x₀ R)) (δ n) (((δ n : ℝ≥0) : ℝ) ^ (1 / 4 : ℝ)) ((𝓧 n).trajectory ζ)} ≤ ε := by
    intro ε hε
    rw [Eq625, ENNReal.tendsto_nhds_zero] at h625
    filter_upwards [h625 ε hε] with n hn v hv
    exact le_trans (measure_mono fun ζ hζ => le_windowOsc_of_windowExceeds hζ) ((le_iSup₂ (f := fun v
      (_ : v ∈ ballCells (G n) U (ball x₀ R)) => (𝓧 n).P v {ζ | ENNReal.ofReal (((δ n : ℝ≥0) : ℝ) ^ (1 / 4 : ℝ)) ≤
        windowOsc (fun w : closedCellsMeeting (G n) U => (G n).pos w) (ballBoundary (G n) U (ball x₀ R)) (δ n)
          ((𝓧 n).trajectory ζ)}) v hv).trans hn)
  have h612 := eventually_abs_ballMinimizer_sub_walkSample_le hG hS.two_le hS.isOpen_D hS.bounded_D hS.isOpen_U
    hS.isConnected_U hS.closure_U_subset hμD hdec 𝓧 h𝓧 hS.radius_pos hS.closure_ball_subset δ hδpos hδ _
    (fun n => Real.rpow_nonneg (NNReal.coe_nonneg _) _) hr hwin hg' hg'c lam w hw
  have hbdne := hG.eventually_ballBoundary_nonempty hS.two_le hS.isOpen_D hS.radius_pos hS.closure_ball_subset_D
    hS.ball_subset_U
  refine tendsto_zero_of_forall_eventually_le fun η hη => ?_
  filter_upwards [h612 η hη, hprep, h𝓧, hbdne] with n hn hpn hX hbn
  refine iSup₂_le fun v hv => ENNReal.ofReal_le_ofReal ?_
  obtain ⟨hu_eq, hint_eq⟩ := hpn v hv
  obtain ⟨hmin, hrw⟩ := hX
  have hF : Continuous fun q : Euc d × ℝ≥0 => g' q.1 * Real.exp (-lam * q.2) := by
    have := hg'.continuous
    fun_prop
  rw [hu_eq, hint_eq, integral_samplePair_eq hrw _ hbn (hδpos n) (notMem_ballBoundary_of_mem hv) hF]
  exact hn v hv

end Lemma612

end ParameterizedWalk.Revised.S6
