import ParameterizedWalk.Joint.WalkExitBall
import ParameterizedWalk.Coupling.WalkStep

/-!
# The Laplace transform at the sampling time (Paper Lemma 6.12, Prop 6.5)

Blueprint W4 §6.1.2. The sampling time `S = δ⌈T/δ⌉` of the hitting time `T` of `∂V_n[B]` and the position `X_S` are taken in
PW-WP9A's everywhere measurable form `walkVal pos A δ` (the "detected" sampling time `detTime`), which agrees a.s. with
PW-WP8A's `samplingTime` (PW-WP9A's `ae_samplingTime_eq_detTime`).

* `hitT_anti`: the hitting time is antitone in the set;
* `abs_hitFunctional_sub_walkVal_le`: the pathwise comparison of `g(X_{T_m}) e^{-λ T_m}` and `g(X_S) e^{-λ S}` on the event
  `{T_m < S, Win ≤ r}` (Paper (6.30)–(6.32));
* `abs_killedMinimizer_sub_integral_walkVal_le`: **the core of Paper Lemma 6.12** for one reflected walk:
  `|u(v) - E_v[g(X_S) e^{-λ S}]| ≤ 2 L r + M λ δ + 2 M P_v[Win > r]` for `g` `L`-Lipschitz and bounded by `M`;
* `eventually_abs_ballMinimizer_sub_walkSample_le`: **Paper Lemma 6.12, (6.27)**;
* `eventually_abs_walkSample_sub_ballExitLaplace_le`: **Paper Prop 6.5, (6.3)**.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal ContDiff

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk ReflectedWalk.Theorem16

variable {d : ℕ}

/-! ## The detected sampling time -/

section Bridge

variable {V : Type*}

/-- The hitting time is antitone in the set. -/
lemma hitT_anti {A A' : Set V} (h : A ⊆ A') (γ : Trajectory V) : hitT A' γ ≤ hitT A γ :=
  le_hitT_of_forall fun _ _ hy hγ => hitT_le_of_mem (h hy) hγ

end Bridge

/-! ## The pathwise comparison -/

section Pathwise

variable {V : Type*}

/-- `|e^{-λa} - e^{-λb}| ≤ λ (b - a)` for `0 ≤ a ≤ b`, `λ ≥ 0`. -/
lemma abs_exp_neg_mul_sub_le {lam a b : ℝ} (hlam : 0 ≤ lam) (ha : 0 ≤ a) (hab : a ≤ b) :
    |Real.exp (-lam * a) - Real.exp (-lam * b)| ≤ lam * (b - a) := by
  have hx : 0 ≤ lam * (b - a) := mul_nonneg hlam (sub_nonneg.2 hab)
  have h1 : Real.exp (-lam * b) ≤ Real.exp (-lam * a) := Real.exp_le_exp.2 (by nlinarith)
  rw [abs_of_nonneg (sub_nonneg.2 h1)]
  have h2 : Real.exp (-lam * b) = Real.exp (-lam * a) * Real.exp (-(lam * (b - a))) := by
    rw [← Real.exp_add]
    ring_nf
  have h3 : Real.exp (-lam * a) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h4 := Real.one_sub_le_exp_neg (lam * (b - a))
  have h5 : 0 ≤ 1 - Real.exp (-(lam * (b - a))) := by
    have : Real.exp (-(lam * (b - a))) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  rw [h2]
  calc Real.exp (-lam * a) - Real.exp (-lam * a) * Real.exp (-(lam * (b - a)))
      = Real.exp (-lam * a) * (1 - Real.exp (-(lam * (b - a)))) := by ring
    _ ≤ 1 * (1 - Real.exp (-(lam * (b - a)))) := mul_le_mul_of_nonneg_right h3 h5
    _ ≤ lam * (b - a) := by linarith

/-- **The pathwise step of Paper (6.30)–(6.32)**: on a path with `T = hitT A > 0` finite and off the grid, `S = δ⌈T/δ⌉`, a
finite `F ⊆ A` hit at `t_F < S` at the vertex `y`, `X_S`, `X_{S-δ}` vertices, and window oscillation `≤ r`,
`|g(X_{t_F}) e^{-λ t_F} - g(X_S) e^{-λ S}| ≤ 2 L r + M λ δ`. -/
lemma abs_hitFunctional_sub_walkVal_le {E : Type*} [PseudoMetricSpace E] [Zero E] (pos : V → E) {γ : Trajectory V}
    {A F : Set V} (hFA : F ⊆ A) {δ : ℝ≥0} (hδ : 0 < δ) {T₀ : ℝ≥0} (hT : hitT A γ = T₀) (hT0 : 0 < T₀)
    (hgrid : ∀ k : ℕ, T₀ ≠ (k : ℝ≥0) * δ) {tF : ℝ≥0} (htF : hitT F γ = tF) {y : V} (hy : γ tF = some y)
    (htFS : tF < gridCeil δ T₀) (hdet : detTime A δ γ = gridCeil δ T₀) {x y₀ : V}
    (hx : γ (gridCeil δ T₀) = some x) (hy₀ : γ (gridCeil δ T₀ - δ) = some y₀) {r : ℝ}
    (hwin : ¬ WindowExceeds pos A δ r γ) {g : E → ℝ} {L M : ℝ} (hL : 0 ≤ L)
    (hgL : ∀ a b, |g a - g b| ≤ L * dist a b) (hgM : ∀ a, |g a| ≤ M) (lam : ℝ≥0) :
    |hitFunctional F (fun z => g (pos z)) lam γ -
        g (walkVal pos A δ γ).1 * Real.exp (-lam * (walkVal pos A δ γ).2)| ≤ 2 * L * r + M * lam * δ := by
  set S := gridCeil δ T₀ with hS
  obtain ⟨hSδ, hTS, hδS⟩ := gridCeil_bounds hδ hT0 hgrid
  have hTtF : T₀ ≤ tF := by
    have := hitT_anti hFA γ
    rw [hT, htF] at this
    exact WithTop.coe_le_coe.1 this
  -- the values
  have hF : hitFunctional F (fun z => g (pos z)) lam γ = g (pos y) * Real.exp (-lam * tF) := by
    rw [hitFunctional, htF, laplaceTop_coe]
    have : γ ((tF : WithTop ℝ≥0).untopA) = some y := hy
    rw [this]
    rfl
  have hW : walkVal pos A δ γ = (pos x, S) := by
    rw [walkVal, hdet, hx]
    rfl
  rw [hF, hW]
  -- the window bound
  have hsamp : samplingTime A δ γ = (S : WithTop ℝ≥0) := by
    rw [samplingTime, hT]
    rfl
  have hwin₁ : dist (pos y) (pos y₀) ≤ r := by
    by_contra hc
    exact hwin ⟨S, hsamp, tF, ⟨(hSδ.trans_le hTtF).le, htFS.le⟩, y, y₀, hy, hy₀, not_le.1 hc⟩
  have hwin₂ : dist (pos x) (pos y₀) ≤ r := by
    by_contra hc
    exact hwin ⟨S, hsamp, S, ⟨tsub_le_self, le_rfl⟩, x, y₀, hx, hy₀, not_le.1 hc⟩
  have hr0 : 0 ≤ r := dist_nonneg.trans hwin₂
  have hgxy : |g (pos y) - g (pos x)| ≤ L * (2 * r) := by
    refine (hgL _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
    calc dist (pos y) (pos x) ≤ dist (pos y) (pos y₀) + dist (pos x) (pos y₀) := dist_triangle_right _ _ _
      _ ≤ r + r := add_le_add hwin₁ hwin₂
      _ = 2 * r := by ring
  have hS' : S < T₀ + δ := (tsub_lt_iff_right hδS).1 hSδ
  have hexp : |Real.exp (-lam * tF) - Real.exp (-lam * S)| ≤ lam * δ := by
    refine (abs_exp_neg_mul_sub_le lam.coe_nonneg tF.coe_nonneg (NNReal.coe_le_coe.2 htFS.le)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ lam.coe_nonneg
    have h₁ : (S : ℝ) < T₀ + δ := by exact_mod_cast hS'
    have h₂ : (T₀ : ℝ) ≤ tF := NNReal.coe_le_coe.2 hTtF
    linarith
  have hM : 0 ≤ M := (abs_nonneg _).trans (hgM (pos x))
  have he1 : Real.exp (-lam * tF) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [lam.coe_nonneg, tF.coe_nonneg])
  have he0 : 0 ≤ Real.exp (-lam * tF) := (Real.exp_pos _).le
  have t1 : |g (pos y) - g (pos x)| * Real.exp (-lam * tF) ≤ L * (2 * r) * 1 :=
    mul_le_mul hgxy he1 he0 (by positivity)
  have t2 : |g (pos x)| * |Real.exp (-lam * tF) - Real.exp (-lam * S)| ≤ M * (lam * δ) :=
    mul_le_mul (hgM _) hexp (abs_nonneg _) hM
  calc |g (pos y) * Real.exp (-lam * tF) - g (pos x) * Real.exp (-lam * S)|
      = |(g (pos y) - g (pos x)) * Real.exp (-lam * tF) +
          g (pos x) * (Real.exp (-lam * tF) - Real.exp (-lam * S))| := by ring_nf
    _ ≤ |g (pos y) - g (pos x)| * Real.exp (-lam * tF) +
          |g (pos x)| * |Real.exp (-lam * tF) - Real.exp (-lam * S)| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg he0]
    _ ≤ L * (2 * r) * 1 + M * (lam * δ) := add_le_add t1 t2
    _ = 2 * L * r + M * lam * δ := by ring

end Pathwise

/-! ## The core of Paper Lemma 6.12 for one walk -/

section Walk

variable {V : Type*} [Countable V] [Nontrivial V] {G : ConductanceGraph V} {w : V → ℝ} {hmin : G.EnergyMinimizer}
  {𝓧 : ProcessFamily V}

omit [Countable V] [Nontrivial V] in
lemma abs_hitFunctional_le {F : Set V} {g : V → ℝ} {M : ℝ} (hM : 0 ≤ M) (hg : ∀ x, |g x| ≤ M) (lam : ℝ≥0)
    (γ : Trajectory V) : |hitFunctional F g lam γ| ≤ M := by
  rw [hitFunctional, abs_mul, abs_of_nonneg (laplaceTop_nonneg _ _)]
  have h1 : laplaceTop lam (hitT F γ) ≤ 1 := laplaceTop_le_one lam.coe_nonneg _
  have h2 : |(γ (hitT F γ).untopA).elim 0 g| ≤ M := by
    cases γ (hitT F γ).untopA with
    | none => simpa using hM
    | some y => exact hg y
  calc |(γ (hitT F γ).untopA).elim 0 g| * laplaceTop lam (hitT F γ) ≤ M * 1 :=
        mul_le_mul h2 h1 (laplaceTop_nonneg _ _) hM
    _ = M := mul_one M

/-- **The core of Paper Lemma 6.12** for one reflected walk with `w > 0`, `∑ π/w < ∞`: if `u` minimises the energy with
killing `λπ/w` and data `g ∘ pos` on `A`, `g` `L`-Lipschitz and bounded by `M`, then for a start `v ∉ A`,
`|u(v) - E_v[g(X_S) e^{-λ S}]| ≤ 2 L r + M λ δ + 2 M P_v[Win > r]`, where `S = δ⌈T_A/δ⌉` and `Win` is the window
oscillation (PW-WP8A's `WindowExceeds`). Proof: along a finite exhaustion `F_m ↑ A`, `u(v) = lim E_v[g(X_{T_m}) e^{-λ T_m}]`
(Paper Prop 2.5, Lemma 2.18); a.s. `T_m < S` for large `m`, and then the pathwise bound applies off the window event; the
excess over `2Lr + Mλδ + 2M 1_{Win}` tends to `0` by dominated convergence. -/
theorem abs_killedMinimizer_sub_integral_walkVal_le (hG : G.toSimpleGraph.Connected) (hw : ∀ x, 0 < w x)
    (hsum : Summable fun x => G.pi x / w x) (h : IsReflectedWalk G w hmin 𝓧) (pos : V → Euc d) {A : Set V}
    (hA : A.Nonempty) {v : V} (hv : v ∉ A) {δ : ℝ≥0} (hδ : 0 < δ) {r : ℝ} (hr : 0 ≤ r) {g : Euc d → ℝ} {L M : ℝ}
    (hL : 0 ≤ L) (hgL : ∀ a b, |g a - g b| ≤ L * dist a b) (hgM : ∀ a, |g a| ≤ M) (lam : ℝ≥0) {c : V → ℝ≥0}
    (hc : ∀ x, (c x : ℝ) = lam * G.pi x / w x) {u : V → ℝ} (hu : IsKilledMinimizer G c A (fun x => g (pos x)) u) :
    |u v - ∫ γ, g (walkVal pos A δ γ).1 * Real.exp (-lam * (walkVal pos A δ γ).2) ∂𝓧.law v| ≤
      2 * L * r + M * lam * δ + 2 * M * (𝓧.P v {ζ | WindowExceeds pos A δ r (𝓧.trajectory ζ)}).toReal := by
  classical
  have hM : 0 ≤ M := (abs_nonneg _).trans (hgM 0)
  have hgLip : LipschitzWith L.toNNReal g := LipschitzWith.of_dist_le_mul fun a b => by
    rw [Real.dist_eq, Real.coe_toNNReal _ hL]
    exact hgL a b
  have hgc : Continuous g := hgLip.continuous
  set Φ : Trajectory V → ℝ := fun γ => g (walkVal pos A δ γ).1 * Real.exp (-lam * (walkVal pos A δ γ).2) with hΦ
  have hΦm : Measurable Φ := by
    have : Continuous fun q : Euc d × ℝ≥0 => g q.1 * Real.exp (-lam * q.2) := by fun_prop
    exact this.measurable.comp (measurable_walkVal pos A δ)
  have hΦb : ∀ γ, |Φ γ| ≤ M := fun γ => by
    simp only [hΦ]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (-lam * ((walkVal pos A δ γ).2 : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [lam.coe_nonneg, (walkVal pos A δ γ).2.coe_nonneg])
    calc |g (walkVal pos A δ γ).1| * Real.exp (-lam * ((walkVal pos A δ γ).2 : ℝ)) ≤ M * 1 :=
          mul_le_mul (hgM _) h1 (Real.exp_pos _).le hM
      _ = M := mul_one M
  have hlawint : ∫ γ, Φ γ ∂𝓧.law v = ∫ ζ, Φ (𝓧.trajectory ζ) ∂𝓧.P v := by
    rw [ProcessFamily.law, integral_map 𝓧.measurable_trajectory.aemeasurable hΦm.aestronglyMeasurable]
  rw [hlawint]
  -- a finite exhaustion of `A`
  have : Nonempty V := ⟨v⟩
  obtain ⟨F₀, hF₀mono, hF₀B, hF₀cov⟩ := exists_finset_exhaustion A
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨m₀, hm₀⟩ := hF₀cov a₀ ha₀
  let F : ℕ → Finset V := fun m => F₀ (m + m₀)
  have hFmono : Monotone F := fun a b hab => hF₀mono (by omega)
  have hFA : ∀ m, (↑(F m) : Set V) ⊆ A := fun m => hF₀B _
  have hFne : ∀ m, (F m).Nonempty := fun m => ⟨a₀, hF₀mono (by omega) hm₀⟩
  have hFcov : ∀ x ∈ A, ∃ m, x ∈ F m := fun x hx => by
    obtain ⟨m, hm⟩ := hF₀cov x hx
    exact ⟨m, hF₀mono (by omega) hm⟩
  -- the minimisers of the finite problems and their convergence (Paper Prop 2.5)
  have hcsum : Summable fun x => (c x : ℝ) := by
    refine (hsum.mul_left (lam : ℝ)).congr fun x => ?_
    rw [hc x, mul_div_assoc]
  choose f hf using fun m => exists_isKilledMinimizer_of_finite_boundary hG (B := (↑(F m) : Set V))
    (by exact_mod_cast hFne m) (F m).finite_toSet c (fun x => g (pos x))
  have hlim : Tendsto (fun m => f m v) atTop (𝓝 (u v)) := by
    refine hu.tendsto_of_exhaustion hG ⟨a₀, ha₀⟩ (W := univ) (subset_univ _) (M := M) (fun x _ => hgM _) ?_
      (A := fun m => (↑(F m) : Set V)) (Wn := fun _ => univ) hFA (fun m => by exact_mod_cast hFne m) ?_
      (fun _ => subset_univ _) (fun x _ => Eventually.of_forall fun _ => mem_univ x) (U := f)
      (fun m => by rw [indicator_univ]; exact hf m) v
    · have hsumM : Summable fun x => (c x : ℝ) * M ^ 2 := hcsum.mul_right _
      refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun x => ?_)
        ((ENNReal.ofReal_tsum_of_nonneg (fun x => by positivity) hsumM) ▸ ENNReal.ofReal_lt_top)
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (c x).coe_nonneg)
        have := hgM (pos x)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) this 2
      · rw [indicator_of_notMem hx]
        exact zero_le
    · intro x hx
      obtain ⟨m, hm⟩ := hFcov x hx
      filter_upwards [eventually_ge_atTop m] with m' hm'
      exact Finset.mem_coe.2 (hFmono hm' hm)
  -- `f_m(v) = E_v[g(X_{T_m}) e^{-λ T_m}]` (Paper Lemma 2.18)
  have hfv : ∀ m, f m v = ∫ ζ, hitFunctional (↑(F m) : Set V) (fun x => g (pos x)) lam (𝓧.trajectory ζ) ∂𝓧.P v :=
    fun m => eq_integral_hitFunctional hG hw hsum h lam.coe_nonneg hc (hFne m) (hf m) v
  -- the window event and its measurable hull
  set Win : Set 𝓧.Ω := {ζ | WindowExceeds pos A δ r (𝓧.trajectory ζ)} with hWin
  set E : Set 𝓧.Ω := toMeasurable (𝓧.P v) Win with hE
  have hEm : MeasurableSet E := measurableSet_toMeasurable _ _
  have hWinE : Win ⊆ E := subset_toMeasurable _ _
  have hPE : 𝓧.P v E = 𝓧.P v Win := measure_toMeasurable _
  set c₀ : ℝ := 2 * L * r + M * lam * δ with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  -- the functions
  set Fm : ℕ → 𝓧.Ω → ℝ := fun m ζ => hitFunctional (↑(F m) : Set V) (fun x => g (pos x)) lam (𝓧.trajectory ζ)
    with hFm
  have hFmb : ∀ m ζ, |Fm m ζ| ≤ M := fun m ζ => abs_hitFunctional_le hM (fun x => hgM _) lam _
  have hFmm : ∀ m, AEStronglyMeasurable (Fm m) (𝓧.P v) := fun m => by
    let _ : MeasurableSpace V := ⊤
    have _ : MeasurableSingletonClass V := ⟨fun _ => trivial⟩
    exact aestronglyMeasurable_hitFunctional h v (hFne m) _ lam
  have hΦt : Measurable fun ζ => Φ (𝓧.trajectory ζ) := hΦm.comp 𝓧.measurable_trajectory
  set bnd : 𝓧.Ω → ℝ := fun ζ => c₀ + 2 * M * E.indicator 1 ζ with hbnd
  have hbndm : Measurable bnd := measurable_const.add (measurable_const.mul (measurable_one.indicator hEm))
  set ex : ℕ → 𝓧.Ω → ℝ := fun m ζ => max 0 (|Fm m ζ - Φ (𝓧.trajectory ζ)| - bnd ζ) with hex
  have hexm : ∀ m, AEStronglyMeasurable (ex m) (𝓧.P v) := fun m => by
    have hcont : Continuous fun p : ℝ × ℝ => max 0 (|p.1| - p.2) := by fun_prop
    exact hcont.comp_aestronglyMeasurable (((hFmm m).sub hΦt.aestronglyMeasurable).prodMk hbndm.aestronglyMeasurable)
  have hex0 : ∀ m ζ, 0 ≤ ex m ζ := fun m ζ => le_max_left _ _
  have hexb : ∀ m ζ, ex m ζ ≤ 2 * M := fun m ζ => by
    have h1 : |Fm m ζ - Φ (𝓧.trajectory ζ)| ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith [hFmb m ζ, hΦb (𝓧.trajectory ζ)])
    have h2 : 0 ≤ bnd ζ := by
      have : 0 ≤ E.indicator (1 : 𝓧.Ω → ℝ) ζ := indicator_nonneg (fun _ _ => zero_le_one) ζ
      simp only [hbnd]
      positivity
    exact max_le (by positivity) (by linarith)
  -- the excess tends to `0` almost surely
  have hgood : ∀ᵐ ζ ∂𝓧.P v, Tendsto (fun m => ex m ζ) atTop (𝓝 0) := by
    have hrc := (h v).2.2.1
    filter_upwards [hrc, ae_hitT_ne_top h ⟨a₀, ha₀⟩ v, ae_hitT_pos h hv, ae_hitT_ne_grid h hv δ,
      ae_all_iff.2 fun m => ae_hitT_attained h v (hFne m), ae_grid_vertex h v δ,
      ae_samplingTime_eq_detTime h ⟨a₀, ha₀⟩ hδ hv] with ζ hζrc hζT hζpos hζgrid hζatt hζvert hζdet
    obtain ⟨T₀, hT₀⟩ := WithTop.ne_top_iff_exists.1 hζT
    have hT : hitT A (𝓧.trajectory ζ) = T₀ := hT₀.symm
    have hT0 : 0 < T₀ := by
      rw [hT] at hζpos
      exact_mod_cast hζpos
    have hgrid' : ∀ k : ℕ, T₀ ≠ (k : ℝ≥0) * δ := fun k hk => hζgrid k (by rw [hT, hk])
    obtain ⟨hSδ, hTS, hδS⟩ := gridCeil_bounds hδ hT0 hgrid'
    have hdet : detTime A δ (𝓧.trajectory ζ) = gridCeil δ T₀ := by
      have h1 := hζdet
      rw [samplingTime, hT, WithTop.map_coe] at h1
      exact (WithTop.coe_injective h1).symm
    obtain ⟨k₀, hk₀, -⟩ := exists_gridCeil_eq hδ hT0
    obtain ⟨x, hx⟩ := hζvert (k₀ + 1)
    obtain ⟨y₀, hy₀⟩ := hζvert k₀
    have hxS : 𝓧.trajectory ζ (gridCeil δ T₀) = some x := by rw [hk₀]; exact hx
    have hy₀S : 𝓧.trajectory ζ (gridCeil δ T₀ - δ) = some y₀ := by
      have : gridCeil δ T₀ - δ = (k₀ : ℝ≥0) * δ := by
        rw [hk₀]
        push_cast
        rw [add_mul, one_mul, add_tsub_cancel_right]
      rw [this]
      exact hy₀
    -- eventually `T_m < S`
    have hlap := tendsto_laplaceTop_hitT hFmono hFA hFcov 1 (𝓧.trajectory ζ)
    rw [hT, laplaceTop_coe] at hlap
    have hlt : Real.exp (-1 * (gridCeil δ T₀ : ℝ)) < Real.exp (-1 * (T₀ : ℝ)) := by
      rw [Real.exp_lt_exp]
      have : (T₀ : ℝ) < gridCeil δ T₀ := by exact_mod_cast hTS
      linarith
    have hev := hlap.eventually (lt_mem_nhds hlt)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with m hm
    obtain ⟨tF, htF, y, hyF, hy⟩ := hζatt m
    have htFS : tF < gridCeil δ T₀ := by
      rw [htF, laplaceTop_coe, Real.exp_lt_exp] at hm
      have : (tF : ℝ) < gridCeil δ T₀ := by linarith
      exact_mod_cast this
    have hle : |Fm m ζ - Φ (𝓧.trajectory ζ)| ≤ bnd ζ := by
      by_cases hwin : ζ ∈ Win
      · have hind : E.indicator (1 : 𝓧.Ω → ℝ) ζ = 1 := indicator_of_mem (hWinE hwin) _
        simp only [hbnd, hind, mul_one]
        have h1 : |Fm m ζ - Φ (𝓧.trajectory ζ)| ≤ 2 * M :=
          (abs_sub _ _).trans (by linarith [hFmb m ζ, hΦb (𝓧.trajectory ζ)])
        linarith
      · have hpath := abs_hitFunctional_sub_walkVal_le pos (hFA m) hδ hT hT0 hgrid' htF hy htFS hdet hxS hy₀S hwin hL
          hgL hgM lam
        have h2 : 0 ≤ 2 * M * E.indicator (1 : 𝓧.Ω → ℝ) ζ :=
          mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => zero_le_one) ζ)
        simp only [hbnd, hFm]
        exact hpath.trans (by linarith)
    simp only [hex]
    rw [max_eq_left (by linarith)]
  -- dominated convergence of the excess
  have hexcess : Tendsto (fun m => ∫ ζ, ex m ζ ∂𝓧.P v) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (fun _ => 2 * M) (F := ex) (f := fun _ => 0) hexm
      (integrable_const _) (fun m => Eventually.of_forall fun ζ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hex0 m ζ)]
        exact hexb m ζ) hgood
    simpa using this
  -- the bound for each `m`
  have hFint : ∀ m, Integrable (Fm m) (𝓧.P v) := fun m =>
    Integrable.of_bound (hFmm m) M (Eventually.of_forall fun ζ => by rw [Real.norm_eq_abs]; exact hFmb m ζ)
  have hΦint : Integrable (fun ζ => Φ (𝓧.trajectory ζ)) (𝓧.P v) :=
    Integrable.of_bound hΦt.aestronglyMeasurable M (Eventually.of_forall fun ζ => by
      rw [Real.norm_eq_abs]
      exact hΦb _)
  have hexint : ∀ m, Integrable (ex m) (𝓧.P v) := fun m =>
    Integrable.of_bound (hexm m) (2 * M) (Eventually.of_forall fun ζ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hex0 m ζ)]
      exact hexb m ζ)
  have hbndint : Integrable bnd (𝓧.P v) :=
    (integrable_const c₀).add ((integrable_const (1 : ℝ)).indicator hEm |>.const_mul (2 * M))
  have hbndI : ∫ ζ, bnd ζ ∂𝓧.P v = c₀ + 2 * M * (𝓧.P v Win).toReal := by
    have h1 : ∫ ζ, bnd ζ ∂𝓧.P v = ∫ ζ, c₀ ∂𝓧.P v + ∫ ζ, 2 * M * E.indicator 1 ζ ∂𝓧.P v :=
      integral_add (integrable_const c₀) (((integrable_const (1 : ℝ)).indicator hEm).const_mul (2 * M))
    rw [h1, integral_const, probReal_univ, one_smul, integral_const_mul, integral_indicator_one hEm, measureReal_def,
      hPE]
  have hbound : ∀ m, |f m v - ∫ ζ, Φ (𝓧.trajectory ζ) ∂𝓧.P v| ≤
      c₀ + 2 * M * (𝓧.P v Win).toReal + ∫ ζ, ex m ζ ∂𝓧.P v := by
    intro m
    rw [hfv m, ← integral_sub (hFint m) hΦint]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ ζ, |Fm m ζ - Φ (𝓧.trajectory ζ)| ∂𝓧.P v ≤ ∫ ζ, (bnd ζ + ex m ζ) ∂𝓧.P v := by
          refine integral_mono ((hFint m).sub hΦint).abs (hbndint.add (hexint m)) fun ζ => ?_
          have : |Fm m ζ - Φ (𝓧.trajectory ζ)| - bnd ζ ≤ ex m ζ := le_max_right _ _
          linarith
      _ = c₀ + 2 * M * (𝓧.P v Win).toReal + ∫ ζ, ex m ζ ∂𝓧.P v := by
          rw [integral_add hbndint (hexint m), hbndI]
  have hlimL : Tendsto (fun m => |f m v - ∫ ζ, Φ (𝓧.trajectory ζ) ∂𝓧.P v|) atTop
      (𝓝 |u v - ∫ ζ, Φ (𝓧.trajectory ζ) ∂𝓧.P v|) := (hlim.sub_const _).abs
  have hlimR : Tendsto (fun m => c₀ + 2 * M * (𝓧.P v Win).toReal + ∫ ζ, ex m ζ ∂𝓧.P v) atTop
      (𝓝 (c₀ + 2 * M * (𝓧.P v Win).toReal)) := by
    simpa using hexcess.const_add (c₀ + 2 * M * (𝓧.P v Win).toReal)
  exact le_of_tendsto_of_tendsto' hlimL hlimR hbound

end Walk

end ParameterizedWalk
