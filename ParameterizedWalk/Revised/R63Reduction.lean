import ParameterizedWalk.Joint.WalkExitBall
import ParameterizedWalk.Joint.WindowSequence
import ParameterizedWalk.Discrete.WellPosedness
import ParameterizedWalk.Revised.S2Setting

/-!
# Remark 6.3, claim (i): reduction to a statement on energy minimisers (packet PW2-R63)

Revised paper of 7 Dec 2026, Remark 6.3 (PDF p. 39): "it is possible that `X^n_{T^n} = ∞` with positive probability", for
`T^n = inf{t ≥ 0 : X^n_t ∈ ∂V_n[B_1(0)]}` (ruling W36: a mathematical claim, hence a target; ruling W41: one bounded attempt
by the deterministic route).

This file reduces the probabilistic claim to a deterministic statement on the Dirichlet energy minimisers of
property (vi) of [GS25, Theorem 1.6] (Paper Lemma 2.20). For a reflected walk `𝓧` on a connected countable conductance
graph `G`, a set `B` of vertices (finite or not) and a start `v`:

* `HitsAtInfinity B γ`: the event `{T < ∞, X_T = ∞}` for the hitting time `T` of `B` (the printed `X^n_{T^n} = ∞`);
* `InftyMeasureGE G B v δ` (the deterministic criterion, "the harmonic measure of `∞` seen from `v` is at least `δ`"): for
  every finite `F ⊆ B` there is a non-empty finite `G' ⊆ B` disjoint from `F` such that the minimiser `u` of
  `E₀(f) = ∑_e a(e) ∇f(e)²` subject to `f = 1` on `G'` and `f = 0` on `F` has `u(v) ≥ δ`;
* `eq_none_or_mem_of_hitT_eq`: a right-continuous path is, at the finite hitting time of `B`, at `∞` or at a vertex of `B`;
* `measure_hitT_mem_le`: `P_v[T < ∞, X_T ∈ F] ≤ 1 - δ` for every lower bound `δ` of `u(v)` (on `{X_T ∈ F}` the hitting
  times of `B` and of `F ∪ G'` agree, and property (vi) gives `P_v[X_{τ_{F ∪ G'}} ∈ G'] = u(v)`);
* `ofReal_le_measure_hitsAtInfinity`: **the reduction**: the criterion with `δ ≤ 1` gives
  `P_v[T < ∞, X_T = ∞] ≥ δ` (outer measure; `B` is exhausted by finite sets and `T < ∞` a.s.);
* `measure_hitsAtInfinity_pos`: the criterion with `δ > 0` gives `P_v[T < ∞, X_T = ∞] > 0`;
* the converse: `exists_visit_before_of_hitsAtInfinity` (on `{X_T = ∞}` the path visits `B \ F` before the finite
  `F ⊆ B`, by right continuity at `∞`), `measure_visit_before_le` (visiting `G'` before `F` has probability at most the
  minimiser's value), `exists_inftyMeasureGE_of_measure_pos` (**the criterion is necessary**);
* `measure_pos_of_inftyMeasureGE`, `measure_pos_iff_exists_inftyMeasureGE`: for the walk of §6 on the reference graph
  `(V̄_n[U], Ē_n[U])` and `B = ∂V_n[Bs]`, `P_v[T^n < ∞, X^n_{T^n} = ∞] > 0` iff the criterion holds with some `δ > 0`.

So the remaining part of claim (i) is exactly a statement on minimisers of `E₀` on one reference graph
(`Paper.remark_6_3_claim_i_deterministic`); no example graph is constructed here (report PW2-R63).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace ParameterizedWalk.Revised.R63

open ReflectedWalk ReflectedWalk.Theorem16 ParameterizedWalk ParameterizedWalk.Revised.S2

universe u

section Pathwise

variable {V : Type u}

/-- The event `{T < ∞, X_T = ∞}`, `T` the hitting time of `B` by the trajectory `γ` (the printed `X_T = ∞`). -/
def HitsAtInfinity (B : Set V) (γ : Trajectory V) : Prop :=
  ∃ T : ℝ≥0, hitT B γ = T ∧ γ T = none

/-- **The deterministic criterion** ("the harmonic measure of `∞` seen from `v` is at least `δ`"): for every finite
`F ⊆ B` there is a non-empty finite `G' ⊆ B`, disjoint from `F`, such that the minimiser `u` of
`E₀(f) = ∑_{e ∈ E} a(e) ∇f(e)²` subject to `f = 1` on `G'` and `f = 0` on `F` (Paper Lemma 2.20; `IsMinimizerOn` as in
Prop 2.1) has `u(v) ≥ δ`. -/
def InftyMeasureGE (G : ConductanceGraph V) (B : Set V) (v : V) (δ : ℝ) : Prop :=
  ∀ F : Finset V, (↑F : Set V) ⊆ B → ∃ G' : Finset V, G'.Nonempty ∧ (↑G' : Set V) ⊆ B ∧ Disjoint F G' ∧
    ∀ u : V → ℝ, IsMinimizerOn (edgeEnergy G) ((↑F : Set V) ∪ ↑G') ((↑G' : Set V).indicator fun _ => 1) u → δ ≤ u v

/-- The criterion is monotone in `δ`. -/
lemma InftyMeasureGE.mono {G : ConductanceGraph V} {B : Set V} {v : V} {δ δ' : ℝ} (h : InftyMeasureGE G B v δ)
    (hδ : δ' ≤ δ) : InftyMeasureGE G B v δ' := by
  intro F hF
  obtain ⟨G', hne, hG'B, hdisj, hu⟩ := h F hF
  exact ⟨G', hne, hG'B, hdisj, fun u hmin => hδ.trans (hu u hmin)⟩

/-- The criterion forces `B ≠ ∅` (take `F = ∅`). -/
lemma InftyMeasureGE.nonempty {G : ConductanceGraph V} {B : Set V} {v : V} {δ : ℝ} (h : InftyMeasureGE G B v δ) :
    B.Nonempty := by
  obtain ⟨G', ⟨x, hx⟩, hG'B, -, -⟩ := h ∅ (by simp)
  exact ⟨x, hG'B (Finset.mem_coe.2 hx)⟩

/-- **At its finite hitting time, a right-continuous path is at `∞` or at a vertex of `B`**: if it were at a vertex
`y ∉ B`, it would stay at `y` on `[T, T + ε)`, while it visits `B` at some time of `[T, T + ε)`. -/
lemma eq_none_or_mem_of_hitT_eq {B : Set V} {γ : Trajectory V} {T : ℝ≥0} (hT : hitT B γ = T)
    (hrc : ∀ t : ℝ≥0, (∃ x : V, γ t = some x) → ∃ ε : ℝ≥0, 0 < ε ∧ ∀ s ∈ Ico t (t + ε), γ s = γ t) :
    γ T = none ∨ ∃ b ∈ B, γ T = some b := by
  rcases hγ : γ T with _ | y
  · exact Or.inl rfl
  · right
    obtain ⟨ε, hε, hconst⟩ := hrc T ⟨y, hγ⟩
    have hlt : hitT B γ < ((T + ε : ℝ≥0) : WithTop ℝ≥0) := by
      rw [hT]
      exact WithTop.coe_lt_coe.2 (lt_add_of_pos_right _ hε)
    obtain ⟨s, hs, b, hb, hsb⟩ := exists_lt_of_hitT_lt hlt
    have hTs : T ≤ s := by
      have := hitT_le_of_mem hb hsb
      rw [hT] at this
      exact WithTop.coe_le_coe.1 this
    have hsT := hconst s ⟨hTs, hs⟩
    rw [hsb, hγ] at hsT
    exact ⟨y, (Option.some.inj hsT) ▸ hb, rfl⟩

/-- If the hitting time `T` of `B` is attained at a vertex of `A ⊆ B`, then `T` is also the hitting time of `A`. -/
lemma hitT_eq_of_subset {A B : Set V} (hAB : A ⊆ B) {γ : Trajectory V} {T : ℝ≥0} (hT : hitT B γ = T) {b : V}
    (hbA : b ∈ A) (hb : γ T = some b) : hitT A γ = T := by
  refine le_antisymm (hitT_le_of_mem hbA hb) ?_
  rw [← hT]
  exact le_hitT_of_forall fun s y hy hsy => hitT_le_of_mem (hAB hy) hsy

end Pathwise

section Walk

variable {V : Type u} [Countable V] {G : ConductanceGraph V} {w : V → ℝ} {hmin : G.EnergyMinimizer}
  {𝓧 : ProcessFamily V}

omit [Countable V] in
/-- **The key estimate**: let `F ⊆ B` be finite and `G' ⊆ B` non-empty, finite and disjoint from `F`, and let `δ` be a lower
bound at `v` for the minimiser of `E₀` with `f = 1` on `G'` and `f = 0` on `F`. Then `P_v[T < ∞, X_T ∈ F] ≤ 1 - δ` for the
hitting time `T` of `B`. On `{X_T ∈ F}` the hitting time of `A = F ∪ G'` is `T` and `X_{τ_A} ∈ F`, while property (vi) gives
`P_v[X_{τ_A} ∈ G'] = h_{1_{G'}}(v) ≥ δ`. -/
theorem measure_hitT_mem_le (hG : G.toSimpleGraph.Connected) (h : IsReflectedWalk G w hmin 𝓧) {B : Set V}
    {F G' : Finset V} (hFB : (↑F : Set V) ⊆ B) (hG'B : (↑G' : Set V) ⊆ B) (hG' : G'.Nonempty)
    (hdisj : Disjoint F G') {v : V} {δ : ℝ}
    (hδ : ∀ u : V → ℝ, IsMinimizerOn (edgeEnergy G) ((↑F : Set V) ∪ ↑G') ((↑G' : Set V).indicator fun _ => 1) u →
      δ ≤ u v) :
    𝓧.P v {ω | ∃ T : ℝ≥0, hitT B (𝓧.trajectory ω) = T ∧ ∃ b ∈ F, 𝓧.trajectory ω T = some b} ≤
      ENNReal.ofReal (1 - δ) := by
  classical
  have hAne : (F ∪ G').Nonempty := hG'.mono Finset.subset_union_right
  set φ : V → ℝ := (↑G' : Set V).indicator fun _ => 1 with hφ
  obtain ⟨-, -, -, -, -, -, -, hh⟩ := h v
  obtain ⟨hint, heq⟩ := (hh (F ∪ G') hAne).2 φ
  set f : 𝓧.Ω → ℝ := fun ω => (stoppedValue 𝓧.X (hittingTime 𝓧.X (F ∪ G')) ω).elim 0 φ with hf
  -- `f` takes values in `[0, 1]`
  have hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1 := fun x => by
    by_cases hx : x ∈ (↑G' : Set V)
    · simp [hφ, indicator_of_mem hx]
    · simp [hφ, indicator_of_notMem hx]
  have hf01 : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1 := fun ω => by
    rcases hω : stoppedValue 𝓧.X (hittingTime 𝓧.X (F ∪ G')) ω with _ | x
    · simp [hf, hω]
    · simpa [hf, hω] using hφ01 x
  -- `δ ≤ E_v[f]`
  have hδf : δ ≤ ∫ ω, f ω ∂𝓧.P v := by
    have hkm := isKilledMinimizer_energyMin hG hAne φ
    rw [Finset.coe_union] at hkm
    have hu := hδ _ (isMinimizerOn_edgeEnergy_iff.2 hkm)
    have hmin_eq : hmin.toFun (F ∪ G') φ = G.energyMin hG (F ∪ G') φ :=
      energyMinimizer_toFun_eq hG hmin hAne φ
    have heq' : hmin.toFun (F ∪ G') φ v = ∫ ω, f ω ∂𝓧.P v := heq
    rw [hmin_eq] at heq'
    rw [← heq']
    exact hu
  -- the event lies in `{f = 0}`
  have hsub : {ω | ∃ T : ℝ≥0, hitT B (𝓧.trajectory ω) = T ∧ ∃ b ∈ F, 𝓧.trajectory ω T = some b} ⊆
      {ω | 1 ≤ ENNReal.ofReal (1 - f ω)} := by
    rintro ω ⟨T, hT, b, hbF, hb⟩
    have hAB : (↑(F ∪ G') : Set V) ⊆ B := by
      rw [Finset.coe_union]
      exact union_subset hFB hG'B
    have hbA : b ∈ (↑(F ∪ G') : Set V) := Finset.mem_coe.2 (Finset.mem_union_left _ hbF)
    have hτ : hittingTime 𝓧.X (F ∪ G') ω = T := by
      rw [hittingTime_eq_hitT]
      exact hitT_eq_of_subset hAB hT hbA hb
    have hval : stoppedValue 𝓧.X (hittingTime 𝓧.X (F ∪ G')) ω = some b := by
      rw [stoppedValue, hτ]
      exact hb
    have hbG' : b ∉ (↑G' : Set V) := fun hbG => Finset.disjoint_left.1 hdisj hbF (Finset.mem_coe.1 hbG)
    have hf0 : f ω = 0 := by
      simp only [hf, hval, Option.elim_some, hφ, indicator_of_notMem hbG']
    simp [hf0]
  -- Markov's inequality and `E_v[1 - f] = 1 - E_v[f]`
  have hmeas : AEMeasurable (fun ω => ENNReal.ofReal (1 - f ω)) (𝓧.P v) :=
    ENNReal.measurable_ofReal.comp_aemeasurable ((aemeasurable_const).sub hint.aemeasurable)
  have hint1 : Integrable (fun ω => 1 - f ω) (𝓧.P v) := (integrable_const 1).sub hint
  have hlin : ∫⁻ ω, ENNReal.ofReal (1 - f ω) ∂𝓧.P v = ENNReal.ofReal (1 - ∫ ω, f ω ∂𝓧.P v) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint1
      (Eventually.of_forall fun ω => sub_nonneg.2 (hf01 ω).2), integral_sub (integrable_const 1) hint]
    simp
  calc 𝓧.P v {ω | ∃ T : ℝ≥0, hitT B (𝓧.trajectory ω) = T ∧ ∃ b ∈ F, 𝓧.trajectory ω T = some b}
      ≤ 𝓧.P v {ω | 1 ≤ ENNReal.ofReal (1 - f ω)} := measure_mono hsub
    _ = 1 * 𝓧.P v {ω | 1 ≤ ENNReal.ofReal (1 - f ω)} := (one_mul _).symm
    _ ≤ ∫⁻ ω, ENNReal.ofReal (1 - f ω) ∂𝓧.P v := mul_meas_ge_le_lintegral₀ hmeas 1
    _ = ENNReal.ofReal (1 - ∫ ω, f ω ∂𝓧.P v) := hlin
    _ ≤ ENNReal.ofReal (1 - δ) := ENNReal.ofReal_le_ofReal (by linarith)

/-- **The reduction** (claim (i) of Remark 6.3 from the deterministic criterion): if `InftyMeasureGE G B v δ` with
`δ ≤ 1`, then `P_v[T < ∞, X_T = ∞] ≥ δ` (outer measure) for the hitting time `T` of `B`. Proof: a.s. `T < ∞` and `X_T`
is `∞` or a vertex of `B` (`eq_none_or_mem_of_hitT_eq`); along a finite exhaustion `F_m ↑ B`,
`P_v[X_T ∈ B] = sup_m P_v[X_T ∈ F_m] ≤ 1 - δ` (`measure_hitT_mem_le`, continuity from below of the outer measure). -/
theorem ofReal_le_measure_hitsAtInfinity (hG : G.toSimpleGraph.Connected) (h : IsReflectedWalk G w hmin 𝓧)
    {B : Set V} {v : V} {δ : ℝ} (hδ1 : δ ≤ 1) (hcrit : InftyMeasureGE G B v δ) :
    ENNReal.ofReal δ ≤ 𝓧.P v {ω | HitsAtInfinity B (𝓧.trajectory ω)} := by
  classical
  have hBne : B.Nonempty := hcrit.nonempty
  have : Nonempty V := ⟨v⟩
  obtain ⟨F, hFmono, hFB, hFcov⟩ := exists_finset_exhaustion B
  set E : Finset V → Set 𝓧.Ω := fun F' =>
    {ω | ∃ T : ℝ≥0, hitT B (𝓧.trajectory ω) = T ∧ ∃ b ∈ F', 𝓧.trajectory ω T = some b} with hE
  set EB : Set 𝓧.Ω := {ω | ∃ T : ℝ≥0, hitT B (𝓧.trajectory ω) = T ∧ ∃ b ∈ B, 𝓧.trajectory ω T = some b} with hEB
  set EI : Set 𝓧.Ω := {ω | HitsAtInfinity B (𝓧.trajectory ω)} with hEI
  -- the bound for every `F_m`
  have hbound : ∀ m, 𝓧.P v (E (F m)) ≤ ENNReal.ofReal (1 - δ) := by
    intro m
    obtain ⟨G', hG'ne, hG'B, hdisj, hδ⟩ := hcrit (F m) (hFB m)
    exact measure_hitT_mem_le hG h (hFB m) hG'B hG'ne hdisj hδ
  -- continuity from below
  have hEmono : Monotone fun m => E (F m) := by
    intro m n hmn ω hω
    obtain ⟨T, hT, b, hb, hbT⟩ := hω
    exact ⟨T, hT, b, hFmono hmn hb, hbT⟩
  have hEBle : 𝓧.P v EB ≤ ENNReal.ofReal (1 - δ) := by
    have hsub : EB ⊆ ⋃ m, E (F m) := by
      rintro ω ⟨T, hT, b, hbB, hbT⟩
      obtain ⟨m, hm⟩ := hFcov b hbB
      exact mem_iUnion.2 ⟨m, T, hT, b, hm, hbT⟩
    calc 𝓧.P v EB ≤ 𝓧.P v (⋃ m, E (F m)) := measure_mono hsub
      _ = ⨆ m, 𝓧.P v (E (F m)) := hEmono.measure_iUnion
      _ ≤ ENNReal.ofReal (1 - δ) := iSup_le hbound
  -- a.s. `X_T = ∞` or `X_T ∈ B`
  have hae : ∀ᵐ ω ∂𝓧.P v, ω ∈ EI ∪ EB := by
    obtain ⟨-, -, hrc, -⟩ := h v
    filter_upwards [hrc, ae_hitT_ne_top h hBne v] with ω hω hne
    obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.mp hne
    rcases eq_none_or_mem_of_hitT_eq hT.symm hω with h1 | h1
    · exact Or.inl ⟨T, hT.symm, h1⟩
    · exact Or.inr ⟨T, hT.symm, h1⟩
  have hone : (1 : ℝ≥0∞) ≤ 𝓧.P v EI + ENNReal.ofReal (1 - δ) := by
    have hnull : 𝓧.P v (EI ∪ EB)ᶜ = 0 := ae_iff.1 hae
    calc (1 : ℝ≥0∞) = 𝓧.P v univ := measure_univ.symm
      _ ≤ 𝓧.P v ((EI ∪ EB) ∪ (EI ∪ EB)ᶜ) := measure_mono (by rw [union_compl_self])
      _ ≤ 𝓧.P v (EI ∪ EB) + 𝓧.P v (EI ∪ EB)ᶜ := measure_union_le _ _
      _ = 𝓧.P v (EI ∪ EB) := by rw [hnull, add_zero]
      _ ≤ 𝓧.P v EI + 𝓧.P v EB := measure_union_le _ _
      _ ≤ 𝓧.P v EI + ENNReal.ofReal (1 - δ) := by gcongr
  have hδeq : ENNReal.ofReal δ = 1 - ENNReal.ofReal (1 - δ) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by linarith : (0 : ℝ) ≤ 1 - δ)]
    congr 1
    ring
  rw [hδeq]
  exact tsub_le_iff_right.2 hone

/-- **Positivity**: the criterion with some `δ > 0` gives `P_v[T < ∞, X_T = ∞] > 0`. -/
theorem measure_hitsAtInfinity_pos (hG : G.toSimpleGraph.Connected) (h : IsReflectedWalk G w hmin 𝓧)
    {B : Set V} {v : V} {δ : ℝ} (hδ : 0 < δ) (hcrit : InftyMeasureGE G B v δ) :
    0 < 𝓧.P v {ω | HitsAtInfinity B (𝓧.trajectory ω)} :=
  (ENNReal.ofReal_pos.2 (lt_min hδ one_pos)).trans_le
    (ofReal_le_measure_hitsAtInfinity hG h (min_le_right _ _) (hcrit.mono (min_le_left _ _)))

/-! ### The converse: the criterion is necessary -/

omit [Countable V] in
/-- A property of radii that is monotone (it passes to smaller radii) and holds for some positive radius at each point of
a finite set holds for one common positive radius. -/
lemma exists_pos_forall_mem_finset {F : Finset V} {P : V → ℝ≥0 → Prop}
    (hP : ∀ y ∈ F, ∃ ε : ℝ≥0, 0 < ε ∧ P y ε) (hmono : ∀ y ε ε', ε' ≤ ε → P y ε → P y ε') :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ y ∈ F, P y ε := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun y hy => absurd hy (Finset.notMem_empty y)⟩
  | insert a F _ ih =>
    obtain ⟨ε₁, hε₁, h₁⟩ := ih fun y hy => hP y (Finset.mem_insert_of_mem hy)
    obtain ⟨ε₂, hε₂, h₂⟩ := hP a (Finset.mem_insert_self a F)
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun y hy => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hmono _ _ _ (min_le_right _ _) h₂
    · exact hmono _ _ _ (min_le_left _ _) (h₁ y hy)

omit [Countable V] in
/-- **On `{T < ∞, X_T = ∞}` the path visits `B \ F` before `F`**, for a finite `F ⊆ B`: right after the `∞`-time `T` it
avoids the finitely many vertices of `F` for a while (right continuity at `∞`), and it visits `B` at times arbitrarily
close to `T` from above. -/
lemma exists_visit_before_of_hitsAtInfinity {B : Set V} {F : Finset V} {γ : Trajectory V} (hγ : HitsAtInfinity B γ)
    (hFB : (↑F : Set V) ⊆ B)
    (hrc : ∀ t : ℝ≥0, γ t = none → ∀ y : V, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ s ∈ Ioo t (t + ε), γ s ≠ some y) :
    ∃ t : ℝ≥0, (∃ b ∈ B, b ∉ F ∧ γ t = some b) ∧ ∀ s ≤ t, ∀ y ∈ F, γ s ≠ some y := by
  obtain ⟨T, hT, hTn⟩ := hγ
  obtain ⟨ε, hε, hεF⟩ := exists_pos_forall_mem_finset (F := F)
    (P := fun y ε => ∀ s ∈ Ioo T (T + ε), γ s ≠ some y) (fun y _ => hrc T hTn y)
    (fun y ε ε' hle hP s hs => hP s ⟨hs.1, hs.2.trans_le (by gcongr)⟩)
  have hlt : hitT B γ < ((T + ε : ℝ≥0) : WithTop ℝ≥0) := by
    rw [hT]
    exact WithTop.coe_lt_coe.2 (lt_add_of_pos_right _ hε)
  obtain ⟨s, hs, b, hb, hsb⟩ := exists_lt_of_hitT_lt hlt
  have hTs : T ≤ s := by
    have := hitT_le_of_mem hb hsb
    rw [hT] at this
    exact WithTop.coe_le_coe.1 this
  have hTs' : T < s := by
    refine lt_of_le_of_ne hTs fun hTeq => ?_
    rw [← hTeq, hTn] at hsb
    simp at hsb
  have hbF : b ∉ F := fun hbF => hεF b hbF s ⟨hTs', hs⟩ hsb
  refine ⟨s, ⟨b, hb, hbF, hsb⟩, fun s' hs' y hy hys' => ?_⟩
  rcases lt_trichotomy s' T with h1 | h1 | h1
  · have := hitT_le_of_mem (hFB (Finset.mem_coe.2 hy)) hys'
    rw [hT] at this
    exact absurd (WithTop.coe_le_coe.1 this) (not_le.2 h1)
  · rw [h1, hTn] at hys'
    simp at hys'
  · exact hεF y hy s' ⟨h1, hs'.trans_lt hs⟩ hys'

omit [Countable V] in
open Classical in
/-- **Visiting `G'` before `F`** (finite, disjoint, `G' ≠ ∅`) has probability at most `h(v)`, `h` the minimiser of `E₀`
with `f = 1` on `G'`, `f = 0` on `F`: on that event the hitting time of `F ∪ G'` is attained in `G'` (property (vi)). -/
theorem measure_visit_before_le (hG : G.toSimpleGraph.Connected) (h : IsReflectedWalk G w hmin 𝓧) {F G' : Finset V}
    (hG' : G'.Nonempty) (v : V) :
    𝓧.P v {ω | ∃ t : ℝ≥0, (∃ y ∈ G', 𝓧.trajectory ω t = some y) ∧ ∀ s ≤ t, ∀ y ∈ F, 𝓧.trajectory ω s ≠ some y} ≤
      ENNReal.ofReal (G.energyMin hG (F ∪ G') ((↑G' : Set V).indicator fun _ => 1) v) := by
  have hAne : (F ∪ G').Nonempty := hG'.mono Finset.subset_union_right
  set φ : V → ℝ := (↑G' : Set V).indicator fun _ => 1 with hφ
  obtain ⟨-, -, -, -, -, -, -, hh⟩ := h v
  obtain ⟨hint, heq⟩ := (hh (F ∪ G') hAne).2 φ
  set f : 𝓧.Ω → ℝ := fun ω => (stoppedValue 𝓧.X (hittingTime 𝓧.X (F ∪ G')) ω).elim 0 φ with hf
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => by
    rcases hω : stoppedValue 𝓧.X (hittingTime 𝓧.X (F ∪ G')) ω with _ | x
    · simp [hf, hω]
    · by_cases hx : x ∈ (↑G' : Set V)
      · simp [hf, hω, hφ, indicator_of_mem hx]
      · simp [hf, hω, hφ, indicator_of_notMem hx]
  set N : Set 𝓧.Ω := {ω | ¬ (hittingTime 𝓧.X (F ∪ G') ω ≠ ⊤ ∧
    stoppedValue 𝓧.X (hittingTime 𝓧.X (F ∪ G')) ω ∈ some '' (↑(F ∪ G') : Set V))} with hN
  have hN0 : 𝓧.P v N = 0 := ae_iff.1 (hh (F ∪ G') hAne).1
  have hsub : {ω | ∃ t : ℝ≥0, (∃ y ∈ G', 𝓧.trajectory ω t = some y) ∧
      ∀ s ≤ t, ∀ y ∈ F, 𝓧.trajectory ω s ≠ some y} ⊆ {ω | 1 ≤ ENNReal.ofReal (f ω)} ∪ N := by
    rintro ω ⟨t, ⟨y, hyG, hyt⟩, hbefore⟩
    by_cases hgood : hittingTime 𝓧.X (F ∪ G') ω ≠ ⊤ ∧
        stoppedValue 𝓧.X (hittingTime 𝓧.X (F ∪ G')) ω ∈ some '' (↑(F ∪ G') : Set V)
    · left
      obtain ⟨hne, a, haA, ha⟩ := hgood
      obtain ⟨τ, hτ⟩ := WithTop.ne_top_iff_exists.mp hne
      have hτt : τ ≤ t := by
        have hle : hittingTime 𝓧.X (F ∪ G') ω ≤ t :=
          hitT_le_of_mem (Finset.mem_coe.2 (Finset.mem_union_right _ hyG)) hyt
        rw [← hτ] at hle
        exact WithTop.coe_le_coe.1 hle
      have hval : 𝓧.trajectory ω τ = some a := by
        have hsv : stoppedValue 𝓧.X (hittingTime 𝓧.X (F ∪ G')) ω = 𝓧.X τ ω := by
          rw [stoppedValue, ← hτ]
          rfl
        exact hsv.symm.trans ha.symm
      have haF : a ∉ F := fun haF => hbefore τ hτt a haF hval
      have haG : a ∈ (↑G' : Set V) := by
        rcases Finset.mem_union.1 (Finset.mem_coe.1 haA) with h1 | h1
        · exact absurd h1 haF
        · exact Finset.mem_coe.2 h1
      have hf1 : f ω = 1 := by
        simp only [hf, ← ha, Option.elim_some, hφ, indicator_of_mem haG]
      simp [hf1]
    · right
      exact hgood
  have hmeas : AEMeasurable (fun ω => ENNReal.ofReal (f ω)) (𝓧.P v) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hint.aemeasurable
  calc 𝓧.P v {ω | ∃ t : ℝ≥0, (∃ y ∈ G', 𝓧.trajectory ω t = some y) ∧ ∀ s ≤ t, ∀ y ∈ F, 𝓧.trajectory ω s ≠ some y}
      ≤ 𝓧.P v ({ω | 1 ≤ ENNReal.ofReal (f ω)} ∪ N) := measure_mono hsub
    _ ≤ 𝓧.P v {ω | 1 ≤ ENNReal.ofReal (f ω)} + 𝓧.P v N := measure_union_le _ _
    _ = 1 * 𝓧.P v {ω | 1 ≤ ENNReal.ofReal (f ω)} := by rw [hN0, add_zero, one_mul]
    _ ≤ ∫⁻ ω, ENNReal.ofReal (f ω) ∂𝓧.P v := mul_meas_ge_le_lintegral₀ hmeas 1
    _ = ENNReal.ofReal (∫ ω, f ω ∂𝓧.P v) := (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf0)).symm
    _ = ENNReal.ofReal (G.energyMin hG (F ∪ G') φ v) := by
        rw [← energyMinimizer_toFun_eq hG hmin hAne φ]
        exact congrArg ENNReal.ofReal heq.symm

/-- **The criterion is necessary**: if `P_v[T < ∞, X_T = ∞] > 0`, then `InftyMeasureGE G B v δ` for some `δ > 0`
(`δ = P_v[T < ∞, X_T = ∞]/2`). For a finite `F ⊆ B`, along a finite exhaustion `G'_m ↑ B \ F`, the events
"`G'_m` is visited before `F`" increase to an event containing `{T < ∞, X_T = ∞}` up to a null set
(`exists_visit_before_of_hitsAtInfinity`), and each has probability at most the minimiser's value
(`measure_visit_before_le`). Together with `measure_hitsAtInfinity_pos`, claim (i) of Remark 6.3 for a given walk is
equivalent to the deterministic criterion. -/
theorem exists_inftyMeasureGE_of_measure_pos (hG : G.toSimpleGraph.Connected) (h : IsReflectedWalk G w hmin 𝓧)
    {B : Set V} {v : V} (hpos : 0 < 𝓧.P v {ω | HitsAtInfinity B (𝓧.trajectory ω)}) :
    ∃ δ : ℝ, 0 < δ ∧ InftyMeasureGE G B v δ := by
  classical
  set p : ℝ≥0∞ := 𝓧.P v {ω | HitsAtInfinity B (𝓧.trajectory ω)} with hp
  have hpne : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one
  have hhalf : p / 2 < p := ENNReal.half_lt_self hpos.ne' hpne
  have hhalf0 : p / 2 ≠ 0 := (ENNReal.half_pos hpos.ne').ne'
  have hhalftop : p / 2 ≠ ⊤ := ne_top_of_le_ne_top hpne ENNReal.half_le_self
  refine ⟨(p / 2).toReal, ENNReal.toReal_pos hhalf0 hhalftop, fun F hFB => ?_⟩
  have : Nonempty V := ⟨v⟩
  obtain ⟨Gs, hGsmono, hGsB, hGscov⟩ := exists_finset_exhaustion (B \ (↑F : Set V))
  set S : ℕ → Set 𝓧.Ω := fun m => {ω | ∃ t : ℝ≥0, (∃ y ∈ Gs m, 𝓧.trajectory ω t = some y) ∧
    ∀ s ≤ t, ∀ y ∈ F, 𝓧.trajectory ω s ≠ some y} with hS
  have hSmono : Monotone S := by
    intro m n hmn ω hω
    obtain ⟨t, ⟨y, hy, hyt⟩, hbefore⟩ := hω
    exact ⟨t, ⟨y, hGsmono hmn hy, hyt⟩, hbefore⟩
  -- the null set where right continuity at `∞` fails
  obtain ⟨-, -, -, hrcai, -⟩ := h v
  set N : Set 𝓧.Ω := {ω | ¬ ∀ t : ℝ≥0, 𝓧.X t ω = none → ∀ y : V, ∃ ε : ℝ≥0, 0 < ε ∧
    ∀ s ∈ Ioo t (t + ε), 𝓧.X s ω ≠ some y} with hN
  have hN0 : 𝓧.P v N = 0 := ae_iff.1 hrcai
  have hEsub : {ω | HitsAtInfinity B (𝓧.trajectory ω)} ⊆ (⋃ m, S m) ∪ N := by
    intro ω hω
    by_cases hgood : ∀ t : ℝ≥0, 𝓧.X t ω = none → ∀ y : V, ∃ ε : ℝ≥0, 0 < ε ∧
        ∀ s ∈ Ioo t (t + ε), 𝓧.X s ω ≠ some y
    · left
      obtain ⟨t, ⟨b, hbB, hbF, hbt⟩, hbefore⟩ := exists_visit_before_of_hitsAtInfinity hω hFB hgood
      obtain ⟨m, hm⟩ := hGscov b ⟨hbB, fun hbF' => hbF (Finset.mem_coe.1 hbF')⟩
      exact mem_iUnion.2 ⟨m, t, ⟨b, hm, hbt⟩, hbefore⟩
    · right
      exact hgood
  have hple : p ≤ ⨆ m, 𝓧.P v (S m) := by
    calc p ≤ 𝓧.P v ((⋃ m, S m) ∪ N) := measure_mono hEsub
      _ ≤ 𝓧.P v (⋃ m, S m) + 𝓧.P v N := measure_union_le _ _
      _ = ⨆ m, 𝓧.P v (S m) := by rw [hN0, add_zero, hSmono.measure_iUnion]
  obtain ⟨m, hm⟩ := lt_iSup_iff.1 (hhalf.trans_le hple)
  have hne : (Gs m).Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    have hSm : S m = ∅ := by
      ext ω
      simp [hS, hcon]
    rw [hSm, measure_empty] at hm
    exact absurd hm (not_lt.2 zero_le)
  have hdisj : Disjoint F (Gs m) :=
    Finset.disjoint_left.2 fun y hyF hyG => (hGsB m (Finset.mem_coe.2 hyG)).2 (Finset.mem_coe.2 hyF)
  refine ⟨Gs m, hne, fun x hx => (hGsB m hx).1, hdisj, fun u hu => ?_⟩
  have hAne : (F ∪ Gs m).Nonempty := hne.mono Finset.subset_union_right
  have hu' : u = G.energyMin hG (F ∪ Gs m) ((↑(Gs m) : Set V).indicator fun _ => 1) := by
    have h2 := isKilledMinimizer_energyMin hG hAne ((↑(Gs m) : Set V).indicator fun _ => 1)
    rw [Finset.coe_union] at h2
    exact (isMinimizerOn_edgeEnergy_iff.1 hu).unique hG (by simpa using hAne) h2
  have hbound := measure_visit_before_le hG h (F := F) hne v
  rw [← hu'] at hbound
  have hlt : p / 2 < ENNReal.ofReal (u v) := hm.trans_le hbound
  have hupos : 0 < u v := by
    by_contra hcon
    rw [not_lt, ← ENNReal.ofReal_eq_zero] at hcon
    rw [hcon] at hlt
    exact absurd hlt (not_lt.2 zero_le)
  exact ENNReal.toReal_le_of_le_ofReal hupos.le hlt.le

end Walk

/-! ## The walk of §6 -/

section Tiling

open BouRabeeGwynne

variable {d : ℕ}

/-- **The reduction in the setting of §6**: for a walk reflected off `∞` on the reference graph `(V̄_n[U], Ē_n[U])`
(connected) and a ball-like set `Bs` (the printed `B_1(0)`), the criterion `InftyMeasureGE` for `∂V_n[Bs]` at a start `v`
with some `δ > 0` gives `P_v[T^n < ∞, X^n_{T^n} = ∞] > 0`, `T^n` the hitting time of `∂V_n[Bs]` — the event of
`Paper.remark_6_3_claim_i_target`. -/
theorem measure_pos_of_inftyMeasureGE {T : OrthogonalTiling d} {hfin : GraphLocallyFinite T} {U Bs : Set (Euc d)}
    {μ : Measure (Euc d)} {𝓧 : ProcessFamily (closedCellsMeeting T U)} (h𝓧 : IsParamWalk T hfin U μ 𝓧)
    (hconn : (refGraph T hfin U).toSimpleGraph.Connected) {v : closedCellsMeeting T U} {δ : ℝ} (hδ : 0 < δ)
    (hcrit : InftyMeasureGE (refGraph T hfin U) (ballBoundary T U Bs) v δ) :
    0 < 𝓧.P v {ζ | ∃ S : ℝ≥0, hitT (ballBoundary T U Bs) (𝓧.trajectory ζ) = S ∧ 𝓧.trajectory ζ S = none} := by
  obtain ⟨hmin, hrw⟩ := h𝓧
  exact measure_hitsAtInfinity_pos hconn hrw hδ hcrit

/-- **Claim (i) of Remark 6.3 for one walk is a statement on minimisers**: for a walk reflected off `∞` on the connected
reference graph `(V̄_n[U], Ē_n[U])`, `P_v[T^n < ∞, X^n_{T^n} = ∞] > 0` (`T^n` the hitting time of `∂V_n[Bs]`) if and only if
the deterministic criterion `InftyMeasureGE` holds at `v` for `∂V_n[Bs]` with some `δ > 0`. -/
theorem measure_pos_iff_exists_inftyMeasureGE {T : OrthogonalTiling d} {hfin : GraphLocallyFinite T}
    {U Bs : Set (Euc d)} {μ : Measure (Euc d)} {𝓧 : ProcessFamily (closedCellsMeeting T U)}
    (h𝓧 : IsParamWalk T hfin U μ 𝓧) (hconn : (refGraph T hfin U).toSimpleGraph.Connected)
    (v : closedCellsMeeting T U) :
    0 < 𝓧.P v {ζ | ∃ S : ℝ≥0, hitT (ballBoundary T U Bs) (𝓧.trajectory ζ) = S ∧ 𝓧.trajectory ζ S = none} ↔
      ∃ δ : ℝ, 0 < δ ∧ InftyMeasureGE (refGraph T hfin U) (ballBoundary T U Bs) v δ := by
  obtain ⟨hmin, hrw⟩ := h𝓧
  exact ⟨fun hpos => exists_inftyMeasureGE_of_measure_pos hconn hrw hpos,
    fun ⟨δ, hδ, hcrit⟩ => measure_hitsAtInfinity_pos hconn hrw hδ hcrit⟩

end Tiling

end ParameterizedWalk.Revised.R63
