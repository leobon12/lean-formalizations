import ParameterizedWalk.Joint.WalkExitBall
import ParameterizedWalk.Joint.FiniteWindow

/-!
# The oscillation of the walk on the grid windows (Paper Lemma 6.10, case (A))

Blueprint W4 §6.1.1, Lemma 6.10 (valid for `μ = λ`, ruling W11). For a ball `B` with closure in `U₀` and a time mesh `δ`,
`A^n_{k,δ}` is the event that on `{T^n_B > kδ}` the walk moves farther than `δ^{1/4}` from `X_{kδ}` during `[kδ, (k+1)δ]`
(PW-WP8A's `StepExceeds`, threshold `δ^{1/4}`).

* `farSoonEvent`, `measurableSet_farSoonEvent`, `hitT_le_of_mem_farSoonEvent`: the cylinder event "a vertex at distance
  `> r` from `x` is visited at a dyadic time `< δ` or at `δ`";
* `measure_stepExceeds_le`: **the Markov step** of the proof: `P_v[A^n_{k,δ}] ≤ sup_{w} P_w[T^n_r ≤ δ]`, by the Markov
  property at the fixed time `kδ` (W3) and the right continuity of the walk (W2);
* `forall_exists_eventually_measure_stepExceeds_le`: **Paper Lemma 6.10, (6.21)**, in the form of the hypothesis `hstep`
  of PW-WP8A's `exists_windowSequence_of_steps` (Paper Cor 6.11 under (A)).
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal ContDiff

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk ReflectedWalk.Theorem16

variable {d : ℕ}

/-! ## The Markov step -/

section Markov

variable {V : Type*} {E : Type*} [PseudoMetricSpace E]

/-- The cylinder event: a vertex at distance `> r` from `pos x` is visited at time `δ` or at a dyadic time `< δ`. -/
def farSoonEvent (pos : V → E) (δ : ℝ≥0) (r : ℝ) (x : V) : Set (Trajectory V) :=
  {γ | γ δ ∈ some '' {y | r < dist (pos y) (pos x)} ∨
    ∃ k j, dyadicTime k j < δ ∧ γ (dyadicTime k j) ∈ some '' {y | r < dist (pos y) (pos x)}}

lemma measurableSet_farSoonEvent [Countable V] (pos : V → E) (δ : ℝ≥0) (r : ℝ) (x : V) :
    MeasurableSet (farSoonEvent pos δ r x) := by
  have : farSoonEvent pos δ r x = {γ : Trajectory V | γ δ ∈ some '' {y | r < dist (pos y) (pos x)}} ∪
      ⋃ k, ⋃ j, ⋃ (_ : dyadicTime k j < δ),
        {γ : Trajectory V | γ (dyadicTime k j) ∈ some '' {y | r < dist (pos y) (pos x)}} := by
    ext γ
    simp [farSoonEvent]
  rw [this]
  exact (measurableSet_trajectory_mem δ _).union (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun j =>
    MeasurableSet.iUnion fun _ => measurableSet_trajectory_mem _ _)

/-- On the event `farSoonEvent`, the walk is at distance `≥ r` from `pos x` before time `δ`. -/
lemma hitT_le_of_mem_farSoonEvent {pos : V → E} {δ : ℝ≥0} {r : ℝ} {x : V} {γ : Trajectory V}
    (h : γ ∈ farSoonEvent pos δ r x) : hitT {y | r ≤ dist (pos y) (pos x)} γ ≤ (δ : WithTop ℝ≥0) := by
  rcases h with ⟨y, hy, hγ⟩ | ⟨k, j, hlt, y, hy, hγ⟩
  · exact hitT_le_of_mem (A := {y | r ≤ dist (pos y) (pos x)}) (by exact le_of_lt (show r < dist (pos y) (pos x) from hy)) hγ.symm
  · exact (hitT_le_of_mem (A := {y | r ≤ dist (pos y) (pos x)}) (by exact le_of_lt (show r < dist (pos y) (pos x) from hy)) hγ.symm).trans
      (WithTop.coe_le_coe.2 hlt.le)

variable [Countable V] {G : ConductanceGraph V} {w : V → ℝ} {hmin : G.EnergyMinimizer} {𝓧 : ProcessFamily V}

/-- **The Markov step of Paper Lemma 6.10**: if on `A_{k,δ}` the position `X_{kδ}` lies a.s. in `Q`, and from every `x ∈ Q`
the walk reaches distance `r` before time `δ` with probability `≤ c`, then `P_v[A_{k,δ}] ≤ c`. -/
theorem measure_stepExceeds_le (h : IsReflectedWalk G w hmin 𝓧) (pos : V → E) (A : Set V) (δ : ℝ≥0) (r : ℝ) (k : ℕ)
    (v : V) {Q : Set V}
    (hQ : ∀ᵐ ζ ∂𝓧.P v, StepExceeds pos A δ r k (𝓧.trajectory ζ) → ∃ x ∈ Q, 𝓧.trajectory ζ ((k : ℝ≥0) * δ) = some x)
    {c : ℝ≥0∞}
    (hc : ∀ x ∈ Q, 𝓧.P x {ζ | hitT {y | r ≤ dist (pos y) (pos x)} (𝓧.trajectory ζ) ≤ (δ : WithTop ℝ≥0)} ≤ c) :
    𝓧.P v {ζ | StepExceeds pos A δ r k (𝓧.trajectory ζ)} ≤ c := by
  set a : ℝ≥0 := (k : ℝ≥0) * δ with ha
  have hrc := (h v).2.2.1
  -- a.s. inclusion in the union of the Markov events
  have hsub : ∀ᵐ ζ ∂𝓧.P v, StepExceeds pos A δ r k (𝓧.trajectory ζ) →
      ζ ∈ ⋃ x : Q, {ζ | 𝓧.X a ζ = some (x : V)} ∩ shiftedPath 𝓧.X a ⁻¹' farSoonEvent pos δ r x := by
    filter_upwards [hQ, hrc] with ζ hζQ hζrc hstep
    obtain ⟨x, hxQ, hx⟩ := hζQ hstep
    obtain ⟨-, t, ⟨hat, hta⟩, y, y₀, hty, hy₀, hr⟩ := hstep
    have hy₀x : y₀ = x := by
      have h₁ : 𝓧.trajectory ζ a = some y₀ := hy₀
      rw [hx] at h₁
      exact (Option.some.inj h₁).symm
    subst hy₀x
    refine mem_iUnion.2 ⟨⟨y₀, hxQ⟩, hx, ?_⟩
    have hend : ((k + 1 : ℕ) : ℝ≥0) * δ = a + δ := by
      rw [ha]
      push_cast
      ring
    rw [hend] at hta
    have hs₀ : t - a + a = t := tsub_add_cancel_of_le hat
    have hs₀δ : t - a ≤ δ := tsub_le_iff_left.2 hta
    have hty' : 𝓧.X t ζ = some y := hty
    rcases hs₀δ.lt_or_eq with hlt | heq
    · -- right continuity at `t`: a dyadic time in `(t - a, min (t - a + ε) δ)`
      obtain ⟨ε, hε, hconst⟩ := hζrc t ⟨y, hty'⟩
      obtain ⟨i, j, hq₁, hq₂⟩ := exists_dyadicTime_mem_Ioo (lt_min (lt_add_of_pos_right (t - a) hε) hlt)
      refine Or.inr ⟨i, j, hq₂.trans_le (min_le_right _ _), y, hr, ?_⟩
      have hq₃ : dyadicTime i j < t - a + ε := hq₂.trans_le (min_le_left _ _)
      have hmem : dyadicTime i j + a ∈ Ico t (t + ε) := by
        constructor
        · rw [← hs₀]
          exact (add_le_add_iff_right a).2 hq₁.le
        · calc dyadicTime i j + a < t - a + ε + a := (add_lt_add_iff_right a).2 hq₃
            _ = t + ε := by rw [add_right_comm, hs₀]
      show some y = 𝓧.X (dyadicTime i j + a) ζ
      rw [hconst _ hmem, hty']
    · refine Or.inl ⟨y, hr, ?_⟩
      show some y = 𝓧.X (δ + a) ζ
      rw [← heq, hs₀, hty']
  have hmeasE : ∀ x : V, MeasurableSet (farSoonEvent pos δ r x) := measurableSet_farSoonEvent pos δ r
  have hlaw : ∀ x : Q, 𝓧.law x (farSoonEvent pos δ r x) ≤ c := by
    intro x
    rw [ProcessFamily.law, Measure.map_apply 𝓧.measurable_trajectory (hmeasE x)]
    have hsubset : 𝓧.trajectory ⁻¹' farSoonEvent pos δ r x ⊆
        {ζ | hitT {y | r ≤ dist (pos y) (pos (x : V))} (𝓧.trajectory ζ) ≤ (δ : WithTop ℝ≥0)} :=
      fun ζ hζ => hitT_le_of_mem_farSoonEvent hζ
    exact (measure_mono hsubset).trans (hc x x.2)
  have hdisj : Pairwise (Function.onFun Disjoint fun x : Q => {ζ | 𝓧.X a ζ = some (x : V)}) := by
    intro x y hxy
    refine Set.disjoint_left.2 fun ζ hx hy => hxy ?_
    have hx' : 𝓧.X a ζ = some (x : V) := hx
    have hy' : 𝓧.X a ζ = some (y : V) := hy
    rw [hx'] at hy'
    exact Subtype.ext (Option.some.inj hy')
  have hSm : ∀ x : Q, MeasurableSet {ζ | 𝓧.X a ζ = some (x : V)} := fun x =>
    𝓧.measurable_X a (MeasurableSpace.measurableSet_top (s := {some (x : V)}))
  have hsum1 : ∑' x : Q, 𝓧.P v {ζ | 𝓧.X a ζ = some (x : V)} ≤ 1 :=
    (tsum_meas_le_meas_iUnion_of_disjoint (𝓧.P v) hSm hdisj).trans prob_le_one
  calc 𝓧.P v {ζ | StepExceeds pos A δ r k (𝓧.trajectory ζ)}
      ≤ 𝓧.P v (⋃ x : Q, {ζ | 𝓧.X a ζ = some (x : V)} ∩ shiftedPath 𝓧.X a ⁻¹' farSoonEvent pos δ r x) :=
        measure_mono_ae hsub
    _ ≤ ∑' x : Q, 𝓧.P v ({ζ | 𝓧.X a ζ = some (x : V)} ∩ shiftedPath 𝓧.X a ⁻¹' farSoonEvent pos δ r x) :=
        measure_iUnion_le _
    _ = ∑' x : Q, 𝓧.P v {ζ | 𝓧.X a ζ = some (x : V)} * 𝓧.law x (farSoonEvent pos δ r x) := by
        congr 1
        funext x
        exact measure_eq_some_inter_shifted h v x a (hmeasE x)
    _ ≤ ∑' x : Q, 𝓧.P v {ζ | 𝓧.X a ζ = some (x : V)} * c :=
        ENNReal.tsum_le_tsum fun x => by gcongr; exact hlaw x
    _ = (∑' x : Q, 𝓧.P v {ζ | 𝓧.X a ζ = some (x : V)}) * c := ENNReal.tsum_mul_right
    _ ≤ 1 * c := by gcongr
    _ = c := one_mul c

end Markov

/-! ## Paper Lemma 6.10 -/

/-- `(δ^{1/4})² / (c δ) = 1/(c √δ)`. -/
lemma rpow_quarter_sq_div {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    (δ ^ (1 / 4 : ℝ)) ^ 2 / (c * δ) = 1 / (c * Real.sqrt δ) := by
  have h1 : (δ ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le, Real.sqrt_eq_rpow]
    norm_num
  rw [h1, div_eq_div_iff (by positivity) (by positivity), one_mul, ← mul_assoc, mul_comm (Real.sqrt δ) c, mul_assoc,
    Real.mul_self_sqrt hδ.le]

section Main

variable {D U₀ : Set (Euc d)} {G : ℕ → OrthogonalTiling d}

/-- **Paper Lemma 6.10, (6.21)** (case (A), `μ = λ`; ruling W11): for a ball `B` with closure in `U₀`,
`lim_{δ → 0} limsup_n sup_{v ∈ V_n[B]} P_v[⋃_k A^n_{k,δ}] = 0`, where `A^n_{k,δ}` is PW-WP8A's `StepExceeds` with threshold
`δ^{1/4}`. Stated in the form of the hypothesis `hstep` of PW-WP8A's `exists_windowSequence_of_steps` (Paper Cor 6.11 under
(A)). Inputs: Prop 6.9 (through (L), (C1), (C2)) and (6.12′) (through (C3)), for the Lebesgue PCAF. -/
theorem forall_exists_eventually_measure_stepExceeds_le (hG : IsTilingSequenceFor G D) (hd : 2 ≤ d) (hDo : IsOpen D)
    (hDb : Bornology.IsBounded D) (hU₀o : IsOpen U₀) (hU₀c : IsConnected U₀) (hU₀b : Bornology.IsBounded U₀)
    (hU₀D : closure U₀ ⊆ D) {α : ℝ≥0} (hL : LInftyOnBalls G hG.locallyFinite U₀ (volume.restrict D) α)
    (hC1 : FeynmanKacOnBalls D (volume.restrict D) (lebesguePCAF D) α)
    (hC2 : ExitLaplaceStability D (lebesguePCAF D)) (hC3 : ExitClockBounded D (lebesguePCAF D))
    (𝓧 : ∀ n, ProcessFamily (closedCellsMeeting (G n) U₀))
    (h𝓧 : ∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) U₀ (volume.restrict D) (𝓧 n))
    {x₀ : Euc d} {R : ℝ} (hR : 0 < R) (hB : closure (ball x₀ R) ⊆ U₀) :
    ∀ η : ℝ≥0∞, 0 < η → ∃ δ₀ : ℝ≥0, 0 < δ₀ ∧ ∀ δ : ℝ≥0, 0 < δ → δ ≤ δ₀ → ∀ᶠ n in atTop,
      ∀ v ∈ ballCells (G n) U₀ (ball x₀ R), (𝓧 n).P v {ζ | ∃ k, StepExceeds
        (fun v : closedCellsMeeting (G n) U₀ => (G n).pos v) (ballBoundary (G n) U₀ (ball x₀ R)) δ
          ((δ : ℝ) ^ (1 / 4 : ℝ)) k ((𝓧 n).trajectory ζ)} ≤ η := by
  intro η hη
  by_cases hηtop : η = ⊤
  · exact ⟨1, one_pos, fun δ _ _ => Eventually.of_forall fun n v _ => hηtop ▸ le_top⟩
  set η' : ℝ := η.toReal with hη'
  have hη'pos : 0 < η' := ENNReal.toReal_pos hη.ne' hηtop
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hc := one_sub_exp_neg_one_pos
  have hBU : ball x₀ R ⊆ U₀ := subset_closure.trans hB
  have hU₀D' : U₀ ⊆ D := subset_closure.trans hU₀D
  -- room around the ball
  obtain ⟨ρ, hρ, hsubρ⟩ : ∃ ρ, 0 < ρ ∧ closedBall x₀ (R + 2 * ρ) ⊆ U₀ := by
    have hB' := hB
    rw [closure_ball x₀ hR.ne'] at hB'
    obtain ⟨δ, hδ, hδsub⟩ := (isCompact_closedBall x₀ R).exists_cthickening_subset_open hU₀o hB'
    refine ⟨δ / 2, by positivity, ?_⟩
    rw [show R + 2 * (δ / 2) = δ + R by ring, ← cthickening_closedBall hδ.le hR.le]
    exact hδsub
  -- (6.12′) for `μ = λ`
  obtain ⟨C, hC0, hCtail⟩ := exists_eventually_measure_hitT_ge_le hG hd hDo hDb hU₀o hU₀c hU₀b hU₀D
    (volume_restrict_compl D hDo.measurableSet) (decayCondition_volume_restrict D) (isRevuzPCAF_lebesguePCAF hDo) hL hC1
    hC2 hC3 hR hB 𝓧 h𝓧
  set K' : ℝ := C / (1 - Real.exp (-1)) with hK'
  have hK'0 : 0 ≤ K' := div_nonneg hC0 hc.le
  obtain ⟨δ₁, hδ₁, hwin⟩ := exists_forall_windowBound_le hdpos hK'0 (θ := η' / 2) (by positivity)
  refine ⟨(min δ₁ (ρ ^ 4)).toNNReal, Real.toNNReal_pos.2 (lt_min hδ₁ (by positivity)), fun δ hδ hδle => ?_⟩
  have hδr : (0 : ℝ) < δ := hδ
  have hδmin : (δ : ℝ) ≤ min δ₁ (ρ ^ 4) := by
    have := NNReal.coe_le_coe.2 hδle
    rwa [Real.coe_toNNReal _ (le_min hδ₁.le (by positivity))] at this
  have hδ₁' : (δ : ℝ) ≤ δ₁ := hδmin.trans (min_le_left _ _)
  have hδρ : (δ : ℝ) ≤ ρ ^ 4 := hδmin.trans (min_le_right _ _)
  set r : ℝ := (δ : ℝ) ^ (1 / 4 : ℝ) with hr
  have hrpos : 0 < r := Real.rpow_pos_of_pos hδr _
  have hrρ : r ≤ ρ := by
    calc r ≤ (ρ ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hδr.le hδρ (by norm_num)
      _ = ρ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
        norm_num
  set J : ℕ := windowSteps δ with hJ
  have hJge : ((δ : ℝ) ^ 2)⁻¹ ≤ (J : ℝ) := Nat.le_ceil _
  have hJpos : (0 : ℝ) < J := lt_of_lt_of_le (by positivity) hJge
  set a : ℝ := 2 * d * Real.exp (-(r ^ 2 / (64 * d * δ))) with ha
  have ha' : a = 2 * d * Real.exp (-(1 / (64 * d * Real.sqrt δ))) := by
    rw [ha, rpow_quarter_sq_div hδr (by positivity : (0 : ℝ) < 64 * d)]
  have ha0 : 0 ≤ a := by positivity
  -- Prop 6.9 on `K = \overline{B_{R+ρ}(x₀)}`
  have hKr : ∀ x ∈ closedBall x₀ (R + ρ), closedBall x r ⊆ U₀ := fun x hx => by
    refine (closedBall_subset_closedBall' ?_).trans hsubρ
    have := mem_closedBall.1 hx
    linarith
  set θ₁ : ℝ := a + η' / (4 * (J + 1)) with hθ₁
  have hθ₁0 : 0 ≤ θ₁ := by positivity
  have h69 := eventually_measure_hitT_far_le hG hd hDo hDb hU₀o hU₀c hU₀b hU₀D hL hC1 hC2 𝓧 h𝓧
    (isCompact_closedBall x₀ (R + ρ)) hrpos hKr hδ θ₁ (by
      have : 0 < η' / (4 * (J + 1)) := by positivity
      linarith)
  -- (6.12′) at `t = J δ`
  set t : ℝ≥0 := (J : ℝ≥0) * δ with ht
  have htpos : 0 < t := mul_pos (by exact_mod_cast hJpos) hδ
  have htr : (t : ℝ) = J * δ := by rw [ht, NNReal.coe_mul, NNReal.coe_natCast]
  set θ₂ : ℝ := C / t / (1 - Real.exp (-1)) + η' / 4 with hθ₂
  have hθ₂0 : 0 ≤ θ₂ := by
    have : 0 ≤ C / t / (1 - Real.exp (-1)) := div_nonneg (div_nonneg hC0 (NNReal.coe_nonneg t)) hc.le
    positivity
  have h612 := hCtail t htpos θ₂ (by linarith [show 0 < η' / 4 by positivity])
  filter_upwards [h69, h612, h𝓧, hG.eventually_mesh_lt (ε := ρ / 2) (by positivity)] with n hn69 hn612 hX hmesh v hv
  have hconn := hG.connected_refGraph hd hU₀o hU₀c hU₀D' n
  have hs := summable_cellMass_refGraph (decayCondition_volume_restrict D) (volume_restrict_compl D hDo.measurableSet)
    (by omega) hDb (G n) U₀
  have hmass := hX.cellMass_pos
  have := hX.nontrivial v
  have hgrid := hX.ae_grid_mem_ballCells_of_lt_hitT hconn hmass hs hBU hv δ
  obtain ⟨hmin, hrw⟩ := hX
  -- each grid step, by the Markov property at `kδ` and Prop 6.9
  have hstep : ∀ k, (𝓧 n).P v {ζ | StepExceeds (fun v : closedCellsMeeting (G n) U₀ => (G n).pos v)
      (ballBoundary (G n) U₀ (ball x₀ R)) δ r k ((𝓧 n).trajectory ζ)} ≤ ENNReal.ofReal θ₁ := by
    intro k
    refine measure_stepExceeds_le hrw _ _ δ r k v (Q := ballCells (G n) U₀ (ball x₀ R)) ?_ ?_
    · filter_upwards [hgrid] with ζ hζ hstepk
      exact hζ k hstepk.1
    · intro x hx
      refine hn69 x ?_
      have h₁ := mem_closedBall_of_exists_dist_le (exists_dist_le_of_mem_ballCells hmesh.1 hx)
      exact closedBall_subset_closedBall (by linarith [hmesh.2]) h₁
  -- the union bound
  have hcover : {ζ | ∃ k, StepExceeds (fun v : closedCellsMeeting (G n) U₀ => (G n).pos v)
      (ballBoundary (G n) U₀ (ball x₀ R)) δ r k ((𝓧 n).trajectory ζ)} ⊆
      (⋃ k ∈ Finset.range J, {ζ | StepExceeds (fun v : closedCellsMeeting (G n) U₀ => (G n).pos v)
        (ballBoundary (G n) U₀ (ball x₀ R)) δ r k ((𝓧 n).trajectory ζ)}) ∪
      {ζ | (t : WithTop ℝ≥0) ≤ hitT (ballBoundary (G n) U₀ (ball x₀ R)) ((𝓧 n).trajectory ζ)} := by
    rintro ζ ⟨k, hk⟩
    by_cases hkJ : k < J
    · exact Or.inl (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hkJ)) hk)
    · refine Or.inr ?_
      have hle : (t : WithTop ℝ≥0) ≤ (((k : ℝ≥0) * δ : ℝ≥0) : WithTop ℝ≥0) := by
        refine WithTop.coe_le_coe.2 ?_
        rw [ht]
        gcongr
        exact_mod_cast not_lt.1 hkJ
      exact hle.trans hk.1.le
  have harith : (J : ℝ) * θ₁ + θ₂ ≤ η' := by
    have hW := hwin δ hδr hδ₁'
    rw [windowBound, ← hJ, ← ha'] at hW
    have h₁ : C / t / (1 - Real.exp (-1)) = K' / (δ * J) := by
      rw [htr, hK']
      field_simp
    have h₂ : (J : ℝ) * (η' / (4 * (J + 1))) ≤ η' / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    calc (J : ℝ) * θ₁ + θ₂ = J * a + J * (η' / (4 * (J + 1))) + (K' / (δ * J) + η' / 4) := by
          rw [hθ₁, hθ₂, h₁]
          ring
      _ ≤ (J + 1) * a + η' / 4 + (K' / (δ * J) + η' / 4) := by
          have : (J : ℝ) * a ≤ (J + 1) * a := by nlinarith
          linarith
      _ ≤ η' := by linarith
  calc (𝓧 n).P v {ζ | ∃ k, StepExceeds (fun v : closedCellsMeeting (G n) U₀ => (G n).pos v)
        (ballBoundary (G n) U₀ (ball x₀ R)) δ r k ((𝓧 n).trajectory ζ)}
      ≤ (𝓧 n).P v (⋃ k ∈ Finset.range J, {ζ | StepExceeds (fun v : closedCellsMeeting (G n) U₀ => (G n).pos v)
          (ballBoundary (G n) U₀ (ball x₀ R)) δ r k ((𝓧 n).trajectory ζ)}) +
        (𝓧 n).P v {ζ | (t : WithTop ℝ≥0) ≤ hitT (ballBoundary (G n) U₀ (ball x₀ R)) ((𝓧 n).trajectory ζ)} :=
        (measure_mono hcover).trans (measure_union_le _ _)
    _ ≤ (∑ k ∈ Finset.range J, ENNReal.ofReal θ₁) + ENNReal.ofReal θ₂ := by
        refine add_le_add ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k _ => hstep k)) ?_
        exact hn612 v hv
    _ = ENNReal.ofReal ((J : ℝ) * θ₁ + θ₂) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_add (by positivity) hθ₂0,
          ENNReal.ofReal_mul (Nat.cast_nonneg J), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal η' := ENNReal.ofReal_le_ofReal harith
    _ = η := ENNReal.ofReal_toReal hηtop

end Main

end ParameterizedWalk
