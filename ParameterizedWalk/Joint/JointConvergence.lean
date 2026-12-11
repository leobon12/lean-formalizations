import ParameterizedWalk.Joint.SampleLaplace
import ParameterizedWalk.Joint.UniformProkhorov
import ParameterizedWalk.Coupling.ChainConvergence

/-!
# Joint convergence of the sampled position and time (Paper Prop 6.2)

Blueprint W4 §6.2. For a ball `B = B_R(x₀)` with closure in `U₀`, the law `μ^n_{B,v}` of `(X_{S^n}, S^n)` under `P_v`
(PW-WP9A's `(𝓧.law v).map (walkVal pos (∂V_n[B]) δ_n)`, position first) converges to the exit law
`μ_{B,v} = (bmLaw v).map (ballVal A B)` of `(B_{T_B}, A_{T_B})` (PW-WP9A's `exitLaw`) in the Lévy–Prokhorov distance,
uniformly in `v ∈ V_n[B]`.

* `map_ballVal_eq_dirac_of_notMem`: off the ball, inside `D`, the exit law is `δ_{(z,0)}`;
* `tendsto_exitLaw_of_mem_cthickening`: (C4) and the point masses off the ball give sequential weak continuity of the exit
  laws on a closed neighbourhood of `\overline B` (blueprint (C4), "so it is weakly continuous on `ℝ^d`");
* `exists_smooth_eq_exp_inner`: a smooth compactly supported function equal to `e^{-l·x}` on a ball;
* `eventually_levyProkhorovEDist_walkSample_le`: **Paper Prop 6.2, (6.1)**, for one ball, given time meshes `δ_n → 0` and the
  window bound (6.2′).
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk

variable {d : ℕ}

/-! ## The exit law near the ball -/

section ExitLaw

variable {D : Set (Euc d)} {μ : Measure (Euc d)} {A : BrownianPath d → ℝ≥0 → ℝ≥0}

lemma isProbabilityMeasure_map_ballVal (hA : ∀ t, Measurable fun f => A f t) {W : Set (Euc d)} (hW : IsOpen W)
    (z : Euc d) : IsProbabilityMeasure ((bmLaw z).map (ballVal A W)) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_ballVal hA hW).aemeasurable).2 inferInstance

/-- Off the open set `W`, for a start in `D`, the exit law is the point mass at `(z, 0)`. -/
lemma map_ballVal_eq_dirac_of_notMem (hA : IsRevuzPCAF D μ A) {W : Set (Euc d)} (hW : IsOpen W) {z : Euc d}
    (hzD : z ∈ D) (hzW : z ∉ W) : (bmLaw z).map (ballVal A W) = Measure.dirac (z, 0) := by
  have hm : MeasurableSet {f : BrownianPath d | ballVal A W f = (z, 0)} :=
    measurable_ballVal hA.measurable hW (measurableSet_singleton _)
  have hae : ∀ᵐ f ∂bmLaw z, ballVal A W f = (z, 0) := by
    refine (ae_map_iff (measurable_startAt z).aemeasurable hm).2 ?_
    filter_upwards [ae_startAt_zero z, hA.pathwise z hzD] with ζ h0 hpw
    obtain ⟨hA0, -, hAc, -⟩ := hpw
    have hnot : startAt z ζ 0 ∉ W := by rw [h0]; exact hzW
    have hex : exitNN W (startAt z ζ) = 0 := exitNN_eq_zero_of_notMem hnot
    simp only [ballVal, hex, h0]
    rw [clockAt_eq_of_continuous hAc, hA0]
  rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]

/-- **Blueprint (C4)** in the form used by Paper Prop 6.2: from Paper Cor 9.12 on the closed ball and the point masses off the
ball, the exit laws are sequentially weakly continuous on a closed neighbourhood of `\overline B` inside `D`. -/
lemma tendsto_exitLaw_of_mem_cthickening (hA : IsRevuzPCAF D μ A) {x₀ : Euc d} {R r₀ : ℝ}
    (hC4 : ExitLawContinuous A x₀ R) (hD : cthickening r₀ (closedBall x₀ R) ⊆ D) (zs : ℕ → Euc d) (z : Euc d)
    (hzs : ∀ k, zs k ∈ cthickening r₀ (closedBall x₀ R)) (hz : Tendsto zs atTop (𝓝 z)) :
    WeakTendsto atTop (fun k => (bmLaw (zs k)).map (ballVal A (ball x₀ R))) ((bmLaw z).map (ballVal A (ball x₀ R))) := by
  intro g
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  by_cases hfreq : ∃ᶠ k in atTop, zs (ns k) ∈ closedBall x₀ R
  · obtain ⟨φ, hφ, hφin⟩ := extraction_of_frequently_atTop hfreq
    refine ⟨φ, ?_⟩
    exact hC4 (fun k => zs (ns (φ k))) z (Eventually.of_forall hφin)
      (hz.comp (hns.comp hφ.tendsto_atTop)) g
  · rw [not_frequently] at hfreq
    refine ⟨id, ?_⟩
    have hzc : z ∈ cthickening r₀ (closedBall x₀ R) :=
      isClosed_cthickening.mem_of_tendsto hz (Eventually.of_forall hzs)
    have hzB : z ∉ ball x₀ R := by
      intro hzB
      have h₁ := (hz.comp hns).eventually (isOpen_ball.mem_nhds hzB)
      obtain ⟨k, hk₁, hk₂⟩ := (h₁.and hfreq).exists
      exact hk₂ (ball_subset_closedBall hk₁)
    rw [map_ballVal_eq_dirac_of_notMem hA isOpen_ball (hD hzc) hzB]
    have hev : ∀ᶠ k in atTop, (bmLaw (zs (ns k))).map (ballVal A (ball x₀ R)) = Measure.dirac (zs (ns k), 0) := by
      filter_upwards [hfreq] with k hk
      exact map_ballVal_eq_dirac_of_notMem hA isOpen_ball (hD (hzs _)) fun h => hk (ball_subset_closedBall h)
    have hd := weakTendsto_dirac (X := Euc d × ℝ≥0) (xs := fun k => (zs (ns k), (0 : ℝ≥0))) (x := (z, 0))
      ((hz.comp hns).prodMk_nhds tendsto_const_nhds) g
    refine hd.congr' ?_
    filter_upwards [hev] with k hk
    simp only [id]
    rw [hk]

end ExitLaw

/-! ## Smooth versions of the exponentials -/

/-- A smooth function with compact support equal to `e^{-l·x}` on the closed ball of radius `N`. -/
lemma exists_smooth_eq_exp_inner (l : Euc d) (N : ℝ) :
    ∃ g : Euc d → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ ∀ x, ‖x‖ ≤ N → g x = Real.exp (-⟪l, x⟫) := by
  set ρ : ℝ := max N 0 + 1 with hρ
  have hρpos : 0 < ρ := by positivity
  let b : ContDiffBump (0 : Euc d) := ⟨ρ, ρ + 1, hρpos, by linarith⟩
  refine ⟨fun x => b x * Real.exp (-⟪l, x⟫), ?_, b.hasCompactSupport.mul_right, fun x hx => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun x : Euc d => Real.exp (-⟪l, x⟫) :=
      Real.contDiff_exp.comp ((contDiff_const.inner ℝ contDiff_id).neg)
    exact b.contDiff.mul h1
  · have : b x = 1 := b.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right]
      change ‖x‖ ≤ ρ
      linarith [le_max_left N 0])
    simp [this]

/-- The Laplace kernel factorises. -/
lemma laplaceKernel_eq_mul (l : Euc d) (s : ℝ≥0) (q : Euc d × ℝ≥0) :
    laplaceKernel l s q = Real.exp (-⟪l, q.1⟫) * Real.exp (-(s : ℝ) * q.2) := by
  rw [laplaceKernel, ← Real.exp_add]
  congr 1
  ring

/-! ## Paper Prop 6.2, (6.1) -/

section Main

variable {D U₀ : Set (Euc d)} {μ : Measure (Euc d)} {A : BrownianPath d → ℝ≥0 → ℝ≥0}
  {G : ℕ → OrthogonalTiling d}

lemma isProbabilityMeasure_map_walkVal {V : Type*} (𝓧 : ProcessFamily V) (pos : V → Euc d) (S : Set V) (δ : ℝ≥0)
    (v : V) : IsProbabilityMeasure ((𝓧.law v).map (walkVal pos S δ)) := by
  have : IsProbabilityMeasure (𝓧.law v) :=
    (Measure.isProbabilityMeasure_map_iff 𝓧.measurable_trajectory.aemeasurable).2 inferInstance
  exact (Measure.isProbabilityMeasure_map_iff (measurable_walkVal pos S δ).aemeasurable).2 inferInstance

/-- **Paper Prop 6.2, (6.1)**, for one ball `B = B_R(x₀)` with closure in `U₀`: given time meshes `δ_n → 0`, window
thresholds `r_n → 0` and the window bound (6.2′), the law of `(X_{S^n}, S^n)` under `P_v` (PW-WP9A's `walkVal`) and the exit
law `μ_{B,v}` of `(B_{T_B}, A_{T_B})` (PW-WP9A's `exitLaw`) satisfy `sup_{v ∈ V_n[B]} d^Pr(μ^n_{B,v}, μ_{B,v}) → 0`.
Inputs: (L), (C1), (C2) (Prop 6.5), (C3) (tightness, Cor 6.7), (C4) (continuity of the limit). -/
theorem eventually_levyProkhorovEDist_walkSample_le (hG : IsTilingSequenceFor G D) (hd : 2 ≤ d) (hDo : IsOpen D)
    (hDb : Bornology.IsBounded D) (hU₀o : IsOpen U₀) (hU₀c : IsConnected U₀) (hU₀b : Bornology.IsBounded U₀)
    (hU₀D : closure U₀ ⊆ D) (hμD : μ Dᶜ = 0) {δd Cd : ℝ} (hdec : DecayCondition D μ δd Cd) (hA : IsRevuzPCAF D μ A)
    {α : ℝ≥0} (hL : LInftyOnBalls G hG.locallyFinite U₀ μ α) (hC1 : FeynmanKacOnBalls D μ A α)
    (hC2 : ExitLaplaceStability D A) (hC3 : ExitClockBounded D A)
    (𝓧 : ∀ n, ProcessFamily (closedCellsMeeting (G n) U₀))
    (h𝓧 : ∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) U₀ μ (𝓧 n)) {x₀ : Euc d} {R : ℝ} (hR : 0 < R)
    (hB : closure (ball x₀ R) ⊆ U₀) (hC4 : ExitLawContinuous A x₀ R) (δ : ℕ → ℝ≥0) (hδpos : ∀ n, 0 < δ n)
    (hδ : Tendsto δ atTop (𝓝 0)) (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n) (hr : Tendsto r atTop (𝓝 0))
    (hwin : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ v ∈ ballCells (G n) U₀ (ball x₀ R),
      (𝓧 n).P v {ζ | WindowExceeds (fun v : closedCellsMeeting (G n) U₀ => (G n).pos v)
        (ballBoundary (G n) U₀ (ball x₀ R)) (δ n) (r n) ((𝓧 n).trajectory ζ)} ≤ ε) :
    ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ v ∈ ballCells (G n) U₀ (ball x₀ R),
      levyProkhorovEDist (((𝓧 n).law v).map
          (walkVal (fun v : closedCellsMeeting (G n) U₀ => (G n).pos v) (ballBoundary (G n) U₀ (ball x₀ R)) (δ n)))
        ((bmLaw ((G n).pos v)).map (ballVal A (ball x₀ R))) ≤ ENNReal.ofReal η := by
  intro η hη
  have hU₀D' : U₀ ⊆ D := subset_closure.trans hU₀D
  have hBU : ball x₀ R ⊆ U₀ := subset_closure.trans hB
  have hBD : closure (ball x₀ R) ⊆ D := hB.trans hU₀D'
  have hclB : closure (ball x₀ R) = closedBall x₀ R := closure_ball x₀ hR.ne'
  -- a closed neighbourhood of `\overline B` inside `U₀`
  obtain ⟨r₀, hr₀, hr₀U⟩ : ∃ r₀, 0 < r₀ ∧ cthickening r₀ (closedBall x₀ R) ⊆ U₀ :=
    (isCompact_closedBall x₀ R).exists_cthickening_subset_open hU₀o (hclB ▸ hB)
  -- the bound `N` of all positions
  obtain ⟨N₀, hN₀⟩ := hU₀b.subset_closedBall (0 : Euc d)
  set N : ℝ := max N₀ 0 + 1 with hN
  have hNU : ∀ x ∈ U₀, ‖x‖ ≤ N := fun x hx => by
    have := hN₀ hx
    rw [mem_closedBall, dist_zero_right] at this
    linarith [le_max_left N₀ 0]
  have hposN : ∀ᶠ n in atTop, ∀ x : closedCellsMeeting (G n) U₀, ‖(G n).pos x‖ ≤ N := by
    filter_upwards [hG.eventually_mesh_lt (ε := 1 / 4) (by norm_num)] with n hn x
    obtain ⟨y, hy, hxy⟩ := exists_dist_le_two_mesh_of_mem_closedCellsMeeting (G n) x.2 hn.1
      (interior_subset ((G n).pos_mem_interior x))
    have hy' := hN₀ hy
    rw [mem_closedBall, dist_zero_right] at hy'
    have h₁ := dist_triangle ((G n).pos x) y 0
    rw [dist_zero_right, dist_zero_right] at h₁
    linarith [le_max_left N₀ 0, hn.2]
  -- the laws, as probability measures
  let ι : ℕ → Type := fun n => ballCells (G n) U₀ (ball x₀ R)
  let β : ∀ n, ι n → ProbabilityMeasure (Euc d × ℝ≥0) := fun n i =>
    ⟨((𝓧 n).law i).map (walkVal (fun v : closedCellsMeeting (G n) U₀ => (G n).pos v)
      (ballBoundary (G n) U₀ (ball x₀ R)) (δ n)), isProbabilityMeasure_map_walkVal _ _ _ _ _⟩
  let ν : Euc d → ProbabilityMeasure (Euc d × ℝ≥0) := fun z =>
    ⟨(bmLaw z).map (ballVal A (ball x₀ R)), isProbabilityMeasure_map_ballVal hA.measurable isOpen_ball z⟩
  let p : ∀ n, ι n → Euc d := fun n i => (G n).pos i
  -- supports
  have hβ : ∀ᶠ n in atTop, ∀ i : ι n, (β n i : Measure (Euc d × ℝ≥0)) (ballTime d N)ᶜ = 0 := by
    filter_upwards [hposN] with n hn i
    change (((𝓧 n).law i).map _) (ballTime d N)ᶜ = 0
    rw [Measure.map_apply (measurable_walkVal _ _ _) (isClosed_ballTime N).measurableSet.compl]
    convert measure_empty (μ := (𝓧 n).law i)
    ext γ
    simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
    change ‖(γ (detTime _ _ γ)).elim 0 (fun v : closedCellsMeeting (G n) U₀ => (G n).pos v)‖ ≤ N
    cases γ (detTime _ _ γ) with
    | none => simp only [Option.elim_none, norm_zero]; positivity
    | some y => exact hn y
  have hν : ∀ z ∈ cthickening r₀ (closedBall x₀ R), (ν z : Measure (Euc d × ℝ≥0)) (ballTime d N)ᶜ = 0 := by
    intro z hz
    change ((bmLaw z).map (ballVal A (ball x₀ R))) (ballTime d N)ᶜ = 0
    rw [Measure.map_apply (measurable_ballVal hA.measurable isOpen_ball) (isClosed_ballTime N).measurableSet.compl]
    refine measure_mono_null (fun f hf => ?_) (ae_iff.1 (ae_ballVal_fst_mem (A := A) (W := ball x₀ R) isOpen_ball z))
    intro hmem
    apply hf
    show ‖(ballVal A (ball x₀ R) f).1‖ ≤ N
    refine hNU _ (hr₀U ?_)
    rcases hmem with hcl | hzeq
    · rw [hclB] at hcl
      exact self_subset_cthickening _ hcl
    · rw [mem_singleton_iff] at hzeq
      rw [hzeq]
      exact hz
  -- continuity of the limit
  have hνc : ∀ (zs : ℕ → Euc d) (z : Euc d), (∀ k, zs k ∈ cthickening r₀ (closedBall x₀ R)) →
      Tendsto zs atTop (𝓝 z) → Tendsto (fun k => ν (zs k)) atTop (𝓝 (ν z)) := fun zs z hzs hz =>
    (tendsto_exitLaw_of_mem_cthickening hA hC4 (hr₀U.trans hU₀D') zs z hzs hz).tendsto_probabilityMeasure
  -- positions approach `\overline B`
  have hp : ∀ ρ : ℝ, 0 < ρ → ∀ᶠ n in atTop, ∀ i : ι n, p n i ∈ cthickening ρ (closedBall x₀ R) := by
    intro ρ hρ
    filter_upwards [hG.eventually_mesh_lt (ε := ρ / 2) (by positivity)] with n hn i
    obtain ⟨y, hy, hxy⟩ := exists_dist_le_of_mem_ballCells hn.1 i.2
    exact mem_cthickening_of_exists_dist_le ⟨y, ball_subset_closedBall hy, hxy.trans (by linarith [hn.2])⟩
  -- tightness in time, from (6.12′)
  obtain ⟨C, hC0, hCtail⟩ := exists_eventually_measure_hitT_ge_le hG hd hDo hDb hU₀o hU₀c hU₀b hU₀D hμD hdec hA hL hC1
    hC2 hC3 hR hB 𝓧 h𝓧
  have hbdne := hG.eventually_ballBoundary_nonempty hd hDo hR hBD hBU
  have htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R' : ℝ≥0, ∀ᶠ n in atTop, ∀ i : ι n,
      (β n i : Measure (Euc d × ℝ≥0)) {q | R' < q.2} ≤ ε := by
    intro ε hε
    by_cases hεtop : ε = ⊤
    · exact ⟨0, Eventually.of_forall fun n i => hεtop ▸ le_top⟩
    have hε' : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
    have hc := one_sub_exp_neg_one_pos
    set t : ℝ≥0 := (C / (1 - Real.exp (-1)) / ε.toReal + 1).toNNReal with ht
    have htr : (t : ℝ) = C / (1 - Real.exp (-1)) / ε.toReal + 1 := Real.coe_toNNReal _ (by positivity)
    have htpos : 0 < t := by
      rw [← NNReal.coe_pos, htr]
      positivity
    have hθ : C / t / (1 - Real.exp (-1)) < ε.toReal := by
      rw [htr, div_div, mul_comm, ← div_div, div_lt_iff₀ (by positivity)]
      have : C / (1 - Real.exp (-1)) < ε.toReal * (C / (1 - Real.exp (-1)) / ε.toReal + 1) := by
        rw [mul_add, mul_div_cancel₀ _ hε'.ne', mul_one]
        linarith
      linarith
    refine ⟨2 * t, ?_⟩
    have hδt : ∀ᶠ n in atTop, δ n ≤ t := hδ.eventually (ge_mem_nhds htpos)
    filter_upwards [hCtail t htpos ε.toReal hθ, hδt, h𝓧, hbdne] with n hn hδn hX hbn i
    have hvA : (i : closedCellsMeeting (G n) U₀) ∉ ballBoundary (G n) U₀ (ball x₀ R) :=
      notMem_ballBoundary_of_mem i.2
    change (((𝓧 n).law i).map (walkVal (fun v : closedCellsMeeting (G n) U₀ => (G n).pos v)
      (ballBoundary (G n) U₀ (ball x₀ R)) (δ n))) {q : Euc d × ℝ≥0 | 2 * t < q.2} ≤ ε
    rw [Measure.map_apply (measurable_walkVal _ _ _) (measurableSet_lt measurable_const measurable_snd),
      ProcessFamily.law, Measure.map_apply (𝓧 n).measurable_trajectory
        ((measurable_walkVal _ _ _) (measurableSet_lt measurable_const measurable_snd))]
    refine (measure_mono_ae ?_).trans ((hn i i.2).trans (ENNReal.ofReal_toReal hεtop).le)
    obtain ⟨hmin, hrw⟩ := hX
    filter_upwards [ae_samplingTime_eq_detTime hrw hbn (hδpos n) hvA, ae_sampling_bounds hrw hvA (hδpos n),
      ae_hitT_ne_top hrw hbn (i : closedCellsMeeting (G n) U₀)] with ζ hdet hbds htop hlt
    obtain ⟨T₀, hT₀⟩ := WithTop.ne_top_iff_exists.1 htop
    have hlt' : 2 * t < detTime (ballBoundary (G n) U₀ (ball x₀ R)) (δ n) ((𝓧 n).trajectory ζ) := hlt
    rw [samplingTime, ← hT₀, WithTop.map_coe] at hdet
    have hdet' := WithTop.coe_injective hdet
    rw [← hdet'] at hlt'
    obtain ⟨h₁, -, h₃⟩ := hbds T₀ hT₀.symm
    have h₄ : gridCeil (δ n) T₀ < T₀ + δ n := (tsub_lt_iff_right h₃).1 h₁
    show (t : WithTop ℝ≥0) ≤ hitT (ballBoundary (G n) U₀ (ball x₀ R)) ((𝓧 n).trajectory ζ)
    rw [← hT₀, WithTop.coe_le_coe]
    have : 2 * t < T₀ + t := lt_of_lt_of_le (hlt'.trans h₄) (by gcongr)
    rw [two_mul] at this
    exact (lt_of_add_lt_add_right this).le
  -- the Laplace transforms, from Prop 6.5
  have hconv : ∀ (l : Euc d) (s : ℝ≥0), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i : ι n,
      |∫ q, laplaceKernel l s q ∂(β n i : Measure (Euc d × ℝ≥0)) -
        ∫ q, laplaceKernel l s q ∂(ν (p n i) : Measure (Euc d × ℝ≥0))| ≤ ε := by
    intro l s ε hε
    obtain ⟨gl, hgl, hglc, hgleq⟩ := exists_smooth_eq_exp_inner l N
    have h65 := eventually_abs_walkSample_sub_ballExitLaplace_le hG hd hDo hDb hU₀o hU₀c hU₀b hU₀D hμD hdec hL hC1 hC2 𝓧
      h𝓧 hR hB δ hδpos hδ r hr0 hr hwin hgl hglc s ε hε
    filter_upwards [h65, hβ, hp r₀ hr₀] with n hn hβn hpn i
    have h1 : ∫ q, laplaceKernel l s q ∂(β n i : Measure (Euc d × ℝ≥0)) =
        ∫ q, gl q.1 * Real.exp (-s * q.2) ∂(((𝓧 n).law i).map (walkVal
          (fun v : closedCellsMeeting (G n) U₀ => (G n).pos v) (ballBoundary (G n) U₀ (ball x₀ R)) (δ n))) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_mem_ballTime (hβn i)] with q hq
      rw [laplaceKernel_eq_mul, hgleq q.1 hq]
    have h2 : ∫ q, laplaceKernel l s q ∂(ν (p n i) : Measure (Euc d × ℝ≥0)) =
        ballExitLaplace A (ball x₀ R) gl s ((G n).pos i) := by
      rw [ballExitLaplace]
      refine integral_congr_ae ?_
      filter_upwards [ae_mem_ballTime (hν _ (hpn i))] with q hq
      rw [laplaceKernel_eq_mul, hgleq q.1 hq]
    rw [h1, h2]
    exact hn i i.2
  have hmain := forall_eventually_levyProkhorovEDist_le_of_laplace_continuousOn β p ν hβ (isCompact_closedBall x₀ R)
    hr₀ hν hνc hp htight hconv η hη
  filter_upwards [hmain] with n hn v hv
  exact hn ⟨v, hv⟩

end Main

end ParameterizedWalk
