import ParameterizedWalk.Revised.S6Setting

/-!
# The printed objects of §6 and the passage to starting points `z` (packet PW2-S6)

Revised paper of 7 Dec 2026, §6 (PDF pp. 39–44). The results of the old project are stated over the vertices
`v ∈ V_n[B]` with the "everywhere measurable" versions of the sampled pair (`walkVal`, with the detected sampling time
`detTime`) and of the exit pair (`ballVal`, with the clock read through `clockAt`). The printed statements use

* the pair `(X^n_{S^n}, S^n)` with `S^n = δ_n⌈T^n/δ_n⌉` (`samplingTime`): `samplePair` (junk value `0` on the null events
  `S^n = ∞`, `X^n_{S^n} = ∞`); `map_samplePair_eq`, `integral_samplePair_eq`: its law and expectations are those of `walkVal`;
* the pair `(B_T, A_T)` from `z`, `T` the exit time of the ball: `exitPair`, `exitPairLaw` (the measure `µ_z`),
  `exitPairLaplace` (`E_z[g(B_T) e^{-λ A_T}]`); `exitPairLaw_eq`, `exitPairLaplace_eq`: they agree with `exitLaw`,
  `ballExitLaplace` for starts in `D`;
* the starts `z^n` of the printed rule (`ballStart`) and the supremum over `z ∈ B_R(x₀)` instead of over the vertices:
  `tendsto_iSup_ballStart_of_vertex` (real functionals) and `tendsto_iSup_ballStart_levyProkhorov_of_vertex` (laws), from
  the uniform continuity of the limits near `\overline{B_R(x₀)}` (`exists_pos_forall_abs_sub_le_of_seq`,
  `exists_pos_forall_levyProkhorov_lt_of_seq`; blueprint (C4), Paper Cor 9.12) and `|z^n - z| ≤ 2ε_n`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

namespace ParameterizedWalk.Revised.S6

open BouRabeeGwynne ParameterizedWalk ReflectedWalk

variable {d : ℕ}

/-! ## The sampled pair `(X_{S}, S)` -/

section Sample

variable {V : Type*}

/-- The printed sampling time `S = δ⌈T/δ⌉` as a number (`0` on the null event `T = ∞`). -/
noncomputable def sampleTime (A : Set V) (δ : ℝ≥0) (γ : Trajectory V) : ℝ≥0 := (samplingTime A δ γ).untopD 0

/-- The printed pair `(X_S, S)`, `S = δ⌈T/δ⌉`, `T` the hitting time of `A`, with the position of the vertex `X_S` (value `0`
on the null events `S = ∞` or `X_S = ∞`). -/
noncomputable def samplePair (pos : V → Euc d) (A : Set V) (δ : ℝ≥0) (γ : Trajectory V) : Euc d × ℝ≥0 :=
  ((γ (sampleTime A δ γ)).elim 0 pos, sampleTime A δ γ)

lemma samplePair_eq_walkVal {pos : V → Euc d} {A : Set V} {δ : ℝ≥0} {γ : Trajectory V}
    (h : samplingTime A δ γ = detTime A δ γ) : samplePair pos A δ γ = walkVal pos A δ γ := by
  have ht : sampleTime A δ γ = detTime A δ γ := by rw [sampleTime, h, WithTop.untopD_coe]
  simp only [samplePair, walkVal, ht]

variable [Countable V] {G : ConductanceGraph V} {w : V → ℝ} {hmin : G.EnergyMinimizer} {𝓧 : ProcessFamily V}

theorem ae_samplePair_eq_walkVal (h : IsReflectedWalk G w hmin 𝓧) (pos : V → Euc d) {A : Set V} (hA : A.Nonempty)
    {δ : ℝ≥0} (hδ : 0 < δ) {v : V} (hv : v ∉ A) :
    ∀ᵐ ω ∂𝓧.P v, samplePair pos A δ (𝓧.trajectory ω) = walkVal pos A δ (𝓧.trajectory ω) := by
  filter_upwards [ae_samplingTime_eq_detTime h hA hδ hv] with ω hω
  exact samplePair_eq_walkVal hω

/-- **The law of the printed `(X_S, S)`** under `P_v` is the law of `walkVal` (for `v ∉ A`, `A ≠ ∅`, `δ > 0`). -/
theorem map_samplePair_eq (h : IsReflectedWalk G w hmin 𝓧) (pos : V → Euc d) {A : Set V} (hA : A.Nonempty)
    {δ : ℝ≥0} (hδ : 0 < δ) {v : V} (hv : v ∉ A) :
    (𝓧.P v).map (fun ω => samplePair pos A δ (𝓧.trajectory ω)) = (𝓧.law v).map (walkVal pos A δ) := by
  rw [Measure.map_congr (ae_samplePair_eq_walkVal h pos hA hδ hv), ProcessFamily.law,
    Measure.map_map (measurable_walkVal pos A δ) 𝓧.measurable_trajectory]
  rfl

/-- **Expectations of the printed `(X_S, S)`** are those of `walkVal`. -/
theorem integral_samplePair_eq (h : IsReflectedWalk G w hmin 𝓧) (pos : V → Euc d) {A : Set V} (hA : A.Nonempty)
    {δ : ℝ≥0} (hδ : 0 < δ) {v : V} (hv : v ∉ A) {F : Euc d × ℝ≥0 → ℝ} (hF : Continuous F) :
    ∫ ω, F (samplePair pos A δ (𝓧.trajectory ω)) ∂𝓧.P v = ∫ q, F q ∂((𝓧.law v).map (walkVal pos A δ)) := by
  have hm : AEStronglyMeasurable (fun x : Trajectory V => F (walkVal pos A δ x)) (Measure.map 𝓧.trajectory (𝓧.P v)) :=
    (hF.measurable.comp (measurable_walkVal pos A δ)).aestronglyMeasurable
  rw [integral_map (measurable_walkVal pos A δ).aemeasurable hF.aestronglyMeasurable, ProcessFamily.law,
    integral_map 𝓧.measurable_trajectory.aemeasurable hm]
  refine integral_congr_ae ?_
  filter_upwards [ae_samplePair_eq_walkVal h pos hA hδ hv] with ω hω
  simp only [hω]

end Sample

/-! ## The exit pair `(B_T, A_T)` -/

section Exit

variable {D : Set (Euc d)} {μ : Measure (Euc d)} {A : BrownianPath d → ℝ≥0 → ℝ≥0}

/-- The printed pair `(B_T, A_T)` for the Brownian motion of speed 2 from `z` (`startAt z ω`), `T` the exit time of `W`
(`exitNN`, the value `0` on the null event `T = ∞`) and the clock `A` of the path. -/
noncomputable def exitPair (A : BrownianPath d → ℝ≥0 → ℝ≥0) (W : Set (Euc d)) (z : Euc d) (ω : BrownianPath d) :
    Euc d × ℝ≥0 :=
  (startAt z ω (exitNN W (startAt z ω)), A (startAt z ω) (exitNN W (startAt z ω)))

/-- The law `µ_z` of `(B_T, A_T)` from `z`. -/
noncomputable def exitPairLaw (A : BrownianPath d → ℝ≥0 → ℝ≥0) (W : Set (Euc d)) (z : Euc d) :
    Measure (Euc d × ℝ≥0) :=
  (euclideanWienerLaw d).map (exitPair A W z)

/-- `E_z[g(B_T) e^{-λ A_T}]`. -/
noncomputable def exitPairLaplace (A : BrownianPath d → ℝ≥0 → ℝ≥0) (W : Set (Euc d)) (g : Euc d → ℝ) (lam : ℝ)
    (z : Euc d) : ℝ :=
  ∫ ω, g (exitPair A W z ω).1 * Real.exp (-lam * (exitPair A W z ω).2) ∂euclideanWienerLaw d

lemma ae_exitPair_eq (hA : IsRevuzPCAF D μ A) {z : Euc d} (hzD : z ∈ D) (W : Set (Euc d)) :
    ∀ᵐ ω ∂euclideanWienerLaw d, exitPair A W z ω = ballVal A W (startAt z ω) := by
  filter_upwards [hA.pathwise z hzD] with ω hpw
  obtain ⟨-, -, hAc, -⟩ := hpw
  simp only [exitPair, ballVal, clockAt_eq_of_continuous hAc]

/-- `µ_z` is `exitLaw` for `z ∈ D` (the clock read through `clockAt` agrees with `A` on continuous clocks). -/
theorem exitPairLaw_eq (hA : IsRevuzPCAF D μ A) {W : Set (Euc d)} (hW : IsOpen W) {z : Euc d} (hzD : z ∈ D) :
    exitPairLaw A W z = exitLaw A W z := by
  rw [exitPairLaw, Measure.map_congr (ae_exitPair_eq hA hzD W), exitLaw, bmLaw,
    Measure.map_map (measurable_ballVal hA.measurable hW) (measurable_startAt z)]
  rfl

/-- `E_z[g(B_T) e^{-λ A_T}]` is `ballExitLaplace` for `z ∈ D`. -/
theorem exitPairLaplace_eq (hA : IsRevuzPCAF D μ A) {W : Set (Euc d)} (hW : IsOpen W) {g : Euc d → ℝ}
    (hg : Continuous g) (lam : ℝ) {z : Euc d} (hzD : z ∈ D) :
    exitPairLaplace A W g lam z = ballExitLaplace A W g lam z := by
  rw [ballExitLaplace_eq_integral hA.measurable hW hg, exitPairLaplace]
  refine integral_congr_ae ?_
  filter_upwards [ae_exitPair_eq hA hzD W] with ω hω
  rw [hω]

/-- **Continuity of `z ↦ E_z[g(B_T) e^{-λ A_T}]` near the closed ball** (from (C4), Paper Cor 9.12, and the point masses
off the ball), for bounded continuous `g` and `λ ≥ 0`. -/
theorem tendsto_ballExitLaplace_of_mem_cthickening (hA : IsRevuzPCAF D μ A) {x₀ : Euc d} {R r₀ : ℝ}
    (hC4 : ExitLawContinuous A x₀ R) (hD : cthickening r₀ (closedBall x₀ R) ⊆ D) {g : Euc d → ℝ} (hg : Continuous g)
    {M : ℝ} (hgM : ∀ x, |g x| ≤ M) (lam : ℝ≥0) (zs : ℕ → Euc d) (z : Euc d)
    (hzs : ∀ k, zs k ∈ cthickening r₀ (closedBall x₀ R)) (hz : Tendsto zs atTop (𝓝 z)) :
    Tendsto (fun k => ballExitLaplace A (ball x₀ R) g lam (zs k)) atTop
      (𝓝 (ballExitLaplace A (ball x₀ R) g lam z)) := by
  have hcont : Continuous fun q : Euc d × ℝ≥0 => g q.1 * Real.exp (-lam * q.2) := by fun_prop
  have hbd : ∀ q : Euc d × ℝ≥0, ‖g q.1 * Real.exp (-lam * q.2)‖ ≤ M := fun q => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (-lam * q.2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [lam.coe_nonneg, q.2.coe_nonneg])
    calc |g q.1| * Real.exp (-lam * q.2) ≤ M * 1 :=
          mul_le_mul (hgM _) h1 (Real.exp_pos _).le ((abs_nonneg _).trans (hgM 0))
      _ = M := mul_one M
  let F : Euc d × ℝ≥0 →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup _ hcont M hbd
  exact tendsto_exitLaw_of_mem_cthickening hA hC4 hD zs z hzs hz F

end Exit

/-! ## Uniform continuity near the closed ball -/

section Uniform

variable {x₀ : Euc d} {R r₀ : ℝ}

/-- Uniform closeness of a real function that is sequentially continuous on `cthickening r₀ (closedBall x₀ R)`, at points of
`B_R(x₀)`. -/
theorem exists_pos_forall_abs_sub_le_of_seq (hr₀ : 0 < r₀) {u : Euc d → ℝ}
    (hu : ∀ (zs : ℕ → Euc d) (z : Euc d), (∀ k, zs k ∈ cthickening r₀ (closedBall x₀ R)) →
      Tendsto zs atTop (𝓝 z) → Tendsto (fun k => u (zs k)) atTop (𝓝 (u z))) :
    ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∀ y, ∀ z ∈ ball x₀ R, dist y z < ρ → |u y - u z| ≤ η := by
  intro η hη
  obtain ⟨ρ₁, hρ₁, hclose⟩ := exists_pos_forall_edist_lt_of_seq (isCompact_closedBall x₀ R).cthickening hu
    (ENNReal.ofReal_pos.2 hη)
  refine ⟨min ρ₁ r₀, lt_min hρ₁ hr₀, fun y z hz hyz => ?_⟩
  have hz' : z ∈ cthickening r₀ (closedBall x₀ R) := self_subset_cthickening _ (ball_subset_closedBall hz)
  have hy' : y ∈ cthickening r₀ (closedBall x₀ R) :=
    mem_cthickening_of_dist_le y z r₀ _ (ball_subset_closedBall hz) (hyz.le.trans (min_le_right _ _))
  have h := hclose y hy' z hz' (hyz.trans_le (min_le_left _ _))
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hη, Real.dist_eq] at h
  exact h.le

/-- Uniform closeness in the Lévy–Prokhorov distance of a family of probability measures that is sequentially weakly
continuous on `cthickening r₀ (closedBall x₀ R)`, at points of `B_R(x₀)`. -/
theorem exists_pos_forall_levyProkhorov_lt_of_seq (hr₀ : 0 < r₀) (ν : Euc d → ProbabilityMeasure (Euc d × ℝ≥0))
    (hν : ∀ (zs : ℕ → Euc d) (z : Euc d), (∀ k, zs k ∈ cthickening r₀ (closedBall x₀ R)) →
      Tendsto zs atTop (𝓝 z) → Tendsto (fun k => ν (zs k)) atTop (𝓝 (ν z))) :
    ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∀ y, ∀ z ∈ ball x₀ R, dist y z < ρ →
      levyProkhorovEDist (ν y : Measure (Euc d × ℝ≥0)) (ν z : Measure (Euc d × ℝ≥0)) < ENNReal.ofReal η := by
  intro η hη
  have hLP : Continuous (LevyProkhorov.ofMeasure (α := ProbabilityMeasure (Euc d × ℝ≥0))) :=
    LevyProkhorov.continuous_ofMeasure_probabilityMeasure
  obtain ⟨ρ₁, hρ₁, hclose⟩ := exists_pos_forall_edist_lt_of_seq (isCompact_closedBall x₀ R).cthickening
    (f := fun z => LevyProkhorov.ofMeasure (ν z))
    (fun zs z hzs hz => hLP.continuousAt.tendsto.comp (hν zs z hzs hz)) (ENNReal.ofReal_pos.2 hη)
  refine ⟨min ρ₁ r₀, lt_min hρ₁ hr₀, fun y z hz hyz => ?_⟩
  have hz' : z ∈ cthickening r₀ (closedBall x₀ R) := self_subset_cthickening _ (ball_subset_closedBall hz)
  have hy' : y ∈ cthickening r₀ (closedBall x₀ R) :=
    mem_cthickening_of_dist_le y z r₀ _ (ball_subset_closedBall hz) (hyz.le.trans (min_le_right _ _))
  have h := hclose y hy' z hz' (hyz.trans_le (min_le_left _ _))
  rwa [LevyProkhorov.edist_probabilityMeasure_def] at h

end Uniform

/-! ## From the vertices `v ∈ V_n[B]` to the starts `z^n`, `z ∈ B` -/

section ZForm

variable {x₀ : Euc d} {R : ℝ} {U D : Set (Euc d)} {G : ℕ → OrthogonalTiling d}

/-- **The `z`-form of a vertex statement** (real functionals). If `F n v → u(pos v)` uniformly over the vertices `v` of
`V_n[B]` (`B = B_R(x₀)`), `u` is uniformly continuous near `B` and `t = u` on `B`, then
`sup_{z ∈ B} |F_n(z^n) - t(z)| → 0` for the printed starts `z^n` (`ballStart`). The vertices are given as elements of any
index type `I n` with a map `ι n` to the vertices of `G n`. -/
theorem tendsto_iSup_ballStart_of_vertex (hS : Setup d x₀ R U D) (hG : IsTilingSequenceFor G D)
    (e : (n : ℕ) → (G n).V → ℕ) {I : ℕ → Type*} (ι : (n : ℕ) → I n → (G n).V) (F : (n : ℕ) → I n → ℝ)
    (u t : Euc d → ℝ) (htu : ∀ z ∈ ball x₀ R, t z = u z)
    (hu : ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∀ y, ∀ z ∈ ball x₀ R, dist y z < ρ → |u y - u z| ≤ η)
    (hF : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ v : I n, ι n v ∈ cellsMeeting (G n) (ball x₀ R) →
      |F n v - u ((G n).pos (ι n v))| ≤ η) :
    Tendsto (fun n => ⨆ z ∈ ball x₀ R, ⨆ (v : I n) (_ : ballStart (G n) (ball x₀ R) (e n) z = some (ι n v)),
      ENNReal.ofReal |F n v - t z|) atTop (𝓝 0) := by
  refine tendsto_zero_of_forall_eventually_le fun η hη => ?_
  obtain ⟨ρ, hρ, hclose⟩ := hu (η / 2) (by positivity)
  filter_upwards [hF (η / 2) (by positivity), eventually_ballStart hS hG e,
    hG.eventually_mesh_lt (ε := ρ / 2) (by positivity)] with n hn hstart hmesh
  refine iSup₂_le fun z hz => iSup₂_le fun v hv => ENNReal.ofReal_le_ofReal ?_
  obtain ⟨hvB, hvz⟩ := (hstart.2 z hz).2 _ hv
  have h₁ := hn v hvB
  have h₂ := hclose _ z hz (by linarith [hmesh.2])
  rw [htu z hz]
  calc |F n v - u z| ≤ |F n v - u ((G n).pos (ι n v))| + |u ((G n).pos (ι n v)) - u z| := abs_sub_le _ _ _
    _ ≤ η / 2 + η / 2 := add_le_add h₁ h₂
    _ = η := by ring

/-- **The `z`-form of a vertex statement** (laws, Lévy–Prokhorov distance). -/
theorem tendsto_iSup_ballStart_levyProkhorov_of_vertex (hS : Setup d x₀ R U D) (hG : IsTilingSequenceFor G D)
    (e : (n : ℕ) → (G n).V → ℕ) {I : ℕ → Type*} (ι : (n : ℕ) → I n → (G n).V)
    (β : (n : ℕ) → I n → Measure (Euc d × ℝ≥0)) (ν : Euc d → ProbabilityMeasure (Euc d × ℝ≥0))
    (τ : Euc d → Measure (Euc d × ℝ≥0)) (hτν : ∀ z ∈ ball x₀ R, τ z = ν z)
    (hν : ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∀ y, ∀ z ∈ ball x₀ R, dist y z < ρ →
      levyProkhorovEDist (ν y : Measure (Euc d × ℝ≥0)) (ν z : Measure (Euc d × ℝ≥0)) < ENNReal.ofReal η)
    (hβ : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ v : I n, ι n v ∈ cellsMeeting (G n) (ball x₀ R) →
      levyProkhorovEDist (β n v) (ν ((G n).pos (ι n v)) : Measure (Euc d × ℝ≥0)) ≤ ENNReal.ofReal η) :
    Tendsto (fun n => ⨆ z ∈ ball x₀ R, ⨆ (v : I n) (_ : ballStart (G n) (ball x₀ R) (e n) z = some (ι n v)),
      levyProkhorovEDist (β n v) (τ z)) atTop (𝓝 0) := by
  refine tendsto_zero_of_forall_eventually_le fun η hη => ?_
  obtain ⟨ρ, hρ, hclose⟩ := hν (η / 2) (by positivity)
  filter_upwards [hβ (η / 2) (by positivity), eventually_ballStart hS hG e,
    hG.eventually_mesh_lt (ε := ρ / 2) (by positivity)] with n hn hstart hmesh
  refine iSup₂_le fun z hz => iSup₂_le fun v hv => ?_
  obtain ⟨hvB, hvz⟩ := (hstart.2 z hz).2 _ hv
  have h₁ := hn v hvB
  have h₂ := (hclose _ z hz (by linarith [hmesh.2])).le
  rw [hτν z hz]
  calc levyProkhorovEDist (β n v) (ν z : Measure (Euc d × ℝ≥0))
      ≤ levyProkhorovEDist (β n v) (ν ((G n).pos (ι n v)) : Measure (Euc d × ℝ≥0)) +
          levyProkhorovEDist (ν ((G n).pos (ι n v)) : Measure (Euc d × ℝ≥0)) (ν z : Measure (Euc d × ℝ≥0)) :=
        levyProkhorovEDist_triangle _ _ _
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add h₁ h₂
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

end ZForm

end ParameterizedWalk.Revised.S6
