import ParameterizedWalk.Revised.S6Printed
import ParameterizedWalk.Revised.PDEProblems
import ParameterizedWalk.Joint.DirichletBall
import ParameterizedWalk.LInfty.EnergyBridge

/-!
# Propositions 6.2, 6.5, Lemma 6.6 and Corollary 6.7 in the printed form (packet PW2-S6)

Revised paper of 7 Dec 2026, §6 (PDF pp. 39–41), for a general ball `B = B_R(x₀)` in place of `B_1(0)` (Remark 6.1). The
printed equations are the predicates

* `Eq61`: (6.1) `lim_n sup_{z ∈ B} d^Pr(µ^n_z, µ_z) = 0`;
* `Eq62`: (6.2) `lim_n inf_{v ∈ V_n[B]} P_v[X^n_t ∈ B_{d_n+R}(x₀) for all 0 ≤ t ≤ S^n with X^n_t ≠ ∞] = 1`;
* `Eq63`: (6.3) `lim_n sup_{z ∈ B} |E_{z^n}[g(X^n_{S^n}) e^{-λS^n}] - E_z[g(B_T) e^{-λA_T}]| = 0`;
* `Eq65`: (6.5) `lim_n sup_{z ∈ B} |u_n(z^n) - u(z)| = 0`, `u(z) = E_z[g(B_T) e^{-λA_T}]`;
* `Eq612`: (6.12) `lim_n sup_{z ∈ B} |E_{z^n}[e^{-λT^n}] - E_z[e^{-λA_T}]| = 0`;

and the theorems

* `exists_eq61_eq62_eq63`: Propositions 6.2 and 6.5 together (one choice of `δ_n, d_n` serves both);
* `eq612`: Corollary 6.7;
* `extendCells_eq_of_isPrintedMinimizer`, `isPrintedMinimizer_restrict`: the printed minimizer (6.4) on `V̄_n[B]` is the
  restriction of the minimizer on the reference graph `V̄_n[U]` with boundary `∂V_n[B]` (decoupling, Paper Lemma 6.C(c));
* `lemma66`: Lemma 6.6.

All of them are derived from the vertex forms of the old project (`exists_jointConvergence`,
`eventually_abs_walkSample_sub_ballExitLaplace_le`, `eventually_abs_ballMinimizer_sub_le`,
`eventually_abs_integral_laplaceTop_sub_le`) through `S6Printed.lean`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal ContDiff

namespace ParameterizedWalk.Revised.S6

open BouRabeeGwynne ParameterizedWalk ReflectedWalk

variable {d : ℕ}

/-! ## The printed equations -/

section Equations

variable (G : ℕ → OrthogonalTiling d) (U : Set (Euc d)) (x₀ : Euc d) (R : ℝ) (e : (n : ℕ) → (G n).V → ℕ)
  (𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) U)) (A : BrownianPath d → ℝ≥0 → ℝ≥0)

/-- **(6.1)** for `B = B_R(x₀)`: `lim_n sup_{z ∈ B} d^Pr(µ^n_z, µ_z) = 0`, where `µ^n_z` is the law of `(X^n_{S^n}, S^n)`
(`samplePair`) under `P_{z^n}` (`z^n` the printed start, `ballStart`), `S^n = δ_n⌈T^n/δ_n⌉`, `T^n` the hitting time of
`∂V_n[B]`, and `µ_z` the law of `(B_T, A_T)` from `z` (`exitPairLaw`); `d^Pr` is the Lévy–Prokhorov distance on
`ℝ^d × [0, ∞)` (product metric), in `[0, ∞]`. -/
def Eq61 (δ : ℕ → ℝ≥0) : Prop :=
  Tendsto (fun n => ⨆ z ∈ ball x₀ R, ⨆ (v : closedCellsMeeting (G n) U)
      (_ : ballStart (G n) (ball x₀ R) (e n) z = some (v : (G n).V)),
      levyProkhorovEDist (((𝓧 n).P v).map fun ζ => samplePair (fun w : closedCellsMeeting (G n) U => (G n).pos w)
        (ballBoundary (G n) U (ball x₀ R)) (δ n) ((𝓧 n).trajectory ζ)) (exitPairLaw A (ball x₀ R) z)) atTop (𝓝 0)

/-- **(6.2)** for `B = B_R(x₀)`: `lim_n inf_{v ∈ V_n[B]} P_v[X^n_t ∈ B_{d_n + R}(x₀) for all 0 ≤ t ≤ S^n with X^n_t ≠ ∞] = 1`
(the probability of the possibly non-measurable event is its outer measure). -/
def Eq62 (δ : ℕ → ℝ≥0) (dn : ℕ → ℝ) : Prop :=
  Tendsto (fun n => ⨅ v ∈ ballCells (G n) U (ball x₀ R), (𝓧 n).P v {ζ | ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ samplingTime (ballBoundary (G n) U (ball x₀ R)) (δ n) ((𝓧 n).trajectory ζ) →
      ∀ y, (𝓧 n).trajectory ζ t = some y → (G n).pos y ∈ ball x₀ (dn n + R)}) atTop (𝓝 1)

/-- **(6.3)** for `B = B_R(x₀)`, `g` and `λ ≥ 0`:
`lim_n sup_{z ∈ B} |E_{z^n}[g(X^n_{S^n}) e^{-λS^n}] - E_z[g(B_T) e^{-λA_T}]| = 0` (supremum in `[0, ∞]`). -/
def Eq63 (δ : ℕ → ℝ≥0) (g : Euc d → ℝ) (lam : ℝ≥0) : Prop :=
  Tendsto (fun n => ⨆ z ∈ ball x₀ R, ⨆ (v : closedCellsMeeting (G n) U)
      (_ : ballStart (G n) (ball x₀ R) (e n) z = some (v : (G n).V)),
      ENNReal.ofReal |∫ ζ, g (samplePair (fun w : closedCellsMeeting (G n) U => (G n).pos w)
          (ballBoundary (G n) U (ball x₀ R)) (δ n) ((𝓧 n).trajectory ζ)).1 *
          Real.exp (-lam * (samplePair (fun w : closedCellsMeeting (G n) U => (G n).pos w)
            (ballBoundary (G n) U (ball x₀ R)) (δ n) ((𝓧 n).trajectory ζ)).2) ∂(𝓧 n).P v -
        exitPairLaplace A (ball x₀ R) g lam z|) atTop (𝓝 0)

/-- **(6.12)** for `B = B_R(x₀)` and `λ ≥ 0`: `lim_n sup_{z ∈ B} |E_{z^n}[e^{-λT^n}] - E_z[e^{-λA_T}]| = 0` (`e^{-λT^n}` is
`laplaceTop`, `T^n` being `[0, ∞]`-valued and a.s. finite). -/
def Eq612 (lam : ℝ≥0) : Prop :=
  Tendsto (fun n => ⨆ z ∈ ball x₀ R, ⨆ (v : closedCellsMeeting (G n) U)
      (_ : ballStart (G n) (ball x₀ R) (e n) z = some (v : (G n).V)),
      ENNReal.ofReal |∫ ζ, laplaceTop lam (hitT (ballBoundary (G n) U (ball x₀ R)) ((𝓧 n).trajectory ζ)) ∂(𝓧 n).P v -
        exitPairLaplace A (ball x₀ R) (fun _ => 1) lam z|) atTop (𝓝 0)

end Equations

/-- **(6.5)** for `B = B_R(x₀)`: `lim_n sup_{z ∈ B} |u_n(z^n) - u(z)| = 0`, `u(z) = E_z[g(B_T) e^{-λA_T}]`, for functions
`u_n : V̄_n[B] → ℝ`. -/
def Eq65 (G : ℕ → OrthogonalTiling d) (x₀ : Euc d) (R : ℝ) (e : (n : ℕ) → (G n).V → ℕ)
    (A : BrownianPath d → ℝ≥0 → ℝ≥0) (u : (n : ℕ) → closedCellsMeeting (G n) (ball x₀ R) → ℝ) (g : Euc d → ℝ)
    (lam : ℝ≥0) : Prop :=
  Tendsto (fun n => ⨆ z ∈ ball x₀ R, ⨆ (v : closedCellsMeeting (G n) (ball x₀ R))
      (_ : ballStart (G n) (ball x₀ R) (e n) z = some (v : (G n).V)),
      ENNReal.ofReal |u n v - exitPairLaplace A (ball x₀ R) g lam z|) atTop (𝓝 0)

/-! ## Uniform continuity of the exit functional and laws -/

section Continuity

variable {x₀ : Euc d} {R : ℝ} {U D : Set (Euc d)} {μ : Measure (Euc d)} {A : BrownianPath d → ℝ≥0 → ℝ≥0}

/-- Uniform continuity of `z ↦ E_z[g(B_T) e^{-λA_T}]` near the ball, for bounded continuous `g`. -/
theorem uniform_ballExitLaplace (hS : Setup d x₀ R U D) (hA : IsRevuzPCAF D μ A) (hC4 : ExitLawContinuous A x₀ R)
    {g : Euc d → ℝ} (hg : Continuous g) {M : ℝ} (hgM : ∀ x, |g x| ≤ M) (lam : ℝ≥0) :
    ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∀ y, ∀ z ∈ ball x₀ R, dist y z < ρ →
      |ballExitLaplace A (ball x₀ R) g lam y - ballExitLaplace A (ball x₀ R) g lam z| ≤ η := by
  obtain ⟨r₀, hr₀, hr₀U⟩ := hS.exists_cthickening_subset
  exact exists_pos_forall_abs_sub_le_of_seq hr₀ fun zs z hzs hz =>
    tendsto_ballExitLaplace_of_mem_cthickening hA hC4 (hr₀U.trans hS.U_subset_D) hg hgM lam zs z hzs hz

/-- Uniform continuity of `z ↦ µ_z` near the ball, in the Lévy–Prokhorov distance. -/
theorem uniform_exitLaw (hS : Setup d x₀ R U D) (hA : IsRevuzPCAF D μ A) (hC4 : ExitLawContinuous A x₀ R) :
    ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∀ y, ∀ z ∈ ball x₀ R, dist y z < ρ →
      levyProkhorovEDist (exitLaw A (ball x₀ R) y) (exitLaw A (ball x₀ R) z) < ENNReal.ofReal η := by
  obtain ⟨r₀, hr₀, hr₀U⟩ := hS.exists_cthickening_subset
  have h := exists_pos_forall_levyProkhorov_lt_of_seq hr₀
    (fun z => (⟨exitLaw A (ball x₀ R) z, isProbabilityMeasure_exitLaw hA.measurable isOpen_ball z⟩ :
      ProbabilityMeasure (Euc d × ℝ≥0)))
    (fun zs z hzs hz => by
      have hw := tendsto_exitLaw_of_mem_cthickening hA hC4 (hr₀U.trans hS.U_subset_D) zs z hzs hz
      have : ∀ k, IsProbabilityMeasure ((bmLaw (zs k)).map (ballVal A (ball x₀ R))) := fun k =>
        isProbabilityMeasure_exitLaw hA.measurable isOpen_ball (zs k)
      have : IsProbabilityMeasure ((bmLaw z).map (ballVal A (ball x₀ R))) :=
        isProbabilityMeasure_exitLaw hA.measurable isOpen_ball z
      exact hw.tendsto_probabilityMeasure)
  exact h

end Continuity

/-! ## Propositions 6.2 and 6.5 -/

section Joint

variable {x₀ : Euc d} {R : ℝ} {U D : Set (Euc d)} {μ : Measure (Euc d)} {A : BrownianPath d → ℝ≥0 → ℝ≥0}
  {G : ℕ → OrthogonalTiling d}

/-- Eventually `V_n[B]` is non-empty (it contains `x₀`'s start). -/
theorem eventually_ballCells_nonempty (hS : Setup d x₀ R U D) (hG : IsTilingSequenceFor G D) :
    ∀ᶠ n in atTop, (ballCells (G n) U (ball x₀ R)).Nonempty := by
  filter_upwards [eventually_ballStart hS hG (fun _ _ => 0)] with n hn
  obtain ⟨v, hv⟩ := (hn.2 x₀ (mem_ball_self hS.radius_pos)).1
  have hvB := ((hn.2 x₀ (mem_ball_self hS.radius_pos)).2 v hv).1
  exact ⟨⟨v, Or.inl (cellsMeeting_mono (G n) hS.ball_subset_U hvB)⟩, hvB⟩

/-- **(6.2) from the thickening form** (`eventually_measure_leaves_thickening_le`): if the bad event "a vertex visited up to
`S^n` lies outside the `ρ_n`-neighbourhood of `B`" has small probability uniformly in `v ∈ V_n[B]`, then (6.2) holds with
`d_n = ρ_n`. -/
theorem eq62_of_thickening (hS : Setup d x₀ R U D) (hG : IsTilingSequenceFor G D)
    (𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) U)) (δ : ℕ → ℝ≥0) (dn : ℕ → ℝ)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ v ∈ ballCells (G n) U (ball x₀ R),
      (𝓧 n).P v {ζ | ∃ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ samplingTime (ballBoundary (G n) U (ball x₀ R)) (δ n)
        ((𝓧 n).trajectory ζ) ∧ ∃ y, (𝓧 n).trajectory ζ t = some y ∧ (G n).pos y ∉ thickening (dn n) (ball x₀ R)} ≤ ε) :
    Eq62 G U x₀ R 𝓧 δ dn := by
  set good : (n : ℕ) → closedCellsMeeting (G n) U → Set (𝓧 n).Ω := fun n v => {ζ | ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ samplingTime (ballBoundary (G n) U (ball x₀ R)) (δ n) ((𝓧 n).trajectory ζ) →
      ∀ y, (𝓧 n).trajectory ζ t = some y → (G n).pos y ∈ ball x₀ (dn n + R)} with hgood
  set bad : (n : ℕ) → Set (𝓧 n).Ω := fun n => {ζ | ∃ t : ℝ≥0, (t : WithTop ℝ≥0) ≤
      samplingTime (ballBoundary (G n) U (ball x₀ R)) (δ n) ((𝓧 n).trajectory ζ) ∧
      ∃ y, (𝓧 n).trajectory ζ t = some y ∧ (G n).pos y ∉ thickening (dn n) (ball x₀ R)} with hbad
  have hcompl : ∀ n v, (good n v)ᶜ ⊆ bad n := by
    intro n v ζ hζ
    simp only [hgood, mem_compl_iff, mem_ofPred_eq, not_forall] at hζ
    obtain ⟨t, ht, y, hy, hyB⟩ := hζ
    exact ⟨t, ht, y, hy, fun hth => hyB (thickening_ball _ _ _ hth)⟩
  have hlow : ∀ n v, 1 - (𝓧 n).P v (bad n) ≤ (𝓧 n).P v (good n v) := by
    intro n v
    have h1 : (1 : ℝ≥0∞) ≤ (𝓧 n).P v (good n v) + (𝓧 n).P v (bad n) := by
      calc (1 : ℝ≥0∞) = (𝓧 n).P v univ := (measure_univ).symm
        _ ≤ (𝓧 n).P v (good n v ∪ (good n v)ᶜ) := by rw [union_compl_self]
        _ ≤ (𝓧 n).P v (good n v) + (𝓧 n).P v (good n v)ᶜ := measure_union_le _ _
        _ ≤ (𝓧 n).P v (good n v) + (𝓧 n).P v (bad n) := add_le_add le_rfl (measure_mono (hcompl n v))
    exact tsub_le_iff_right.2 h1
  change Tendsto (fun n => ⨅ v ∈ ballCells (G n) U (ball x₀ R), (𝓧 n).P v (good n v)) atTop (𝓝 1)
  set b : ℕ → ℝ≥0∞ := fun n => ⨆ v ∈ ballCells (G n) U (ball x₀ R), (𝓧 n).P v (bad n) with hb
  have hb0 : Tendsto b atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    filter_upwards [h ε hε] with n hn
    exact iSup₂_le hn
  have hlim : Tendsto (fun n => 1 - b n) atTop (𝓝 1) := by
    have := ENNReal.Tendsto.sub tendsto_const_nhds hb0 (Or.inl ENNReal.one_ne_top)
    rwa [tsub_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · exact Eventually.of_forall fun n => le_iInf₂ fun v hv =>
      (tsub_le_tsub_left (le_iSup₂ (f := fun v (_ : v ∈ ballCells (G n) U (ball x₀ R)) => (𝓧 n).P v (bad n)) v hv)
        1).trans (hlow n v)
  · filter_upwards [eventually_ballCells_nonempty hS hG] with n hn
    obtain ⟨v, hv⟩ := hn
    exact (iInf₂_le v hv).trans prob_le_one

/-- A smooth function agrees with a smooth compactly supported one on the closed `1`-neighbourhood of a bounded set. -/
theorem exists_smooth_compactSupport_eqOn {g : Euc d → ℝ} (hg : ContDiff ℝ ∞ g) {S : Set (Euc d)}
    (hSb : Bornology.IsBounded S) :
    ∃ g' : Euc d → ℝ, ContDiff ℝ ∞ g' ∧ HasCompactSupport g' ∧ ∀ x ∈ cthickening 1 S, g' x = g x := by
  obtain ⟨χ, hχ, hχc, hχ1⟩ := exists_smooth_eq_one hSb
  refine ⟨fun x => χ x * g x, hχ.mul hg, hχc.mul_right, fun x hx => ?_⟩
  simp [hχ1 x hx]

/-- The mesh tends to `0` as a real sequence. -/
theorem tendsto_mesh_toReal (hG : IsTilingSequenceFor G D) : Tendsto (fun n => (G n).mesh.toReal) atTop (𝓝 0) := by
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (show Tendsto (fun n => (G n).mesh) atTop (𝓝 0) from hG.mesh)
  rwa [ENNReal.toReal_zero] at this

/-- **Propositions 6.2 and 6.5** for the ball `B = B_R(x₀)`, in the printed form: for every walk family `X^n` on
`(V̄_n[U], Ē_n[U])` (for large `n`) there are `δ_n > 0`, `δ_n → 0` and `d_n → 0` with (6.1), (6.2), and (6.3) for every
`g ∈ C^∞(ℝ^d)` and `λ ≥ 0`. From `exists_jointConvergence` (vertex forms of (6.1), (6.2), the window bound (6.2′)),
`eventually_abs_walkSample_sub_ballExitLaplace_le` (vertex form of (6.3), for `g` cut off outside a ball containing the
reference graphs), and the passage to the starts `z^n` (`S6Printed.lean`). -/
theorem exists_eq61_eq62_eq63 (hS : Setup d x₀ R U D) (hμ : IsAdmissible D μ) (hG : IsTilingSequenceFor G D)
    (hcase : CaseHyp G D μ) (hA : IsRevuzPCAF D μ A) (e : (n : ℕ) → (G n).V → ℕ)
    (𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) U))
    (h𝓧 : ∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) U μ (𝓧 n)) :
    ∃ (δ : ℕ → ℝ≥0) (dn : ℕ → ℝ), (∀ n, 0 < δ n) ∧ Tendsto δ atTop (𝓝 0) ∧ Tendsto dn atTop (𝓝 0) ∧
      Eq61 G U x₀ R e 𝓧 A δ ∧ Eq62 G U x₀ R 𝓧 δ dn ∧
      ∀ g : Euc d → ℝ, ContDiff ℝ ∞ g → ∀ lam : ℝ≥0, Eq63 G U x₀ R e 𝓧 A δ g lam := by
  obtain ⟨δd, Cd, α, hμD, -, hdec, hL, hC1, hC2, hC3, hC4, hcase'⟩ := hS.inputs hμ hG hcase hA
  have hd := hS.two_le
  have hDo := hS.isOpen_D
  have hBD := hS.closure_ball_subset_D
  have hBU := hS.ball_subset_U
  have hC4B : ExitLawContinuous A x₀ R := hC4 x₀ R hS.radius_pos (by
    rw [← closure_ball x₀ hS.radius_pos.ne']
    exact hBD)
  obtain ⟨δ, w, hδpos, hδ, hwpos, hw, hall⟩ := exists_jointConvergence hG hd hDo hS.bounded_D hS.isOpen_U
    hS.isConnected_U hS.bounded_U hS.closure_U_subset hμD hdec hA hL hC1 hC2 hC3 𝓧 h𝓧 (ι := Unit) (fun _ => x₀)
    (fun _ => R) (fun _ => hS.radius_pos) (fun _ => hS.closure_ball_subset) (fun _ => hC4B) hcase'
  obtain ⟨h61, h62, h62'⟩ := hall ()
  have hbdne := hG.eventually_ballBoundary_nonempty hd hDo hS.radius_pos hBD hBU
  refine ⟨δ, fun n => (G n).mesh.toReal + 2 * w n, hδpos, hδ, ?_, ?_, eq62_of_thickening hS hG 𝓧 δ _ h62, ?_⟩
  · simpa using (tendsto_mesh_toReal hG).add (hw.const_mul 2)
  · -- (6.1)
    refine tendsto_iSup_ballStart_levyProkhorov_of_vertex hS hG e (I := fun n => closedCellsMeeting (G n) U)
      (fun n v => (v : (G n).V)) _
      (fun z => (⟨exitLaw A (ball x₀ R) z, isProbabilityMeasure_exitLaw hA.measurable isOpen_ball z⟩ :
        ProbabilityMeasure (Euc d × ℝ≥0))) _
      (fun z hz => exitPairLaw_eq hA isOpen_ball (hS.ball_subset_D hz)) (uniform_exitLaw hS hA hC4B) ?_
    intro η hη
    filter_upwards [h61 η hη, h𝓧, hbdne] with n hn hX hbn v hv
    obtain ⟨hmin, hrw⟩ := hX
    have hv' : v ∈ ballCells (G n) U (ball x₀ R) := hv
    rw [map_samplePair_eq hrw _ hbn (hδpos n) (notMem_ballBoundary_of_mem hv')]
    exact hn v hv'
  · -- (6.3)
    intro g hg lam
    have hSb : Bornology.IsBounded (insert (0 : Euc d) U) := hS.bounded_U.insert 0
    obtain ⟨g', hg', hg'c, hg'eq⟩ := exists_smooth_compactSupport_eqOn hg hSb
    obtain ⟨L, M, hL0, hM, hgL, hgM⟩ := exists_lipschitz_bound_of_contDiff hg' hg'c
    have hUS : U ⊆ cthickening 1 (insert (0 : Euc d) U) :=
      (subset_insert _ _).trans (self_subset_cthickening _)
    have h63 := eventually_abs_walkSample_sub_ballExitLaplace_le hG hd hDo hS.bounded_D hS.isOpen_U hS.isConnected_U
      hS.bounded_U hS.closure_U_subset hμD hdec hL hC1 hC2 𝓧 h𝓧 hS.radius_pos hS.closure_ball_subset δ hδpos hδ w
      (fun n => (hwpos n).le) hw h62' hg' hg'c lam
    refine tendsto_iSup_ballStart_of_vertex hS hG e (I := fun n => closedCellsMeeting (G n) U)
      (fun n v => (v : (G n).V)) _ (ballExitLaplace A (ball x₀ R) g' lam) _ (fun z hz => ?_)
      (uniform_ballExitLaplace hS hA hC4B hg'.continuous (fun x => hgM x) lam) ?_
    · rw [exitPairLaplace_eq hA isOpen_ball hg.continuous lam (hS.ball_subset_D hz)]
      refine ballExitLaplace_congr hA.measurable isOpen_ball lam z fun x hx => (hg'eq x ?_).symm
      rcases hx with hx | hx
      · exact hUS (hS.closure_ball_subset hx)
      · rw [mem_singleton_iff] at hx
        exact hUS (hBU (hx ▸ hz))
    · intro η hη
      filter_upwards [h63 η hη, h𝓧, hbdne, hG.eventually_mesh_lt (ε := 1 / 2) (by norm_num)] with n hn hX hbn hmesh
        v hv
      obtain ⟨hmin, hrw⟩ := hX
      have hv' : v ∈ ballCells (G n) U (ball x₀ R) := hv
      -- `g = g'` at every value of the first coordinate
      have hpos : ∀ y : closedCellsMeeting (G n) U, (G n).pos y ∈ cthickening 1 (insert (0 : Euc d) U) := by
        intro y
        obtain ⟨x, hx, hxy⟩ := exists_dist_le_two_mesh_of_mem_closedCellsMeeting (G n) y.2 hmesh.1
          (interior_subset ((G n).pos_mem_interior y))
        exact mem_cthickening_of_dist_le _ x 1 _ (mem_insert_of_mem _ hx) (by linarith [hmesh.2])
      have hfst : ∀ ζ, g (samplePair (fun w : closedCellsMeeting (G n) U => (G n).pos w)
          (ballBoundary (G n) U (ball x₀ R)) (δ n) ((𝓧 n).trajectory ζ)).1 =
          g' (samplePair (fun w : closedCellsMeeting (G n) U => (G n).pos w)
            (ballBoundary (G n) U (ball x₀ R)) (δ n) ((𝓧 n).trajectory ζ)).1 := by
        intro ζ
        simp only [samplePair]
        cases (𝓧 n).trajectory ζ (sampleTime (ballBoundary (G n) U (ball x₀ R)) (δ n) ((𝓧 n).trajectory ζ)) with
        | none => exact (hg'eq 0 (self_subset_cthickening _ (mem_insert _ _))).symm
        | some y => exact (hg'eq _ (hpos y)).symm
      have hF : Continuous fun q : Euc d × ℝ≥0 => g' q.1 * Real.exp (-lam * q.2) := by
        have := hg'.continuous
        fun_prop
      simp_rw [hfst]
      rw [integral_samplePair_eq hrw _ hbn (hδpos n) (notMem_ballBoundary_of_mem hv') hF]
      exact hn v hv'

/-- **Corollary 6.7** for the ball `B = B_R(x₀)`: (6.12) for every `λ ≥ 0`. From `eventually_abs_integral_laplaceTop_sub_le`
(vertex form) and the passage to the starts `z^n`. -/
theorem eq612 (hS : Setup d x₀ R U D) (hμ : IsAdmissible D μ) (hG : IsTilingSequenceFor G D) (hcase : CaseHyp G D μ)
    (hA : IsRevuzPCAF D μ A) (e : (n : ℕ) → (G n).V → ℕ) (𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) U))
    (h𝓧 : ∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) U μ (𝓧 n)) (lam : ℝ≥0) :
    Eq612 G U x₀ R e 𝓧 A lam := by
  obtain ⟨δd, Cd, α, hμD, -, hdec, hL, hC1, hC2, -, hC4, -⟩ := hS.inputs hμ hG hcase hA
  have hC4B : ExitLawContinuous A x₀ R := hC4 x₀ R hS.radius_pos (by
    rw [← closure_ball x₀ hS.radius_pos.ne']
    exact hS.closure_ball_subset_D)
  have h67 := eventually_abs_integral_laplaceTop_sub_le hG hS.two_le hS.isOpen_D hS.bounded_D hS.isOpen_U
    hS.isConnected_U hS.bounded_U hS.closure_U_subset hμD hdec hA hL hC1 hC2 hS.radius_pos hS.closure_ball_subset 𝓧
    h𝓧 lam
  refine tendsto_iSup_ballStart_of_vertex hS hG e (I := fun n => closedCellsMeeting (G n) U)
    (fun n v => (v : (G n).V)) _ (ballExitLaplace A (ball x₀ R) (fun _ => 1) lam) _
    (fun z hz => exitPairLaplace_eq hA isOpen_ball continuous_const lam (hS.ball_subset_D hz))
    (uniform_ballExitLaplace hS hA hC4B continuous_const (M := 1) (fun x => by simp) lam) ?_
  intro η hη
  filter_upwards [h67 η hη] with n hn v hv
  exact hn v hv

end Joint

/-! ## Lemma 6.6 -/

section Minimizer

variable {T : OrthogonalTiling d} (hfin : GraphLocallyFinite T) {U B : Set (Euc d)} {μ : Measure (Euc d)} {lam : ℝ≥0}
  {g : Euc d → ℝ}

/-- The killing `λ µ(P_v)` of the printed energy (6.4) is the killing of the outer problem. -/
lemma cellKilling_smul (lam : ℝ≥0) (μ : Measure (Euc d)) :
    cellKilling T ((lam : ℝ≥0∞) • μ) = fun x => lam * (μ (T.cell x).carrier).toNNReal := by
  funext x
  simp [cellKilling, Measure.smul_apply, ENNReal.toNNReal_mul]

include hfin in
/-- The minimiser of the outer problem (reference graph `V̄[U]`, boundary `∂V[B]`, killing `λ µ(P_v)`, data `g`), extended by
`0`, minimises the printed energy (6.4) of `V̄[B]` with data `g` on `∂V[B]`, in the cell form. -/
theorem isCellMinimizer_of_outer (hBU : B ⊆ U) {w : closedCellsMeeting T U → ℝ}
    (hw : IsKilledMinimizer (refGraph T hfin U) (fun v => lam * refKilling T U μ v) (ballBoundary T U B)
      (fun v => g (T.pos v)) w) :
    IsCellMinimizer T hfin (fun x => lam * (μ (T.cell x).carrier).toNNReal) (cellsMeeting T B)
      (fun x => g (T.pos x)) (ParameterizedWalk.extendCells T U w) := by
  have hAU : cellsMeeting T B ⊆ cellsMeeting T U := cellsMeeting_mono T hBU
  have hcw := IsKilledMinimizer.isCellMinimizer_extend (b := fun x => lam * (μ (T.cell x).carrier).toNNReal) hAU
    (B := ballBoundary T U B) (fun v hv => hv.1) hw
  have hbdry : ∀ x ∈ T.vertexBoundary (cellsMeeting T B), ParameterizedWalk.extendCells T U w x = g (T.pos x) := by
    intro x hx
    obtain ⟨-, y, hy, hadj⟩ := id hx
    have hxU : x ∈ closedCellsMeeting T U := mem_closedCellsMeeting_of_adj T (hAU hy) hadj
    rw [show x = ((⟨x, hxU⟩ : closedCellsMeeting T U) : T.V) from rfl, ParameterizedWalk.extendCells_coe]
    exact hw.eqOn (show (⟨x, hxU⟩ : closedCellsMeeting T U) ∈ ballBoundary T U B from hx)
  exact ⟨hbdry, hcw.lt_top, fun f hf => hcw.le f fun v hv => (hf v hv).trans (hbdry v hv).symm⟩

include hfin in
/-- **The printed minimiser (6.4) is the restriction of the outer minimiser** (the decoupling of the proof of Corollary 6.7,
Paper Lemma 6.C(c)): if `u : V̄[B] → ℝ` minimises `∑_{Ē[B]} a ∇f² + ∑_{V[B]} λ µ(P_v) f²` with `f = g` on `∂V[B]`
(`Revised.IsPrintedMinimizer` for the measure `λ µ`), and `w` is the outer minimiser, then `u = w` on `V̄[B]`. -/
theorem extendCells_eq_of_isPrintedMinimizer (hBU : B ⊆ U)
    (hμB : ∀ v ∈ cellsMeeting T B, μ (T.cell v).carrier ≠ ⊤) (hacc : CellsAccessible T (cellsMeeting T B))
    {w : closedCellsMeeting T U → ℝ}
    (hw : IsKilledMinimizer (refGraph T hfin U) (fun v => lam * refKilling T U μ v) (ballBoundary T U B)
      (fun v => g (T.pos v)) w)
    {u : closedCellsMeeting T B → ℝ} (hu : Revised.IsPrintedMinimizer ((lam : ℝ≥0∞) • μ) g u) :
    ∀ x ∈ closedCellsMeeting T B, Revised.extendCells T B u x = ParameterizedWalk.extendCells T U w x := by
  have hcw := isCellMinimizer_of_outer hfin hBU hw
  have hμ' : ∀ v ∈ cellsMeeting T B, ((lam : ℝ≥0∞) • μ) (T.cell v).carrier ≠ ⊤ := fun v hv => by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (hμB v hv)
  have hfin₀ : discreteEnergy T B ((lam : ℝ≥0∞) • μ) (ParameterizedWalk.extendCells T U w) < ⊤ := by
    rw [discreteEnergy_eq_cellEnergy hfin hμ', cellKilling_smul]
    exact hcw.lt_top
  have hd := hu.isDiscreteEnergyMinimizer (f₀ := ParameterizedWalk.extendCells T U w)
    (fun v hv => hcw.boundary v hv) hfin₀
  have hcu := (isDiscreteEnergyMinimizer_iff_isCellMinimizer hfin hμ').1 hd
  rw [cellKilling_smul] at hcu
  intro x hx
  have := IsCellMinimizer.abs_sub_le hacc hcu hcw le_rfl (fun v _ => by simp) hx
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

include hfin in
/-- **Existence of the printed minimiser (6.4)**: the restriction of the outer minimiser to `V̄[B]`. -/
theorem isPrintedMinimizer_restrict (hBU : B ⊆ U) (hμB : ∀ v ∈ cellsMeeting T B, μ (T.cell v).carrier ≠ ⊤)
    {w : closedCellsMeeting T U → ℝ}
    (hw : IsKilledMinimizer (refGraph T hfin U) (fun v => lam * refKilling T U μ v) (ballBoundary T U B)
      (fun v => g (T.pos v)) w) :
    Revised.IsPrintedMinimizer ((lam : ℝ≥0∞) • μ) g
      (fun v : closedCellsMeeting T B => ParameterizedWalk.extendCells T U w v) := by
  have hcw := isCellMinimizer_of_outer hfin hBU hw
  have hμ' : ∀ v ∈ cellsMeeting T B, ((lam : ℝ≥0∞) • μ) (T.cell v).carrier ≠ ⊤ := fun v hv => by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (hμB v hv)
  rw [← cellKilling_smul] at hcw
  exact Revised.isPrintedMinimizer_of_isDiscreteEnergyMinimizer
    ((isDiscreteEnergyMinimizer_iff_isCellMinimizer hfin hμ').2 hcw)

end Minimizer

section Lemma66

variable {x₀ : Euc d} {R : ℝ} {U D : Set (Euc d)} {μ : Measure (Euc d)} {A : BrownianPath d → ℝ≥0 → ℝ≥0}
  {G : ℕ → OrthogonalTiling d}

/-- Eventually `V_n[B]` has accessible boundary (every non-empty subset has a non-empty vertex boundary). -/
theorem eventually_cellsAccessible (hS : Setup d x₀ R U D) (hG : IsTilingSequenceFor G D) :
    ∀ᶠ n in atTop, CellsAccessible (G n) (cellsMeeting (G n) (ball x₀ R)) := by
  filter_upwards [hG.eventually_cell_subset hS.isOpen_D hS.bounded_U hS.closure_U_subset] with n hn
  intro S hSA hne
  exact ParameterizedWalk.vertexBoundary_nonempty (G n) hS.two_le (hG.covers n).2 hS.isOpen_D (hG.covers n).1 hne
    (fun v hv => hn v (Or.inl (cellsMeeting_mono (G n) hS.ball_subset_U (hSA hv))))
    ((hG.bounded n).subset (iUnion₂_subset fun v _ => subset_iUnion (fun v => ((G n).cell v).carrier) v))

/-- **Lemma 6.6** for the ball `B = B_R(x₀)`, in the printed form: for `λ ≥ 0` and `g ∈ C_c^∞(ℝ^d)`, minimisers
`u_n : V̄_n[B] → ℝ` of (6.4) exist for all large `n`, and every family of them satisfies (6.5). From the outer minimisers
(`eventually_abs_ballMinimizer_sub_le`, the old Lemma 6.6 over the vertices), `extendCells_eq_of_isPrintedMinimizer` and
the passage to the starts `z^n`. -/
theorem lemma66 (hS : Setup d x₀ R U D) (hμ : IsAdmissible D μ) (hG : IsTilingSequenceFor G D)
    (hcase : CaseHyp G D μ) (hA : IsRevuzPCAF D μ A) (e : (n : ℕ) → (G n).V → ℕ) {g : Euc d → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (lam : ℝ≥0) :
    (∀ᶠ n in atTop, ∃ u : closedCellsMeeting (G n) (ball x₀ R) → ℝ,
        Revised.IsPrintedMinimizer ((lam : ℝ≥0∞) • μ) g u) ∧
      ∀ u : (n : ℕ) → closedCellsMeeting (G n) (ball x₀ R) → ℝ,
        (∀ᶠ n in atTop, Revised.IsPrintedMinimizer ((lam : ℝ≥0∞) • μ) g (u n)) → Eq65 G x₀ R e A u g lam := by
  obtain ⟨δd, Cd, α, hμD, -, hdec, hL, hC1, hC2, -, hC4, -⟩ := hS.inputs hμ hG hcase hA
  have hd := hS.two_le
  have hBD := hS.closure_ball_subset_D
  have hBU := hS.ball_subset_U
  have hC4B : ExitLawContinuous A x₀ R := hC4 x₀ R hS.radius_pos (by
    rw [← closure_ball x₀ hS.radius_pos.ne']
    exact hBD)
  obtain ⟨L, M, hL0, hM, hgL, hgM⟩ := exists_lipschitz_bound_of_contDiff hg hgc
  have hconn := hG.connected_refGraph hd hS.isOpen_U hS.isConnected_U hS.U_subset_D
  have hbdne := hG.eventually_ballBoundary_nonempty hd hS.isOpen_D hS.radius_pos hBD hBU
  -- the outer minimisers
  classical
  let w : ∀ n, closedCellsMeeting (G n) U → ℝ := fun n =>
    if h : ∃ w, IsKilledMinimizer (refGraph (G n) (hG.locallyFinite n) U) (fun v => lam * refKilling (G n) U μ v)
      (ballBoundary (G n) U (ball x₀ R)) (fun v => g ((G n).pos v)) w then h.choose else 0
  have hw : ∀ᶠ n in atTop, IsKilledMinimizer (refGraph (G n) (hG.locallyFinite n) U)
      (fun v => lam * refKilling (G n) U μ v) (ballBoundary (G n) U (ball x₀ R)) (fun v => g ((G n).pos v)) (w n) := by
    filter_upwards [hbdne] with n hn
    have hex := exists_isKilledMinimizer_of_lipschitz (by omega) (hG.locallyFinite n) (hG.bounded n) (hconn n) hn
      (summable_mul_refKilling hdec hμD (by omega) hS.bounded_D (G n) U lam) hgL hgM
    simp only [w, dite_eq_left hex]
    exact hex.choose_spec
  -- finiteness of the cell masses
  have hfinμ : ∀ᶠ n in atTop, ∀ v ∈ cellsMeeting (G n) (ball x₀ R), μ ((G n).cell v).carrier ≠ ⊤ := by
    filter_upwards [hG.eventually_cell_subset hS.isOpen_D hS.bounded_U hS.closure_U_subset] with n hn v hv
    exact ((measure_mono (hn v (Or.inl (cellsMeeting_mono (G n) hBU hv)))).trans_lt
      (measure_lt_top_of_isBounded hdec hS.bounded_D)).ne
  refine ⟨?_, fun u hu => ?_⟩
  · filter_upwards [hw, hfinμ] with n hn hn'
    exact ⟨_, isPrintedMinimizer_restrict (hG.locallyFinite n) hBU hn' hn⟩
  · have h66 := eventually_abs_ballMinimizer_sub_le hG hd hS.isOpen_D hS.bounded_D hS.isOpen_U hS.isConnected_U
      hS.bounded_U hS.closure_U_subset hμD hdec hL hC1 hC2 hS.radius_pos hS.closure_ball_subset hg hgc lam w hw
    refine tendsto_iSup_ballStart_of_vertex hS hG e (I := fun n => closedCellsMeeting (G n) (ball x₀ R))
      (fun n v => (v : (G n).V)) u (ballExitLaplace A (ball x₀ R) g lam) _
      (fun z hz => exitPairLaplace_eq hA isOpen_ball hg.continuous lam (hS.ball_subset_D hz))
      (uniform_ballExitLaplace hS hA hC4B hg.continuous hgM lam) ?_
    intro η hη
    filter_upwards [h66 η hη, hu, hw, hfinμ, eventually_cellsAccessible hS hG] with n hn hun hwn hfn hacc v hv
    have hvU : (v : (G n).V) ∈ closedCellsMeeting (G n) U := Or.inl (cellsMeeting_mono (G n) hBU hv)
    have heq := extendCells_eq_of_isPrintedMinimizer (hG.locallyFinite n) hBU hfn hacc hwn hun v v.2
    rw [Revised.extendCells_coe, show (v : (G n).V) = ((⟨v, hvU⟩ : closedCellsMeeting (G n) U) : (G n).V) from rfl,
      ParameterizedWalk.extendCells_coe] at heq
    rw [heq]
    exact hn ⟨v, hvU⟩ hv

end Lemma66

end ParameterizedWalk.Revised.S6
