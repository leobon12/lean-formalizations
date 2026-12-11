import ParameterizedWalk.Coupling.CouplingStep
import ParameterizedWalk.Coupling.OuterDomain
import ParameterizedWalk.Coupling.TilingChain
import ParameterizedWalk.Coupling.ExitPolarity
import ParameterizedWalk.Glue.RefGraphGeometry

/-!
# Paper Theorem 7.1

Blueprint W4, proof of Theorem 7.1: the choice of the parameters, and the couplings, from the results of §6 and §9 taken as named inputs:

* `JointHypotheses`: (S) with (A) or (B), for an outer set `U₀`;
* `Prop62Input`: Paper Prop 6.2, (6.1) and (6.2′), in the form of `walkVal`, `WindowExceeds`;
* `Cor912Input`: blueprint (C4), Paper Cor 9.12; `Cor913Input`: blueprint (C5), Paper Cor 9.13;
* `theorem71_of_inputs`: `Theorem71Statement`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
open Classical

open BouRabeeGwynne

namespace ParameterizedWalk

open ReflectedWalk ReflectedWalk.Theorem16

variable {d : ℕ}

/-- The setting (S) with (A) or (B) of blueprint W4 §6, with the outer set `U₀`. -/
structure JointHypotheses (U₀ D : Set (Euc d)) (μ : Measure (Euc d)) (G : ℕ → OrthogonalTiling d)
    (A : BrownianPath d → ℝ≥0 → ℝ≥0) : Prop where
  two_le : 2 ≤ d
  isOpen_outer : IsOpen U₀
  isConnected_outer : IsConnected U₀
  bounded_outer : Bornology.IsBounded U₀
  isOpen_D : IsOpen D
  bounded_D : Bornology.IsBounded D
  closure_subset : closure U₀ ⊆ D
  admissible : IsAdmissible D μ
  tilings : IsTilingSequenceFor G D
  pcaf : IsRevuzPCAF D μ A
  fullSupport : HasFullSupport D A
  case : (μ = volume.restrict D ∧ (d = 2 ∨ ((∀ n, Finite (G n).V) ∧ VolumeCondition G) ∨ ShapeCondition G)) ∨
    ((∀ n, Finite (G n).V) ∧ ShapeCondition G)

/-- **Paper Prop 6.2** (joint convergence in the Prokhorov metric), (6.1) and (6.2′): for a finite family `𝔅` of balls with closures in `U₀`, there are time meshes `δ_n → 0` and thresholds `w_n → 0` such that for every ball, uniformly
over the starts `v ∈ V_n[B]`, the law of `(X^n_S, S)` is close to the law of `(B_{T_B}, A_{T_B})` from `v`, and the window oscillation exceeds `w_n` with small probability. -/
def Prop62Input : Prop :=
  ∀ (d : ℕ) (U₀ D : Set (Euc d)) (μ : Measure (Euc d)) (G : ℕ → OrthogonalTiling d) (A : BrownianPath d → ℝ≥0 → ℝ≥0)
    (hJ : JointHypotheses U₀ D μ G A) (𝓧 : ∀ n, ProcessFamily (closedCellsMeeting (G n) U₀)),
    (∀ᶠ n in atTop, IsParamWalk (G n) (hJ.tilings.locallyFinite n) U₀ μ (𝓧 n)) →
    ∀ 𝔅 : Finset (Euc d × ℝ), (∀ b ∈ 𝔅, 0 < b.2 ∧ closure (ball b.1 b.2) ⊆ U₀) →
    ∃ (δ : ℕ → ℝ≥0) (w : ℕ → ℝ), (∀ n, 0 < δ n) ∧ Tendsto δ atTop (𝓝 0) ∧ (∀ n, 0 ≤ w n) ∧ Tendsto w atTop (𝓝 0) ∧
      ∀ b ∈ 𝔅, ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ v ∈ ballCells (G n) U₀ (ball b.1 b.2),
        levyProkhorovEDist (((𝓧 n).law v).map
            (walkVal (fun v : closedCellsMeeting (G n) U₀ => (G n).pos v) (ballBoundary (G n) U₀ (ball b.1 b.2)) (δ n)))
          (exitLaw A (ball b.1 b.2) ((G n).pos v)) ≤ ENNReal.ofReal η ∧
        (𝓧 n).P v {ζ | WindowExceeds (fun v : closedCellsMeeting (G n) U₀ => (G n).pos v)
          (ballBoundary (G n) U₀ (ball b.1 b.2)) (δ n) (w n) ((𝓧 n).trajectory ζ)} ≤ ENNReal.ofReal η

/-- **Blueprint (C4), Paper Cor 9.12**: the law of `(B_{T_B}, A_{T_B})` is weakly continuous on the closed ball. -/
def Cor912Input : Prop :=
  ∀ (d : ℕ) (D : Set (Euc d)) (μ : Measure (Euc d)) (A : BrownianPath d → ℝ≥0 → ℝ≥0), 2 ≤ d → IsOpen D → Bornology.IsBounded D →
    IsAdmissible D μ → IsRevuzPCAF D μ A → HasFullSupport D A → ∀ (c : Euc d) (ρ : ℝ), 0 < ρ → closedBall c ρ ⊆ D →
    BallExitContinuous A {c} ρ

/-- **Blueprint (C5), Paper Cor 9.13**: for compact `K` in the ball, `lim_{r → 0} sup_{z ∈ K} P_z[A_{T_B} ≤ r] = 0`. -/
def Cor913Input : Prop :=
  ∀ (d : ℕ) (D : Set (Euc d)) (μ : Measure (Euc d)) (A : BrownianPath d → ℝ≥0 → ℝ≥0), 2 ≤ d → IsOpen D → Bornology.IsBounded D →
    IsAdmissible D μ → IsRevuzPCAF D μ A → HasFullSupport D A → ∀ (c : Euc d) (ρ : ℝ), 0 < ρ → closedBall c ρ ⊆ D →
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ r : ℝ≥0, 0 < r ∧ ∀ x ∈ closedBall c (ρ / 2), exitLaw A (ball c ρ) x {y | y.2 ≤ r} ≤ ε

/-- `stepBad` is antitone in the bound. -/
lemma stepBad_anti {V E : Type*} [SeminormedAddCommGroup E] (pos : V → E) (A : Set V) (δ : ℝ≥0) (c : E) {C₁ C₂ : ℝ} (hC : C₁ ≤ C₂) :
    stepBad pos A δ c C₂ ⊆ stepBad pos A δ c C₁ := by
  rintro θ ((hθ | ⟨y, hy, hlt⟩) | hθ)
  · exact Or.inl (Or.inl hθ)
  · exact Or.inl (Or.inr ⟨y, hy, hC.trans_lt hlt⟩)
  · refine Or.inr ?_
    obtain ⟨k, hk⟩ := mem_iUnion.1 hθ
    obtain ⟨j, hle, y, hy, hlt⟩ := mem_iUnion.1 hk
    exact mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨j, hle, y, hy, hC.trans_lt hlt⟩⟩

/-- **Paper Theorem 7.1, (7.0)**, from Prop 6.2 and Cors 9.12, 9.13. -/
theorem theorem71_of_inputs (h62 : Prop62Input) (h912 : Cor912Input) (h913 : Cor913Input) : Theorem71Statement := by
  intro d U Uo D μ G A hH hO s hs 𝓧 h𝓧 ε hε
  have hd := hH.domains.two_le
  have hd1 : 1 ≤ d := by omega
  have hd0 : 0 < d := by omega
  have hDo := hH.domains.isOpen_D
  have hDb := hH.domains.bounded_D
  have hUo : IsOpen U := hH.domains.lipschitz.1.1
  have hUc : IsConnected U := ⟨hH.domains.lipschitz.1.2.1, hH.domains.lipschitz.1.2.2⟩
  have hUb := hH.domains.bounded
  have hUD : U ⊆ D := subset_closure.trans hH.domains.closure_subset
  have hG := hH.tilings
  have hA := hH.pcaf
  have hF := hH.fullSupport
  have hOo := hO.isOpen
  have hOc := hO.isConnected hUc
  have hOb := hO.isBounded hUb
  have hOD := hO.closure_subset
  have hOD' : Uo ⊆ D := subset_closure.trans hOD
  have hUUo := hO.subset
  obtain ⟨ρ₁, hρ₁, hUoeq, -⟩ := id hO
  obtain ⟨hμD, ⟨δd, Cd, hdec⟩, -⟩ := id hH.admissible
  -- the parameters
  set ε₀ := ε / 5 with hε₀def
  have hε₀ : 0 < ε₀ := by positivity
  obtain ⟨a₀, ha₀, hoscB⟩ := uniform_speedTwo_boundary_oscillation hd1 hH.domains.lipschitz.2 hUo hUb (η := ε / 2) (ε := ε₀) (by positivity) hε₀
  set ρb := min (min (a₀ / 11) (ρ₁ / 14)) (ε / 20) with hρb
  have hρbpos : 0 < ρb := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hsqrt : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast hd0)
  set h := ρb / Real.sqrt d with hhdef
  have hh : 0 < h := by positivity
  set ρ := gridRadius d h with hρdef
  have hρeq : ρ = ρb := by
    rw [hρdef, gridRadius, hhdef]
    field_simp
  have hρ : 0 < ρ := hρeq ▸ hρbpos
  have hρa : 11 * ρ ≤ a₀ := by
    have : ρb ≤ a₀ / 11 := (min_le_left _ _).trans (min_le_left _ _)
    rw [hρeq]
    linarith
  have hρρ₁ : 14 * ρ ≤ ρ₁ := by
    have : ρb ≤ ρ₁ / 14 := (min_le_left _ _).trans (min_le_right _ _)
    rw [hρeq]
    linarith
  have hρε : 20 * ρ ≤ ε := by
    have : ρb ≤ ε / 20 := min_le_right _ _
    rw [hρeq]
    linarith
  -- the grid
  set 𝔊 : Set (Euc d) := gridPoints h (thickening (12 * ρ) U) with h𝔊def
  have h𝔊fin : 𝔊.Finite := gridPoints_finite hh hUb.thickening
  have hgrid : ∀ ω ∈ range (gridPoint (d := d) h), (∃ u ∈ U, ‖ω - u‖ < 12 * ρ) → ω ∈ 𝔊 := by
    rintro ω hω ⟨u, hu, hlt⟩
    exact ⟨hω, mem_thickening_iff.2 ⟨u, hu, by rwa [dist_eq_norm]⟩⟩
  have hballO : ∀ c ∈ 𝔊, closedBall c ρ ⊆ Uo := by
    rintro c ⟨-, hc⟩ p hp
    obtain ⟨u, hu, hlt⟩ := mem_thickening_iff.1 hc
    rw [hUoeq]
    refine mem_thickening_iff.2 ⟨u, hu, ?_⟩
    have h₁ : dist p c ≤ ρ := hp
    have := dist_triangle p c u
    linarith
  have hball : ∀ c ∈ 𝔊, closedBall c ρ ⊆ D := fun c hc => (hballO c hc).trans hOD'
  have hthick : thickening (11 * ρ) U ⊆ D := by
    refine Subset.trans ?_ hOD'
    rw [hUoeq]
    exact thickening_mono (by linarith) U
  have hU𝔊 : ∀ z ∈ U, gridRound h z ∈ 𝔊 := by
    intro z hz
    refine hgrid _ (gridRound_mem_range h z) ⟨z, hz, ?_⟩
    have := norm_sub_gridRound_le hh z
    rw [norm_sub_rev]
    linarith
  -- the inputs
  have hJ : JointHypotheses Uo D μ G A := ⟨hd, hOo, hOc, hOb, hDo, hDb, hOD, hH.admissible, hG, hA, hF, hH.case⟩
  obtain ⟨δ, w, hδ, -, hw0, hwlim, h𝔅⟩ := h62 d Uo D μ G A hJ 𝓧 h𝓧 (h𝔊fin.toFinset.image fun c => (c, ρ)) (by
    intro b hb
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨hρ, closure_ball_subset_closedBall.trans (hballO c (h𝔊fin.mem_toFinset.1 hc))⟩)
  have h𝔅' : ∀ c ∈ 𝔊, ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ v ∈ ballCells (G n) Uo (ball c ρ),
      levyProkhorovEDist (((𝓧 n).law v).map
          (walkVal (fun v : closedCellsMeeting (G n) Uo => (G n).pos v) (ballBoundary (G n) Uo (ball c ρ)) (δ n)))
        (exitLaw A (ball c ρ) ((G n).pos v)) ≤ ENNReal.ofReal η ∧
      (𝓧 n).P v {ζ | WindowExceeds (fun v : closedCellsMeeting (G n) Uo => (G n).pos v)
        (ballBoundary (G n) Uo (ball c ρ)) (δ n) (w n) ((𝓧 n).trajectory ζ)} ≤ ENNReal.ofReal η := fun c hc η hη =>
    h𝔅 (c, ρ) (Finset.mem_image.2 ⟨c, h𝔊fin.mem_toFinset.2 hc, rfl⟩) η hη
  have hC4 : BallExitContinuous A 𝔊 ρ := fun c hc =>
    h912 d D μ A hd hDo hDb hH.admissible hA hF c ρ hρ (hball c hc) c (mem_singleton c)
  have hC5 : ∀ c ∈ 𝔊, ∀ ε' : ℝ≥0∞, 0 < ε' → ∃ r : ℝ≥0, 0 < r ∧ ∀ x ∈ closedBall c (ρ / 2), exitLaw A (ball c ρ) x {y | y.2 ≤ r} ≤ ε' :=
    fun c hc ε' hε' => h913 d D μ A hd hDo hDb hH.admissible hA hF c ρ hρ (hball c hc) ε' hε'
  -- the number of steps and the small clocks
  set cρ : ℝ := 4 * (Metric.diam U + 2 * ρ) ^ 2 / ρ ^ 2 with hcρ
  have hcρ0 : 0 ≤ cρ := by positivity
  set p : ℝ≥0∞ := ENNReal.ofReal ε₀ / (ENNReal.ofReal cρ + 2) with hp
  have hdenom : ENNReal.ofReal cρ + 2 ≠ ⊤ := by finiteness
  have hdenom0 : ENNReal.ofReal cρ + 2 ≠ 0 := by simp
  have hppos : 0 < p := ENNReal.div_pos (ENNReal.ofReal_pos.2 hε₀).ne' hdenom
  obtain ⟨r, hrpos, hrp⟩ := exists_clock_small h𝔊fin hC5 hppos
  have hrpos' : (0 : ℝ) < r := by exact_mod_cast hrpos
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (cρ / ε₀)
  set m := m₀ with hm
  have hmc : cρ ≤ ((m + 1 : ℕ) : ℝ) * ε₀ := by
    rw [div_le_iff₀ hε₀] at hm₀
    push_cast
    nlinarith
  have hsetting : ∀ z ∈ U, ChainSetting hh hd0 U 𝔊 z := fun z hz => ⟨hz, h𝔊fin.measurableSet, hgrid⟩
  have hKb : ∀ z ∈ U, euclideanWienerLaw d {ω | ¬ chainStepCount h (gridRound h z) (thickening ρ U)
      (bmChainTuple A (ball (gridRound h z) ρ) h ρ 𝔊 m (startAt z ω)) < m + 1} ≤ ENNReal.ofReal ε₀ := by
    intro z hz
    have hmeas := mul_measure_chainStepCount_eq_le hd1 hA.measurable hA.adapted (hsetting z hz) hUb m
    have hle : euclideanWienerLaw d {ω | ¬ chainStepCount h (gridRound h z) (thickening ρ U)
        (bmChainTuple A (ball (gridRound h z) ρ) h ρ 𝔊 m (startAt z ω)) < m + 1} ≤
        bmLaw z {f | chainStepCount h (gridRound h z) (thickening ρ U) (bmChainTuple A (ball (gridRound h z) ρ) h ρ 𝔊 m f) = m + 1} := by
      refine le_trans (measure_mono fun ω hω => ?_) (Measure.le_map_apply (measurable_startAt z).aemeasurable _)
      have h₁ : chainStepCount h (gridRound h z) (thickening ρ U) (bmChainTuple A (ball (gridRound h z) ρ) h ρ 𝔊 m (startAt z ω)) ≤ m + 1 :=
        firstIndex_le _ _
      exact le_antisymm h₁ (not_lt.1 hω)
    refine hle.trans ?_
    have hm1 : ((m + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hm2 : ((m + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    refine (ENNReal.mul_le_mul_iff_right hm1 hm2).1 (hmeas.trans ?_)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hmc
  have hsm : ∀ z ∈ U, euclideanWienerLaw d {ω | ∃ k : Fin (m + 2), AllowedStep h (gridRound h z) (thickening ρ U)
      (bmChainTuple A (ball (gridRound h z) ρ) h ρ 𝔊 m (startAt z ω)) k ∧
      (bmChainTuple A (ball (gridRound h z) ρ) h ρ 𝔊 m (startAt z ω) k).2 ≤ r} ≤ ENNReal.ofReal ε₀ := by
    intro z hz
    have hmeas := measure_exists_small_clock_bmLaw_le hd1 hA.measurable hA.adapted (hsetting z hz) hUb hrp m
    refine (Measure.le_map_apply (measurable_startAt z).aemeasurable _).trans (hmeas.trans ?_)
    exact (ENNReal.div_mul_cancel hdenom0 hdenom).le
  -- the accuracy of the chains
  set η : ℝ := min (min (1 / 3) (ρ / 3)) (min ((r : ℝ) / 6) (ε₀ / 4)) with hηdef
  have hηpos : 0 < η := lt_min (lt_min (by norm_num) (by positivity)) (lt_min (by positivity) (by positivity))
  have hη1 : 3 * η ≤ 1 := by
    have : η ≤ 1 / 3 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hηρ : 3 * η ≤ ρ := by
    have : η ≤ ρ / 3 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hηr : 3 * η ≤ (r : ℝ) / 2 := by
    have : η ≤ (r : ℝ) / 6 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hηε : 4 * η ≤ ε₀ := by
    have : η ≤ ε₀ / 4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  -- the eventual properties
  have hmeshE : ∀ᶠ n in atTop, (G n).mesh ≤ ENNReal.ofReal (ρ / 8) :=
    (hG.mesh.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (by positivity)))).mono fun _ hn => le_of_lt hn
  have hwE : ∀ᶠ n in atTop, w n ≤ ρ / 8 := (hwlim.eventually (gt_mem_nhds (show (0 : ℝ) < ρ / 8 by positivity))).mono fun _ hn => le_of_lt hn
  have hbdE : ∀ᶠ n in atTop, ∀ c ∈ 𝔊, (boundaryCellsMeeting (G n) (ball c ρ)).Nonempty := by
    refine (Filter.eventually_all_finite h𝔊fin).2 fun c hc => ?_
    exact hG.eventually_boundaryCellsMeeting_nonempty hd hDo isOpen_ball ⟨c, mem_ball_self hρ⟩ isBounded_ball
      (closure_ball_subset_closedBall.trans (hball c hc))
  have hwinE : ∀ᶠ n in atTop, ∀ c ∈ 𝔊, ∀ v ∈ ballCells (G n) Uo (ball c ρ),
      (𝓧 n).P v {ζ | WindowExceeds (fun v : closedCellsMeeting (G n) Uo => (G n).pos v)
        (ballBoundary (G n) Uo (ball c ρ)) (δ n) (w n) ((𝓧 n).trajectory ζ)} ≤ ENNReal.ofReal (ε₀ / ((m + 2 : ℕ) : ℝ)) := by
    refine (Filter.eventually_all_finite h𝔊fin).2 fun c hc => ?_
    filter_upwards [h𝔅' c hc (ε₀ / ((m + 2 : ℕ) : ℝ)) (by positivity)] with n hn v hv using (hn v hv).2
  have hstartE : ∀ᶠ n in atTop, ∀ z ∈ U, dist ((G n).pos (s n z)) z ≤ ρ / 4 := hs (ρ / 4) (by positivity)
  -- the index shift
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (h𝓧.and hbdE)
  obtain ⟨z₀, hz₀⟩ := hUc.nonempty
  have hcount : ∀ k, Countable (closedCellsMeeting (G (k + N₀)) Uo) := fun k => countable_closedCellsMeeting Uo
  let D' := tilingChainData (fun k => G (k + N₀)) (fun k => hG.locallyFinite (k + N₀)) Uo μ hcount (fun k => 𝓧 (k + N₀))
    (fun k => (hN₀ (k + N₀) (by omega)).1) (fun k => includeCells (G (k + N₀)) hUUo (s (k + N₀) z₀)) (fun k => δ (k + N₀)) (fun k => hδ _) ρ
  have hbdD' : ∀ k, ∀ c ∈ 𝔊, (D'.bd k c).Nonempty := by
    intro k c hc
    have hBO : ball c ρ ⊆ Uo := ball_subset_closedBall.trans (hballO c hc)
    exact ballBoundary_nonempty hBO ((hN₀ (k + N₀) (by omega)).2 c hc)
  have hinV : ∀ k c (v : D'.V k), D'.pos k v ∈ ball c ρ → v ∈ D'.inV k c := fun k c v hv =>
    mem_inV_tilingChainData (fun k => G (k + N₀)) (fun k => hG.locallyFinite (k + N₀)) Uo μ hcount (fun k => 𝓧 (k + N₀))
      (fun k => (hN₀ (k + N₀) (by omega)).1) _ _ _ ρ k c v hv
  have h61 : D'.ExitLawConvergence A 𝔊 ρ := by
    intro c hc θ hθ
    have := (tendsto_add_atTop_nat N₀).eventually (h𝔅' c hc θ hθ)
    filter_upwards [this] with k hk v hv using (hk v hv).1
  let s' : ∀ k, Euc d → D'.V k := fun k z => includeCells (G (k + N₀)) hUUo (s (k + N₀) z)
  have hs' : ∀ θ : ℝ, 0 < θ → ∀ᶠ k in atTop, ∀ z ∈ U, ‖D'.pos k (s' k z) - z‖ ≤ θ := by
    intro θ hθ
    filter_upwards [(tendsto_add_atTop_nat N₀).eventually (hs θ hθ)] with k hk z hz
    rw [← dist_eq_norm]
    exact hk z hz
  have hLemB := tendsto_chainVariable_uniform D' hd hA.measurable hA.adapted hh (S := thickening ρ U) isOpen_thickening.measurableSet hUb h𝔊fin hU𝔊
    hbdD' hinV h61 hC4 s' hs' m (η := η / 2) (by positivity)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hLemB
  filter_upwards [eventually_ge_atTop (k₀ + N₀), hmeshE, hwE, hwinE, hstartE] with n hn hmesh hwn hwin hst z hz
  obtain ⟨k, rfl⟩ : ∃ k, n = k + N₀ := ⟨n - N₀, by omega⟩
  have hLP := hk₀ k (by omega) z hz
  have h𝓧k := (hN₀ (k + N₀) (by omega)).1
  have hbdk := (hN₀ (k + N₀) (by omega)).2
  set T := G (k + N₀) with hT
  have hconn := hG.connected_refGraph hd hOo hOc hOD' (k + N₀)
  set v₀ : closedCellsMeeting T Uo := includeCells T hUUo (s (k + N₀) z) with hv₀
  have hε' : ∀ v, ∀ x ∈ (T.cell v).carrier, ∀ y ∈ (T.cell v).carrier, dist x y ≤ ρ / 8 := fun v x hx y hy =>
    dist_le_of_mesh_le T (by positivity) hmesh v hx hy
  have hnontriv := h𝓧k.nontrivial v₀
  have hmass := h𝓧k.cellMass_pos
  have hsum : Summable fun v : closedCellsMeeting T Uo => cellMass T μ v := summable_cellMass_refGraph hdec hμD hd1 hDb T Uo
  -- the bound (6.2′) at the phases
  have hstepη : ∀ c ∈ 𝔊, ∀ v ∈ ballCells T Uo (ball c ρ),
      (𝓧 (k + N₀)).law v (stepBad (fun v : closedCellsMeeting T Uo => T.pos v) (ballBoundary T Uo (ball c ρ)) (δ (k + N₀)) c (3 / 2 * ρ)) ≤
        ENNReal.ofReal (ε₀ / ((m + 2 : ℕ) : ℝ)) := by
    intro c hc v hv
    have hBO : ball c ρ ⊆ Uo := ball_subset_closedBall.trans (hballO c hc)
    rw [ProcessFamily.law, Measure.map_apply (𝓧 (k + N₀)).measurable_trajectory (measurableSet_stepBad _ _ _ _ _)]
    have hanti : (𝓧 (k + N₀)).trajectory ⁻¹' stepBad (fun v : closedCellsMeeting T Uo => T.pos v) (ballBoundary T Uo (ball c ρ)) (δ (k + N₀)) c (3 / 2 * ρ) ⊆
        {ω | (𝓧 (k + N₀)).trajectory ω ∈ stepBad (fun v : closedCellsMeeting T Uo => T.pos v) (ballBoundary T Uo (ball c ρ)) (δ (k + N₀)) c (ρ + ρ / 8 + w (k + N₀))} :=
      fun ω hω => stepBad_anti _ _ _ _ (by linarith) hω
    exact (measure_mono hanti).trans ((measure_stepBad_le h𝓧k hconn hmass hsum (hw0 _) hε' hBO (ballBoundary_nonempty hBO (hbdk c hc)) (hδ _) hv).trans (hwin c hc v hv))
  have hmemCells : ∀ (c : Euc d) (v : closedCellsMeeting T Uo), ‖T.pos v - c‖ < ρ → v ∈ ballCells T Uo (ball c ρ) := fun c v hv =>
    ⟨T.pos v, interior_subset (T.pos_mem_interior v), by rwa [mem_ball, dist_eq_norm]⟩
  have hγ₀𝔊 : gridRound h z ∈ 𝔊 := hU𝔊 z hz
  have hv₀cells : v₀ ∈ ballCells T Uo (ball (gridRound h z) ρ) := by
    refine hmemCells _ _ ?_
    have h₁ : dist (T.pos v₀) z ≤ ρ / 4 := hst z hz
    have h₂ := norm_sub_gridRound_le hh z
    rw [dist_eq_norm] at h₁
    calc ‖T.pos v₀ - gridRound h z‖ = ‖(T.pos v₀ - z) + (z - gridRound h z)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖T.pos v₀ - z‖ + ‖z - gridRound h z‖ := norm_add_le _ _
      _ < ρ := by linarith
  have hposinj : Function.Injective fun v : closedCellsMeeting T Uo => T.pos v := fun _ _ he => Subtype.ext (T.pos_injective he)
  have hwalk : (𝓧 (k + N₀)).P v₀ {ω | (𝓧 (k + N₀)).trajectory ω ∈ stepBad (fun v : closedCellsMeeting T Uo => T.pos v) (ballBoundary T Uo (ball (gridRound h z) ρ)) (δ (k + N₀)) (gridRound h z) (3 / 2 * ρ) ∨
      ∃ i ≤ m, (walkGridShift (fun u : closedCellsMeeting T Uo => gridRound h (T.pos u) ∈ 𝔊) (fun u => ballBoundary T Uo (ball (gridRound h (T.pos u)) ρ)) (δ (k + N₀)))^[i]
          (walkShift (ballBoundary T Uo (ball (gridRound h z) ρ)) (δ (k + N₀)) ((𝓧 (k + N₀)).trajectory ω)) ∈
        phaseBad (fun v : closedCellsMeeting T Uo => T.pos v) (fun u => gridRound h (T.pos u) ∈ 𝔊) (fun u => ballBoundary T Uo (ball (gridRound h (T.pos u)) ρ)) (δ (k + N₀))
          (fun u => gridRound h (T.pos u)) (3 / 2 * ρ)} ≤ ENNReal.ofReal ε₀ := by
    obtain ⟨hmin, hW⟩ := h𝓧k
    have hbound := law_exists_phase_bad_le (c₀ := gridRound h z) (C := 3 / 2 * ρ) hposinj hW
      (active := fun u : closedCellsMeeting T Uo => gridRound h (T.pos u) ∈ 𝔊) (S := fun u => ballBoundary T Uo (ball (gridRound h (T.pos u)) ρ))
      (c := fun u => gridRound h (T.pos u)) (η := ENNReal.ofReal (ε₀ / ((m + 2 : ℕ) : ℝ)))
      (fun v hv => ballBoundary_nonempty (ball_subset_closedBall.trans (hballO _ hv)) (hbdk _ hv))
      (ballBoundary_nonempty (ball_subset_closedBall.trans (hballO _ hγ₀𝔊)) (hbdk _ hγ₀𝔊)) (hδ _)
      (fun v hv => hstepη _ hv v (hmemCells _ v (by
        have := norm_sub_gridRound_le hh (T.pos v)
        linarith))) (hstepη _ hγ₀𝔊 v₀ hv₀cells) m
    refine (Measure.le_map_apply (𝓧 (k + N₀)).measurable_trajectory.aemeasurable _).trans (hbound.trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    have : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  -- the bound of Lemma 7.B
  have hLP' : levyProkhorovEDist
      (((𝓧 (k + N₀)).P v₀).map fun ω => chainVariable h (gridRound h z) (thickening ρ U) (T.pos v₀)
        (walkChainTuple (fun v : closedCellsMeeting T Uo => T.pos v) (ballBoundary T Uo (ball (gridRound h z) ρ))
          (fun u => gridRound h (T.pos u) ∈ 𝔊) (fun u => ballBoundary T Uo (ball (gridRound h (T.pos u)) ρ)) (δ (k + N₀)) m ((𝓧 (k + N₀)).trajectory ω)))
      ((euclideanWienerLaw d).map fun ω => chainVariable h (gridRound h z) (thickening ρ U) z
        (bmChainTuple A (ball (gridRound h z) ρ) h ρ 𝔊 m (startAt z ω))) < ENNReal.ofReal η := by
    have hmS : MeasurableSet (thickening ρ U) := isOpen_thickening.measurableSet
    have hcount' : Countable (closedCellsMeeting T Uo) := countable_closedCellsMeeting Uo
    have e₁ : (((𝓧 (k + N₀)).P v₀).map fun ω => chainVariable h (gridRound h z) (thickening ρ U) (T.pos v₀)
        (walkChainTuple (fun v : closedCellsMeeting T Uo => T.pos v) (ballBoundary T Uo (ball (gridRound h z) ρ))
          (fun u => gridRound h (T.pos u) ∈ 𝔊) (fun u => ballBoundary T Uo (ball (gridRound h (T.pos u)) ρ)) (δ (k + N₀)) m ((𝓧 (k + N₀)).trajectory ω))) =
        ((D'.𝓧 k).law (s' k z)).map (D'.walkVariable h 𝔊 (thickening ρ U) k (gridRound h z) (s' k z) m) := by
      have hmv : Measurable (D'.walkVariable h 𝔊 (thickening ρ U) k (gridRound h z) (s' k z) m) :=
        (measurable_chainVariable_const h _ hmS _ m).comp (measurable_walkChainTuple _ _ _ _ _ m)
      rw [ProcessFamily.law, Measure.map_map hmv (D'.𝓧 k).measurable_trajectory]
      rfl
    have e₂ : ((euclideanWienerLaw d).map fun ω => chainVariable h (gridRound h z) (thickening ρ U) z
        (bmChainTuple A (ball (gridRound h z) ρ) h ρ 𝔊 m (startAt z ω))) =
        (bmLaw z).map (bmVariable A h ρ 𝔊 (thickening ρ U) (gridRound h z) z m) := by
      have hmv : Measurable (bmVariable A h ρ 𝔊 (thickening ρ U) (gridRound h z) z m) :=
        (measurable_chainVariable_const h _ hmS _ m).comp (measurable_bmChainTuple hA.measurable isOpen_ball h ρ 𝔊 m)
      rw [bmLaw, Measure.map_map hmv (measurable_startAt z)]
      rfl
    rw [e₁, e₂]
    exact lt_of_le_of_lt hLP ((ENNReal.ofReal_lt_ofReal_iff hηpos).2 (half_lt_self hηpos))
  obtain ⟨Q, hQ₁, hQ₂, hQ₃, hQ₄⟩ := exists_coupling_of_bounds (v₀ := v₀) (h := h) (ρ := ρ) (r := r) (ε := ε) (a := ρ / 4) (η := η) (ε₀ := ε₀) (δ := δ (k + N₀))
    (𝔊 := 𝔊) (z := z) (m := m) (U := U) (D := D) (A := A) h𝓧k hconn hd0 hd1 hh rfl hUo hDo hDb hz hUD hgrid hball hthick hA hF
    (fun v w' hvw => (dist_pos_le_of_adj_refGraph hε' hvw).trans (by linarith)) (by positivity) (by linarith) hηpos hη1 hηρ hηr hrpos' hηε
    hLP' hwalk (hKb z hz) (hsm z hz) (hoscB (11 * ρ) (by positivity) hρa (11 * ρ) (by positivity) hρa z hz) (by linarith) (by linarith)
  refine ⟨Q, hQ₁, hQ₂, hQ₃, ?_⟩
  have h5 : 5 * ε₀ = ε := by rw [hε₀def]; ring
  rwa [h5] at hQ₄

end ParameterizedWalk
