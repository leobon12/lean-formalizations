import ParameterizedWalk.Joint.JointConvergence
import ParameterizedWalk.Joint.WindowChoice
import ParameterizedWalk.Coupling.TilingChain

/-!
# Paper Prop 6.2 (joint convergence in the Lévy–Prokhorov metric), assembled

Blueprint W4 §6, Proposition 6.2: under (S) with (A) or (B), for a finite family of balls with closures in `U₀`, there are
`δ_n, w_n → 0`, positive, such that for every ball `B` of the family, (6.1), (6.2) and (6.2′) hold, with
`d_n = ε_n + 2 w_n`.

* `exists_jointConvergence`: **Paper Prop 6.2**. The case split of ruling W11: (A) `μ = λ` (the windows come from Paper
  Lemma 6.10, through the inputs (L), (C1)–(C3) for the Lebesgue PCAF), or (B) finite tilings (the windows come from
  PW-WP8A's Lemma 6.E). Under (A) `w_n = δ_n^{1/4}`; under (B) `w_n = 2ε_n + 1/(n+1)`.
* `exitLawConvergence_tilingChainData`: (6.1) in the form `WalkChainData.ExitLawConvergence` of PW-WP9A (request Q69),
  for the chain data `tilingChainData` of the parameterized walks.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal ContDiff

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk

variable {d : ℕ} {D U₀ : Set (Euc d)} {μ : Measure (Euc d)} {A : BrownianPath d → ℝ≥0 → ℝ≥0}
  {G : ℕ → OrthogonalTiling d}

/-- The window event is monotone in the threshold. -/
lemma windowExceeds_mono {V E : Type*} [PseudoMetricSpace E] {pos : V → E} {S : Set V} {δ : ℝ≥0} {r r' : ℝ}
    (hrr : r ≤ r') {γ : Trajectory V} (h : WindowExceeds pos S δ r' γ) : WindowExceeds pos S δ r γ := by
  obtain ⟨T, hT, t, ht, y, y₀, hy, hy₀, hlt⟩ := h
  exact ⟨T, hT, t, ht, y, y₀, hy, hy₀, lt_of_le_of_lt hrr hlt⟩

/-- **Paper Prop 6.2** (joint convergence in the Lévy–Prokhorov metric), for a finite family of balls `B_i = B_{R_i}(c_i)`
with closures in `U₀`, under (A) (`μ = λ`, with the inputs (L), (C1)–(C3) also for the Lebesgue PCAF) or (B) (finite
tilings). There are `δ_n, w_n > 0` tending to `0` such that for every `i`:
* (6.1) `sup_{v ∈ V_n[B_i]} d^Pr(μ^n_{B_i,v}, μ_{B_i,v}) → 0`;
* (6.2) uniformly in `v ∈ V_n[B_i]`, with probability tending to one the walk stays in the `(ε_n + 2w_n)`-neighbourhood of
  `B_i` up to `S^n_{B_i}`;
* (6.2′) `sup_{v ∈ V_n[B_i]} P_v[Win^n_{B_i} > w_n] → 0`. -/
theorem exists_jointConvergence (hG : IsTilingSequenceFor G D) (hd : 2 ≤ d) (hDo : IsOpen D)
    (hDb : Bornology.IsBounded D) (hU₀o : IsOpen U₀) (hU₀c : IsConnected U₀) (hU₀b : Bornology.IsBounded U₀)
    (hU₀D : closure U₀ ⊆ D) (hμD : μ Dᶜ = 0) {δd Cd : ℝ} (hdec : DecayCondition D μ δd Cd) (hA : IsRevuzPCAF D μ A)
    {α : ℝ≥0} (hL : LInftyOnBalls G hG.locallyFinite U₀ μ α) (hC1 : FeynmanKacOnBalls D μ A α)
    (hC2 : ExitLaplaceStability D A) (hC3 : ExitClockBounded D A)
    (𝓧 : ∀ n, ProcessFamily (closedCellsMeeting (G n) U₀))
    (h𝓧 : ∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) U₀ μ (𝓧 n)) {ι : Type*} [Finite ι]
    (c : ι → Euc d) (R : ι → ℝ) (hR : ∀ i, 0 < R i) (hB : ∀ i, closure (ball (c i) (R i)) ⊆ U₀)
    (hC4 : ∀ i, ExitLawContinuous A (c i) (R i))
    (hcase : (μ = volume.restrict D ∧ FeynmanKacOnBalls D (volume.restrict D) (lebesguePCAF D) α ∧
        ExitLaplaceStability D (lebesguePCAF D) ∧ ExitClockBounded D (lebesguePCAF D)) ∨ (∀ n, Finite (G n).V)) :
    ∃ (δ : ℕ → ℝ≥0) (w : ℕ → ℝ), (∀ n, 0 < δ n) ∧ Tendsto δ atTop (𝓝 0) ∧ (∀ n, 0 < w n) ∧
      Tendsto w atTop (𝓝 0) ∧ ∀ i,
        (∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ v ∈ ballCells (G n) U₀ (ball (c i) (R i)),
          levyProkhorovEDist (((𝓧 n).law v).map (walkVal (fun v : closedCellsMeeting (G n) U₀ => (G n).pos v)
              (ballBoundary (G n) U₀ (ball (c i) (R i))) (δ n)))
            ((bmLaw ((G n).pos v)).map (ballVal A (ball (c i) (R i)))) ≤ ENNReal.ofReal η) ∧
        (∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ v ∈ ballCells (G n) U₀ (ball (c i) (R i)),
          (𝓧 n).P v {ζ | ∃ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ samplingTime (ballBoundary (G n) U₀ (ball (c i) (R i)))
            (δ n) ((𝓧 n).trajectory ζ) ∧ ∃ y, (𝓧 n).trajectory ζ t = some y ∧
              (G n).pos y ∉ thickening ((G n).mesh.toReal + 2 * w n) (ball (c i) (R i))} ≤ ε) ∧
        (∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ v ∈ ballCells (G n) U₀ (ball (c i) (R i)),
          (𝓧 n).P v {ζ | WindowExceeds (fun v : closedCellsMeeting (G n) U₀ => (G n).pos v)
            (ballBoundary (G n) U₀ (ball (c i) (R i))) (δ n) (w n) ((𝓧 n).trajectory ζ)} ≤ ε) := by
  -- the time meshes and thresholds, with (6.2′)
  obtain ⟨δ, w, hδpos, hδ, hwpos, hw, hwin⟩ : ∃ (δ : ℕ → ℝ≥0) (w : ℕ → ℝ), (∀ n, 0 < δ n) ∧
      Tendsto δ atTop (𝓝 0) ∧ (∀ n, 0 < w n) ∧ Tendsto w atTop (𝓝 0) ∧ ∀ i, ∀ ε : ℝ≥0∞, 0 < ε →
        ∀ᶠ n in atTop, ∀ v ∈ ballCells (G n) U₀ (ball (c i) (R i)), (𝓧 n).P v {ζ | WindowExceeds
          (fun v : closedCellsMeeting (G n) U₀ => (G n).pos v) (ballBoundary (G n) U₀ (ball (c i) (R i))) (δ n)
            (w n) ((𝓧 n).trajectory ζ)} ≤ ε := by
    rcases hcase with ⟨hμ, hC1', hC2', hC3'⟩ | hfinite
    · subst hμ
      obtain ⟨δ, hδpos, hδ, hwin⟩ := exists_windowSequence_lebesgue hG hd hDo hDb hU₀o hU₀c hU₀b hU₀D hL hC1' hC2'
        hC3' 𝓧 h𝓧 c R hR hB
      refine ⟨δ, fun n => ((δ n : ℝ≥0) : ℝ) ^ (1 / 4 : ℝ), hδpos, hδ, fun n => Real.rpow_pos_of_pos (hδpos n) _, ?_,
        hwin⟩
      have h1 : Tendsto (fun n => ((δ n : ℝ≥0) : ℝ)) atTop (𝓝 0) := by simpa using NNReal.tendsto_coe.2 hδ
      have h2 := (Real.continuousAt_rpow_const 0 (1 / 4 : ℝ) (Or.inr (by norm_num))).tendsto.comp h1
      rwa [Real.zero_rpow (by norm_num)] at h2
    · obtain ⟨δ, hδpos, hδ, hwin⟩ := exists_windowSequence_finiteTilings hG hd hDo hU₀o hU₀c hU₀D hfinite 𝓧 h𝓧 c R
        hR hB
      refine ⟨δ, fun n => 2 * (G n).mesh.toReal + 1 / ((n : ℝ) + 1), hδpos, hδ, fun n => by positivity, ?_,
        fun i ε hε => ?_⟩
      · have hm : Tendsto (fun n => (G n).mesh.toReal) atTop (𝓝 0) := by
          have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (show Tendsto (fun n => (G n).mesh) atTop (𝓝 0)
            from hG.mesh)
          rw [ENNReal.toReal_zero] at this
          exact this
        simpa using (hm.const_mul 2).add tendsto_one_div_add_atTop_nhds_zero_nat
      · filter_upwards [hwin i ε hε] with n hn v hv
        refine le_trans (measure_mono fun ζ hζ => ?_) (hn v hv)
        exact windowExceeds_mono (le_add_of_nonneg_right (by positivity)) hζ
  refine ⟨δ, w, hδpos, hδ, hwpos, hw, fun i => ⟨?_, ?_, hwin i⟩⟩
  · exact eventually_levyProkhorovEDist_walkSample_le hG hd hDo hDb hU₀o hU₀c hU₀b hU₀D hμD hdec hA hL hC1 hC2 hC3 𝓧 h𝓧
      (hR i) (hB i) (hC4 i) δ hδpos hδ w (fun n => (hwpos n).le) hw (hwin i)
  · exact eventually_measure_leaves_thickening_le hG hd hDo hDb hU₀o hU₀c hU₀D hμD hdec 𝓧 h𝓧 (hR i) (hB i) δ hδpos w
      hwpos (hwin i)

/-- **Paper Prop 6.2, (6.1), in the form of PW-WP9A** (request Q69): for the chain data `tilingChainData` of the
parameterized walks on the reference graphs of `U₀`, with time meshes `δ_n → 0`, and a set `𝔊` of grid points whose balls
`B_ρ(γ)` have closures in `U₀`, satisfy (C4) and the window bound (6.2′) along thresholds `r_n → 0`,
`WalkChainData.ExitLawConvergence A 𝔊 ρ` holds. -/
theorem exitLawConvergence_tilingChainData (hG : IsTilingSequenceFor G D) (hd : 2 ≤ d) (hDo : IsOpen D)
    (hDb : Bornology.IsBounded D) (hU₀o : IsOpen U₀) (hU₀c : IsConnected U₀) (hU₀b : Bornology.IsBounded U₀)
    (hU₀D : closure U₀ ⊆ D) (hμD : μ Dᶜ = 0) {δd Cd : ℝ} (hdec : DecayCondition D μ δd Cd) (hA : IsRevuzPCAF D μ A)
    {α : ℝ≥0} (hL : LInftyOnBalls G hG.locallyFinite U₀ μ α) (hC1 : FeynmanKacOnBalls D μ A α)
    (hC2 : ExitLaplaceStability D A) (hC3 : ExitClockBounded D A) (hcount : ∀ n, Countable (closedCellsMeeting (G n) U₀))
    (𝓧 : ∀ n, ProcessFamily (closedCellsMeeting (G n) U₀))
    (hw : ∀ n, IsParamWalk (G n) (hG.locallyFinite n) U₀ μ (𝓧 n)) (base : ∀ n, closedCellsMeeting (G n) U₀)
    (δ : ℕ → ℝ≥0) (hδpos : ∀ n, 0 < δ n) (hδ : Tendsto δ atTop (𝓝 0)) {ρ : ℝ} (hρ : 0 < ρ) (𝔊 : Set (Euc d))
    (h𝔊 : ∀ γ ∈ 𝔊, closure (ball γ ρ) ⊆ U₀) (hC4 : ∀ γ ∈ 𝔊, ExitLawContinuous A γ ρ) (r : ℕ → ℝ)
    (hr0 : ∀ n, 0 ≤ r n) (hr : Tendsto r atTop (𝓝 0))
    (hwin : ∀ γ ∈ 𝔊, ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ v ∈ ballCells (G n) U₀ (ball γ ρ),
      (𝓧 n).P v {ζ | WindowExceeds (fun v : closedCellsMeeting (G n) U₀ => (G n).pos v)
        (ballBoundary (G n) U₀ (ball γ ρ)) (δ n) (r n) ((𝓧 n).trajectory ζ)} ≤ ε) :
    (tilingChainData G hG.locallyFinite U₀ μ hcount 𝓧 hw base δ hδpos ρ).ExitLawConvergence A 𝔊 ρ := by
  intro γ hγ η hη
  exact eventually_levyProkhorovEDist_walkSample_le hG hd hDo hDb hU₀o hU₀c hU₀b hU₀D hμD hdec hA hL hC1 hC2 hC3 𝓧
    (Eventually.of_forall hw) hρ (h𝔊 γ hγ) (hC4 γ hγ) δ hδpos hδ r hr0 hr (hwin γ hγ) η hη

end ParameterizedWalk
