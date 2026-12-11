import ParameterizedWalk.Coupling.BoundaryOscillation
import ParameterizedWalk.Brownian.ExitTimes

/-!
# Lemma 7.4 of the revised paper in its printed form (packet PW2-M3)

Revised paper of 7 Dec 2026, §7, PDF p. 46: "For `δ > 0` let `σ^δ = inf{t ≥ 0 : d(B_t, ∂U) ≤ δ}` and
`S^δ = inf{t ≥ 0 : B_t ∉ B_δ(U)}`. Then for any `ε > 0`, `lim_{δ→0} sup_{x∈U} P_x[sup{|B_t - B_s| : σ^δ ≤ t, s ≤ S^δ} > ε] = 0`."

* `boundaryApproachTime U δ B`: the printed `σ^δ` of a path `B` (with `∂U = frontier U`, `inf ∅ = ∞`);
  `S^δ` is the first exit time `pathExitTime (thickening δ U) B` (`B_δ(U)` is the open `δ`-neighbourhood `thickening δ U`);
* `pathExitTime_innerDomain_le_boundaryApproachTime`: the exit time of `innerDomain U δ = {d(·, Uᶜ) > δ}` (used by the
  existing `uniform_speedTwo_boundary_oscillation`) is at most `σ^δ`, for an open `U` with nonempty frontier;
* `oscillationSup`: the printed supremum `sup{|B_t - B_s| : σ^δ ≤ t, s ≤ S^δ}` in `[0, ∞]`;
* `tendsto_oscillation`: the printed limit (7.7), from `uniform_speedTwo_boundary_oscillation` (BouRabeeGwynne's
  `HasLipschitzBoundary.uniform_brownian_boundary_oscillation` for the speed-2 motion `startAt x`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

open BouRabeeGwynne

namespace ParameterizedWalk.Revised

variable {d : ℕ}

/-- **`σ^δ = inf{t ≥ 0 : d(B_t, ∂U) ≤ δ}`** (revised paper, Lemma 7.4), for a path `B`; `∞` if the set is empty. -/
noncomputable def boundaryApproachTime (U : Set (Euc d)) (δ : ℝ) (B : C(ℝ≥0, Euc d)) : ℝ≥0∞ :=
  ⨅ t ∈ {t : ℝ≥0 | infDist (B t) (frontier U) ≤ δ}, (t : ℝ≥0∞)

/-- **The printed supremum of Lemma 7.4**: `sup{|B_t - B_s| : σ^δ ≤ t, s ≤ S^δ}` in `[0, ∞]` (`0` if the index set is
empty), with `S^δ = inf{t ≥ 0 : B_t ∉ B_δ(U)}` the first exit time from `B_δ(U) = thickening δ U`. -/
noncomputable def oscillationSup (U : Set (Euc d)) (δ : ℝ) (B : C(ℝ≥0, Euc d)) : ℝ≥0∞ :=
  ⨆ (t : ℝ≥0) (s : ℝ≥0) (_ : boundaryApproachTime U δ B ≤ t ∧ (t : ℝ≥0∞) ≤ pathExitTime (thickening δ U) B ∧
      boundaryApproachTime U δ B ≤ s ∧ (s : ℝ≥0∞) ≤ pathExitTime (thickening δ U) B),
    edist (B t) (B s)

/-- For an open set, the frontier lies in the complement. -/
lemma frontier_subset_compl_of_isOpen {U : Set (Euc d)} (hU : IsOpen U) : frontier U ⊆ Uᶜ := by
  rw [hU.frontier_eq]
  exact fun x hx => hx.2

/-- A nonempty bounded open set of `ℝ^d`, `d ≥ 1`, has a nonempty frontier. -/
lemma frontier_nonempty_of_isBounded (hd : 1 ≤ d) {U : Set (Euc d)} (hne : U.Nonempty) (hb : Bornology.IsBounded U) :
    (frontier U).Nonempty := by
  have : Nontrivial (Euc d) := by
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    infer_instance
  refine nonempty_frontier_iff.2 ⟨hne, fun huniv => ?_⟩
  rw [huniv] at hb
  exact NormedSpace.unbounded_univ ℝ (Euc d) hb

/-- **The exit time of `innerDomain U δ` is at most `σ^δ`**: a time with `d(B_t, ∂U) ≤ δ` has `d(B_t, Uᶜ) ≤ δ` (if `B_t ∈ U`,
because `∂U ⊆ Uᶜ`; otherwise `d(B_t, Uᶜ) = 0`). -/
theorem pathExitTime_innerDomain_le_boundaryApproachTime {U : Set (Euc d)} (hU : IsOpen U)
    (hfr : (frontier U).Nonempty) {δ : ℝ} (hδ : 0 ≤ δ) (B : C(ℝ≥0, Euc d)) :
    pathExitTime (innerDomain U δ) B ≤ boundaryApproachTime U δ B := by
  refine le_iInf₂ fun t ht => ?_
  refine continuousExitTime_le_of_not_mem ?_
  simp only [zero_add, innerDomain, mem_ofPred_eq, not_lt]
  by_cases hBt : B t ∈ U
  · exact (infDist_le_infDist_of_subset (frontier_subset_compl_of_isOpen hU) hfr).trans ht
  · rw [infDist_zero_of_mem hBt]
    exact hδ

/-- **The printed event is contained in the oscillation event of `uniform_speedTwo_boundary_oscillation`** when
`S^δ < ∞`: the printed window `[σ^δ, S^δ]` lies in the window `[τ_{innerDomain}, S^δ]` of that event. -/
theorem mem_speedTwoOscillationEvent_of_lt_oscillationSup {U : Set (Euc d)} (hU : IsOpen U)
    (hfr : (frontier U).Nonempty) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) {x : Euc d} {ω : BrownianPath d}
    (hS : pathExitTime (thickening δ U) (startAt x ω) ≠ ⊤)
    (h : ENNReal.ofReal ε < oscillationSup U δ (startAt x ω)) :
    ω ∈ speedTwoOscillationEvent (innerDomain U δ) (thickening δ U) x ε := by
  obtain ⟨t, ht⟩ := lt_iSup_iff.1 h
  obtain ⟨s, hs⟩ := lt_iSup_iff.1 ht
  obtain ⟨⟨hσt, htS, hσs, hsS⟩, hlt⟩ := lt_iSup_iff.1 hs
  have hinner := pathExitTime_innerDomain_le_boundaryApproachTime hU hfr hδ (startAt x ω)
  have hmem : ∀ r : ℝ≥0, boundaryApproachTime U δ (startAt x ω) ≤ r →
      (r : ℝ≥0∞) ≤ pathExitTime (thickening δ U) (startAt x ω) →
      r ∈ Icc (pathExitTime (innerDomain U δ) (startAt x ω)).toNNReal
        (pathExitTime (thickening δ U) (startAt x ω)).toNNReal := by
    intro r h₁ h₂
    refine ⟨?_, ENNReal.le_toNNReal_of_coe_le h₂ hS⟩
    simpa using ENNReal.toNNReal_mono ENNReal.coe_ne_top (hinner.trans h₁)
  refine ⟨s, hmem s hσs hsS, t, hmem t hσt htS, ?_⟩
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε] at hlt
  rwa [dist_comm]

/-- **Lemma 7.4, (7.7)**: for a bounded Lipschitz domain `U` of `ℝ^d`, `d ≥ 1`, and `ε > 0`,
`lim_{δ → 0+} sup_{x ∈ U} P_x[sup{|B_t - B_s| : σ^δ ≤ t, s ≤ S^δ} > ε] = 0`, for the speed-2 Brownian motion
`B = startAt x ω` from `x` under the Wiener measure (the event measured by outer measure). -/
theorem tendsto_oscillation (hd : 1 ≤ d) {U : Set (Euc d)} (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun δ : ℝ => ⨆ x ∈ U,
      euclideanWienerLaw d {ω | ENNReal.ofReal ε < oscillationSup U δ (startAt x ω)}) (𝓝[>] 0) (𝓝 0) := by
  have hUo : IsOpen U := hU.1.1
  have hfr : (frontier U).Nonempty := frontier_nonempty_of_isBounded hd hU.1.2.1 hUb
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  by_cases htop : η = ⊤
  · exact Eventually.of_forall fun _ => htop ▸ le_top
  obtain ⟨a, ha, hosc⟩ := uniform_speedTwo_boundary_oscillation hd hU.2 hUo hUb hε
    (ENNReal.toReal_pos hη.ne' htop)
  filter_upwards [Ioc_mem_nhdsGT ha] with δ hδ
  refine iSup₂_le fun x hx => ?_
  calc euclideanWienerLaw d {ω | ENNReal.ofReal ε < oscillationSup U δ (startAt x ω)}
      ≤ euclideanWienerLaw d (speedTwoOscillationEvent (innerDomain U δ) (thickening δ U) x ε) := by
        refine measure_mono_ae ?_
        filter_upwards [ae_pathExitTime_ne_top hd (hUb.thickening (δ := δ)) x] with ω hS hω
        exact mem_speedTwoOscillationEvent_of_lt_oscillationSup hUo hfr hδ.1.le hε.le hS hω
    _ ≤ ENNReal.ofReal η.toReal := hosc δ hδ.1 hδ.2 δ hδ.1 hδ.2 x hx
    _ = η := ENNReal.ofReal_toReal htop

end ParameterizedWalk.Revised
