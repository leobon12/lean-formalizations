import AlmostSureLFPP.SkelB4

/-!
# Exact statements of the steps B10 to B13: from the rate to almost sure convergence

**Remarks.**
* B10 is about ALL curves in `Q_R`, both directions, factor `1+ρ`, ends within `ρ`, nothing about traces (`LCon`). Geodesics are not enough for B12, and a geodesic for `ε` is not one for a grid point.
* B12: `StB12L` is its deterministic part (one realization); `b12_of_ch` (`SkelChSeamB`) derives B12 from B10, B11, `B12L`.
* B13 is stated for all families of weights `g ε → g₀` locally uniformly with a common bound. So the same statement serves mollified `f`, the plain `f` for the sharp cutoff and the heat kernel. `all_weights` is the deterministic part, proved from J19c; `b13_of_ch` derives B13 from J20g, J20, J19c, B11.
* The statements of B10, B12, B13 are `StB10c`, `StB12c`, `StB13c` (`SkelChB`): `q` is the charge.

**Derivation of B10** (constants in this order). Given `R, M, ρ`. `u = ρ/10`, `s = min(1, ρ/(10ψ(M+1)))`. `StRatec` (`SkelChB2`) for `h + f` with `f` from a countable dense family (`J20g`: a statement "for all worlds"): on the grid `ε_n = n^{-A}`, `v_n = A log₂ n`, the failures are summable for `Aγ > 1`; `A` depends on `f` (through `γ`), and this is allowed: the grid may depend on `f`.
Crossing cost of `Q_{R+3} \ Q_{R+2}`: `≥ c(ω) > 0` for `D` and for all large `n`. This uses `StRatec` with `f = 0`, or only the lower part of the convergence, `D` separating. Direction `f_λ`: `|f_λ| ≤ s` on `Q_{R+1}`, `≥ -s` on `Q_{R+5}`, `≥ λ - s` on `Q_{R+3} \ Q_{R+2}`, `e^{ψ(λ-s)}c > e^{ψs}(M+1)`. `λ` depends on `ω`: countable union.
An `F`-curve `P` in `Q_R` from `x` to `y` is replaced by the minimizer for `e^{ψf_λ}F` among the curves in `Q_{R+4}`; it stays in `Q_{R+3}`, so `GeoPart` with `R+3` applies. Its partner has ends within `2^{-αv}` and `G`-length `≤ e^{2ψs}(1+u) len_F P`. Real `ε` between grid points: J13, J14 change `T_ε` by `e^{o(1)}` on all curves in `Q_{R+4}`, and `a_ε/a_{ε_n} → 1` by D1, J17.
For `F = T_ε` the minimizer exists since `T_ε` is a continuous Riemannian metric; for `F = D` by lower semicontinuity (`J19b`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Skel
variable {d : ℕ}

/-- **B11 (large shells)**: almost surely `D_h` has contact with one constant (random) in infinitely many shells `A_{4^j}(0)`; every charge. This form, for every real `q`, is used and proved for `d = 2` (`Shl.main_two`); in general `q` has to be the charge: `StB11c`. -/
def StB11 (d : ℕ) : Prop := 2 ≤ d → ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsLQGMetric ψ q D → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P → ∀ᵐ ω ∂P, SInf (D (h ω)).toExtMetric

/-- **B12, deterministic part**: local comparison of all curves in both directions and `S_∞` give the lsc convergence.
(Lower limit: near-minimal curves which leave every cube are cut at `∂Q_R`; the limits of the two pieces are joined in the shells of `S_∞` inside `Q_R`. `D(x,y) = ∞` is allowed.) -/
def StB12L (d : ℕ) : Prop := 2 ≤ d → ∀ (ψ : ℝ) (D : LSCMetric (Space d)) (φ : Scale → C(Space d, ℝ)), D.toExtMetric.IsLength → EucCont D.toExtMetric → SInf D.toExtMetric →
  (∀ R M ρ : ℝ, 0 < ρ → ∀ᶠ ε in Assembly.smallScales, LCon (pathMet ψ (φ ε)) D.toExtMetric R M ρ ∧ LCon D.toExtMetric (pathMet ψ (φ ε)) R M ρ) → LscConverges (fun ε p => lfppDist ψ (φ ε) p) D

/-! ### Derivations -/

theorem psi_pos {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) : 0 < ψ := by
  cases hD with
  | plane h _ => exact h
  | higher h _ _ => exact h

theorem eucCont_of {D : ExtMetric (Space d)} (h : Continuous D.val) : EucCont D := fun _ _ _ hP _ => h.comp_continuousOn hP.2

theorem epi_of_lscConverges {F : Scale → Space d × Space d → ℝ≥0∞} {E : Space d × Space d → ℝ≥0∞} (H : LscConverges F E) {ε : ℕ → Scale} (hε : Tendsto ε atTop Assembly.smallScales) : Assembly.EpiConverges (fun n => F (ε n)) E := by
  refine ⟨fun p x hp => H.lower ε (ST.tendsto_smallScales.1 hε) x.1 x.2 (fun n => (p n).1) (fun n => (p n).2) hp.fst_nhds hp.snd_nhds, fun x => ?_⟩
  obtain ⟨xs, ys, hx, hy, h⟩ := H.recovery ε (ST.tendsto_smallScales.1 hε) x.1 x.2
  exact ⟨fun n => (xs n, ys n), hx.prodMk_nhds hy, h⟩

theorem lscConverges_of_epi {F : Scale → Space d × Space d → ℝ≥0∞} {E : Space d × Space d → ℝ≥0∞} (H : ∀ ε : ℕ → Scale, Tendsto ε atTop Assembly.smallScales → Assembly.EpiConverges (fun n => F (ε n)) E) : LscConverges F E :=
  ⟨fun ε hε x y xs ys hx hy => (H ε (ST.tendsto_smallScales.2 hε)).1 (fun n => (xs n, ys n)) (x, y) (hx.prodMk_nhds hy), fun ε hε x y => by
    obtain ⟨p, hp, h⟩ := (H ε (ST.tendsto_smallScales.2 hε)).2 (x, y)
    exact ⟨fun n => (p n).1, fun n => (p n).2, hp.fst_nhds, hp.snd_nhds, h⟩⟩

/-- limits of path metrics are lower semicontinuous (`LSC d` is compact, limits are unique) -/
theorem lsc_of_epi {ψ : ℝ} {φ : ℕ → C(Space d, ℝ)} {E : Space d × Space d → ℝ≥0∞} (H : Assembly.EpiConverges (fun n p => lfppDist ψ (φ n) p) E) : LowerSemicontinuous E := by
  have : CompactSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).1
  have : TopologicalSpace.MetrizableSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).2.1
  let _ : MetricSpace (LSC d) := TopologicalSpace.metrizableSpaceMetric (LSC d)
  obtain ⟨E', -, s, hs, h⟩ := isCompact_univ.tendsto_subseq (x := fun n => pLSC ψ (φ n)) fun _ => mem_univ _
  have h1 := (lsc_tendsto_iff _ _).1 h
  simp only [Function.comp_apply, pLSC_apply] at h1
  have e : E = E' := by
    funext x
    refine le_antisymm ?_ ?_
    · obtain ⟨p, hp, h2⟩ := h1.2 x
      -- extend the recovery sequence of the subsequence by the constant `x`
      classical
      let p' : ℕ → Space d × Space d := fun n => if h : ∃ k, s k = n then p h.choose else x
      have hp'k : ∀ k, p' (s k) = p k := fun k => by
        have h3 : ∃ j, s j = s k := ⟨k, rfl⟩
        simp only [p', dite_eq_left h3]
        exact congrArg p (hs.injective h3.choose_spec)
      have hp' : Tendsto p' atTop (𝓝 x) := by
        intro U hU
        obtain ⟨N, hN⟩ := eventually_atTop.1 (hp.eventually hU)
        refine mem_map.2 (mem_atTop_sets.2 ⟨s N, fun n hn => ?_⟩)
        change p' n ∈ U
        by_cases h3 : ∃ k, s k = n
        · obtain ⟨k, rfl⟩ := h3
          rw [hp'k]; exact hN k (hs.le_iff_le.1 hn)
        · simp only [p', dite_eq_right h3]; exact mem_of_mem_nhds hU
      refine (H.1 p' x hp').trans ((liminf_le_liminf_of_le hs.tendsto_atTop).trans ?_)
      change liminf ((fun n => lfppDist ψ (φ n) (p' n)) ∘ s) atTop ≤ _
      refine le_of_eq ((Tendsto.congr (fun k => ?_) h2).liminf_eq)
      simp only [Function.comp_apply, hp'k]
    · obtain ⟨p, hp, h2⟩ := H.2 x
      exact (h1.1 (p ∘ s) x (hp.comp hs.tendsto_atTop)).trans_eq (h2.comp hs.tendsto_atTop).liminf_eq
  exact e ▸ E'.2

/-- **J19c ⇒ all bounded weights, one realization**: from the countable dense family to all `g ε → g₀`. -/
theorem all_weights (h19 : StJ19c d) (hd : 2 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) {f : ℕ → C(Space d, ℝ)} (hf : IsDir f) {D : LSCMetric (Space d)} (hl : D.toExtMetric.IsLength) (hc : EucCont D.toExtMetric) (hS : SInf D.toExtMetric) {φ : Scale → C(Space d, ℝ)}
    (H : ∀ i, LscConverges (fun ε p => lfppDist ψ (φ ε + f i) p) (expWeight ψ (f i) D)) {g : Scale → C(Space d, ℝ)} {g₀ : C(Space d, ℝ)} {B : ℝ} (hB : ∀ ε x, |g ε x| ≤ B) (hg : Tendsto g Assembly.smallScales (𝓝 g₀)) :
    LscConverges (fun ε p => lfppDist ψ (φ ε + g ε) p) (expWeight ψ g₀ D) := by
  refine lscConverges_of_epi fun ε hε => ?_
  have h1 : ∀ i, Assembly.EpiConverges (fun n p => lfppDist ψ (φ (ε n) + f i) p) (expWeight ψ (f i) D) := fun i => epi_of_lscConverges (H i) hε
  refine h19 hd ψ f D (fun n => φ (ε n)) ⟨hψ, le_rfl, hf, hl, hc, fun i => ⟨expWeight ψ (f i) D, lsc_of_epi (h1 i)⟩, fun i => ?_, fun i p => ?_⟩ hS (fun n => g (ε n)) g₀ B (fun n => hB _) (hg.comp hε)
  · refine (lsc_tendsto_iff _ _).2 ?_
    simp only [pLSC_apply]
    exact h1 i
  · simp only [inv_one, ENNReal.ofReal_one, one_mul]
    exact ⟨le_rfl, le_rfl⟩

end AlmostSureLFPP.Skel
