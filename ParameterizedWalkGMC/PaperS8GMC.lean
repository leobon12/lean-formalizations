import ParameterizedWalkGMC.S8GMCSetting
import ParameterizedWalkGMC.S8GMCAssembly
import ParameterizedWalk.Paper.S1Walk
import HigherDimLQGMetric.Thm13.Coupling

/-!
# Propositions 8.9 and 8.10 of the revised paper: GMC-related tilings (packet PW2-G)

Revised paper of 7 Dec 2026 (`source/parameterized-walk-2026-12-07.pdf`), §8.2, PDF p. 54 (text lines 3419–3465). Rulings
W30–W39 (W37: this downstream workspace; W39: the PCAF is every `A` with `IsRevuzPCAF`, its full support derived).

The setting of §8.2 (`ParameterizedWalkGMC/S8GMCSetting.lean`): `d ≥ 2`, `γ ∈ (0, √(2d) − √(2d−2))` (`InGMCRange d γ`),
bounded domains `U ⋐ V ⋐ D` with `U` Lipschitz (`Revised.Domains d U V D`), `h` a whole-space log-correlated Gaussian field
with `h_1(0) = 0` (`IsNormalizedLGF h P`, on any probability space), `µ_{h,γ} = gmcOn γ (h ω) D` its γ-GMC on `D`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace ParameterizedWalk.Paper

open BouRabeeGwynne HigherDimLQGMetric ParameterizedWalkGMC

variable {d : ℕ}

/-! ## Proposition 8.9 -/

/-- **Proposition 8.9** (the walk on GMC-weighted tilings converges to Liouville Brownian motion). Revised paper, PDF p. 54.
Printed: in the setting of §8.2, "in the finite shape-condition case of Theorem 1.8, take `µ = µ_{h,γ}`. For almost every `h`,
with `h` and the tilings fixed, the linearly interpolated walk with exponential holding times of rate `π(v)/µ_{h,γ}(P_v)`,
stopped on leaving `U`, converges in law in the uniform topology, uniformly over starting points in `U`, to the time change of
speed 2 Brownian motion with Revuz measure `µ_{h,γ}`, stopped on leaving `U`."
Lean: encoding. The conclusion is that of Theorem 1.8 (`theorem_1_8_of_isAdmissible`, `Revised.UniformConvergenceInf`: the
walk on `(V̄_n[V], Ē_n[V])` with rate `π(v)/µ_{h,γ}(P_v)`, every continuous version, the printed start rule for every
enumeration `e`, laws on `C_∞` with the uniform metric, `lim_n sup_{z ∈ U} d^Pr(µ^{n,z}, µ^z) = 0`) for `µ = µ_{h,γ}`, in the
finite shape-condition case (`∀ n, Finite (G n).V`, `definition_1_6 G`), for every PCAF `A` of `µ_{h,γ}` (`IsRevuzPCAF`,
ruling W39: its full support is derived, not assumed). "For almost every `h`, with `h` and the tilings fixed": one exceptional
null set of fields, outside which the conclusion holds for every tiling sequence, every enumeration and every PCAF (the strong
order of quantifiers). The field: `IsNormalizedLGF h P` (whole-space LGF with `h_1(0) = 0`, any probability space); its γ-GMC on
`D` is `gmcOn γ (h ω) D = (canonGMC γ (h ω)).restrict D` (`isGMCOf_gmcOn`). The standing "`D` a domain" of §8.2 is not used
and left out (only "`D` bounded open" of `Revised.Domains`), which strengthens the statement.
Proof: `theorem_1_8_of_isAdmissible`, case (3), with `ae_isAdmissible` (a.s. `IsAdmissible D µ_{h,γ}`: decay condition from
`lbm_a1` ([BG25] Lemma A.2, (8.27): `InGMCRange.exponent_gt`); full support of the PCAF from `lbm_a4` ([BG25] Theorem 5.12
(B3), strict increase from every start) through `GMCTilings.ae_measurePCAF_eq_pwClock'` with the speed-2 factor). -/
theorem proposition_8_9 {U V D : Set (Euc d)} (hS : Revised.Domains d U V D) {γ : ℝ} (hγ : InGMCRange d γ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, ∀ (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G D), (∀ n, Finite (G n).V) →
      definition_1_6 G → ∀ (e : (n : ℕ) → (G n).V → ℕ) (A : BrownianPath d → ℝ≥0 → ℝ≥0),
        IsRevuzPCAF D (gmcOn γ (h ω) D) A →
          Revised.UniformConvergenceInf G hG.locallyFinite V (gmcOn γ (h ω) D) U D A e := by
  filter_upwards [ae_isAdmissible hS.two_le hγ hh] with ω hω G hG hfin hshape e A hA
  exact theorem_1_8_of_isAdmissible hS (hω D hS.isOpen_D hS.bounded_D) hG hfin (Or.inr (Or.inr hshape)) e hA

/-- **Proposition 8.9, non-vacuity of the PCAF**: almost surely `µ_{h,γ}` has a PCAF on `D` (PW's `measurePCAF`), so the
universal quantifier over `A` in `proposition_8_9` is not empty. -/
theorem proposition_8_9_exists_pcaf {U V D : Set (Euc d)} (hS : Revised.Domains d U V D) {γ : ℝ} (hγ : InGMCRange d γ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, IsRevuzPCAF D (gmcOn γ (h ω) D) (measurePCAF (gmcOn γ (h ω) D) D) := by
  filter_upwards [ae_isAdmissible hS.two_le hγ hh] with ω hω
  exact (hω D hS.isOpen_D hS.bounded_D).isRevuzPCAF_measurePCAF hS.two_le hS.isOpen_D hS.bounded_D |>.1

/-- **Proposition 8.9, admissibility** (its proof's claim "`µ_{h,γ}` is admissible in the sense of Definition 1.3"): almost
surely `µ_{h,γ}` satisfies the printed Definition 1.3 on `D` (decay condition (1.15) and full quasi-support). -/
theorem proposition_8_9_admissible {U V D : Set (Euc d)} (hS : Revised.Domains d U V D) {γ : ℝ} (hγ : InGMCRange d γ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, definition_1_3 D (gmcOn γ (h ω) D) := by
  filter_upwards [ae_definition_1_3 hS.two_le hγ hh] with ω hω
  exact hω D hS.isOpen_D hS.bounded_D

/-! ## Proposition 8.10 -/

/-- **Proposition 8.10** (GMC-sampled Voronoi tilings). Revised paper, PDF p. 54.
Printed: in the setting of §8.2, "for `m ∈ ℕ` let `Λ_m` be a Poisson point process on `D` with intensity `mµ_{h,γ}`
conditional on `h`. Form the Voronoi tessellation using `Λ_m` and retain the full cells that meet `V`. Almost surely, for all
sufficiently large `m` these cells form finite tiling graphs satisfying the shape condition, and their mesh tends to zero as
`m → ∞`."
Lean: encoding. `Λ_m` conditional on `h`: GMCTilings' frozen `IsCoxGiven h (Λ m) (fun g => m • µ_{g,γ})` (the joint law of
`(h, Λ_m)` is `P(h ∈ A, Λ_m ∈ B) = ∫_{h ∈ A} PPP(m µ_{h,γ})(B) dP`), for each `m ∈ ℕ` separately: the joint law of the
sequence `(Λ_m)_m` is not specified in the paper, and the statement holds for every joint law. The configurations are
GMCTilings' `Config` (counting measures); the Voronoi tessellation is that of the atoms `nuclei (Λ m ω)`; the retained cells are
the full Voronoi cells `voronoiCell` of the atoms in `retained (nuclei (Λ m ω)) V` (cells meeting `V`). "For all sufficiently
large `m` these cells form finite tiling graphs": there is `m₀` such that, for every `n`, the orthogonal tiling `G n` is the
Voronoi patch of the atoms of `Λ_{m₀+n}` whose vertex set is exactly the retained atoms (`IsVoronoiPatch`, `range pos`), and
`G n` is finite. "Satisfying the shape condition": `definition_1_6 G` (one `C`, `α` for all `n`). "Their mesh tends to zero":
part of `IsTilingSequenceFor G V`, which also records what makes Theorem 1.8 applicable "with ambient domain `V`": each `G n`
covers `V` with zero perimeter at `∞` and has bounded union of cells. The field and `µ_{h,γ}` as in Proposition 8.9; the
standing "`D` a domain" of §8.2 is not used (only "`D` bounded open" of `Revised.Domains`), which strengthens the statement;
the standing "`U` Lipschitz" is a hypothesis, as printed (the field `lipschitz` of `Revised.Domains`).
Proof ([BRG25] Remark 1.2, Proposition 1.1, Lemma 5.1 and Lemma 8.8, all proved here): two-sided ball bounds of `µ_{h,γ}` on a
neighbourhood of `V̄` (upper: `lbm_a1`; lower: `ae_canonGMC_ball_ge_uniform`, a union-bound refinement of LBMHigherDim's
dyadic lower bound); per-`m` failure probabilities of separation (two-point Mecke formula, `pppLaw_bad_le`) and of covering
(void probabilities), summable over `m ∈ ℕ` (`tsum_pppLaw_bad_ne_top`); conditional Borel–Cantelli for every joint law
(`ae_eventually_notMem_of_isCoxGiven`); off the failure events, inner and outer radius bounds of the retained cells
(`LocalSepCover`) and the tilings (`exists_retainedTilings`). -/
theorem proposition_8_10 {U V D : Set (Euc d)} (hS : Revised.Domains d U V D) {γ : ℝ} (hγ : InGMCRange d γ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsNormalizedLGF h P) (Λ : ℕ → Ω → GMCTilings.Config (Euc d))
    (hΛ : ∀ m : ℕ, GMCTilings.IsCoxGiven h (Λ m) (fun g => (m : ℝ≥0∞) • gmcOn γ g D) P) :
    ∀ᵐ ω ∂P, ∃ m₀ : ℕ, ∃ G : ℕ → OrthogonalTiling d,
      (∀ n, GMCTilings.IsVoronoiPatch (GMCTilings.nuclei (Λ (m₀ + n) ω)) (G n) ∧
        Set.range (G n).pos = retained (GMCTilings.nuclei (Λ (m₀ + n) ω)) V) ∧
      IsTilingSequenceFor G V ∧ (∀ n, Finite (G n).V) ∧ definition_1_6 G := by
  filter_upwards [ae_exists_retainedTilings hS.two_le hγ hh hS Λ hΛ] with ω hω
  obtain ⟨m₀, G, h1, h2, h3, h4⟩ := hω
  exact ⟨m₀, G, h1, h2, h3, (definition_1_6_iff h2.bounded).2 h4⟩

/-- **Proposition 8.10, non-vacuity of the hypotheses**: for every normalized LGF `h` on `(Ω, P)`, the Poisson "rain" on
`Ω × Config(ℝ^d × ℝ)` (GMCTilings' `isCoxGiven_rain`: one Poisson process of intensity `µ_{h,γ} ⊗ Leb` given `h`, sliced at
height `m`) gives a field `h'` with the law of `h` (again a normalized LGF) and processes `Λ_m`, `m ∈ ℕ`, all on one
probability space, with `Λ_m` a Poisson point process of intensity `m µ_{h',γ}` conditional on `h'`. -/
theorem proposition_8_10_nonvacuous (hd : 2 ≤ d) (γ : ℝ) {D : Set (Euc d)} (hD : MeasurableSet D)
    (hDb : Bornology.IsBounded D) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hh : IsNormalizedLGF h P) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P') (h' : Ω' → DistRd d)
      (Λ : ℕ → Ω' → GMCTilings.Config (Euc d)),
      IsNormalizedLGF h' P' ∧ P'.map h' = P.map h ∧
        ∀ m : ℕ, GMCTilings.IsCoxGiven h' (Λ m) (fun g => (m : ℝ≥0∞) • gmcOn γ g D) P' := by
  set I : DistRd d → Measure (Euc d) := fun g => gmcOn γ g D with hIdef
  have hI : Measurable I :=
    (GMCTilings.Poisson.measurable_config_restrict hD).comp (LBMHigherDim.measurable_canonGMC' γ)
  have hσ : ∀ g, SigmaFinite (I g) := fun g => by
    have := isFiniteMeasure_gmcIntensity hd γ hDb 1 g
    have e : (((1 : ℕ) : ℝ≥0∞) • gmcOn γ g D) = I g := by simp [hIdef]
    rw [e] at this
    infer_instance
  have hhm : Measurable h := hh.1.measurable
  refine ⟨Ω × GMCTilings.Config (Euc d × ℝ), inferInstance,
    P ⊗ₘ (GMCTilings.Poisson.pppKernel (GMCTilings.Poisson.measurable_rainIntensity hI)
      fun f => (have := hσ f; GMCTilings.Poisson.sigmaFinite_rainIntensity (I f))).comap h hhm,
    inferInstance, h ∘ Prod.fst, fun m ω => GMCTilings.Poisson.rainSlice (m : ℝ) ω.2, ?_, ?_, fun m => ?_⟩
  · refine HigherDimLQGMetric.l8_isNormalizedLGF_of_map_eq (hhm.comp measurable_fst) hh ?_
    rw [← Measure.map_map hhm measurable_fst, ← Measure.fst, Measure.fst_compProd]
  · rw [← Measure.map_map hhm measurable_fst, ← Measure.fst, Measure.fst_compProd]
  · have hC := GMCTilings.Poisson.isCoxGiven_rain P hhm hI hσ (m : ℝ)
    have e : (fun f => ENNReal.ofReal (m : ℝ) • I f) = fun g => (m : ℝ≥0∞) • gmcOn γ g D := by
      funext g
      rw [ENNReal.ofReal_natCast]
    rw [e] at hC
    exact hC

end ParameterizedWalk.Paper
