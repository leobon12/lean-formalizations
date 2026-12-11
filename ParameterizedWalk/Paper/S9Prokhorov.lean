import ParameterizedWalk.Joint.LaplaceLaws
import ParameterizedWalk.Joint.UniformProkhorov
import ParameterizedWalk.Domain.P3Traj
import Mathlib.Probability.HasCondDistrib
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# The numbered entries of §9.2 (packet PW2-P3): Lemmas 9.15, 9.16, Notations 9.17, 9.18, Propositions 9.19–9.21

Revised paper of 7 Dec 2026 (`source/parameterized-walk-2026-12-07.pdf`), §9.2 "Uniform Convergence in Prokhorov
Distance", PDF pp. 61–63 (text lines 3889–4069). Rulings W30–W40 (track T3, W34).

Encodings used throughout:
* "probability measures on `[-N, N]^d × [0, ∞)`" (Lemmas 9.15, 9.16) are probability measures on `ℝ^d × [0, ∞)`
  (`Euc d × ℝ≥0`, the space of the joint laws `(B_T, A_T)` of Corollary 9.12) carried by the box `[-N, N]^d × [0, ∞)`;
  for `λ = (l, s) ∈ ℝ^d × [0, ∞)` and `x = (y, a)`, `λ · x = ⟪l, y⟫ + s a`;
* `P(E)` (Notation 9.17) is Mathlib's `LevyProkhorov (ProbabilityMeasure E)`; its metric induces the topology of Mathlib's
  `ProbabilityMeasure E` (convergence in distribution) when `E` is separable, so convergence in `P(E)` is stated in
  `ProbabilityMeasure E`, and the Prokhorov distance `d_Pr` is `levyProkhorovEDist` (with values in `[0, ∞]`) when a
  supremum of distances is involved;
* "measurable probability kernel `K : E → P(F)`" (Notation 9.18) is a Mathlib `Kernel E F` with `IsMarkovKernel`;
  `µK = K ∘ₘ µ` (`Measure.bind`), `µ ⊗ K = µ ⊗ₘ K` (`Measure.compProd`); "the conditional law of `Y` given `X` is `K(X)`"
  is Mathlib's `HasCondDistrib Y X K P`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Metric InnerProductSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace

open BouRabeeGwynne

namespace ParameterizedWalk.Paper

variable {d : ℕ}

/-! ## Lemma 9.15 -/

/-- The box `[-N, N]^d` lies in the closed ball of radius `√d · max(N, 0)`. -/
theorem lemma_9_15_norm_le {x : Euc d} {N : ℝ} (h : ∀ i, |x i| ≤ N) : ‖x‖ ≤ Real.sqrt d * max N 0 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, (max N 0) ^ 2 := Finset.sum_le_sum fun i _ => by
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((h i).trans (le_max_left _ _)) 2
  calc Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤ Real.sqrt (∑ _i : Fin d, (max N 0) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d * max N 0 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (le_max_right _ _)]

/-- A measure carried by the box `[-N, N]^d × [0, ∞)` is carried by `{‖y‖ ≤ √d max(N, 0)} × [0, ∞)`. -/
theorem lemma_9_15_ballTime {N : ℝ} {P : Measure (Euc d × ℝ≥0)}
    (hP : P {p | ∀ i, |p.1 i| ≤ N}ᶜ = 0) : P (ballTime d (Real.sqrt d * max N 0))ᶜ = 0 :=
  measure_mono_null (fun _ hp hbox => hp (lemma_9_15_norm_le hbox)) hP

/-- **Lemma 9.15**. Revised paper, PDF p. 61.
Printed: let `µ, ν` be two probability measures on `[-N, N]^d × [0, ∞)` such that for all
`λ = (λ_1, …, λ_{d+1}) ∈ ℝ^d × [0, ∞)`, `∫ e^{-λ·x} dµ(x) = ∫ e^{-λ·x} dν(x)` (9.42); then `µ = ν`.
Lean: encoding (module header): probability measures on `ℝ^d × [0, ∞)` carried by the box, `λ = (l, s)`,
`λ · x = ⟪l, y⟫ + s a`. Proof: `measure_eq_of_integral_laplaceKernel_eq` (Stone–Weierstrass for the multiplicative
family of Laplace kernels on the compact-times-closed set `{‖y‖ ≤ √d max(N, 0)} × [0, ∞)`; the printed Cramér–Wold and
[Billingsley, Thm 22.2] route is not needed). -/
theorem lemma_9_15 {N : ℝ} {μ ν : Measure (Euc d × ℝ≥0)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ {p | ∀ i, |p.1 i| ≤ N}ᶜ = 0) (hν : ν {p | ∀ i, |p.1 i| ≤ N}ᶜ = 0)
    (h : ∀ (l : Euc d) (s : ℝ≥0), ∫ p, Real.exp (-(⟪l, p.1⟫ + s * p.2)) ∂μ =
      ∫ p, Real.exp (-(⟪l, p.1⟫ + s * p.2)) ∂ν) :
    μ = ν :=
  measure_eq_of_integral_laplaceKernel_eq (lemma_9_15_ballTime hμ)
    (lemma_9_15_ballTime hν) h

/-! ## Lemma 9.16 -/

/-- **Lemma 9.16**. Revised paper, PDF p. 62.
Printed: let `A` be an index set and, for each `n ∈ ℕ` and `α ∈ A`, `µ^n_α`, `µ_α` probability measures on
`[-N, N]^d × [0, ∞)` such that for all `λ ∈ ℝ^d × [0, ∞)`, `lim_{n → ∞} sup_{α ∈ A} |∫ e^{-λ·x} dµ^n_α - ∫ e^{-λ·x} dµ_α| = 0`
(9.44), and the family `{µ_α}_{α ∈ A} ∪ {µ^n_α}_{α ∈ A, n ∈ ℕ}` is tight; then `lim_{n → ∞} sup_{α ∈ A} d_Pr(µ^n_α, µ_α) = 0`
(9.45).
Lean: encoding (module header) for the measures and `λ · x`; the suprema are taken in `[0, ∞]` (of `ofReal |…|` and of
`levyProkhorovEDist`); tightness is Mathlib's `IsTightMeasureSet` of the union of the two families; `d_Pr` is the
Lévy–Prokhorov distance on `ℝ^d × [0, ∞)` with the product (max) metric. Proof:
`forall_eventually_levyProkhorovEDist_le_of_laplace` (subsequence and compactness argument, Lemma 9.15) after reading the
tightness on the time coordinate (a compact set of `ℝ^d × [0, ∞)` has bounded times). -/
theorem lemma_9_16 {A : Type*} {N : ℝ} (μn : ℕ → A → Measure (Euc d × ℝ≥0)) (μ : A → Measure (Euc d × ℝ≥0))
    [∀ n α, IsProbabilityMeasure (μn n α)] [∀ α, IsProbabilityMeasure (μ α)]
    (hμn : ∀ n α, μn n α {p | ∀ i, |p.1 i| ≤ N}ᶜ = 0) (hμ : ∀ α, μ α {p | ∀ i, |p.1 i| ≤ N}ᶜ = 0)
    (hconv : ∀ (l : Euc d) (s : ℝ≥0), Tendsto (fun n => ⨆ α, ENNReal.ofReal
      |∫ p, Real.exp (-(⟪l, p.1⟫ + s * p.2)) ∂μn n α - ∫ p, Real.exp (-(⟪l, p.1⟫ + s * p.2)) ∂μ α|) atTop (𝓝 0))
    (htight : IsTightMeasureSet (range μ ∪ range fun q : ℕ × A => μn q.1 q.2)) :
    Tendsto (fun n => ⨆ α, levyProkhorovEDist (μn n α) (μ α)) atTop (𝓝 0) := by
  set N' : ℝ := Real.sqrt d * max N 0
  have htime : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ α, (∀ n, μn n α {p | R < p.2} ≤ ε) ∧ μ α {p | R < p.2} ≤ ε := by
    intro ε hε
    obtain ⟨K, hK, hKε⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 htight ε hε
    obtain ⟨R, hR⟩ := (hK.image continuous_snd).bddAbove
    have hsub : {p : Euc d × ℝ≥0 | R < p.2} ⊆ Kᶜ := fun p hp hpK => by
      have := hR (mem_image_of_mem Prod.snd hpK)
      exact absurd hp (not_lt.2 this)
    refine ⟨R, fun α => ⟨fun n => (measure_mono hsub).trans (hKε _ (Or.inr ⟨(n, α), rfl⟩)),
      (measure_mono hsub).trans (hKε _ (Or.inl ⟨α, rfl⟩))⟩⟩
  have hconv' : ∀ (l : Euc d) (s : ℝ≥0), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ α,
      |∫ p, laplaceKernel l s p ∂(μn n α) - ∫ p, laplaceKernel l s p ∂(μ α)| ≤ ε := by
    intro l s ε hε
    have h := (hconv l s).eventually (ge_mem_nhds (show (0 : ℝ≥0∞) < ENNReal.ofReal ε by simpa using hε))
    filter_upwards [h] with n hn α
    have := (le_iSup (fun α => ENNReal.ofReal
      |∫ p, Real.exp (-(⟪l, p.1⟫ + s * p.2)) ∂μn n α - ∫ p, Real.exp (-(⟪l, p.1⟫ + s * p.2)) ∂μ α|) α).trans hn
    exact (ENNReal.ofReal_le_ofReal_iff hε.le).1 this
  have hmain := forall_eventually_levyProkhorovEDist_le_of_laplace (N := N') μn μ
    (fun n α => lemma_9_15_ballTime (hμn n α)) (fun α => lemma_9_15_ballTime (hμ α))
    htime hconv'
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  by_cases htop : ε = ⊤
  · exact Eventually.of_forall fun n => by simp [htop]
  filter_upwards [hmain ε.toReal (ENNReal.toReal_pos hε.ne' htop)] with n hn
  rw [ENNReal.ofReal_toReal htop] at hn
  exact iSup_le hn

/-! ## Notation 9.17 -/

/-- **Notation 9.17**. Revised paper, PDF p. 62.
Printed: for a Polish space `E` we let `P(E)` denote the space of probability measures on `E` with the Prokhorov metric.
Lean: literal: Mathlib's type `LevyProkhorov (ProbabilityMeasure E)` of the probability measures on `E` with the
Lévy–Prokhorov (Prokhorov) metric `levyProkhorovDist` (`notation_9_17_dist`; a metric space for Borel `E`,
`notation_9_17_eq_of_dist_eq_zero`); `E` carries a metric, the Prokhorov metric being defined from a compatible metric of the
Polish space. For separable `E` its topology is that of convergence in distribution (`notation_9_17_homeomorph`,
Mathlib's `LevyProkhorov.probabilityMeasureHomeomorph`), which is how convergence in `P(E)` is used in Lemma 9.16 and
Propositions 9.19–9.21. -/
abbrev notation_9_17 (E : Type*) [MeasurableSpace E] [PseudoEMetricSpace E] : Type _ :=
  LevyProkhorov (ProbabilityMeasure E)

/-- The distance of `P(E)` is the Lévy–Prokhorov (Prokhorov) distance. -/
theorem notation_9_17_dist {E : Type*} [MeasurableSpace E] [PseudoEMetricSpace E] [OpensMeasurableSpace E]
    (μ ν : notation_9_17 E) :
    dist μ ν = levyProkhorovDist (μ.toMeasure : Measure E) (ν.toMeasure : Measure E) :=
  rfl

/-- For a Borel space `E`, the Prokhorov distance separates the points of `P(E)` (Mathlib's metric space instance
`levyProkhorovDist_metricSpace_probabilityMeasure`). -/
theorem notation_9_17_eq_of_dist_eq_zero {E : Type*} [MeasurableSpace E] [PseudoEMetricSpace E] [BorelSpace E]
    {μ ν : notation_9_17 E} (h : dist μ ν = 0) : μ = ν :=
  eq_of_dist_eq_zero h

/-- For separable `E`, the identity of probability measures is a homeomorphism from `ProbabilityMeasure E` (topology of
convergence in distribution) to `P(E)` (Prokhorov metric). -/
noncomputable def notation_9_17_homeomorph (E : Type*) [MeasurableSpace E] [PseudoMetricSpace E]
    [OpensMeasurableSpace E] [TopologicalSpace.SeparableSpace E] : ProbabilityMeasure E ≃ₜ notation_9_17 E :=
  LevyProkhorov.probabilityMeasureHomeomorph

/-! ## Notation 9.18 -/

/-- **Notation 9.18**. Revised paper, PDF p. 62.
Printed: let `E, F` be Polish spaces, `µ ∈ P(E)`, `K : E → P(F)` a measurable probability kernel; let `(X, Y)` be a random
variable such that `X ∼ µ` and the conditional law of `Y` given `X` is `K(X)`; then the law of `Y` is denoted `µK` and the
law of the pair `(X, Y)` is denoted `µ ⊗ K`.
Lean: literal, as the pair `(µK, µ ⊗ K) = (K ∘ₘ µ, µ ⊗ₘ K)` (Mathlib's `Measure.bind`, `Measure.compProd`) for a Mathlib
kernel `K` (Markov kernels are the measurable maps `E → P(F)` for the Giry σ-algebra); the printed description is
`notation_9_18_hasLaw` (for every `(X, Y)` with `X ∼ µ` and conditional law `K` of `Y` given `X`, Mathlib's
`HasCondDistrib`, the laws of `Y` and `(X, Y)` are `µK` and `µ ⊗ K`, so the notation is well defined) and
`notation_9_18_exists` (such a pair exists). -/
noncomputable def notation_9_18 {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] (μ : Measure E)
    (K : Kernel E F) : Measure F × Measure (E × F) :=
  (K ∘ₘ μ, μ ⊗ₘ K)

/-- Notation 9.18: if `X ∼ µ` and the conditional law of `Y` given `X` is `K`, then `Y ∼ µK` and `(X, Y) ∼ µ ⊗ K`. -/
theorem notation_9_18_hasLaw {E F Ω : Type*} [MeasurableSpace E] [MeasurableSpace F] [MeasurableSpace Ω]
    {μ : Measure E} [IsProbabilityMeasure μ] {K : Kernel E F} [IsMarkovKernel K] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → E} {Y : Ω → F} (hX : HasLaw X μ P) (hY : HasCondDistrib Y X K P) :
    HasLaw Y (notation_9_18 μ K).1 P ∧ HasLaw (fun ω => (X ω, Y ω)) (notation_9_18 μ K).2 P := by
  have hXY : HasLaw (fun ω => (X ω, Y ω)) (μ ⊗ₘ K) P := hX.prodMk_of_hasCondDistrib hY
  refine ⟨?_, hXY⟩
  have hsnd : HasLaw (Prod.snd : E × F → F) (K ∘ₘ μ) (μ ⊗ₘ K) :=
    ⟨measurable_snd.aemeasurable, Measure.snd_compProd μ K⟩
  exact hsnd.comp hXY

/-- Notation 9.18: a pair `(X, Y)` as in the notation exists (the coordinates under `µ ⊗ K`). -/
theorem notation_9_18_exists {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] (μ : Measure E)
    [IsProbabilityMeasure μ] (K : Kernel E F) [IsMarkovKernel K] :
    HasLaw (Prod.fst : E × F → E) μ (μ ⊗ₘ K) ∧ HasCondDistrib (Prod.snd : E × F → F) Prod.fst K (μ ⊗ₘ K) := by
  have hfst : (μ ⊗ₘ K).map Prod.fst = μ := Measure.fst_compProd μ K
  refine ⟨⟨measurable_fst.aemeasurable, hfst⟩, ⟨measurable_id.aemeasurable, ?_⟩⟩
  rw [hfst]
  exact Measure.map_id

/-- `µK` is a probability measure (Notation 9.18). -/
instance notation_9_18_fst_isProbabilityMeasure {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) [IsProbabilityMeasure μ] (K : Kernel E F) [IsMarkovKernel K] :
    IsProbabilityMeasure (notation_9_18 μ K).1 := by
  unfold notation_9_18; infer_instance

/-- `µ ⊗ K` is a probability measure (Notation 9.18). -/
instance notation_9_18_snd_isProbabilityMeasure {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) [IsProbabilityMeasure μ] (K : Kernel E F) [IsMarkovKernel K] :
    IsProbabilityMeasure (notation_9_18 μ K).2 := by
  unfold notation_9_18; infer_instance

/-! ## Proposition 9.19 -/

/-- **Proposition 9.19**. Revised paper, PDF p. 62.
Printed: let `E, F` be Polish spaces, `µ_n, µ ∈ P(E)` with `µ_n → µ`, and `Q_n, Q : E → P(F)` measurable probability
kernels such that `x_n → x ⇒ Q_n(x_n) → Q(x)` (9.48); then `µ_n Q_n → µQ` and `µ_n ⊗ Q_n → µ ⊗ Q` (cited to
[Kal02, Cor 5.28]).
Lean: encoding (module header): Polish = `PolishSpace` with its Borel σ-algebra; `P(·)` = `ProbabilityMeasure` (its
topology is that of the Prokhorov metric, Notation 9.17); kernels = Markov kernels, `Q(x)` read in `P(F)` through
`P3.kernelPM`; `µQ`, `µ ⊗ Q` as in Notation 9.18 (`notation_9_18`). The citation is not used. Proof: the extended
continuous mapping theorem (`tendsto_integral_of_continuous_convergence`) applied to `x ↦ ∫ φ(x, y) dQ_n(x)(y)` and, inside,
to `y ↦ φ(x_k, y)`, after upgrading (9.48) to all `u(k) → ∞` (`P3.tendsto_of_forall_seq_tendsto`);
`P3.weakTendsto_compProd_of_continuous_convergence`, `P3.weakTendsto_bind_of_continuous_convergence`. -/
theorem proposition_9_19 {E F : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace F] [PolishSpace F] [MeasurableSpace F] [BorelSpace F]
    {μs : ℕ → ProbabilityMeasure E} {μ : ProbabilityMeasure E} (hμ : Tendsto μs atTop (𝓝 μ))
    {Qs : ℕ → Kernel E F} {Q : Kernel E F} [∀ n, IsMarkovKernel (Qs n)] [IsMarkovKernel Q]
    (hQ : ∀ (xs : ℕ → E) (x : E), Tendsto xs atTop (𝓝 x) →
      Tendsto (fun n => P3.kernelPM (Qs n) (xs n)) atTop (𝓝 (P3.kernelPM Q x))) :
    @Tendsto ℕ (ProbabilityMeasure F) (fun n => ⟨(notation_9_18 (μs n : Measure E) (Qs n)).1, inferInstance⟩)
        atTop (𝓝 ⟨(notation_9_18 (μ : Measure E) Q).1, inferInstance⟩) ∧
      @Tendsto ℕ (ProbabilityMeasure (E × F))
        (fun n => ⟨(notation_9_18 (μs n : Measure E) (Qs n)).2, inferInstance⟩) atTop
        (𝓝 ⟨(notation_9_18 (μ : Measure E) Q).2, inferInstance⟩) := by
  have hL : WeakTendsto atTop (fun n => (μs n : Measure E)) (μ : Measure E) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ
  have hκ : ∀ (xs : ℕ → E) (x : E), Tendsto xs atTop (𝓝 x) → WeakTendsto atTop (fun n => Qs n (xs n)) (Q x) :=
    fun xs x hx => ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hQ xs x hx)
  exact ⟨ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
      (P3.weakTendsto_bind_of_continuous_convergence hL hκ),
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
      (P3.weakTendsto_compProd_of_continuous_convergence hL hκ)⟩

/-! ## Proposition 9.20 -/

/-- **Proposition 9.20**. Revised paper, PDF pp. 62–63.
Printed: let `E` be a Polish space and `P_n, P : E → P(E)` measurable probability kernels such that
`x_n → x ⇒ P_n(x_n) → P(x)` (9.49); let `Q_n, Q : E → P(E^ℕ)` send `x` to the law of the Markov chain with kernel `P_n`
(resp. `P`) started from `x`; then `x_n → x ⇒ Q_n(x_n) → Q(x)` (9.50).
Lean: encoding (module header) for Polish spaces, kernels and `P(·)`; `E^ℕ = ℕ → E` with the product topology;
`Q(x) = P3.markovChainLaw P x`, Mathlib's Ionescu–Tulcea trajectory law (`Kernel.traj`) of the kernels
`(x_0, …, x_n) ↦ P(x_n)` from `x` (coordinate `0` is the initial state, the post-initial reading of the printed proof
is `proposition_9_20_postInitial`; its law on the first `m + 1` coordinates is
`Kernel.partialTraj`, `P3.markovChainLaw_map_frestrictLe`, built by `(X_0, …, X_{m+1}) ∼ (X_0, …, X_m) ⊗ P(X_m)`,
`P3.partialTraj_chainKernel_succ_apply`). Proof: the printed induction (9.51)–(9.52) on the number of states, each step
by Proposition 9.19 (`P3.weakTendsto_partialTraj_chainKernel`, peeling off the last state instead of the first), and the
reduction from `E^ℕ` to the first `m + 1` coordinates (left implicit in the paper): a closed set of `E^ℕ` is the
decreasing intersection of the cylinders over the closures of its projections, so the portmanteau `limsup` bound passes
to `E^ℕ` (`P3.weakTendsto_of_forall_weakTendsto_map_frestrictLe`). -/
theorem proposition_9_20 {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {Ps : ℕ → Kernel E E} {P : Kernel E E} [∀ n, IsMarkovKernel (Ps n)] [IsMarkovKernel P]
    (hP : ∀ (xs : ℕ → E) (x : E), Tendsto xs atTop (𝓝 x) →
      Tendsto (fun n => P3.kernelPM (Ps n) (xs n)) atTop (𝓝 (P3.kernelPM P x))) :
    ∀ (xs : ℕ → E) (x : E), Tendsto xs atTop (𝓝 x) →
      @Tendsto ℕ (ProbabilityMeasure (ℕ → E)) (fun n => ⟨P3.markovChainLaw (Ps n) (xs n), inferInstance⟩) atTop
        (𝓝 ⟨P3.markovChainLaw P x, inferInstance⟩) := by
  intro xs x hx
  have hκ : ∀ (xs : ℕ → E) (x : E), Tendsto xs atTop (𝓝 x) → WeakTendsto atTop (fun n => Ps n (xs n)) (P x) :=
    fun xs x hx => ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hP xs x hx)
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr (P3.weakTendsto_markovChainLaw hκ hx)

/-- Proposition 9.20 for the laws of the post-initial states `(X_1, X_2, …)` (the reading of the printed proof, whose
`Q^m_n(x)` are the laws of the first `m` post-initial states): the image of `Q_n(x_n)` under the shift
`ω ↦ (ω_{k+1})_k` converges to that of `Q(x)` (continuous mapping theorem). -/
theorem proposition_9_20_postInitial {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E]
    [BorelSpace E] {Ps : ℕ → Kernel E E} {P : Kernel E E} [∀ n, IsMarkovKernel (Ps n)] [IsMarkovKernel P]
    (hP : ∀ (xs : ℕ → E) (x : E), Tendsto xs atTop (𝓝 x) →
      Tendsto (fun n => P3.kernelPM (Ps n) (xs n)) atTop (𝓝 (P3.kernelPM P x))) :
    ∀ (xs : ℕ → E) (x : E), Tendsto xs atTop (𝓝 x) →
      Tendsto (fun n => ProbabilityMeasure.map (⟨P3.markovChainLaw (Ps n) (xs n), inferInstance⟩ :
          ProbabilityMeasure (ℕ → E)) (fun ω k => ω (k + 1))) atTop
        (𝓝 (ProbabilityMeasure.map (⟨P3.markovChainLaw P x, inferInstance⟩ : ProbabilityMeasure (ℕ → E))
          (fun ω k => ω (k + 1)))) := by
  intro xs x hx
  have hcont : Continuous fun (ω : ℕ → E) (k : ℕ) => ω (k + 1) := continuous_pi fun k => continuous_apply (k + 1)
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (proposition_9_20 hP xs x hx) hcont

/-! ## Proposition 9.21 -/

section Proposition921

open scoped PiCountable

/-- The metric used on `(E × F)^ℕ` in Proposition 9.21 (`PiCountable`, `d(ω, ω') = ∑_k min(2^{-k}, d(ω_k, ω'_k))`)
induces the product topology. -/
theorem proposition_9_21_productTopology (X : Type*) [PseudoEMetricSpace X] :
    (PseudoEMetricSpace.toUniformSpace : UniformSpace (ℕ → X)).toTopologicalSpace = Pi.topologicalSpace :=
  rfl

/-- **Proposition 9.21**. Revised paper, PDF p. 63.
Printed: let `E, F` be Polish spaces with `E` compact, `π_E : E × F → E` the projection, `y ∈ F`, and
`P_n, P : E → P(E × F)` measurable probability kernels such that `P` is continuous and
`lim_{n → ∞} sup_{z ∈ E} d_Pr(P_n(z), P(z)) = 0` (9.53); let `Q_n, Q : E → P((E × F)^ℕ)` send `x` to the law of the Markov
chain with transition kernel `P_n ∘ π_E` (resp. `P ∘ π_E`) started from `(x, y)`, with the product topology on
`(E × F)^ℕ`; then `lim_{n → ∞} sup_{z ∈ E} d_Pr(Q_n(z), Q(z)) = 0` (9.54).
Lean: encoding (module header): `E`, `F` metric spaces that are Polish, `E` compact; `d_Pr` = `levyProkhorovEDist`
(suprema in `[0, ∞]`) for the max metric on `E × F` and, on `(E × F)^ℕ`, for Mathlib's metric `PiCountable`
(`∑_k min(2^{-k}, d)`, which induces the product topology, `proposition_9_21_productTopology`; with `E` compact and `Q`
continuous, (9.54) does not depend on the choice of a compatible metric); `P` continuous as a map into `P(E × F)`;
`P_n ∘ π_E = (P_n).comap Prod.fst`; `Q_n(z) = P3.markovChainLaw ((P_n).comap Prod.fst) (z, y)` as in Proposition 9.20.
Proof: the printed one: Proposition 9.20 with `P_n = P` gives the continuity of `Q`; if (9.54) fails there are
`ε > 0`, `n_k → ∞` and `z_k → z` (compactness of `E`) with `d_Pr(Q_{n_k}(z_k), Q(z_k)) ≥ ε`; (9.53) and the continuity of
`P` give (9.49) for the kernels `P_{n_k} ∘ π_E`, so Proposition 9.20 gives `Q_{n_k}(z_k) → Q(z)`, a contradiction
(`P3.tendsto_iSup_levyProkhorovEDist_markovChainLaw`; Lévy–Prokhorov convergence and weak convergence agree on separable
spaces). -/
theorem proposition_9_21 {E F : Type*} [MetricSpace E] [PolishSpace E] [CompactSpace E] [MeasurableSpace E]
    [BorelSpace E] [MetricSpace F] [PolishSpace F] [MeasurableSpace F] [BorelSpace F] (y : F)
    {Ps : ℕ → Kernel E (E × F)} {P : Kernel E (E × F)} [∀ n, IsMarkovKernel (Ps n)] [IsMarkovKernel P]
    (hPc : Continuous (P3.kernelPM P))
    (hunif : Tendsto (fun n => ⨆ z, levyProkhorovEDist (Ps n z) (P z)) atTop (𝓝 0)) :
    Tendsto (fun n => ⨆ z, levyProkhorovEDist
      (P3.markovChainLaw ((Ps n).comap Prod.fst (measurable_fst : Measurable (Prod.fst : E × F → E))) (z, y))
      (P3.markovChainLaw (P.comap Prod.fst (measurable_fst : Measurable (Prod.fst : E × F → E))) (z, y)))
      atTop (𝓝 0) :=
  P3.tendsto_iSup_levyProkhorovEDist_markovChainLaw y hPc hunif

end Proposition921

end ParameterizedWalk.Paper
