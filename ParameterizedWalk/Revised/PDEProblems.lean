import ParameterizedWalk.Frozen.Theorem113Statement
import ParameterizedWalk.Frozen.Theorem114Statement
import ParameterizedWalk.Frozen.DiscreteEnergy
import ParameterizedWalk.Walk.ReferenceGraph
import ParameterizedWalk.Tiling.SingularSet
import ParameterizedWalk.NonVacuity.Hypotheses
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.Topology.MetricSpace.HolderNorm

/-!
# The discrete problems and the hypotheses of the revised §1.5 (Theorems 1.13, 1.14)

Support for `ParameterizedWalk/Paper/S1.lean` (packet PW2-M1). The revised §1.5 (PDF p. 6) has: `µ` a non-negative Radon
measure on `D` and `ν` a signed measure on `D` such that `µ, |ν|` satisfy the decay condition (1.15) with a common exponent
`δ̄ ∈ [0, 1)`; `u_C ∈ C^{1,1-δ̄}(D)` with `-Δu_C + u_C µ = ν` weakly; for large `n`, `u^n_D : V̄_n[U] → ℝ` solves (1.20), resp.
minimizes (1.22).

* `extendCells`: a function on `V̄[U]`, extended by `0` to all vertices; (1.20) and (1.22) only read the values on `V̄[U]`;
* `SolvesPrintedPDE`: (1.20) for `u : V̄[U] → ℝ` and the signed measure `ν` (`ν(P_v)` is the value of the signed measure);
  `solvesPrintedPDE_iff`: it is the frozen `SolvesDiscretePDE` with `ν = ν⁺ - ν⁻` (Jordan decomposition) for the extension;
* `IsPrintedMinimizer`: (1.22) for `u : V̄[U] → ℝ` (minimal energy among the functions on `V̄[U]` with the boundary values);
  `IsPrintedMinimizer.isDiscreteEnergyMinimizer`: once a finite-energy admissible function exists, it is the frozen
  `IsDiscreteEnergyMinimizer` for the extension;
* `hasBoundedDensity_of_memLp`, `hasBoundedSignedDensity_of_memLp`: the printed densities `dµ/dλ_d = b`, `dν/dλ_d = f` with
  `b, f ∈ L^∞(D)` give the frozen `HasBoundedDensity`, `HasBoundedSignedDensity` (bounded measurable representatives);
* `decayCondition_posPart`, `decayCondition_negPart`, `decayCondition_mono_const`: the decay of `|ν|` gives that of `ν^±`;
* `isC1HolderOn_mono_exponent`: `C^{1,β}(D) ⊆ C^{1,α}(D)` for `α ≤ β` (on compact sets); `IsC1HolderUniformOn`, the uniform
  class, is contained in the local class.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

open BouRabeeGwynne

namespace ParameterizedWalk.Revised

variable {d : ℕ}

/-! ## Functions on `V̄[U]` -/

section Discrete

variable (T : OrthogonalTiling d) (U : Set (Euc d))

open Classical in
/-- A function on `V̄[U]`, extended by `0` to the other vertices. -/
noncomputable def extendCells (u : closedCellsMeeting T U → ℝ) : T.V → ℝ :=
  fun w => if h : w ∈ closedCellsMeeting T U then u ⟨w, h⟩ else 0

variable {T U}

@[simp] lemma extendCells_coe (u : closedCellsMeeting T U → ℝ) (v : closedCellsMeeting T U) :
    extendCells T U u v = u v := by
  simp [extendCells, v.2]

/-- The discrete Laplacian at `v` reads only `v` and its neighbours. -/
lemma discreteLaplacian_congr {f g : T.V → ℝ} {v : T.V} (hv : f v = g v) (h : ∀ w, T.adj v w → f w = g w) :
    discreteLaplacian T f v = discreteLaplacian T g v := by
  unfold discreteLaplacian
  refine tsum_congr fun w => ?_
  by_cases hvw : T.adj v w
  · rw [hv, h w hvw]
  · rw [conductanceReal_of_not_adj T hvw, zero_mul, zero_mul]

/-- At `v ∈ V[U]` the Laplacian of a function only depends on its values on `V̄[U]`. -/
lemma discreteLaplacian_congr_of_mem {f g : T.V → ℝ} {v : T.V} (hv : v ∈ cellsMeeting T U)
    (h : ∀ w ∈ closedCellsMeeting T U, f w = g w) : discreteLaplacian T f v = discreteLaplacian T g v :=
  discreteLaplacian_congr (h v (subset_closedCellsMeeting T U hv)) fun w hw =>
    h w (mem_closedCellsMeeting_of_adj T hv hw)

/-- The energy (1.22) only depends on the values on `V̄[U]`. -/
lemma discreteEnergy_congr {μ : Measure (Euc d)} {f g : T.V → ℝ} (h : ∀ w ∈ closedCellsMeeting T U, f w = g w) :
    discreteEnergy T U μ f = discreteEnergy T U μ g := by
  unfold discreteEnergy
  congr 1
  · congr 1
    refine tsum_congr fun p => ?_
    by_cases hp : touchingEdge T (cellsMeeting T U) p.1 p.2
    · have hp' : p ∈ {p : T.V × T.V | touchingEdge T (cellsMeeting T U) p.1 p.2} := hp
      rw [Set.indicator_of_mem hp', Set.indicator_of_mem hp']
      have h1 : p.1 ∈ closedCellsMeeting T U := by
        rcases hp.2 with h1 | h2
        · exact subset_closedCellsMeeting T U h1
        · exact mem_closedCellsMeeting_of_adj T h2 (T.toTilingData.adj_symm hp.1)
      have h2 : p.2 ∈ closedCellsMeeting T U := by
        rcases hp.2 with h1 | h2
        · exact mem_closedCellsMeeting_of_adj T h1 hp.1
        · exact subset_closedCellsMeeting T U h2
      simp only [h p.1 h1, h p.2 h2]
    · have hp' : p ∉ {p : T.V × T.V | touchingEdge T (cellsMeeting T U) p.1 p.2} := hp
      rw [Set.indicator_of_notMem hp', Set.indicator_of_notMem hp']
  · refine tsum_congr fun v => ?_
    by_cases hv : v ∈ cellsMeeting T U
    · rw [indicator_of_mem hv, indicator_of_mem hv, h v (subset_closedCellsMeeting T U hv)]
    · rw [indicator_of_notMem hv, indicator_of_notMem hv]

/-- The extension of the restriction agrees on `V̄[U]`. -/
lemma extendCells_restrict (f : T.V → ℝ) : ∀ w ∈ closedCellsMeeting T U,
    extendCells T U (fun v : closedCellsMeeting T U => f v) w = f w := fun w hw => by
  simp [extendCells, hw]

/-! ### (1.20) -/

/-- **The discrete problem (1.20)** for `u : V̄[U] → ℝ`: `-Δ^G_a u(v) + µ(P_v) u(v) = ν(P_v)` on `V[U]` and `u = u_C` on
`∂V[U]`, with `ν` a signed measure (`ν(P_v)` its value), `µ(P_v)` the real mass, and the Laplacian (1.14) of `u` (which at
`v ∈ V[U]` only reads `V̄[U]`; `extendCells`). -/
def SolvesPrintedPDE (μ : Measure (Euc d)) (ν : SignedMeasure (Euc d)) (uC : Euc d → ℝ)
    (u : closedCellsMeeting T U → ℝ) : Prop :=
  (∀ v : closedCellsMeeting T U, (v : T.V) ∈ cellsMeeting T U →
      -discreteLaplacian T (extendCells T U u) v + (μ (T.cell v).carrier).toReal * u v = ν (T.cell v).carrier) ∧
    ∀ v : closedCellsMeeting T U, (v : T.V) ∈ boundaryCellsMeeting T U → u v = uC (T.pos v)

/-- `ν(P) = ν⁺(P) - ν⁻(P)` for the cells. -/
lemma signedMeasure_cell_eq (ν : SignedMeasure (Euc d)) (v : T.V) :
    ν (T.cell v).carrier = cellMass T ν.toJordanDecomposition.posPart v - cellMass T ν.toJordanDecomposition.negPart v :=
  ν.apply_eq_posPart_real_sub_negPart_real (T.cell v).compact.isClosed.measurableSet

/-- **(1.20) is the frozen `SolvesDiscretePDE`** with `ν₁ - ν₂ = ν⁺ - ν⁻`, for the extension by `0`. -/
theorem solvesPrintedPDE_iff {μ : Measure (Euc d)} {ν : SignedMeasure (Euc d)} {uC : Euc d → ℝ}
    {u : closedCellsMeeting T U → ℝ} :
    SolvesPrintedPDE μ ν uC u ↔ SolvesDiscretePDE T U μ ν.toJordanDecomposition.posPart
      ν.toJordanDecomposition.negPart uC (extendCells T U u) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · have hvc : v ∈ closedCellsMeeting T U := subset_closedCellsMeeting T U hv
      have h := h1 ⟨v, hvc⟩ hv
      have he : extendCells T U u v = u ⟨v, hvc⟩ := by simp [extendCells, hvc]
      rw [he, ← signedMeasure_cell_eq]
      exact h
    · have hvc : v ∈ closedCellsMeeting T U := Or.inr hv
      have := h2 ⟨v, hvc⟩ hv
      simpa [extendCells, hvc] using this
  · rintro ⟨h1, h2⟩
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · have := h1 v hv
      rw [extendCells_coe, ← signedMeasure_cell_eq] at this
      simpa [cellMass] using this
    · have := h2 v hv
      rwa [extendCells_coe] at this

/-- The restriction of a solution of the frozen problem solves (1.20). -/
theorem solvesPrintedPDE_of_solvesDiscretePDE {μ : Measure (Euc d)} {ν : SignedMeasure (Euc d)} {uC : Euc d → ℝ}
    {f : T.V → ℝ} (h : SolvesDiscretePDE T U μ ν.toJordanDecomposition.posPart ν.toJordanDecomposition.negPart uC f) :
    SolvesPrintedPDE μ ν uC (fun v : closedCellsMeeting T U => f v) := by
  rw [solvesPrintedPDE_iff]
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · rw [discreteLaplacian_congr_of_mem hv (extendCells_restrict f), extendCells_restrict f v
      (subset_closedCellsMeeting T U hv)]
    exact h1 v hv
  · rw [extendCells_restrict f v (Or.inr hv)]
    exact h2 v hv

/-! ### (1.22) -/

/-- **The minimization problem (1.22)** for `u : V̄[U] → ℝ`: `u = u_C` on `∂V[U]`, and the energy
`∑_{e ∈ Ē[U]} a(e)∇u(e)² + ∑_{v ∈ V[U]} µ(P_v)u(v)²` (`discreteEnergy`, in `ℝ≥0∞`) of `u` is at most that of every
`f : V̄[U] → ℝ` with `f = u_C` on `∂V[U]`. -/
def IsPrintedMinimizer (μ : Measure (Euc d)) (uC : Euc d → ℝ) (u : closedCellsMeeting T U → ℝ) : Prop :=
  (∀ v : closedCellsMeeting T U, (v : T.V) ∈ boundaryCellsMeeting T U → u v = uC (T.pos v)) ∧
    ∀ f : closedCellsMeeting T U → ℝ, (∀ v : closedCellsMeeting T U, (v : T.V) ∈ boundaryCellsMeeting T U →
      f v = uC (T.pos v)) → discreteEnergy T U μ (extendCells T U u) ≤ discreteEnergy T U μ (extendCells T U f)

/-- The restriction of a frozen minimizer is a minimizer of (1.22). -/
theorem isPrintedMinimizer_of_isDiscreteEnergyMinimizer {μ : Measure (Euc d)} {uC : Euc d → ℝ} {f : T.V → ℝ}
    (h : IsDiscreteEnergyMinimizer T U μ uC f) : IsPrintedMinimizer μ uC (fun v : closedCellsMeeting T U => f v) := by
  obtain ⟨hb, -, hmin⟩ := h
  refine ⟨fun v hv => hb v hv, fun g hg => ?_⟩
  rw [discreteEnergy_congr (extendCells_restrict f)]
  refine hmin _ fun v hv => ?_
  have hvc : v ∈ closedCellsMeeting T U := Or.inr hv
  simpa [extendCells, hvc] using hg ⟨v, hvc⟩ hv

/-- **A minimizer of (1.22) is a frozen minimizer** once some admissible function has finite energy. -/
theorem IsPrintedMinimizer.isDiscreteEnergyMinimizer {μ : Measure (Euc d)} {uC : Euc d → ℝ}
    {u : closedCellsMeeting T U → ℝ} (h : IsPrintedMinimizer μ uC u) {f₀ : T.V → ℝ}
    (hf₀ : ∀ v ∈ boundaryCellsMeeting T U, f₀ v = uC (T.pos v)) (hfin : discreteEnergy T U μ f₀ < ⊤) :
    IsDiscreteEnergyMinimizer T U μ uC (extendCells T U u) := by
  obtain ⟨hb, hmin⟩ := h
  have hle : ∀ f : T.V → ℝ, (∀ v ∈ boundaryCellsMeeting T U, f v = uC (T.pos v)) →
      discreteEnergy T U μ (extendCells T U u) ≤ discreteEnergy T U μ f := by
    intro f hf
    rw [← discreteEnergy_congr (extendCells_restrict f)]
    exact hmin _ fun v hv => hf v hv
  refine ⟨fun v hv => ?_, (hle f₀ hf₀).trans_lt hfin, hle⟩
  have hvc : v ∈ closedCellsMeeting T U := Or.inr hv
  simpa [extendCells, hvc] using hb ⟨v, hvc⟩ hv

end Discrete

/-! ## The measures of §1.5 -/

section Measures

variable {D : Set (Euc d)}

/-- Decay is monotone in the constant. -/
theorem decayCondition_mono_const {μ : Measure (Euc d)} {δ C C' : ℝ} (h : DecayCondition D μ δ C) (hC : C ≤ C') :
    DecayCondition D μ δ C' := by
  obtain ⟨h0, h1, hC0, hμ⟩ := h
  refine ⟨h0, h1, hC0.trans_le hC, fun z hz r hr hr1 => (hμ z hz r hr hr1).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hr _)

/-- Decay passes to a smaller measure. -/
theorem decayCondition_mono_measure {μ μ' : Measure (Euc d)} {δ C : ℝ} (h : DecayCondition D μ δ C) (hle : μ' ≤ μ) :
    DecayCondition D μ' δ C := by
  obtain ⟨h0, h1, hC0, hμ⟩ := h
  exact ⟨h0, h1, hC0, fun z hz r hr hr1 => (hle _).trans (hμ z hz r hr hr1)⟩

lemma posPart_le_totalVariation (ν : SignedMeasure (Euc d)) : ν.toJordanDecomposition.posPart ≤ ν.totalVariation :=
  fun s => by
    rw [SignedMeasure.totalVariation, Measure.coe_add, Pi.add_apply]
    exact le_self_add

lemma negPart_le_totalVariation (ν : SignedMeasure (Euc d)) : ν.toJordanDecomposition.negPart ≤ ν.totalVariation :=
  fun s => by
    rw [SignedMeasure.totalVariation, Measure.coe_add, Pi.add_apply]
    exact le_add_self

/-- The positive part of a signed measure with decaying total variation decays. -/
theorem decayCondition_posPart {ν : SignedMeasure (Euc d)} {δ C : ℝ} (h : DecayCondition D ν.totalVariation δ C) :
    DecayCondition D ν.toJordanDecomposition.posPart δ C :=
  decayCondition_mono_measure h (posPart_le_totalVariation ν)

/-- The negative part of a signed measure with decaying total variation decays. -/
theorem decayCondition_negPart {ν : SignedMeasure (Euc d)} {δ C : ℝ} (h : DecayCondition D ν.totalVariation δ C) :
    DecayCondition D ν.toJordanDecomposition.negPart δ C :=
  decayCondition_mono_measure h (negPart_le_totalVariation ν)

/-- A bounded measurable representative of an `L^∞` function, which is nonnegative if the function is a.e. -/
lemma exists_bounded_measurable_of_memLp {μ : Measure (Euc d)} {b : Euc d → ℝ} (hb : MemLp b ⊤ μ) :
    ∃ b' : Euc d → ℝ, Measurable b' ∧ (∃ M, ∀ x, |b' x| ≤ M) ∧ b' =ᵐ[μ] b ∧
      ((0 ≤ᵐ[μ] b) → ∀ x, 0 ≤ b' x) := by
  set M : ℝ := (eLpNorm b ⊤ μ).toReal with hM
  have hbound : ∀ᵐ x ∂μ, |b x| ≤ M := by
    have := ae_le_eLpNormEssSup (f := b) (μ := μ)
    filter_upwards [this] with x hx
    rw [hM, eLpNorm_exponent_top]
    have hfin : eLpNormEssSup b μ ≠ ⊤ := by
      have := hb.2
      rw [eLpNorm_exponent_top] at this
      exact this.ne
    rw [← ENNReal.ofReal_le_iff_le_toReal hfin, ← Real.norm_eq_abs, ← ofReal_norm] at *
    exact hx
  set g := hb.1.mk b with hg
  have hgm : Measurable g := hb.1.stronglyMeasurable_mk.measurable
  have hgb : g =ᵐ[μ] b := hb.1.ae_eq_mk.symm
  classical
  by_cases hpos : 0 ≤ᵐ[μ] b
  · refine ⟨fun x => max 0 (min (g x) M), ?_, ⟨M, fun x => ?_⟩, ?_, fun _ x => le_max_left _ _⟩
    · exact measurable_const.max (hgm.min measurable_const)
    · have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le hM0 (min_le_right _ _)
    · filter_upwards [hgb, hbound, hpos] with x h1 h2 h3
      simp only [h1]
      have h3' : 0 ≤ b x := h3
      rw [min_eq_left ((le_abs_self _).trans h2), max_eq_right h3']
  · refine ⟨fun x => max (-M) (min (g x) M), ?_, ⟨M, fun x => ?_⟩, ?_, fun h => absurd h hpos⟩
    · exact measurable_const.max (hgm.min measurable_const)
    · have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
    · filter_upwards [hgb, hbound] with x h1 h2
      simp only [h1]
      rw [abs_le] at h2
      rw [min_eq_left h2.2, max_eq_right h2.1]

/-- **`dµ/dλ_d = b` with `b ∈ L^∞(D)`, `b ≥ 0`** (printed form) gives the frozen `HasBoundedDensity`. -/
theorem hasBoundedDensity_of_memLp {μ : Measure (Euc d)} {b : Euc d → ℝ} (hb : MemLp b ⊤ (volume.restrict D))
    (hb0 : 0 ≤ᵐ[volume.restrict D] b)
    (hμ : μ = (volume.restrict D).withDensity fun x => ENNReal.ofReal (b x)) : HasBoundedDensity D μ := by
  obtain ⟨b', hm, ⟨M, hM⟩, hae, hpos⟩ := exists_bounded_measurable_of_memLp hb
  refine ⟨b', hm, hpos hb0, ⟨M, fun x => (le_abs_self _).trans (hM x)⟩, ?_⟩
  rw [hμ]
  refine withDensity_congr_ae ?_
  filter_upwards [hae] with x hx
  rw [hx]

/-- **`dν/dλ_d = f` with `f ∈ L^∞(D)`** (printed form, `ν = λ_d|_D.withDensityᵥ f`), on a bounded `D`, gives the frozen
`HasBoundedSignedDensity` for the Jordan parts. -/
theorem hasBoundedSignedDensity_of_memLp (hDb : Bornology.IsBounded D) {ν : SignedMeasure (Euc d)} {f : Euc d → ℝ}
    (hf : MemLp f ⊤ (volume.restrict D)) (hν : ν = (volume.restrict D).withDensityᵥ f) :
    HasBoundedSignedDensity D ν.toJordanDecomposition.posPart ν.toJordanDecomposition.negPart := by
  obtain ⟨f', hm, ⟨M, hM⟩, hae, -⟩ := exists_bounded_measurable_of_memLp hf
  have hfin : IsFiniteMeasure (volume.restrict D) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact hDb.measure_lt_top
  have hint : Integrable f (volume.restrict D) := hf.integrable le_top
  refine ⟨f', hm, ⟨M, hM⟩, fun s hs _ => ?_⟩
  have h1 := ν.apply_eq_posPart_real_sub_negPart_real hs
  have h2 : ν s = ∫ x in s, f x ∂(volume.restrict D) := by
    rw [hν, withDensityᵥ_apply hint hs]
  change (ν.toJordanDecomposition.posPart s).toReal - (ν.toJordanDecomposition.negPart s).toReal = _
  rw [← Measure.real, ← Measure.real, ← h1, h2, Measure.restrict_restrict hs]
  refine integral_congr_ae ?_
  have h3 : ∀ᵐ x ∂(volume.restrict (s ∩ D)), f' x = f x :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_right hae
  filter_upwards [h3] with x hx
  exact hx.symm

/-- **`dµ/dλ_d = b` for some `b ∈ L^∞(D)` with `b ≥ 0`** (Theorems 1.13(1),(2), 1.14(1), as printed): `µ` has the density
`b` with respect to `λ_d` restricted to `D`. -/
def HasLInftyDensity (D : Set (Euc d)) (μ : Measure (Euc d)) : Prop :=
  ∃ b : Euc d → ℝ, MemLp b ⊤ (volume.restrict D) ∧ 0 ≤ᵐ[volume.restrict D] b ∧
    μ = (volume.restrict D).withDensity fun x => ENNReal.ofReal (b x)

/-- **`dν/dλ_d = f` for some `f ∈ L^∞(D)`** (Theorem 1.13(1),(2), as printed): the signed measure `ν` has the density `f`
with respect to `λ_d` restricted to `D`. -/
def HasLInftySignedDensity (D : Set (Euc d)) (ν : SignedMeasure (Euc d)) : Prop :=
  ∃ f : Euc d → ℝ, MemLp f ⊤ (volume.restrict D) ∧ ν = (volume.restrict D).withDensityᵥ f

theorem HasLInftyDensity.hasBoundedDensity {μ : Measure (Euc d)} (h : HasLInftyDensity D μ) :
    HasBoundedDensity D μ :=
  let ⟨_, hb, hb0, hμ⟩ := h
  hasBoundedDensity_of_memLp hb hb0 hμ

theorem HasLInftySignedDensity.hasBoundedSignedDensity (hDb : Bornology.IsBounded D) {ν : SignedMeasure (Euc d)}
    (h : HasLInftySignedDensity D ν) :
    HasBoundedSignedDensity D ν.toJordanDecomposition.posPart ν.toJordanDecomposition.negPart :=
  let ⟨_, hf, hν⟩ := h
  hasBoundedSignedDensity_of_memLp hDb hf hν

end Measures

/-! ## Hölder classes -/

/-- The uniform class `C^{1,α}` on `D`: `C¹` on `D` with an `α`-Hölder bound for the derivative on all of `D`. This is the
other possible reading of the printed `C^{1,α}(D)`; it is contained in the local class `IsC1HolderOn`
(`IsC1HolderUniformOn.isC1HolderOn`), so results stated for the local class hold for it. -/
def IsC1HolderUniformOn (u : Euc d → ℝ) (D : Set (Euc d)) (α : ℝ≥0) : Prop :=
  ContDiffOn ℝ 1 u D ∧ ∃ C : ℝ≥0, HolderOnWith C α (fderiv ℝ u) D

theorem IsC1HolderUniformOn.isC1HolderOn {u : Euc d → ℝ} {D : Set (Euc d)} {α : ℝ≥0}
    (h : IsC1HolderUniformOn u D α) : IsC1HolderOn u D α :=
  ⟨h.1, fun _ hK _ => let ⟨C, hC⟩ := h.2; ⟨C, hC.mono hK⟩⟩

/-- `C^{1,β}(D) ⊆ C^{1,α}(D)` for `α ≤ β` (the local classes: Hölder bounds on compact subsets). -/
theorem isC1HolderOn_mono_exponent {u : Euc d → ℝ} {D : Set (Euc d)} {α β : ℝ≥0} (h : IsC1HolderOn u D β)
    (hαβ : α ≤ β) : IsC1HolderOn u D α :=
  ⟨h.1, fun K hK hKc => HolderOnWith.exists_holderOnWith_of_le (h.2 K hK hKc) hαβ hKc.isBounded⟩

end ParameterizedWalk.Revised
