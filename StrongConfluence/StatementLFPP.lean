import StrongConfluence.StatementAssignment
import NonposCharge.Defs.Epigraph

/-!
# Normalized Liouville first passage percolation

| notion | Lean |
|---|---|
| regularization `h_ε`, "measurable from `h`" | `reg ε h`, `reg : ℝ → Dist E → C(E, ℝ)`, used for `ε > 0` only |
| the four assumptions on it | `IsRegularization reg` |
| `inf_{P : x → y} ∫_P e^{ξφ} dℓ_Eucl`, `P` Euclidean rectifiable | `lfpp ξ φ (x,y)` |
| `D_ε(h) = a_ε^{-1} inf ...`, as a point of the epigraph space | `lfppEpi ξ (a ε) (reg ε h)` |
| `a_ε = ε^{1-ξQ̃+o(1)}` | `IsNormalizer ξ q a`: `a_ε > 0` and `log a_ε / log ε → 1 - ξq` as `ε ↓ 0` through the reals |
| convergence of closed epigraphs in the spatial endpoint variables, in probability | `NonposCharge.TendstoInProb` in `Appendix.EpigraphFun (E × E)` |

The epigraph topology is the one of `PositiveQMetric`: it is compact and metrizable, and convergence of a sequence is the pair of conditions: lower bound along all convergent endpoint sequences, and a recovery sequence at each pair
(`LFPP.tendsto_iff`). `TendstoInProb` is convergence in probability for every compatible metric (`NonposCharge.tendstoInProb_iff`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric AllChargeCovariance
open scoped Distributions ENNReal NNReal

namespace StrongConfluence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The path metric of a continuous field -/

variable (E) in
/-- The Euclidean distance as an extended metric. -/
def eucl : ExtMetric E where
  dist p := edist p.1 p.2
  isExtMetric := ⟨fun x => edist_self x, fun _ _ h => eq_of_edist_eq_zero h, fun x y => edist_comm x y, fun x y z => edist_triangle x y z⟩

omit [NormedSpace ℝ E] in
theorem isometry_pt_eucl : Isometry (eucl E).pt := fun _ _ => rfl

omit [NormedSpace ℝ E] in
theorem isometry_val_eucl : Isometry (eucl E).val := fun _ _ => rfl

/-- **`inf_{P : x → y} ∫_P e^{ξφ} dℓ_Eucl`** over Euclidean rectifiable paths. This is the action `w · D` of (M2) for the Euclidean metric `D` and the weight `w = e^{ξφ}`: the paths are the continuous paths of finite Euclidean length. -/
def lfpp (ξ : ℝ) (φ : C(E, ℝ)) (p : E × E) : ℝ≥0∞ := NonposCharge.weyl (eucl E) (fun x => Real.exp (ξ * φ x)) p

/-- `lfpp ξ φ` is the library's metric `w · D`. -/
def lfppMet (ξ : ℝ) (φ : C(E, ℝ)) : ExtMetric E :=
  (eucl E).weighted (fun x => Real.exp (ξ * φ x)) (Continuous.comp (by fun_prop) isometry_val_eucl.continuous) fun _ => Real.exp_pos _

omit [NormedSpace ℝ E] in
theorem lfpp_eq (ξ : ℝ) (φ : C(E, ℝ)) (p : E × E) : lfpp ξ φ p = lfppMet ξ φ p :=
  NonposCharge.weyl_eq_weightedDistOn _ (Continuous.comp (by fun_prop) isometry_val_eucl.continuous) (fun _ => Real.exp_pos _) p

variable [FiniteDimensional ℝ E]

theorem continuous_pt_lfppMet (ξ : ℝ) (φ : C(E, ℝ)) : Continuous (lfppMet ξ φ).pt := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨M, hM⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn (f := fun y => Real.exp (ξ * φ y)) (by fun_prop)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (Metric.mem_closedBall_self zero_le_one))
  have key : ∀ y ∈ Metric.closedBall x 1, edist ((lfppMet ξ φ).pt y) ((lfppMet ξ φ).pt x) ≤ M.toNNReal * edist y x := fun y hy => by
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap x y t ∈ Metric.closedBall x 1 := fun t ht =>
      (convex_closedBall x 1).segment_subset (Metric.mem_closedBall_self zero_le_one) hy (by rw [segment_eq_image_lineMap]; exact ⟨t, ht, rfl⟩)
    have hL : LipschitzOnWith (nndist x y) ((eucl E).pt ∘ fun t : ℝ => AffineMap.lineMap x y t) (Icc 0 1) :=
      ((lipschitzWith_lineMap x y).lipschitzOnWith)
    have h := (eucl E).lipschitzOnWith_weighted (fun z => Real.exp (ξ * φ z)) (Continuous.comp (by fun_prop) isometry_val_eucl.continuous) (fun _ => Real.exp_pos _)
      (M := M.toNNReal) hL fun t ht => by
        rw [Real.coe_toNNReal _ hM0]; exact (le_abs_self _).trans (hM _ (hseg t ht))
    have h1 := h (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one)
    simp only [Function.comp_apply, AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero] at h1
    refine h1.trans (le_of_eq ?_)
    rw [edist_nndist y x, nndist_comm y x, edist_dist (1 : ℝ) 0]
    simp
  refine tendsto_iff_edist_tendsto_0.2 ?_
  have hlim : Tendsto (fun y => (M.toNNReal : ℝ≥0∞) * edist y x) (𝓝 x) (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := (M.toNNReal : ℝ≥0∞)) (tendsto_iff_edist_tendsto_0.1 (tendsto_id (x := 𝓝 x))) (Or.inr ENNReal.coe_ne_top)
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Metric.closedBall_mem_nhds x one_pos] with y hy using key y hy

/-- The path metric of a continuous field is continuous on `ℝ^d × ℝ^d`. -/
theorem continuous_lfpp (ξ : ℝ) (φ : C(E, ℝ)) : Continuous (lfpp ξ φ) := by
  have h : lfpp ξ φ = fun p : E × E => edist ((lfppMet ξ φ).pt p.1) ((lfppMet ξ φ).pt p.2) := funext fun p => lfpp_eq ξ φ p
  rw [h]
  exact ((continuous_pt_lfppMet ξ φ).comp continuous_fst).edist ((continuous_pt_lfppMet ξ φ).comp continuous_snd)

/-- **The normalized approximation**: `D_ε(h) = a_ε^{-1} inf_P ∫_P e^{ξ h_ε} dℓ_Eucl`, for `φ = h_ε` and `a = a_ε > 0`, as an element of the space of lower semicontinuous functions `ℝ^d × ℝ^d → [0,∞]` with the epigraph topology. -/
def lfppEpi (ξ a : ℝ) (φ : C(E, ℝ)) : Appendix.EpigraphFun (E × E) :=
  ⟨fun p => ENNReal.ofReal a⁻¹ * lfpp ξ φ p, ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp (continuous_lfpp ξ φ)).lowerSemicontinuous⟩

/-! ### The regularization and the normalizer -/

/-- **`a_ε = ε^{1-ξq+o(1)}`**, positive and deterministic. For `0 < ε < 1`, `a_ε = ε^{b_ε}` with `b_ε = log a_ε / log ε`, so this says `b_ε → 1 - ξq` (`LFPP.isNormalizer_iff`). -/
structure IsNormalizer (ξ q : ℝ) (a : ℝ → ℝ) : Prop where
  pos : ∀ ε, 0 < ε → 0 < a ε
  exponent : Tendsto (fun ε => Real.log (a ε) / Real.log ε) (𝓝[>] 0) (𝓝 (1 - ξ * q))

variable [MeasureSpace E] [BorelSpace E]

/-- **The regularization `h ↦ h_ε`**: measurable from `h`, commuting with constants and similarities, and `(h+f)_ε - h_ε = f_ε → f` uniformly for smooth compactly supported `f`, as for convolution at scale `ε`.

The identities are required almost surely, for each fixed `ε`, `z`, `r`, `f`, for whole-space fields `g` with any additive constant. So convolution with a kernel which is not compactly supported (heat kernel), defined almost surely, is admitted, and
convolution with a smooth compactly supported kernel satisfies them for every distribution (`LFPP.isRegularization_convolution`). The constant `c` may be random: this is needed for `m = (h(z+r·),ρ)` in the scaling rule (M3). `h_ε` is a continuous function;
smoothness is not needed. -/
structure IsRegularization (reg : ℝ → Dist E → C(E, ℝ)) : Prop where
  measurable : ∀ ε : ℝ, 0 < ε → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → Dist E), IsWholeSpaceField g P → AEMeasurable (fun ω => reg ε (g ω)) P
  /-- `(h + c)_ε = h_ε + c` -/
  add_const : ∀ ε : ℝ, 0 < ε → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → Dist E), IsWholeSpaceField g P →
    ∀ c : Ω → ℝ, Measurable c → ∀ᵐ ω ∂P, ∀ x, reg ε (addF (g ω) fun _ => c ω) x = reg ε (g ω) x + c ω
  /-- `(h(z + r·))_ε(u) = h_{rε}(z + ru)` -/
  similar : ∀ ε : ℝ, 0 < ε → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → Dist E), IsWholeSpaceField g P →
    ∀ (z : E) (r : ℝ) (hr : 0 < r), ∀ᵐ ω ∂P, ∀ u, reg ε (similar hr z (g ω)) u = reg (r * ε) (g ω) (z + r • u)
  /-- `(h + f)_ε - h_ε = f_ε` with deterministic continuous `f_ε → f` uniformly on `ℝ^d` -/
  add_smooth : ∀ f : 𝓓((⊤ : Opens E), ℝ), ∃ fε : ℝ → C(E, ℝ), TendstoUniformly (fun ε x => fε ε x) f (𝓝[>] 0) ∧
    ∀ ε : ℝ, 0 < ε → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → Dist E), IsWholeSpaceField g P →
      ∀ᵐ ω ∂P, ∀ x, reg ε (addF (g ω) f) x = reg ε (g ω) x + fε ε x

end StrongConfluence
