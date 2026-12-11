import ParameterizedWalk.LInfty.EnergyEstimate
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Discrete solutions (Paper §4, blueprint W3 Lemma 4.D)

For `A ⊆ T.V` such that every non-empty subset of `A` has a non-empty vertex boundary (`CellsAccessible`, which
Lemma 4.A(e) provides for `A ⊆ V[U]`; `FluxGeometry.lean`):

* (a) `IsDiscreteSolution.neg_laplacian_add_eq`, `isDiscreteSolution_of_finite`;
* (b) `IsCellMinimizer`, `IsCellMinimizer.isDiscreteSolution`, `IsDiscreteSolution.isCellMinimizer`;
* (c) `IsDiscreteSolution.mono`;
* (d) `IsDiscreteSolution.abs_le`, `IsCellMinimizer.abs_le`;
* (e) `IsDiscreteSolution.eqOn`, `IsCellMinimizer.eqOn`;
* (f) `exists_isDiscreteSolution_of_finite`, `exists_isDiscreteSolution_zero`.
-/

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk CellGeometry

variable {d : ℕ} {T : OrthogonalTiling d} {hfin : GraphLocallyFinite T} {b : T.V → ℝ≥0} {A : Set T.V}

/-! ### Accessibility of the boundary -/

/-- Every non-empty subset of `A` has a non-empty vertex boundary (Lemma 4.A(e)). -/
def CellsAccessible (T : OrthogonalTiling d) (A : Set T.V) : Prop :=
  ∀ S ⊆ A, S.Nonempty → (T.vertexBoundary S).Nonempty

lemma CellsAccessible.mono {A' : Set T.V} (h : CellsAccessible T A) (hA : A' ⊆ A) :
    CellsAccessible T A' := fun S hS => h S (hS.trans hA)

lemma touchingCellGraph_adj {x y : T.V} (h : touchingEdge T A x y) :
    (touchingCellGraph T hfin A).toSimpleGraph.Adj x y := by
  change 0 < (touchingCellGraph T hfin A).c x y
  rw [touchingCellGraph_c_of_touching h]
  exact T.conductanceReal_pos h.1

/-- Every vertex of `A` is connected to `∂A` in the graph `Ē[A]`. -/
lemma CellsAccessible.exists_reachable (h : CellsAccessible T A) {x : T.V} (hx : x ∈ A) :
    ∃ y ∈ T.vertexBoundary A, (touchingCellGraph T hfin A).toSimpleGraph.Reachable x y := by
  let S : Set T.V := {z | z ∈ A ∧ (touchingCellGraph T hfin A).toSimpleGraph.Reachable x z}
  obtain ⟨y, hyS, a, haS, hay⟩ := h S (fun z hz => hz.1) ⟨x, hx, SimpleGraph.Reachable.refl _⟩
  have hreach : (touchingCellGraph T hfin A).toSimpleGraph.Reachable x y :=
    haS.2.trans (SimpleGraph.Adj.reachable (touchingCellGraph_adj ⟨hay, Or.inl haS.1⟩))
  refine ⟨y, ⟨fun hyA => hyS ⟨hyA, hreach⟩, a, haS.1, hay⟩, hreach⟩

/-- Point evaluations at vertices of `A` are bounded by the energy (Lemma 2.0.A, without connectedness). -/
lemma CellsAccessible.exists_ofReal_sq_le (h : CellsAccessible T A) (x : T.V) :
    ∃ C : ℝ≥0, ∀ g : T.V → ℝ, EqOn g 0 Aᶜ → ENNReal.ofReal (g x ^ 2) ≤ C * cellEnergy T hfin b A g := by
  by_cases hx : x ∈ A
  · obtain ⟨y, hy, hxy⟩ := h.exists_reachable (hfin := hfin) hx
    obtain ⟨W⟩ := hxy.symm
    set G := touchingCellGraph T hfin A
    have hK := G.walkConst_nonneg W
    refine ⟨Real.toNNReal (G.walkConst W ^ 2 * 2 + 1), fun g hg => ?_⟩
    have hC : (0 : ℝ) < G.walkConst W ^ 2 * 2 + 1 := by positivity
    by_cases htop : killedEnergy G b Aᶜ g < ⊤
    · have hfin' := hasFiniteEnergy_of_killedEnergy_lt_top htop
      have hbd := G.abs_sub_le_walkConst_mul hfin' W
      have hgy : g y = 0 := hg hy.1
      rw [hgy, sub_zero] at hbd
      have hE := G.Energy_nonneg g
      have hsq : g x ^ 2 ≤ (G.walkConst W ^ 2 * 2 + 1) * G.Energy g := by
        have h1 : g x ^ 2 ≤ (G.walkConst W * Real.sqrt (2 * G.Energy g)) ^ 2 := by
          rw [← sq_abs (g x)]
          gcongr
        rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
        nlinarith
      calc ENNReal.ofReal (g x ^ 2) ≤ ENNReal.ofReal ((G.walkConst W ^ 2 * 2 + 1) * G.Energy g) :=
            ENNReal.ofReal_le_ofReal hsq
        _ = Real.toNNReal (G.walkConst W ^ 2 * 2 + 1) * dirichletEnergy G g := by
            rw [ENNReal.ofReal_mul hC.le, dirichletEnergy_eq_ofReal hfin']
            rfl
        _ ≤ _ := by
            gcongr
            exact dirichletEnergy_le_killedEnergy g
    · rw [not_lt, top_le_iff] at htop
      rw [cellEnergy, show touchingCellGraph T hfin A = G from rfl, htop,
        ENNReal.mul_top (by simpa using hC)]
      exact le_top
  · refine ⟨0, fun g hg => ?_⟩
    simp [hg hx]

/-- A function vanishing on `∂A` with `𝓓(ψ, ψ) ≤ 0` vanishes on `A`. -/
lemma CellsAccessible.eq_zero_of_dirichletForm_le (h : CellsAccessible T A) {ψ : T.V → ℝ}
    (hψ : (touchingCellGraph T hfin A).HasFiniteEnergy ψ) (hψ0 : ∀ v ∈ T.vertexBoundary A, ψ v = 0)
    (hle : (touchingCellGraph T hfin A).dirichletForm ψ ψ ≤ 0) {x : T.V} (hx : x ∈ A) : ψ x = 0 := by
  obtain ⟨y, hy, hxy⟩ := h.exists_reachable (hfin := hfin) hx
  obtain ⟨W⟩ := hxy.symm
  rw [ConductanceGraph.dirichletForm_self] at hle
  have hE := le_antisymm hle (ConductanceGraph.Energy_nonneg _ ψ)
  have hbd := ConductanceGraph.abs_sub_le_walkConst_mul _ hψ W
  simpa [hE, hψ0 y hy] using hbd

/-! ### Comparison -/

lemma gradProd_sub_const (G : ConductanceGraph T.V) (u ψ : T.V → ℝ) (M : ℝ) (p : T.V × T.V) :
    G.gradProd (fun x => u x - M) ψ p = G.gradProd u ψ p := by
  simp [ConductanceGraph.gradProd]

lemma hasFiniteEnergy_sub_const {G : ConductanceGraph T.V} {u : T.V → ℝ} (hu : G.HasFiniteEnergy u) (M : ℝ) :
    G.HasFiniteEnergy fun x => u x - M := by
  refine Summable.congr hu fun p => ?_
  simp [ConductanceGraph.gradSq]

/-- The test function `(u - M)₊` has finite energy for `M ≥ 0`. -/
lemma cellEnergy_posPart_lt_top {u : T.V → ℝ} (hu : cellEnergy T hfin b A u < ⊤) {M : ℝ} (hM : 0 ≤ M) :
    cellEnergy T hfin b A (fun x => max (u x - M) 0) < ⊤ := by
  refine killedEnergy_lt_top_iff.2 ⟨?_, ?_⟩
  · exact hasFiniteEnergy_posPart (hasFiniteEnergy_sub_const (hasFiniteEnergy_of_killedEnergy_lt_top hu) M)
  · refine Summable.of_nonneg_of_le (fun v => indicator_nonneg (fun v _ => by positivity) v) (fun v => ?_)
      (killedEnergy_lt_top_iff.1 hu).2
    by_cases hv : v ∈ (Aᶜ)ᶜ
    · rw [indicator_of_mem hv, indicator_of_mem hv]
      refine mul_le_mul_of_nonneg_left ?_ (b v).coe_nonneg
      have h0 : 0 ≤ max (u v - M) 0 := le_max_right _ _
      rcases le_total (u v - M) 0 with h | h
      · rw [max_eq_right h]
        nlinarith [sq_nonneg (u v)]
      · rw [max_eq_left h]
        nlinarith
    · rw [indicator_of_notMem hv, indicator_of_notMem hv]

/-- The heart of Lemma 4.D(d): if `𝓔_A(u, (u - M)₊) ≤ 0` with `M ≥ 0`, `u ≤ M` on `∂A`, then `u ≤ M` on `A`. -/
theorem CellsAccessible.le_of_cellForm_posPart_nonpos (h : CellsAccessible T A) {u : T.V → ℝ}
    (hu : cellEnergy T hfin b A u < ⊤) {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ v ∈ T.vertexBoundary A, u v ≤ M)
    (hform : cellForm T hfin b A u (fun x => max (u x - M) 0) ≤ 0) {x : T.V} (hx : x ∈ A) : u x ≤ M := by
  set ψ : T.V → ℝ := fun x => max (u x - M) 0 with hψ
  set G := touchingCellGraph T hfin A with hG
  have hψE : cellEnergy T hfin b A ψ < ⊤ := cellEnergy_posPart_lt_top hu hM
  have hGu := hasFiniteEnergy_of_killedEnergy_lt_top hu
  have hGψ := hasFiniteEnergy_of_killedEnergy_lt_top hψE
  have hkill : 0 ≤ ∑' v : A, (b v : ℝ) * (u v * ψ v) := by
    refine tsum_nonneg fun v => mul_nonneg (b v).coe_nonneg ?_
    rcases le_total (u v - M) 0 with h' | h'
    · simp [hψ, max_eq_right h']
    · simp only [hψ, max_eq_left h']
      exact mul_nonneg (by linarith) h'
  have hD : G.dirichletForm ψ ψ ≤ G.dirichletForm u ψ := by
    have := dirichletForm_posPart_le (hasFiniteEnergy_sub_const hGu M)
    refine this.trans (le_of_eq ?_)
    simp only [ConductanceGraph.dirichletForm, gradProd_sub_const]
    rfl
  have hle : G.dirichletForm ψ ψ ≤ 0 := by
    have heq : cellForm T hfin b A u ψ = G.dirichletForm u ψ + ∑' v : A, (b v : ℝ) * (u v * ψ v) := by
      rw [cellForm, killedForm, tsum_killing_eq_subtype]
    linarith
  have hzero := h.eq_zero_of_dirichletForm_le (hfin := hfin) hGψ (fun v hv => by
    exact max_eq_right (by linarith [hbd v hv])) hle hx
  have := le_max_left (u x - M) 0
  rw [show max (u x - M) 0 = ψ x from rfl, hzero] at this
  linarith

/-! ### (b) Minimisers -/

/-- `u` minimises `𝓔_A` among all functions with the values of `φ` on `∂A`, and has finite energy (4.8). -/
structure IsCellMinimizer (T : OrthogonalTiling d) (hfin : GraphLocallyFinite T) (b : T.V → ℝ≥0)
    (A : Set T.V) (φ u : T.V → ℝ) : Prop where
  boundary : ∀ v ∈ T.vertexBoundary A, u v = φ v
  lt_top : cellEnergy T hfin b A u < ⊤
  le : ∀ f, (∀ v ∈ T.vertexBoundary A, f v = φ v) → cellEnergy T hfin b A u ≤ cellEnergy T hfin b A f

/-- On `B₁A`, a function vanishing on `∂A` equals its restriction to `A`. -/
lemma eqOn_indicator_of_boundary {ψ : T.V → ℝ} (hψ : ∀ v ∈ T.vertexBoundary A, ψ v = 0) :
    EqOn (A.indicator ψ) ψ (T.closedVertexSet A) := by
  intro v hv
  rcases hv with hv | hv
  · exact indicator_of_mem hv _
  · rw [indicator_of_notMem hv.1, hψ v hv]

lemma IsCellMinimizer.isKilledMinimizer {φ u : T.V → ℝ} (hu : IsCellMinimizer T hfin b A φ u) :
    IsKilledMinimizer (touchingCellGraph T hfin A) b Aᶜ u u :=
  ⟨fun _ _ => rfl, hu.lt_top, fun f hf => hu.le f fun v hv => (hf hv.1).trans (hu.boundary v hv)⟩

/-- The Euler–Lagrange equation, for all test functions of finite energy (bounded or not). -/
theorem IsCellMinimizer.cellForm_eq_zero {φ u ψ : T.V → ℝ} (hu : IsCellMinimizer T hfin b A φ u)
    (hψ : cellEnergy T hfin b A ψ < ⊤) (hψ0 : ∀ v ∈ T.vertexBoundary A, ψ v = 0) :
    cellForm T hfin b A u ψ = 0 := by
  have hind := eqOn_indicator_of_boundary hψ0
  rw [← cellForm_congr (fun _ _ => rfl) hind]
  refine hu.isKilledMinimizer.killedForm_eq_zero ?_ fun v hv => indicator_of_notMem hv _
  exact (cellEnergy_congr hind).trans_lt hψ

/-- Paper Prop 2.4 for `𝓔_A`: a minimiser is bounded by its boundary values. -/
theorem IsCellMinimizer.le_of_forall_le (h : CellsAccessible T A) {φ u : T.V → ℝ}
    (hu : IsCellMinimizer T hfin b A φ u) {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ v ∈ T.vertexBoundary A, φ v ≤ M)
    {x : T.V} (hx : x ∈ A) : u x ≤ M := by
  refine h.le_of_cellForm_posPart_nonpos hu.lt_top hM (fun v hv => by rw [hu.boundary v hv]; exact hbd v hv) ?_ hx
  rw [hu.cellForm_eq_zero (cellEnergy_posPart_lt_top hu.lt_top hM) fun v hv =>
    max_eq_right (by rw [hu.boundary v hv]; linarith [hbd v hv])]

lemma cellEnergy_neg (f : T.V → ℝ) : cellEnergy T hfin b A (-f) = cellEnergy T hfin b A f := by
  have h1 : ∀ p, (touchingCellGraph T hfin A).gradSq (-f) p = (touchingCellGraph T hfin A).gradSq f p := by
    intro p
    simp only [ConductanceGraph.gradSq, Pi.neg_apply]
    ring
  rw [cellEnergy, cellEnergy, killedEnergy, killedEnergy, dirichletEnergy, dirichletEnergy, killingEnergy,
    killingEnergy]
  simp only [h1, Pi.neg_apply, neg_sq]

lemma cellForm_neg_left {f g : T.V → ℝ} (hf : cellEnergy T hfin b A f < ⊤)
    (hg : cellEnergy T hfin b A g < ⊤) :
    cellForm T hfin b A (-f) g = -cellForm T hfin b A f g := by
  have := killedForm_smul_left (G := touchingCellGraph T hfin A) (b := b) (B := Aᶜ) (-1) hf hg
  simpa [cellForm, neg_one_smul, neg_one_mul] using this

lemma IsCellMinimizer.neg {φ u : T.V → ℝ} (hu : IsCellMinimizer T hfin b A φ u) :
    IsCellMinimizer T hfin b A (-φ) (-u) := by
  refine ⟨fun v hv => by simp [hu.boundary v hv], by rw [cellEnergy_neg]; exact hu.lt_top, fun f hf => ?_⟩
  rw [cellEnergy_neg, ← cellEnergy_neg f]
  exact hu.le _ fun v hv => by simp [hf v hv]

/-- Paper Prop 2.4(a) for `𝓔_A`. -/
theorem IsCellMinimizer.abs_le (h : CellsAccessible T A) {φ u : T.V → ℝ}
    (hu : IsCellMinimizer T hfin b A φ u) {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ v ∈ T.vertexBoundary A, |φ v| ≤ M)
    {x : T.V} (hx : x ∈ A) : |u x| ≤ M := by
  refine _root_.abs_le.2 ⟨?_, hu.le_of_forall_le h hM (fun v hv => (le_abs_self _).trans (hbd v hv)) hx⟩
  have := hu.neg.le_of_forall_le h hM (fun v hv => (neg_le_abs _).trans (hbd v hv)) hx
  simp only [Pi.neg_apply] at this
  linarith

/-- The minimiser with values `φ` on `∂A` is a discrete solution with `ν ≡ 0` (Lemma 4.D(b), first half). -/
theorem IsCellMinimizer.isDiscreteSolution (h : CellsAccessible T A) {φ u : T.V → ℝ}
    (hu : IsCellMinimizer T hfin b A φ u) (hφ : ∃ M, ∀ v ∈ T.vertexBoundary A, |φ v| ≤ M) :
    IsDiscreteSolution T hfin b A 0 u := by
  obtain ⟨M, hM⟩ := hφ
  have hM' : ∀ v ∈ T.vertexBoundary A, |φ v| ≤ max M 0 := fun v hv => (hM v hv).trans (le_max_left _ _)
  refine ⟨⟨max M 0, fun v hv => ?_⟩, hu.lt_top, fun ψ hψ => ?_⟩
  · rcases hv with hv | hv
    · exact hu.abs_le h (le_max_right _ _) hM' hv
    · rw [hu.boundary v hv]
      exact hM' v hv
  · simp [hu.cellForm_eq_zero hψ.energy_lt_top hψ.boundary]

/-! ### (a) The pointwise equation -/

lemma graphLaplacian_touchingCellGraph (u : T.V → ℝ) {v : T.V} (hv : v ∈ A) :
    graphLaplacian (touchingCellGraph T hfin A) u v = discreteLaplacian T u v := by
  refine tsum_congr fun y => ?_
  rw [ConductanceGraph.lapTerm]
  by_cases hadj : T.adj v y
  · rw [touchingCellGraph_c_of_touching ⟨hadj, Or.inl hv⟩]
  · rw [touchingCellGraph_c_of_not_touching fun h => hadj h.1, conductanceReal_eq_zero_of_not_adj hadj]

lemma isCellTest_vertexBump {v : T.V} (hv : v ∈ A) : IsCellTest T hfin b A (vertexBump v) := by
  classical
  refine ⟨⟨1, fun x _ => ?_⟩, fun x hx => vertexBump_of_ne fun h => hx.1 (h ▸ hv), ?_⟩
  · by_cases hx : x = v
    · simp [hx, vertexBump_same]
    · simp [vertexBump_of_ne hx]
  · refine killedEnergy_lt_top_iff.2 ⟨hasFiniteEnergy_vertexBump v, ?_⟩
    refine summable_of_hasFiniteSupport ((Set.finite_singleton v).subset fun x hx => ?_)
    by_contra hne
    apply hx
    have hne' : x ≠ v := hne
    by_cases hmem : x ∈ (Aᶜ)ᶜ
    · simp [vertexBump_of_ne hne']
    · exact indicator_of_notMem hmem _

/-- **Lemma 4.D(a)**: a discrete solution satisfies `-Δ u(v) + b(v) u(v) = f(v)` on `A`. -/
theorem IsDiscreteSolution.neg_laplacian_add_eq {f u : T.V → ℝ} (hu : IsDiscreteSolution T hfin b A f u)
    {v : T.V} (hv : v ∈ A) : -discreteLaplacian T u v + b v * u v = f v := by
  classical
  have hweak := hu.weak _ (isCellTest_vertexBump (hfin := hfin) (b := b) hv)
  have hL := killedForm_eq_sum_of_finite_support (G := touchingCellGraph T hfin A) (b := b) (B := Aᶜ)
    (hasFiniteEnergy_of_killedEnergy_lt_top hu.energy_lt_top) {v}
    (fun x hx => vertexBump_of_ne (by simpa using hx))
    (vertexBump_eqOn_zero fun h => h hv)
  rw [cellForm, hL, Finset.sum_singleton, vertexBump_same, mul_one,
    graphLaplacian_touchingCellGraph u hv] at hweak
  rw [hweak, tsum_eq_single (⟨v, hv⟩ : A)]
  · simp [vertexBump_same]
  · intro x hx
    rw [vertexBump_of_ne (fun h => hx (Subtype.ext h)), mul_zero]

/-- The closed vertex set of a finite set is finite. -/
lemma finite_closedVertexSet (hfin : GraphLocallyFinite T) (hA : A.Finite) : (T.closedVertexSet A).Finite := by
  refine (hA.union (hA.biUnion fun a _ => hfin a)).subset ?_
  rintro v (hv | ⟨_, a, ha, hav⟩)
  · exact Or.inl hv
  · exact Or.inr (Set.mem_biUnion ha hav)

lemma cellEnergy_lt_top_of_finite (hA : A.Finite) (u : T.V → ℝ) : cellEnergy T hfin b A u < ⊤ := by
  have hB := finite_closedVertexSet hfin hA
  refine killedEnergy_lt_top_iff.2 ⟨?_, ?_⟩
  · refine summable_of_hasFiniteSupport ((hB.prod hB).subset fun p hp => ?_)
    by_contra hmem
    apply hp
    have hnot : ¬touchingEdge T A p.1 p.2 := fun h =>
      hmem ⟨mem_closedVertexSet_left h, mem_closedVertexSet_right h⟩
    simp [ConductanceGraph.gradSq, touchingCellGraph_c_of_not_touching hnot]
  · rw [compl_compl]
    refine summable_of_hasFiniteSupport (hA.subset fun v hv => ?_)
    by_contra hmem
    exact hv (indicator_of_notMem hmem _)

/-- **Lemma 4.D(a), converse**: for finite `A`, every solution of the system on `A` is a discrete solution. -/
theorem isDiscreteSolution_of_finite (hA : A.Finite) {f u : T.V → ℝ}
    (hsys : ∀ v ∈ A, -discreteLaplacian T u v + b v * u v = f v) :
    IsDiscreteSolution T hfin b A f u := by
  classical
  have hE := cellEnergy_lt_top_of_finite (hfin := hfin) (b := b) hA u
  refine ⟨?_, hE, fun ψ hψ => ?_⟩
  · obtain ⟨M, hM⟩ := ((finite_closedVertexSet hfin hA).image fun v => |u v|).bddAbove
    exact ⟨M, fun v hv => hM ⟨v, hv, rfl⟩⟩
  · have hind := eqOn_indicator_of_boundary hψ.boundary
    have hL : killedForm (touchingCellGraph T hfin A) b Aᶜ u (A.indicator ψ) = _ :=
      killedForm_eq_sum_of_finite_support (hasFiniteEnergy_of_killedEnergy_lt_top hE) hA.toFinset
        (fun x hx => indicator_of_notMem (by simpa using hx) _)
        (fun x hx => indicator_of_notMem hx _)
    rw [← cellForm_congr (fun _ _ => rfl) hind, cellForm, hL,
      tsum_subtype A fun v => f v * ψ v, tsum_eq_sum (s := hA.toFinset)
        fun x hx => indicator_of_notMem (by simpa using hx) _]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvA : v ∈ A := by simpa using hv
    rw [graphLaplacian_touchingCellGraph u hvA, hsys v hvA, indicator_of_mem hvA, indicator_of_mem hvA]

/-! ### (c) Restriction -/

lemma closedVertexSet_mono {A' : Set T.V} (hA : A' ⊆ A) : T.closedVertexSet A' ⊆ T.closedVertexSet A := by
  rintro v (hv | ⟨_, a, ha, hav⟩)
  · exact Or.inl (hA hv)
  · by_cases hvA : v ∈ A
    · exact Or.inl hvA
    · exact Or.inr ⟨hvA, a, hA ha, hav⟩

lemma touchingEdge_mono {A' : Set T.V} (hA : A' ⊆ A) {x y : T.V} (h : touchingEdge T A' x y) :
    touchingEdge T A x y := ⟨h.1, h.2.imp (fun hx => hA hx) fun hy => hA hy⟩

lemma edgeEnergy_mono {A' : Set T.V} (hA : A' ⊆ A) (f : T.V → ℝ) : edgeEnergy T A' f ≤ edgeEnergy T A f := by
  refine ENNReal.div_le_div_right (ENNReal.tsum_le_tsum fun p => ?_) _
  exact indicator_le_indicator_of_subset (fun p hp => touchingEdge_mono hA hp) (fun _ => bot_le) p

lemma cellEnergy_mono {A' : Set T.V} (hA : A' ⊆ A) (f : T.V → ℝ) :
    cellEnergy T hfin b A' f ≤ cellEnergy T hfin b A f := by
  rw [cellEnergy, cellEnergy, killedEnergy, killedEnergy, dirichletEnergy_touchingCellGraph,
    dirichletEnergy_touchingCellGraph]
  refine add_le_add (edgeEnergy_mono hA f) (ENNReal.tsum_le_tsum fun v => ?_)
  rw [compl_compl, compl_compl]
  exact indicator_le_indicator_of_subset hA (fun _ => bot_le) v

/-- Off `Ē[A']`, the gradient of a function supported in `A'` vanishes. -/
private lemma indicator_grad_zero {A' : Set T.V} {g : T.V → ℝ} {x y : T.V} (h : ¬touchingEdge T A' x y)
    (hadj : T.adj x y) : A'.indicator g y - A'.indicator g x = 0 := by
  have hx : x ∉ A' := fun hx => h ⟨hadj, Or.inl hx⟩
  have hy : y ∉ A' := fun hy => h ⟨hadj, Or.inr hy⟩
  simp [indicator_of_notMem hx, indicator_of_notMem hy]

lemma gradSq_indicator {A' : Set T.V} (hA : A' ⊆ A) (g : T.V → ℝ) (p : T.V × T.V) :
    (touchingCellGraph T hfin A).gradSq (A'.indicator g) p =
      (touchingCellGraph T hfin A').gradSq (A'.indicator g) p := by
  by_cases hp : touchingEdge T A' p.1 p.2
  · simp only [ConductanceGraph.gradSq, touchingCellGraph_c_of_touching hp,
      touchingCellGraph_c_of_touching (touchingEdge_mono hA hp)]
  · simp only [ConductanceGraph.gradSq, touchingCellGraph_c_of_not_touching hp, zero_mul]
    by_cases hadj : T.adj p.1 p.2
    · rw [indicator_grad_zero hp hadj]
      simp
    · rw [touchingCellGraph_c_of_not_touching fun h => hadj h.1, zero_mul]

lemma gradProd_indicator {A' : Set T.V} (hA : A' ⊆ A) (f g : T.V → ℝ) (p : T.V × T.V) :
    (touchingCellGraph T hfin A).gradProd f (A'.indicator g) p =
      (touchingCellGraph T hfin A').gradProd f (A'.indicator g) p := by
  by_cases hp : touchingEdge T A' p.1 p.2
  · simp only [ConductanceGraph.gradProd, touchingCellGraph_c_of_touching hp,
      touchingCellGraph_c_of_touching (touchingEdge_mono hA hp)]
  · simp only [ConductanceGraph.gradProd, touchingCellGraph_c_of_not_touching hp, zero_mul]
    by_cases hadj : T.adj p.1 p.2
    · rw [indicator_grad_zero hp hadj]
      simp
    · rw [touchingCellGraph_c_of_not_touching fun h => hadj h.1, zero_mul]

lemma cellEnergy_indicator {A' : Set T.V} (hA : A' ⊆ A) (g : T.V → ℝ) :
    cellEnergy T hfin b A (A'.indicator g) = cellEnergy T hfin b A' (A'.indicator g) := by
  rw [cellEnergy, cellEnergy, killedEnergy, killedEnergy, dirichletEnergy, dirichletEnergy]
  simp_rw [gradSq_indicator hA]
  congr 1
  refine tsum_congr fun v => ?_
  rw [compl_compl, compl_compl]
  by_cases hv : v ∈ A'
  · rw [indicator_of_mem hv, indicator_of_mem (hA hv)]
  · rw [indicator_of_notMem hv]
    by_cases hvA : v ∈ A
    · rw [indicator_of_mem hvA, indicator_of_notMem hv]
      simp
    · rw [indicator_of_notMem hvA]

lemma tsum_subtype_indicator {A' : Set T.V} (hA : A' ⊆ A) (F : T.V → ℝ → ℝ) (hF : ∀ v, F v 0 = 0)
    (g : T.V → ℝ) : ∑' v : A, F v (A'.indicator g v) = ∑' v : A', F v (g v) := by
  rw [tsum_subtype A fun v => F v (A'.indicator g v), tsum_subtype A' fun v => F v (g v)]
  refine tsum_congr fun v => ?_
  by_cases hv : v ∈ A'
  · rw [indicator_of_mem (hA hv), indicator_of_mem hv, indicator_of_mem hv]
  · rw [indicator_of_notMem hv]
    by_cases hvA : v ∈ A
    · rw [indicator_of_mem hvA, indicator_of_notMem hv, hF]
    · rw [indicator_of_notMem hvA]

lemma cellForm_indicator {A' : Set T.V} (hA : A' ⊆ A) (f g : T.V → ℝ) :
    cellForm T hfin b A f (A'.indicator g) = cellForm T hfin b A' f (A'.indicator g) := by
  rw [cellForm, cellForm, killedForm, killedForm, tsum_killing_eq_subtype, tsum_killing_eq_subtype,
    ConductanceGraph.dirichletForm, ConductanceGraph.dirichletForm]
  simp_rw [gradProd_indicator hA]
  congr 1
  have h1 := tsum_subtype_indicator hA (fun v t => (b v : ℝ) * (f v * t)) (by simp) (A'.indicator g)
  have h2 : ∀ v : A', (b v : ℝ) * (f v * A'.indicator g v) = (b v : ℝ) * (f v * A'.indicator g v) :=
    fun _ => rfl
  simpa [Set.indicator_indicator, Set.inter_self] using h1

/-- **Lemma 4.D(c)**: the restriction of a discrete solution on `A` is a discrete solution on `A' ⊆ A`. -/
theorem IsDiscreteSolution.mono {A' : Set T.V} {f u : T.V → ℝ} (hu : IsDiscreteSolution T hfin b A f u)
    (hA : A' ⊆ A) : IsDiscreteSolution T hfin b A' f u := by
  obtain ⟨M, hM⟩ := hu.bounded
  refine ⟨⟨M, fun v hv => hM v (closedVertexSet_mono hA hv)⟩,
    (cellEnergy_mono hA u).trans_lt hu.energy_lt_top, fun ψ hψ => ?_⟩
  have hind := eqOn_indicator_of_boundary hψ.boundary
  have htest : IsCellTest T hfin b A (A'.indicator ψ) := by
    obtain ⟨N, hN⟩ := hψ.bounded
    have hN0 : ∀ v, |A'.indicator ψ v| ≤ max N 0 := fun v => by
      by_cases hv : v ∈ A'
      · rw [indicator_of_mem hv]
        exact (hN v hv).trans (le_max_left _ _)
      · simp [indicator_of_notMem hv]
    refine ⟨⟨max N 0, fun v _ => hN0 v⟩, fun v hv => indicator_of_notMem (fun h => hv.1 (hA h)) _, ?_⟩
    rw [cellEnergy_indicator hA, cellEnergy_congr hind]
    exact hψ.energy_lt_top
  have h := hu.weak _ htest
  rw [cellForm_indicator hA, cellForm_congr (fun _ _ => rfl) hind,
    tsum_subtype_indicator hA (fun v t => f v * t) (by simp) ψ] at h
  exact h

/-! ### (d), (e) Maximum principle and uniqueness -/

/-- **Lemma 4.D(d)**, one side. -/
theorem IsDiscreteSolution.le_of_forall_le (h : CellsAccessible T A) {u : T.V → ℝ}
    (hu : IsDiscreteSolution T hfin b A 0 u) {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ v ∈ T.vertexBoundary A, u v ≤ M)
    {x : T.V} (hx : x ∈ A) : u x ≤ M := by
  refine h.le_of_cellForm_posPart_nonpos hu.energy_lt_top hM hbd ?_ hx
  have htest : IsCellTest T hfin b A fun x => max (u x - M) 0 := by
    refine ⟨?_, fun v hv => max_eq_right (by linarith [hbd v hv]), cellEnergy_posPart_lt_top hu.energy_lt_top hM⟩
    obtain ⟨N, hN⟩ := hu.bounded
    refine ⟨max (N + M) 0, fun v hv => ?_⟩
    have hv' := hN v (Or.inl hv)
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le_max_right 0 ?_
    linarith [le_abs_self (u v)]
  rw [hu.weak _ htest]
  simp

lemma IsDiscreteSolution.sub {f u₁ u₂ : T.V → ℝ} (h₁ : IsDiscreteSolution T hfin b A f u₁)
    (h₂ : IsDiscreteSolution T hfin b A f u₂) : IsDiscreteSolution T hfin b A 0 (u₁ - u₂) := by
  have hE : cellEnergy T hfin b A (u₁ - u₂) < ⊤ := killedEnergy_sub_lt_top h₁.energy_lt_top h₂.energy_lt_top
  refine ⟨?_, hE, fun ψ hψ => ?_⟩
  · obtain ⟨M₁, hM₁⟩ := h₁.bounded
    obtain ⟨M₂, hM₂⟩ := h₂.bounded
    refine ⟨M₁ + M₂, fun v hv => ?_⟩
    calc |(u₁ - u₂) v| = |u₁ v - u₂ v| := rfl
      _ ≤ |u₁ v| + |u₂ v| := abs_sub _ _
      _ ≤ _ := add_le_add (hM₁ v hv) (hM₂ v hv)
  · have := killedForm_add_left (G := touchingCellGraph T hfin A) (b := b) (B := Aᶜ) hE h₂.energy_lt_top
      hψ.energy_lt_top
    rw [show (u₁ - u₂) + u₂ = u₁ by abel] at this
    have h1 := h₁.weak ψ hψ
    have h2 := h₂.weak ψ hψ
    rw [cellForm] at h1 h2
    rw [cellForm]
    simp only [Pi.zero_apply, zero_mul, tsum_zero]
    linarith

lemma IsDiscreteSolution.neg {u : T.V → ℝ} (hu : IsDiscreteSolution T hfin b A 0 u) :
    IsDiscreteSolution T hfin b A 0 (-u) := by
  have h0 : IsDiscreteSolution T hfin b A 0 (0 : T.V → ℝ) := by
    refine ⟨⟨0, fun _ _ => by simp⟩, ?_, fun ψ _ => ?_⟩
    · rw [cellEnergy, killedEnergy_eq_sqSum, sqSum_zero]
      simp
    · simp [cellForm, killedForm, ConductanceGraph.dirichletForm, ConductanceGraph.gradProd]
  simpa using h0.sub hu

/-- **Lemma 4.D(d)** (maximum principle): `sup_A |u| ≤ sup_{∂A} |u|` for a discrete solution with `ν ≡ 0`. -/
theorem IsDiscreteSolution.abs_le (h : CellsAccessible T A) {u : T.V → ℝ}
    (hu : IsDiscreteSolution T hfin b A 0 u) {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ v ∈ T.vertexBoundary A, |u v| ≤ M)
    {x : T.V} (hx : x ∈ A) : |u x| ≤ M := by
  refine _root_.abs_le.2 ⟨?_, hu.le_of_forall_le h hM (fun v hv => (le_abs_self _).trans (hbd v hv)) hx⟩
  have := hu.neg.le_of_forall_le h hM (fun v hv => (neg_le_abs _).trans (hbd v hv)) hx
  simp only [Pi.neg_apply] at this
  linarith

/-- **Lemma 4.D(e)** (uniqueness): a discrete solution is determined by `f` and its values on `∂A`. -/
theorem IsDiscreteSolution.eqOn (h : CellsAccessible T A) {f u₁ u₂ : T.V → ℝ}
    (h₁ : IsDiscreteSolution T hfin b A f u₁) (h₂ : IsDiscreteSolution T hfin b A f u₂)
    (hbd : ∀ v ∈ T.vertexBoundary A, u₁ v = u₂ v) : EqOn u₁ u₂ (T.closedVertexSet A) := by
  rintro x (hx | hx)
  · have := (h₁.sub h₂).abs_le h le_rfl (fun v hv => by simp [hbd v hv]) hx
    have hzero : u₁ x - u₂ x = 0 := by simpa using this
    linarith
  · exact hbd x hx

/-! ### (b) The converse: truncation -/

/-- The truncation `max (min x k) (-k)`. -/
private noncomputable def clamp (k x : ℝ) : ℝ := max (min x k) (-k)

private lemma abs_clamp_le {k : ℝ} (hk : 0 ≤ k) (x : ℝ) : |clamp k x| ≤ k := by
  rw [clamp, _root_.abs_le]
  exact ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩

private lemma clamp_of_abs_le {k x : ℝ} (h : |x| ≤ k) : clamp k x = x := by
  obtain ⟨h1, h2⟩ := _root_.abs_le.1 h
  rw [clamp, min_eq_left h2, max_eq_left h1]

private lemma abs_clamp_sub_le (k x y : ℝ) : |clamp k x - clamp k y| ≤ |x - y| := by
  unfold clamp
  refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max x k y k).trans ?_)
  simp

private lemma clamp_zero {k : ℝ} (hk : 0 ≤ k) : clamp k 0 = 0 :=
  clamp_of_abs_le (by simpa using hk)

private lemma abs_clamp_le_abs {k : ℝ} (hk : 0 ≤ k) (x : ℝ) : |clamp k x| ≤ |x| := by
  simpa [clamp_zero hk] using abs_clamp_sub_le k x 0

/-- The weak equation of a discrete solution with `ν ≡ 0` extends from bounded test functions to all test functions of
finite energy (Lemma 4.D(b)). -/
theorem IsDiscreteSolution.cellForm_eq_zero {u g : T.V → ℝ} (hu : IsDiscreteSolution T hfin b A 0 u)
    (hg : cellEnergy T hfin b A g < ⊤) (hg0 : ∀ v ∈ T.vertexBoundary A, g v = 0) :
    cellForm T hfin b A u g = 0 := by
  set G := touchingCellGraph T hfin A with hGdef
  let gk : ℕ → T.V → ℝ := fun k v => clamp k (g v)
  have hk0 : ∀ k : ℕ, (0 : ℝ) ≤ k := fun k => Nat.cast_nonneg k
  have hGu : G.HasFiniteEnergy u := hasFiniteEnergy_of_killedEnergy_lt_top hu.energy_lt_top
  have hGg : G.HasFiniteEnergy g := hasFiniteEnergy_of_killedEnergy_lt_top hg
  have hgradSq : ∀ k p, G.gradSq (gk k) p ≤ G.gradSq g p := fun k p => by
    refine mul_le_mul_of_nonneg_left ?_ (G.c_nonneg _ _)
    exact sq_le_sq.2 (abs_clamp_sub_le _ _ _)
  have hkillg := summable_killing_sq hg
  have hkillu := summable_killing_sq hu.energy_lt_top
  have hkbound : ∀ k (v : A), (b v : ℝ) * gk k v ^ 2 ≤ (b v : ℝ) * g v ^ 2 := fun k v => by
    refine mul_le_mul_of_nonneg_left ?_ (b v).coe_nonneg
    exact sq_le_sq.2 (abs_clamp_le_abs (hk0 k) _)
  have hEk : ∀ k, cellEnergy T hfin b A (gk k) < ⊤ := fun k => by
    refine killedEnergy_lt_top_iff.2 ⟨Summable.of_nonneg_of_le (G.gradSq_nonneg _) (hgradSq k) hGg, ?_⟩
    rw [compl_compl]
    refine (summable_subtype_iff_indicator (s := A) (f := fun v => (b v : ℝ) * gk k v ^ 2)).1 ?_
    exact Summable.of_nonneg_of_le (fun v => mul_nonneg (b v).coe_nonneg (sq_nonneg _)) (hkbound k) hkillg
  have htest : ∀ k, IsCellTest T hfin b A (gk k) := fun k =>
    ⟨⟨k, fun v _ => abs_clamp_le (hk0 k) _⟩, fun v hv => by simp only [gk]; rw [hg0 v hv, clamp_zero (hk0 k)], hEk k⟩
  have hzero : ∀ k, cellForm T hfin b A u (gk k) = 0 := fun k => by
    rw [hu.weak _ (htest k)]
    simp
  have hlim_v : ∀ v, ∀ᶠ k : ℕ in atTop, gk k v = g v := fun v => by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (|g v|)] with k hk
    exact clamp_of_abs_le hk
  -- the Dirichlet part
  have hD : Tendsto (fun k => ∑' p, G.gradProd u (gk k) p) atTop (𝓝 (∑' p, G.gradProd u g p)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun p => (G.gradSq u p + G.gradSq g p) / 2)
      ((Summable.add hGu hGg).div_const 2) (fun p => ?_) (Eventually.of_forall fun k p => ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hlim_v p.1, hlim_v p.2] with k h1 h2
      simp only [ConductanceGraph.gradProd, h1, h2]
    · rw [Real.norm_eq_abs]
      refine (G.abs_gradProd_le u (gk k) p).trans ?_
      linarith [hgradSq k p]
  -- the killing part
  have hK : Tendsto (fun k => ∑' v : A, (b v : ℝ) * (u v * gk k v)) atTop (𝓝 (∑' v : A, (b v : ℝ) * (u v * g v))) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun v : A => ((b v : ℝ) * u v ^ 2 + (b v : ℝ) * g v ^ 2) / 2)
      ((hkillu.add hkillg).div_const 2) (fun v => ?_) (Eventually.of_forall fun k v => ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hlim_v v] with k h1
      rw [h1]
    · have hb0 : (0 : ℝ) ≤ b v := (b v).coe_nonneg
      have h1 := hkbound k v
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb0, abs_mul]
      have h2 : |u v| * |gk k v| ≤ (u v ^ 2 + gk k v ^ 2) / 2 := by
        rw [← sq_abs (u v), ← sq_abs (gk k v)]
        nlinarith [sq_nonneg (|u v| - |gk k v|)]
      nlinarith [mul_le_mul_of_nonneg_left h2 hb0]
  have hlim := (hD.div_const 2).add hK
  have hform : ∀ k, (∑' p, G.gradProd u (gk k) p) / 2 + ∑' v : A, (b v : ℝ) * (u v * gk k v) = 0 := fun k => by
    have := hzero k
    rwa [cellForm, killedForm, tsum_killing_eq_subtype, ConductanceGraph.dirichletForm] at this
  simp_rw [hform] at hlim
  rw [cellForm, killedForm, tsum_killing_eq_subtype, ConductanceGraph.dirichletForm]
  exact (tendsto_nhds_unique hlim tendsto_const_nhds)

/-- **Lemma 4.D(b)**: a discrete solution with `ν ≡ 0` minimises `𝓔_A` among the functions with its values on `∂A`. -/
theorem IsDiscreteSolution.isCellMinimizer {φ u : T.V → ℝ} (hu : IsDiscreteSolution T hfin b A 0 u)
    (hφ : ∀ v ∈ T.vertexBoundary A, u v = φ v) : IsCellMinimizer T hfin b A φ u := by
  classical
  have hmin : IsKilledMinimizer (touchingCellGraph T hfin A) b Aᶜ u u :=
    isKilledMinimizer_of_killedForm_eq_zero (fun _ _ => rfl) hu.energy_lt_top fun g hg hg0 =>
      hu.cellForm_eq_zero hg fun v hv => hg0 hv.1
  refine ⟨hφ, hu.energy_lt_top, fun f hf => ?_⟩
  have hcongr : EqOn (A.piecewise f u) f (T.closedVertexSet A) := by
    rintro v (hv | hv)
    · exact Set.piecewise_eq_of_mem _ _ _ hv
    · rw [Set.piecewise_eq_of_notMem _ _ _ hv.1, hφ v hv, hf v hv]
  rw [← cellEnergy_congr hcongr]
  exact hmin.le _ fun v hv => Set.piecewise_eq_of_notMem _ _ _ hv

/-! ### (f) Existence -/

/-- Existence of the minimiser, for `A` of accessible boundary and data with a finite energy extension: Prop 2.1 without
connectedness. -/
theorem exists_isCellMinimizer (h : CellsAccessible T A) {φ : T.V → ℝ}
    (hext : ∃ g, (∀ v ∈ T.vertexBoundary A, g v = φ v) ∧ cellEnergy T hfin b A g < ⊤) :
    ∃ u, IsCellMinimizer T hfin b A φ u := by
  classical
  obtain ⟨g, hgφ, hg⟩ := hext
  have hpt : ∀ x : T.V, ∃ C : ℝ≥0, ∀ g' : T.V → ℝ, EqOn g' 0 Aᶜ →
      ENNReal.ofReal (g' x ^ 2) ≤ C * sqSum (killedWeight (touchingCellGraph T hfin A) b Aᶜ)
        killedFunctional g' := by
    intro x
    obtain ⟨C, hC⟩ := h.exists_ofReal_sq_le (hfin := hfin) (b := b) x
    refine ⟨C, fun g' hg' => ?_⟩
    rw [← killedEnergy_eq_sqSum]
    exact hC g' hg'
  obtain ⟨u, hu⟩ := exists_isSqMinimizer (killedWeight (touchingCellGraph T hfin A) b Aᶜ) killedFunctional
    (B := Aᶜ) (φ := g) hpt ⟨g, fun _ _ => rfl, by rw [← killedEnergy_eq_sqSum]; exact hg⟩
  have hu' : IsKilledMinimizer (touchingCellGraph T hfin A) b Aᶜ g u :=
    isKilledMinimizer_iff_isSqMinimizer.2 hu
  refine ⟨u, ⟨fun v hv => (hu'.eqOn hv.1).trans (hgφ v hv), hu'.lt_top, fun f hf => ?_⟩⟩
  have hcongr : EqOn (A.piecewise f g) f (T.closedVertexSet A) := by
    rintro v (hv | hv)
    · exact Set.piecewise_eq_of_mem _ _ _ hv
    · rw [Set.piecewise_eq_of_notMem _ _ _ hv.1, hgφ v hv, hf v hv]
  rw [← cellEnergy_congr hcongr]
  exact hu'.le _ fun v hv => Set.piecewise_eq_of_notMem _ _ _ hv

/-- **Lemma 4.D(f)**, `ν ≡ 0`: boundary data with a bounded extension of finite energy admit a discrete solution. -/
theorem exists_isDiscreteSolution_zero (h : CellsAccessible T A) {φ : T.V → ℝ}
    (hext : ∃ g, (∀ v ∈ T.vertexBoundary A, g v = φ v) ∧ cellEnergy T hfin b A g < ⊤)
    (hφ : ∃ M, ∀ v ∈ T.vertexBoundary A, |φ v| ≤ M) :
    ∃ u, IsDiscreteSolution T hfin b A 0 u ∧ ∀ v ∈ T.vertexBoundary A, u v = φ v := by
  obtain ⟨u, hu⟩ := exists_isCellMinimizer (hfin := hfin) (b := b) h hext
  exact ⟨u, hu.isDiscreteSolution h hφ, hu.boundary⟩

/-- **Lemma 4.D(f)**, `A` finite: the system (4.23) has a discrete solution with any boundary values. -/
theorem exists_isDiscreteSolution_of_finite (h : CellsAccessible T A) (hA : A.Finite) (f φ : T.V → ℝ) :
    ∃ u, IsDiscreteSolution T hfin b A f u ∧ ∀ v ∈ T.vertexBoundary A, u v = φ v := by
  classical
  have : Fintype A := hA.fintype
  set G := touchingCellGraph T hfin A with hGdef
  have hfe : ∀ w : T.V → ℝ, G.HasFiniteEnergy w := fun w =>
    hasFiniteEnergy_of_killedEnergy_lt_top (cellEnergy_lt_top_of_finite (hfin := hfin) (b := b) hA w)
  let ext : (A → ℝ) → T.V → ℝ := fun w v => if hv : v ∈ A then w ⟨v, hv⟩ else 0
  have hext_mem : ∀ (w : A → ℝ) (v : A), ext w v = w v := fun w v => by simp [ext, v.2]
  have hext_add : ∀ w w' : A → ℝ, ext (w + w') = ext w + ext w' := fun w w' => by
    funext v
    by_cases hv : v ∈ A <;> simp [ext, hv]
  have hext_smul : ∀ (t : ℝ) (w : A → ℝ), ext (t • w) = t • ext w := fun t w => by
    funext v
    by_cases hv : v ∈ A <;> simp [ext, hv]
  let Lop : (A → ℝ) →ₗ[ℝ] (A → ℝ) :=
    { toFun := fun w v => -graphLaplacian G (ext w) v + b v * w v
      map_add' := fun w w' => by
        funext v
        simp only [Pi.add_apply]
        rw [hext_add, graphLaplacian_add (hfe _) (hfe _)]
        ring
      map_smul' := fun t w => by
        funext v
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [hext_smul, graphLaplacian_smul]
        ring }
  have hsolves : ∀ w : A → ℝ, ∀ r : A → ℝ, Lop w = r → ∀ v (hv : v ∈ A),
      -discreteLaplacian T (ext w) v + b v * ext w v = r ⟨v, hv⟩ := by
    intro w r hw v hv
    rw [← hw, ← graphLaplacian_touchingCellGraph (hfin := hfin) _ hv, hext_mem w ⟨v, hv⟩]
    rfl
  have hinj : Function.Injective Lop := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hsol : IsDiscreteSolution T hfin b A 0 (ext w) :=
      isDiscreteSolution_of_finite hA fun v hv => hsolves w 0 hw v hv
    funext v
    have hbd : ∀ x ∈ T.vertexBoundary A, |ext w x| ≤ 0 := fun x hx => by simp [ext, hx.1]
    have := hsol.abs_le h le_rfl hbd v.2
    rw [hext_mem] at this
    simpa using this
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective.1 hinj)
    (fun v : A => f v + graphLaplacian G ((Aᶜ).indicator φ) v)
  have hφ0 : ∀ v ∈ A, (Aᶜ).indicator φ v = 0 := fun v hv => indicator_of_notMem (show v ∉ Aᶜ from fun h => h hv) _
  refine ⟨ext w + (Aᶜ).indicator φ, isDiscreteSolution_of_finite hA fun v hv => ?_, fun v hv => ?_⟩
  · have h1 := hsolves w _ hw v hv
    rw [← graphLaplacian_touchingCellGraph (hfin := hfin) _ hv] at h1 ⊢
    rw [graphLaplacian_add (hfe _) (hfe _)]
    simp only [Pi.add_apply, hφ0 v hv, add_zero]
    linarith
  · simp [ext, hv.1]

end ParameterizedWalk
