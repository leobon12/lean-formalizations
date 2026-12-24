import ThickPoints.DaDefs

/-!
# C1, and what follows from C2 for subsets, embedded cubes, boxes and graphs

The theorems `…_of_stCube` take Lebesgue's covering theorem `StCube` as a hypothesis; `DaMain.lean` removes it.
-/

open Set
open ConformalDimension.Brouwer

namespace ThickPoints.Da

variable {X : Type*} [TopologicalSpace X]

/-- **C1.** A preconnected subset with two points gives dimension at least one. -/
theorem one_le_coveringDim_of_isPreconnected [T1Space X] {C : Set X} (hC : IsPreconnected C)
    (h : C.Nontrivial) : 1 ≤ coveringDim X := by
  have : PreconnectedSpace (closure C) := Subtype.preconnectedSpace hC.closure
  have : Nontrivial (closure C) := (h.mono subset_closure).coe_sort
  exact one_le_coveringDim_of_connected.trans
    (coveringDim_le_of_isClosedEmbedding (isClosed_closure (s := C)).isClosedEmbedding_subtypeVal)

/-- **C1 for subsets.** -/
theorem one_le_coveringDim_of_subset [T1Space X] {S C : Set X} (hCS : C ⊆ S) (hC : IsPreconnected C)
    (h : C.Nontrivial) : 1 ≤ coveringDim S := by
  have hpre : IsPreconnected (Subtype.val ⁻¹' C : Set S) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 hCS]
    exact hC
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  exact one_le_coveringDim_of_isPreconnected hpre
    ⟨⟨x, hCS hx⟩, hx, ⟨y, hCS hy⟩, hy, fun h => hxy (congrArg Subtype.val h)⟩

/-- A compact space which maps continuously and injectively into `S` has at most the dimension of `S`. -/
theorem coveringDim_le_of_injective {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space X]
    {S : Set X} (G : K → X) (hG : Continuous G) (hi : Function.Injective G) (hS : ∀ z, G z ∈ S) :
    coveringDim K ≤ coveringDim S :=
  coveringDim_le_of_isClosedEmbedding ((hG.subtype_mk hS).isClosedEmbedding
    fun _ _ h => hi (congrArg Subtype.val h))

/-- The dimension is monotone for compact subsets of a Hausdorff space. -/
theorem coveringDim_mono_of_isCompact [T2Space X] {K S : Set X} (hK : IsCompact K) (h : K ⊆ S) :
    coveringDim K ≤ coveringDim S :=
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  coveringDim_le_of_injective Subtype.val continuous_subtype_val Subtype.val_injective fun z => h z.2

theorem homeo_of_stCube (hcube : StCube) [T2Space X] {k : ℕ} {S K : Set X} (hKS : K ⊆ S)
    (e : unitCube (Fin k) ≃ₜ K) : (k : WithBot ℕ∞) ≤ coveringDim S := by
  have : CompactSpace (unitCube (Fin k)) := isCompact_iff_compactSpace.1 isCompact_unitCube
  exact (hcube k).trans (coveringDim_le_of_injective (fun z => (e z : X))
    (continuous_subtype_val.comp e.continuous) (Subtype.val_injective.comp e.injective)
    fun z => hKS (e z).2)

theorem image_of_stCube (hcube : StCube) [T2Space X] {k : ℕ} {S : Set X} {a b : Fin k → ℝ}
    {F : (Fin k → ℝ) → X} (hab : ∀ i, a i < b i) (hF : ContinuousOn F (Icc a b))
    (hi : InjOn F (Icc a b)) (hS : MapsTo F (Icc a b) S) : (k : WithBot ℕ∞) ≤ coveringDim S := by
  have : CompactSpace (unitCube (Fin k)) := isCompact_iff_compactSpace.1 isCompact_unitCube
  let L : unitCube (Fin k) → (Fin k → ℝ) := fun x i =>
    a i + (x : EuclideanSpace ℝ (Fin k)) i * (b i - a i)
  have hL : Continuous L := continuous_pi fun i => continuous_const.add
    (((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).mul continuous_const)
  have hLm : ∀ x, L x ∈ Icc a b := fun x => by
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := mul_nonneg (x.2 i).1 (sub_pos.2 (hab i)).le
      simp only [L]; linarith
    · have := mul_le_mul_of_nonneg_right (x.2 i).2 (sub_pos.2 (hab i)).le
      simp only [L]; linarith
  have hLi : Function.Injective L := fun x y h => by
    apply Subtype.ext
    ext i
    have h1 : a i + (x : EuclideanSpace ℝ (Fin k)) i * (b i - a i) =
      a i + (y : EuclideanSpace ℝ (Fin k)) i * (b i - a i) := congrFun h i
    exact mul_right_cancel₀ (sub_pos.2 (hab i)).ne' (add_left_cancel h1)
  exact (hcube k).trans (coveringDim_le_of_injective (fun z => F (L z))
    (hF.comp_continuous hL hLm) (fun x y h => hLi (hi (hLm x) (hLm y) h)) fun z => hS (hLm z))

/-- Graphs over any choice `σ` of `k` coordinates: `F v` has the coordinates `v` at the places `σ`. -/
theorem graph_of_stCube (hcube : StCube) {ι : Type*} {k : ℕ} {S : Set (EuclideanSpace ℝ ι)}
    {a b : Fin k → ℝ} (σ : Fin k → ι) {F : (Fin k → ℝ) → EuclideanSpace ℝ ι} (hab : ∀ i, a i < b i)
    (hF : ContinuousOn F (Icc a b)) (hσ : ∀ v ∈ Icc a b, ∀ i, F v (σ i) = v i)
    (hS : ∀ v ∈ Icc a b, F v ∈ S) : (k : WithBot ℕ∞) ≤ coveringDim S :=
  image_of_stCube hcube hab hF
    (fun v hv w hw h => funext fun i => by rw [← hσ v hv i, h, hσ w hw i]) hS

theorem stGraph_of_stCube (hcube : StCube) : StGraph := by
  intro d k hkd S a b f hab hf hS
  refine graph_of_stCube hcube (fun i => ⟨i.1, by omega⟩) hab ?_ ?_ hS
  · refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    by_cases h : i.1 < k
    · simp only [h, dite_true]; exact (continuous_apply _).continuousOn
    · simp only [h, dite_false]; exact continuousOn_pi.1 hf _
  · intro v _ i
    simp

/-- A subset of `ℝ^d` with nonempty interior has dimension at least `d`. -/
theorem interior_of_stCube (hcube : StCube) {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : (interior S).Nonempty) : (d : WithBot ℕ∞) ≤ coveringDim S := by
  obtain ⟨x, hx⟩ := hS
  have hc : Continuous fun v : Fin d → ℝ => (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d)) :=
    PiLp.continuous_toLp 2 _
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.preimage hc) (WithLp.ofLp x) hx
  refine image_of_stCube hcube (a := fun i => x i - r / 2) (b := fun i => x i + r / 2)
    (F := fun v => WithLp.toLp 2 v) (fun i => by linarith) hc.continuousOn
    (fun v _ w _ h => congrArg WithLp.ofLp h) fun v hv => interior_subset (hball ?_)
  refine lt_of_le_of_lt ((dist_pi_le_iff (half_pos hr).le).2 fun i => ?_) (half_lt_self hr)
  rw [Real.dist_eq, abs_le]
  have h1 := hv.1 i
  have h2 := hv.2 i
  simp only at h1 h2
  constructor <;> linarith

end ThickPoints.Da
