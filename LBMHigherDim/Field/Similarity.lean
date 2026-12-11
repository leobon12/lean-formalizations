import LBMHigherDim.Field.Rotation
import HigherDimLQGMetric.Sphere.Scaling
import HigherDimLQGMetric.Sphere.Cont

/-!
# Invariance of the whole-space LGF under similarities (blueprint L1, Lemma 3.3; L0, Definition L0.4(d))

For `ϕ(y) = z + cUy` (`c > 0`, `U` a linear isometry), `simComp c U z h = h ∘ ϕ` (prototype `simComp`, `= isomComp U (affineComp c z h)`)
and `h^ϕ = h ∘ ϕ − h_c(z)` (`simNorm`):

* `ae_eqOn_of_continuousOn`: two random functions that are a.s. continuous on an open set and agree a.s. at each point agree a.s.
  on the whole set (a countable dense subset);
* **`IsWholeSpaceLGF.simComp`**: `h ∘ ϕ` is a whole-space LGF;
* **`IsWholeSpaceLGF.ae_sphereAvg_simComp`**: a.s., for ALL `r > 0` and `x`, `(h ∘ ϕ)_r(x) = h_{cr}(ϕ(x))`;
* **`IsWholeSpaceLGF.isNormalizedLGF_simNorm`**: `h^ϕ` is a normalized LGF (for every whole-space LGF `h`);
* **`IsNormalizedLGF.map_simNorm`**: for a normalized `h`, `h^ϕ` has the law of `h`;
* `IsWholeSpaceLGF.ae_sphereAvg_simNorm`: a.s., for all `r > 0` and `x`, `(h^ϕ)_r(x) = h_{cr}(ϕ(x)) − h_c(z)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ### A.s. equality on an open set from pointwise a.s. equality and continuity -/

/-- If `F ω` and `G ω` are a.s. continuous on the open set `S` of a second-countable space and `F ω p = G ω p` a.s. for each
`p ∈ S`, then a.s. `F ω = G ω` on all of `S`. -/
theorem ae_eqOn_of_continuousOn {Ω X : Type*} [MeasurableSpace Ω] {P : Measure Ω} [TopologicalSpace X]
    [SecondCountableTopology X] [TopologicalSpace.PseudoMetrizableSpace X] {S : Set X} (hS : IsOpen S) {F G : Ω → X → ℝ}
    (hF : ∀ᵐ ω ∂P, ContinuousOn (F ω) S) (hG : ∀ᵐ ω ∂P, ContinuousOn (G ω) S)
    (hpt : ∀ p ∈ S, ∀ᵐ ω ∂P, F ω p = G ω p) : ∀ᵐ ω ∂P, EqOn (F ω) (G ω) S := by
  obtain ⟨D, hDS, hDc, hSD⟩ := (TopologicalSpace.IsSeparable.of_separableSpace S).exists_countable_dense_subset
  haveI : Countable D := hDc
  have hD : ∀ᵐ ω ∂P, ∀ p : D, F ω p = G ω p := ae_all_iff.2 fun p => hpt p (hDS p.2)
  filter_upwards [hF, hG, hD] with ω h1 h2 h3
  exact EqOn.of_subset_closure (fun p hp => h3 ⟨p, hp⟩) h1 h2 hDS hSD

/-! ### `h ∘ ϕ` -/

theorem simComp_eq (c : ℝ) (U : Rd d ≃ₗᵢ[ℝ] Rd d) (z : Rd d) (h : DistRd d) :
    simComp c U z h = isomComp U (affineComp c z h) := rfl

theorem simComp_apply (c : ℝ) (U : Rd d ≃ₗᵢ[ℝ] Rd d) (z : Rd d) (h : DistRd d) (φ : TestRd d) :
    simComp c U z h φ = (c ^ d)⁻¹ * h (testAffinePull c z (testIsomPull U φ)) := by
  rw [simComp_eq, isomComp_apply', affineComp_apply]

theorem measurable_simComp (c : ℝ) (U : Rd d ≃ₗᵢ[ℝ] Rd d) (z : Rd d) : Measurable (simComp (d := d) c U z) :=
  (measurable_isomComp U).comp (measurable_affineComp c z)

/-- `(h + a) ∘ ϕ = h ∘ ϕ + a` (`c > 0`). -/
theorem simComp_addConst {c : ℝ} (hc : 0 < c) (U : Rd d ≃ₗᵢ[ℝ] Rd d) (z : Rd d) (h : DistRd d) (a : ℝ) :
    simComp c U z (addConst h a) = addConst (simComp c U z h) a := by
  rw [simComp_eq, affineComp_addConst hc, isomComp_addConst, simComp_eq]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

/-- **Lemma 3.3** (similarity invariance): `h ∘ ϕ` is a whole-space LGF. -/
theorem _root_.HigherDimLQGMetric.IsWholeSpaceLGF.simComp (hh : IsWholeSpaceLGF h P) {c : ℝ} (hc : 0 < c) (U : Rd d ≃ₗᵢ[ℝ] Rd d) (z : Rd d) :
    IsWholeSpaceLGF (fun ω => LBMHigherDim.simComp c U z (h ω)) P :=
  (hh.affineComp hc z).isomComp U

/-- `(h ∘ ϕ)_r(x) = h_{cr}(ϕ(x))` a.s., for one `(r, x)`. -/
theorem _root_.HigherDimLQGMetric.IsWholeSpaceLGF.ae_sphereAvg_simComp_at (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P) {c : ℝ} (hc : 0 < c)
    (U : Rd d ≃ₗᵢ[ℝ] Rd d) (z : Rd d) {r : ℝ} (hr : 0 < r) (x : Rd d) :
    ∀ᵐ ω ∂P, sphereAvg (LBMHigherDim.simComp c U z (h ω)) r x = sphereAvg (h ω) (c * r) (z + c • U x) := by
  filter_upwards [hh.ae_sphereAvg_affineComp hd hc z hr (U x)] with ω hω
  rw [simComp_eq, sphereAvg_isomComp (by omega), hω, add_comm]

/-- **Lemma 3.3, spherical averages**: a.s., for ALL `r > 0` and `x`, `(h ∘ ϕ)_r(x) = h_{cr}(ϕ(x))`. -/
theorem ae_forall_sphereAvg_simComp (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P) {c : ℝ} (hc : 0 < c)
    (U : Rd d ≃ₗᵢ[ℝ] Rd d) (z : Rd d) :
    ∀ᵐ ω ∂P, ∀ r : ℝ, 0 < r → ∀ x : Rd d,
      sphereAvg (LBMHigherDim.simComp c U z (h ω)) r x = sphereAvg (h ω) (c * r) (z + c • U x) := by
  have hS : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set (Rd d))) := isOpen_Ioi.prod isOpen_univ
  have hmap : ContinuousOn (fun p : ℝ × Rd d => ((c * p.1, z + c • U p.2) : ℝ × Rd d))
      (Ioi (0 : ℝ) ×ˢ (univ : Set (Rd d))) :=
    (by fun_prop : Continuous fun p : ℝ × Rd d => ((c * p.1, z + c • U p.2) : ℝ × Rd d)).continuousOn
  have hmaps : MapsTo (fun p : ℝ × Rd d => ((c * p.1, z + c • U p.2) : ℝ × Rd d))
      (Ioi (0 : ℝ) ×ˢ (univ : Set (Rd d))) (Ioi (0 : ℝ) ×ˢ (univ : Set (Rd d))) :=
    fun p hp => ⟨mul_pos hc hp.1, mem_univ _⟩
  have hF : ∀ᵐ ω ∂P, ContinuousOn (fun p : ℝ × Rd d => sphereAvg (LBMHigherDim.simComp c U z (h ω)) p.1 p.2)
      (Ioi (0 : ℝ) ×ˢ (univ : Set (Rd d))) :=
    ((hh.simComp hc U z).ae_continuousOn_sphereAvg hd).mono fun ω hω => hω.2
  have hG : ∀ᵐ ω ∂P, ContinuousOn (fun p : ℝ × Rd d => sphereAvg (h ω) (c * p.1) (z + c • U p.2))
      (Ioi (0 : ℝ) ×ˢ (univ : Set (Rd d))) :=
    (hh.ae_continuousOn_sphereAvg hd).mono fun ω hω =>
      (hω.2.comp hmap hmaps : ContinuousOn ((fun p : ℝ × Rd d => sphereAvg (h ω) p.1 p.2) ∘
        (fun p : ℝ × Rd d => ((c * p.1, z + c • U p.2) : ℝ × Rd d))) _)
  have hpt : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (Rd d)), ∀ᵐ ω ∂P,
      sphereAvg (LBMHigherDim.simComp c U z (h ω)) p.1 p.2 = sphereAvg (h ω) (c * p.1) (z + c • U p.2) :=
    fun p hp => hh.ae_sphereAvg_simComp_at hd hc U z hp.1 p.2
  have := ae_eqOn_of_continuousOn hS hF hG hpt
  filter_upwards [this] with ω hω r hr x
  have e := hω (show ((r, x) : ℝ × Rd d) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (Rd d)) from ⟨hr, mem_univ x⟩)
  simpa only using e

/-- Dot-notation form of `ae_forall_sphereAvg_simComp`. -/
theorem _root_.HigherDimLQGMetric.IsWholeSpaceLGF.ae_sphereAvg_simComp (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P) {c : ℝ}
    (hc : 0 < c) (U : Rd d ≃ₗᵢ[ℝ] Rd d) (z : Rd d) :
    ∀ᵐ ω ∂P, ∀ r : ℝ, 0 < r → ∀ x : Rd d,
      sphereAvg (LBMHigherDim.simComp c U z (h ω)) r x = sphereAvg (h ω) (c * r) (z + c • U x) :=
  ae_forall_sphereAvg_simComp hd hh hc U z

/-! ### `h^ϕ = h ∘ ϕ − h_c(z)` -/

/-- `h^ϕ := h ∘ ϕ − h_c(z)` for `ϕ(y) = z + cUy` (Definition L0.4(d)). -/
def simNorm (c : ℝ) (U : Rd d ≃ₗᵢ[ℝ] Rd d) (z : Rd d) (h : DistRd d) : DistRd d :=
  addConst (LBMHigherDim.simComp c U z h) (-sphereAvg h c z)

theorem measurable_simNorm (c : ℝ) (U : Rd d ≃ₗᵢ[ℝ] Rd d) (z : Rd d) : Measurable (simNorm (d := d) c U z) := by
  unfold simNorm
  exact Measurable.addConst (measurable_simComp c U z) (measurable_sphereAvg_left c z).neg

/-- A.s., for all `r > 0`, `x` and every constant `a`: `(k + a)_r(x) = k_r(x) + a` (`k` a whole-space LGF). -/
theorem _root_.HigherDimLQGMetric.IsWholeSpaceLGF.ae_sphereAvg_addConst (hd : 2 ≤ d) {k : Ω → DistRd d} (hk : IsWholeSpaceLGF k P) :
    ∀ᵐ ω ∂P, ∀ r : ℝ, 0 < r → ∀ x : Rd d, ∀ a : ℝ, sphereAvg (addConst (k ω) a) r x = sphereAvg (k ω) r x + a := by
  filter_upwards [hk.ae_continuousOn_sphereAvg hd] with ω hω r hr x a
  exact sphereAvg_addConst_of_tendsto (by omega) (hω.1 r hr x) a

/-- **Lemma 3.3**: `h^ϕ` is a normalized LGF (for every whole-space LGF `h`). -/
theorem _root_.HigherDimLQGMetric.IsWholeSpaceLGF.isNormalizedLGF_simNorm (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P) {c : ℝ} (hc : 0 < c)
    (U : Rd d ≃ₗᵢ[ℝ] Rd d) (z : Rd d) : IsNormalizedLGF (fun ω => simNorm c U z (h ω)) P := by
  have hk := hh.simComp hc U z
  refine ⟨hk.addConst ((measurable_sphereAvg_left c z).comp hh.measurable).neg, ?_⟩
  filter_upwards [hk.ae_sphereAvg_addConst hd, hh.ae_sphereAvg_simComp hd hc U z] with ω h1 h2
  rw [simNorm, h1 1 one_pos 0, h2 1 one_pos 0]
  simp

/-- `(h^ϕ)_r(x) = h_{cr}(ϕ(x)) − h_c(z)` a.s., for all `r > 0` and `x`. -/
theorem _root_.HigherDimLQGMetric.IsWholeSpaceLGF.ae_sphereAvg_simNorm (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P) {c : ℝ} (hc : 0 < c)
    (U : Rd d ≃ₗᵢ[ℝ] Rd d) (z : Rd d) :
    ∀ᵐ ω ∂P, ∀ r : ℝ, 0 < r → ∀ x : Rd d,
      sphereAvg (simNorm c U z (h ω)) r x = sphereAvg (h ω) (c * r) (z + c • U x) - sphereAvg (h ω) c z := by
  have hk := hh.simComp hc U z
  filter_upwards [hk.ae_sphereAvg_addConst hd, hh.ae_sphereAvg_simComp hd hc U z] with ω h1 h2 r hr x
  rw [simNorm, h1 r hr x, h2 r hr x, sub_eq_add_neg]

/-- **Lemma 3.3, law invariance**: for a normalized LGF `h`, `h^ϕ` has the law of `h`. -/
theorem _root_.HigherDimLQGMetric.IsNormalizedLGF.map_simNorm (hd : 2 ≤ d) (hh : IsNormalizedLGF h P) {c : ℝ} (hc : 0 < c)
    (U : Rd d ≃ₗᵢ[ℝ] Rd d) (z : Rd d) : P.map (fun ω => simNorm c U z (h ω)) = P.map h := by
  have hn := hh.1.isNormalizedLGF_simNorm hd hc U z
  exact IsNormalizedLGF.map_eq (by omega) hn hh (hn.1.ae_exists_tendsto_sphereAvgSeq hd one_pos 0)
    (hh.1.ae_exists_tendsto_sphereAvgSeq hd one_pos 0)

/-- The same for any whole-space LGF `h` and any normalized LGF `h'`: `h^ϕ` has the law of `h'`. -/
theorem _root_.HigherDimLQGMetric.IsWholeSpaceLGF.map_simNorm_eq (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P) {c : ℝ} (hc : 0 < c)
    (U : Rd d ≃ₗᵢ[ℝ] Rd d) (z : Rd d) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {h' : Ω' → DistRd d}
    (hh' : IsNormalizedLGF h' P') : P.map (fun ω => simNorm c U z (h ω)) = P'.map h' := by
  have hn := hh.isNormalizedLGF_simNorm hd hc U z
  exact IsNormalizedLGF.map_eq (by omega) hn hh' (hn.1.ae_exists_tendsto_sphereAvgSeq hd one_pos 0)
    (hh'.1.ae_exists_tendsto_sphereAvgSeq hd one_pos 0)

end LBMHigherDim
