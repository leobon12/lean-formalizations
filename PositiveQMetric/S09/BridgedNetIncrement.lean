import PositiveQMetric.S09.BridgedNetSurgery
import PositiveQMetric.S09.BlockIncrement

/-!
# One block refresh of the actual objective from surgery outputs (bridged, SV-09.19)

`network_refresh_log_increment_gen`: round 1's `network_refresh_log_increment_le` with the Proposition 8.2
data replaced by generic surgery outputs (`SurgeryOut`, see `BridgedNetSurgery`). With the net form
(`surgeryOut_of_netAttaches`) the surgery budget is `coef · ℓ + Kmass` per surgery, the core budget being
paid once per surgery and not once per arm.
-/

noncomputable section

open Set MeasureTheory
open HigherDimLFPP.DGZ
open scoped ENNReal

namespace PositiveQMetric

variable {d : ℕ} {T : NetworkGeometry d}

/-- **One block refresh of the actual objective, from surgery outputs.** -/
theorem network_refresh_log_increment_gen (G : MarkedPolygonalNetwork T)
    (w w' : NetworkDensity d) (Z Z' : Fin 2 → NetworkBarrier d) (C : Scale)
    (lam : NetworkPenaltyParameter) {ε : ℝ} (hε : 0 ≤ ε)
    (hnear : G.objective w Z C lam ≤ networkF T w Z C lam + ε)
    (v : Space d) {r₀ r₁ : ℝ} (hr : r₀ < r₁) {U : Set (Space d)} (hU : U ⊆ obox v r₀)
    (hwloc : ∀ x ∉ U, w'.val x = w.val x) (hZloc : ∀ i, ∀ x ∉ U, (Z' i).val x = (Z i).val x)
    {A Kg : Set (Space d)} {Bg : ℝ≥0∞} (hBg : Bg ≠ ⊤)
    (hglob : SurgeryOut G.graph v r₀ r₁ A Kg (fun x => ENNReal.ofReal (w.val x)) Bg)
    (hA : A ⊆ T.ambient) (hAU : Disjoint A U)
    (A' : Fin 2 → Set (Space d)) (K' : Fin 2 → PolygonalTrace (Space d)) (B : Fin 2 → ℝ≥0∞)
    (hB : ∀ i, B i ≠ ⊤)
    (hmark : ∀ i, (G.mark i).trace ∩ obox v r₀ = ∅ ∨
      (SurgeryOut (G.mark i) v r₀ r₁ (A' i) (K' i).trace (fun x => ENNReal.ofReal (w.val x)) (B i) ∧
        A' i ⊆ T.target i ∧ Disjoint (A' i) U ∧
        Ioo (v (T.coordinate i) - r₁) (v (T.coordinate i) + r₁) ⊆ T.coord i '' (K' i).trace))
    (hlong : ∀ i, 2 * r₁ ≤ T.right i - T.left i)
    (x : Fin 2 → ℝ → Space d) (Nset : Fin 2 → Set ℝ) (hN : ∀ i, volume (Nset i) = 0)
    (hx : ∀ i, ∀ t ∈ Icc (T.left i) (T.right i), t ∉ Nset i → x i t ∈ (G.mark i).trace ∧
      T.coord i (x i t) = t ∧
      ∀ y ∈ (G.mark i).trace, T.coord i y = t → (Z i).val (x i t) ≤ (Z i).val y)
    (Eset J : Fin 2 → Set ℝ)
    (hEset : ∀ i, Eset i = {t | t ∈ Icc (T.left i) (T.right i) ∧ x i t ∈ obox v r₁})
    (hEm : ∀ i, MeasurableSet (Eset i)) (hEJ : ∀ i, Eset i ⊆ J i)
    (hJ : ∀ i, MeasurableSet (J i)) (hJfin : ∀ i, volume (J i) < ⊤)
    (hJpos : ∀ i, 0 < volume.real (J i)) {δ : ℝ}
    (hJδ : ∀ i, volume.real (J i) ≤ δ * (T.right i - T.left i))
    (Zc : Fin 2 → ℝ → ℝ) (hZcm : ∀ i, Measurable (Zc i)) (hZc0 : ∀ i, ∀ t ∈ J i, 0 ≤ Zc i t)
    (Aamp : Fin 2 → ℝ) {c : ℝ} (hc : 0 < c) (hAamp : ∀ i, 1 ≤ Aamp i)
    (htail : ∀ i, ∀ u ≥ 0, volume.real {t | t ∈ J i ∧ u < Zc i t} ≤
      volume.real (J i) * min 1 (Aamp i * Real.exp (-c * u)))
    (hcrossK : ∀ i, ∀ t ∈ J i, ∃ y ∈ (K' i).trace, T.coord i y = t ∧ (Z' i).val y ≤ Zc i t) :
    ∃ dpen : Fin 2 → ℝ,
      (∀ i, 0 ≤ dpen i ∧ (volume.real (Eset i) / (T.right i - T.left i) = 0 → dpen i = 0) ∧
        (0 < volume.real (Eset i) / (T.right i - T.left i) →
          dpen i ≤ c⁻¹ * (volume.real (Eset i) / (T.right i - T.left i)) *
            ((1 + Real.log (Aamp i)) +
              Real.log (δ / (volume.real (Eset i) / (T.right i - T.left i))))) ∧
        volume.real (Eset i) / (T.right i - T.left i) ≤ δ) ∧
      max (Real.log (networkF T w' Z' C lam) - Real.log (networkF T w Z C lam)) 0 ≤
        Real.log (1 + (Bg + (B 0 + B 1)).toReal / networkF T w Z C lam) +
          lam.val * (dpen 0 + dpen 1) + Real.log (1 + ε / (2 * C.val)) := by
  set W : Space d → ℝ≥0∞ := fun x => ENNReal.ofReal (w.val x) with hW
  obtain ⟨G', hG'U, _, hMret, _, hMor, _, hmass⟩ :=
    marked_exterior_surgery_gen G v hr W hU hglob hA hAU A' (fun i => (K' i).trace) B hmark hlong
  have hpen : ∀ i, ∃ dp : ℝ, G'.penalty (Z' i) i ≤ G.penalty (Z i) i + dp ∧ 0 ≤ dp ∧
      (volume.real (Eset i) / (T.right i - T.left i) = 0 → dp = 0) ∧
      (0 < volume.real (Eset i) / (T.right i - T.left i) →
        dp ≤ c⁻¹ * (volume.real (Eset i) / (T.right i - T.left i)) *
          ((1 + Real.log (Aamp i)) +
            Real.log (δ / (volume.real (Eset i) / (T.right i - T.left i))))) ∧
      volume.real (Eset i) / (T.right i - T.left i) ≤ δ := by
    intro i
    have h := mark_penalty_increment_le G G' i (Z i) (Z' i) v hr hU (hZloc i) (K' i)
      (hMret i) (hMor i) (x i) (Nset i) (hN i) (hx i) (hEset i) (hEm i) (hEJ i) (hJ i)
      (hJfin i) (hJpos i)
      (hJδ i) (Zc i) (hZcm i) (hZc0 i) hc (hAamp i) (htail i) (hcrossK i)
    exact ⟨_, h⟩
  choose dpen hdpen using hpen
  refine ⟨dpen, fun i => ⟨(hdpen i).2.1, (hdpen i).2.2.1, (hdpen i).2.2.2.1,
    (hdpen i).2.2.2.2⟩, ?_⟩
  have hmass' : G'.graph.mass (fun x => ENNReal.ofReal (w'.val x)) = G'.graph.mass W := by
    unfold PolygonalTrace.mass
    apply setLIntegral_congr_fun G'.graph.measurableSet_trace
    intro y hy
    simp only [hW]
    rw [hwloc y (fun hyU => Set.disjoint_left.mp hG'U hy hyU)]
  set X : ℝ≥0∞ := Bg + (B 0 + B 1) with hX
  have hGfin : G.graph.mass W < ⊤ := G.density_mass_lt_top w
  have hXfin : X ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hBg, ENNReal.add_ne_top.mpr ⟨hB 0, hB 1⟩⟩
  have hmassR : (G'.graph.mass (fun x => ENNReal.ofReal (w'.val x))).toReal ≤
      (G.graph.mass (fun x => ENNReal.ofReal (w.val x))).toReal + X.toReal := by
    rw [hmass', ← ENNReal.toReal_add hGfin.ne hXfin]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hGfin.ne, hXfin⟩) hmass
  exact log_network_refresh_posPart_le_nearMin G G' w w' Z Z' C lam ENNReal.toReal_nonneg
    (hdpen 0).2.1 (hdpen 1).2.1 hε hnear hmassR (hdpen 0).1 (hdpen 1).1

end PositiveQMetric

#print axioms PositiveQMetric.network_refresh_log_increment_gen
