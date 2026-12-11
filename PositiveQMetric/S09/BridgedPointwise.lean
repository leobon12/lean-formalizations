import PositiveQMetric.S09.BlockIncrement

/-!
# The per-block increment in the form of `S09BlockAnalytic` (SV-09.19, pointwise; bridged)

For one fine block `S` and one outcome, the clause of `S09BlockAnalytic` /
`S09BlockPresentation`

`max(Y(new) − Y(old), 0) ≤ u + (R 2^{-cL}) e^{CG} θ + λ(d₀ + d₁) + log(1 + ε/(2Cₙ))`

follows from the landed deterministic theorems:

* **active block** (`active_block_increment_split`): the conclusion of
  `network_refresh_log_increment_le` (surgery with the Proposition 8.2 cores) splits, by
  `log(1+x) ≤ x`, into the core ratio `u = (core masses)/F` and the relative-arm ratio
  `θ = (old band mass)/F`, once the restored attachment coefficient satisfies
  `3·coef ≤ R 2^{-cL} e^{CG}` (`coreAttaches_of_unit` gives `coef = c_u e^{2ξG}`);
* **inactive block** (`inactive_block_increment_le`): if the old near-minimizer avoids the refreshed
  influence `U`, its objective is unchanged by the refresh, so the increment is at most the
  near-minimizer error `log(1 + ε/(2C))` (all ratios zero, as in SV-09.13).
-/

noncomputable section

open Set MeasureTheory
open HigherDimLFPP.DGZ
open scoped ENNReal

namespace PositiveQMetric

/-- `log(1 + (X + c₃ℓ)/F) ≤ X/F + A (ℓ/F)` for `c₃ ≤ A`, inside an increment bound. -/
theorem log_increment_split {x F Xr ℓr c3 A dd e : ℝ} (hF : 0 < F) (hX : 0 ≤ Xr)
    (hℓ : 0 ≤ ℓr) (hc3 : 0 ≤ c3) (hcA : c3 ≤ A)
    (h : x ≤ Real.log (1 + (Xr + c3 * ℓr) / F) + dd + e) :
    x ≤ Xr / F + A * (ℓr / F) + dd + e := by
  have h1 := log_one_add_div_le_split hX (mul_nonneg hc3 hℓ) hF
  have h2 : c3 * ℓr / F ≤ A * (ℓr / F) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hcA (div_nonneg hℓ hF.le)
  linarith

/-- **Active block.** The surgery bound of `network_refresh_log_increment_le`, with the mass
increment `(X + 3 coef ℓ).toReal` (core masses `X`, old band mass `ℓ`), gives the split form with
`u = X/F`, `θ = ℓ/F` as soon as `3 coef ≤ A`. -/
theorem active_block_increment_split {x F A dd e : ℝ} {X coef ℓ : ℝ≥0∞} (hF : 0 < F)
    (hX : X ≠ ⊤) (hcoef : coef ≠ ⊤) (hℓ : ℓ ≠ ⊤) (hcA : 3 * coef.toReal ≤ A)
    (h : x ≤ Real.log (1 + (X + 3 * (coef * ℓ)).toReal / F) + dd + e) :
    x ≤ X.toReal / F + A * (ℓ.toReal / F) + dd + e := by
  have hsplit : (X + 3 * (coef * ℓ)).toReal = X.toReal + 3 * coef.toReal * ℓ.toReal := by
    rw [ENNReal.toReal_add hX (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top hcoef hℓ)),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    norm_num
    ring
  rw [hsplit] at h
  exact log_increment_split hF ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    (by positivity) hcA h

/-- Section penalties only see the barrier on the mark. -/
theorem sectionPenalty_congr_on {E : Type*} {A : Set E} {coord Z Z' : E → ℝ} {a b : ℝ}
    (hcov : Icc a b ⊆ coord '' A) (hZ : ∀ x ∈ A, Z' x = Z x) :
    sectionPenalty A coord Z' a b hcov = sectionPenalty A coord Z a b hcov := by
  unfold sectionPenalty sectionMinimum
  congr 1
  congr 1
  funext t
  congr 1
  exact Set.image_congr fun y hy => hZ y hy.1

/-- **Inactive block.** If the old `ε`-near-minimizer avoids the refreshed influence `U`, the
refresh increases `log F` by at most the near-minimizer error. -/
theorem inactive_block_increment_le {d : ℕ} {T : NetworkGeometry d}
    (G : MarkedPolygonalNetwork T) (w w' : NetworkDensity d) (Z Z' : Fin 2 → NetworkBarrier d)
    (C : Scale) (lam : NetworkPenaltyParameter) {ε : ℝ} (hε : 0 ≤ ε)
    (hnear : G.objective w Z C lam ≤ networkF T w Z C lam + ε) {U : Set (Space d)}
    (hGU : Disjoint G.graph.trace U)
    (hwloc : ∀ x ∉ U, w'.val x = w.val x) (hZloc : ∀ i, ∀ x ∉ U, (Z' i).val x = (Z i).val x) :
    max (Real.log (networkF T w' Z' C lam) - Real.log (networkF T w Z C lam)) 0 ≤
      Real.log (1 + ε / (2 * C.val)) := by
  have hmass : (G.graph.mass (fun x => ENNReal.ofReal (w'.val x))).toReal ≤
      (G.graph.mass (fun x => ENNReal.ofReal (w.val x))).toReal + 0 := by
    rw [add_zero]
    apply le_of_eq
    congr 1
    unfold PolygonalTrace.mass
    apply setLIntegral_congr_fun G.graph.measurableSet_trace
    intro y hy
    simp only
    rw [hwloc y (fun hyU => Set.disjoint_left.mp hGU hy hyU)]
  have hpen : ∀ i, G.penalty (Z' i) i ≤ G.penalty (Z i) i + 0 := by
    intro i
    rw [add_zero]
    apply le_of_eq
    unfold MarkedPolygonalNetwork.penalty
    exact sectionPenalty_congr_on (G.covers i) fun y hy =>
      hZloc i y (fun hyU => Set.disjoint_left.mp hGU (G.mark_subset_graph i hy) hyU)
  have h := log_network_refresh_posPart_le_nearMin G G w w' Z Z' C lam le_rfl le_rfl le_rfl
    hε hnear hmass (hpen 0) (hpen 1)
  simpa using h

end PositiveQMetric

#print axioms PositiveQMetric.log_increment_split
#print axioms PositiveQMetric.active_block_increment_split
#print axioms PositiveQMetric.sectionPenalty_congr_on
#print axioms PositiveQMetric.inactive_block_increment_le
