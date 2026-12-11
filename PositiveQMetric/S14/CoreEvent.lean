import PositiveQMetric.S14.Core

/-!
# SV-14.13 assembled: one finite core for all realized representatives

Lemma 13.7, clauses on the core, paper text lines 2997–3023 and 3107–3115
(PDF pp. 56–58). For every sufficiently large deterministic depth `L`, on the
§3 small-cluster event at level `L`, all realized level-`L` representatives of
points of the test band (nice infinite-cluster vertices within
`(B+2)(1+L)^2 ρ_L` of their points) belong to the deterministic finite menu
`coreMenuIndices d L` (image `coreMenu z r L ⊂ V`, rational for rational
`z, r`), and any two of them are joined inside `V` by an actual E-path of
length at most the total mass of one finite family of good-edge paths, which
is at most `4 d 7^d 2^{dL} T c e^{A}` with `A ≥ sup_V ξ G_L`. With
`c = cᴱ_(r2^-L)` and `A = ξ sup_(V')G_L`, dividing by `sᴱ_r(z) = cᴱ_r e^{ξh_r(z)}`
gives the envelope `Z_L` of (13.7), whose moments are `core_envelope_moment`.
The deterministic depth threshold (`exists_core_mesh_level`) makes the
representative perturbations and the bad-cluster detours shorter than the
clearance of the reference annulus.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal
open HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt obox cbox)
open HigherDimLQGMetric.DGZ
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S14

/-- SV-14.13 (`mesh_core_with_moments`, core clauses). -/
theorem mesh_core_connects_representatives {d : ℕ} (hd : 3 ≤ d) (B : ℕ) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ (E : ExtMetric (Fin d → ℝ)) (Good Fine : Set (Zd d)),
      Goodᶜ.Finite → SmallClusters Good (B * (1 + L) ^ 2) →
      ∀ (z : Fin d → ℝ) (r T c : ℝ), 0 < r → 0 < T → 0 < c →
      ∀ (ξ : ℝ) (G : (Fin d → ℝ) → ℝ) (A : ℝ), (∀ y ∈ workingAnnulus z r, ξ * G y ≤ A) →
      (∀ a ∈ Good,
        (fun i => z i + r * latPt (rscale L) a i) ∈ workingAnnulus z r →
        ∀ a', LAdj a a' →
          E.weightedDistOn (fun y => Real.exp (-ξ * G y))
            {y | ‖y - (fun i => z i + r * latPt (rscale L) a i)‖ < 2 * r * rscale L}
            ((fun i => z i + r * latPt (rscale L) a i),
              (fun i => z i + r * latPt (rscale L) a' i)) ≤ ENNReal.ofReal (T * c)) →
      ∃ mass : ℝ≥0∞,
        mass ≤ ENNReal.ofReal ((4 * (d : ℝ) * (7 : ℝ) ^ d) * (2 : ℝ) ^ (d * L) *
          T * c * Real.exp A) ∧
        ∀ (x x' : Fin d → ℝ) (u u' : Zd d),
          x ∈ testBand 0 1 → x' ∈ testBand 0 1 →
          u ∈ infCluster (NiceSitesOf Good Fine) → u' ∈ infCluster (NiceSitesOf Good Fine) →
          ‖WithLp.ofLp (latPt (rscale L) u) - x‖ ≤ ((B : ℝ) + 2) * (1 + (L : ℝ)) ^ 2 * rscale L →
          ‖WithLp.ofLp (latPt (rscale L) u') - x'‖ ≤
            ((B : ℝ) + 2) * (1 + (L : ℝ)) ^ 2 * rscale L →
          u ∈ coreMenuIndices d L ∧ u' ∈ coreMenuIndices d L ∧
          ∃ J : Path (E.pt (fun i => z i + r * latPt (rscale L) u i))
              (E.pt (fun i => z i + r * latPt (rscale L) u' i)),
            pathLength J ≤ mass ∧ ∀ t, E.val (J t) ∈ workingAnnulus z r := by
  obtain ⟨L₀, hL₀⟩ := exists_core_mesh_level B
  refine ⟨L₀, fun L hL E Good Fine hf hs z r T c hr hT hc ξ G A hG hgood => ?_⟩
  obtain ⟨hsmall, hclose⟩ := hL₀ L hL
  obtain ⟨edge, hV, hmass, hconn⟩ := annular_finite_core hd E Good hf hs hsmall z hr hT hc
    ξ G A hG hgood
  refine ⟨_, hmass, fun x x' u u' hx hx' hu hu' hux hux' => ?_⟩
  have hband : ∀ (q x : Fin d → ℝ), x ∈ testBand 0 1 →
      ‖q - x‖ ≤ ((B : ℝ) + 2) * (1 + (L : ℝ)) ^ 2 * rscale L →
      (3 : ℝ) / 4 ≤ ‖q‖ ∧ ‖q‖ ≤ 9 / 4 :=
    fun q x hx hq => representative_mem_reference_band hx (hq.trans hclose.le)
  have hsub := infCluster_mono (niceSitesOf_subset Good Fine)
  exact hconn u u' (hsub hu) (hsub hu') (hband _ x hx hux) (hband _ x' hx' hux')

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.mesh_core_connects_representatives
