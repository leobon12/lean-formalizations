import PositiveQMetric.S07.EndpointRepair
import PositiveQMetric.S07.Replacement

/-!
# SV-07.11, pathwise part: replacement of every coarse path

Paper Lemma 7.3, (7.5), text lines 1564–1610 (PDF pp. 29–30). On an
outcome where the upper fine labels have small bad components and the
coarse field oscillates by at most `O` on polynomially small cubes, the
weighted replacement of SV-07.9 (`replacement_cost_le`) holds for every
coarse path `γ` from `0` to `e₁` in `B_{3/2}`; the two endpoint repairs of
SV-07.10 (`full_endpoint_repair_of_smallClusters`) connect the actual
endpoints to fine-only free sites. Taking the infimum over `γ` (no
measurable geodesic selection) gives

`Dₙ(0,e₁;B₂) ≤ 2(6D+15)^d b e^{2ξO} D^♯(0,e₁;B_{3/2}) + S₀e^{ξh₀} + S₁e^{ξh₁}`,

with `S_v` the fine-only repair masses and `h_v` the coarse suprema on the
deterministic polynomial cubes about `v`.
-/

noncomputable section
open MeasureTheory Set
open HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt obox convex_obox mem_obox_self)
open HigherDimLQGMetric.DGZ

namespace PositiveQMetric

/-- The lattice site `2^m e₁`, whose mesh point is `e₁`. -/
def e1Site (d m : ℕ) : Zd d := fun i => if (i : ℕ) = 0 then (2 : ℤ) ^ m else 0

theorem latPt_e1Site (d m : ℕ) : latPt (rscale m) (e1Site d m) = HigherDimLFPP.e₁ d := by
  ext i
  rw [HigherDimLFPP.DGZ.latPt_apply]
  by_cases h : (i : ℕ) = 0
  · simp [e1Site, HigherDimLFPP.e₁, rscale, h]
  · simp [e1Site, HigherDimLFPP.e₁, h]

theorem latPt_zero_site (d : ℕ) (r : ℝ) : latPt r (0 : Zd d) = 0 := by
  ext i; rw [HigherDimLFPP.DGZ.latPt_apply]; simp

theorem obox_two_eq_cube (d : ℕ) : obox (0 : Space d) 2 = HigherDimLFPP.cube d := by
  ext z
  simp only [HigherDimLFPP.DGZ.obox, HigherDimLFPP.cube, mem_setOf_eq, PiLp.zero_apply, sub_zero]

theorem e1_mem_obox_three_halves (d : ℕ) : HigherDimLFPP.e₁ d ∈ obox (0 : Space d) (3/2) := by
  intro i
  simp only [HigherDimLFPP.e₁, PiLp.zero_apply, sub_zero]
  split_ifs <;> norm_num

theorem norm_e1 {d : ℕ} (hd : 0 < d) : ‖HigherDimLFPP.e₁ d‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have : ∑ i : Fin d, ‖(HigherDimLFPP.e₁ d) i‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
    · simp [HigherDimLFPP.e₁]
    · intro b _ hb
      have : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext h)
      simp [HigherDimLFPP.e₁, this]
    · simp
  rw [this, Real.sqrt_one]

/-- **SV-07.11, pathwise bound on the good event.** -/
theorem upper_pathwise_bound {d : ℕ} (hd : 2 ≤ d) {ξ r b O h₀ h₁ : ℝ}
    (hξ : 0 ≤ ξ) (hr : 0 < r) (hr1 : r ≤ 1) (hb : 0 ≤ b)
    {F G H : Space d → ℝ} (hF : Continuous F) (hG : Continuous G) (hH : Continuous H)
    {Good : Set (Zd d)} (hf : Goodᶜ.Finite) {D : ℕ} (hs : SmallClusters Good D)
    (hmesh : (4 * (D : ℝ) + 12) * r < (1 : ℝ) / 10)
    (hgood : ∀ z : Zd d, latPt r z ∈ obox (0 : Space d) 2 →
      z ∈ Good → z ∈ upperGoodSites ξ ⟨F, hF⟩ r b)
    (hosc : ∀ a ∈ obox (0 : Space d) (3 / 2),
      ∀ w ∈ obox a ((4 * (D : ℝ) + 12) * r), G w ≤ H a + O ∧ H a - O ≤ H w)
    (v₀ v₁ : Zd d) (hv₀ : latPt r v₀ = 0) (hv₁ : latPt r v₁ = HigherDimLFPP.e₁ d)
    (hh₀ : ∀ w ∈ obox (latPt r v₀) (((D : ℝ) + 4) * r), G w ≤ h₀)
    (hh₁ : ∀ w ∈ obox (latPt r v₁) (((D : ℝ) + 4) * r), G w ≤ h₁) :
    lfppDistOn ξ (fun z => F z + G z) (obox (0 : Space d) 2) 0 (HigherDimLFPP.e₁ d) ≤
      (2 * ((6 * D + 15 : ℕ) : ℝ) ^ d * b / r * Real.exp (2 * ξ * O)) *
        lfppDistOn ξ H (obox (0 : Space d) (3 / 2)) 0 (HigherDimLFPP.e₁ d) +
      fineBoxEdgeMass ξ F r v₀ (fineRepairRadius hd Good hf v₀) * Real.exp (ξ * h₀) +
      fineBoxEdgeMass ξ F r v₁ (fineRepairRadius hd Good hf v₁) * Real.exp (ξ * h₁) := by
  have hd0 : 0 < d := by omega
  have hD0 : (0:ℝ) ≤ D := Nat.cast_nonneg D
  -- the repair cubes lie in `B₂`
  have hcube : ∀ v : Zd d, (latPt r v = 0 ∨ latPt r v = HigherDimLFPP.e₁ d) →
      obox (latPt r v) (((D : ℝ) + 4) * r) ⊆ obox (0 : Space d) 2 := by
    intro v hv w hw i
    have hwi := hw i
    have hvi : |latPt r v i| ≤ 1 := by
      rcases hv with hv | hv
      · rw [hv]; simp
      · rw [hv]; simp only [HigherDimLFPP.e₁]; split_ifs <;> norm_num
    simp only [PiLp.zero_apply, sub_zero]
    have h1 := abs_sub_abs_le_abs_sub (w i) (latPt r v i)
    have h2 : ((D : ℝ) + 4) * r < 1 := by nlinarith
    linarith
  obtain ⟨w₀, hw₀, hT₀, hrep₀⟩ := full_endpoint_repair_of_smallClusters hd hξ hr hF hG hf hs v₀
    (hcube v₀ (Or.inl hv₀)) hh₀
  obtain ⟨w₁, hw₁, hT₁, hrep₁⟩ := full_endpoint_repair_of_smallClusters hd hξ hr hF hG hf hs v₁
    (hcube v₁ (Or.inr hv₁)) hh₁
  have hTle₀ := fineRepairRadius_le_of_smallClusters hd hf hs v₀
  have hTle₁ := fineRepairRadius_le_of_smallClusters hd hf hs v₁
  have hnear : ∀ (v w : Zd d) (T : ℕ), WithinInf (T : ℤ) w v → T ≤ D + 1 →
      ∀ k, |latPt r w k - latPt r v k| < ((D : ℝ) + 2) * r := by
    intro v w T hT hTD k
    have hk := hT k
    rw [HigherDimLFPP.DGZ.latPt_apply, HigherDimLFPP.DGZ.latPt_apply, ← mul_sub, abs_mul,
      abs_of_pos hr]
    have hk' : |((w k : ℝ) - (v k : ℝ))| ≤ (T : ℝ) := by exact_mod_cast hk
    have hTD' : (T : ℝ) ≤ D + 1 := by exact_mod_cast hTD
    nlinarith
  have hnear₀ : ∀ k, |latPt r w₀ k - (0 : Space d) k| < ((D : ℝ) + 2) * r := by
    intro k; have := hnear v₀ w₀ _ hT₀ hTle₀ k; rwa [hv₀] at this
  have hnear₁ : ∀ k, |latPt r w₁ k - (HigherDimLFPP.e₁ d) k| < ((D : ℝ) + 2) * r := by
    intro k; have := hnear v₁ w₁ _ hT₁ hTle₁ k; rwa [hv₁] at this
  set factor : ℝ := 2 * ((6 * D + 15 : ℕ) : ℝ) ^ d * b / r * Real.exp (2 * ξ * O) with hfac
  have hfac0 : 0 ≤ factor := by rw [hfac]; positivity
  set R0 : ℝ := lfppDistOn ξ (fun z => F z + G z) (obox (0 : Space d) 2) 0 (latPt r w₀)
  set R1 : ℝ := lfppDistOn ξ (fun z => F z + G z) (obox (0 : Space d) 2) (latPt r w₁)
    (HigherDimLFPP.e₁ d)
  have hpath : ∀ γ : ℝ → Space d, IsPcwC1Path γ 0 (HigherDimLFPP.e₁ d) →
      MapsTo γ (Icc 0 1) (obox (0 : Space d) (3 / 2)) →
      lfppDistOn ξ (fun z => F z + G z) (obox (0 : Space d) 2) 0 (HigherDimLFPP.e₁ d) - R0 - R1
        ≤ factor * lfppLength ξ H γ := by
    intro γ hγ hmaps
    have hsep : r ≤ ‖HigherDimLFPP.e₁ d - 0‖ := by rw [sub_zero, norm_e1 hd0]; exact hr1
    have h := replacement_cost_le hd hξ hr hb hF hG hH hs hmesh hgood hosc hγ hmaps hsep
      hw₀ hw₁ hnear₀ hnear₁
    linarith
  have hjoin : PcwJoined (obox (0 : Space d) (3 / 2)) 0 (HigherDimLFPP.e₁ d) :=
    PcwJoined.of_convex (convex_obox _ _) (mem_obox_self _ (by norm_num))
      (e1_mem_obox_three_halves d)
  have hinf := le_mul_lfppDistOn_of_forall hjoin hfac0 hpath
  have hR0 : R0 ≤ fineBoxEdgeMass ξ F r v₀ (fineRepairRadius hd Good hf v₀) *
      Real.exp (ξ * h₀) := by
    have := hrep₀; rwa [hv₀] at this
  have hR1 : R1 ≤ fineBoxEdgeMass ξ F r v₁ (fineRepairRadius hd Good hf v₁) *
      Real.exp (ξ * h₁) := by
    have := hrep₁
    rw [hv₁, lfppDistOn_comm] at this
    exact this
  linarith

end PositiveQMetric

#print axioms PositiveQMetric.upper_pathwise_bound
