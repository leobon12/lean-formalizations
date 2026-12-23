import NonposCharge.Proofs.S15Pin
import NonposCharge.Proofs.S15Lev
import NonposCharge.Proofs.S15Epi

/-!
# Lemma 15.17 (`lem:lev3`): convergence of distances of sets

A closed ball and a closed cube (in every position) of positive radius are sets `{N(· - z) ≤ r}` for a norm `N` (`IsBallOrCube.exists_seminorm`). The levels which occur are almost surely good (`fixed_level_good`), so `setDist_tendsto_of_epigraph`
applies along every sequence along which the metrics converge; `tendstoInProb_of_seq` and `pinned_convergence` give the claim.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

theorem maxNorm_eq_zero {M : Seminorm ℝ (Space d)} (hM : ∀ (x : Space d) (r : ℝ), 0 ≤ r → (M x ≤ r ↔ ∀ i, |x i| ≤ r)) (x : Space d) (hx : M x = 0) : x = 0 := by
  ext i
  exact abs_nonpos_iff.1 ((hM x 0 le_rfl).1 hx.le i)

/-- Balls and cubes are the closed balls of norms. -/
theorem IsBallOrCube.exists_seminorm {A : Set (Space d)} (hA : IsBallOrCube A) :
    ∃ (N : Seminorm ℝ (Space d)) (z : Space d) (r : ℝ), (∀ x, N x = 0 → x = 0) ∧ 0 < r ∧ A = {x | N (x - z) ≤ r} := by
  obtain ⟨z, r, hr, rfl | ⟨O, rfl⟩⟩ := hA
  · exact ⟨normSeminorm ℝ (Space d), z, r, fun x hx => norm_eq_zero.1 hx, hr, ext fun x => mem_closedBall_iff_norm⟩
  · obtain ⟨M, hM⟩ := exists_maxNorm (d := d)
    refine ⟨M.comp O.symm.toLinearEquiv.toLinearMap, z, r, fun x hx => ?_, hr, ext fun x => ?_⟩
    · exact (map_eq_zero_iff O.symm O.symm.injective).1 (maxNorm_eq_zero hM _ hx)
    · have h : M (O.symm (x - z)) ≤ r ↔ O.symm (x - z) ∈ cbox (0 : Space d) r := by
        rw [hM _ r hr.le]; exact forall_congr' fun i => by simp
      refine Iff.trans ?_ h.symm
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa using hy
      · exact fun hy => ⟨_, hy, by simp⟩

variable [NeZero d] {K : NoiseKernel d}

theorem measurable_setDist_approxP {ξ : ℝ} (hξ : 0 < ξ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (pin : Pinning d) (ε : ℝ) (A B : Set (Space d)) :
    Measurable fun ω => setDist (S.approxP pin ξ ε ω) A B := by
  have h : ∀ ω, setDist (S.approxP pin ξ ε ω) A B = ENNReal.ofReal (S.a ξ (cutT ε))⁻¹ * setDist (S.distE pin ξ ε ω) A B := fun ω =>
    setDist_mul _ (ENNReal.ofReal_pos.2 (inv_a_pos hξ S _)).ne' ENNReal.ofReal_ne_top _ A B
  simp only [h]
  exact (S.measurable_setDist_distE pin ξ ε A B).const_mul _

/-- **Lemma 15.17** (`lem:lev3`), convergence of distances of sets. -/
theorem crossing_convergence (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {D : Distribution d → LSCMetric (Space d)} (hD : IsContactLimit K ξ D)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (pin : Pinning d) :
    (∀ a b : ℝ, 0 < a → a < b → TendstoInProb P (fun (ε : ℝ) ω => crossT (S.approxP pin ξ ε ω) a b) (𝓝[>] 0) (fun ω => crossT (D (S.hp pin ω)) a b)) ∧
    ∀ A B : Set (Space d), IsBallOrCube A → IsBallOrCube B → Disjoint A B →
      TendstoInProb P (fun (ε : ℝ) ω => setDist (S.approxP pin ξ ε ω) A B) (𝓝[>] 0) (fun ω => setDist (D (S.hp pin ω)) A B) := by
  have := S.isProbabilityMeasure
  have : MetrizableSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).2.1
  have : CompactSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).1
  have hpin := pinned_convergence hd hξ hD.1 S pin
  constructor
  · intro a b ha hab
    obtain ⟨M, hM⟩ := exists_maxNorm (d := d)
    refine tendstoInProb_of_seq hpin (fun ε => measurable_setDist_approxP hξ S pin ε _ _) ?_
    filter_upwards [fixed_level_good hd hξ hD S pin M (maxNorm_eq_zero hM) 0 ha, fixed_level_good hd hξ hD S pin M (maxNorm_eq_zero hM) 0 (ha.trans hab)]
      with ω h1 h2 u _ hlim
    exact (setDist_tendsto_of_epigraph hd hlim).2.2 ξ (fun n => (S.a ξ (cutT (u n)))⁻¹) (fun n => S.hcut pin (u n) ω) (fun n => inv_a_pos hξ S _)
      (fun _ _ => rfl) M hM a b ha hab h1.1 h2.2
  · intro A B hA hB hAB
    obtain ⟨N, z, r, hN, hr, rfl⟩ := IsBallOrCube.exists_seminorm hA
    obtain ⟨N', z', r', hN', hr', rfl⟩ := IsBallOrCube.exists_seminorm hB
    refine tendstoInProb_of_seq hpin (fun ε => measurable_setDist_approxP hξ S pin ε _ _) ?_
    filter_upwards [fixed_level_good hd hξ hD S pin N hN z hr, fixed_level_good hd hξ hD S pin N' hN' z' hr'] with ω h1 h2 u _ hlim
    exact (setDist_tendsto_of_epigraph hd hlim).2.1 N N' z z' r r' hN hN' hr hr' hAB h1.1 h2.1

end NonposCharge.Proofs
