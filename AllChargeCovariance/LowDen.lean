import AllChargeCovariance.LowEvt
import NonposCharge.Proofs.S10SysH

/-!
# Most labels of one sequence of centres

`indep_blocks`: the noise in the label regions of the depths `J₁ + iL` is independent. `fixed_centers`: Lemma 9.10 with the events of `exists_event`, for each residue class modulo `L`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped NNReal ENNReal

namespace AllChargeCovariance.Low

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {X : Distribution d → LSCMetric (Space d)}

theorem indep_blocks {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {b₀ L J₁ N : ℕ} (hL : b₀ + 12 ≤ L) (z : Fin N → Space d)
    (hz : ∀ i i' : Fin N, i < i' → z i' ∈ cbox (z i) ((2 : ℝ) ^ (-(8 : ℝ)) * (2 : ℝ) ^ (-((J₁ + i * L : ℕ) : ℝ)))) :
    iIndep (fun o : Option (Fin N) => o.elim (noiseBlockSigma P S.W ((Ioi (0 : ℝ) ×ˢ univ) \ ⋃ i : Fin N, labelRegion b₀ (z i) (J₁ + i * L)))
      fun i => noiseBlockSigma P S.W (labelRegion b₀ (z i) (J₁ + i * L)) ⊔ noiseBlockSigma P S.W (labelRegion b₀ (z i) (J₁ + i * L))) P := by
  have h := iIndep_noiseBlockSigma S.whiteNoise (fun o : Option (Fin N) => o.elim ((Ioi (0 : ℝ) ×ˢ univ) \ ⋃ i : Fin N, labelRegion b₀ (z i) (J₁ + i * L))
    fun i => labelRegion b₀ (z i) (J₁ + i * L)) ?_
  · convert h using 2 with o
    cases o with
    | none => rfl
    | some i => simp only [Option.elim, sup_idem]
  · have hU : ∀ i : Fin N, Disjoint ((Ioi (0 : ℝ) ×ˢ (univ : Set (Space d))) \ ⋃ i : Fin N, labelRegion b₀ (z i) (J₁ + i * L)) (labelRegion b₀ (z i) (J₁ + i * L)) := fun i =>
      Set.disjoint_left.2 fun x hx hx' => hx.2 (mem_iUnion.2 ⟨i, hx'⟩)
    rintro (_ | i) (_ | i') hne
    · exact absurd rfl hne
    · exact hU i'
    · exact (hU i).symm
    · have hii : i ≠ i' := fun h => hne (by rw [h])
      rcases lt_or_gt_of_ne hii with h | h
      · exact Cor.disjoint_labelRegions hL hz h
      · exact (Cor.disjoint_labelRegions hL hz h).symm

/-- **One sequence of centres.** -/
theorem fixed_centers (hd : 3 ≤ d) (hξ : 0 < ξ) (T : Pul.PullTheory ξ (charge K ξ) X) {R₀ : ℝ} (hR₀ : 4096 * (d : ℝ) ≤ R₀) (hLT : Coa.LabelTail K ξ X R₀) {ϑ B : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hB : 0 ≤ B) :
    ∃ (Λ L : ℕ), 1 ≤ Λ ∧ 12 ≤ L ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {p : Space d} (hp : p ≠ 0), R₀ ≤ ‖p‖ →
      ∀ M : Ω → ExtMetric (Space d), Ske.IsChartMet X (charge K ξ) hp P S.Hfine M → ∀ (J₀ J : ℕ) (z : ℕ → Space d), (∀ j, z j ∈ cbox (0 : Space d) 3) →
      (∀ j j' : ℕ, j < j' → z j' ∈ cbox (z j) ((2 : ℝ) ^ (-(8 : ℝ)) * (2 : ℝ) ^ (-(j : ℝ)))) → L ≤ J → J ≤ J₀ →
        P {ω | ϑ * J < (Set.ncard {j : ℕ | J₀ ≤ j ∧ j ≤ J₀ + J ∧ ¬ Ske.LabelLower ξ (charge K ξ) (Cer.kapX K ξ) (S.levels ω) (M ω) Λ (z j) j} : ℝ)} ≤
          ENNReal.ofReal (L * (3 * (2 : ℝ) ^ (-(B * J)))) := by
  obtain ⟨R, hR⟩ := Proofs.exists_isKernelRadius K
  obtain ⟨b₀, hb₀⟩ := exists_isBaseShift K hR
  obtain ⟨c, C, hc, hC, hden⟩ := Proofs.label_density.{0} hd K
  obtain ⟨L, hL⟩ : ∃ L, L = b₀ + 12 := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by omega
  have hL0 : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  obtain ⟨T', hTdef⟩ : ∃ T' : ℝ, T' = ϑ / 4 := ⟨_, rfl⟩
  have hT0 : 0 < T' := by rw [hTdef]; linarith [hϑ.1]
  have hT1 : T' < 1 := by rw [hTdef]; linarith [hϑ.2]
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = 1 + C / T' + 2 * L * B / (c * T' ^ 2) := ⟨_, rfl⟩
  have e1 : 0 < C / T' := by positivity
  have e2 : 0 ≤ 2 * L * B / (c * T' ^ 2) := by positivity
  have hε1 : 1 ≤ ε := by linarith
  have hε0 : 0 < ε := by linarith
  obtain ⟨p₀, hpdef⟩ : ∃ p₀ : ℝ, p₀ = (2 : ℝ) ^ (-((1 + 2 * L * B) / T')) := ⟨_, rfl⟩
  have hp₀ : 0 < p₀ := by rw [hpdef]; exact Real.rpow_pos_of_pos two_pos _
  obtain ⟨Λ, hΛ, hev⟩ := exists_event hd hξ T hR₀ hLT hb₀ (L - b₀) hε0 hp₀
  refine ⟨Λ, L, hΛ, by omega, fun {Ω _ P} S {p} hp hpR M hM J₀ J z hz3 hz hJ hJ₀ => ?_⟩
  have := S.isProbabilityMeasure
  obtain ⟨N, hNdef⟩ : ∃ N, N = J / L + 1 := ⟨_, rfl⟩
  have hN1 : J < L * N := by rw [hNdef]; exact Nat.lt_mul_div_succ _ hL1
  have hN2 : L * N ≤ 2 * J := by rw [hNdef, mul_add, mul_one]; have := Nat.mul_div_le J L; omega
  let good : Ω → ℕ → Prop := fun ω j => Ske.LabelLower ξ (charge K ξ) (Cer.kapX K ξ) (S.levels ω) (M ω) Λ (z j) j
  have hres : ∀ r : ℕ, P {ω | 2 * T' * N ≤ (Set.ncard {k : Fin N | k ∈ (Finset.univ : Finset (Fin N)) ∧ ¬ good ω (J₀ + r + k * L)} : ℝ)} ≤ ENNReal.ofReal (3 * (2 : ℝ) ^ (-(B * J))) := by
    intro r
    have hz' : ∀ i i' : Fin N, i < i' → z (J₀ + r + i' * L) ∈ cbox (z (J₀ + r + i * L)) ((2 : ℝ) ^ (-(8 : ℝ)) * (2 : ℝ) ^ (-((J₀ + r + i * L : ℕ) : ℝ))) := fun i i' h =>
      hz _ _ (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (Fin.lt_def.1 h) hL1) _)
    choose Ev h1 h2 h3 using fun i : Fin N => hev S hp hpR M hM (z (J₀ + r + i * L)) (hz3 _) (J₀ + r + i * L) (by omega) (by omega)
    have hD := hden b₀ hb₀ L hL.ge (J₀ + r) N (by omega) (fun i => z (J₀ + r + i * L)) hz' S
      (fun i => noiseBlockSigma P S.W (labelRegion b₀ (z (J₀ + r + i * L)) (J₀ + r + i * L))) (fun i => wnsComplete_le _ _)
      (indep_blocks S hL.ge (fun i => z (J₀ + r + i * L)) hz') ε hε0
      (fun i => {ω | ¬ good ω (J₀ + r + i * L)}) (fun i => (Ev i)ᶜ) (fun i => by
        obtain ⟨B', hB', hBe⟩ := h1 i
        rw [sup_assoc]
        exact ⟨B'ᶜ, @MeasurableSet.compl _ _ (_) hB', hBe.compl⟩) (fun i => by
        filter_upwards [h3 i] with ω h4 h5 h6
        exact fun h7 => h5 (h4 h7 h6))
    have hCε : C ≤ ε * T' * (2 : ℝ) ^ (L - b₀) := by
      have h1 : C / T' ≤ ε := by linarith
      exact ((div_le_iff₀ hT0).1 h1).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two))
    refine ((hD.2 T' ⟨hT0, hT1⟩ hCε).2 Finset.univ p₀ hp₀.le fun i _ => h2 i).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hpdef]
    exact Cor.num_bound hc hT0 hB (one_le_pow₀ one_le_two) hε1 (by linarith) (by rw [mul_assoc]; omega)
  have hsub : {ω | ϑ * J < (Set.ncard {j : ℕ | J₀ ≤ j ∧ j ≤ J₀ + J ∧ ¬ good ω j} : ℝ)} ⊆ ⋃ r ∈ Finset.range L,
      {ω | 2 * T' * N ≤ (Set.ncard {k : Fin N | k ∈ (Finset.univ : Finset (Fin N)) ∧ ¬ good ω (J₀ + r + k * L)} : ℝ)} := by
    intro ω hω
    have h1 : (L : ℝ) * (2 * T' * N) ≤ ϑ * J := by
      have h2 : (L : ℝ) * N ≤ 2 * J := by exact_mod_cast hN2
      rw [hTdef]
      nlinarith [mul_le_mul_of_nonneg_left h2 hϑ.1.le]
    obtain ⟨r, hr, h2⟩ := Sys.exists_residue hL1 hN1 (fun j => ¬ good ω j) (h1.trans_lt hω)
    refine mem_iUnion₂.2 ⟨r, Finset.mem_range.2 hr, ?_⟩
    simpa only [mem_ofPred_eq, Finset.mem_univ, true_and] using h2
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun r _ => hres r).trans_eq ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end AllChargeCovariance.Low
