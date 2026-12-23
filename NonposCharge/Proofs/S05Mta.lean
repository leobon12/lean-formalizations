import NonposCharge.Proofs.S05MtaTR
import NonposCharge.Proofs.S05MtaTO
import NonposCharge.Proofs.S05MtaMes
import NonposCharge.Checks.S05

/-!
# Lemma 5.5 (`lem:Mtail`): the tail of the good depth
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal Pointwise

namespace NonposCharge.Proofs

open S05Mta

variable {d : ℕ} [NeZero d]

/-- **Lemma 5.5** (`lem:Mtail`). -/
theorem good_depth_tail (hd : 3 ≤ d) (R : ℝ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ K : NoiseKernel d, IsKernelRadius K R → ∀ ξ : ℝ, 0 < ξ → charge K ξ ≤ 0 →
      ∀ (G : Geometry d) (K₀ : ℝ) (P₀ : Polynomial ℝ), IsRoutePoly d P₀ → ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ C₀ : ℝ, C₁ ≤ C₀ →
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (m₀ : ℕ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P}
          (X : MeshPoints S ξ) (Θ : Set ℝ≥0) (B : ℝ≥0 → ℝ), IsUpperProfile S ξ Θ K₀ B →
          ∀ t ∈ Θ, ∀ m : ℕ, m₀ ≤ m → (m : ℝ≥0) ≤ t →
            P {ω | ¬ X.depth ⟨G, C₀, P₀, m₀, B⟩ t ω ≤ m} ≤
                ENNReal.ofReal (C * Real.exp (-c * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2))) ∧
            MeasurableSet[noiseBlockSigma P S.W (noiseBox G.dom C' ((2 : ℝ) ^ (-(t : ℝ))) 1) ⊔
              ⨆ (k : ℕ) (n : Zd d) (_ : vtx k n ∈ G.dom + Metric.closedBall 0 C'),
                MeasurableSpace.comap (X.unif k n) inferInstance]
              {ω | X.depth ⟨G, C₀, P₀, m₀, B⟩ t ω ≤ m} := by
  refine ⟨cReg d R, cReg_pos hd R, fun K hR ξ hξ hq G K₀ P₀ _ => ?_⟩
  obtain ⟨C₁, hC₁, hRt⟩ := tail_R hd K hξ hq
  refine ⟨C₁, hC₁, fun C₀ hC₀ => ?_⟩
  obtain ⟨c₁, D₁, hc₁, hD₁, h₁⟩ := hRt C₀ hC₀ G P₀
  obtain ⟨c₂, D₂, hc₂, hD₂, h₂⟩ := tail_S hd K hξ G
  obtain ⟨c₃, D₃, hc₃, hD₃, h₃⟩ := tail_O K hξ G P₀
  have hc : 0 < min c₁ (min c₂ c₃) := lt_min hc₁ (lt_min hc₂ hc₃)
  obtain ⟨E, hE, hsum⟩ := sum_tail hc
  refine ⟨min c₁ (min c₂ c₃) / 2, (D₁ + (D₂ + D₃)) * E, half_pos hc, by positivity, fun m₀ {Ω _ P S} X Θ B hB t ht m hm hmt => ?_⟩
  set D : DepthParam d := ⟨G, C₀, P₀, m₀, B⟩ with hD
  have hiff : ∀ ω, X.depth D t ω ≤ m ↔ ∀ k : ℕ, m ≤ k → (k : ℝ≥0) ≤ t → X.GoodLevel D t k ω := fun ω => X.depth_le_iff D t ω hm hmt
  constructor
  · have hlev : ∀ k : ℕ, (k : ℝ≥0) ≤ t → P {ω | ¬ X.GoodLevel D t k ω} ≤ ENNReal.ofReal ((D₁ + (D₂ + D₃)) * tl (min c₁ (min c₂ c₃)) k) := fun k hk => by
      refine tl_add hD₁ (add_pos hD₂ hD₃) k ((measure_mono fun ω hω => ?_).trans (measure_union_le _ _)) (h₁ m₀ X hB t ht k hk)
        (tl_add hD₂ hD₃ k (measure_union_le _ _) (h₂ C₀ P₀ m₀ B S t k hk) (h₃ C₀ m₀ B S t k hk))
      rcases not_and_or.1 (show ¬ (_ ∧ _) from hω) with h | h
      · exact Or.inl h
      · exact Or.inr (not_and_or.1 h)
    have hsub : {ω | ¬ X.depth D t ω ≤ m} ⊆ ⋃ k ∈ Finset.Icc m ⌊t⌋₊, {ω | ¬ X.GoodLevel D t k ω} := fun ω hω => by
      rw [mem_ofPred_eq, hiff] at hω
      push Not at hω
      obtain ⟨k, hk, hkt, h⟩ := hω
      exact mem_iUnion₂.2 ⟨k, Finset.mem_Icc.2 ⟨hk, Nat.le_floor hkt⟩, h⟩
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun k hk =>
      hlev k ((Nat.le_floor_iff t.2).1 (Finset.mem_Icc.1 hk).2)).trans ?_))
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => (mul_pos (by positivity) (tl_pos _ _)).le, ← Finset.mul_sum, mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hsum m ⌊t⌋₊) (by positivity))
  · have e : {ω | X.depth D t ω ≤ m} = ⋂ k : ℕ, ⋂ _ : m ≤ k, ⋂ _ : (k : ℝ≥0) ≤ t, {ω | X.GoodLevel D t k ω} := by
      ext ω
      simp only [mem_iInter]
      exact hiff ω
    have hle : locSig X (regBox G (cReg d R) t) (regIdx G (cReg d R)) ≤ noiseBlockSigma P S.W (noiseBox G.dom (cReg d R) ((2 : ℝ) ^ (-(t : ℝ))) 1) ⊔
        ⨆ (k : ℕ) (n : Zd d) (_ : vtx k n ∈ G.dom + Metric.closedBall 0 (cReg d R)), MeasurableSpace.comap (X.unif k n) inferInstance :=
      sup_le_sup le_rfl (iSup₂_le fun p hp => le_iSup_of_le p.1 (le_iSup_of_le p.2 (le_iSup_of_le hp le_rfl)))
    refine hle _ ?_
    rw [e]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun hk => measurableSet_goodLevel hd hξ X hR D hk

end NonposCharge.Proofs
