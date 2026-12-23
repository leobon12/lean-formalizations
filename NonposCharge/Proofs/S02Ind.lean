import NonposCharge.Defs.S02

/-!
# Lemma 2.19 (`lem:indep`): independence of the noise in disjoint sets
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped RealInnerProductSpace

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- Band vectors with disjoint scale intervals are orthogonal: `t ≤ s'`. -/
theorem inner_bandKer_eq_zero (K : NoiseKernel d) {s t s' t' : ℝ} (h : t ≤ s') (x y : Space d) :
    ⟪bandKer K s t x, bandKer K s' t' y⟫ = 0 := by
  have h2 : ∀ r : ℝ, (0 : ℝ) < (2 : ℝ) ^ r := fun r => Real.rpow_pos_of_pos (by norm_num) _
  have hle : (2 : ℝ) ^ (-s') ≤ (2 : ℝ) ^ (-t) := Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg h)
  rw [HigherDimLFPP.inner_bandVec K.2 (h2 _) (h2 _),
    Ioo_eq_empty (not_lt.2 ((min_le_right _ _).trans (hle.trans (le_max_left _ _)))), setIntegral_empty]

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

omit [NeZero d] in
/-- The first part of Lemma 2.19, for any family of pairwise disjoint sets. -/
theorem iIndep_noiseBlockSigma {ι : Type*} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (E : ι → Set (ℝ × Space d)) (hE : Pairwise fun i j => Disjoint (E i) (E j)) :
    iIndep (fun i => noiseBlockSigma P W (E i)) P :=
  iIndep_wnsComplete (independent_full_noise_restrictions hW E hE).iIndep

/-- **Lemma 2.19** (`lem:indep`). -/
theorem noise_independence (hd : 3 ≤ d) (S : Setup K P) (n : ℕ) :
    (∀ E : Fin n → Set (ℝ × Space d), (∀ i, MeasurableSet (E i)) → (Pairwise fun i j => Disjoint (E i) (E j)) →
      iIndep (fun i => noiseBlockSigma P S.W (E i)) P) ∧
    ∀ r : Fin (n + 1) → ℝ, StrictMono r →
      iIndepFun (fun (i : Fin n) ω
        (p : {p : ℝ × ℝ // r i.castSucc ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ r i.succ}) (x : Space d) =>
          S.H p.1.1 p.1.2 x ω) P := by
  refine ⟨fun E _ hE => iIndep_noiseBlockSigma S.whiteNoise E hE, fun r hr => ?_⟩
  have hlt : ∀ i j : Fin n, i < j → r i.succ ≤ r j.castSucc := fun i j hij =>
    hr.monotone (Fin.succ_le_castSucc_iff.2 hij)
  have key := S.whiteNoise.iIndepFun_of_ae_eq
    (S := fun i : Fin n => {p : ℝ × ℝ // r i.castSucc ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ r i.succ} × Space d)
    (fun _ q => bandKer K q.1.1.1 q.1.1.2 q.2)
    (fun i j hij q q' => by
      rcases lt_or_gt_of_ne hij with h | h
      · exact inner_bandKer_eq_zero K (q.1.2.2.2.trans ((hlt i j h).trans q'.1.2.1)) _ _
      · rw [real_inner_comm]
        exact inner_bandKer_eq_zero K (q'.1.2.2.2.trans ((hlt j i h).trans q.1.2.1)) _ _)
    (X := fun _ q => S.H q.1.1.1 q.1.1.2 q.2)
    (fun _ q => (S.band _ _ q.1.2.2.1).ae_eq q.2)
  exact key.comp (fun _ f p x => f (p, x)) fun _ =>
    measurable_pi_iff.2 fun p => measurable_pi_iff.2 fun x => measurable_pi_apply (p, x)

end NonposCharge.Proofs
