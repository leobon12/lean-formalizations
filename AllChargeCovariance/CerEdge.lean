import AllChargeCovariance.CerMesh
import AllChargeCovariance.StatementCheckMetric
import NonposCharge.Proofs.S11FinA
import NonposCharge.Proofs.S14StrLoc
import NonposCharge.Proofs.S16ShaPiece

/-!
# The certificate for `q > 0`, parts 1 and 2: the edges are finite (`q > 0`) and local

`edgeFinite`: the last clause of Theorem 1.2 of `PositiveQMetric` (two fixed points in a connected open set have finite internal distance) for its metric, and uniqueness.
`edgeLocal`: the argument of `NonposCharge.Proofs.exists_local_fam`, for an internal distance in an open set in place of a polycube.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric PositiveQMetric.S01 HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open NonposCharge NonposCharge.Proofs
open scoped NNReal ENNReal Pointwise

namespace AllChargeCovariance.Cer

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {X : Distribution d → LSCMetric (Space d)}

omit [NeZero d] in
/-- Finiteness of an internal distance is not changed by a continuous weight. -/
theorem intDist_weylMet_ne_top {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {w : Space d → ℝ} (hw : Continuous w) (hpos : ∀ x, 0 < w x) {U : Set (Space d)}
    {x y : Space d} (h : NonposCharge.intDist D U x y < ∞) : NonposCharge.intDist (weylMet D w) U x y < ∞ := by
  obtain ⟨l, P, hl, hPU, h0, h1, hlc, hlip⟩ := exists_unit_path h
  have hP : D.IsCurve P 0 l := ⟨hl, (lip_iff.2 hlip).continuousOn⟩
  have hlen : D.len P 0 l ≤ ENNReal.ofReal l := by simpa using len_le_of_lip (lip_iff.2 hlip)
  obtain ⟨g1, g2⟩ := (weylMet_curve_iff hD hw hpos P 0 l).2 ⟨hP, (hlen.trans_lt ENNReal.ofReal_lt_top).ne⟩
  rw [← h0, ← h1]
  exact (Proofs.intDist_le_len g1 hPU).trans_lt (lt_top_iff_ne_top.2 g2)

/-- **Part 1.** -/
theorem edgeFinite (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : 0 < charge K ξ) (hX : IsStrongMetric ξ (charge K ξ) X) : EdgeFinite K X := by
  let p : Assembly.Parameters := ⟨d, hd, ⟨ξ, hξ⟩, s07Mollifier d⟩
  have hQ : setCharge K ξ = Assembly.Q p := ST.setCharge_eq_Q p K hq
  have hU : 0 < STMTREC.upperExponent p := by
    have h : STMTREC.upperExponent p = ((Assembly.Q p : ℝ) : EReal) := StatementProvider.upperExponentBody_eq p
    rw [h, ← hQ]; exact_mod_cast hq
  obtain ⟨q, hqe, -, -, D₀, hD₀, -, -, -, -, -, hfin⟩ := STMTREC.theorem12 p hU
  have hqQ : q.1 = Assembly.Q p := EReal.coe_injective (hqe.symm.trans (StatementProvider.upperExponentBody_eq p))
  have hS : Assembly.Strong p D₀ := ⟨hQ ▸ hq, hD₀.1, by unfold Assembly.ExactCovariance; rw [← hqQ]; exact hD₀.2⟩
  have hD : IsStrongMetric ξ (setCharge K ξ) D₀ := by
    refine (ST.isStrongMetric_iff_of_pos hd K hξ hq D₀).2 ?_
    have h := (S01.strong_iff_isStrongAssignment p D₀).1 hS
    rwa [← hQ] at h
  obtain ⟨c, hc, hcX⟩ := ST.isStrongMetric_unique hd K hξ hD hX
  intro u hu Ω _ P S
  have := S.isProbabilityMeasure
  have h0 : (0 : Space d) ∈ obox (0 : Space d) (rOne d) := HigherDimLFPP.DGZ.mem_obox_self _ (zero_lt_one.trans_le (Sha.one_le_rOne d))
  have hη := isLGFPlusCont_Hfine hd S
  obtain ⟨h', f, hn, -, he⟩ := hη.exists_normalized hd
  have hn' : IsLGFPlusCont h' P := ⟨hn.1.measurable, fun _ => 0, measurable_const, by simpa using hn.1⟩
  filter_upwards [(hfin P h' hn).2 ⟨obox 0 (rOne d), HigherDimLFPP.DGZ.isOpen_obox _ _⟩ ((HigherDimLFPP.DGZ.convex_obox _ _).isConnected ⟨0, h0⟩) 0 u h0 hu,
    hD.strong.weyl P h' hn', axioms_locallyRegular hd hξ hD.strong P h' hn', hcX P _ hη] with ω e1 e2 e3 e4
  have g1 : NonposCharge.intDist (D₀ (S.Hfine ω)).toExtMetric (obox 0 (rOne d)) 0 u < ∞ := by
    have e : (D₀ (S.Hfine ω)).toExtMetric = weylMet (D₀ (h' ω)).toExtMetric fun x => Real.exp (ξ * f ω x) := by
      refine ExtMetric.ext fun ⟨x, y⟩ => ?_
      rw [e3.weylMet_apply (by fun_prop) fun _ => Real.exp_pos _, he ω]
      exact e2 (f ω) x y
    rw [e]
    exact intDist_weylMet_ne_top e3 (by fun_prop) (fun _ => Real.exp_pos _) e1
  have e : S.barMet X ω = affMet ⟨c, hc⟩ 1 0 (D₀ (S.Hfine ω)).toExtMetric := by
    refine ExtMetric.ext fun ⟨x, y⟩ => ?_
    rw [affMet_apply]
    change X (S.Hfine ω) (x, y) = ENNReal.ofReal c * D₀ (S.Hfine ω) (0 + (1 : ℝ) • x, 0 + (1 : ℝ) • y)
    rw [e4, one_smul, one_smul, zero_add, zero_add]
  have e' : ∀ x : Space d, affE 1 0 x = x := fun x => by rw [affE_apply]; change 0 + (1 : ℝ) • x = x; simp
  rw [e, affMet_intDist, show (affE 1 0 '' obox (0 : Space d) (rOne d)) = obox 0 (rOne d) by simp only [e', image_id'], e', e']
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top g1

omit [NeZero d] in
/-- `x ↦ z + r x` maps `obox 0 ρ` to `obox z (ρ r)`. -/
theorem affE_image_obox (r : PosReal) (z : Space d) (ρ : ℝ) : affE r z '' obox 0 ρ = obox z (ρ * r) := by
  ext y
  rw [Equiv.image_eq_preimage_symm]
  have hr : (0 : ℝ) < r := r.2
  refine forall_congr' fun i => ?_
  have e : ((affE r z).symm y) i = (r : ℝ)⁻¹ * (y i - z i) := rfl
  rw [e, PiLp.zero_apply, sub_zero, abs_mul, abs_inv, abs_of_pos hr, inv_mul_lt_iff₀ hr, mul_comm]

/-- An internal distance of `Z_η`, `η = H_{0,∞} - H_s`, in an open set is a.s. equal to a function of the noise near this set. -/
theorem exists_local_intDist (hd : 3 ≤ d) {q : ℝ} {Z : Distribution d → LSCMetric (Space d)} (hZ : IsStrongExpMetric ξ q Z) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (S : Setup K P) {R : ℝ} (hR : IsKernelRadius K R) (Uo : Opens (Space d)) (s : ℝ≥0) (x y : Uo) : ∃ Y : Ω → ℝ≥0∞,
      Measurable[noiseBlockSigma P S.W (noiseBox Uo (R * (2 : ℝ) ^ (-(s : ℝ))) 0 ((2 : ℝ) ^ (-(s : ℝ))))] Y ∧
        ∀ᵐ ω ∂P, NonposCharge.intDist (Z (fineBelow (S.Hfine ω) (S.sharp s ω))).toExtMetric Uo x y = Y ω := by
  have := S.isProbabilityMeasure
  set A : Set (ℝ × Space d) := noiseBox Uo (R * (2 : ℝ) ^ (-(s : ℝ))) 0 ((2 : ℝ) ^ (-(s : ℝ))) with hAdef
  have hA : MeasurableSet A := measurableSet_Ioc.prod Uo.2.add_right.measurableSet
  let α : Ω → Noise d := fun ω f => S.W (cutN hA f) ω
  let β : Ω → Noise d := fun ω f => S.W (cutN hA.compl f) ω
  have hα : Measurable α := measurable_pi_iff.2 fun f => S.whiteNoise.measurable _
  have hβ : Measurable β := measurable_pi_iff.2 fun f => S.whiteNoise.measurable _
  let T : Ω × Ω → Noise d × Noise d := fun p => (β p.1, α p.2)
  have hT : Measurable T := (hβ.comp measurable_fst).prodMk (hα.comp measurable_snd)
  let W' : WhiteNoiseIndex d → Noise d × Noise d → ℝ := fun f p => p.1 f + p.2 f
  have hW'm : ∀ f, Measurable (W' f) := fun f =>
    ((measurable_pi_apply f).comp measurable_fst).add ((measurable_pi_apply f).comp measurable_snd)
  have hW' : IsWhiteNoise ((P.prod P).map T) W' := by
    refine isWhiteNoise_map hW'm hT ?_
    have h := isWhiteNoise_glue S.whiteNoise S.whiteNoise hA.compl
    simpa only [compl_compl] using h
  obtain ⟨S', hS'⟩ := Setup.exists_setup hW' K
  let η' : Noise d × Noise d → Distribution d := fun p => fineBelow (S'.Hfine p) (S'.sharp s p)
  have hη'm : Measurable η' := measurable_fineBelow S' s
  have h2 : IsLGFPlusCont (fun p => η' (T p)) (P.prod P) := isLGFPlusCont_comp hd S hT (isLGFPlusCont_fineBelow hd S' s)
  have hsnd : (P.prod P).map Prod.snd = P := Measure.map_snd_prod.trans (by simp)
  have h1 : IsLGFPlusCont (fun p : Ω × Ω => fineBelow (S.Hfine p.2) (S.sharp s p.2)) (P.prod P) :=
    isLGFPlusCont_comp hd S measurable_snd (η := fun ω => fineBelow (S.Hfine ω) (S.sharp s ω))
      (by rw [hsnd]; exact isLGFPlusCont_fineBelow hd S s)
  have hres : ∀ᵐ p ∂(P.prod P), restrictTo Uo (fineBelow (S.Hfine p.2) (S.sharp s p.2)) = restrictTo Uo (η' (T p)) := by
    have hj : ∀ᵐ p ∂(P.prod P), ∀ j : ℕ × ℕ, restrictTo Uo (fineBelow (S.Hfine p.2) (S.sharp s p.2)) (distGen Uo j) =
        restrictTo Uo (η' (T p)) (distGen Uo j) := by
      refine ae_all_iff.2 fun j => ?_
      set φ : Test d := testIncl Uo (distGen Uo j) with hφ
      set f := fineVector K (scaleOf s) φ with hf
      have hsupp : ∀ᵐ p ∂(volume : Measure (ℝ × Space d)), p ∉ A → f p = 0 :=
        fineVector_supported hR (scaleOf s) φ fun x hx => by
          rw [hφ, testIncl_apply]
          exact image_eq_zero_of_notMem_tsupport fun h => hx ((distGen Uo j).tsupport_subset h)
      have q1 : ∀ᵐ p ∂(P.prod P), fineBelow (S.Hfine p.2) (S.sharp s p.2) φ = S.W f p.2 :=
        ae_of_ae_map measurable_snd.aemeasurable (by rw [hsnd]; exact fineBelow_ae_eq S s φ)
      have q2 : ∀ᵐ p ∂(P.prod P), η' (T p) φ = W' f (T p) :=
        ae_of_ae_map hT.aemeasurable (by have h := fineBelow_ae_eq S' s φ; rw [hS'] at h; exact h)
      have q3 : ∀ᵐ p ∂(P.prod P), S.W 0 p.1 = 0 :=
        ae_of_ae_map measurable_fst.aemeasurable (by
          rw [show (P.prod P).map Prod.fst = P from Measure.map_fst_prod.trans (by simp)]
          exact whiteNoise_zero S.whiteNoise)
      filter_upwards [q1, q2, q3] with p e1 e2 e3
      change fineBelow (S.Hfine p.2) (S.sharp s p.2) φ = η' (T p) φ
      rw [e1, e2]
      change _ = S.W (cutN hA.compl f) p.1 + S.W (cutN hA f) p.2
      rw [cutN_compl_eq_zero hA hsupp, cutN_eq_self hA hsupp, e3, zero_add]
    filter_upwards [hj] with p hp
    exact injective_distOn_pairings Uo (funext hp)
  obtain ⟨F, hF, hF'⟩ := hZ.locality _ _ h2 Uo
  have key : ∀ᵐ p ∂(P.prod P), NonposCharge.intDist (Z (fineBelow (S.Hfine p.2) (S.sharp s p.2))).toExtMetric Uo x y = F (restrictTo Uo (η' (T p))) (x, y) := by
    filter_upwards [internal_eq_of_restrict_eq hd K hZ h1 h2 Uo hres, hF'] with p e1 e2
    exact (e1 (x, y)).trans (e2 (x, y))
  obtain ⟨ω', hω'⟩ := (Measure.ae_ae_of_ae_prod key).exists
  refine ⟨fun ω => F (restrictTo Uo (η' (β ω', α ω))) (x, y), ?_, hω'⟩
  have hαN : Measurable[noiseBlockSigma P S.W A] α := (@measurable_pi_iff Ω _ _ (noiseBlockSigma P S.W A) _ α).2 fun f =>
    measurable_noiseBlockSigma (S.whiteNoise.measurable _) (cutN_supported hA f) (ae_eq_refl _)
  have hg : Measurable fun p : Noise d × Noise d => F (restrictTo Uo (η' p)) (x, y) :=
    (measurable_pi_apply (x, y)).comp (hF.comp ((measurable_restrictTo Uo).comp hη'm))
  exact (hg.comp measurable_prodMk_left).comp hαN

/-- **Part 2.** -/
theorem edgeLocal (hd : 3 ≤ d) (hξ : 0 < ξ) (hX : IsStrongExpMetric ξ (charge K ξ) X) : EdgeLocal K ξ X := by
  intro R hR u hu Ω _ P S k z
  have hr1 : (0 : ℝ) < rOne d := zero_lt_one.trans_le (Sha.one_le_rOne d)
  set r : PosReal := twoPow (-(k : ℝ)) with hr
  have h0 : (0 : Space d) ∈ obox (0 : Space d) (rOne d) := HigherDimLFPP.DGZ.mem_obox_self _ hr1
  have himg := affE_image_obox r z (rOne d)
  let Uo : Opens (Space d) := ⟨obox z (rOne d * r), HigherDimLFPP.DGZ.isOpen_obox _ _⟩
  have m0 : affE r z 0 ∈ Uo := by change _ ∈ obox z (rOne d * r); rw [← himg]; exact mem_image_of_mem _ h0
  have mu : affE r z u ∈ Uo := by change _ ∈ obox z (rOne d * r); rw [← himg]; exact mem_image_of_mem _ hu
  obtain ⟨Y, hY, hYe⟩ := exists_local_intDist hd hX S hR Uo (k : ℝ≥0) ⟨_, m0⟩ ⟨_, mu⟩
  refine ⟨fun ω => ENNReal.ofReal (twoPow (k : ℝ) * (kapX K ξ k)⁻¹ : PosReal) * Y ω, Measurable.const_mul hY _, ?_⟩
  filter_upwards [hYe, ae_weylMet_sharp hd hξ hX S (k : ℝ≥0)] with ω h1 h2
  rw [← h1, edgeCost, zoomMet, affMet_intDist, himg]
  congr 2

end AllChargeCovariance.Cer
