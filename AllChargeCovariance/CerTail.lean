import AllChargeCovariance.CerDefs
import AllChargeCovariance.CerStruct
import NonposCharge.Proofs.S14Tai

/-!
# the inverse tail for every sign of the charge
The proof is that of Lemma 14.3 in `NonposCharge` with the label threshold `θ 2^{-(ξq)⁺ℓ}` in place of `θ`; the scale `ℓ` is of order `log v`, so the factor is absorbed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric PositiveQMetric.S01 HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.Perc
open NonposCharge
open NonposCharge.Proofs
open scoped NNReal ENNReal RealInnerProductSpace

namespace AllChargeCovariance.Cer

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- `(ξq)⁺` -/
def posQ (K : NoiseKernel d) (ξ : ℝ) : ℝ := max (ξ * charge K ξ) 0

/-- The labels, up to null sets, as events of the noise near the vertex (Lemma 14.2(c)). -/
theorem exists_labels (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {X : Distribution d → LSCMetric (Space d)}
    (hX : IsStrongExpMetric ξ (charge K ξ) X) {R : ℝ} (hR : IsKernelRadius K R) (S : Setup K P) (θ : ℝ) (ℓ : ℕ) :
    ∃ B : Zd d → Set Ω, (∀ z, MeasurableSet[noiseBlockSigma P S.W (vertexBox d R ℓ z)] (B z)) ∧
      ∀ᵐ ω ∂P, ∀ z, ω ∈ B z ↔ vertexDist S ξ X ℓ z ω < ENNReal.ofReal θ := by
  set s : ℝ := (2 : ℝ) ^ (-(ℓ : ℝ)) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos two_pos _
  have hsub : ∀ z : Zd d, (vertexPoly ℓ z : Set (Space d)) ⊆ obox (latPt s z) (3 * s) := fun z x hx i => by
    have h := hx i
    rw [← hs] at h
    linarith
  choose G hG hGe using fun z : Zd d => (axioms_structure hd K hξ hX S).2.2 R hR (obox (latPt s z) (3 * s))
    (HigherDimLFPP.DGZ.isOpen_obox _ _) ((NonposCharge.isCompact_cbox _ _).isBounded.subset (HigherDimLFPP.DGZ.obox_subset_cbox _ _)) ℓ (vertexPoly ℓ z) (hsub z)
  refine ⟨fun z => {ω | ⨅ p ∈ {p : (vertexPoly ℓ z).1 × (vertexPoly ℓ z).1 | (p.1 : Space d) ∈ lsph (latPt s z) s ∧
    (p.2 : Space d) ∈ lsph (latPt s z) (2 * s)}, G z ω p < ENNReal.ofReal θ}, fun z => ?_, ?_⟩
  · exact ((measurable_iInf_LSCOn (vertexPoly ℓ z) (isClosed_lsph' _ _) (isClosed_lsph' _ _)).comp (hG z)) measurableSet_Iio
  · filter_upwards [ae_all_iff.2 hGe, ae_isLocallyRegular_barMet hd hξ hX S] with ω h1 h2 z
    have hc : Continuous fun x => S.H 0 ℓ x ω := S.continuous_H (Nat.cast_nonneg ℓ) ω
    have h3 : IsLocallyRegular (weylMet (S.barMet X ω) fun x => Real.exp (-ξ * S.H 0 ℓ x ω)) :=
      weylMet_isLocallyRegular h2 (by fun_prop) fun _ => Real.exp_pos _
    have h4 : (⨅ p ∈ {p : (vertexPoly ℓ z).1 × (vertexPoly ℓ z).1 | (p.1 : Space d) ∈ lsph (latPt s z) s ∧
        (p.2 : Space d) ∈ lsph (latPt s z) (2 * s)}, G z ω p) = vertexDist S ξ X ℓ z ω := by
      rw [← h1 z]
      simp only [h3.fam_apply]
      apply le_antisymm
      · refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_
        have hxF : x ∈ (vertexPoly ℓ z).1 := cbox_mono _ (by linarith) hx.1
        have hyF : y ∈ (vertexPoly ℓ z).1 := hy.1
        exact iInf₂_le (α := ℝ≥0∞) ((⟨x, hxF⟩, ⟨y, hyF⟩) : (vertexPoly ℓ z).1 × (vertexPoly ℓ z).1) ⟨hx, hy⟩
      · exact le_iInf₂ fun p hp => (iInf₂_le _ hp.1).trans (iInf₂_le _ hp.2)
    exact iff_of_eq (congrArg (· < ENNReal.ofReal θ) h4)

/-- Lemma 14.2(b): the probability of a bad label is small if `θ` is small, uniformly in the setup, the scale and the vertex. -/
theorem exists_theta (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) {X : Distribution d → LSCMetric (Space d)}
    (hX : IsStrongExpMetric ξ (charge K ξ) X) {p : ℝ} (hp : 0 < p) : ∃ θ : ℝ, 0 < θ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ℓ : ℕ) (z : Zd d),
        P {ω | vertexDist S ξ X ℓ z ω < ENNReal.ofReal (θ * (2 : ℝ) ^ (-(posQ K ξ * ℓ)))} ≤ ENNReal.ofReal p := by
  obtain ⟨Ω₀, _, P₀, ⟨S₀⟩⟩ := Setup.exists_probabilitySpace (d := d) (by omega) K
  have := S₀.isProbabilityMeasure
  let Sp : Set (Space d × Space d) := lsph 0 1 ×ˢ lsph 0 2
  have hSp : IsCompact Sp := (isCompact_lsph' _ _).prod (isCompact_lsph' _ _)
  have hne : ∀ p ∈ Sp, p.1 ≠ p.2 := fun p hp h => hp.2.2 fun i => by
    have := hp.1.1 i
    rw [← h]; linarith
  let m : LSCMetric (Space d) → ℝ≥0∞ := fun D => ⨅ p ∈ Sp, D p
  have hm : Measurable m := measurable_iInf_compact hSp
  obtain ⟨θ, hθ, hlt⟩ := exists_level P₀ (hm.comp (hX.measurable.comp S₀.fine.measurable)) (fun ω => iInf_compact_pos _ hSp hne)
    (ENNReal.ofReal_pos.2 hp)
  refine ⟨θ, hθ, fun {Ω} _ {P} S ℓ z => ?_⟩
  obtain ⟨F, hF⟩ := exists_fineVersion_zoom S (latPt ((2 : ℝ) ^ (-(ℓ : ℝ))) z) ℓ
  have hlaw := fine_law_eq (S.whiteNoise.comp_linearIsometryEquiv _) S₀.whiteNoise hF S₀.fine
    ((hm.comp hX.measurable) (measurableSet_Iio (a := ENNReal.ofReal θ)))
  refine le_trans (measure_mono_ae ?_) (hlaw.le.trans hlt.le)
  filter_upwards [(axioms_structure hd K hξ hX S).2.1 (latPt ((2 : ℝ) ^ (-(ℓ : ℝ))) z) ℓ F hF] with ω h1 h2
  replace h2 : vertexDist S ξ X ℓ z ω < ENNReal.ofReal (θ * (2 : ℝ) ^ (-(posQ K ξ * ℓ))) := h2
  change m (X (F ω)) < _
  set s : ℝ := (2 : ℝ) ^ (-(ℓ : ℝ)) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos two_pos _
  simp only [vertexDist, intSetDist, iInf_lt_iff] at h2
  rw [← hs] at h2
  obtain ⟨x, hx, y, hy, hxy⟩ := h2
  replace hxy := (le_intDist _ _ _ _).trans_lt hxy
  have hsc : ∀ (w : Space d) (r : ℝ), w ∈ lsph (latPt s z) (r * s) → s⁻¹ • (w - latPt s z) ∈ lsph (0 : Space d) r := fun w r hw => by
    have key : ∀ i, |(s⁻¹ • (w - latPt s z)) i - (0 : Space d) i| = s⁻¹ * |w i - latPt s z i| := fun i => by
      rw [PiLp.zero_apply, sub_zero, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hs0)]
    refine ⟨fun i => ?_, fun h => hw.2 fun i => ?_⟩
    · rw [key, inv_mul_le_iff₀ hs0, mul_comm]; exact hw.1 i
    · have h3 := h i
      rw [key, inv_mul_lt_iff₀ hs0, mul_comm] at h3; exact h3
  have hback : ∀ w : Space d, latPt s z + s • (s⁻¹ • (w - latPt s z)) = w := fun w => by
    rw [smul_inv_smul₀ hs0.ne']; abel
  have hx' := hsc x 1 (by rwa [one_mul])
  have hy' := hsc y 2 hy
  refine (iInf₂_le (α := ℝ≥0∞) (s⁻¹ • (x - latPt s z), s⁻¹ • (y - latPt s z)) ⟨hx', hy'⟩).trans_lt ?_
  change (X (F ω)).toExtMetric (_, _) < _
  rw [← h1, zoomMet, affMet_apply]
  change ENNReal.ofReal _ * (weylMet (S.barMet X ω) _) (latPt s z + s • _, latPt s z + s • _) < _
  rw [hback, hback]
  have hc0 : 0 < ((twoPow (ℓ : ℝ) * (twoPow (chi K ξ * ℓ))⁻¹ : PosReal) : ℝ) := (twoPow (ℓ : ℝ) * (twoPow (chi K ξ * ℓ))⁻¹).2
  refine (ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hc0).ne' ENNReal.ofReal_ne_top hxy).trans_le ?_
  rw [← ENNReal.ofReal_mul hc0.le]
  refine ENNReal.ofReal_le_ofReal ?_
  change (2 : ℝ) ^ (ℓ : ℝ) * ((2 : ℝ) ^ (chi K ξ * ℓ))⁻¹ * (θ * _) ≤ θ
  rw [← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos, mul_left_comm, ← Real.rpow_add two_pos]
  refine mul_le_of_le_one_right hθ.le (Real.rpow_le_one_of_one_le_of_nonpos one_le_two ?_)
  rw [chi]
  have h5 := mul_le_mul_of_nonneg_right (le_max_left (ξ * charge K ξ) 0) (Nat.cast_nonneg (α := ℝ) ℓ)
  change ξ * charge K ξ * ℓ ≤ posQ K ξ * ℓ at h5
  linarith

/-- One good piece: outside an event of probability `C 2^{dℓ} e^{-c 2^ℓ}`, `D̄(x,y) ≥ θ e^{ξ m₀}` for all `x ∈ V`, `|x-y|_∞ ≥ ϱ`, if `H_ℓ ≥ m₀` on `C°_M(0)`. -/
theorem one_good_piece_axioms (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ)
    {X : Distribution d → LSCMetric (Space d)} (hX : IsStrongExpMetric ξ (charge K ξ) X) {V : Set (Space d)} {ϱ : ℝ} (hϱ : 0 < ϱ)
    {M : ℕ} (hM : 1 ≤ M) (hV : ∀ x ∈ V, cbox x ϱ ⊆ obox 0 (M : ℝ)) :
    ∃ (θ C c : ℝ) (ℓ₀ : ℕ), 0 < θ ∧ 0 < C ∧ 0 < c ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ℓ : ℕ), ℓ₀ ≤ ℓ →
        ∃ E : Set Ω, P E ≤ ENNReal.ofReal (C * Real.exp ((d : ℝ) * ℓ * Real.log 2 - c * (2 : ℝ) ^ ℓ)) ∧
          ∀ ω ∉ E, ∀ m₀ : ℝ, (∀ x ∈ obox (0 : Space d) (M : ℝ), m₀ ≤ S.H 0 ℓ x ω) → ∀ x ∈ V, ∀ y ∉ obox x ϱ,
            ENNReal.ofReal (θ * (2 : ℝ) ^ (-(posQ K ξ * ℓ)) * Real.exp (ξ * m₀)) ≤ S.barMet X ω (x, y) := by
  obtain ⟨R, hR⟩ : ∃ R, IsKernelRadius K R := by
    obtain ⟨ρ, -, hρ⟩ := K.2.exists_radius
    exact ⟨max ρ 1, le_max_right _ _, fun v hv => hρ v ((le_max_left _ _).trans hv.le)⟩
  obtain ⟨p, c, C, hp, hc, hC, hcl⟩ := Proofs.cluster_tail_of_dist_le hd (R₀ := 6 + 2 * R) (by linarith [hR.1]) le_rfl
  obtain ⟨θ, hθ, hprobθ⟩ := exists_theta hd K hξ hX hp
  obtain ⟨h, hh⟩ := exists_detection_scale one_pos hϱ
  refine ⟨θ, C * (2 * (M : ℝ) + 1) ^ d, c * rscale h, h, hθ, by positivity, mul_pos hc (rscale_pos h), fun {Ω} _ {P} S ℓ hℓ => ?_⟩
  have := S.isProbabilityMeasure
  have hs : rscale ℓ = (2 : ℝ) ^ (-(ℓ : ℝ)) := by
    rw [rscale, inv_pow, Real.rpow_neg zero_le_two, Real.rpow_natCast]
  obtain ⟨hs1, hs2⟩ := hh ℓ hℓ
  rw [hs] at hs1 hs2
  have hbox : obox (latPt ((2 : ℝ) ^ (-(ℓ : ℝ))) (0 : Zd d)) ((2 : ℝ) ^ (-(ℓ : ℝ)) * ((M * 2 ^ ℓ : ℕ) : ℝ)) = obox 0 (M : ℝ) := by
    rw [HigherDimLFPP.DGZ.latPt_zero, ← hs]
    congr 1
    push_cast
    rw [mul_left_comm, rscale_mul_two_pow, mul_one]
  obtain ⟨B, hBm, hBe⟩ := exists_labels hd hξ hX hR S (θ * (2 : ℝ) ^ (-(posQ K ξ * ℓ))) ℓ
  have hprob := hcl P B (fun z => wnsComplete_le _ P _ (hBm z)) (finiteRange_vertex S hBm)
    (fun z => (measure_mono_ae (hBe.mono fun ω hω h => (hω z).1 h)).trans (hprobθ S ℓ z))
    (fun _ => -((M * 2 ^ ℓ : ℕ) : ℤ)) (fun _ => ((M * 2 ^ ℓ : ℕ) : ℤ)) ((2 * (M * 2 ^ ℓ) + 1) ^ d)
    ((2 ^ (ℓ - h) : ℕ) : ℝ) (by rw [← boxF_eq_Icc, card_boxF]) (by exact_mod_cast Nat.one_le_two_pow)
  rw [← boxF_eq_Icc] at hprob
  have hae := hBe.and (ae_isLocallyRegular_barMet hd hξ hX S)
  refine ⟨{ω | ¬ ((∀ z, ω ∈ B z ↔ vertexDist S ξ X ℓ z ω < ENNReal.ofReal (θ * (2 : ℝ) ^ (-(posQ K ξ * ℓ)))) ∧ IsLocallyRegular (S.barMet X ω))} ∪
    largeBadKComponent 1 B (boxF 0 (M * 2 ^ ℓ)) ((2 ^ (ℓ - h) : ℕ) : ℝ), ?_, ?_⟩
  · refine (measure_union_le _ _).trans ?_
    rw [ae_iff.1 hae, zero_add]
    exact hprob.trans (ENNReal.ofReal_le_ofReal (cluster_bound hC M hℓ))
  · intro ω hω m₀ hm₀ x hx y hy
    simp only [mem_union, not_or, mem_ofPred_eq, not_not] at hω
    exact le_dist_of_no_chain hξ.le hω.1.2 (S.continuous_H (Nat.cast_nonneg ℓ) ω) hϱ hy (N := M * 2 ^ ℓ) (L := 2 ^ (ℓ - h))
      (Real.rpow_pos_of_pos two_pos _) (hbox ▸ hV x hx) (Nat.mul_pos hM (by positivity)) (fun z => ω ∈ B z)
      (fun z hz => not_lt.1 fun h => hz ((hω.1.1 z).2 h)) (hbox ▸ hm₀) hs1 hs2 fun hch => hω.2 (mem_largeBad_of_chain hch)

/-- The inverse tail for a bounded set `V` and `ϱ > 0`. -/
theorem axioms_escape_tail (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ)
    {X : Distribution d → LSCMetric (Space d)} (hX : IsStrongExpMetric ξ (charge K ξ) X) (V : Set (Space d)) (ϱ : ℝ)
    (hV : Bornology.IsBounded V) (hϱ : 0 < ϱ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (v : ℝ), 0 ≤ v →
      P {ω | ⨅ x ∈ V, ⨅ y ∈ (obox x ϱ)ᶜ, S.barMet X ω (x, y) < ENNReal.ofReal (Real.exp (-v))} ≤
        ENNReal.ofReal (C * Real.exp (-c * v ^ 2 / Real.log (v + 2))) := by
  obtain ⟨M, hM, hbox⟩ := exists_box hV ϱ
  obtain ⟨θ, CA, cA, ℓ₀, hθ, hCA, hcA, hgood⟩ := one_good_piece_axioms hd K hξ hX hϱ hM hbox
  obtain ⟨R, hR⟩ := ((NonposCharge.isCompact_cbox (0 : Space d) (M : ℝ)).isBounded.subset (HigherDimLFPP.DGZ.obox_subset_cbox _ _)).subset_closedBall 0
  have hR' : obox (0 : Space d) (M : ℝ) ⊆ Metric.closedBall 0 (max R 0) := hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨Kc, hKc, hinf⟩ := infimum_lower_tail K (le_max_right R 0)
  have hKc0 : 0 < Kc := by linarith
  have hpq : 0 ≤ posQ K ξ := le_max_right _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set A : ℝ := ξ ^ 2 / 2 * Real.log 2 + Real.log 2 + |Real.log θ| + ξ * (Kc + posQ K ξ * Real.log 2 / ξ) with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨c, C, v₀, hc, hC, hv₀, hdepth⟩ := exists_depth d ℓ₀ hξ hKc0 hCA hcA hA0
  refine ⟨c, C + Real.exp (c * v₀ ^ 2 / Real.log 2), hc, by positivity, fun {Ω} _ {P} S v hv => ?_⟩
  have := S.isProbabilityMeasure
  rcases le_total v₀ v with hv1 | hv1
  · obtain ⟨ℓ, hℓ, hloss, hsum, -⟩ := hdepth v hv1
    have hu : 0 ≤ v / (2 * ξ) := div_nonneg hv (by positivity)
    obtain ⟨E, hE, hEgood⟩ := hgood S ℓ hℓ
    have hi := hinf S (ℓ : ℝ≥0) _ hu
    rw [NNReal.coe_natCast] at hi
    refine (measure_mono (t := E ∪ {ω | ∃ x ∈ Metric.closedBall (0 : Space d) (max R 0), S.H 0 ℓ x ω < -Kc * ((ℓ : ℝ) + 1) - v / (2 * ξ)})
      fun ω hω => ?_).trans ((measure_union_le _ _).trans ((add_le_add hE hi).trans ?_))
    · by_contra hno
      simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hno
      have h1 := hEgood ω hno.1 _ fun x hx => hno.2 x (hR' hx)
      have h3 := loss_deep hξ hθ (Nat.cast_nonneg ℓ) (K := Kc + posQ K ξ * Real.log 2 / ξ) (v := v) (A := A) le_rfl hloss
      refine absurd (hω : _ < _) (not_lt.2 (le_iInf₂ fun x hx => le_iInf₂ fun y hy => le_trans (ENNReal.ofReal_le_ofReal ?_) (h1 x hx y hy)))
      have h4 : (1 : ℝ) ≤ (2 : ℝ) ^ (ξ ^ 2 * ℓ / 2) := Real.one_le_rpow one_le_two (by positivity)
      have h5 : (2 : ℝ) ^ (-(ℓ : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 (Nat.cast_nonneg ℓ))
      calc Real.exp (-v) ≤ Real.exp (-v) * (2 : ℝ) ^ (ξ ^ 2 * ℓ / 2) := le_mul_of_one_le_right (Real.exp_pos _).le h4
        _ ≤ _ := h3
        _ ≤ _ := by
          rw [mul_assoc, mul_assoc]
          refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (Real.exp_pos _).le h5).trans ?_) hθ.le
          rw [Real.rpow_def_of_pos two_pos, ← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have e1 : ξ * (-(Kc + posQ K ξ * Real.log 2 / ξ) * ((ℓ : ℝ) + 1) - v / (2 * ξ)) =
              ξ * (-Kc * ((ℓ : ℝ) + 1) - v / (2 * ξ)) - posQ K ξ * Real.log 2 * ((ℓ : ℝ) + 1) := by field_simp; ring
          rw [e1]
          have h6 : 0 ≤ posQ K ξ * Real.log 2 := mul_nonneg hpq hlog2.le
          linarith
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal (hsum.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le))
      linarith [Real.exp_pos (c * v₀ ^ 2 / Real.log 2)]
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : c * v ^ 2 / Real.log (v + 2) ≤ c * v₀ ^ 2 / Real.log 2 :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hv1 2) hc.le) hlog2
        (Real.log_le_log two_pos (by linarith))
    calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (c * v₀ ^ 2 / Real.log 2 + -c * v ^ 2 / Real.log (v + 2)) := Real.exp_le_exp.2 (by rw [neg_mul, neg_div]; linarith)
      _ = Real.exp (c * v₀ ^ 2 / Real.log 2) * Real.exp (-c * v ^ 2 / Real.log (v + 2)) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- **The inverse tail**, for every sign of the charge. -/
theorem inverseTail (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) {X : Distribution d → LSCMetric (Space d)}
    (hX : IsStrongExpMetric ξ (charge K ξ) X) : InverseTail K X :=
  fun V ϱ hV hϱ => axioms_escape_tail hd K hξ hX V ϱ hV hϱ

end AllChargeCovariance.Cer
