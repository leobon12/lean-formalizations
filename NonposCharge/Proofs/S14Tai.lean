import NonposCharge.Proofs.S14TaiLab
import NonposCharge.Proofs.S03InvGood
import NonposCharge.Proofs.S03InvInf
import NonposCharge.Proofs.S03InvNum

/-!
# Lemma 14.3 (`lem:axtail`): inverse tail from the axioms

The proof of Lemma 3.4 with the labels of `S14TaiLab`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.Perc
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- `∫_P w d len_D ≤ c len_D(P)` if `w ≤ c` on `P`. -/
theorem arcIntegral_le_of_le (D : ExtMetric (Space d)) {w : Space d → ℝ} {Q : ℝ → Space d} {a b c : ℝ} (hQ : D.IsCurve Q a b)
    (hL : D.len Q a b ≠ ∞) (h : ∀ t ∈ Icc a b, w (Q t) ≤ c) : arcIntegral D w Q hQ hL ≤ ENNReal.ofReal c * D.len Q a b := by
  have h1 : ∀ᵐ t ∂(curveArclengthMeasure (D.pt ∘ Q) hQ.1 hQ.2 hL), ENNReal.ofReal (w (Q t)) ≤ ENNReal.ofReal c := by
    unfold curveArclengthMeasure
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact ENNReal.ofReal_le_ofReal (h t (Ioc_subset_Icc_self ht))
  refine (lintegral_mono_ae h1).trans ?_
  rw [lintegral_const]
  exact le_of_eq (congrArg _ (curveArclengthMeasure_univ (D.pt ∘ Q) hQ.1 hQ.2 hL))

/-- The deterministic step for one outcome: if no chain of bad vertices is long, then `D(x,y) ≥ θ e^{ξ m₀}`. Here `G` is the field `H_ℓ`, `s = 2^{-ℓ}`, and a
vertex is good if the crossing of its shell has length at least `θ` for `e^{-ξG}·D`. -/
theorem le_dist_of_no_chain {ξ : ℝ} (hξ : 0 ≤ ξ) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {G : Space d → ℝ} (hGc : Continuous G)
    {x y : Space d} {ϱ : ℝ} (hϱ : 0 < ϱ) (hy : y ∉ obox x ϱ) {N L : ℕ} {s : ℝ} (hs0 : 0 < s)
    (hV : cbox x ϱ ⊆ obox (latPt s (0 : Zd d)) (s * N)) (hN : 1 ≤ N) (bad : Zd d → Prop) {θ m₀ : ℝ}
    (hgood : ∀ z, ¬ bad z → ENNReal.ofReal θ ≤ intSetDist (weylMet D fun x => Real.exp (-ξ * G x)) (cbox (latPt s z) (2 * s))
      (lsph (latPt s z) s) (lsph (latPt s z) (2 * s)))
    (hG : ∀ x ∈ obox (latPt s (0 : Zd d)) (s * N), m₀ ≤ G x)
    (hsmall₁ : ((L : ℝ) + 2) * s < ϱ / 3) (hsmall₂ : (2 * 1 + 1) * s < 2 * ϱ / 3)
    (hno : ¬ ∃ x ∈ boxF (0 : Zd d) N, ∃ γ : List (Zd d), γ.head? = some x ∧ γ.IsChain SAdj ∧
        (∀ y ∈ γ, bad y) ∧ ∃ y ∈ γ, ¬ WithinInf (L : ℤ) y x) :
    ENNReal.ofReal (θ * Real.exp (ξ * m₀)) ≤ D (x, y) := by
  rw [← hD.isLength x y, internalEDist]
  refine le_iInf fun γ => ?_
  set Q : ℝ → Space d := D.val ∘ γ.1.extend with hQd
  have hQ : D.IsCurve Q 0 1 := ⟨zero_le_one, γ.1.continuous_extend.continuousOn⟩
  change _ ≤ D.len Q 0 1
  by_cases hL : D.len Q 0 1 = ∞
  · rw [hL]; exact le_top
  have hQ0 : Q 0 = x := by simp [hQd]
  have hQ1 : Q 1 = y := by simp [hQd]
  have hQc : ContinuousOn Q (Icc 0 1) := isCurve_continuousOn hD hQ
  obtain ⟨τ, hτ, hτ0, hτs, hmap⟩ := exists_exit_cube hϱ hQc hQ0 (by rwa [hQ1])
  have hbox : MapsTo Q (Icc 0 τ) (obox (latPt s (0 : Zd d)) (s * N)) := hmap.mono_right hV
  obtain ⟨z, u, v, hz, hu, huv, hv, h1, h2, h3⟩ := macroscopic_good_wide_shell (R := 1) hs0 le_rfl hϱ hτ0.le
    (hQc.mono (Icc_subset_Icc_right hτ.2)) hbox hN bad
    (by obtain ⟨-, i, hi⟩ := mem_lsph_iff.1 hτs
        exact ⟨i, by rw [hQ0]; exact hi.ge⟩) hsmall₁ hsmall₂ hno
  rw [one_mul] at h1
  rw [mul_one] at h2
  rw [one_mul, mul_one] at h3
  have hsub : Icc u v ⊆ Icc 0 1 := Icc_subset_Icc hu (hv.trans hτ.2)
  have hQ' : D.IsCurve Q u v := ⟨huv.le, hQ.2.mono hsub⟩
  have hle : D.len Q u v ≤ D.len Q 0 1 := curveLength_mono (D.pt ∘ Q) hu (hv.trans hτ.2)
  have hL' : D.len Q u v ≠ ∞ := ne_top_of_le_ne_top hL hle
  have hwc : Continuous fun x => Real.exp (-ξ * G x) := by fun_prop
  have hw0 : ∀ x, 0 < Real.exp (-ξ * G x) := fun _ => Real.exp_pos _
  have hW := ((weylMet_curve_iff hD hwc hw0 Q u v).2 ⟨hQ', hL'⟩).1
  have h4 : ENNReal.ofReal θ ≤ ENNReal.ofReal (Real.exp (-(ξ * m₀))) * D.len Q u v := by
    calc ENNReal.ofReal θ ≤ _ := hgood z hz
      _ ≤ intDist (weylMet D fun x => Real.exp (-ξ * G x)) (cbox (latPt s z) (2 * s)) (Q u) (Q v) := (iInf₂_le _ h1).trans (iInf₂_le _ h2)
      _ ≤ (weylMet D fun x => Real.exp (-ξ * G x)).len Q u v := intDist_le_len hW fun t ht => (h3 ht).1
      _ = _ := weylMet_len hD hwc hw0 Q u v hQ' hL'
      _ ≤ _ := arcIntegral_le_of_le D hQ' hL' fun t ht => Real.exp_le_exp.2 (by
        have := mul_le_mul_of_nonneg_left (hG _ (hbox ⟨hu.trans ht.1, ht.2.trans hv⟩)) hξ
        linarith)
  calc ENNReal.ofReal (θ * Real.exp (ξ * m₀)) = ENNReal.ofReal (Real.exp (ξ * m₀)) * ENNReal.ofReal θ := by
        rw [mul_comm, ENNReal.ofReal_mul (Real.exp_pos _).le]
    _ ≤ ENNReal.ofReal (Real.exp (ξ * m₀)) * (ENNReal.ofReal (Real.exp (-(ξ * m₀))) * D.len Q u v) := by gcongr
    _ = D.len Q u v := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ _ := hle

variable [NeZero d]

/-- One good piece: outside an event of probability `C 2^{dℓ} e^{-c 2^ℓ}`, `D̄(x,y) ≥ θ e^{ξ m₀}` for all `x ∈ V`, `|x-y|_∞ ≥ ϱ`, if `H_ℓ ≥ m₀` on `C°_M(0)`. -/
theorem one_good_piece_axioms (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0)
    {X : Distribution d → LSCMetric (Space d)} (hX : IsStrongExpMetric ξ (charge K ξ) X) {V : Set (Space d)} {ϱ : ℝ} (hϱ : 0 < ϱ)
    {M : ℕ} (hM : 1 ≤ M) (hV : ∀ x ∈ V, cbox x ϱ ⊆ obox 0 (M : ℝ)) :
    ∃ (θ C c : ℝ) (ℓ₀ : ℕ), 0 < θ ∧ 0 < C ∧ 0 < c ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ℓ : ℕ), ℓ₀ ≤ ℓ →
        ∃ E : Set Ω, P E ≤ ENNReal.ofReal (C * Real.exp ((d : ℝ) * ℓ * Real.log 2 - c * (2 : ℝ) ^ ℓ)) ∧
          ∀ ω ∉ E, ∀ m₀ : ℝ, (∀ x ∈ obox (0 : Space d) (M : ℝ), m₀ ≤ S.H 0 ℓ x ω) → ∀ x ∈ V, ∀ y ∉ obox x ϱ,
            ENNReal.ofReal (θ * Real.exp (ξ * m₀)) ≤ S.barMet X ω (x, y) := by
  obtain ⟨R, hR⟩ : ∃ R, IsKernelRadius K R := by
    obtain ⟨ρ, -, hρ⟩ := K.2.exists_radius
    exact ⟨max ρ 1, le_max_right _ _, fun v hv => hρ v ((le_max_left _ _).trans hv.le)⟩
  obtain ⟨p, c, C, hp, hc, hC, hcl⟩ := cluster_tail_of_dist_le hd (R₀ := 6 + 2 * R) (by linarith [hR.1]) le_rfl
  obtain ⟨θ, hθ, hprobθ⟩ := exists_theta hd K hξ hq hX hp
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
  obtain ⟨B, hBm, hBe⟩ := exists_labels hd hξ hq hX hR S θ ℓ
  have hprob := hcl P B (fun z => wnsComplete_le _ P _ (hBm z)) (finiteRange_vertex S hBm)
    (fun z => (measure_mono_ae (hBe.mono fun ω hω h => (hω z).1 h)).trans (hprobθ S ℓ z))
    (fun _ => -((M * 2 ^ ℓ : ℕ) : ℤ)) (fun _ => ((M * 2 ^ ℓ : ℕ) : ℤ)) ((2 * (M * 2 ^ ℓ) + 1) ^ d)
    ((2 ^ (ℓ - h) : ℕ) : ℝ) (by rw [← boxF_eq_Icc, card_boxF]) (by exact_mod_cast Nat.one_le_two_pow)
  rw [← boxF_eq_Icc] at hprob
  have hae := hBe.and (ae_isLocallyRegular_barMet hd hξ hX S)
  refine ⟨{ω | ¬ ((∀ z, ω ∈ B z ↔ vertexDist S ξ X ℓ z ω < ENNReal.ofReal θ) ∧ IsLocallyRegular (S.barMet X ω))} ∪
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
theorem axioms_escape_tail (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0)
    {X : Distribution d → LSCMetric (Space d)} (hX : IsStrongExpMetric ξ (charge K ξ) X) (V : Set (Space d)) (ϱ : ℝ)
    (hV : Bornology.IsBounded V) (hϱ : 0 < ϱ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (v : ℝ), 0 ≤ v →
      P {ω | ⨅ x ∈ V, ⨅ y ∈ (obox x ϱ)ᶜ, S.barMet X ω (x, y) < ENNReal.ofReal (Real.exp (-v))} ≤
        ENNReal.ofReal (C * Real.exp (-c * v ^ 2 / Real.log (v + 2))) := by
  obtain ⟨M, hM, hbox⟩ := exists_box hV ϱ
  obtain ⟨θ, CA, cA, ℓ₀, hθ, hCA, hcA, hgood⟩ := one_good_piece_axioms hd K hξ hq hX hϱ hM hbox
  obtain ⟨R, hR⟩ := ((isCompact_cbox (0 : Space d) (M : ℝ)).isBounded.subset (HigherDimLFPP.DGZ.obox_subset_cbox _ _)).subset_closedBall 0
  have hR' : obox (0 : Space d) (M : ℝ) ⊆ Metric.closedBall 0 (max R 0) := hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨Kc, hKc, hinf⟩ := infimum_lower_tail K (le_max_right R 0)
  have hKc0 : 0 < Kc := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set A : ℝ := ξ ^ 2 / 2 * Real.log 2 + Real.log 2 + |Real.log θ| + ξ * Kc with hA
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
      have h3 := loss_deep hξ hθ (Nat.cast_nonneg ℓ) (K := Kc) (v := v) (A := A) le_rfl hloss
      refine absurd (hω : _ < _) (not_lt.2 (le_iInf₂ fun x hx => le_iInf₂ fun y hy => le_trans (ENNReal.ofReal_le_ofReal ?_) (h1 x hx y hy)))
      have h4 : (1 : ℝ) ≤ (2 : ℝ) ^ (ξ ^ 2 * ℓ / 2) := Real.one_le_rpow one_le_two (by positivity)
      have h5 : (2 : ℝ) ^ (-(ℓ : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 (Nat.cast_nonneg ℓ))
      calc Real.exp (-v) ≤ Real.exp (-v) * (2 : ℝ) ^ (ξ ^ 2 * ℓ / 2) := le_mul_of_one_le_right (Real.exp_pos _).le h4
        _ ≤ _ := h3
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hθ.le h5) (Real.exp_pos _).le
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

/-- **Lemma 14.3** (`lem:axtail`). -/
theorem axioms_inverse_tail (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0)
    {X : Distribution d → LSCMetric (Space d)} (hX : IsStrongExpMetric ξ (charge K ξ) X) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (v : ℝ), 0 ≤ v →
      P {ω | ⨅ x ∈ cbox (0 : Space d) 3, ⨅ y ∈ (obox x (1 / 4))ᶜ, S.barMet X ω (x, y) < ENNReal.ofReal (Real.exp (-v))} ≤
        ENNReal.ofReal (C * Real.exp (-c * v ^ 2 / Real.log (v + 2))) :=
  axioms_escape_tail hd K hξ hq hX _ _ (isCompact_cbox _ _).isBounded (by norm_num)

end NonposCharge.Proofs
