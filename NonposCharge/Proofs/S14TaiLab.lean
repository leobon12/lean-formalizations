import NonposCharge.Checks.S14
import NonposCharge.Proofs.S09Loc
import NonposCharge.Proofs.S14Str
import NonposCharge.Proofs.S03InvLab

/-!
# Lemma 14.3 (`lem:axtail`): the labels

Let `Y = X_{H_{0,∞}}` and `s = 2^{-ℓ}`. A vertex `z ∈ sℤ^d` is bad if the distance of `∂C_s(z)` and `∂C_{2s}(z)` for the internal metric of `e^{-ξH_ℓ}·Y` on `C_{2s}(z)`
is less than `θ`. (The text has the closed shell in place of the cube, and `θ 2^{-ξqℓ}`; since `q ≤ 0` this factor is at least one.)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- The cube `C_{2^{1-ℓ}}(2^{-ℓ}z)` is a polycube. -/
def vertexPoly (ℓ : ℕ) (z : Zd d) : Polycube d :=
  ⟨⟨cbox (latPt ((2 : ℝ) ^ (-(ℓ : ℝ))) z) (2 * (2 : ℝ) ^ (-(ℓ : ℝ))), HigherDimLFPP.DGZ.isClosed_cbox _ _⟩,
    ⟨Finset.univ.image fun v : Fin d → Fin 4 => ((ℓ : ℤ), fun i => z i + ((v i : ℕ) : ℤ) - 2), by
      ext x
      simp only [cubeUnion, Closeds.coe_mk, Finset.mem_image, Finset.mem_univ, true_and, iUnion_exists, iUnion_iUnion_eq',
        mem_iUnion, gridCube, mem_ofPred_eq, Int.cast_natCast]
      have hs : (0 : ℝ) < (2 : ℝ) ^ (-(ℓ : ℝ)) := Real.rpow_pos_of_pos two_pos _
      generalize (2 : ℝ) ^ (-(ℓ : ℝ)) = s at hs
      have hx : x ∈ cbox (latPt s z) (2 * s) ↔ ∀ i, |x i - s * z i| ≤ 2 * s := by
        simp only [cbox, mem_ofPred_eq, HigherDimLFPP.DGZ.latPt_apply]
      rw [hx]
      constructor
      · intro h
        have key : ∀ i, ∃ n : Fin 4, s * ((z i + ((n : ℕ) : ℤ) - 2 : ℤ) : ℝ) ≤ x i ∧ x i ≤ s * (((z i + ((n : ℕ) : ℤ) - 2 : ℤ) : ℝ) + 1) := fun i => by
          have h1 := abs_le.1 (h i)
          rcases le_total (x i - s * z i) 0 with h0 | h0
          · rcases le_total (x i - s * z i) (-s) with h2 | h2
            · exact ⟨0, by push_cast; constructor <;> norm_num <;> nlinarith⟩
            · exact ⟨1, by push_cast; constructor <;> norm_num <;> nlinarith⟩
          · rcases le_total (x i - s * z i) s with h2 | h2
            · exact ⟨2, by push_cast; constructor <;> norm_num <;> nlinarith⟩
            · exact ⟨3, by push_cast; constructor <;> norm_num <;> nlinarith⟩
        choose v hv using key
        exact ⟨v, hv⟩
      · rintro ⟨v, h⟩ i
        have h1 := h i
        push_cast at h1
        have h2 : ((v i : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.1 (v i).2
        have h3 : (0 : ℝ) ≤ ((v i : ℕ) : ℝ) := Nat.cast_nonneg _
        exact abs_le.2 ⟨by nlinarith [mul_nonneg hs.le h3], by nlinarith [mul_le_mul_of_nonneg_left h2 hs.le]⟩⟩, by
    have hs : (0 : ℝ) < (2 : ℝ) ^ (-(ℓ : ℝ)) := Real.rpow_pos_of_pos two_pos _
    exact ⟨⟨_, interior_maximal (HigherDimLFPP.DGZ.obox_subset_cbox _ _) (HigherDimLFPP.DGZ.isOpen_obox _ _)
      (HigherDimLFPP.DGZ.mem_obox_self _ (by positivity))⟩, (convex_cbox _ _).interior.isPreconnected⟩⟩

theorem coe_vertexPoly (ℓ : ℕ) (z : Zd d) :
    (vertexPoly ℓ z : Set (Space d)) = cbox (latPt ((2 : ℝ) ^ (-(ℓ : ℝ))) z) (2 * (2 : ℝ) ^ (-(ℓ : ℝ))) := rfl

theorem isClosed_lsph' (z : Space d) (r : ℝ) : IsClosed (lsph z r) :=
  (HigherDimLFPP.DGZ.isClosed_cbox z r).sdiff (HigherDimLFPP.DGZ.isOpen_obox z r)

theorem isCompact_lsph' (z : Space d) (r : ℝ) : IsCompact (lsph z r) :=
  (isCompact_cbox z r).of_isClosed_subset (isClosed_lsph' z r) sdiff_subset

/-- `M ↦ inf_{A × B} M` is a Borel function on `LSC(F)`, for closed `A`, `B`. -/
theorem measurable_iInf_LSCOn (F : Polycube d) {A B : Set (Space d)} (hA : IsClosed A) (hB : IsClosed B) :
    Measurable fun M : LSCOn F.1 => ⨅ p ∈ {p : F.1 × F.1 | (p.1 : Space d) ∈ A ∧ (p.2 : Space d) ∈ B}, M p := by
  set S : Set (F.1 × F.1) := {p : F.1 × F.1 | (p.1 : Space d) ∈ A ∧ (p.2 : Space d) ∈ B} with hSd
  have : CompactSpace F.1 := isCompact_iff_compactSpace.1 F.isCompact
  have hS : IsClosed S := (hA.preimage (continuous_subtype_val.comp continuous_fst)).inter
    (hB.preimage (continuous_subtype_val.comp continuous_snd))
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.isCompact
  have h : LowerSemicontinuous fun q : LSCOn F.1 × S => q.1 q.2 :=
    Appendix.EpigraphFun.lowerSemicontinuous_eval.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have h1 := (Appendix.lowerSemicontinuous_iInf_compact_parameter h).measurable
  simp only [iInf_subtype'] at h1 ⊢
  exact h1

variable [NeZero d] {K : NoiseKernel d}

/-- The law of `H_{0,∞}` does not depend on the white noise and the version. -/
theorem fine_law_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {W : WhiteNoiseIndex d → Ω → ℝ} {W' : WhiteNoiseIndex d → Ω' → ℝ} (hW : IsWhiteNoise P W) (hW' : IsWhiteNoise P' W') {b : Scale}
    {F : Ω → Distribution d} {F' : Ω' → Distribution d} (hF : IsFineVersion P W K b F) (hF' : IsFineVersion P' W' K b F')
    {A : Set (Distribution d)} (hA : MeasurableSet A) : P (F ⁻¹' A) = P' (F' ⁻¹' A) := by
  have hA' := hA
  rw [distOn_measurableSpace_eq_comap] at hA'
  obtain ⟨B, hB, rfl⟩ := hA'
  have hm : ∀ j : ℕ × ℕ, Measurable fun ω => F ω (distGen ⊤ j) := fun j => (measurable_distOn_apply _).comp hF.measurable
  have hm' : ∀ j : ℕ × ℕ, Measurable fun ω => F' ω (distGen ⊤ j) := fun j => (measurable_distOn_apply _).comp hF'.measurable
  have h := congrArg (fun μ : Measure (ℕ × ℕ → ℝ) => μ B) (hW.map_eq_of_ae_eq hW' (fun j => fineVector K b (distGen ⊤ j)) hm hm'
    (fun j => hF.ae_pairing _) fun j => hF'.ae_pairing _)
  simp only [Measure.map_apply (measurable_pi_iff.2 hm) hB, Measure.map_apply (measurable_pi_iff.2 hm') hB] at h
  exact h

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The distance which defines the label of `z`. -/
def vertexDist (S : Setup K P) (ξ : ℝ) (X : Distribution d → LSCMetric (Space d)) (ℓ : ℕ) (z : Zd d) (ω : Ω) : ℝ≥0∞ :=
  intSetDist (weylMet (S.barMet X ω) fun x => Real.exp (-ξ * S.H 0 ℓ x ω)) (cbox (latPt ((2 : ℝ) ^ (-(ℓ : ℝ))) z) (2 * (2 : ℝ) ^ (-(ℓ : ℝ))))
    (lsph (latPt ((2 : ℝ) ^ (-(ℓ : ℝ))) z) ((2 : ℝ) ^ (-(ℓ : ℝ)))) (lsph (latPt ((2 : ℝ) ^ (-(ℓ : ℝ))) z) (2 * (2 : ℝ) ^ (-(ℓ : ℝ))))

/-- The region of the noise which determines the label of `z`. -/
def vertexBox (d : ℕ) (R : ℝ) (ℓ : ℕ) (z : Zd d) : Set (ℝ × Space d) :=
  noiseBox (obox (latPt ((2 : ℝ) ^ (-(ℓ : ℝ))) z) (3 * (2 : ℝ) ^ (-(ℓ : ℝ)))) (R * (2 : ℝ) ^ (-(ℓ : ℝ))) 0 ((2 : ℝ) ^ (-(ℓ : ℝ)))

theorem ae_isLocallyRegular_barMet (hd : 3 ≤ d) {ξ q : ℝ} (hξ : 0 < ξ) {X : Distribution d → LSCMetric (Space d)}
    (hX : IsStrongExpMetric ξ q X) (S : Setup K P) : ∀ᵐ ω ∂P, IsLocallyRegular (S.barMet X ω) := by
  have := S.isProbabilityMeasure
  exact axioms_locallyRegular hd hξ hX P _ (isLGFPlusCont_Hfine hd S)

/-- The labels, up to null sets, as events of the noise near the vertex (Lemma 14.2(c)). -/
theorem exists_labels (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {X : Distribution d → LSCMetric (Space d)}
    (hX : IsStrongExpMetric ξ (charge K ξ) X) {R : ℝ} (hR : IsKernelRadius K R) (S : Setup K P) (θ : ℝ) (ℓ : ℕ) :
    ∃ B : Zd d → Set Ω, (∀ z, MeasurableSet[noiseBlockSigma P S.W (vertexBox d R ℓ z)] (B z)) ∧
      ∀ᵐ ω ∂P, ∀ z, ω ∈ B z ↔ vertexDist S ξ X ℓ z ω < ENNReal.ofReal θ := by
  set s : ℝ := (2 : ℝ) ^ (-(ℓ : ℝ)) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos two_pos _
  have hsub : ∀ z : Zd d, (vertexPoly ℓ z : Set (Space d)) ⊆ obox (latPt s z) (3 * s) := fun z x hx i => by
    have h := hx i
    rw [← hs] at h
    linarith
  choose G hG hGe using fun z : Zd d => (axioms_structure hd K hξ hq hX S).2.2 R hR (obox (latPt s z) (3 * s))
    (HigherDimLFPP.DGZ.isOpen_obox _ _) ((isCompact_cbox _ _).isBounded.subset (HigherDimLFPP.DGZ.obox_subset_cbox _ _)) ℓ (vertexPoly ℓ z) (hsub z)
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
theorem exists_theta (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {X : Distribution d → LSCMetric (Space d)}
    (hX : IsStrongExpMetric ξ (charge K ξ) X) {p : ℝ} (hp : 0 < p) : ∃ θ : ℝ, 0 < θ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ℓ : ℕ) (z : Zd d),
        P {ω | vertexDist S ξ X ℓ z ω < ENNReal.ofReal θ} ≤ ENNReal.ofReal p := by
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
  filter_upwards [(axioms_structure hd K hξ hq hX S).2.1 (latPt ((2 : ℝ) ^ (-(ℓ : ℝ))) z) ℓ F hF] with ω h1 h2
  replace h2 : vertexDist S ξ X ℓ z ω < ENNReal.ofReal θ := h2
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
  refine lt_of_le_of_lt ?_ hxy
  refine mul_le_of_le_one_left' ?_
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  change (2 : ℝ) ^ (ℓ : ℝ) * ((2 : ℝ) ^ (chi K ξ * ℓ))⁻¹ ≤ 1
  rw [← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos]
  refine Real.rpow_le_one_of_one_le_of_nonpos one_le_two ?_
  rw [chi]
  have h5 : ξ * charge K ξ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hξ.le hq
  have h6 := mul_nonpos_of_nonpos_of_nonneg h5 (Nat.cast_nonneg (α := ℝ) ℓ)
  linarith

/-- Events of the noise near the vertices have range `6 + 2 R_K`. -/
theorem finiteRange_vertex (S : Setup K P) {R : ℝ} {ℓ : ℕ} {B : Zd d → Set Ω}
    (hB : ∀ z, MeasurableSet[noiseBlockSigma P S.W (vertexBox d R ℓ z)] (B z)) : FiniteRangeLabels P B (6 + 2 * R) := by
  intro A C hAC
  set r : ℝ := (2 : ℝ) ^ (-(ℓ : ℝ)) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos two_pos _
  let E : Set (Zd d) → Set (ℝ × Space d) := fun A => ⋃ z ∈ A, vertexBox d R ℓ z
  have hle : ∀ A, labelSigma B A ≤ noiseBlockSigma P S.W (E A) := fun A => by
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨z, hz, rfl⟩
    exact noiseBlockSigma_mono (subset_biUnion_of_mem (u := fun z => vertexBox d R ℓ z) hz) _ (hB z)
  have hdis : Disjoint (E A) (E C) := by
    refine disjoint_left.2 fun p h1 h2 => ?_
    obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.1 h1
    obtain ⟨y, hy, hpy⟩ := mem_iUnion₂.1 h2
    obtain ⟨i, hi⟩ := hAC x hx y hy
    have key : ∀ z : Zd d, p ∈ vertexBox d R ℓ z → |p.2 i - r * z i| ≤ 3 * r + R * r := by
      rintro z ⟨-, u, hu, w, hw, huw⟩
      have hu' := (hu i).le
      rw [HigherDimLFPP.DGZ.latPt_apply] at hu'
      have hw' := (HigherDimLFPP.DGZ.abs_apply_le_norm w i).trans (mem_closedBall_zero_iff.1 hw)
      have e : p.2 i = u i + w i := by rw [← huw]; rfl
      rw [e, show u i + w i - r * z i = (u i - r * z i) + w i by ring]
      exact (abs_add_le _ _).trans (add_le_add hu' hw')
    have h4 := abs_le.1 (key x hpx)
    have h5 := abs_le.1 (key y hpy)
    have h6 : |r * (x i : ℝ) - r * y i| ≤ 2 * (3 * r + R * r) := abs_le.2 ⟨by linarith [h4.1, h5.2], by linarith [h4.2, h5.1]⟩
    rw [← mul_sub, abs_mul, abs_of_pos hr0] at h6
    linarith [mul_lt_mul_of_pos_left hi hr0]
  let F : Bool → Set (ℝ × Space d) := fun b => cond b (E A) (E C)
  have hF : Pairwise fun i j => Disjoint (F i) (F j) := by
    rintro (_ | _) (_ | _) h
    · exact absurd rfl h
    · exact hdis.symm
    · exact hdis
    · exact absurd rfl h
  have hi := (iIndep_noiseBlockSigma S.whiteNoise F hF).indep (i := true) (j := false) (by simp)
  exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hi (hle C)) (hle A)

end NonposCharge.Proofs
