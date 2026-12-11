import PositiveQMetric.Interfaces.I15Inputs
import PositiveQMetric.Interfaces.I15WitnessRoute
import PositiveQMetric.S19.Translation
import PositiveQMetric.S21.BufferedExtraction
import LQGMetric.Metric.InternalOps
import LQGMetric.Metric.WeylConcat

/-!
# I15: SV-21.4's buffered witness recentred at `0`

SV-21.4 (Theorem 13.46's proof, paper p. 96, text lines 5045–5047, and the
buffered-witness paragraph before Lemma 13.29) supplies, for every threshold
`0 < t < C`, a positive-probability buffered witness. The landed extraction
`s21_exists_buffered_witness` (`S21/BufferedExtraction.lean`) places it in the
annulus of radius `N` about the far center `N e₁`, with the constant unit `1`.
Lemma 13.44's density argument (`s21_uniform_capped_density`) needs it about `0`
with the literal unit `s_N(0)`. This file proves that conversion:

* `i15_bufferedWitness_translate` (deterministic): if `A(x+z, y+z) = λ A'(x,y)`
  and `B(x+z, y+z) = λ B'(x,y)`, a buffered witness for `(A,B)` about `z` with unit
  `λ s` gives one for `(A',B')` about `0` with unit `s` (time rescaled by `λ⁻¹`).
* `i15_ae_translate`: for a strong rule, a.s. `D_h(x+z, y+z) = e^{ξ h_1(z)} D_{T^z h}(x,y)`
  with `T^z h = h(·+z) − h_1(z)` (exact covariance at `r = 1` and the constant Weyl
  rule), and the unit identity `s_N(z)[h] = e^{ξ h_1(z)} s_N(0)[T^z h]`.
* `i15_buffered_at_zero`: the recentred positive probability. A countable
  refinement on the value of the unit turns the constant unit `1` into `s_N(z)`;
  `T^z` has the pinned law (`s19_map_normalizedTranslation`), and only
  `μ(T⁻¹ S) ≤ (μ.map T)(S)` is used, so no measurability of the witness event is
  needed.
* `i15UniformWitness_of_labels_envelope`: Lemma 13.44 at the macro radius `1` from
  Lemma 2.9's label input and SV-21.3's good-time envelope alone.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal Topology

namespace PositiveQMetric.Interfaces

open Assembly

section Deterministic

variable {d : ℕ}

/-- The reverse of an equivalence scaling `A` to `λ A'` multiplies distances by `λ⁻¹`. -/
theorem i15_edist_equiv_symm (A A' : ExtMetric (Space d)) (e : Space d ≃ Space d) {l : ℝ}
    (hl : 0 < l) (hA : ∀ x y, A (e x, e y) = ENNReal.ofReal l * A' (x, y)) (x y : A.Space) :
    edist (A'.pt (e.symm (A.val x))) (A'.pt (e.symm (A.val y))) =
      ENNReal.ofReal l⁻¹ * edist x y := by
  change A' (e.symm (A.val x), e.symm (A.val y)) = ENNReal.ofReal l⁻¹ * A (A.val x, A.val y)
  have h := hA (e.symm (A.val x)) (e.symm (A.val y))
  rw [e.apply_symm_apply, e.apply_symm_apply] at h
  rw [h, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hl.le), inv_mul_cancel₀ hl.ne',
    ENNReal.ofReal_one, one_mul]

theorem i15_len_equiv (A A' : ExtMetric (Space d)) (e : Space d ≃ Space d) {l : ℝ}
    (hl : 0 < l) (hA : ∀ x y, A (e x, e y) = ENNReal.ofReal l * A' (x, y))
    (f : ℝ → Space d) {s t : ℝ} (hst : s ≤ t) :
    A'.len (fun τ => e.symm (f (l * τ))) s t = ENNReal.ofReal l⁻¹ * A.len f (l * s) (l * t) := by
  unfold ExtMetric.len
  have h1 : (A'.pt ∘ fun τ => e.symm (f (l * τ))) =
      (fun x : A.Space => A'.pt (e.symm (A.val x))) ∘ ((A.pt ∘ f) ∘ fun τ => l * τ) := rfl
  rw [h1, curveLength_comp_of_edist_eq (i15_edist_equiv_symm A A' e hl hA),
    curveLength_comp_of_continuousOn_monotoneOn (A.pt ∘ f) (φ := fun τ => l * τ) hst
      (show Continuous fun τ : ℝ => l * τ from continuous_const.mul continuous_id).continuousOn
      (fun x _ y _ hxy => mul_le_mul_of_nonneg_left hxy hl.le)]

theorem i15_continuousOn_equiv (A A' : ExtMetric (Space d)) (e : Space d ≃ Space d) {l : ℝ}
    (hl : 0 < l) (hA : ∀ x y, A (e x, e y) = ENNReal.ofReal l * A' (x, y))
    (f : ℝ → Space d) {s t : ℝ} (hf : ContinuousOn (A.pt ∘ f) (Icc (l * s) (l * t))) :
    ContinuousOn (A'.pt ∘ fun τ => e.symm (f (l * τ))) (Icc s t) := by
  have hlip : LipschitzWith (Real.toNNReal l⁻¹)
      (fun x : A.Space => A'.pt (e.symm (A.val x))) := fun x y =>
    (i15_edist_equiv_symm A A' e hl hA x y).le
  have hmaps : MapsTo (fun τ : ℝ => l * τ) (Icc s t) (Icc (l * s) (l * t)) :=
    fun τ hτ => ⟨mul_le_mul_of_nonneg_left hτ.1 hl.le, mul_le_mul_of_nonneg_left hτ.2 hl.le⟩
  exact hlip.continuous.comp_continuousOn
    (hf.comp (show Continuous fun τ : ℝ => l * τ from
      continuous_const.mul continuous_id).continuousOn hmaps)

theorem i15_internal_equiv (A A' : ExtMetric (Space d)) (e : Space d ≃ Space d) {l : ℝ}
    (hl : 0 < l) (hA : ∀ x y, A (e x, e y) = ENNReal.ofReal l * A' (x, y))
    (K : Set (Space d)) (x y : Space d) :
    internalEDist (A.pt '' (e '' K)) (A.pt (e x)) (A.pt (e y)) =
      ENNReal.ofReal l * internalEDist (A'.pt '' K) (A'.pt x) (A'.pt y) := by
  let e' : A'.Space ≃ A.Space := e
  have he : ∀ a b, edist (e' a) (e' b) = ENNReal.ofReal l * edist a b := fun a b => hA a b
  have key := internalEDist_image_of_edist_eq e' (ENNReal.ofReal_pos.mpr hl).ne'
    ENNReal.ofReal_ne_top he (A'.pt '' K) (A'.pt x) (A'.pt y)
  have himage : e' '' (A'.pt '' K) = A.pt '' (e '' K) := by
    rw [image_image, image_image]
    rfl
  rw [himage] at key
  exact key

theorem i15_translate_cappedConstraint (z : Space d) (N : ℝ) :
    (Equiv.addRight z) '' cappedConstraint (0 : Space d) N = cappedConstraint z N := by
  rw [Equiv.image_eq_preimage_symm]
  ext x
  simp only [cappedConstraint, mem_preimage, mem_ofPred_eq, Equiv.coe_addRight,
    Equiv.addRight_symm, sub_zero]
  rfl

/-- **Translation of a buffered witness.** -/
theorem i15_bufferedWitness_translate (A B A' B' : ExtMetric (Space d)) (z : Space d) {l : ℝ}
    (hl : 0 < l) (hA : ∀ x y, A (x + z, y + z) = ENNReal.ofReal l * A' (x, y))
    (hB : ∀ x y, B (x + z, y + z) = ENNReal.ofReal l * B' (x, y))
    {N c s aBuf ABuf ρB ρE : ℝ}
    (hW : BufferedWitness A B (cappedConstraint z N) c (l * s) aBuf ABuf ρB ρE) :
    BufferedWitness A' B' (cappedConstraint (0 : Space d) N) c s aBuf ABuf ρB ρE := by
  obtain ⟨hρB, hρE, L, P, hpos, hlow, hup, ⟨hcurve, hgeo⟩, hunit, hcont, hwit, hclear,
    hend⟩ := hW
  set e : Space d ≃ Space d := Equiv.addRight z with he
  have hAe : ∀ x y, A (e x, e y) = ENNReal.ofReal l * A' (x, y) := hA
  have hBe : ∀ x y, B (e x, e y) = ENNReal.ofReal l * B' (x, y) := hB
  set f : ℝ → Space d := fun t => (P t : Space d) with hf
  have hL : ∀ τ : ℝ, l * (τ / l) = τ := fun τ => by field_simp
  have hK : e '' cappedConstraint (0 : Space d) N = cappedConstraint z N :=
    i15_translate_cappedConstraint z N
  have hmem : ∀ τ : ℝ, e.symm (f (l * τ)) ∈ cappedConstraint (0 : Space d) N := fun τ => by
    have h : f (l * τ) ∈ cappedConstraint z N := (P (l * τ)).2
    rw [← hK, Equiv.image_eq_preimage_symm] at h
    exact h
  let P' : ℝ → cappedConstraint (0 : Space d) N := fun τ => ⟨e.symm (f (l * τ)), hmem τ⟩
  have hP'val : (fun τ => (P' τ : Space d)) = fun τ => e.symm (f (l * τ)) := rfl
  have hinv : ENNReal.ofReal l⁻¹ * ENNReal.ofReal l = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hl.le), inv_mul_cancel₀ hl.ne', ENNReal.ofReal_one]
  have hint : ∀ (M : ExtMetric (Space d)) (M' : ExtMetric (Space d)),
      (∀ x y, M (e x, e y) = ENNReal.ofReal l * M' (x, y)) → ∀ τ₁ τ₂ : ℝ,
      M.internal (cappedConstraint z N) (P (l * τ₁), P (l * τ₂)) =
        ENNReal.ofReal l * M'.internal (cappedConstraint (0 : Space d) N) (P' τ₁, P' τ₂) := by
    intro M M' hM τ₁ τ₂
    unfold ExtMetric.internal
    have h := i15_internal_equiv M M' e hl hM (cappedConstraint (0 : Space d) N)
      (e.symm (f (l * τ₁))) (e.symm (f (l * τ₂)))
    rw [hK, e.apply_symm_apply, e.apply_symm_apply] at h
    exact h
  have hL0 : 0 ≤ L := le_trans (le_of_lt hpos) hlow
  have hLl : 0 ≤ L / l := div_nonneg hL0 hl.le
  have hdist : ∀ a b : Space d, dist (e.symm a) (e.symm b) = dist a b := fun a b => by
    simp [he, Equiv.addRight_symm]
  refine ⟨hρB, hρE, L / l, P', ?_, ?_, ?_, ⟨⟨hLl, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have : aBuf * s = aBuf * (l * s) / l := by field_simp
    rw [this]
    exact div_pos hpos hl
  · rw [le_div_iff₀ hl]
    linarith [hlow]
  · rw [div_le_iff₀ hl]
    linarith [hup]
  · rw [hP'val]
    apply i15_continuousOn_equiv A A' e hl hAe f
    rw [mul_zero, hL]
    exact hcurve.2
  · rw [hP'val, i15_len_equiv A A' e hl hAe f hLl, mul_zero, hL, hgeo]
    have h := hint A A' hAe 0 (L / l)
    rw [mul_zero, hL] at h
    rw [h, ← mul_assoc, hinv, one_mul]
  · rw [hasUnitSpeedOn_Icc_iff'] at hunit ⊢
    intro x y hx hxy hy
    have hx' : 0 ≤ l * x := mul_nonneg hl.le hx
    have hy' : l * y ≤ L := by
      have := mul_le_mul_of_nonneg_left hy hl.le
      rwa [hL] at this
    have hlxy : l * x ≤ l * y := mul_le_mul_of_nonneg_left hxy hl.le
    have h := i15_len_equiv A A' e hl hAe f hxy
    unfold ExtMetric.len at h
    rw [hP'val, h, hunit (l * x) (l * y) hx' hlxy hy', ← ENNReal.ofReal_mul (inv_nonneg.2 hl.le)]
    congr 1
    field_simp
  · rw [hP'val]
    have hmaps : MapsTo (fun τ : ℝ => l * τ) (Icc 0 (L / l)) (Icc 0 L) := fun τ hτ => by
      constructor
      · exact mul_nonneg hl.le hτ.1
      · have := mul_le_mul_of_nonneg_left hτ.2 hl.le
        rwa [hL] at this
    have hecont : Continuous (e.symm : Space d → Space d) := by
      rw [he, Equiv.addRight_symm, Equiv.coe_addRight]
      exact continuous_id.add continuous_const
    exact hecont.comp_continuousOn
      (hcont.comp (show Continuous fun τ : ℝ => l * τ from
        continuous_const.mul continuous_id).continuousOn hmaps)
  · have h := hint B B' hBe 0 (L / l)
    rw [mul_zero, hL] at h
    change ENNReal.ofReal c * ENNReal.ofReal L < B.internal (cappedConstraint z N) (P 0, P L)
      at hwit
    rw [h] at hwit
    have hl0 : ENNReal.ofReal l⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (inv_pos.2 hl)).ne'
    have hlt := ENNReal.mul_lt_mul_left hl0 ENNReal.ofReal_ne_top hwit
    have hLdiv : ENNReal.ofReal (L / l) = ENNReal.ofReal L * ENNReal.ofReal l⁻¹ := by
      rw [div_eq_mul_inv, ENNReal.ofReal_mul hL0]
    calc ENNReal.ofReal c * ENNReal.ofReal (L / l)
        = (ENNReal.ofReal c * ENNReal.ofReal L) * ENNReal.ofReal l⁻¹ := by rw [hLdiv]; ring
      _ < (ENNReal.ofReal l *
          B'.internal (cappedConstraint (0 : Space d) N) (P' 0, P' (L / l))) *
            ENNReal.ofReal l⁻¹ := hlt
      _ = B'.internal (cappedConstraint (0 : Space d) N) (P' 0, P' (L / l)) := by
        rw [mul_comm, ← mul_assoc, hinv, one_mul]
  · intro τ hτ y hy
    have hlτ : l * τ ∈ Icc 0 L := by
      constructor
      · exact mul_nonneg hl.le hτ.1
      · have := mul_le_mul_of_nonneg_left hτ.2 hl.le
        rwa [hL] at this
    have hy' : e y ∉ cappedConstraint z N := by
      rw [← hK]
      rintro ⟨w, hw, hwe⟩
      rw [e.injective hwe] at hw
      exact hy hw
    have h := hclear (l * τ) hlτ (e y) hy'
    change ρB ≤ dist (e.symm (f (l * τ))) y
    rw [← hdist (f (l * τ)) (e y), e.symm_apply_apply] at h
    exact h
  · intro τ hτ
    have hlτ : l * τ ∈ Icc (L / 4) (3 * L / 4) := by
      constructor
      · have := mul_le_mul_of_nonneg_left hτ.1 hl.le
        have e1 : l * (L / l / 4) = L / 4 := by field_simp
        linarith
      · have := mul_le_mul_of_nonneg_left hτ.2 hl.le
        have e1 : l * (3 * (L / l) / 4) = 3 * L / 4 := by field_simp
        linarith
    obtain ⟨h1, h2⟩ := hend (l * τ) hlτ
    change ρE ≤ dist (e.symm (f (l * τ))) (e.symm (f (l * 0))) ∧
      ρE ≤ dist (e.symm (f (l * τ))) (e.symm (f (l * (L / l))))
    rw [hdist, hdist, mul_zero, hL]
    exact ⟨h1, h2⟩

/-- Buffered witnesses are monotone in the unit and the length margins. -/
theorem i15_bufferedWitness_mono {X : Type*} [MetricSpace X] {A B : ExtMetric X} {K : Set X}
    {c s s' a a' A₁ A₁' ρB ρE : ℝ} (hW : BufferedWitness A B K c s a A₁ ρB ρE)
    (h0 : 0 < a' * s') (h1 : a' * s' ≤ a * s) (h2 : A₁ * s ≤ A₁' * s') :
    BufferedWitness A B K c s' a' A₁' ρB ρE := by
  obtain ⟨hρB, hρE, L, P, -, hlow, hup, rest⟩ := hW
  exact ⟨hρB, hρE, L, P, h0, h1.trans hlow, hup.trans h2, rest⟩

end Deterministic

theorem i15_mem_capped_zero {d : ℕ} {z a : Space d} (ha : a ∈ cappedConstraint z 0) : a = z := by
  have h : ‖(fun i : Fin d => (a - z) i)‖ = 0 :=
    le_antisymm (by have := ha.2; simpa [cubicalRadius] using this) (norm_nonneg _)
  have h' : (fun i : Fin d => (a - z) i) = 0 := norm_eq_zero.mp h
  have hz : a - z = 0 := by
    ext i
    exact congrFun h' i
  exact sub_eq_zero.mp hz

theorem i15_mem_capped_zero' {d : ℕ} {z a : Space d} {r : ℝ} (hr : r = 0)
    (ha : a ∈ cappedConstraint z r) : a = z := by
  subst hr
  exact i15_mem_capped_zero ha

/-- Exact covariance at `r = 1` and the constant Weyl rule: a.s. on all pairs,
`D_h(x+z, y+z) = e^{ξ h_1(z)} D_{T^z h}(x, y)`, `T^z h = h(·+z) − h_1(z)`. -/
theorem i15_ae_translate (p : Parameters) (D : Rule p) (hD : Strong p D) (z : Space p.d) :
    ∀ᵐ g ∂i15Law p, ∀ x y : Space p.d,
      i15Metric D g (x + z, y + z) =
        ENNReal.ofReal (Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g 1 z)) *
          i15Metric D (s19NormalizedTranslation p z g) (x, y) := by
  have := s19_normLGFLaw_prob p
  have hid := s19_isLGFPlusCont_id p
  have htr : HigherDimLQGMetric.IsLGFPlusCont
      (fun h : Distribution p.d => HigherDimLQGMetric.affineComp 1 z h)
      (HigherDimLQGMetric.normLGFLaw p.d) :=
    MinkowskiContent.Field.isLGFPlusCont_affineComp hid one_pos z
  have hT : HigherDimLQGMetric.IsLGFPlusCont (s19NormalizedTranslation p z)
      (HigherDimLQGMetric.normLGFLaw p.d) :=
    htr.addConst (HigherDimLQGMetric.measurable_sphereAvg_left 1 z).neg
  filter_upwards [hD.2.2 (HigherDimLQGMetric.normLGFLaw p.d) id hid ⟨1, one_pos⟩ z,
    i12_constant_weyl p D hD.2.1 _ _ hT] with g h1 h2 x y
  have hback : HigherDimLQGMetric.addConst (s19NormalizedTranslation p z g)
      (HigherDimLQGMetric.sphereAvg g 1 z) = HigherDimLQGMetric.affineComp 1 z g := by
    rw [s19NormalizedTranslation, HigherDimLQGMetric.addConst_addConst, neg_add_cancel,
      HigherDimLQGMetric.addConst_zero]
  have e1 := h1 x y
  simp only [one_smul, Real.log_one, mul_zero, HigherDimLQGMetric.addConst_zero, id] at e1
  have e2 := h2 (HigherDimLQGMetric.sphereAvg g 1 z) x y
  rw [hback] at e2
  change D g (x + z, y + z) = _ * D (s19NormalizedTranslation p z g) (x, y)
  rw [e1, e2]

/-- The unit identity `s_N(z)[h] = e^{ξ h_1(z)} s_N(0)[T^z h]`, almost surely. -/
theorem i15_ae_unit_translate (p : Parameters) (z : Space p.d) {N : ℝ} (hN : 0 < N) :
    ∀ᵐ g ∂i15Law p,
      N ^ (p.ξ.1 * Q p) * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g N z) =
        Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g 1 z) *
          i15Unit p N (s19NormalizedTranslation p z g) := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨-, hnorm, -⟩ := HigherDimLQGMetric.normLGFLaw_spec_holds p.d hd2
  filter_upwards [hnorm.1.ae_exists_tendsto_sphereAvgSeq hd2 hN z] with g hg
  obtain ⟨a, ha⟩ := hg
  have hseq : HigherDimLQGMetric.sphereAvgSeq (HigherDimLQGMetric.affineComp 1 z g) N 0 =
      HigherDimLQGMetric.sphereAvgSeq g N z := by
    funext n
    rw [HigherDimLQGMetric.sphereAvgSeq_affineComp_one, zero_add]
  have ha' : Tendsto (HigherDimLQGMetric.sphereAvgSeq (HigherDimLQGMetric.affineComp 1 z g) N 0)
      atTop (𝓝 a) := by
    rw [hseq]
    exact ha
  have hs : HigherDimLQGMetric.sphereAvg (s19NormalizedTranslation p z g) N 0 =
      HigherDimLQGMetric.sphereAvg g N z - HigherDimLQGMetric.sphereAvg g 1 z := by
    rw [s19NormalizedTranslation,
      HigherDimLQGMetric.sphereAvg_addConst_of_tendsto (by omega) ha',
      HigherDimLQGMetric.sphereAvg_affineComp_one, zero_add, sub_eq_add_neg]
  simp only [i15Unit, hs]
  rw [mul_sub, Real.exp_sub]
  field_simp

/-- **SV-21.4 recentred.** If the comparison fails with positive probability at
`0 < t`, a buffered witness at threshold `t` about `0`, with the literal unit
`s_R(0)` and relative margins, has positive probability at some radius `R`. -/
theorem i15_buffered_at_zero (p : Parameters) (Ecan Dcomp : Rule p) (hE : Strong p Ecan)
    (hD : Strong p Dcomp) {t : ℝ} (ht : 0 < t)
    (hpos : 0 < i15Law p
      {g | ∃ x y, ENNReal.ofReal t * i15Metric Dcomp g (x, y) < i15Metric Ecan g (x, y)}) :
    ∃ q aBuf ABuf ρBuf ρEnd R : ℝ,
      0 < q ∧ 0 < aBuf ∧ 0 < ABuf ∧ 0 < ρBuf ∧ 0 < ρEnd ∧ 0 < R ∧
      ENNReal.ofReal q ≤ S18BufferedProbability (i15Law p) (i15Metric Dcomp) (i15Metric Ecan)
        (fun R g => i15UnitAt p R 0 g) t aBuf ABuf ρBuf ρEnd R := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, -⟩ := HigherDimLQGMetric.normLGFLaw_spec_holds p.d hd2
  have := hprob
  obtain ⟨N, nE, nL, hW⟩ := s21_exists_buffered_witness p Dcomp Ecan hD (i15Law p) id hnorm
    (fun _ => 1) (fun _ => one_pos) ht hpos
  set z : Space p.d := (N : ℝ) • EuclideanSpace.single
    (⟨0, le_trans (by norm_num) p.dimension⟩ : Fin p.d) (1 : ℝ) with hz
  set a0 : ℝ := 1 / ((nL : ℝ) + 1) with ha0
  set A0 : ℝ := (nL : ℝ) + 1 with hA0
  set ρE : ℝ := 1 / ((nE : ℝ) + 1) with hρEdef
  have ha0pos : 0 < a0 := by positivity
  have hA0pos : 0 < A0 := by positivity
  have hρEpos : 0 < ρE := by positivity
  set W : Set (Distribution p.d) := {g | BufferedWitness (i15Metric Dcomp g) (i15Metric Ecan g)
      (cappedConstraint z N) t 1 a0 A0 1 ρE} with hWdef
  have hWpos : 0 < i15Law p W := hW
  -- the radius is positive: about a point (`N = 0`) there is no witness
  have hNpos : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · exfalso
      have hempty : W = ∅ := by
        ext g
        simp only [hWdef, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨-, -, L, P, hp0, hlow, -, -, -, -, -, -, hend⟩
        have hL : 0 < L := lt_of_lt_of_le hp0 hlow
        have hmid : L / 2 ∈ Icc (L / 4) (3 * L / 4) := ⟨by linarith, by linarith⟩
        have h1 := (hend _ hmid).1
        have hNz : (N : ℝ) = 0 := by exact_mod_cast h0
        have e1 : (P (L / 2) : Space p.d) = z := i15_mem_capped_zero' hNz (P (L / 2)).2
        have e2 : (P 0 : Space p.d) = z := i15_mem_capped_zero' hNz (P 0).2
        rw [e1, e2, dist_self] at h1
        linarith
      rw [hempty, measure_empty] at hWpos
      exact lt_irrefl _ hWpos
    · exact_mod_cast h0
  -- the unit about `z` at radius `N`
  set u : Distribution p.d → ℝ := fun g =>
    (N : ℝ) ^ (p.ξ.1 * Q p) * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g N z) with hu
  have hupos : ∀ g, 0 < u g := fun g =>
    mul_pos (Real.rpow_pos_of_pos hNpos _) (Real.exp_pos _)
  -- refine by the value of the unit
  set Wm : ℕ → Set (Distribution p.d) := fun m =>
    W ∩ {g | 1 / ((m : ℝ) + 1) ≤ u g ∧ u g ≤ (m : ℝ) + 1} with hWm
  have hcover : W ⊆ ⋃ m, Wm m := by
    intro g hg
    obtain ⟨m, hm⟩ := exists_nat_ge (max (u g) (u g)⁻¹)
    have hm1 : u g ≤ (m : ℝ) + 1 := by linarith [le_max_left (u g) (u g)⁻¹]
    have hm2 : (u g)⁻¹ ≤ (m : ℝ) + 1 := by linarith [le_max_right (u g) (u g)⁻¹]
    refine mem_iUnion.2 ⟨m, hg, ?_, hm1⟩
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    have := (inv_le_iff_one_le_mul₀ (hupos g)).1 hm2
    linarith
  obtain ⟨m, hmpos⟩ : ∃ m, 0 < i15Law p (Wm m) := by
    by_contra hall
    push Not at hall
    have hnull : ∀ m, i15Law p (Wm m) = 0 := fun m => le_antisymm (hall m) bot_le
    have := (measure_mono hcover).trans (measure_iUnion_null hnull).le
    exact (lt_irrefl _ (lt_of_lt_of_le hWpos this))
  set a' : ℝ := a0 / ((m : ℝ) + 1) with ha'
  set A' : ℝ := A0 * ((m : ℝ) + 1) with hA'
  have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  set T := s19NormalizedTranslation p z with hT
  set S0 : Set (Distribution p.d) := {h | BufferedWitness (i15Metric Dcomp h) (i15Metric Ecan h)
      (cappedConstraint (0 : Space p.d) N) t (i15UnitAt p N 0 h) a' A' 1 ρE} with hS0
  have hsub : ∀ᵐ g ∂i15Law p, g ∈ Wm m → g ∈ T ⁻¹' S0 := by
    filter_upwards [i15_ae_translate p Dcomp hD z, i15_ae_translate p Ecan hE z,
      i15_ae_unit_translate p z hNpos] with g hgD hgE hgu hg
    obtain ⟨hgW, hlo, hhi⟩ := hg
    have hmono : BufferedWitness (i15Metric Dcomp g) (i15Metric Ecan g) (cappedConstraint z N) t
        (u g) a' A' 1 ρE := by
      refine i15_bufferedWitness_mono hgW (mul_pos (div_pos ha0pos hm0) (hupos g)) ?_ ?_
      · rw [mul_one, ha', div_mul_eq_mul_div, div_le_iff₀ hm0]
        exact mul_le_mul_of_nonneg_left hhi ha0pos.le
      · rw [mul_one, hA', mul_assoc]
        have h1 : 1 ≤ ((m : ℝ) + 1) * u g := by
          rw [div_le_iff₀ hm0] at hlo
          linarith
        nlinarith
    have hl : 0 < Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g 1 z) := Real.exp_pos _
    have hmono' : BufferedWitness (i15Metric Dcomp g) (i15Metric Ecan g) (cappedConstraint z N) t
        (Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g 1 z) *
          i15Unit p N (s19NormalizedTranslation p z g)) a' A' 1 ρE := by
      have : u g = Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g 1 z) *
          i15Unit p N (s19NormalizedTranslation p z g) := hgu
      rw [← this]
      exact hmono
    have htr := i15_bufferedWitness_translate (i15Metric Dcomp g) (i15Metric Ecan g)
      (i15Metric Dcomp (T g)) (i15Metric Ecan (T g)) z hl hgD hgE hmono'
    show BufferedWitness (i15Metric Dcomp (T g)) (i15Metric Ecan (T g))
      (cappedConstraint (0 : Space p.d) N) t (i15UnitAt p N 0 (T g)) a' A' 1 ρE
    rw [i15UnitAt_zero p hNpos]
    exact htr
  have hT_meas : Measurable T := s19_measurable_normalizedTranslation p z
  have hmap : (i15Law p).map T = i15Law p := s19_map_normalizedTranslation p z
  have hS0pos : 0 < i15Law p S0 := by
    calc (0 : ℝ≥0∞) < i15Law p (Wm m) := hmpos
      _ ≤ i15Law p (T ⁻¹' S0) := measure_mono_ae hsub
      _ ≤ (i15Law p).map T S0 := Measure.le_map_apply hT_meas.aemeasurable S0
      _ = i15Law p S0 := by rw [hmap]
  refine ⟨(i15Law p S0).toReal, a', A', 1 / (N : ℝ), ρE / (N : ℝ), N,
    ENNReal.toReal_pos hS0pos.ne' (measure_ne_top _ _), div_pos ha0pos hm0,
    mul_pos hA0pos hm0, by positivity, div_pos hρEpos hNpos, hNpos, ?_⟩
  have e1 : 1 / (N : ℝ) * N = 1 := by field_simp
  have e2 : ρE / (N : ℝ) * N = ρE := by field_simp
  unfold S18BufferedProbability
  rw [e1, e2]
  exact ENNReal.ofReal_toReal_le

/-- **Lemma 13.44 (SV-21.5) at the macro radius `1`, from Lemma 2.9's labels and
SV-21.3's good-time envelope alone.** The recentred SV-21.4 witness
(`i15_buffered_at_zero`) discharges `hbuf` of `i15UniformWitness_of_goodTime`. -/
theorem i15UniformWitness_of_labels_envelope (p : Parameters) (Ecan Dcomp : Rule p)
    (hE : Strong p Ecan) (hD : Strong p Dcomp)
    {C aH AH pStar : ℝ} (hopt : I15OptimalConstant p Ecan Dcomp C)
    (haH : 0 < aH) (hAH2 : 2 * aH ≤ AH) (hp : 0 < pStar)
    (hlabel : S18LocalLabelConcentrationInput (i15Law p) (i15Metric Dcomp) (i15Metric Ecan)
      (i15UnitAt p) C aH AH pStar)
    (hspan : S21GoodTimeSpanEnvelope (i15Law p) (i15Metric Dcomp) (i15Metric Ecan)
      (i15UnitAt p) C AH) :
    I15UniformWitnessInput p Ecan Dcomp C := by
  refine i15UniformWitness_of_goodTime p Ecan Dcomp hE hD hopt haH hAH2 hp hlabel hspan ?_
  intro c hc1 hc2
  obtain ⟨hC, -, hfail⟩ := hopt
  have hAH : 0 < AH := by linarith
  have hk0 : 0 < aH / AH := div_pos haH hAH
  have hk1 : aH / AH ≤ 1 / 2 := by
    rw [div_le_iff₀ hAH]
    linarith
  have hterm : (C - c) * aH / AH / 128 = (C - c) * (aH / AH) / 128 := by ring
  have hCc : 0 < C - c := by linarith
  have hprod : (C - c) * (aH / AH) ≤ (C / 2) * (1 / 2) :=
    mul_le_mul (by linarith) hk1 hk0.le (by linarith)
  have hpos1 : 0 < (C - c) * (aH / AH) := mul_pos hCc hk0
  have ht0 : 0 < C - (C - c) * aH / AH / 128 := by
    rw [hterm]
    linarith
  have htC : C - (C - c) * aH / AH / 128 < C := by
    rw [hterm]
    linarith
  exact i15_buffered_at_zero p Ecan Dcomp hE hD ht0 (hfail _ ht0 htC)

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i15_bufferedWitness_translate
#print axioms PositiveQMetric.Interfaces.i15_ae_translate
#print axioms PositiveQMetric.Interfaces.i15_ae_unit_translate
#print axioms PositiveQMetric.Interfaces.i15_buffered_at_zero
#print axioms PositiveQMetric.Interfaces.i15UniformWitness_of_labels_envelope
