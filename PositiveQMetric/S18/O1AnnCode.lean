import PositiveQMetric.S18.O1AnnShift

/-!
# O1-Ann, part 3: the code-level all-arm event at every scale

T12-LS's code-level all-arm event `CodeGood` (`T12LSCode.lean`) has its failure tail only at the standard
template `(q, m)`, `m ∈ ℕ` (scales `2^{-m} ≤ 1`; `t12ls_prob`). Here:

* `o1ann_csi_comp`, `o1ann_codeGood_homeo`: `CodeGood` is covariant under every homeomorphism `ψ` of space
  (pull back the distance code, the compacts and the cubes); with `t12ls_codeGood_scale`, it is invariant
  under similarities `D₁(ψ x, ψ y) = σ D₂(x, y)` (`o1ann_codeGood_sim`).
* `o1annAff`, `o1annCube`: the affine map `x ↦ v + ρ x` and the placed rational cube (rational centre `c₀`,
  rational factor `ρ`); `o1ann_aff_preimage_open/closed`.
* `o1ann_codeTail`: for a canonical rule with a rescaling profile, the placed standard-template event at
  **every** rational centre and **every** rational scale fails with probability `≤ qq`, with one constant
  `C` (translation `tl_canonical_shift` + rescaling identity + `t12ls_prob` for the rescaled rule).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces T12LS

variable {d : ℕ}

/-! ## §1. Covariance of the code event under homeomorphisms -/

theorem o1ann_csi_comp (D : Space d → Space d → ℝ≥0∞) (K : Set (Space d)) (φ : Space d ≃ Space d)
    (x y : Space d) :
    Appendix.constrainedSpeedInf (fun u v => D (φ u) (φ v)) (φ ⁻¹' K) x y =
      Appendix.constrainedSpeedInf D K (φ x) (φ y) := by
  unfold Appendix.constrainedSpeedInf
  apply le_antisymm
  · refine le_iInf fun c => le_iInf fun P => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun hl => ?_
    have hmem : ∀ s, φ.symm (P s) ∈ φ ⁻¹' K := fun s => by
      simp only [mem_preimage, Equiv.apply_symm_apply]; exact (P s).2
    refine iInf_le_of_le c (iInf_le_of_le (fun s => ⟨φ.symm (P s), hmem s⟩) ?_)
    refine iInf_le_of_le ?_ (iInf_le_of_le ?_ (iInf_le_of_le ?_ le_rfl))
    · show φ.symm (P 0) = x
      rw [h0, Equiv.symm_apply_apply]
    · show φ.symm (P 1) = y
      rw [h1, Equiv.symm_apply_apply]
    · intro s t
      show D (φ (φ.symm (P s))) (φ (φ.symm (P t))) ≤ _
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hl s t
  · refine le_iInf fun c => le_iInf fun P => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun hl => ?_
    refine iInf_le_of_le c (iInf_le_of_le (fun s => ⟨φ (P s), (P s).2⟩) ?_)
    refine iInf_le_of_le ?_ (iInf_le_of_le ?_ (iInf_le_of_le ?_ le_rfl))
    · show φ (P 0) = φ x
      rw [h0]
    · show φ (P 1) = φ y
      rw [h1]
    · intro s t
      exact hl s t

theorem o1ann_gIn_comp (f : Space d → Space d → ℝ≥0∞) (K : Set (Space d)) (φ : Space d ≃ Space d)
    (x y : Space d) :
    gIn (fun u v => f (φ u) (φ v)) (φ ⁻¹' K) x y = gIn f K (φ x) (φ y) := by
  rw [gIn_def, gIn_def]
  exact o1ann_csi_comp f K φ x y

/-- Arms and failures are carried forward by a homeomorphism. -/
theorem o1ann_codeFail_map (ψ : Space d ≃ₜ Space d) {g g' k k' : Space d → Space d → ℝ≥0∞}
    (hg : ∀ x y, g' x y = g (ψ x) (ψ y)) (hk : ∀ x y, k' x y = k (ψ x) (ψ y))
    {I O I' O' : RationalCube d}
    (hband : ∀ x, x ∈ S11.B_band I' O' ↔ ψ x ∈ S11.B_band I O)
    (hfI : ∀ x, x ∈ frontier I'.openSet ↔ ψ x ∈ frontier I.openSet)
    (hfO : ∀ x, x ∈ frontier O'.openSet ↔ ψ x ∈ frontier O.openSet) {C : ℝ≥0}
    {P Q : E24Curve d} (hF : CodeFailG g' k' I' O' C P Q) :
    CodeFailG g k I O C ((ContinuousMap.mk ψ ψ.continuous).comp P) ((ContinuousMap.mk ψ ψ.continuous).comp Q) := by
  have hlen : ∀ P : E24Curve d, lenC g ((ContinuousMap.mk ψ ψ.continuous).comp P) = lenC g' P := by
    intro P
    unfold lenC HigherDimLQGMetric.curveLengthWith
    congr 1
    funext u v
    exact (hg _ _).symm
  have harm : ∀ P : E24Curve d, CodeArm g' I' O' P → CodeArm g I O ((ContinuousMap.mk ψ ψ.continuous).comp P) := by
    rintro P ⟨hb, he, hu, hl⟩
    refine ⟨fun τ => (hband _).1 (hb τ), ?_, ?_, ?_⟩
    · rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(hfI _).1 h1, (hfO _).1 h2⟩
      · exact Or.inr ⟨(hfI _).1 h1, (hfO _).1 h2⟩
    · intro n
      obtain ⟨m, hm⟩ := hu n
      refine ⟨m, fun τ τ' hττ => ?_⟩
      show g (ψ (P τ)) (ψ (P τ')) ≤ _
      rw [← hg]
      exact hm τ τ' hττ
    · rw [hlen]; exact hl
  obtain ⟨hP, hQ, t, ht, hall⟩ := hF
  refine ⟨harm P hP, harm Q hQ, t, ?_, fun u v => ?_⟩
  · rw [hlen, hlen]; exact ht
  · show t < k (ψ (P u)) (ψ (Q v))
    rw [← hk]
    exact hall u v

/-- **`CodeGood` is covariant under homeomorphisms** (compacts and cubes pulled back). -/
theorem o1ann_codeGood_homeo (ψ : Space d ≃ₜ Space d) (f : Space d → Space d → ℝ≥0∞)
    (K W : Set (Space d)) {I O I' O' : RationalCube d}
    (hI : ψ ⁻¹' I.openSet = I'.openSet)
    (hO : ψ ⁻¹' O.openSet = O'.openSet) (hOc : ψ ⁻¹' O.closedSet = O'.closedSet) (C : ℝ≥0) :
    CodeGood f K W I O C ↔
      CodeGood (fun x y => f (ψ x) (ψ y)) (ψ ⁻¹' K) (ψ ⁻¹' W) I' O' C := by
  have hband : ∀ x, x ∈ S11.B_band I' O' ↔ ψ x ∈ S11.B_band I O := by
    intro x
    simp only [S11.B_band, Set.mem_sdiff, ← hOc, ← hI, mem_preimage]
  have hfr : ∀ (A A' : RationalCube d), ψ ⁻¹' A.openSet = A'.openSet →
      ∀ x, x ∈ frontier A'.openSet ↔ ψ x ∈ frontier A.openSet := by
    intro A A' hA x
    rw [← hA, ← ψ.preimage_frontier]
    rfl
  have hg : ∀ (S : Set (Space d)) x y, gIn (fun u v => f (ψ u) (ψ v)) (ψ ⁻¹' S) x y =
      gIn f S (ψ x) (ψ y) := fun S x y => o1ann_gIn_comp f S ψ.toEquiv x y
  unfold CodeGood CodeGoodG
  constructor
  · intro hG P Q hF
    exact hG _ _ (o1ann_codeFail_map ψ (hg K) (hg W) hband (hfr I I' hI) (hfr O O' hO) hF)
  · intro hG P Q hF
    have hg' : ∀ (S : Set (Space d)) x y, gIn f S x y =
        gIn (fun u v => f (ψ u) (ψ v)) (ψ ⁻¹' S) (ψ.symm x) (ψ.symm y) := by
      intro S x y
      rw [hg, ψ.apply_symm_apply, ψ.apply_symm_apply]
    have hband' : ∀ x, x ∈ S11.B_band I O ↔ ψ.symm x ∈ S11.B_band I' O' := by
      intro x
      rw [hband, ψ.apply_symm_apply]
    have hfr' : ∀ (A A' : RationalCube d), ψ ⁻¹' A.openSet = A'.openSet →
        ∀ x, x ∈ frontier A.openSet ↔ ψ.symm x ∈ frontier A'.openSet := by
      intro A A' hA x
      rw [hfr A A' hA, ψ.apply_symm_apply]
    exact hG _ _ (o1ann_codeFail_map ψ.symm (hg' K) (hg' W) hband' (hfr' I I' hI)
      (hfr' O O' hO) hF)

/-- **`CodeGood` under a similarity** `D₁(ψ x, ψ y) = σ·D₂(x, y)`. -/
theorem o1ann_codeGood_sim (D₁ D₂ : ExtMetric (Space d)) (ψ : Space d ≃ₜ Space d) {σ : ℝ}
    (hσ : 0 < σ) (hD : ∀ x y, D₁ (ψ x, ψ y) = ENNReal.ofReal σ * D₂ (x, y))
    (K W : Set (Space d)) {I O I' O' : RationalCube d}
    (hI : ψ ⁻¹' I.openSet = I'.openSet)
    (hO : ψ ⁻¹' O.openSet = O'.openSet) (hOc : ψ ⁻¹' O.closedSet = O'.closedSet) (C : ℝ≥0) :
    CodeGood (fun x y => D₁ (x, y)) K W I O C ↔
      CodeGood (fun x y => D₂ (x, y)) (ψ ⁻¹' K) (ψ ⁻¹' W) I' O' C := by
  rw [o1ann_codeGood_homeo ψ _ K W hI hO hOc C]
  have e : (fun x y => D₁ (ψ x, ψ y)) = fun x y => (D₂.scale σ hσ) (x, y) := by
    funext x y
    rw [hD]
    rfl
  rw [e, t12ls_codeGood_scale]

/-! ## §2. The affine placement -/

/-- The affine map `x ↦ v + ρ x`. -/
def o1annAff (v : Space d) (ρ : ℝ) (hρ : ρ ≠ 0) : Space d ≃ₜ Space d :=
  (Homeomorph.smulOfNeZero ρ hρ).trans (Homeomorph.addLeft v)

theorem o1annAff_apply (v : Space d) (ρ : ℝ) (hρ : ρ ≠ 0) (x : Space d) :
    o1annAff v ρ hρ x = v + ρ • x := rfl

/-- The placed rational cube: centre `c₀ + ρ q`, radius `ρ r`. -/
def o1annCube (c₀ : Fin d → ℚ) (ρ : ℚ) (hρ : 0 < ρ) (I : RationalCube d) : RationalCube d :=
  (c₀ + ρ • I.1, ⟨ρ * I.2.1, mul_pos hρ I.2.2⟩)

theorem o1ann_aff_coord (c₀ q : Fin d → ℚ) (ρ : ℚ) (x : Space d) (i : Fin d) :
    (HigherDimLFPP.ratPt c₀ + (ρ : ℝ) • x) i - HigherDimLFPP.ratPt (c₀ + ρ • q) i =
      (ρ : ℝ) * (x i - HigherDimLFPP.ratPt q i) := by
  simp only [HigherDimLFPP.ratPt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.toLp_apply,
    Pi.add_apply, Pi.smul_apply]
  push_cast
  ring

theorem o1ann_aff_preimage_open (c₀ : Fin d → ℚ) {ρ : ℚ} (hρ : 0 < ρ) (I : RationalCube d) :
    o1annAff (HigherDimLFPP.ratPt c₀) (ρ : ℝ) (by exact_mod_cast hρ.ne') ⁻¹'
      (o1annCube c₀ ρ hρ I).openSet = I.openSet := by
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  ext x
  simp only [mem_preimage, o1annAff_apply, RationalCube.openSet, o1annCube,
    HigherDimLFPP.DGZ.obox, mem_ofPred_eq]
  refine forall_congr' fun i => ?_
  rw [o1ann_aff_coord, abs_mul, abs_of_pos hρ']
  push_cast
  exact mul_lt_mul_iff_right₀ hρ'

theorem o1ann_aff_preimage_closed (c₀ : Fin d → ℚ) {ρ : ℚ} (hρ : 0 < ρ) (I : RationalCube d) :
    o1annAff (HigherDimLFPP.ratPt c₀) (ρ : ℝ) (by exact_mod_cast hρ.ne') ⁻¹'
      (o1annCube c₀ ρ hρ I).closedSet = I.closedSet := by
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  ext x
  simp only [mem_preimage, o1annAff_apply, RationalCube.closedSet, o1annCube,
    HigherDimLFPP.DGZ.cbox, mem_ofPred_eq]
  refine forall_congr' fun i => ?_
  rw [o1ann_aff_coord, abs_mul, abs_of_pos hρ']
  push_cast
  exact mul_le_mul_iff_right₀ hρ'

/-! ## §3. The all-arm property of a placed site -/

/-- **A placed standard site has the all-arm property** with connectors in its placed working set. -/
theorem o1ann_allArm_placed (D : ExtMetric (Space d)) (c₀ q : Fin d → ℚ) (m : ℕ) {ρ : ℚ}
    (hρ : 0 < ρ) {C : ℝ≥0} (hC : 0 < C)
    (hG : CodeGood (fun x y => D (x, y))
      (o1annAff (HigherDimLFPP.ratPt c₀) (ρ : ℝ) (by exact_mod_cast hρ.ne') '' stdWork q m)
      (o1annAff (HigherDimLFPP.ratPt c₀) (ρ : ℝ) (by exact_mod_cast hρ.ne') '' stdWork q m)
      (o1annCube c₀ ρ hρ (dcube q m aI)) (o1annCube c₀ ρ hρ (dcube q m aO)) C) :
    S15.AllArmAnnulus D
      (o1annAff (HigherDimLFPP.ratPt c₀) (ρ : ℝ) (by exact_mod_cast hρ.ne') '' (dcube q m aI).openSet)
      (o1annAff (HigherDimLFPP.ratPt c₀) (ρ : ℝ) (by exact_mod_cast hρ.ne') '' (dcube q m aO).openSet)
      (o1annAff (HigherDimLFPP.ratPt c₀) (ρ : ℝ) (by exact_mod_cast hρ.ne') '' stdWork q m) univ
      (2 * (C : ℝ)) := by
  set ψ := o1annAff (HigherDimLFPP.ratPt c₀) (ρ : ℝ) (by exact_mod_cast hρ.ne') with hψ
  have hIo := o1ann_aff_preimage_open c₀ hρ (dcube q m aI)
  have hOo := o1ann_aff_preimage_open c₀ hρ (dcube q m aO)
  have hOc := o1ann_aff_preimage_closed c₀ hρ (dcube q m aO)
  rw [← hψ] at hIo hOo hOc
  have himg : ∀ (A : RationalCube d) (B : Set (Space d)), ψ ⁻¹' A.openSet = B →
      A.openSet = ψ '' B := by
    intro A B hAB
    rw [← hAB, ψ.image_preimage]
  refine t18o10_allArm_of_codeGoodL D hC ?_ ?_ (subset_univ _) ?_ ?_ hG
  · rw [himg _ _ hIo, himg _ _ hOo, ← ψ.image_closure]
    exact image_mono (dcube_closure_subset q m (by norm_num [aI, aO]))
  · intro x hx
    refine ⟨ψ.symm x, t12ls_band_subset_work q m ?_, ψ.apply_symm_apply x⟩
    show ψ.symm x ∈ (dcube q m aO).closedSet \ (dcube q m aI).openSet
    rw [← hOc, ← hIo]
    simp only [S11.B_band, Set.mem_sdiff, mem_preimage, ψ.apply_symm_apply] at hx ⊢
    exact hx
  · rw [himg _ _ hIo]
  · rw [himg _ _ hOo]

/-! ## §4. The failure tail at every rational centre and scale -/

/-- **The placed standard-template code event, uniformly in centre and scale**: for a canonical rule with a
rescaling profile, one constant `C` such that at every site `(q, m)`, every rational centre `c₀` and every
rational scale `ρ`, the placed event fails with probability `≤ qq`. -/
theorem o1ann_codeTail (p : Parameters) (hQ : 0 < Q p) {E : Rule p} (hE : Canonical p E)
    {c : ℝ → ℝ} (hc : I11RescalingProfile p E c) {qq : ℝ} (hqq : 0 < qq) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (q : Fin p.d → ℚ) (m : ℕ) (c₀ : Fin p.d → ℚ) (ρ : ℚ) (hρ : 0 < ρ),
      i11Law p {h | ¬ CodeGood (fun x y => (E h).toExtMetric (x, y))
        (o1annAff (HigherDimLFPP.ratPt c₀) (ρ : ℝ) (by exact_mod_cast hρ.ne') '' stdWork q m)
        (o1annAff (HigherDimLFPP.ratPt c₀) (ρ : ℝ) (by exact_mod_cast hρ.ne') '' stdWork q m)
        (o1annCube c₀ ρ hρ (dcube q m aI)) (o1annCube c₀ ρ hρ (dcube q m aO)) C} ≤
        ENNReal.ofReal qq := by
  have hs : S11.S11StdCappedInput p := S11.t08vu_stdCappedInput hQ (s09_uniformEstimates_holds p hQ)
  obtain ⟨γ, hγ⟩ := hs.stdT
  have H := S01.s09_xferS11InputsA_holds p hQ hs
  obtain ⟨C₀, s₁, hs₁, hsmall⟩ := t12ls_std_actual_small p hγ.toStd qq hqq
  refine ⟨max C₀ 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun q m c₀ ρ hρ => ?_⟩
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  set v : Space p.d := HigherDimLFPP.ratPt c₀ with hv
  set ψ := o1annAff v (ρ : ℝ) (by exact_mod_cast hρ.ne') with hψ
  obtain ⟨hcr, E', hE'c, -, hid⟩ := hc ρ hρ'
  set T : Distribution p.d → Distribution p.d := fun h => s19NormalizedDilation p ρ (tlShift v h)
    with hT
  have hTm : Measurable T :=
    (s19_measurable_normalizedDilation p ρ).comp (tl_measurable_shift v)
  have hmapT : (i11Law p).map T = i11Law p := by
    rw [show T = s19NormalizedDilation p ρ ∘ tlShift v from rfl,
      ← Measure.map_map (s19_measurable_normalizedDilation p ρ) (tl_measurable_shift v)]
    change ((HigherDimLQGMetric.normLGFLaw p.d).map (tlShift v)).map _ = _
    rw [tl_map_shift p v, s19_map_normalizedDilation p hρ']
  set S : Set (Distribution p.d) := {g | ¬ CodeGood (fun x y => (E' g).toExtMetric (x, y))
    (stdWork q m) (stdWork q m) (dcube q m aI) (dcube q m aO) (max C₀ 1)} with hS
  have hSle : i11Law p S ≤ ENNReal.ofReal qq :=
    t12ls_prob p H hE'c q m hs₁ hqq.le (fun ε hε => hsmall ε m q hε) (dcube q m aI) (dcube q m aO)
      (dcube_closure_subset q m (by norm_num [aI, S11.stdA0]))
      (dcube_closure_subset q m (by norm_num [aO, S11.stdB0])) (le_max_left _ _)
  have hidT : ∀ᵐ h ∂i11Law p, ∀ x y : Space p.d,
      E (tlShift v h) ((ρ : ℝ) • x, (ρ : ℝ) • y) = ENNReal.ofReal (c ρ) *
        (ENNReal.ofReal (Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg (tlShift v h) ρ 0)) *
          E' (s19NormalizedDilation p ρ (tlShift v h)) (x, y)) := by
    have h1 : ∀ᵐ g ∂(i11Law p).map (tlShift v), ∀ x y : Space p.d,
        E g ((ρ : ℝ) • x, (ρ : ℝ) • y) = ENNReal.ofReal (c ρ) *
          (ENNReal.ofReal (Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g ρ 0)) *
            E' (s19NormalizedDilation p ρ g) (x, y)) := by
      change ∀ᵐ g ∂(HigherDimLQGMetric.normLGFLaw p.d).map (tlShift v), _
      rw [tl_map_shift p v]
      exact hid
    exact ae_of_ae_map (tl_measurable_shift v).aemeasurable h1
  have hsub : ∀ᵐ h ∂i11Law p, h ∈ {h | ¬ CodeGood (fun x y => (E h).toExtMetric (x, y))
        (ψ '' stdWork q m) (ψ '' stdWork q m)
        (o1annCube c₀ ρ hρ (dcube q m aI)) (o1annCube c₀ ρ hρ (dcube q m aO)) (max C₀ 1)} →
      h ∈ T ⁻¹' S := by
    filter_upwards [tl_canonical_shift p hE v, hidT] with h hsh hpr
    intro hbad hgood
    apply hbad
    set σ : ℝ := Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h 1 v) *
      (c ρ * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg (tlShift v h) ρ 0)) with hσ
    have hσ0 : 0 < σ := mul_pos (Real.exp_pos _) (mul_pos hcr (Real.exp_pos _))
    have hD : ∀ x y, (E h).toExtMetric (ψ x, ψ y) =
        ENNReal.ofReal σ * (E' (T h)).toExtMetric (x, y) := by
      intro x y
      have e1 := hsh ((ρ : ℝ) • x) ((ρ : ℝ) • y)
      have e2 := hpr x y
      change E h (v + (ρ : ℝ) • x, v + (ρ : ℝ) • y) = _
      rw [add_comm v, add_comm v, e1, e2, hσ, ENNReal.ofReal_mul (Real.exp_pos _).le,
        ENNReal.ofReal_mul hcr.le]
      simp only [mul_assoc]
      rfl
    rw [o1ann_codeGood_sim (E h).toExtMetric (E' (T h)).toExtMetric ψ hσ0 hD _ _
      (o1ann_aff_preimage_open c₀ hρ (dcube q m aI)) (o1ann_aff_preimage_open c₀ hρ (dcube q m aO))
      (o1ann_aff_preimage_closed c₀ hρ (dcube q m aO)), ψ.preimage_image]
    simpa only [hS, mem_ofPred_eq, not_not] using hgood
  calc _ ≤ i11Law p (T ⁻¹' S) := measure_mono_ae hsub
    _ ≤ (i11Law p).map T S := Measure.le_map_apply hTm.aemeasurable S
    _ = i11Law p S := by rw [hmapT]
    _ ≤ ENNReal.ofReal qq := hSle

end PositiveQMetric

#print axioms PositiveQMetric.o1ann_codeGood_sim
#print axioms PositiveQMetric.o1ann_aff_preimage_open
#print axioms PositiveQMetric.o1ann_allArm_placed
#print axioms PositiveQMetric.o1ann_codeTail
