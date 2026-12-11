import PositiveQMetric.S19.ShellMeshAdapter
import PositiveQMetric.S19.B2_Lemma1337

/-!
# SV-19.13 in the actual coordinates of Lemma 13.37

`ShellMeshAdapter.lean` proves the two SV-19.13 inputs for the hollow-shell mesh in
normalized coordinates (centre `0`, radii `r_j`). The assembled Lemma 13.37 of the
backward workers (`S19.lemma13_37_full`, PR-SV-19-B2) consumes them in actual
coordinates `x = z + ρ y`, with its own shells `S19.b2Shell z R` and arms
`S19.b2ShellArm z R` (`R_j = ρ r_j`), patch arms given by measurable code sets, and
also asks for the location input `SV19_13MeshCentersInput`.

This module transports the mesh by the affine homeomorphism `y ↦ z + ρ y`
(`s19_shellGeometry_transport`), weakens the arm class and strengthens the patch arm to
the coded form (`s19_shellGeometry_weaken`), proves the code sets closed, hence
measurable, and proves the centre bound. The result `s19_lemma13_37_of_shellMesh` is
`lemma13_37_full` with every SV-19.13 hypothesis discharged.

No B or B2 file is edited; their definitions are only imported.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open HigherDimLQGMetric.DGZ (linfDist)
open scoped ENNReal

namespace PositiveQMetric

/-! ### Generic transport and weakening of the SV-19.13 geometry -/

section Generic

variable {X κ : Type*} [TopologicalSpace X] {V : ℕ → Finset κ} {G : ℕ → SimpleGraph κ}
  {Ed : ℕ → Finset (Sym2 κ)}

/-- Weakening: shells may be rewritten, the arm class may shrink to continuous arms of the
old class, and the patch arm may grow on continuous sub-arms. -/
theorem s19_shellGeometry_weaken {S S' : ℕ → Set X}
    {IsArm IsArm' : ℕ → (ℝ → X) → ℝ → ℝ → Prop} {u u' : ℕ → κ → X}
    {buf : ℕ → κ → Set X} {PatchArm PatchArm' : ℕ → κ → (ℝ → X) → ℝ → ℝ → Prop}
    {box : ℕ → Sym2 κ → Set X}
    (h : S19.SV19_13ShellGeometryInput S IsArm V u u' buf PatchArm G Ed box)
    (hS : ∀ j, S j = S' j)
    (hArm : ∀ j A a b, IsArm' j A a b → IsArm j A a b ∧ ContinuousOn A (Icc a b))
    (hPatch : ∀ j v A a b, ContinuousOn A (Icc a b) → PatchArm j v A a b →
      PatchArm' j v A a b) :
    S19.SV19_13ShellGeometryInput S' IsArm' V u u' buf PatchArm' G Ed box := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨fun j A a b hA => h1 j A a b (hArm j A a b hA).1, fun j v hv => ?_,
    fun j A a b hA => ?_, ?_, h5, h6, fun j v w hvw => ?_, h8⟩
  · rw [← hS j]; exact h2 j v hv
  · obtain ⟨hA, hc⟩ := hArm j A a b hA
    obtain ⟨v, hv, a', b', ha, hab, hb, hP⟩ := h3 j A a b hA
    exact ⟨v, hv, a', b', ha, hab, hb, hPatch j v A a' b' (hc.mono (Icc_subset_Icc ha hb)) hP⟩
  · intro j v hv γ c₀ c₁ hc hγ h0 h1' hmaps
    obtain ⟨c₀', c₁', ha, hab, hb, hP⟩ := h4 j v hv γ c₀ c₁ hc hγ h0 h1' hmaps
    exact ⟨c₀', c₁', ha, hab, hb, hPatch j v γ c₀' c₁' (hγ.mono (Icc_subset_Icc ha hb)) hP⟩
  · rw [← hS j]; exact h7 j v w hvw

/-- Transport of the SV-19.13 geometry by a homeomorphism `φ`: sets are mapped by `φ`,
points by `φ`, and arms are tested after pulling back by `φ⁻¹`. -/
theorem s19_shellGeometry_transport (φ : X ≃ₜ X) {S : ℕ → Set X}
    {IsArm : ℕ → (ℝ → X) → ℝ → ℝ → Prop} {u u' : ℕ → κ → X}
    {buf : ℕ → κ → Set X} {PatchArm : ℕ → κ → (ℝ → X) → ℝ → ℝ → Prop}
    {box : ℕ → Sym2 κ → Set X}
    (h : S19.SV19_13ShellGeometryInput S IsArm V u u' buf PatchArm G Ed box) :
    S19.SV19_13ShellGeometryInput (fun j => φ '' S j) (fun j A a b => IsArm j (φ.symm ∘ A) a b)
      V (fun j v => φ (u j v)) (fun j v => φ (u' j v)) (fun j v => φ '' buf j v)
      (fun j v A a b => PatchArm j v (φ.symm ∘ A) a b) G Ed (fun j e => φ '' box j e) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨?_, ?_, fun j A a b hA => h3 j _ a b hA, ?_, h5, h6, ?_, ?_⟩
  · intro j A a b hA heq
    exact h1 j _ a b hA (by simp only [Function.comp_apply, heq])
  · intro j v hv
    exact ⟨image_mono (h2 j v hv).1, (h2 j v hv).2.image φ.continuous⟩
  · intro j v hv γ c₀ c₁ hc hγ h0 h1' hmaps
    refine h4 j v hv (φ.symm ∘ γ) c₀ c₁ hc (φ.symm.continuous.comp_continuousOn hγ)
      (by simp only [Function.comp_apply, h0, Homeomorph.symm_apply_apply])
      (by simp only [Function.comp_apply, h1', Homeomorph.symm_apply_apply]) ?_
    intro t ht
    obtain ⟨y, hy, hyt⟩ := hmaps ht
    simp only [Function.comp_apply]
    rw [← hyt, Homeomorph.symm_apply_apply]
    exact hy
  · intro j v w hvw
    obtain ⟨hb, hu, hw⟩ := h7 j v w hvw
    exact ⟨image_mono hb, mem_image_of_mem _ hu, mem_image_of_mem _ hw⟩
  · intro j e he
    exact (h8 j e he).image φ.continuous

end Generic

/-! ### The affine change to actual coordinates -/

section Affine

variable {d : ℕ}

/-- The affine homeomorphism `y ↦ z + ρ y`. -/
def s19Aff (z : Space d) {ρ : ℝ} (hρ : ρ ≠ 0) : Space d ≃ₜ Space d :=
  (Homeomorph.smulOfNeZero ρ hρ).trans (Homeomorph.addLeft z)

theorem s19Aff_apply (z : Space d) {ρ : ℝ} (hρ : ρ ≠ 0) (y : Space d) :
    s19Aff z hρ y = z + ρ • y := rfl

theorem s19_linfDist_aff (z : Space d) {ρ : ℝ} (hρ : ρ ≠ 0) (c y : Space d) :
    linfDist (s19Aff z hρ c) (s19Aff z hρ y) = |ρ| * linfDist c y := by
  rw [s19Aff_apply, s19Aff_apply, s19_linfDist_eq, s19_linfDist_eq, add_sub_add_left_eq_sub,
    ← smul_sub, WithLp.ofLp_smul, norm_smul, Real.norm_eq_abs]

theorem s19_linfDist_aff_symm (z : Space d) {ρ : ℝ} (hρ : 0 < ρ) (c x : Space d) :
    linfDist (s19Aff z hρ.ne' c) x = ρ * linfDist c ((s19Aff z hρ.ne').symm x) := by
  conv_lhs => rw [← (s19Aff z hρ.ne').apply_symm_apply x]
  rw [s19_linfDist_aff, abs_of_pos hρ]

theorem s19Aff_zero (z : Space d) {ρ : ℝ} (hρ : ρ ≠ 0) : s19Aff z hρ 0 = z := by
  rw [s19Aff_apply, smul_zero, add_zero]

theorem s19_linfDist_center_symm (z : Space d) {ρ : ℝ} (hρ : 0 < ρ) (x : Space d) :
    linfDist z x = ρ * linfDist 0 ((s19Aff z hρ.ne').symm x) := by
  rw [← s19_linfDist_aff_symm z hρ 0 x, s19Aff_zero]

end Affine

/-! ### The coded patch arms and the actual-coordinate geometry -/

section Actual

variable {d : ℕ} (z : Space d) {ρ : ℝ} (hρ : 0 < ρ) (M : ℕ → S19ShellMeshData)

/-- Codes of the actual patch-annulus crossings: `ρη_j ≤ |x − (z+ρ p)|_∞ ≤ 2ρη_j`
throughout, from one boundary to the other in either direction. -/
def s19PatchCodes (j : ℕ) (n : Fin d → ℤ) : Set C(unitInterval, Space d) :=
  {γ | ((linfDist (s19Aff z hρ.ne' ((M j).anchor n)) (γ 0) = ρ * (M j).η ∧
        linfDist (s19Aff z hρ.ne' ((M j).anchor n)) (γ 1) = 2 * (ρ * (M j).η)) ∨
      (linfDist (s19Aff z hρ.ne' ((M j).anchor n)) (γ 0) = 2 * (ρ * (M j).η) ∧
        linfDist (s19Aff z hρ.ne' ((M j).anchor n)) (γ 1) = ρ * (M j).η)) ∧
    ∀ t, ρ * (M j).η ≤ linfDist (s19Aff z hρ.ne' ((M j).anchor n)) (γ t) ∧
      linfDist (s19Aff z hρ.ne' ((M j).anchor n)) (γ t) ≤ 2 * (ρ * (M j).η)}

theorem s19_isClosed_patchCodes (j : ℕ) (n : Fin d → ℤ) :
    IsClosed (s19PatchCodes z hρ M j n) := by
  set c := s19Aff z hρ.ne' ((M j).anchor n)
  have hev : ∀ t : unitInterval,
      Continuous (fun γ : C(unitInterval, Space d) => linfDist c (γ t)) := fun t =>
    (HigherDimLQGMetric.DGZ.continuous_linfDist c).comp (continuous_eval_const t)
  refine IsClosed.inter (IsClosed.union ?_ ?_) ?_
  · exact (isClosed_eq (hev 0) continuous_const).inter (isClosed_eq (hev 1) continuous_const)
  · exact (isClosed_eq (hev 0) continuous_const).inter (isClosed_eq (hev 1) continuous_const)
  · have hcl : IsClosed (⋂ t : unitInterval, {γ : C(unitInterval, Space d) |
        ρ * (M j).η ≤ linfDist c (γ t) ∧ linfDist c (γ t) ≤ 2 * (ρ * (M j).η)}) :=
      isClosed_iInter fun t =>
        (isClosed_le continuous_const (hev t)).inter (isClosed_le (hev t) continuous_const)
    have e : {γ : C(unitInterval, Space d) | ∀ t : unitInterval,
        ρ * (M j).η ≤ linfDist c (γ t) ∧ linfDist c (γ t) ≤ 2 * (ρ * (M j).η)} =
        ⋂ t : unitInterval, {γ : C(unitInterval, Space d) |
          ρ * (M j).η ≤ linfDist c (γ t) ∧ linfDist c (γ t) ≤ 2 * (ρ * (M j).η)} := by
      ext γ
      simp only [mem_ofPred_eq, mem_iInter]
    rw [← e] at hcl
    exact hcl

theorem s19_measurableSet_patchCodes (j : ℕ) (n : Fin d → ℤ) :
    MeasurableSet (s19PatchCodes z hρ M j n) :=
  (s19_isClosed_patchCodes z hρ M j n).measurableSet

/-- Pulled-back patch arms of `ShellMeshAdapter` are coded actual patch arms. -/
theorem s19_codeArm_of_patchArm (j : ℕ) (n : Fin d → ℤ) {A : ℝ → Space d} {a b : ℝ}
    (hc : ContinuousOn A (Icc a b))
    (hP : s19FamPatchArm M j n ((s19Aff z hρ.ne').symm ∘ A) a b) :
    S19.codeArm (s19PatchCodes z hρ M j n) A a b := by
  obtain ⟨hab, hend, hbd⟩ := hP
  have hη := (M j).η_pos
  have hrw : ∀ x, linfDist (s19Aff z hρ.ne' ((M j).anchor n)) x =
      ρ * linfDist ((M j).anchor n) ((s19Aff z hρ.ne').symm x) := fun x =>
    s19_linfDist_aff_symm z hρ _ x
  have hlt : a < b := by
    rcases eq_or_lt_of_le hab with h | h
    · exfalso
      subst h
      rcases hend with h | h <;> · rw [h.1] at h; linarith [h.2]
    · exact h
  refine ⟨hlt, hc, ?_⟩
  have hmem : ∀ t : unitInterval, a + (t : ℝ) * (b - a) ∈ Icc a b := fun t =>
    ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩
  have hcode : ∀ t : unitInterval, S19.affCode A hlt.le hc t = A (a + (t : ℝ) * (b - a)) :=
    fun _ => rfl
  have h0 : S19.affCode A hlt.le hc 0 = A a := by rw [hcode]; simp
  have h1 : S19.affCode A hlt.le hc 1 = A b := by rw [hcode]; simp
  refine ⟨?_, fun t => ?_⟩
  · rw [h0, h1, hrw, hrw]
    simp only [Function.comp_apply] at hend
    rcases hend with h | h
    · exact Or.inl ⟨by rw [h.1], by rw [h.2]; ring⟩
    · exact Or.inr ⟨by rw [h.1]; ring, by rw [h.2]⟩
  · rw [hcode, hrw]
    obtain ⟨hl, hu⟩ := hbd _ (hmem t)
    simp only [Function.comp_apply] at hl hu
    constructor
    · exact mul_le_mul_of_nonneg_left hl hρ.le
    · calc ρ * linfDist ((M j).anchor n) ((s19Aff z hρ.ne').symm (A (a + (t : ℝ) * (b - a))))
          ≤ ρ * (2 * (M j).η) := mul_le_mul_of_nonneg_left hu hρ.le
        _ = 2 * (ρ * (M j).η) := by ring

/-- Actual arms of B2's shells are pulled-back arms of the normalized shells. -/
theorem s19_famArm_of_b2ShellArm (r : ℕ → ℝ) (hM : ∀ j, (M j).r₁ = r j ∧ (M j).r₂ = r (j + 1))
    (j : ℕ) {A : ℝ → Space d} {a b : ℝ}
    (hA : S19.b2ShellArm z (fun j => ρ * r j) j A a b) :
    s19FamArm M j ((s19Aff z hρ.ne').symm ∘ A) a b ∧ ContinuousOn A (Icc a b) := by
  obtain ⟨hab, hc, -, hend⟩ := hA
  have hrw : ∀ x, linfDist z x = ρ * linfDist 0 ((s19Aff z hρ.ne').symm x) := fun x =>
    s19_linfDist_center_symm z hρ x
  refine ⟨⟨hab.le, (s19Aff z hρ.ne').symm.continuous.comp_continuousOn hc, ?_⟩, hc⟩
  simp only [Function.comp_apply]
  rw [(hM j).1, (hM j).2]
  rw [hrw, hrw] at hend
  rcases hend with h | h
  · right
    exact ⟨(mul_left_cancel₀ hρ.ne' h.1).ge, (mul_left_cancel₀ hρ.ne' h.2).le⟩
  · left
    exact ⟨(mul_left_cancel₀ hρ.ne' h.1).le, (mul_left_cancel₀ hρ.ne' h.2).ge⟩

/-- The normalized shells are carried onto B2's shells. -/
theorem s19_image_famS (r : ℕ → ℝ) (hM : ∀ j, (M j).r₁ = r j ∧ (M j).r₂ = r (j + 1)) (j : ℕ) :
    s19Aff z hρ.ne' '' s19FamS (d := d) M j = S19.b2Shell z (fun j => ρ * r j) j := by
  rw [Homeomorph.image_eq_preimage_symm]
  ext x
  simp only [mem_preimage, s19FamS, S19.b2Shell, mem_ofPred_eq, (hM j).1, (hM j).2]
  rw [s19_linfDist_center_symm z hρ x, mul_lt_mul_iff_right₀ hρ, mul_lt_mul_iff_right₀ hρ]

/-- **SV-19.13 in the exact form consumed by `lemma13_37_full`.** -/
theorem s19_b2_shellGeometryInput (hd : 2 ≤ d) (r : ℕ → ℝ)
    (hM : ∀ j, (M j).r₁ = r j ∧ (M j).r₂ = r (j + 1)) :
    S19.SV19_13ShellGeometryInput (S19.b2Shell z (fun j => ρ * r j))
      (S19.b2ShellArm z (fun j => ρ * r j)) (s19FamV (d := d) M)
      (fun j v => s19Aff z hρ.ne' (s19FamU M j v)) (fun j v => s19Aff z hρ.ne' (s19FamU' M j v))
      (fun j v => s19Aff z hρ.ne' '' s19FamBuf M j v)
      (fun j v => S19.codeArm (s19PatchCodes z hρ M j v)) (s19FamG (d := d) M)
      (s19FamEd (d := d) M) (fun j e => s19Aff z hρ.ne' '' s19FamBox M j e) :=
  s19_shellGeometry_weaken (s19_shellGeometry_transport (s19Aff z hρ.ne')
      (s19_shellGeometryInput M hd))
    (s19_image_famS z hρ M r hM)
    (fun j _ _ _ hA => s19_famArm_of_b2ShellArm z hρ M r hM j hA)
    (fun j v _ _ _ hc hP => s19_codeArm_of_patchArm z hρ M j v hc hP)

end Actual

/-! ### Mesh centres -/

section Centers

variable {d : ℕ}

/-- The centre of an edge box: the midpoint `(p + p')/2` of its two anchors. -/
def s19EdgeMid (M : S19ShellMeshData) (e : Sym2 (Fin d → ℤ)) : Space d :=
  Sym2.lift ⟨fun n n' => (1 / 2 : ℝ) • (M.anchor n + M.anchor n'),
    fun n n' => by simp only [add_comm]⟩ e

/-- Actual centres: `z + ρ p` for the patch at the anchor `p`, and `z + ρ (p+p')/2` for the
edge `{p,p'}`. -/
def s19Centers (z : Space d) {ρ : ℝ} (hρ : ρ ≠ 0) (M : ℕ → S19ShellMeshData) (j : ℕ) :
    (Fin d → ℤ) ⊕ Sym2 (Fin d → ℤ) → Space d
  | .inl n => s19Aff z hρ ((M j).anchor n)
  | .inr e => s19Aff z hρ (s19EdgeMid (M j) e)

theorem s19_norm_le_linf (v : Space d) : ‖v‖ ≤ Real.sqrt d * linfDist 0 v := by
  rw [EuclideanSpace.norm_eq, s19_linfDist_eq, sub_zero]
  set m := ‖(WithLp.ofLp v : Fin d → ℝ)‖ with hm
  have h : ∀ i, ‖v i‖ ≤ m := fun i => norm_le_pi_norm (WithLp.ofLp v) i
  calc Real.sqrt (∑ i, ‖v i‖ ^ 2) ≤ Real.sqrt (∑ _i : Fin d, m ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
          pow_le_pow_left₀ (norm_nonneg _) (h i) 2)
    _ = Real.sqrt d * m := by
        have hm0 : 0 ≤ m := norm_nonneg _
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hm0]

theorem s19_norm_anchor_le (M : S19ShellMeshData) {n : Fin d → ℤ} (hn : n ∈ s19Layer d M.K) :
    ‖M.anchor n‖ ≤ Real.sqrt d * M.r₂ := by
  refine (s19_norm_le_linf _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  have hp := s19_linfDist_gridPt M.η_pos.le hn
  unfold S19ShellMeshData.anchor
  rw [hp]
  have := M.Kη_le; have := M.gap; have := M.η_pos
  unfold S19ShellMeshData.mid at *
  linarith

theorem s19_norm_aff_sub (z : Space d) {ρ : ℝ} (hρ : 0 < ρ) (x : Space d) :
    ‖s19Aff z hρ.ne' x - z‖ = ρ * ‖x‖ := by
  rw [s19Aff_apply, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]

/-- **SV-19.13, location part**: every actual mesh centre is within `√d R ρ` of `z`. -/
theorem s19_meshCentersInput (z : Space d) {ρ : ℝ} (hρ : 0 < ρ) (M : ℕ → S19ShellMeshData)
    {Rb : ℝ} (hRb : ∀ j, (M j).r₂ ≤ Rb) :
    S19.SV19_13MeshCentersInput
      (fun j => (s19FamV (d := d) M j).disjSum (s19FamEd (d := d) M j))
      (s19Centers z hρ.ne' M) z ρ (Real.sqrt d * Rb) := by
  have hRb0 : 0 ≤ Rb := by
    have := (M 0).r₁_pos; have := (M 0).gap; have := (M 0).η_pos; have := hRb 0; linarith
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) hRb0, fun j i hi => ?_⟩
  have hanc : ∀ n ∈ s19FamV (d := d) M j, ‖(M j).anchor n‖ ≤ Real.sqrt d * Rb := fun n hn =>
    (s19_norm_anchor_le (M j) hn).trans
      (mul_le_mul_of_nonneg_left (hRb j) (Real.sqrt_nonneg _))
  rcases i with n | e
  · rw [Finset.inl_mem_disjSum] at hi
    show ‖s19Aff z hρ.ne' ((M j).anchor n) - z‖ ≤ _
    rw [s19_norm_aff_sub z hρ]
    calc ρ * ‖(M j).anchor n‖ ≤ ρ * (Real.sqrt d * Rb) :=
          mul_le_mul_of_nonneg_left (hanc n hi) hρ.le
      _ = Real.sqrt d * Rb * ρ := by ring
  · rw [Finset.inr_mem_disjSum] at hi
    show ‖s19Aff z hρ.ne' (s19EdgeMid (M j) e) - z‖ ≤ _
    rw [s19_norm_aff_sub z hρ]
    unfold s19FamEd at hi
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product] at hi
    obtain ⟨⟨v, w⟩, ⟨⟨hv, hw⟩, -⟩, rfl⟩ := hi
    have hmid : ‖s19EdgeMid (M j) s(v, w)‖ ≤ Real.sqrt d * Rb := by
      show ‖(1 / 2 : ℝ) • ((M j).anchor v + (M j).anchor w)‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have := norm_add_le ((M j).anchor v) ((M j).anchor w)
      have := hanc v hv; have := hanc w hw
      linarith
    calc ρ * ‖s19EdgeMid (M j) s(v, w)‖ ≤ ρ * (Real.sqrt d * Rb) :=
          mul_le_mul_of_nonneg_left hmid hρ.le
      _ = Real.sqrt d * Rb * ρ := by ring

end Centers

/-! ### Lemma 13.37 with every SV-19.13 hypothesis discharged -/

section Assembled

variable {d : ℕ} (r : ℕ → ℝ) {a Rb : ℝ} (n₀ : ℕ) (hr0 : 0 < r 0) (hmono : Monotone r)
  (hRb : ∀ j, r j ≤ Rb) (hgap : ∀ j, a * (1 / 2 : ℝ) ^ j ≤ r (j + 1) - r j)
  (hn₀ : 16 * (1 / 2 : ℝ) ^ n₀ ≤ a)

include hgap hn₀ in
theorem s19_family_strictMono {ρ : ℝ} (hρ : 0 < ρ) : StrictMono (fun j => ρ * r j) := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  have ha : 0 < a := lt_of_lt_of_le (by positivity) hn₀
  have := hgap j
  have : 0 < a * (1 / 2 : ℝ) ^ j := by positivity
  exact mul_lt_mul_of_pos_left (by linarith) hρ

include hRb in
theorem s19_family_lt_sup {ρ : ℝ} (hρ : 0 < ρ) (j : ℕ) : ρ * r j < ρ * (Rb + 1) :=
  mul_lt_mul_of_pos_left (by linarith [hRb j]) hρ

theorem s19_familyDelta_pos (j : ℕ) (i : (Fin d → ℤ) ⊕ Sym2 (Fin d → ℤ)) :
    0 < s19FamDelta (d := d) r n₀ hr0 hmono hgap hn₀ j i := by
  have := (s19FamilyMesh r n₀ hr0 hmono hgap hn₀ j).η_pos
  rcases i with _ | _
  · exact this
  · show 0 < 2 * _
    positivity

include hRb in
/-- **Lemma 13.37 (SV-19.13–SV-19.20 assembled) for the hollow-shell mesh.** This is
`S19.lemma13_37_full` instantiated with the SV-19.13 mesh of `ShellMesh.lean` in actual
coordinates: shells `R_j = ρ r_j`, `R_∞ = ρ (R+1)`, anchors `z + ρ η_j n`, coded
patch-annulus crossings, king-move anchor graph, edge boxes, scales `η_j`/`2η_j`, centres
`z + ρ p`/`z + ρ (p+p')/2`. Its geometry, mesh-count/scale, centre and code-measurability
hypotheses are all proved here; the remaining hypotheses are those of other sections
(U8 = SV-14.21, U3 = SV-12.18/.21, (13.1) = SV-13.2, SV-13.3) for these concrete objects. -/
theorem s19_lemma13_37_of_shellMesh (hd : 3 ≤ d) {Ω L : Type*}
    [MeasurableSpace Ω] [TopologicalSpace L] [PolishSpace L]
    [MeasurableSpace L] [BorelSpace L] (P : Measure Ω) [IsProbabilityMeasure P]
    {h : Ω → Distribution d} (hh : HigherDimLQGMetric.IsWholeSpaceLGF h P)
    (D E : Ω → ExtMetric (Space d)) {C : ℝ} (hU8 : S19.U8ComparisonInput P D E C)
    (loc : Ω → L) (Rl : L → ExtMetric (Space d)) (hU3 : S19.U3LocalReconstructionInput loc Rl E)
    {ξ Q : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (z : Space d) {ρ : ℝ} (hρ : 0 < ρ)
    (Y : ℕ × (Fin d → ℤ) → ℝ → Ω → ℝ≥0∞)
    (hcore : S19.SV13_2CoreConnectionInput P E
      (s19FamV (d := d) (s19FamilyMesh r n₀ hr0 hmono hgap hn₀))
      (fun j v => s19Aff z hρ.ne' '' s19FamBuf (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j v)
      (fun j v => S19.codeArm (s19PatchCodes z hρ (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j v))
      (fun j v ω => S19.fieldUnit ξ Q (h ω)
        (ρ * s19FamDelta (d := d) r n₀ hr0 hmono hgap hn₀ j (Sum.inl v))
        (s19Centers z hρ.ne' (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j (Sum.inl v))) Y)
    (hpt : S19.SV13_3PointMomentInput P E
      (s19FamV (d := d) (s19FamilyMesh r n₀ hr0 hmono hgap hn₀))
      (s19FamEd (d := d) (s19FamilyMesh r n₀ hr0 hmono hgap hn₀))
      (fun j v => s19Aff z hρ.ne' '' s19FamBuf (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j v)
      (fun j v => s19Aff z hρ.ne' (s19FamU (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j v))
      (fun j v => s19Aff z hρ.ne' (s19FamU' (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j v))
      (fun j e => s19Aff z hρ.ne' '' s19FamBox (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j e)
      (fun j v ω => S19.fieldUnit ξ Q (h ω)
        (ρ * s19FamDelta (d := d) r n₀ hr0 hmono hgap hn₀ j (Sum.inl v))
        (s19Centers z hρ.ne' (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j (Sum.inl v)))
      (fun j e ω => S19.fieldUnit ξ Q (h ω)
        (ρ * s19FamDelta (d := d) r n₀ hr0 hmono hgap hn₀ j (Sum.inr e))
        (s19Centers z hρ.ne' (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j (Sum.inr e))))
    {c : ℝ} (hc : 0 < c) :
    ∃ p B ε : ℝ, 0 < p ∧ p ≤ 1 ∧ 0 ≤ B ∧ 0 < ε ∧ (ε / (c + ε)) ^ p * Real.exp B < 1 ∧
      let Hj := S19.b2ShellCost E h ξ Q z ρ
        (s19FamV (d := d) (s19FamilyMesh r n₀ hr0 hmono hgap hn₀))
        (s19FamEd (d := d) (s19FamilyMesh r n₀ hr0 hmono hgap hn₀))
        (fun j v => s19Aff z hρ.ne' (s19FamU (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j v))
        (fun j v => s19Aff z hρ.ne' '' s19FamBuf (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j v)
        (s19PatchCodes z hρ (s19FamilyMesh r n₀ hr0 hmono hgap hn₀))
        (fun j e => s19Aff z hρ.ne' '' s19FamBox (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j e)
        (s19FamDelta (d := d) r n₀ hr0 hmono hgap hn₀)
        (s19Centers z hρ.ne' (s19FamilyMesh r n₀ hr0 hmono hgap hn₀)) (ε / (2 * C))
      let Hs := S19.b2Discounted (ε / (c + ε)) Hj
      (∀ j, AEMeasurable (Hj j) P) ∧
      (∃ Kε : ℝ≥0∞, Kε < ∞ ∧ ∀ j : ℕ,
        (∫⁻ ω, Hj j ω ^ p ∂P) ≤ Kε * ENNReal.ofReal (Real.exp (B * (j : ℝ)))) ∧
      AEMeasurable Hs P ∧ (∫⁻ ω, Hs ω ^ p ∂P) < ∞ ∧
      ∀ᵐ ω ∂P, Hs ω < ∞ ∧
        S19.B2ShellConnectors (D ω) (E ω) z (fun j => ρ * r j) ε
          (S19.fieldUnit ξ Q (h ω) ρ z) (fun j => Hj j ω) ∧
        S19.B2RestorationAt (D ω) (E ω) z (fun j => ρ * r j) (ρ * (Rb + 1)) c ε (Hs ω)
          (S19.fieldUnit ξ Q (h ω) ρ z) ∧
        S19.B2SpanCapAt (D ω) (E ω) z (fun j => ρ * r j) (ρ * (Rb + 1)) c ε (Hs ω)
          (S19.fieldUnit ξ Q (h ω) ρ z) := by
  set M := s19FamilyMesh r n₀ hr0 hmono hgap hn₀ with hMdef
  have hM : ∀ j, (M j).r₁ = r j ∧ (M j).r₂ = r (j + 1) := fun _ => ⟨rfl, rfl⟩
  have hgeom := s19_b2_shellGeometryInput (d := d) z hρ M (by omega) r hM
  have hmesh := s19_meshQuantitiesInput (d := d) r n₀ hr0 hmono hRb hgap hn₀
  have hcent := s19_meshCentersInput (d := d) z hρ M (Rb := Rb) (fun j => hRb (j + 1))
  exact S19.lemma13_37_full hd P hh D E hU8 loc Rl hU3 hξ hQ z hρ (fun j => ρ * r j)
    (s19_family_strictMono r n₀ hgap hn₀ hρ) (s19_family_lt_sup r hRb hρ)
    (s19FamV (d := d) M) (fun j v => s19Aff z hρ.ne' (s19FamU M j v))
    (fun j v => s19Aff z hρ.ne' (s19FamU' M j v)) (fun j v => s19Aff z hρ.ne' '' s19FamBuf M j v)
    (s19PatchCodes z hρ M) (fun j v _ => s19_measurableSet_patchCodes z hρ M j v)
    (s19FamG (d := d) M) (s19FamEd (d := d) M) (fun j e => s19Aff z hρ.ne' '' s19FamBox M j e)
    hgeom (s19FamDelta (d := d) r n₀ hr0 hmono hgap hn₀)
    (s19_familyDelta_pos r n₀ hr0 hmono hgap hn₀) (s19Centers z hρ.ne' M) hmesh hcent Y
    hcore hpt hc

include hRb in
/-- **SV-19.20 for the hollow-shell mesh**: PR-SV-19-B2's `lemma13_37_hybrid_restoration`
(the hybrid restoration ledger with its SV-19.19 input discharged) with every SV-19.13
hypothesis discharged by this packet's mesh, in actual coordinates `R_j = ρ r_j`,
`R_∞ = ρ (R+1)`. -/
theorem s19_hybrid_restoration_of_shellMesh (hd : 3 ≤ d) {Ω L : Type*}
    [MeasurableSpace Ω] [TopologicalSpace L] [PolishSpace L]
    [MeasurableSpace L] [BorelSpace L] (P : Measure Ω) [IsProbabilityMeasure P]
    {h : Ω → Distribution d} (hh : HigherDimLQGMetric.IsWholeSpaceLGF h P)
    (D E : Ω → ExtMetric (Space d)) {C : ℝ} (hU8 : S19.U8ComparisonInput P D E C)
    (loc : Ω → L) (Rl : L → ExtMetric (Space d)) (hU3 : S19.U3LocalReconstructionInput loc Rl E)
    {ξ Q : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (z : Space d) {ρ : ℝ} (hρ : 0 < ρ)
    (Y : ℕ × (Fin d → ℤ) → ℝ → Ω → ℝ≥0∞)
    (hcore : S19.SV13_2CoreConnectionInput P E
      (s19FamV (d := d) (s19FamilyMesh r n₀ hr0 hmono hgap hn₀))
      (fun j v => s19Aff z hρ.ne' '' s19FamBuf (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j v)
      (fun j v => S19.codeArm (s19PatchCodes z hρ (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j v))
      (fun j v ω => S19.fieldUnit ξ Q (h ω)
        (ρ * s19FamDelta (d := d) r n₀ hr0 hmono hgap hn₀ j (Sum.inl v))
        (s19Centers z hρ.ne' (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j (Sum.inl v))) Y)
    (hpt : S19.SV13_3PointMomentInput P E
      (s19FamV (d := d) (s19FamilyMesh r n₀ hr0 hmono hgap hn₀))
      (s19FamEd (d := d) (s19FamilyMesh r n₀ hr0 hmono hgap hn₀))
      (fun j v => s19Aff z hρ.ne' '' s19FamBuf (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j v)
      (fun j v => s19Aff z hρ.ne' (s19FamU (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j v))
      (fun j v => s19Aff z hρ.ne' (s19FamU' (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j v))
      (fun j e => s19Aff z hρ.ne' '' s19FamBox (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j e)
      (fun j v ω => S19.fieldUnit ξ Q (h ω)
        (ρ * s19FamDelta (d := d) r n₀ hr0 hmono hgap hn₀ j (Sum.inl v))
        (s19Centers z hρ.ne' (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j (Sum.inl v)))
      (fun j e ω => S19.fieldUnit ξ Q (h ω)
        (ρ * s19FamDelta (d := d) r n₀ hr0 hmono hgap hn₀ j (Sum.inr e))
        (s19Centers z hρ.ne' (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j (Sum.inr e))))
    {c : ℝ} (hc : 0 < c) (hcC : c < C) :
    ∃ ε : ℝ, 0 < ε ∧
      let q := ε / (c + ε)
      let Hs := S19.b2Discounted q (S19.b2ShellCost E h ξ Q z ρ
        (s19FamV (d := d) (s19FamilyMesh r n₀ hr0 hmono hgap hn₀))
        (s19FamEd (d := d) (s19FamilyMesh r n₀ hr0 hmono hgap hn₀))
        (fun j v => s19Aff z hρ.ne' (s19FamU (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j v))
        (fun j v => s19Aff z hρ.ne' '' s19FamBuf (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j v)
        (s19PatchCodes z hρ (s19FamilyMesh r n₀ hr0 hmono hgap hn₀))
        (fun j e => s19Aff z hρ.ne' '' s19FamBox (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j e)
        (s19FamDelta (d := d) r n₀ hr0 hmono hgap hn₀)
        (s19Centers z hρ.ne' (s19FamilyMesh r n₀ hr0 hmono hgap hn₀)) (ε / (2 * C)))
      (∀ᵐ ω ∂P, Hs ω < ∞) ∧
      ∀ᵐ ω ∂P, ∀ (O : S19.OriginalPath (D ω)) (hy : S19.HybridCurve O (E ω))
        (work support : Set (Space d)) (hf : hy.Fresh work),
        (∀ x, ρ * r 0 ≤ linfDist z x → linfDist z x < ρ * (Rb + 1) → x ∈ work) →
        (∀ x ∈ support, linfDist z x < ρ * r 0) →
        ρ * (Rb + 1) < linfDist z (hy.curve 0) →
        ρ * (Rb + 1) < linfDist z (hy.curve O.duration) →
        (∃ t ∈ Icc (0 : ℝ) O.duration, linfDist z (hy.curve t) < ρ * r 0) →
        ∃ rr : S19.HybridCurve.Restoration hy work support,
          ((E ω).len rr.connector rr.left rr.right).toReal ≤
            c * rr.swallowedTime + rr.swallowedCost +
              (1 + (1 - q) * (Hs ω).toReal) * (S19.fieldUnit ξ Q (h ω) ρ z).toReal ∧
          (rr.apply hf).ledger C ≤ hy.ledger C - (C - c) * rr.swallowedTime +
            (1 + (1 - q) * (Hs ω).toReal) * (S19.fieldUnit ξ Q (h ω) ρ z).toReal ∧
          (rr.apply hf).ledger C ≤ hy.ledger C +
            (1 + (1 - q) * (Hs ω).toReal) * (S19.fieldUnit ξ Q (h ω) ρ z).toReal ∧
          (∀ t ∈ Icc (0 : ℝ) O.duration, (rr.apply hf).curve t ∉ support) ∧
          EqOn (rr.apply hf).curve hy.curve (Ioo rr.left rr.right)ᶜ := by
  set M := s19FamilyMesh r n₀ hr0 hmono hgap hn₀ with hMdef
  have hM : ∀ j, (M j).r₁ = r j ∧ (M j).r₂ = r (j + 1) := fun _ => ⟨rfl, rfl⟩
  have hgeom := s19_b2_shellGeometryInput (d := d) z hρ M (by omega) r hM
  have hmesh := s19_meshQuantitiesInput (d := d) r n₀ hr0 hmono hRb hgap hn₀
  have hcent := s19_meshCentersInput (d := d) z hρ M (Rb := Rb) (fun j => hRb (j + 1))
  exact S19.lemma13_37_hybrid_restoration hd P hh D E hU8 loc Rl hU3 hξ hQ z hρ
    (fun j => ρ * r j) (s19_family_strictMono r n₀ hgap hn₀ hρ) (s19_family_lt_sup r hRb hρ)
    (s19FamV (d := d) M) (fun j v => s19Aff z hρ.ne' (s19FamU M j v))
    (fun j v => s19Aff z hρ.ne' (s19FamU' M j v)) (fun j v => s19Aff z hρ.ne' '' s19FamBuf M j v)
    (s19PatchCodes z hρ M) (fun j v _ => s19_measurableSet_patchCodes z hρ M j v)
    (s19FamG (d := d) M) (s19FamEd (d := d) M) (fun j e => s19Aff z hρ.ne' '' s19FamBox M j e)
    hgeom (s19FamDelta (d := d) r n₀ hr0 hmono hgap hn₀)
    (s19_familyDelta_pos r n₀ hr0 hmono hgap hn₀) (s19Centers z hρ.ne' M) hmesh hcent Y
    hcore hpt hc hcC

end Assembled

end PositiveQMetric
