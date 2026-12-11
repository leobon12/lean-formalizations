import PositiveQMetric.S19.S19SV132Pre
import PositiveQMetric.S09.R7FieldOneT12Three
import PositiveQMetric.S19.ShellMeshB2

/-!
# S19-SV132: §19's input SV-13.2 — (13.1) on the patch templates of the shell mesh

Target: `S19.SV13_2CoreConnectionInput` (`S19/B_Inputs.lean:177`) for the canonical rule `Ecan`, instantiated
exactly as `T4ShellInputsAt` (`S21/LabelShell.lean`) consumes it: patch templates `(j, v)` of the shell mesh
`s19FamilyMesh r n₀ …`, buffers `s19Aff z hρ '' s19FamBuf`, arms coded by `s19PatchCodes z hρ`, local units
`fieldUnit ξ Q g (ρ η_j) (z + ρ p_v)`.

Route (the paper's: (13.1) holds "in a fixed annular template"; every patch template is the image of one base
template under `x ↦ C + r x`):

1. **pathwise** (`S19/S19SV132Path.lean`): for every outcome, two coded patch arms of finite length are
   connected inside the buffer at cost `≤ θ (len A₁ + len A₂) + s · core`, where `core` is S15's intrinsic
   core excess of the patch annulus in the unit `s = s_r(C)`;
2. **exact covariance** (`s19sv_core_ae_eq`): that core is almost surely the base core of the recentred
   field, whose law is the pinned law;
3. **moments** (`s19sv_baseCoreMoments`): the base core of a canonical rule has every positive moment (§12's
   limit passage from the prelimit moments of the base template).

The variable `Y (j, v) θ` is the patch core itself (no choice), so the moment bound is the base one for every
patch.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open HigherDimLQGMetric.DGZ (linfDist)

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15 S11 Interfaces

/-! ## Units and patch geometry -/

theorem s19sv_s21Unit_pos (p : Parameters) {R : ℝ} (hR : 0 < R) (z : Space p.d)
    (h : Distribution p.d) : 0 < s21Unit p R z h :=
  mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hR.ne') _) (Real.exp_pos _)

theorem s19sv_fieldUnit_eq (p : Parameters) {R : ℝ} (hR : 0 < R) (z : Space p.d)
    (h : Distribution p.d) :
    S19.fieldUnit p.ξ.1 (Q p) h R z = ENNReal.ofReal (s21Unit p R z h) := by
  unfold S19.fieldUnit s21Unit
  rw [abs_of_pos hR]

/-- The patch codes are the crossings of the actual patch annulus. -/
theorem s19sv_patchCodes_eq {d : ℕ} (z : Space d) {ρ : ℝ} (hρ : 0 < ρ) (M : ℕ → S19ShellMeshData)
    (j : ℕ) (v : Fin d → ℤ) :
    s19PatchCodes z hρ M j v = s19svCodes (s19Aff z hρ.ne' ((M j).anchor v)) (ρ * (M j).η) := rfl

/-- The closed cube `|x − C|_∞ ≤ 2ρη` lies in the actual patch buffer `|x − C|_∞ ≤ 4ρη`. -/
theorem s19sv_cbox_subset_buf {d : ℕ} (z : Space d) {ρ : ℝ} (hρ : 0 < ρ) (M : ℕ → S19ShellMeshData)
    (j : ℕ) (v : Fin d → ℤ) :
    HigherDimLFPP.DGZ.cbox (s19Aff z hρ.ne' ((M j).anchor v)) (2 * (ρ * (M j).η)) ⊆
      s19Aff z hρ.ne' '' s19FamBuf M j v := by
  intro x hx
  have hη : (0 : ℝ) < (M j).η := (M j).η_pos
  have h2 : (0 : ℝ) ≤ 2 * (ρ * (M j).η) := by positivity
  have hx' := (s19sv_mem_cbox_iff _ x h2).mp hx
  rw [s19_linfDist_aff_symm z hρ] at hx'
  refine ⟨(s19Aff z hρ.ne').symm x, ?_, (s19Aff z hρ.ne').apply_symm_apply x⟩
  show linfDist ((M j).anchor v) ((s19Aff z hρ.ne').symm x) ≤ 4 * (M j).η
  have : linfDist ((M j).anchor v) ((s19Aff z hρ.ne').symm x) ≤ 2 * (M j).η := by
    by_contra hcon
    have := mul_lt_mul_of_pos_left (not_le.mp hcon) hρ
    linarith
  linarith

/-! ## (13.1) on the patch templates of any shell mesh -/

/-- The patch variable: S15's intrinsic core excess of the actual patch annulus around
`C = z + ρ p_v` at radius `r = ρ η_j`, in the unit `s_r(C)`. -/
def s19svPatchY (p : Parameters) (E : Rule p) (z : Space p.d) (ρ : ℝ) (M : ℕ → S19ShellMeshData)
    (k : ℕ × (Fin p.d → ℤ)) (θ : ℝ) (g : Distribution p.d) : ℝ≥0∞ :=
  localCoreExcess
    (localRho (E g).toExtMetric (s19svAnn (z + ρ • (M k.1).anchor k.2) (ρ * (M k.1).η)))
    (s19svAnn (z + ρ • (M k.1).anchor k.2) (ρ * (M k.1).η))
    (HigherDimLFPP.DGZ.cbox (z + ρ • (M k.1).anchor k.2) (ρ * (M k.1).η))
    (HigherDimLFPP.DGZ.obox (z + ρ • (M k.1).anchor k.2) (2 * (ρ * (M k.1).η))) θ
    (s21Unit p (ρ * (M k.1).η) (z + ρ • (M k.1).anchor k.2) g)

/-- **SV-13.2 on the patch templates of any shell mesh**, conditional on the base template's prelimit
moments: for every canonical strong rule, every centre `z` and scale `ρ > 0`, the patch cores
`s19svPatchY` satisfy `S19.SV13_2CoreConnectionInput` with the buffers, coded arms and local units of
`T4ShellInputsAt`. -/
theorem s19sv_sv132_mesh_of_prelimit (p : Parameters) (H : XferS11InputsA p)
    (hpre : S19SV132PrelimitMoments p) (Ecan : Rule p) (hcan : Canonical p Ecan)
    (hS : Strong p Ecan) (M : ℕ → S19ShellMeshData) (z : Space p.d) {ρ : ℝ} (hρ : 0 < ρ) :
    S19.SV13_2CoreConnectionInput (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric)
      (s19FamV (d := p.d) M)
      (fun j v => s19Aff z hρ.ne' '' s19FamBuf M j v)
      (fun j v => S19.codeArm (s19PatchCodes z hρ M j v))
      (fun j v g => S19.fieldUnit p.ξ.1 (Q p) g (ρ * (M j).η) (s19Aff z hρ.ne' ((M j).anchor v)))
      (s19svPatchY p Ecan z ρ M) := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  have hr : ∀ j : ℕ, 0 < ρ * (M j).η := fun j => mul_pos hρ (M j).η_pos
  refine ⟨fun θ _ k _ => Eventually.of_forall fun g => ?_, fun θ hθ q hq => ?_⟩
  · -- pathwise clause
    intro A₁ a₁ b₁ A₂ a₂ b₂ hA₁ hA₂ hc₁ hc₂ hf₁ hf₂
    have hs := s19sv_s21Unit_pos p (hr k.1) (z + ρ • (M k.1).anchor k.2) g
    have hbuf := s19sv_cbox_subset_buf z hρ M k.1 k.2
    rw [s19sv_patchCodes_eq] at hA₁ hA₂
    have hmain := s19sv_patch_pathwise (Ecan g) (hr k.1) hbuf θ hs hA₁ hA₂ hc₁ hc₂ hf₁ hf₂
    dsimp only
    rw [s19sv_fieldUnit_eq p (hr k.1)]
    exact hmain
  · -- moment clause, through exact covariance
    obtain ⟨Mb, hMb, hbound⟩ := s19sv_baseCoreMoments p H hpre Ecan hcan hθ hq
    refine ⟨Mb, hMb, fun k _ => ?_⟩
    set r : Scale := ⟨ρ * (M k.1).η, hr k.1⟩ with hrdef
    set C : Space p.d := z + ρ • (M k.1).anchor k.2 with hCdef
    obtain ⟨hg, hmap⟩ := t21r4_recentre_measurable_map p r C
    have hae := s19sv_core_ae_eq p Ecan hS r C θ
    have hB : AEMeasurable (s19svBaseCore p Ecan θ) ((normLGFLaw p.d).map (t21r4Recentre r C)) := by
      rw [hmap]; exact s19sv_baseCore_aemeasurable p Ecan hcan.1 θ
    have hYeq : s19svPatchY p Ecan z ρ M k θ =ᵐ[normLGFLaw p.d]
        (s19svBaseCore p Ecan θ ∘ t21r4Recentre r C) := hae
    refine ⟨(hB.comp_measurable hg).congr hYeq.symm, ?_⟩
    have hBq : AEMeasurable (fun y => s19svBaseCore p Ecan θ y ^ q)
        ((normLGFLaw p.d).map (t21r4Recentre r C)) := hB.pow_const q
    calc ∫⁻ g, s19svPatchY p Ecan z ρ M k θ g ^ q ∂normLGFLaw p.d
        = ∫⁻ g, s19svBaseCore p Ecan θ (t21r4Recentre r C g) ^ q ∂normLGFLaw p.d := by
          refine lintegral_congr_ae ?_
          filter_upwards [hYeq] with g hg'
          rw [hg']
          rfl
      _ = ∫⁻ y, s19svBaseCore p Ecan θ y ^ q ∂((normLGFLaw p.d).map (t21r4Recentre r C)) :=
          (lintegral_map' hBq hg.aemeasurable).symm
      _ = ∫⁻ y, s19svBaseCore p Ecan θ y ^ q ∂normLGFLaw p.d := by rw [hmap]
      _ ≤ Mb := hbound

/-! ## The target, in the exact instance of `T4ShellInputsAt` -/

/-- **S19-SV132 (conditional form).** `S19.SV13_2CoreConnectionInput` for a canonical strong rule `Ecan`,
for the shell family `s19FamilyMesh r n₀ …`, at every centre `z` and scale `ρ > 0` (in particular at the
configuration `(0, 1)` of `T4ShellLemma1336Inputs`), verbatim the second conjunct of `T4ShellInputsAt`,
from the transfer bundle and the base template's prelimit moments. -/
theorem s19_sv132_of_prelimit (p : Parameters) (H : XferS11InputsA p)
    (hpre : S19SV132PrelimitMoments p) (Ecan : Rule p) (hcan : Canonical p Ecan)
    (hS : Strong p Ecan) (r : ℕ → ℝ) {a : ℝ} (n₀ : ℕ) (hr0 : 0 < r 0) (hmono : Monotone r)
    (hgap : ∀ j, a * (1 / 2 : ℝ) ^ j ≤ r (j + 1) - r j) (hn₀ : 16 * (1 / 2 : ℝ) ^ n₀ ≤ a)
    (z : Space p.d) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Y : ℕ × (Fin p.d → ℤ) → ℝ → Distribution p.d → ℝ≥0∞,
      S19.SV13_2CoreConnectionInput (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric)
        (s19FamV (d := p.d) (s19FamilyMesh r n₀ hr0 hmono hgap hn₀))
        (fun j v => s19Aff z hρ.ne' '' s19FamBuf (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j v)
        (fun j v => S19.codeArm (s19PatchCodes z hρ (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j v))
        (fun j v g => S19.fieldUnit p.ξ.1 (Q p) g
          (ρ * s19FamDelta (d := p.d) r n₀ hr0 hmono hgap hn₀ j (Sum.inl v))
          (s19Centers z hρ.ne' (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j (Sum.inl v))) Y :=
  ⟨_, s19sv_sv132_mesh_of_prelimit p H hpre Ecan hcan hS
    (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) z hρ⟩

/-- **S19-SV132: §19's input SV-13.2 holds for the canonical rule** — (13.1) on the patch templates of the
shell mesh, verbatim the second conjunct of `T4ShellInputsAt p Ecan r n₀ hr0 hmono hgap hn₀ z hρ`, for every
admissible family, centre `z` and scale `ρ > 0` (in particular `(z, ρ) = (0, 1)`). Inputs: `0 < Q p` (from
`Strong`), the round-7 bundle `XferS11InputsA p` (`s09_xferS11InputsA_holds` with the pinned core of
`s09_pinnedCore_holds`) and the base template's prelimit moments (`s19sv_prelimitMoments_holds`). -/
theorem s19_sv132_holds (p : Parameters) (Ecan : Rule p) (hcan : Canonical p Ecan)
    (hS : Strong p Ecan) (r : ℕ → ℝ) {a : ℝ} (n₀ : ℕ) (hr0 : 0 < r 0) (hmono : Monotone r)
    (hgap : ∀ j, a * (1 / 2 : ℝ) ^ j ≤ r (j + 1) - r j) (hn₀ : 16 * (1 / 2 : ℝ) ^ n₀ ≤ a)
    (z : Space p.d) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Y : ℕ × (Fin p.d → ℤ) → ℝ → Distribution p.d → ℝ≥0∞,
      S19.SV13_2CoreConnectionInput (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric)
        (s19FamV (d := p.d) (s19FamilyMesh r n₀ hr0 hmono hgap hn₀))
        (fun j v => s19Aff z hρ.ne' '' s19FamBuf (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j v)
        (fun j v => S19.codeArm (s19PatchCodes z hρ (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j v))
        (fun j v g => S19.fieldUnit p.ξ.1 (Q p) g
          (ρ * s19FamDelta (d := p.d) r n₀ hr0 hmono hgap hn₀ j (Sum.inl v))
          (s19Centers z hρ.ne' (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j (Sum.inl v))) Y := by
  have hQ : 0 < Q p := hS.1
  have : NeZero p.d := ⟨by have := p.dimension; omega⟩
  have est : UniformEstimates p := s09_uniformEstimates_holds p hQ
  have H : XferS11InputsA p := S01.s09_xferS11InputsA_holds p hQ
    (s10f_stdCappedInput_of_pinnedCore p est (S01.s09_pinnedCore_holds p hQ))
  exact s19_sv132_of_prelimit p H (s19sv_prelimitMoments_holds p hQ) Ecan hcan hS r n₀ hr0 hmono hgap
    hn₀ z hρ

end PositiveQMetric

#print axioms PositiveQMetric.s19_sv132_holds
