/-
Copyright (c) 2026 InteractingSLE contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InteractingSLE.Spec.Supplement.Aux10FullClock

/-!
# Aux. lemma 10: small facts for the assembly

Packet PROVE-T14-BR9.

* `isConnected_sdiff_of_image`: for `φ : D → ℍ` conformal and `K ⊆ D` with `φ(K) = K'`, `D \ K` is the image of
  `ℍ \ K'` under `φ⁻¹`, hence connected when `ℍ \ K'` is;
* `isConnected_compl_fwdHull`: `ℍ \ K_t = f_t⁻¹(ℍ)` is connected;
* `strictMonoOn_re_of_deriv_pos`: a holomorphic map real on a real interval with positive derivative there is strictly
  increasing on it;
* `image_closure_eq_closure_image`: a map continuous on a compact set commutes with closures of subsets.
-/

set_option autoImplicit false

noncomputable section

open Complex Set Metric Filter Topology
open QuantumZipper (H Hbar)

namespace InteractingSLE

namespace Aux10

theorem isConnected_H : IsConnected H :=
  ⟨⟨I, by show (0 : ℝ) < I.im; simp⟩, convex_H.isPreconnected⟩

/-- `ℍ \ K_t` is connected. -/
theorem isConnected_compl_fwdHull {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    IsConnected (H \ QuantumZipper.fwdHull W t) := by
  rw [← QuantumZipper.RS.image_fwdMapInv_H hW hW0 ht]
  exact isConnected_H.image _ (QuantumZipper.RS.differentiableOn_fwdMapInv hW hW0 ht).continuousOn

/-- The complement of a hull in a conformal domain is connected. -/
theorem isConnected_sdiff_of_image {D K K' : Set ℂ} {φ : ℂ → ℂ} (hDo : IsOpen D)
    (hφd : DifferentiableOn ℂ φ D) (hφinj : InjOn φ D) (hφim : φ '' D = H) (hKD : K ⊆ D) (hK : φ '' K = K')
    (hc : IsConnected (H \ K')) : IsConnected (D \ K) := by
  set e := QuantumZipper.CA.univalentOPH hDo hφd hφinj with he
  have htarget : e.target = H := by rw [he, QuantumZipper.CA.univalentOPH_target, hφim]
  have heq : D \ K = e.symm '' (H \ K') := by
    ext z
    constructor
    · rintro ⟨hz, hzK⟩
      refine ⟨φ z, ⟨hφim ▸ mem_image_of_mem φ hz, fun h => ?_⟩,
        QuantumZipper.CA.univalentOPH_symm_apply_apply hDo hφd hφinj hz⟩
      rw [← hK] at h
      obtain ⟨k, hk, hkz⟩ := h
      exact hzK (hφinj (hKD hk) hz hkz ▸ hk)
    · rintro ⟨w, ⟨hw, hwK⟩, rfl⟩
      have hwt : w ∈ e.target := htarget ▸ hw
      refine ⟨e.map_target hwt, fun h => hwK ?_⟩
      rw [← hK]
      refine ⟨e.symm w, h, ?_⟩
      exact QuantumZipper.CA.univalentOPH_apply_symm_apply hDo hφd hφinj (hφim.symm ▸ hw)
  rw [heq]
  exact hc.image _ (e.continuousOn_symm.mono fun w hw => htarget ▸ hw.1)

/-- A holomorphic map real on a real interval, with positive derivative there, is strictly increasing on it. -/
theorem strictMonoOn_re_of_deriv_pos {φ : ℂ → ℂ} {V : Set ℂ} (hVo : IsOpen V) (hφd : DifferentiableOn ℂ φ V)
    {x₁ x₂ : ℝ} (hJV : ∀ x ∈ Ioo x₁ x₂, (x : ℂ) ∈ V) (hpos : ∀ x ∈ Ioo x₁ x₂, 0 < (deriv φ x).re) :
    StrictMonoOn (fun x : ℝ => (φ x).re) (Ioo x₁ x₂) := by
  have hder : ∀ x ∈ Ioo x₁ x₂, HasDerivAt (fun x : ℝ => (φ x).re) (deriv φ x).re x := fun x hx =>
    ((hφd.differentiableAt (hVo.mem_nhds (hJV x hx))).hasDerivAt).real_of_complex
  refine strictMonoOn_of_deriv_pos (convex_Ioo x₁ x₂) (fun x hx => (hder x hx).continuousAt.continuousWithinAt)
    fun x hx => ?_
  rw [interior_Ioo] at hx
  rw [(hder x hx).deriv]
  exact hpos x hx

/-- A map continuous on a compact set `C` commutes with closures of subsets of `C` whose closure stays in `C`. -/
theorem image_closure_eq_closure_image {φ : ℂ → ℂ} {C K : Set ℂ} (hC : IsCompact C) (hφ : ContinuousOn φ C)
    (hK : closure K ⊆ C) : φ '' closure K = closure (φ '' K) := by
  refine Subset.antisymm ((hφ.mono hK).image_closure) ?_
  have hcl : IsClosed (φ '' closure K) :=
    ((hC.of_isClosed_subset isClosed_closure hK).image_of_continuousOn (hφ.mono hK)).isClosed
  exact closure_minimal (image_mono subset_closure) hcl

end Aux10

end InteractingSLE
