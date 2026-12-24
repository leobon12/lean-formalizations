import ThickPoints.QnSign
import ThickPoints.QnCore

/-! M16: the deterministic system for all signs, from M9 (all steps), M10 (the terminal surface) and M15 (the noise of one step). -/

set_option autoImplicit false
noncomputable section
open Filter Topology Set
open ThickPoints.RT8
open PositiveQMetric

namespace ThickPoints.Qn

/-- M16 from M9, M10, M15. -/
theorem main_M16_of (h9 : StM9) (h10 : StM10) (h15 : StM15) : StM16 := by
  intro m χ hm hχ
  obtain ⟨C, S₁, K₁, hC, hS₁, h9⟩ := h9 m hm
  obtain ⟨C₁, S₁', hC₁, hS₁', h10⟩ := h10 m C hm hC
  refine ⟨max S₁ S₁', hS₁.trans (le_max_left _ _), fun S δ hS hδ hδ1 => ?_⟩
  have hSa : S₁ ≤ S := (le_max_left _ _).trans hS
  have hSb : S₁' ≤ S := (le_max_right _ _).trans hS
  have hS8 : 8 ≤ S := hS₁.trans hSa
  obtain ⟨CY, hCY, hadm⟩ := exists_admissible hχ hδ hδ1
  obtain ⟨g, hK, hcyc⟩ := exists_cycle (C₁ * (8 * C * CY)) K₁
  replace hcyc := hcyc S hS8
  set K : ℕ := 2 * (g + 2) with hKdef
  have hg : g + 2 ≤ K := by omega
  have hK4 : (4 : ℝ) ≤ K := by exact_mod_cast (by omega : 4 ≤ K)
  refine ⟨K, g, hKdef.symm.le, fun ε hε => ?_⟩
  set c : ℝ := 8 * C * CY * √K with hcdef
  have hsK : 1 ≤ √(K : ℝ) := Real.one_le_sqrt.2 (by linarith)
  have hCCY : 1 ≤ C * CY := one_le_mul_of_one_le_of_one_le hC hCY
  have hcCY : CY ≤ c := by
    have h1 : CY ≤ C * CY := le_mul_of_one_le_left (by linarith) hC
    have h2 : 8 * (C * CY) * 1 ≤ 8 * (C * CY) * √K := mul_le_mul_of_nonneg_left hsK (by linarith)
    rw [hcdef]; linarith
  have hc : 0 < c := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmC : 0 ≤ C₁ * m := by positivity
  set A : ℝ := C + C₁ * (m + 1) + 2 * m + 2 with hAdef
  have hA : 1 ≤ A := by rw [hAdef]; linarith
  obtain ⟨C₂, η₀, hη₀, h15⟩ := h15 m S A (ε / c) hm hS8 hA (by positivity)
  obtain ⟨θ₁, hθ₁, h9⟩ := h9 S CY K g hSa hCY hK hg
  have hev : ∀ᶠ θ : ℝ in 𝓝[>] 0, 1 * θ ≤ θ₁ ∧ c * θ ≤ η₀ ∧ C₁ * CY * c * θ ≤ 1 ∧ 20 * C₁ * c * θ ≤ 1 ∧ 2 * m * c ^ 2 * θ ≤ ε ∧ 2 * m * c * θ ≤ 1 ∧
      2 * (|C₂| * (C₁ * (1 + m))) * c ^ 2 * θ ≤ ε :=
    (small _ hθ₁).and ((small _ hη₀).and ((small _ one_pos).and ((small _ one_pos).and ((small _ hε).and ((small _ one_pos).and (small _ hε))))))
  obtain ⟨θ₀, hθ₀, hev⟩ := exists_threshold hev
  refine ⟨θ₀, hθ₀, fun θ hθ hθle => ?_⟩
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := hev θ hθ hθle
  set η : ℝ := c * θ with hηdef
  have hη : 0 < η := mul_pos hc hθ
  have hη1 : η ≤ 1 := by
    have h1 : 1 * η ≤ 20 * C₁ * η := mul_le_mul_of_nonneg_right (by linarith) hη.le
    rw [hηdef] at h1 ⊢; linarith
  have hηsq : η ^ 2 ≤ η := by nlinarith
  obtain ⟨hl1, hl2⟩ := lam_bounds (S := S) (x := 4 * m * η ^ 2 / (K - 1)) (y := 2 * m * η ^ 2) (by linarith) (div_nonneg (by positivity) (by linarith)) (by
    rw [div_le_iff₀ (by linarith)]
    have h1 : 0 ≤ 4 * m * η ^ 2 := by positivity
    nlinarith)
  set lam : ℝ := S * √(1 + 4 * m * η ^ 2 / (K - 1)) with hlam
  have hlamε : lam ≤ S * (1 + ε * θ) := by
    refine hl2.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ 1) (by linarith))
    calc 2 * m * η ^ 2 = 2 * m * c ^ 2 * θ * θ := by rw [hηdef]; ring
      _ ≤ ε * θ := mul_le_mul_of_nonneg_right t5 hθ.le
  have hlam2 : lam ≤ 2 * S := by
    have h1 : 2 * m * η ^ 2 ≤ 1 := by
      calc 2 * m * η ^ 2 ≤ 2 * m * η := mul_le_mul_of_nonneg_left hηsq (by positivity)
        _ = 2 * m * c * θ := by rw [hηdef]; ring
        _ ≤ 1 := t6
    refine hl2.trans ?_
    calc S * (1 + 2 * m * η ^ 2) ≤ S * 2 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = 2 * S := mul_comm _ _
  have hlamA : lam ≤ S * (1 + A * η ^ 2) :=
    hl2.trans (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_right (by rw [hAdef]; linarith) (sq_nonneg _)) 1) (by linarith))
  refine ⟨lam, hl1, hlamε, fun n R hR => ?_⟩
  obtain ⟨Ψ, Φ, hsurf, hdep⟩ := h9 θ hθ (by linarith) η lam (by rw [hηdef]) hlam
  classical
  have hY : ∀ s : Signs m, Admissible CY (yRev χ δ K g s) := fun s => hadm (IsReveal K g) s
  have hZ := fun s => h10 S lam θ η CY K g n (yRev χ δ K g s) (Ψ (yRev χ δ K g s)) (Φ (yRev χ δ K g s)) hSb hl1 hlam2 hθ hCY
    (mul_le_mul_of_nonneg_right hcCY hθ.le) (by rw [hηdef]; linarith) hg
    (by
      calc C₁ * η = C₁ * (8 * C * CY) * √K * θ := by rw [hηdef, hcdef]; ring
        _ ≤ S ^ g * θ := mul_le_mul_of_nonneg_right hcyc hθ.le) (hY s) (hsurf _ (hY s))
  refine system_of (A := A) (C₁ := C₁) (C := C₂) (ε₁ := ε / c) hη hC₁ (by linarith) hR (by rw [hAdef]; linarith) (by rw [hAdef]; linarith) ?_ hη1 ?_ ?_ hdep
    (fun s => (hZ s).1) (fun s => (hZ s).2) fun s l R' hR' => ?_
  · rw [hηdef]; field_simp
  · rw [hηdef]; linarith
  · calc 2 * (|C₂| * (C₁ * (1 + m))) * η ^ 2 = 2 * (|C₂| * (C₁ * (1 + m))) * c ^ 2 * θ * θ := by rw [hηdef]; ring
      _ ≤ ε * θ := mul_le_mul_of_nonneg_right t7 hθ.le
  · have hf := (hsurf _ (hY s)).frame l
    have hη2 := sq_nonneg η
    have hCA : C * η ^ 2 ≤ A * η ^ 2 := mul_le_mul_of_nonneg_right (by rw [hAdef]; linarith) hη2
    exact h15 η lam R' _ hη t2 hl1 hlamA hR'
      (Frame.mono hf (mul_le_mul_of_nonneg_right (by rw [hAdef]; linarith) hη.le) hCA (le_mul_of_one_le_left hη2 hA) hCA)

end ThickPoints.Qn
