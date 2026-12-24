import ChargeContinuity.Q7Net
import ChargeContinuity.Q6Cut
import ChargeContinuity.A3Main
import ChargeContinuity.SkelQ

/-!
# A finite list of shifts

`main : Skel.StQ7 d`. The list is `{g + κψ}`: `g` runs through a finite `κ`-net (`Q7Net`) of the class of the admissible `f₀`, chosen inside the class, and `ψ` is one cutoff (`Q6.exists_cutoff`), `1` on `3/50 ≤ |z| ≤ 1-ρ` and `0` off `11/200 < |z| < 1-ρ/2`. The Cameron–Martin norm is bounded by `A3.exists_cm_deriv`.
-/

set_option autoImplicit false
noncomputable section
open Set
open PositiveQMetric StrongConfluence

namespace ChargeContinuity.Q7
open A1 (InT)

variable {d : ℕ}

/-- the admissible `f₀` -/
def Adm (d : ℕ) (ρ Y : ℝ) : Set (Space d → ℝ) := {f | ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ (∀ z, ‖z‖ ≤ 3 / 50 ∨ 1 - ρ ≤ ‖z‖ → f z = 0) ∧ ∀ j ≤ d + 2, ∀ z, ‖iteratedFDeriv ℝ j f z‖ ≤ Y}

theorem Adm.abs_le {ρ Y : ℝ} {f : Space d → ℝ} (hf : f ∈ Adm d ρ Y) (z : Space d) : |f z| ≤ Y := by simpa using hf.2.2 0 (by omega) z

theorem Adm.lip {ρ Y : ℝ} {f : Space d → ℝ} (hf : f ∈ Adm d ρ Y) (z w : Space d) : |f z - f w| ≤ Y * ‖z - w‖ := by
  have h1 : ∀ x ∈ (univ : Set (Space d)), DifferentiableAt ℝ f x := fun x _ => hf.1.contDiffAt.differentiableAt (by simp)
  have h2 : ∀ x ∈ (univ : Set (Space d)), ‖fderiv ℝ f x‖ ≤ Y := fun x _ => by rw [← norm_iteratedFDeriv_one]; exact hf.2.2 1 (by omega) x
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le h1 h2 (mem_univ w) (mem_univ z)

/-- the fixed cutoff -/
theorem exists_psi (d : ℕ) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 100) : ∃ (ψ : Space d → ℝ) (C : ℝ), 0 ≤ C ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
    (∀ x, 3 / 50 ≤ ‖x‖ → ‖x‖ ≤ 1 - ρ → ψ x = 1) ∧ (∀ x, ‖x‖ ≤ 11 / 200 ∨ 1 - ρ / 2 ≤ ‖x‖ → ψ x = 0) ∧ ∀ j ≤ d + 2, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ C := by
  obtain ⟨C, hC1, hC⟩ := Q6.exists_cutoff (V := Space d)
  obtain ⟨ψ, h2, h3, h4, h5, h6⟩ := hC {x | 3 / 50 ≤ ‖x‖ ∧ ‖x‖ ≤ 1 - ρ} {x | ‖x‖ ≤ 11 / 200 ∨ 1 - ρ / 2 ≤ ‖x‖} (ρ / 2) (by positivity) (by
    rintro x ⟨hx1, hx2⟩ y hy
    have := abs_norm_sub_norm_le x y
    rw [dist_eq_norm]
    obtain hy | hy := hy
    · linarith [le_abs_self (‖x‖ - ‖y‖)]
    · linarith [neg_le_abs (‖x‖ - ‖y‖)])
  have hp : ∀ j, 0 ≤ C j / (ρ / 2) ^ j := fun j => div_nonneg (zero_le_one.trans (hC1 j)) (by positivity)
  refine ⟨ψ, ∑ j ∈ Finset.range (d + 3), C j / (ρ / 2) ^ j, Finset.sum_nonneg fun j _ => hp j, h2, h3, fun x a b => h4 x ⟨a, b⟩, h5, fun j hj x => (h6 j x).trans ?_⟩
  exact Finset.single_le_sum (f := fun j => C j / (ρ / 2) ^ j) (fun j _ => hp j) (Finset.mem_range.2 (by omega))

/-- **`StQ7`.** -/
theorem main (hd : 1 ≤ d) : Skel.StQ7 d := by
  classical
  intro ρ hρ hρ1
  obtain ⟨ψ, Cψ, hCψ, ψs, ψ01, ψ1, ψ0, ψd⟩ := exists_psi d hρ hρ1
  obtain ⟨Cm, hCm, hcm⟩ := A3.exists_cm_deriv hd 1
  refine ⟨(1 + Cm) * (1 + Cψ), cnt d, by nlinarith, inT_cnt hd, fun Y κ hY hκ hκ1 => ?_⟩
  obtain ⟨T, hT, hTA, hTn⟩ := exists_net hY hκ hκ1 (Adm d ρ Y) (fun f hf => Adm.abs_le hf) (fun f hf => Adm.lip hf) fun f hf z hz => hf.2.1 z (Or.inr (by linarith))
  refine ⟨T.image fun g z => g z + κ * ψ z, le_trans (by exact_mod_cast Finset.card_image_le) hT, ?_, ?_⟩
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hf
    obtain ⟨g1, g2, g3⟩ := hTA g hg
    have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun z => g z + κ * ψ z := g1.add (contDiff_const.mul ψs)
    have hder : ∀ j ≤ d + 2, ∀ z, ‖iteratedFDeriv ℝ j (fun z => g z + κ * ψ z) z‖ ≤ (1 + Cψ) * Y := fun j hj z => by
      have e1 : ContDiffAt ℝ j g z := (g1.of_le (by exact_mod_cast le_top)).contDiffAt
      have e2 : ContDiffAt ℝ j ψ z := (ψs.of_le (by exact_mod_cast le_top)).contDiffAt
      have e : iteratedFDeriv ℝ j (fun z => g z + κ * ψ z) z = iteratedFDeriv ℝ j g z + κ • iteratedFDeriv ℝ j ψ z := by
        rw [← iteratedFDeriv_const_smul_apply e2, ← iteratedFDeriv_add_apply e1 (show ContDiffAt ℝ j (κ • ψ) z from contDiffAt_const.smul e2)]; rfl
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hκ.le]
      have a1 := g3 j hj z
      have a2 : κ * ‖iteratedFDeriv ℝ j ψ z‖ ≤ 1 * Cψ := mul_le_mul hκ1 (ψd j hj z) (norm_nonneg _) zero_le_one
      nlinarith
    have hsupp : tsupport (fun z => g z + κ * ψ z) ⊆ {z | 11 / 200 ≤ ‖z‖ ∧ ‖z‖ ≤ 1 - ρ / 2} := by
      refine closure_minimal (fun z hz => ?_) ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      by_contra hc
      refine hz ?_
      have h1 : ‖z‖ ≤ 11 / 200 ∨ 1 - ρ / 2 ≤ ‖z‖ := by
        by_contra h; push Not at h; exact hc ⟨h.1.le, h.2.le⟩
      show g z + κ * ψ z = 0
      rw [ψ0 z h1, g2 z (h1.imp (fun h => by linarith) fun h => by linarith)]; simp
    have hL : (1 + Cψ) * Y ≤ (1 + Cm) * (1 + Cψ) * Y := by nlinarith [mul_nonneg hCm.le (show 0 ≤ (1 + Cψ) * Y by positivity)]
    refine ⟨hs, fun z hz => ?_, fun j hj z => (hder j hj z).trans hL, ?_⟩
    · obtain ⟨h1, h2⟩ := hsupp hz
      show 1 * (1 / 20) < ‖z - 0‖ ∧ ‖z - 0‖ < 1 * 1
      rw [sub_zero]; constructor <;> linarith
    · have h := hcm _ hs (fun z hz => by rw [mem_closedBall_zero_iff]; linarith [(hsupp hz).2]) _ hder 0 1 one_pos
      simp only [inv_one, one_smul, sub_zero] at h
      exact h.mono (by nlinarith [show 0 ≤ (1 + Cψ) * Y by positivity])
  · intro f₀ h1 h2 h3
    obtain ⟨g, hg, hgn⟩ := hTn f₀ ⟨h1, h2, h3⟩
    refine ⟨_, Finset.mem_image_of_mem _ hg, fun z => ?_⟩
    obtain ⟨a1, a2⟩ := _root_.abs_le.1 (hgn z)
    by_cases hz : ‖z‖ ≤ 3 / 50 ∨ 1 - ρ ≤ ‖z‖
    · rw [h2 z hz, (hTA g hg).2.1 z hz]
      constructor <;> nlinarith [ψ01 z]
    · push Not at hz
      rw [ψ1 z hz.1.le hz.2.le]
      constructor <;> linarith

end ChargeContinuity.Q7
