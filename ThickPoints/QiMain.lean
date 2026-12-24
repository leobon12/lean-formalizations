import ThickPoints.QiPar
import ThickPoints.QhSkel

/-!
# M9: all steps

`main_M9 : StM9`, from M7 (`ThickPoints.Qh.main_M7_skel`) and M8 (`ThickPoints.Qe.main_M8`). `all_steps`: a stronger form.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology Set
open PositiveQMetric

namespace ThickPoints.Qi

open RT8

variable {m : ℕ}

/-- The motion which M8 gives for the map `Ψ`. -/
def CorrFor (W η : ℝ) (Ψ : Space (m + 1) → Space (m + 1)) (x : (Space m → ℝ) × (Space m → Space m) × (Space m → Space m) × (Space m → ℝ)) : Prop :=
  MoveBound x.1 x.2.1 x.2.2.1 x.2.2.2 W η ∧ ∀ u, ‖metric Ψ u - 1 + delta x.1 x.2.1 x.2.2.1 x.2.2.2 u‖ ≤ η ^ 2 / 8

open Classical in
/-- The motion of the step `l`. -/
def motion (W θ η : ℝ) (K g l : ℕ) (y : Space m → ℝ) (Ψ : Space (m + 1) → Space (m + 1)) : Space (m + 1) → Space (m + 1) :=
  if IsReveal K g l then move (fun u => θ * y u) 0 0 0
  else if IsCorr K l then
    if h : ∃ x, CorrFor W η Ψ x then move h.choose.1 h.choose.2.1 h.choose.2.2.1 h.choose.2.2.2 else id
  else id

/-- The maps `Ψ_l`. -/
def surf (W θ η S lam : ℝ) (K g : ℕ) (Y : ℕ → Space m → ℝ) : ℕ → Space (m + 1) → Space (m + 1)
  | 0 => id
  | l + 1 => next S lam (surf W θ η S lam K g Y l) (motion W θ η K g l (Y l) (surf W θ η S lam K g Y l))

theorem surf_congr (W θ η S lam : ℝ) (K g : ℕ) (Y Y' : ℕ → Space m → ℝ) : ∀ l, (∀ l' < l, Y l' = Y' l') →
    surf W θ η S lam K g Y l = surf W θ η S lam K g Y' l
  | 0, _ => rfl
  | l + 1, h => by
    rw [surf, surf, surf_congr W θ η S lam K g Y Y' l fun l' hl' => h l' (by omega), h l (by omega)]

theorem inv_surf {W C S lam θ η CY α : ℝ} {K g : ℕ} (hW : 1 ≤ W) (hθ : 0 < θ) (hCY : 1 ≤ CY) (p : Par m C S lam (CY * θ) η α K) (hst : Step m W C)
    (h8 : ∀ Ψ : Space (m + 1) → Space (m + 1), Inv C (CY * θ) η α K (K - 1) Ψ → ∃ x, CorrFor W η Ψ x) (hgK : g + 2 ≤ K)
    {Y : ℕ → Space m → ℝ} (hY : Admissible CY Y) : ∀ l, Inv C (CY * θ) η α K (l % K) (surf W θ η S lam K g Y l)
  | 0 => by rw [Nat.zero_mod]; exact Inv.start p
  | l + 1 => by
    have ih := inv_surf hW hθ hCY p hst h8 hgK hY l
    have hK : 0 < K := by omega
    have hr := Nat.mod_lt l hK
    have hq : ∀ y : Space m → ℝ, CkBound 4 y CY → MoveBound (fun u => θ * y u) 0 0 0 W (CY * θ) ∧ ∀ u, ‖gradient (fun u => θ * y u) u‖ ≤ CY * θ := by
      intro y hy
      refine ⟨moveBound_quiet hy (by linarith) hθ.le hW, fun u => ?_⟩
      simpa using norm_gradient_le (moveBound_quiet hy (by linarith) hθ.le le_rfl).1 u
    rw [surf]
    by_cases hc : IsCorr K l
    · have hnr : ¬ IsReveal K g l := by unfold IsReveal IsCorr at *; omega
      have h0 : l % K = K - 1 := by unfold IsCorr at hc; omega
      have h1 : (l + 1) % K = 0 := by
        rw [Nat.add_mod_eq_ite, h0]
        rcases Nat.lt_or_ge 1 K with h | h
        · rw [Nat.mod_eq_of_lt h, ite_eq_left (by omega)]; omega
        · omega
      rw [h0] at ih
      have hx := h8 _ ih
      rw [motion, ite_eq_right hnr, ite_eq_left hc, dite_eq_left hx, h1]
      exact Inv.corr p hst ih hx.choose_spec.1 hx.choose_spec.2
    · have h0 : l % K + 2 ≤ K := by unfold IsCorr at hc; omega
      have h1 : (l + 1) % K = l % K + 1 := by
        rw [Nat.add_mod_eq_ite, Nat.mod_eq_of_lt (by omega : 1 < K), ite_eq_right (by omega)]
      rw [h1]
      by_cases hv : IsReveal K g l
      · rw [motion, ite_eq_left hv]
        exact Inv.quiet p hst h0 ih (hq _ (hY l).1).1 (hq _ (hY l).1).2
      · rw [motion, ite_eq_right hv, ite_eq_right hc, ← move_zero]
        have h2 := hq 0 (ckBound_zero 4 (by linarith))
        simp only [Pi.zero_apply, mul_zero] at h2
        exact Inv.quiet p hst h0 ih h2.1 h2.2

/-- **M9, stronger form**: every large constant `C` is allowed, the thresholds for `S` and `K` are explicit, and the bounds of `lam`, `θ`, `η` are stated. -/
theorem all_steps (h7 : StM7) (m : ℕ) (hm : 1 ≤ m) : ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ C, C₁ ≤ C → ∀ (S CY : ℝ) (K g : ℕ), 16 * C ≤ S → 1 ≤ CY → 64 * C + 2 ≤ K → g + 2 ≤ K →
    ∃ θ₀ > 0, ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∀ η lam : ℝ, η = 8 * C * CY * √K * θ → lam = S * √(1 + 4 * m * η ^ 2 / (K - 1)) →
      (S ≤ lam ∧ lam ≤ 2 * S ∧ CY * θ ≤ η ∧ 4 * C * η ≤ 1) ∧
      ∃ Ψ Φ : (ℕ → Space m → ℝ) → ℕ → Space (m + 1) → Space (m + 1), (∀ Y, Admissible CY Y → Surf S lam θ η C K g Y (Ψ Y) (Φ Y)) ∧
        ∀ Y Y' l, (∀ l' < l, Y l' = Y' l') → Ψ Y l = Ψ Y' l ∧ (Y l = Y' l → Φ Y l = Φ Y' l) := by
  obtain ⟨W₀, hW₀⟩ := (Qe.main_M8 : StM8) m hm
  obtain ⟨C₀, hC₀, hst⟩ := step_of_M7 h7 hm (le_max_left 1 W₀)
  set W := max 1 W₀
  have hW : 1 ≤ W := le_max_left _ _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨C₀ + W + 4 * m + 1, by linarith, fun C hCl S CY K g hS hCY hK' hgK => ?_⟩
  have hC : 1 ≤ C := by linarith
  have hst' : Step m W C := hst C (by linarith)
  have hKp : (0 : ℝ) < K := by linarith
  have hD : 0 < 16 * K * C * (C + 2) + 256 * K ^ 2 * m ^ 2 + 4 * C + 4 := by positivity
  have hE : 0 < 8 * C * CY * √K := by positivity
  refine ⟨1 / (8 * C * CY * √K * (16 * K * C * (C + 2) + 256 * K ^ 2 * m ^ 2 + 4 * C + 4)), by positivity, fun θ hθ hθ₀ η lam hη hlam => ?_⟩
  have hηs : η * (16 * K * C * (C + 2) + 256 * K ^ 2 * m ^ 2 + 4 * C + 4) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hθ₀
    rw [hη]; linarith
  have p := par_of (m := m) hC (by linarith) hS (by positivity : 0 < CY * θ) hK' (by rw [hη]; ring) hlam hηs
  have hη0 := p.η0
  have h8 : ∀ Ψ : Space (m + 1) → Space (m + 1), Inv C (CY * θ) η (4 * m * η ^ 2 / (K - 1)) K (K - 1) Ψ → ∃ x, CorrFor W η Ψ x := by
    intro Ψ hI
    obtain ⟨w, τ, γ, κ, hM, hw⟩ := hW₀ η (metric Ψ) hη0 (by linarith [p.η1]) (contDiff_metric hI.1.smooth) (adjoint_metric Ψ) (Inv.before_corr p hI) hI.1.dmet
    exact ⟨(w, τ, γ, κ), MoveBound.mono hM hη0.le (le_max_right _ _), hw⟩
  refine ⟨⟨p.lam1, p.lam2, p.hη, p.small⟩, surf W θ η S lam K g, fun Y l => motion W θ η K g l (Y l) (surf W θ η S lam K g Y l), fun Y hY => ?_, fun Y Y' l h => ?_⟩
  · have hI := inv_surf hW hθ hCY p hst' h8 hgK hY
    refine ⟨rfl, fun l => rfl, fun l => ?_, fun l hl => ?_, fun l hl => ?_, fun l hl hl' => ?_⟩
    · exact Frame.mono (hI l).1 (Inv.H_le p _) (hI l).1.met le_rfl le_rfl
    · simp only [motion, ite_eq_left hl]
    · have hnr : ¬ IsReveal K g l := by unfold IsReveal IsCorr at *; omega
      have h0 : l % K = K - 1 := by unfold IsCorr at hl; omega
      have hx := h8 _ (h0 ▸ hI l)
      refine ⟨hx.choose.1, hx.choose.2.1, hx.choose.2.2.1, hx.choose.2.2.2, MoveBound.mono hx.choose_spec.1 hη0.le (by linarith), ?_⟩
      simp only [motion, ite_eq_right hnr, ite_eq_left hl, dite_eq_left hx]
    · simp only [motion, ite_eq_right hl, ite_eq_right hl']
  · have h1 := surf_congr W θ η S lam K g Y Y' l h
    exact ⟨h1, fun h2 => by simp only [h1, h2]⟩

/-- **M9**, from one step (M7) and the correction (M8). -/
theorem main_M9_of (h7 : StM7) : StM9 := by
  intro m hm
  obtain ⟨C, hC, h⟩ := all_steps h7 m hm
  refine ⟨C, 16 * C, ⌈64 * C + 2⌉₊, hC, by linarith, fun S CY K g hS hCY hK hgK => ?_⟩
  obtain ⟨θ₀, hθ₀, h1⟩ := h C le_rfl S CY K g hS hCY ((Nat.le_ceil _).trans (by exact_mod_cast hK)) hgK
  exact ⟨θ₀, hθ₀, fun θ hθ hθ' η lam hη hlam => (h1 θ hθ hθ' η lam hη hlam).2⟩

/-- **M9.** All steps. -/
theorem main_M9 : StM9 := main_M9_of Qh.main_M7_skel

end ThickPoints.Qi
