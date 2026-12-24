import ThickPoints.QnNum

/-! M16, part 3: the system for one choice of the numbers, from surfaces `Ψ s l`, `Φ s l` (M9, M10) and the isometries of one step (M15). -/

set_option autoImplicit false
noncomputable section
open Filter Topology Set
open ThickPoints.RT8
open PositiveQMetric
open scoped RealInnerProductSpace

namespace ThickPoints.Qn

variable {m : ℕ}

/-- The property of the isometry at a reveal (M15 R). -/
def RevealIso (S A ε C η lam R : ℝ) (Ψ : Space (m + 1) → Space (m + 1)) (T : WhiteNoiseIndex (m + 1) →ₗᵢ[ℝ] WhiteNoiseIndex (m + 1)) : Prop :=
  ∀ u, ‖u‖ ≤ R → ∀ e e', Small A η e → Small A η e' →
    ‖T (kVec S (Ψ (pt u 0 + e))) - pVec S lam u - ver m e • gVec S u‖ ≤ ε * η ∧
    ‖T (kVec S (Ψ (pt u 0 + e))) - T (kVec S (Ψ (pt u 0 + e'))) - ver m (e - e') • gVec S u‖ ≤ C * (η * |ver m (e - e')| + ‖hor m (e - e')‖)

/-- The property of the isometry at the other steps (M15 N). -/
def RestIso (S ε η lam R : ℝ) (Ψ : Space (m + 1) → Space (m + 1)) (e : Space m → Space (m + 1)) (T : WhiteNoiseIndex (m + 1) →ₗᵢ[ℝ] WhiteNoiseIndex (m + 1)) : Prop :=
  ∀ u, ‖u‖ ≤ R → ‖T (kVec S (Ψ (pt u 0 + e u))) - pVec S lam u‖ ≤ ε * η

/-- The error at a reveal, as a function of the coordinates of the displacement. -/
def rho (S lam a η : ℝ) (Ψ : Space (m + 1) → Space (m + 1)) (T : WhiteNoiseIndex (m + 1) →ₗᵢ[ℝ] WhiteNoiseIndex (m + 1)) (u : Space m) (y : Fin (m + 1) → ℝ) : WhiteNoiseIndex (m + 1) :=
  T (kVec S (Ψ (pt u 0 + disp a η y))) - pVec S lam u - ver m (disp a η y) • gVec S u

theorem small_disp_of {a A η : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η) (hA : a ≤ A) (hA' : m * a ≤ A) {y : Fin (m + 1) → ℝ} (hy : ∀ i, |y i| ≤ 1) : Small A η (disp a η y) := by
  obtain ⟨h1, h2⟩ := small_disp ha hη zero_le_one hy
  refine ⟨h1.trans ?_, h2.trans ?_⟩
  · rw [mul_one]; exact mul_le_mul_of_nonneg_right hA hη
  · calc m * (a * η ^ 2 * 1) = m * a * η ^ 2 := by ring
      _ ≤ A * η ^ 2 := mul_le_mul_of_nonneg_right hA' (sq_nonneg _)

theorem rho_bounds {S A ε C η lam R a b : ℝ} {Ψ : Space (m + 1) → Space (m + 1)} {T : WhiteNoiseIndex (m + 1) →ₗᵢ[ℝ] WhiteNoiseIndex (m + 1)}
    (hT : RevealIso S A ε C η lam R Ψ T) (ha : 0 ≤ a) (hη : 0 ≤ η) (hA : a ≤ A) (hA' : m * a ≤ A) (hC : 2 * (|C| * (a * (1 + m))) * η ^ 2 ≤ b)
    {u : Space m} (hu : ‖u‖ ≤ R) {y y' : Fin (m + 1) → ℝ} (hy : ∀ i, |y i| ≤ 1) (hy' : ∀ i, |y' i| ≤ 1) :
    ‖rho S lam a η Ψ T u y‖ ≤ ε * η ∧ ‖rho S lam a η Ψ T u y - rho S lam a η Ψ T u y'‖ ^ 2 ≤ b ^ 2 * ‖y - y'‖ := by
  have hs := small_disp_of ha hη hA hA' hy
  have hs' := small_disp_of ha hη hA hA' hy'
  refine ⟨(hT u hu _ _ hs hs).1, ?_⟩
  have h1 := (hT u hu _ _ hs hs').2
  have h2 : rho S lam a η Ψ T u y - rho S lam a η Ψ T u y' = T (kVec S (Ψ (pt u 0 + disp a η y))) - T (kVec S (Ψ (pt u 0 + disp a η y'))) - ver m (disp a η y - disp a η y') • gVec S u := by
    rw [map_sub, sub_smul]; unfold rho; abel
  rw [← h2, disp_sub] at h1
  set N := ‖y - y'‖
  have hN : 0 ≤ N := norm_nonneg _
  have hN2 : N ≤ 2 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_two).2 fun i => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    linarith [abs_sub (y i) (y' i), hy i, hy' i]
  obtain ⟨h3, h4⟩ := small_disp ha hη hN (y := y - y') fun i => (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm (y - y') i)
  have h5 : η * |ver m (disp a η (y - y'))| + ‖hor m (disp a η (y - y'))‖ ≤ a * (1 + m) * η ^ 2 * N := by
    calc _ ≤ η * (a * η * N) + m * (a * η ^ 2 * N) := add_le_add (mul_le_mul_of_nonneg_left h3 hη) h4
      _ = _ := by ring
  have h6 : ‖rho S lam a η Ψ T u y - rho S lam a η Ψ T u y'‖ ≤ b / 2 * N := by
    refine h1.trans ((mul_le_mul (le_abs_self C) h5 (by positivity) (abs_nonneg C)).trans ?_)
    calc |C| * (a * (1 + m) * η ^ 2 * N) = |C| * (a * (1 + m)) * η ^ 2 * N := by ring
      _ ≤ b / 2 * N := mul_le_mul_of_nonneg_right (by linarith) hN
  calc _ ≤ (b / 2 * N) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h6 2
    _ = b ^ 2 * N * (N / 4) := by ring
    _ ≤ b ^ 2 * N * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := mul_one _

/-- The conclusion of M16 for fixed numbers. -/
def System (χ : Space m → ℝ) (S δ ε θ lam : ℝ) (K g n : ℕ) (R : ℝ) : Prop :=
  ∃ (X : Signs m → Space m → Space (m + 1)) (T : ℕ → Signs m → WhiteNoiseIndex (m + 1) →ₗᵢ[ℝ] WhiteNoiseIndex (m + 1)) (ρ : ℕ → Signs m → Space m → (Fin (m + 1) → ℝ) → WhiteNoiseIndex (m + 1))
    (q : ℕ → Signs m → Space m → ℝ) (x : ℕ → Signs m → Space m → Fin (m + 1) → ℝ),
    (∀ s v v', ‖v‖ ≤ R → ‖v'‖ ≤ R → ‖X s v - pt v 0‖ ≤ 1 / 10 ∧ ‖X s v - X s v'‖ ≤ 2 ^ n * ‖v - v'‖) ∧
    (∀ s s' : Signs m, (∀ l < n, s.1 l = s'.1 l) → X s = X s') ∧
    (∀ l < n, IsReveal K g l → (∀ s s' : Signs m, (∀ l' < l, s.1 l' = s'.1 l') → T l s = T l s' ∧ ρ l s = ρ l s') ∧ ∀ s v, ‖v‖ ≤ R →
      T l s (kVec S (S ^ l • X s v)) = pVec S lam (lam ^ l • v) + q l s (lam ^ l • v) • gVec S (lam ^ l • v) + ρ l s (lam ^ l • v) (x l s (lam ^ l • v)) ∧
      |q l s (lam ^ l • v) - θ * ySign χ δ s l (lam ^ l • v)| ≤ θ / 8 ∧ (∀ i, |x l s (lam ^ l • v) i| ≤ 1) ∧
      ∀ y y' : Fin (m + 1) → ℝ, (∀ i, |y i| ≤ 1) → (∀ i, |y' i| ≤ 1) →
        ‖ρ l s (lam ^ l • v) y‖ ≤ ε * θ ∧ ‖ρ l s (lam ^ l • v) y - ρ l s (lam ^ l • v) y'‖ ^ 2 ≤ ε ^ 2 * θ ^ 2 * ‖y - y'‖) ∧
    (∀ l < n, ¬ IsReveal K g l → (∀ s s' : Signs m, (∀ l' < n, IsReveal K g l' → s.1 l' = s'.1 l') → T l s = T l s') ∧
      ∀ s v, ‖v‖ ≤ R → ‖T l s (kVec S (S ^ l • X s v)) - pVec S lam (lam ^ l • v)‖ ≤ ε * θ)

open Classical in
/-- The displacement functions of the signs: `Y^s_l` at reveals, `0` else. -/
def yRev (χ : Space m → ℝ) (δ : ℝ) (K g : ℕ) (s : Signs m) (l : ℕ) : Space m → ℝ := if IsReveal K g l then ySign χ δ s l else 0

theorem yRev_congr {χ : Space m → ℝ} {δ : ℝ} {K g l : ℕ} {s s' : Signs m} (h : IsReveal K g l → s.1 l = s'.1 l) : yRev χ δ K g s l = yRev χ δ K g s' l := by
  unfold yRev
  split_ifs with hl
  · funext u; simp only [ySign, h hl]
  · rfl

/-- The system from the surfaces and the isometries of one step. `η = c θ`, `ε₁ η = ε θ`. -/
theorem system_of {χ : Space m → ℝ} {S δ ε θ lam η A C₁ C ε₁ : ℝ} {K g n : ℕ} {R : ℝ} {Ψ Φ : (ℕ → Space m → ℝ) → ℕ → Space (m + 1) → Space (m + 1)}
    (hη : 0 < η) (hC₁ : 1 ≤ C₁) (hlam : 0 < lam) (hR : 0 < R) (hA : C₁ ≤ A) (hA' : m * C₁ ≤ A) (hε₁ : ε₁ * η = ε * θ) (hη1 : η ≤ 1) (hη2 : 20 * (C₁ * η) ≤ 1)
    (hD : 2 * (|C| * (C₁ * (1 + m))) * η ^ 2 ≤ ε * θ)
    (hdep : ∀ Y Y' l, (∀ l' < l, Y l' = Y' l') → Ψ Y l = Ψ Y' l ∧ (Y l = Y' l → Φ Y l = Φ Y' l))
    (hlip : ∀ s v v', ‖zBack (Φ (yRev χ δ K g s)) lam n 0 v - zBack (Φ (yRev χ δ K g s)) lam n 0 v'‖ ≤ 2 ^ n * ‖v - v'‖)
    (hz : ∀ (s : Signs m), ∀ l ≤ n, (∀ v, S ^ l • zBack (Φ (yRev χ δ K g s)) lam n 0 v = Ψ (yRev χ δ K g s) l (zBack (Φ (yRev χ δ K g s)) lam (n - l) l (lam ^ l • v))) ∧
        (∀ u, Small C₁ η (zBack (Φ (yRev χ δ K g s)) lam (n - l) l u - pt u 0)) ∧
        (∀ u u', ‖(zBack (Φ (yRev χ δ K g s)) lam (n - l) l u - pt u 0) - (zBack (Φ (yRev χ δ K g s)) lam (n - l) l u' - pt u' 0)‖ ≤ C₁ * η * √‖u - u'‖) ∧
        (l < n → IsReveal K g l → ∀ u, |ver m (zBack (Φ (yRev χ δ K g s)) lam (n - l) l u) - θ * yRev χ δ K g s l u| ≤ θ / 8))
    (hiso : ∀ (s : Signs m) (l : ℕ) (R' : ℝ), 0 < R' → (∃ T, RevealIso S A ε₁ C η lam R' (Ψ (yRev χ δ K g s) l) T) ∧
      ∀ e : Space m → Space (m + 1), (∀ u, Small A η (e u)) → (∀ u v, ‖e u - e v‖ ≤ A * η * √‖u - v‖) → ∃ T, RestIso S ε₁ η lam R' (Ψ (yRev χ δ K g s) l) e T) :
    System χ S δ ε θ lam K g n R := by
  classical
  have hC0 : 0 < C₁ := by linarith
  have hmono : ∀ e : Space (m + 1), Small C₁ η e → Small A η e := fun e he =>
    ⟨he.1.trans (mul_le_mul_of_nonneg_right hA hη.le), he.2.trans (mul_le_mul_of_nonneg_right hA (sq_nonneg _))⟩
  have hTR : ∀ (Ψ' : Space (m + 1) → Space (m + 1)) (R' : ℝ), ∃ T : WhiteNoiseIndex (m + 1) →ₗᵢ[ℝ] WhiteNoiseIndex (m + 1),
      (∃ T, RevealIso S A ε₁ C η lam R' Ψ' T) → RevealIso S A ε₁ C η lam R' Ψ' T := fun Ψ' R' => by
    by_cases h : ∃ T, RevealIso S A ε₁ C η lam R' Ψ' T
    · obtain ⟨T, hT⟩ := h; exact ⟨T, fun _ => hT⟩
    · exact ⟨LinearIsometry.id, fun h' => absurd h' h⟩
  have hTN : ∀ (Ψ' : Space (m + 1) → Space (m + 1)) (e : Space m → Space (m + 1)) (R' : ℝ), ∃ T : WhiteNoiseIndex (m + 1) →ₗᵢ[ℝ] WhiteNoiseIndex (m + 1),
      (∃ T, RestIso S ε₁ η lam R' Ψ' e T) → RestIso S ε₁ η lam R' Ψ' e T := fun Ψ' e R' => by
    by_cases h : ∃ T, RestIso S ε₁ η lam R' Ψ' e T
    · obtain ⟨T, hT⟩ := h; exact ⟨T, fun _ => hT⟩
    · exact ⟨LinearIsometry.id, fun h' => absurd h' h⟩
  choose TR hTR using hTR
  choose TN hTN using hTN
  let y := yRev χ δ K g
  let e : ℕ → Signs m → Space m → Space (m + 1) := fun l s u => zBack (Φ (y s)) lam (n - l) l u - pt u 0
  let T : ℕ → Signs m → WhiteNoiseIndex (m + 1) →ₗᵢ[ℝ] WhiteNoiseIndex (m + 1) := fun l s =>
    if IsReveal K g l then TR (Ψ (y s) l) (lam ^ l * R) else TN (Ψ (y s) l) (e l s) (lam ^ l * R)
  have hu : ∀ (l : ℕ) (v : Space m), ‖v‖ ≤ R → ‖lam ^ l • v‖ ≤ lam ^ l * R := fun l v hv => by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hv (by positivity)
  have hpt : ∀ l s u, pt u 0 + e l s u = zBack (Φ (y s)) lam (n - l) l u := fun l s u => add_sub_cancel _ _
  have hΦ : ∀ s s' : Signs m, (∀ l < n, y s l = y s' l) → ∀ l < n, Φ (y s) l = Φ (y s') l := fun s s' h l hl =>
    (hdep _ _ l fun l' hl' => h l' (hl'.trans hl)).2 (h l hl)
  refine ⟨fun s => zBack (Φ (y s)) lam n 0, T, fun l s => rho S lam C₁ η (Ψ (y s) l) (T l s), fun l s u => ver m (e l s u), fun l s u => coord C₁ η (e l s u), ?_, ?_, ?_, ?_⟩
  · refine fun s v v' _ _ => ⟨?_, hlip s v v'⟩
    obtain ⟨h1, h2⟩ := (hz s 0 (Nat.zero_le n)).2.1 v
    have h3 : C₁ * η ^ 2 ≤ C₁ * η := by nlinarith [mul_pos hC0 hη, hη1]
    refine (norm_le_hor_ver _).trans ((add_le_add (h2.trans h3) h1).trans ?_)
    linarith
  · exact fun s s' h => zBack_congr lam n 0 fun i _ hi => hΦ s s' (fun l hl => yRev_congr fun _ => h l hl) i (by omega)
  · intro l hl hrev
    refine ⟨fun s s' h => ?_, fun s v hv => ?_⟩
    · have h1 : Ψ (y s) l = Ψ (y s') l := (hdep _ _ l fun l' hl' => yRev_congr fun _ => h l' hl').1
      have h2 : T l s = T l s' := by simp only [T, hrev, ite_true, h1]
      exact ⟨h2, by simp only [h1, h2]⟩
    · obtain ⟨h1, h2, -, h4⟩ := hz s l hl.le
      have hT : RevealIso S A ε₁ C η lam (lam ^ l * R) (Ψ (y s) l) (T l s) := by
        simp only [T, hrev, ite_true]
        exact hTR _ _ (hiso s l _ (by positivity)).1
      refine ⟨?_, ?_, abs_coord_le hC0 hη (h2 _), fun y₁ y₂ hy₁ hy₂ => ?_⟩
      · simp only [rho]
        rw [disp_coord hC0 hη, hpt, h1 v]
        abel
      · have h5 := h4 hl hrev (lam ^ l • v)
        have h6 : ver m (e l s (lam ^ l • v)) = ver m (zBack (Φ (y s)) lam (n - l) l (lam ^ l • v)) := by simp only [e]; rw [map_sub, ver_pt, sub_zero]
        simp only [yRev, hrev, ite_true] at h5
        change |ver m (e l s (lam ^ l • v)) - _| ≤ _
        rw [h6]
        exact h5
      · have h7 := rho_bounds hT hC0.le hη.le hA hA' hD (hu l v hv) hy₁ hy₂
        rwa [hε₁, mul_pow] at h7
  · intro l hl hrev
    refine ⟨fun s s' h => ?_, fun s v hv => ?_⟩
    · have h0 : ∀ l' < n, y s l' = y s' l' := fun l' hl' => yRev_congr (h l' hl')
      have h1 : Ψ (y s) l = Ψ (y s') l := (hdep _ _ l fun l' hl' => h0 l' (hl'.trans hl)).1
      have h2 : e l s = e l s' := by
        funext u
        simp only [e]
        rw [zBack_congr lam (n - l) l fun i _ hi => hΦ s s' h0 i (by omega)]
      simp only [T, hrev, ite_false, h1, h2]
    · obtain ⟨h1, h2, h3, -⟩ := hz s l hl.le
      have hT : RestIso S ε₁ η lam (lam ^ l * R) (Ψ (y s) l) (e l s) (T l s) := by
        simp only [T, hrev, ite_false]
        refine hTN _ _ _ ((hiso s l _ (by positivity)).2 _ (fun u => hmono _ (h2 u)) fun u u' => (h3 u u').trans ?_)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hη.le) (Real.sqrt_nonneg _)
      have h5 := hT _ (hu l v hv)
      rw [hpt, hε₁] at h5
      rw [h1 v]
      exact h5

end ThickPoints.Qn
