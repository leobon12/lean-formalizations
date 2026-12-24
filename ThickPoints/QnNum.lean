import ThickPoints.SkelRT8

/-! M16, part 2: the choice of the numbers, coordinates of `pt`, and dependence of `zBack`. -/

set_option autoImplicit false
noncomputable section
open Filter Topology Set
open ThickPoints.RT8
open PositiveQMetric

namespace ThickPoints.Qn

variable {m : ℕ}

theorem exists_cycle (c : ℝ) (K₁ : ℕ) : ∃ g : ℕ, K₁ ≤ 2 * (g + 2) ∧ ∀ S : ℝ, 8 ≤ S → c * √((2 * (g + 2) : ℕ) : ℝ) ≤ S ^ g := by
  obtain ⟨g₀, hg₀⟩ := exists_nat_ge (4 * |c|)
  refine ⟨max g₀ K₁, by omega, fun S hS => ?_⟩
  set g := max g₀ K₁
  have h0 : 4 * |c| ≤ g := hg₀.trans (by exact_mod_cast le_max_left _ _)
  have h1 : (g : ℝ) + 1 ≤ 2 ^ g := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_self one_lt_two)
  have h2 : (g : ℝ) ≤ 4 ^ g := by exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 4)).le
  have h3 : √((2 * (g + 2) : ℕ) : ℝ) ≤ 4 * 2 ^ g := by
    push_cast
    have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  calc c * √((2 * (g + 2) : ℕ) : ℝ) ≤ |c| * (4 * 2 ^ g) := mul_le_mul (le_abs_self c) h3 (Real.sqrt_nonneg _) (abs_nonneg c)
    _ = 4 * |c| * 2 ^ g := by ring
    _ ≤ 4 ^ g * 2 ^ g := mul_le_mul_of_nonneg_right (h0.trans h2) (by positivity)
    _ = 8 ^ g := by rw [← mul_pow]; norm_num
    _ ≤ S ^ g := pow_le_pow_left₀ (by norm_num) hS g

theorem small (a : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ θ : ℝ in 𝓝[>] 0, a * θ ≤ b := by
  have h : Tendsto (fun θ : ℝ => a * θ) (𝓝[>] 0) (𝓝 0) := by
    have := (continuous_const_mul a).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact h.eventually_le_const hb

theorem exists_threshold {p : ℝ → Prop} (h : ∀ᶠ θ in 𝓝[>] (0 : ℝ), p θ) : ∃ θ₀ > 0, ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → p θ := by
  obtain ⟨u, hu, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h
  exact ⟨u, hu, fun θ h0 h1 => h ⟨h0, h1⟩⟩

theorem lam_bounds {S x y : ℝ} (hS : 0 ≤ S) (hx : 0 ≤ x) (hxy : x ≤ 2 * y) : S ≤ S * √(1 + x) ∧ S * √(1 + x) ≤ S * (1 + y) := by
  refine ⟨le_mul_of_one_le_right hS (Real.one_le_sqrt.2 (by linarith)), mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩) hS⟩

@[simp] theorem ver_pt (u : Space m) (t : ℝ) : ver m (pt u t) = t := by
  simp [ver, pt, incl, eT]

@[simp] theorem hor_pt (u : Space m) (t : ℝ) : hor m (pt u t) = u := by
  ext i
  simp [hor, pt, incl, eT]

theorem pt_hor_ver (y : Space (m + 1)) : pt (hor m y) (ver m y) = y := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [hor, ver, pt, incl, eT]
  · simp [hor, ver, pt, incl, eT, (Fin.castSucc_lt_last j).ne]

theorem norm_pt_le (u : Space m) (t : ℝ) : ‖pt u t‖ ≤ ‖u‖ + |t| := by
  have h : ‖incl m u‖ = ‖u‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
    simp [incl]
  calc ‖pt u t‖ ≤ ‖incl m u‖ + ‖t • eT m‖ := norm_add_le _ _
    _ = ‖u‖ + |t| := by rw [h, norm_smul]; simp [eT]

theorem norm_le_hor_ver (y : Space (m + 1)) : ‖y‖ ≤ ‖hor m y‖ + |ver m y| := by
  have h := norm_pt_le (hor m y) (ver m y)
  rwa [pt_hor_ver] at h

theorem norm_le_of_forall {u : Space m} {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, |u i| ≤ b) : ‖u‖ ≤ m * b := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Subsingleton.elim u 0]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, (Finset.sum_le_sum (g := fun _ => b ^ 2) fun i _ => ?_).trans ?_⟩
  · rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [mul_nonneg (sq_nonneg b) (mul_nonneg (by linarith : (0 : ℝ) ≤ m) (sub_nonneg.2 hm1))]

theorem zBack_congr {Φ Φ' : ℕ → Space (m + 1) → Space (m + 1)} (lam : ℝ) (k : ℕ) : ∀ l, (∀ i, l ≤ i → i < l + k → Φ i = Φ' i) → zBack Φ lam k l = zBack Φ' lam k l := by
  induction k with
  | zero => intro l _; rfl
  | succ k ih =>
    intro l h
    funext u
    simp only [zBack]
    rw [ih (l + 1) fun i h1 h2 => h i (by omega) (by omega), h l le_rfl (by omega)]

theorem Frame.mono {Ψ : Space (m + 1) → Space (m + 1)} {H e e' b H₁ e₁ e₁' b₁ : ℝ} (h : Frame Ψ H e e' b) (h1 : H ≤ H₁) (h2 : e ≤ e₁) (h3 : e' ≤ e₁') (h4 : b ≤ b₁) :
    Frame Ψ H₁ e₁ e₁' b₁ :=
  ⟨h.smooth, h.bij, h.inv, fun y hy => (h.d2 y hy).trans h1, fun y hy => (h.d3 y hy).trans h1, fun y hy => (h.dtt y hy).trans h4, fun u => (h.met u).trans h2, fun u => (h.dmet u).trans h3⟩

/-- The displacement with the coordinates `y` in the cube `[-1,1]^(m+1)`. -/
def disp (a η : ℝ) (y : Fin (m + 1) → ℝ) : Space (m + 1) := pt (WithLp.toLp 2 fun i => a * η ^ 2 * y i.castSucc) (a * η * y (Fin.last m))

/-- The coordinates of a displacement. -/
def coord (a η : ℝ) (e : Space (m + 1)) : Fin (m + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) (fun i => (a * η ^ 2)⁻¹ * hor m e i) ((a * η)⁻¹ * ver m e)

theorem disp_coord {a η : ℝ} (ha : 0 < a) (hη : 0 < η) (e : Space (m + 1)) : disp a η (coord a η e) = e := by
  conv_rhs => rw [← pt_hor_ver e]
  unfold disp coord
  congr 1
  · ext i; simp only [Fin.snoc_castSucc]; rw [mul_inv_cancel_left₀ (by positivity)]
  · rw [Fin.snoc_last, mul_inv_cancel_left₀ (by positivity)]

theorem abs_coord_le {a η : ℝ} (ha : 0 < a) (hη : 0 < η) {e : Space (m + 1)} (he : Small a η e) (i : Fin (m + 1)) : |coord a η e i| ≤ 1 := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [coord, Fin.snoc_last, abs_mul, abs_of_pos (by positivity), inv_mul_le_one₀ (by positivity)]
    exact he.1
  · rw [coord, Fin.snoc_castSucc, abs_mul, abs_of_pos (by positivity), inv_mul_le_one₀ (by positivity)]
    exact ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le (hor m e) j)).trans he.2

theorem small_disp {a η : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η) {y : Fin (m + 1) → ℝ} {b : ℝ} (hb : 0 ≤ b) (hy : ∀ i, |y i| ≤ b) :
    |ver m (disp a η y)| ≤ a * η * b ∧ ‖hor m (disp a η y)‖ ≤ m * (a * η ^ 2 * b) := by
  unfold disp
  rw [ver_pt, hor_pt]
  constructor
  · rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hy _) (by positivity)
  · refine norm_le_of_forall (by positivity) fun i => ?_
    change |a * η ^ 2 * y i.castSucc| ≤ _
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hy _) (by positivity)

theorem disp_sub (a η : ℝ) (y y' : Fin (m + 1) → ℝ) : disp a η y - disp a η y' = disp a η (y - y') := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [disp, pt, incl, eT]; ring
  · simp [disp, pt, incl, eT, (Fin.castSucc_lt_last j).ne]; ring

end ThickPoints.Qn
