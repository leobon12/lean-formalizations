import NonposCharge.Proofs.S08MeanLen

/-!
# Proposition 8.5 (`prop:conc`), part 5: the gradient of `g_κ`

`pick T f` is `T ι`, `ι = ι(f)` the smallest index with `𝒥(G_ι) = F_κ`, if `g_κ(f)` is below the cap, and `0` otherwise. `fderiv_gk`: where `x ↦ g_κ(h + ⟨V x, k⟩)` is differentiable its derivative is, up to
`C λ ‖V y‖`, the derivative of the length of `G_ι` divided by `𝒥(G_ι)`. The marks need not be differentiable.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs.Mean

variable {d : ℕ} {K : NoiseKernel d}

variable [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable (S : Setup K P) (ξ η : ℝ) (a : ℕ) (M : MarkData d) (G : ℕ → Set (Space d)) (k : ℕ)

/-- `{g_κ < cap, ι = l}` -/
def sel (l : ℕ) : Set (Fld d) :=
  {f | gk S ξ η a M G k f < cap S ξ η M ∧ Jr S ξ η a M f (G l) = Fr S ξ η a M G k f ∧ ∀ l' < l, Jr S ξ η a M f (G l') ≠ Fr S ξ η a M G k f}

/-- `T ι(f)` below the cap, `0` at the cap -/
def pick (T : ℕ → ℝ) (f : Fld d) : ℝ := ∑ l ∈ Finset.range (k + 1), (sel S ξ η a M G k l).indicator (fun _ => T l) f

variable {S ξ η a M G k}

theorem pick_cases (f : Fld d) : (∃ l ≤ k, f ∈ sel S ξ η a M G k l ∧ ∀ T, pick S ξ η a M G k T f = T l) ∨
    (gk S ξ η a M G k f = cap S ξ η M ∧ ∀ T, pick S ξ η a M G k T f = 0) := by
  classical
  rcases (gk_le_cap (S := S) (ξ := ξ) (η := η) (a := a) (M := M) (G := G) (k := k) f).lt_or_eq with h | h
  · left
    have hex : ∃ l, Jr S ξ η a M f (G l) = Fr S ξ η a M G k f := by
      obtain ⟨l, -, hl⟩ := exists_Fr_eq (S := S) (ξ := ξ) (η := η) (a := a) (M := M) (G := G) (k := k) f
      exact ⟨l, hl.symm⟩
    have hle : Nat.find hex ≤ k := by
      obtain ⟨l, hl, hl'⟩ := exists_Fr_eq (S := S) (ξ := ξ) (η := η) (a := a) (M := M) (G := G) (k := k) f
      exact (Nat.find_min' hex hl'.symm).trans hl
    have hmem : f ∈ sel S ξ η a M G k (Nat.find hex) := ⟨h, Nat.find_spec hex, fun l' hl' => Nat.find_min hex hl'⟩
    refine ⟨_, hle, hmem, fun T => ?_⟩
    rw [pick, Finset.sum_eq_single (Nat.find hex), indicator_of_mem hmem]
    · intro l _ hne
      refine indicator_of_notMem (fun hl => hne ?_) _
      refine le_antisymm (not_lt.1 fun hlt => hl.2.2 _ hlt (Nat.find_spec hex)) (Nat.find_min' hex hl.2.1)
    · intro hn; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hle)) hn
  · right
    refine ⟨h, fun T => Finset.sum_eq_zero fun l _ => indicator_of_notMem (fun hl => ?_) _⟩
    exact hl.1.ne h

theorem pick_neg (T : ℕ → ℝ) (f : Fld d) : pick S ξ η a M G k (fun l => -T l) f = -pick S ξ η a M G k T f := by
  rcases pick_cases (S := S) (ξ := ξ) (η := η) (a := a) (M := M) (G := G) (k := k) f with ⟨l, -, -, h⟩ | ⟨-, h⟩ <;> simp only [h, neg_zero]

/-- The step in the direction `v`. -/
theorem gk_step (hξ : 0 < ξ) (hM : M.Valid) (hG : ∀ l, G l ∈ segGraphs d) {c : ℝ} (hc : 0 < c)
    (hmk : ∀ (h : Fld d) (v v' : WhiteNoiseIndex d) (A : Set (Space d)), mk S ξ η M (h + kf K v) A ≤ Real.exp (c * M.lam * ‖v - v'‖) * mk S ξ η M (h + kf K v') A)
    (f : Fld d) (v : WhiteNoiseIndex d) :
    ∃ t₀ > 0, ∃ C : ℝ, ∀ t, 0 < t → t < t₀ → gk S ξ η a M G k (f + kf K (t • v)) - gk S ξ η a M G k f ≤
      t * (pick S ξ η a M G k (fun l => (Jr S ξ η a M f (G l))⁻¹ * dlen K ξ a M.n f (G l) v) f + c * M.lam * ‖v‖) + t ^ 2 * C := by
  have hl : 0 ≤ M.lam := zero_le_one.trans hM.one_le
  have hv := norm_nonneg v
  have hE := S.envC_pos hξ η M.n
  set b := c * M.lam * ‖v‖ with hb
  have hb0 : 0 ≤ b := by positivity
  rcases pick_cases (S := S) (ξ := ξ) (η := η) (a := a) (M := M) (G := G) (k := k) f with ⟨l, hlk, hsel, h⟩ | ⟨hcap, h⟩
  · rw [h]
    set c' := ξ * (√M.n * ‖v‖) with hc'
    have hc0 : 0 ≤ c' := by positivity
    refine ⟨1 / (c' + b + 1), by positivity, c' ^ 2 + b ^ 2, fun t ht htlt => ?_⟩
    have ht1 : t * (c' + b + 1) ≤ 1 := by rw [lt_div_iff₀ (by positivity)] at htlt; exact htlt.le
    have ht2 : t * c' ≤ 1 := by nlinarith
    have ht3 : t * b ≤ 1 := by nlinarith
    set J := Jr S ξ η a M f (G l) with hJ
    have hJ0 : 0 < J := Jr_pos hξ hM f (hG l)
    have e1 : gk S ξ η a M G k f = Real.log (J / S.envC ξ η M.n) := by
      have h1 := hsel.1
      rw [gk, min_lt_iff] at h1
      rcases h1 with h1 | h1
      · rw [gk, min_eq_left h1.le, hJ, hsel.2.1]
      · exact absurd h1 (lt_irrefl _)
    have hJt := Jr_pos hξ hM (S := S) (η := η) (a := a) (f + kf K (t • v)) (hG l)
    have h2 := gk_le_log hξ hM hG (S := S) (η := η) (a := a) (k := k) (f + kf K (t • v)) hlk
    have h3 := lr_step K hξ a M.n f (hG l) v ht.le ht2
    have h4 : mk S ξ η M (f + kf K (t • v)) (G l) ≤ (1 + t * b + (t * b) ^ 2) * mk S ξ η M f (G l) := by
      have h5 := hmk f (t • v) 0 (G l)
      have h6 : kf K (0 : WhiteNoiseIndex d) = 0 := by funext j; ext x; exact inner_zero_left (𝕜 := ℝ) (bandKer K 0 (j : ℝ) x)
      rw [h6, add_zero, sub_zero, norm_smul, Real.norm_of_nonneg ht.le, show c * M.lam * (t * ‖v‖) = t * b by rw [hb]; ring] at h5
      exact h5.trans (mul_le_mul_of_nonneg_right (exp_le_quad (abs_of_nonneg (by positivity)).le ht3) (mk_nonneg hξ _ _))
    have hle : lr ξ a M.n f (G l) ≤ J := by rw [hJ, Jr_eq hξ f (hG l)]; linarith [mk_nonneg (S := S) (η := η) (M := M) hξ f (G l)]
    have hmkJ : mk S ξ η M f (G l) ≤ J := by rw [hJ, Jr_eq hξ f (hG l)]; linarith [show 0 ≤ lr ξ a M.n f (G l) from ENNReal.toReal_nonneg]
    have hJJ : J = lr ξ a M.n f (G l) + mk S ξ η M f (G l) := Jr_eq hξ f (hG l)
    have h7 : Jr S ξ η a M (f + kf K (t • v)) (G l) - J ≤ t * dlen K ξ a M.n f (G l) v + (t * b + t ^ 2 * (c' ^ 2 + b ^ 2)) * J := by
      rw [Jr_eq hξ _ (hG l)]
      have h8 : (t * c') ^ 2 * lr ξ a M.n f (G l) ≤ (t * c') ^ 2 * J := mul_le_mul_of_nonneg_left hle (sq_nonneg _)
      have h9 : (t * b + (t * b) ^ 2) * mk S ξ η M f (G l) ≤ (t * b + (t * b) ^ 2) * J := mul_le_mul_of_nonneg_left hmkJ (by positivity)
      nlinarith [h3, h4, h8, h9, hJJ]
    have h10 : gk S ξ η a M G k (f + kf K (t • v)) - gk S ξ η a M G k f ≤ (Jr S ξ η a M (f + kf K (t • v)) (G l) - J) / J := by
      rw [e1]
      have h11 := Real.log_le_sub_one_of_pos (div_pos hJt hJ0)
      rw [Real.log_div hJt.ne' hJ0.ne'] at h11
      rw [Real.log_div hJt.ne' hE.ne'] at h2
      rw [Real.log_div hJ0.ne' hE.ne', sub_div, div_self hJ0.ne']
      linarith
    refine h10.trans ?_
    rw [div_le_iff₀ hJ0]
    refine h7.trans (le_of_eq ?_)
    field_simp
    ring
  · rw [h, hcap]
    refine ⟨1, one_pos, 0, fun t ht _ => ?_⟩
    have := gk_le_cap (S := S) (ξ := ξ) (η := η) (a := a) (M := M) (G := G) (k := k) (f + kf K (t • v))
    have : 0 ≤ t * b := by positivity
    linarith

/-- **The gradient of `g_κ`.** -/
theorem fderiv_gk (hξ : 0 < ξ) (hM : M.Valid) (hG : ∀ l, G l ∈ segGraphs d) {c : ℝ} (hc : 0 < c)
    (hmk : ∀ (h : Fld d) (v v' : WhiteNoiseIndex d) (A : Set (Space d)), mk S ξ η M (h + kf K v) A ≤ Real.exp (c * M.lam * ‖v - v'‖) * mk S ξ η M (h + kf K v') A)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (V : E →L[ℝ] WhiteNoiseIndex d) (h : Fld d) (x : E)
    (hd : DifferentiableAt ℝ (fun x => gk S ξ η a M G k (h + kf K (V x))) x) (y : E) :
    |fderiv ℝ (fun x => gk S ξ η a M G k (h + kf K (V x))) x y -
      pick S ξ η a M G k (fun l => (Jr S ξ η a M (h + kf K (V x)) (G l))⁻¹ * dlen K ξ a M.n (h + kf K (V x)) (G l) (V y)) (h + kf K (V x))| ≤ c * M.lam * ‖V y‖ := by
  set ψ := fun x => gk S ξ η a M G k (h + kf K (V x)) with hψ
  set f := h + kf K (V x) with hf
  have key : ∀ y : E, fderiv ℝ ψ x y ≤ pick S ξ η a M G k (fun l => (Jr S ξ η a M f (G l))⁻¹ * dlen K ξ a M.n f (G l) (V y)) f + c * M.lam * ‖V y‖ := by
    intro y
    obtain ⟨t₀, ht₀, C, hC⟩ := gk_step (S := S) (η := η) (a := a) (G := G) (k := k) hξ hM hG hc hmk f (V y)
    have h1 : HasDerivAt (fun t : ℝ => ψ (x + t • y)) (fderiv ℝ ψ x y) 0 := hd.hasFDerivAt.hasLineDerivAt y
    refine deriv_le_of_step (C := C) h1 ht₀ fun t ht htlt => ?_
    have h2 : ψ (x + t • y) = gk S ξ η a M G k (f + kf K (t • V y)) := by
      rw [hψ, hf]; simp only [map_add, map_smul, kf_add, add_assoc]
    have h3 : ψ (x + (0 : ℝ) • y) = gk S ξ η a M G k f := by rw [zero_smul, add_zero]
    rw [h2, h3]; exact hC t ht htlt
  have h1 := key y
  have h2 := key (-y)
  have h3 : (fun l => (Jr S ξ η a M f (G l))⁻¹ * dlen K ξ a M.n f (G l) (V (-y))) = fun l => -((Jr S ξ η a M f (G l))⁻¹ * dlen K ξ a M.n f (G l) (V y)) := by
    funext l
    simp only [dlen, map_neg, inner_neg_left, mul_neg, integral_neg]
  rw [h3, pick_neg, map_neg, map_neg, norm_neg] at h2
  rw [abs_le]; constructor <;> linarith

end NonposCharge.Proofs.Mean
