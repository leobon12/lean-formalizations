import ThickPoints.SkelRT7

/-! Step H9, part 1: the limit of the walk, for one `ω` (no probability): `X_n(x) → x + ver (Y x)`, uniformly in the starting point `x`, `|X - X_n| ≤ ℓ_n / 2`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open scoped RealInnerProductSpace NNReal ENNReal

namespace ThickPoints.Mc
open RT7

variable {d m k : ℕ} {Ω : Type*}

lemma norm_phi_le (w : Space m) : ‖phi w‖ ≤ 1 := by
  have h : 0 < 1 + ‖w‖ := by positivity
  rw [phi, norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_le_iff₀ h]
  linarith

lemma continuous_phi : Continuous (phi (m := m)) := by
  have h : Continuous fun w : Space m => (1 + ‖w‖)⁻¹ :=
    (continuous_const.add continuous_norm).inv₀ fun w => (by positivity : (0 : ℝ) < 1 + ‖w‖).ne'
  exact h.smul continuous_id

lemma continuous_incr (c a : ℝ) : Continuous fun w : Space m => c • phi (a • w) := by
  have h := continuous_phi (m := m)
  fun_prop

lemma ell_eq (J : ℕ) (ℓ₀ : ℝ) (i : ℕ) : ell J ℓ₀ i = ℓ₀ * ((2 : ℝ)⁻¹ ^ J) ^ i := by rw [ell, pow_mul]

lemma ell_pos {J : ℕ} {ℓ₀ : ℝ} (h : 0 < ℓ₀) (i : ℕ) : 0 < ell J ℓ₀ i := by unfold ell; positivity

lemma ratio_le {J : ℕ} (hJ : 1 ≤ J) : (2 : ℝ)⁻¹ ^ J ≤ 1 / 2 := by
  calc (2 : ℝ)⁻¹ ^ J ≤ 2⁻¹ ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hJ
    _ = 1 / 2 := by norm_num

/-- The `i`-th vertical step of the walk. -/
def step (j : Space m →ₗᵢ[ℝ] Space d) (J : ℕ) (ℓ₀ θ : ℝ) (g : ℕ → Space d → Ω → Space m) (x : Space d) (ω : Ω) (i : ℕ) : Space m :=
  (θ * ell J ℓ₀ i) • phi ((√m)⁻¹ • g i (walk j J ℓ₀ θ g x ω i) ω)

/-- The total vertical displacement. -/
def disp (j : Space m →ₗᵢ[ℝ] Space d) (J : ℕ) (ℓ₀ θ : ℝ) (g : ℕ → Space d → Ω → Space m) (x : Space d) (ω : Ω) : Space m :=
  ∑' i, step j J ℓ₀ θ g x ω i

/-- The limit of the walk. -/
def lim (j : Space m →ₗᵢ[ℝ] Space d) (J : ℕ) (ℓ₀ θ : ℝ) (g : ℕ → Space d → Ω → Space m) (x : Space d) (ω : Ω) : Space d :=
  x + j (disp j J ℓ₀ θ g x ω)

variable {j : Space m →ₗᵢ[ℝ] Space d} {J : ℕ} {ℓ₀ θ : ℝ} {g : ℕ → Space d → Ω → Space m}

lemma walk_eq (x : Space d) (ω : Ω) (n : ℕ) :
    walk j J ℓ₀ θ g x ω n = x + j (∑ i ∈ Finset.range n, step j J ℓ₀ θ g x ω i) := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    rw [Finset.sum_range_succ, map_add, ← add_assoc, ← ih, step, map_smul]
    rfl

lemma norm_step_le (hℓ : 0 < ℓ₀) (hθ : 0 < θ) (x : Space d) (ω : Ω) (i : ℕ) :
    ‖step j J ℓ₀ θ g x ω i‖ ≤ θ * ℓ₀ * ((2 : ℝ)⁻¹ ^ J) ^ i := by
  have h : 0 < θ * ell J ℓ₀ i := mul_pos hθ (ell_pos hℓ i)
  rw [step, norm_smul, Real.norm_of_nonneg h.le, mul_assoc θ ℓ₀, ← ell_eq]
  exact mul_le_of_le_one_right h.le (norm_phi_le _)

lemma summable_bound (hJ : 1 ≤ J) : Summable fun i : ℕ => θ * ℓ₀ * ((2 : ℝ)⁻¹ ^ J) ^ i :=
  (summable_geometric_of_lt_one (by positivity) (by linarith [ratio_le hJ])).mul_left _

lemma summable_step (hJ : 1 ≤ J) (hℓ : 0 < ℓ₀) (hθ : 0 < θ) (x : Space d) (ω : Ω) : Summable (step j J ℓ₀ θ g x ω) :=
  Summable.of_norm_bounded (summable_bound hJ) (norm_step_le hℓ hθ x ω)

lemma norm_sum_sub_disp_le (hJ : 1 ≤ J) (hℓ : 0 < ℓ₀) (hθ : 0 < θ) (hθ' : θ ≤ 1 / 4) (x : Space d) (ω : Ω) (n : ℕ) :
    ‖∑ i ∈ Finset.range n, step j J ℓ₀ θ g x ω i - disp j J ℓ₀ θ g x ω‖ ≤ ell J ℓ₀ n / 2 := by
  have hr := ratio_le hJ
  have h := dist_le_of_le_geometric_of_tendsto ((2 : ℝ)⁻¹ ^ J) (θ * ℓ₀) (by linarith)
    (f := fun n => ∑ i ∈ Finset.range n, step j J ℓ₀ θ g x ω i) (a := disp j J ℓ₀ θ g x ω)
    (fun n => by
      rw [Finset.sum_range_succ, dist_self_add_right]
      exact norm_step_le hℓ hθ x ω n) (summable_step hJ hℓ hθ x ω).hasSum.tendsto_sum_nat n
  rw [dist_eq_norm] at h
  refine h.trans ?_
  rw [mul_assoc, ← ell_eq, div_le_iff₀ (by linarith)]
  have := ell_pos (J := J) hℓ n
  nlinarith

lemma norm_walk_sub_lim_le (hJ : 1 ≤ J) (hℓ : 0 < ℓ₀) (hθ : 0 < θ) (hθ' : θ ≤ 1 / 4) (x : Space d) (ω : Ω) (n : ℕ) :
    ‖walk j J ℓ₀ θ g x ω n - lim j J ℓ₀ θ g x ω‖ ≤ ell J ℓ₀ n / 2 := by
  rw [walk_eq, lim, add_sub_add_left_eq_sub, ← map_sub, j.norm_map]
  exact norm_sum_sub_disp_le hJ hℓ hθ hθ' x ω n

lemma norm_disp_le (hJ : 1 ≤ J) (hℓ : 0 < ℓ₀) (hθ : 0 < θ) (hθ' : θ ≤ 1 / 4) (x : Space d) (ω : Ω) : ‖disp j J ℓ₀ θ g x ω‖ ≤ ℓ₀ := by
  have h := norm_sum_sub_disp_le (j := j) (g := g) hJ hℓ hθ hθ' x ω 0
  simp only [Finset.range_zero, Finset.sum_empty, zero_sub, norm_neg, ell, mul_zero, pow_zero, mul_one] at h
  linarith

lemma tendsto_walk (x : Space d) (ω : Ω) (hJ : 1 ≤ J) (hℓ : 0 < ℓ₀) (hθ : 0 < θ) :
    Tendsto (walk j J ℓ₀ θ g x ω) atTop (𝓝 (lim j J ℓ₀ θ g x ω)) := by
  have h : walk j J ℓ₀ θ g x ω = fun n => x + j (∑ i ∈ Finset.range n, step j J ℓ₀ θ g x ω i) := funext (walk_eq x ω)
  rw [h]
  exact tendsto_const_nhds.add ((j.continuous.tendsto _).comp (summable_step hJ hℓ hθ x ω).hasSum.tendsto_sum_nat)

lemma continuous_walk (hg : ∀ i ω, Continuous fun x => g i x ω) (ω : Ω) (n : ℕ) : Continuous fun x => walk j J ℓ₀ θ g x ω n := by
  induction n with
  | zero => exact continuous_id
  | succ n ih =>
    have h : (fun x => walk j J ℓ₀ θ g x ω (n + 1)) = fun x => walk j J ℓ₀ θ g x ω n + j (step j J ℓ₀ θ g x ω n) := by
      funext x; rw [step, map_smul]; rfl
    rw [h]
    exact ih.add (j.continuous.comp ((continuous_incr _ _).comp ((hg n ω).comp ih)))

lemma measurable_walk [MeasurableSpace Ω] (hg : ∀ i ω, Continuous fun x => g i x ω) (hm : ∀ i x, Measurable (g i x)) (x : Space d) (n : ℕ) :
    Measurable fun ω => walk j J ℓ₀ θ g x ω n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h : Measurable (Function.uncurry (g n)) := measurable_uncurry_of_continuous_of_measurable (hg n) (hm n)
    have h' : Measurable fun ω => g n (walk j J ℓ₀ θ g x ω n) ω := h.comp (ih.prodMk measurable_id)
    have e : (fun ω => walk j J ℓ₀ θ g x ω (n + 1)) = fun ω => walk j J ℓ₀ θ g x ω n + j (step j J ℓ₀ θ g x ω n) := by
      funext ω; rw [step, map_smul]; rfl
    rw [e]
    exact ih.add (j.continuous.measurable.comp ((continuous_incr _ _).measurable.comp h'))

lemma continuous_disp (hg : ∀ i ω, Continuous fun x => g i x ω) (hJ : 1 ≤ J) (hℓ : 0 < ℓ₀) (hθ : 0 < θ) (ω : Ω) :
    Continuous fun x => disp j J ℓ₀ θ g x ω :=
  continuous_tsum (fun i => (continuous_incr _ _).comp ((hg i ω).comp (continuous_walk hg ω i)))
    (summable_bound hJ) fun i x => norm_step_le hℓ hθ x ω i

end ThickPoints.Mc
