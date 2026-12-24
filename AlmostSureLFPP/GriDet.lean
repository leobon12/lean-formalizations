import AlmostSureLFPP.GriCore

/-!
# Step B10, third part: all real cutoffs, one realization

`gr A n = n^{-A}` is the grid. `det`: comparison of geodesics on the grids for a dense family of weights, and small oscillation of the fields between the grid points, imply `LCon` in both directions for all small real cutoffs.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal

namespace AlmostSureLFPP.Gri
open Skel
variable {d : ℕ}

/-! ### The grid -/

/-- the grid point `n^{-A}`, as the cutoff of depth `A log₂ n` -/
def gr (A : ℝ) (n : ℕ) : Scale := dep (A * Real.logb 2 n)

theorem gr_val {A : ℝ} {n : ℕ} (hn : 1 ≤ n) : (gr A n).1 = (n : ℝ) ^ (-A) := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  change (2 : ℝ) ^ (-(A * Real.logb 2 n)) = _
  rw [show -(A * Real.logb 2 n) = Real.logb 2 n * -A by ring, Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) h]

theorem tendsto_depth {A : ℝ} (hA : 0 < A) : Tendsto (fun n : ℕ => A * Real.logb 2 n) atTop atTop :=
  ((Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop).const_mul_atTop hA

theorem tendsto_gr {A : ℝ} (hA : 0 < A) : Tendsto (gr A) atTop Assembly.smallScales := by
  rw [Assembly.smallScales, tendsto_comap_iff]
  exact (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp (tendsto_neg_atTop_atBot.comp (tendsto_depth hA))

/-- the interval between two grid points -/
def cell (A : ℝ) (n : ℕ) : Set ℝ := Icc ((n + 1 : ℝ) ^ (-A)) ((n : ℝ) ^ (-A))

theorem gr_mem {A : ℝ} (hA : 0 < A) {n : ℕ} (hn : 1 ≤ n) : (gr A n).1 ∈ cell A n := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  rw [gr_val hn]
  exact ⟨Real.rpow_le_rpow_of_nonpos h (by linarith) (by linarith), le_rfl⟩

/-- every small cutoff is in the cell of a large `n` -/
theorem eventually_cell {A : ℝ} (hA : 0 < A) {p : ℕ → Prop} (hp : ∀ᶠ n in atTop, p n) : ∀ᶠ ε : Scale in Assembly.smallScales, ∃ n : ℕ, 1 ≤ n ∧ p n ∧ ε.1 ∈ cell A n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hp
  have h0 : (0 : ℝ) < ((max N 1 : ℕ) : ℝ) := by exact_mod_cast lt_of_lt_of_le one_pos (le_max_right N 1)
  rw [Assembly.smallScales, eventually_comap]
  filter_upwards [gt_mem_nhds (Real.rpow_pos_of_pos h0 (-A))] with t ht ε hε
  subst hε
  have hε0 : 0 < ε.1 := ε.2
  set x := ε.1 ^ (-A⁻¹) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos hε0 _
  have hxA : x ^ (-A) = ε.1 := by rw [hx, ← Real.rpow_mul hε0.le]; simp [hA.ne']
  have h1 : ((max N 1 : ℕ) : ℝ) ≤ x := by
    by_contra hcon
    have := Real.rpow_le_rpow_of_nonpos hx0 (not_le.1 hcon).le (by linarith : -A ≤ 0)
    rw [hxA] at this
    exact absurd ht (not_lt.2 this)
  have h2 : max N 1 ≤ ⌊x⌋₊ := Nat.le_floor h1
  have h3 : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by exact_mod_cast lt_of_lt_of_le one_pos ((le_max_right N 1).trans h2)
  refine ⟨⌊x⌋₊, (le_max_right _ _).trans h2, hN _ ((le_max_left _ _).trans h2), ?_, ?_⟩
  · rw [← hxA]; exact Real.rpow_le_rpow_of_nonpos hx0 (Nat.lt_floor_add_one x).le (by linarith)
  · rw [← hxA]; exact Real.rpow_le_rpow_of_nonpos h3 (Nat.floor_le hx0.le) (by linarith)

/-! ### The weight which confines -/

/-- `0` on `Q_{m-2}`, `Λ` outside `Q_{m-1}` -/
def tgt (Λ m : ℝ) : C(Space d, ℝ) := ⟨fun x => Λ * min 1 (max 0 (‖WithLp.ofLp x‖ - (m - 2))), by
  have h : Continuous fun x : Space d => ‖WithLp.ofLp x‖ := (PiLp.continuous_ofLp 2 _).norm
  fun_prop⟩

theorem tgt_nonneg {Λ : ℝ} (hΛ : 0 ≤ Λ) (m : ℝ) (x : Space d) : 0 ≤ tgt Λ m x := mul_nonneg hΛ (le_min zero_le_one (le_max_left _ _))

theorem tgt_in {Λ m : ℝ} {x : Space d} (h : ‖WithLp.ofLp x‖ ≤ m - 2) : tgt Λ m x = 0 := by
  change Λ * min 1 (max 0 (‖WithLp.ofLp x‖ - (m - 2))) = 0
  rw [max_eq_left (by linarith), min_eq_right zero_le_one, mul_zero]

theorem tgt_out {Λ m : ℝ} {x : Space d} (h : m - 1 ≤ ‖WithLp.ofLp x‖) : tgt Λ m x = Λ := by
  change Λ * min 1 (max 0 (‖WithLp.ofLp x‖ - (m - 2))) = Λ
  rw [min_eq_left (le_max_of_le_right (by linarith)), mul_one]

/-! ### All real cutoffs -/

/-- the constant function -/
abbrev kst (c : ℝ) : C(Space d, ℝ) := ContinuousMap.const _ c

/-- what is known on the grids for one realization: for every weight `f_i`, factor `1+1/(k+1)`, cube `Q_m` and bound `M` there is a grid on which the geodesics have partners with errors `δ_n → 0` in both directions, and between whose points the fields have small oscillation -/
def OnGrid (ψ : ℝ) (D : ExtMetric (Space d)) (φ : Scale → C(Space d, ℝ)) (f : ℕ → C(Space d, ℝ)) (c : ℕ → ℝ) (g : ℕ → Scale → C(Space d, ℝ)) : Prop :=
  ∀ i k m M : ℕ, 1 ≤ m → 1 ≤ M → ∃ (A : ℝ) (δ : ℕ → ℝ), 0 < A ∧ (∀ n, 0 ≤ δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, GeoPart (Wt ψ D (f i - kst (c i))) (pathMet ψ (φ (gr A n) + (g i (gr A n) - kst (c i)))) m M (1 + 1 / ((k : ℝ) + 1)) (δ n) ∧
      GeoPart (pathMet ψ (φ (gr A n) + (g i (gr A n) - kst (c i)))) (Wt ψ D (f i - kst (c i))) m M (1 + 1 / ((k : ℝ) + 1)) (δ n)) ∧
    ∀ R η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ ε ε' : Scale, ε.1 ∈ cell A n → ε'.1 ∈ cell A n → ∀ x ∈ cbox (0 : Space d) R, |φ ε x - φ ε' x| ≤ η

section
variable {ψ : ℝ} {D : ExtMetric (Space d)} {φ : Scale → C(Space d, ℝ)} {f : ℕ → C(Space d, ℝ)} {c : ℕ → ℝ} {g : ℕ → Scale → C(Space d, ℝ)}

/-- from the grid to real cutoffs: the metric at the grid point is a weighted metric at the cutoff `ε`, the weight is close to `f_i - c_i` -/
theorem window (hg : ∀ i, ∀ η : ℝ, 0 < η → ∀ᶠ ε in Assembly.smallScales, ∀ x, |g i ε x - f i x| ≤ η) (H : OnGrid ψ D φ f c g) (i k m M : ℕ) (hm : 1 ≤ m) (hM : 1 ≤ M) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in Assembly.smallScales, ∃ (w : C(Space d, ℝ)) (δ : ℝ), 0 ≤ δ ∧ δ ≤ η ∧ (∀ x ∈ cbox (0 : Space d) (m + 1), |w x - (f i x - c i)| ≤ η) ∧
      GeoPart (Wt ψ D (f i - kst (c i))) (Wt ψ (pathMet ψ (φ ε)) w) m M (1 + 1 / ((k : ℝ) + 1)) δ ∧ GeoPart (Wt ψ (pathMet ψ (φ ε)) w) (Wt ψ D (f i - kst (c i))) m M (1 + 1 / ((k : ℝ) + 1)) δ := by
  obtain ⟨A, δ, hA, h0, h1, h2, h3⟩ := H i k m M hm hM
  filter_upwards [eventually_cell hA (h2.and ((h1.eventually (ge_mem_nhds hη)).and ((h3 (m + 1) (η / 2) (by positivity)).and ((tendsto_gr hA).eventually (hg i (η / 2) (by positivity))))))] with ε ⟨n, hn, ⟨h4, h5, h6, h7⟩, h8⟩
  have e : φ (gr A n) + (g i (gr A n) - kst (c i)) = φ ε + (φ (gr A n) - φ ε + (g i (gr A n) - kst (c i))) := by abel
  rw [e, pathMet_Wt] at h4
  refine ⟨_, δ n, h0 n, h5, fun x hx => ?_, h4.1, h4.2⟩
  have h9 := h6 _ ε (gr_mem hA hn) h8 x hx
  have h10 := h7 x
  simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.const_apply]
  rw [abs_le] at h9 h10 ⊢
  constructor <;> linarith [h9.1, h9.2, h10.1, h10.2]

theorem exists_bound (g : C(Space d, ℝ)) (R : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ cbox (0 : Space d) R, |g x| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_cbox (0 : Space d) R).exists_bound_of_continuousOn g.continuous.continuousOn
  exact ⟨max K 0, le_max_right _ _, fun x hx => (hK x hx).trans (le_max_left _ _)⟩

/-- one lower bound for the crossing cost of the layer, for `D` and for all small cutoffs -/
theorem crossings (hψ : 0 < ψ) (hD : IsLocallyRegular D) (hg : ∀ i, ∀ η : ℝ, 0 < η → ∀ᶠ ε in Assembly.smallScales, ∀ x, |g i ε x - f i x| ≤ η) (H : OnGrid ψ D φ f c g) (m : ℕ) (hm : 2 ≤ m) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ Cr D m c₀ ∧ ∀ᶠ ε in Assembly.smallScales, Cr (pathMet ψ (φ ε)) m c₀ := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨s, hs, hsep⟩ := exists_sep hD m hm'
  obtain ⟨K, hK0, hK⟩ := exists_bound (f 0 - kst (c 0)) (m + 1)
  set E := Real.exp (ψ * (2 * (K + 1))) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  set c₀ := s / (4 * E) with hc₀
  have h0 : 0 < c₀ := by positivity
  have h1 : 2 * E * c₀ = s / 2 := by rw [hc₀]; field_simp; norm_num
  have h2 : c₀ ≤ s := by nlinarith
  obtain ⟨M, hM⟩ := exists_nat_ge (Real.exp (ψ * (K + 1)) * c₀)
  refine ⟨c₀, h0, Cr_of_sep fun x y hx hy => (ENNReal.ofReal_le_ofReal h2).trans (hsep x y hx hy), ?_⟩
  filter_upwards [window hg H 0 0 m (max M 1) (by omega) (le_max_right _ _) (η := 1 / 4) (by norm_num)] with ε ⟨w, δ, h3, h4, h5, _, h6⟩
  have e : (1 : ℝ) + 1 / (((0 : ℕ) : ℝ) + 1) = 1 + 1 := by norm_num
  rw [e] at h6
  refine cross_of_geo hψ (pathMet_isLocallyRegular ψ _) hD hm' (K := K + 1) (fun x hx => ?_) (fun x hx => ?_) hsep hs h6 h3 h4 (hM.trans (by exact_mod_cast le_max_left M 1)) (by rw [← hE, h1]; linarith)
  · have h7 := (abs_le.1 (hK x hx)).2
    have h8 := (abs_le.1 (h5 x hx)).2
    simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply] at h7
    linarith
  · linarith [(abs_le.1 (hK x hx)).1]

/-- **LCON for one realization.** -/
theorem det (hd : 0 < d) (hψ : 0 < ψ) (hD : IsLocallyRegular D) (hf : IsDir f) (hg : ∀ i, ∀ η : ℝ, 0 < η → ∀ᶠ ε in Assembly.smallScales, ∀ x, |g i ε x - f i x| ≤ η) (H : OnGrid ψ D φ f c g) (R M ρ : ℝ) (hρ : 0 < ρ) :
    ∀ᶠ ε in Assembly.smallScales, LCon (pathMet ψ (φ ε)) D R M ρ ∧ LCon D (pathMet ψ (φ ε)) R M ρ := by
  rcases lt_or_ge R 0 with hR | hR
  · have h : ∀ F G : ExtMetric (Space d), LCon F G R M ρ := fun F G P a b hP _ => absurd ((abs_nonneg _).trans (hP.3 (left_mem_Icc.2 hP.1.1) ⟨0, hd⟩)) (not_le.2 hR)
    exact Eventually.of_forall fun ε => ⟨h _ _, h _ _⟩
  -- the cube
  set m := ⌈R⌉₊ + 2 with hmdef
  have hm2 : (2 : ℝ) ≤ m := by rw [hmdef]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈R⌉₊]
  have hRm : R ≤ m - 2 := by rw [hmdef]; push_cast; linarith [Nat.le_ceil R]
  have hmR : (m : ℝ) ≤ R + 3 := by rw [hmdef]; push_cast; linarith [Nat.ceil_lt_add_one hR]
  obtain ⟨c₀, hc₀, hcD, hcT⟩ := crossings hψ hD hg H m (by omega)
  -- the accuracies
  set t := √(1 + ρ) with ht
  have ht1 : 1 < t := by rw [ht, Real.lt_sqrt zero_le_one]; linarith
  have htt : t * t = 1 + ρ := Real.mul_self_sqrt (by linarith)
  set s := Real.log t / (2 * ψ) with hs
  have hs0 : 0 < s := div_pos (Real.log_pos ht1) (by positivity)
  have hst : Real.exp (ψ * (2 * s)) = t := by
    rw [show ψ * (2 * s) = Real.log t by rw [hs]; field_simp, Real.exp_log (by linarith)]
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < t - 1 by linarith)
  have hfac : (1 + 1 / ((k : ℝ) + 1)) * Real.exp (ψ * (2 * s)) ≤ 1 + ρ := by rw [hst, ← htt]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  -- the height of the weight
  set M₁ := max M 1 with hM₁
  set B := Real.exp (ψ * s) * M₁ with hB
  have hB0 : 0 < B := mul_pos (Real.exp_pos _) (lt_of_lt_of_le one_pos (le_max_right _ _))
  set Λ := s + (B + 1) / (ψ * c₀) + s with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hlam : Real.exp (ψ * s) * M₁ < Real.exp (ψ * (Λ - s)) * c₀ := by
    have h1 : ψ * (Λ - s) = ψ * s + (B + 1) / c₀ := by rw [hΛ]; field_simp; ring
    have h2 : (B + 1) / c₀ < Real.exp (ψ * (Λ - s)) := by
      have h3 : 0 < ψ * s := by positivity
      linarith [Real.add_one_le_exp (ψ * (Λ - s))]
    have h4 := mul_lt_mul_of_pos_right h2 hc₀
    rw [div_mul_cancel₀ _ hc₀.ne'] at h4
    linarith
  obtain ⟨i, hi⟩ := hf (tgt Λ m) (m + 1) (s / 2) (by positivity)
  obtain ⟨M', hM'⟩ := exists_nat_ge (Real.exp (ψ * (s - c i)) * M₁)
  have hM'' : Real.exp (ψ * (s - c i)) * M₁ ≤ ((max M' 1 : ℕ) : ℝ) := hM'.trans (by exact_mod_cast le_max_left M' 1)
  have hmono : ∀ {F G : ExtMetric (Space d)}, LCon F G R M₁ ρ → LCon F G R M ρ := fun h P a b hP hL => h P a b hP (hL.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  -- both weights are within `s` of `tgt - c`
  have hsub : ∀ {r : ℝ}, r ≤ m + 1 → cbox (0 : Space d) r ⊆ cbox 0 (m + 1) := fun h => cbox_mono _ h
  have w1 : ∀ w : C(Space d, ℝ), (∀ x ∈ cbox (0 : Space d) (m + 1), |w x - (tgt Λ m x - c i)| ≤ s) → (∀ x ∈ cbox (0 : Space d) (m - 2), w x ≤ s - c i) ∧
      (∀ x : Space d, (m : ℝ) - 1 ≤ ‖WithLp.ofLp x‖ → ‖WithLp.ofLp x‖ ≤ m → Λ - s - c i ≤ w x) ∧ ∀ x ∈ cbox (0 : Space d) (m + 1), -(s + c i) ≤ w x := fun w hw => by
    refine ⟨fun x hx => ?_, fun x h1 h2 => ?_, fun x hx => ?_⟩
    · have h3 := (abs_le.1 (hw x (hsub (by linarith) hx))).2
      rw [tgt_in ((mem_cbox_zero_iff (by linarith)).1 hx)] at h3; linarith
    · have h3 := (abs_le.1 (hw x ((mem_cbox_zero_iff (by linarith)).2 (by linarith)))).1
      rw [tgt_out h1] at h3; linarith
    · linarith [(abs_le.1 (hw x hx)).1, tgt_nonneg hΛ0 (m : ℝ) x]
  obtain ⟨a1, a2, a3⟩ := w1 (f i - kst (c i)) fun x hx => by
    have := hi x hx
    simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply, sub_sub_sub_cancel_right]; linarith
  filter_upwards [hcT, window hg H i k m (max M' 1) (by omega) (le_max_right _ _) (η := min (s / 2) (min ρ 1)) (by positivity)] with ε hcε ⟨w, δ, h3, h4, h5, h6, h7⟩
  obtain ⟨b1, b2, b3⟩ := w1 w fun x hx => by
    have h8 := (h5 x hx).trans (min_le_left _ _)
    have h9 := hi x hx
    rw [abs_le] at h8 h9 ⊢
    constructor <;> linarith [h8.1, h8.2, h9.1, h9.2]
  have hδρ : δ ≤ ρ := h4.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ1 : δ ≤ 1 := h4.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hu : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
  have hT := pathMet_isLocallyRegular ψ (φ ε)
  exact ⟨hmono (lcon_core hψ hT hD hm2 hR hRm hmR b1 b2 a3 hc₀ hcε hlam hM'' h7 h3 hδρ hδ1 hu hfac),
    hmono (lcon_core hψ hD hT hm2 hR hRm hmR a1 a2 b3 hc₀ hcD hlam hM'' h6 h3 hδρ hδ1 hu hfac)⟩

end
end AlmostSureLFPP.Gri
