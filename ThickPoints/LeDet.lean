import ThickPoints.LeDefs
import NonposCharge.Proofs.S02BandCov
import AlmostSureLFPP.NzrFinite
import PositiveQMetric.S03.DistanceLaws
import HigherDimLQGMetric.DGZ.Functionals

/-!
# L3, the deterministic part: potentials, comparison of weights, orders, chains
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge
open scoped NNReal ENNReal

namespace ThickPoints.Le

variable {d : ℕ}

/-! ### Orders -/

theorem bandTime_nonneg (n : ℕ) : 0 ≤ bandTime n := mul_nonneg n.cast_nonneg (Real.log_pos one_lt_two).le

theorem two_rpow (a : ℝ) : (2 : ℝ) ^ a = Real.exp (a * Real.log 2) := by rw [Real.rpow_def_of_pos two_pos, mul_comm]

/-- A polynomial factor and a constant do not change the order. -/
theorem atMost_of {D : ℕ → ℝ≥0∞} {c : ℝ} (h : ∀ ε > 0, ∃ A : ℝ, ∀ᶠ n : ℕ in atTop, D n ≤ ((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp ((c + ε) * bandTime n + A))) :
    AtMost D c := by
  intro ε hε
  obtain ⟨A, hA⟩ := h (ε / 2) (half_pos hε)
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  set η := ε / 2 * Real.log 2 with hη
  have hη0 : 0 < η := by positivity
  have h1 : Tendsto (fun n : ℕ => (((n : ℝ) + 1) * Real.exp A) * Real.exp (-(η * n))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => η * (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hη0
    have h3 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h2).const_mul (Real.exp A / η)
    have h4 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).const_mul (Real.exp A)
    have h5 := h3.add h4
    simp only [mul_zero, add_zero] at h5
    refine h5.congr fun n => ?_
    simp only [Function.comp, pow_one]
    field_simp
  filter_upwards [hA, h1.eventually (gt_mem_nhds one_pos)] with n h2 h3
  refine h2.trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : Real.exp ((c + ε) * bandTime n) = Real.exp ((c + ε / 2) * bandTime n) * Real.exp (η * n) := by
    rw [← Real.exp_add]; congr 1; rw [hη, bandTime]; ring
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)] at h3
  rw [h4, Real.exp_add]
  push_cast
  have := mul_le_mul_of_nonneg_left h3.le (Real.exp_pos ((c + ε / 2) * bandTime n)).le
  linarith

theorem AtMost.add {D E : ℕ → ℝ≥0∞} {c : ℝ} (hD : AtMost D c) (hE : AtMost E c) : AtMost (fun n => D n + E n) c := by
  refine atMost_of fun ε hε => ⟨0, ?_⟩
  filter_upwards [hD ε hε, hE ε hε, eventually_ge_atTop 1] with n h1 h2 h3
  rw [add_zero]
  calc D n + E n ≤ 2 * ENNReal.ofReal (Real.exp ((c + ε) * bandTime n)) := by rw [two_mul]; exact add_le_add h1 h2
    _ ≤ _ := by
      gcongr
      exact_mod_cast (by omega : 2 ≤ n + 1)

theorem AtMost.mono {D E : ℕ → ℝ≥0∞} {c : ℝ} (hD : AtMost D c) (h : ∀ n, E n ≤ D n) : AtMost E c := fun ε hε => (hD ε hε).mono fun n hn => (h n).trans hn

/-! ### Distances -/

/-- One edge: a pointwise bound for the field and a bound for the distance of the other field. -/
theorem edge_le {ξ c L : ℝ} (hξ : 0 < ξ) {f g : Space d → ℝ} {A V : Set (Space d)} (hAV : A ⊆ V) (h : ∀ z ∈ A, f z ≤ g z + c) {a b : Space d}
    (hD : weightedDistanceIn ξ g A a b ≤ ENNReal.ofReal (Real.exp L)) : weightedDistanceIn ξ f V a b ≤ ENNReal.ofReal (Real.exp (ξ * c + L)) := by
  refine (weightedDistanceIn_anti ξ f hAV a b).trans ((AlmostSureLFPP.Nzr.weightedDistanceIn_le_mul (g := g) (η := ξ * c) (fun z hz => ?_) a b).trans ?_)
  · have := mul_le_mul_of_nonneg_left (h z hz) hξ.le
    linarith
  · rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul_right hD _

/-- The distance of the zero field in a convex set. -/
theorem zero_dist_le (ξ : ℝ) {V : Set (Space d)} (hV : Convex ℝ V) {a b : Space d} (ha : a ∈ V) (hb : b ∈ V) : weightedDistanceIn ξ (fun _ => 0) V a b ≤ ENNReal.ofReal ‖b - a‖ := by
  rw [weightedDistanceIn_eq_ofReal ξ continuous_const (HigherDimLFPP.PcwJoined.of_convex hV ha hb)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := HigherDimLQGMetric.DGZ.lfppDistOn_le_exp_mul_norm_of_convex (ξ := ξ) (φ := fun _ : Space d => (0 : ℝ)) continuous_const hV ha hb (M := 0) (fun z _ => by simp)
  rwa [Real.exp_zero, one_mul] at h1

/-- A chain of `n` edges and a last one, all of length at most `B`. -/
theorem chain_le (ξ : ℝ) {φ : Space d → ℝ} (hφ : Continuous φ) {V : Set (Space d)} (p : ℕ → Space d) (h0 : p 0 ∈ V) (x : Space d) (n : ℕ) (B : ℝ≥0∞)
    (h : ∀ k < n, weightedDistanceIn ξ φ V (p k) (p (k + 1)) ≤ B) (hx : weightedDistanceIn ξ φ V (p n) x ≤ B) : weightedDistanceIn ξ φ V (p 0) x ≤ ((n + 1 : ℕ) : ℝ≥0∞) * B := by
  have key : ∀ m ≤ n, weightedDistanceIn ξ φ V (p 0) (p m) ≤ (m : ℝ≥0∞) * B := by
    intro m
    induction m with
    | zero => intro _; rw [weightedDistanceIn_self ξ φ h0]; exact zero_le
    | succ m ih =>
      intro hm
      refine (weightedDistanceIn_triangle ξ hφ V _ (p m) _).trans ?_
      push_cast
      rw [add_mul, one_mul]
      exact add_le_add (ih (by omega)) (h m (by omega))
  refine (weightedDistanceIn_triangle ξ hφ V _ (p n) _).trans ?_
  push_cast
  rw [add_mul, one_mul]
  exact add_le_add (key n le_rfl) hx

/-! ### The potentials -/

variable [NeZero d] {K : NoiseKernel d}

/-- The bounds for the potentials `C_n(z,x)`, `n` an integer. -/
theorem exists_cov_bounds.{w} (K : NoiseKernel d) : ∃ M : ℝ, 0 ≤ M ∧ ∀ {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (n : ℕ) (z x : Space d),
    0 ≤ S.bandCov 0 n z x ∧ S.bandCov 0 n z x ≤ bandTime n ∧ (∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ρ ≤ ‖z - x‖ → S.bandCov 0 n z x ≤ Real.log (1 / ρ) + M) ∧
      ∀ k ≤ n, ‖z - x‖ ≤ 2 * (2 : ℝ) ^ (-(k : ℝ)) → bandTime k - M ≤ S.bandCov 0 n z x := by
  obtain ⟨L, hL0, hL⟩ := kernelCovariance_quadraticBound K
  obtain ⟨R, hR⟩ := Proofs.exists_isKernelRadius K
  have hlogR : 0 < Real.log (2 * R) := Real.log_pos (by linarith [hR.1])
  refine ⟨2 * L + Real.log (2 * R), by positivity, fun {Ω _ P} S n z x => ?_⟩
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h1 : (2 : ℝ) ^ (-(0 : ℝ)) = 1 := by rw [neg_zero, Real.rpow_zero]
  have hpos : ∀ k : ℕ, 0 < (2 : ℝ) ^ (-(k : ℝ)) := fun k => Proofs.scale_pos _
  have hle : ∀ k : ℕ, (2 : ℝ) ^ (-(k : ℝ)) ≤ 1 := fun k => h1 ▸ Proofs.scale_le k.cast_nonneg
  have hlog : ∀ k : ℕ, Real.log (1 / (2 : ℝ) ^ (-(k : ℝ))) = bandTime k := fun k => by
    have := Proofs.log_scale_div 0 k
    rwa [h1, sub_zero] at this
  rw [Proofs.bandCov_eq_covInt S hn, h1]
  refine ⟨Proofs.covInt_nonneg K _ (hpos n) (hle n), (hlog n) ▸ Proofs.covInt_le K _ (hpos n) (hle n), fun ρ hρ hρ1 hz => ?_, fun k hk hz => ?_⟩
  · rcases le_total ρ ((2 : ℝ) ^ (-(n : ℝ))) with h | h
    · have := Proofs.covInt_le K (z - x) (hpos n) (hle n)
      have h2 : Real.log (1 / (2 : ℝ) ^ (-(n : ℝ))) ≤ Real.log (1 / ρ) := Real.log_le_log (by have := hpos n; positivity) (one_div_le_one_div_of_le hρ h)
      linarith
    · have h2 := Proofs.covInt_add K (z - x) (hpos n) h hρ1
      have h3 := Proofs.covInt_add K (z - x) (hpos n) h hz
      have h4 := Proofs.covInt_nonneg K (z - x) hρ hz
      have h5 := Proofs.covInt_below_le hR (hpos n) (h.trans hz)
      have h6 := Proofs.covInt_le K (z - x) hρ hρ1
      linarith
  · have hkn : (2 : ℝ) ^ (-(n : ℝ)) ≤ (2 : ℝ) ^ (-(k : ℝ)) := Proofs.scale_le (Nat.cast_le.2 hk)
    have h2 := Proofs.covInt_add K (z - x) (hpos n) hkn (hle k)
    have h3 := Proofs.covInt_nonneg K (z - x) (hpos n) hkn
    have h4 := Proofs.log_sub_covInt_le K hL0 (fun v => (hL v).2) z x (hpos k) (hle k)
    rw [hlog] at h4
    have h5 : L * ‖z - x‖ ^ 2 / ((2 : ℝ) ^ (-(k : ℝ))) ^ 2 / 2 ≤ 2 * L := by
      rw [div_le_iff₀ two_pos, div_le_iff₀ (pow_pos (hpos k) 2)]
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) hL0
      linarith
    linarith

/-- The value of the inserted field when the potentials are near `τ` and near `0`. -/
theorem inserted_le (β : ℝ) {h h' g η τ M c₁ c₂ : ℝ} (hh : h = h' + g) (h1 : |h'| ≤ η) (h2 : |c₁ - τ| ≤ M) (h3 : |c₂| ≤ M) :
    h - β * c₁ - β * c₂ ≤ g + (η - β * τ + 2 * |β| * M) := by
  have h4 : -(β * (c₁ - τ)) ≤ |β| * M := (neg_le_abs _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)))
  have h5 : -(β * c₂) ≤ |β| * M := (neg_le_abs _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)))
  have h6 := le_abs_self h'
  rw [hh]; linarith

end ThickPoints.Le
