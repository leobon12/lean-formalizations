import ConformalDimension.Chaos.Deficit

/-!
# Dyadic scales, grids, segment samples and a grid Borel–Cantelli lemma (packet PC3)

Bookkeeping for Proposition 6.2 (blueprint C §C.6.2), dyadic form:

* `sc m = 2^{-m}` (`sc_add : sc (m + n) = sc m / 2^n`, `sc_eq_exp : sc m = e^{-m log 2}`);
* the grid `bmGrid R m` of mesh `2^{-m}/(128√d)` in the box `[-R, R]^d` (HigherDimLFPP's `Osc.grid`), with
  `#bmGrid R m ≤ (256 R √d + 1)^d (2^d)^m` (`card_bmGrid_le`) and the rounding `bmRound R m` (error `≤ 2^{-m}/128`
  on `B̄(0, R)`);
* samples of a segment rounded to the grid (`segGrid`, at most `N + 1` points; every point of the segment is within
  `‖b − a‖/N + 2^{-m}/128` of one of them);
* `ae_eventually_forall_mem`: a Borel–Cantelli lemma for events indexed by grid points, with per-point bounds
  `K r^m` and `#G_m ≤ A B^m`, `B r < 1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
open HigherDimLFPP (Rd)

namespace ConformalDimension.BallMass

variable {d : ℕ}

/-! ### Dyadic scales -/

/-- The dyadic scale `s_m = 2^{-m}`. -/
def sc (m : ℕ) : ℝ := ((2 : ℝ) ^ m)⁻¹

theorem sc_pos (m : ℕ) : 0 < sc m := by unfold sc; positivity

theorem sc_le_one (m : ℕ) : sc m ≤ 1 := by
  unfold sc; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

theorem sc_add (m n : ℕ) : sc (m + n) = sc m / 2 ^ n := by
  unfold sc; rw [pow_add, mul_inv, div_eq_mul_inv]

theorem sc_succ (m : ℕ) : sc (m + 1) = sc m / 2 := by simpa using sc_add m 1

theorem sc_eq_exp (m : ℕ) : sc m = Real.exp (-(m * Real.log 2)) := by
  rw [sc, Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos]

theorem log_sc (m : ℕ) : Real.log (sc m) = -(m * Real.log 2) := by
  rw [sc_eq_exp, Real.log_exp]

theorem sc_rpow (m : ℕ) (x : ℝ) : sc m ^ x = Real.exp (-(m * Real.log 2) * x) := by
  rw [Real.rpow_def_of_pos (sc_pos m), log_sc]

theorem sc_strictAnti : StrictAnti sc := by
  intro m n hmn
  unfold sc
  exact inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀ (by norm_num) hmn)

theorem sc_anti {m n : ℕ} (h : m ≤ n) : sc n ≤ sc m := sc_strictAnti.antitone h

theorem inv_sc (m : ℕ) : (sc m)⁻¹ = 2 ^ m := by unfold sc; rw [inv_inv]

/-- `sc (m + n) ^ η = sc m ^ η · (2^{-η})^n`. -/
theorem sc_add_rpow (m n : ℕ) (η : ℝ) : sc (m + n) ^ η = sc m ^ η * ((2 : ℝ) ^ (-η)) ^ n := by
  rw [sc_rpow, sc_rpow, ← Real.rpow_natCast, Real.rpow_def_of_pos two_pos, ← Real.exp_mul, ← Real.exp_add]
  congr 1
  push_cast
  ring

/-- For every `ρ ∈ (0, 8]` there is `m` with `ρ/16 ≤ 2^{-m} < ρ/8`. -/
theorem exists_sc_near {ρ : ℝ} (hρ : 0 < ρ) (hρ8 : ρ ≤ 8) : ∃ m : ℕ, ρ / 16 ≤ sc m ∧ sc m < ρ / 8 := by
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (show (1 : ℝ) ≤ 8 / ρ by rw [le_div_iff₀ hρ]; linarith)
    (show (1 : ℝ) < 2 by norm_num)
  have hp : (0 : ℝ) < 2 ^ (n + 1) := by positivity
  refine ⟨n + 1, ?_, ?_⟩
  · rw [sc, le_inv_comm₀ (by positivity) hp, inv_div, le_div_iff₀ hρ, pow_succ]
    have h1 : (2 : ℝ) ^ n * ρ ≤ 8 := by rwa [le_div_iff₀ hρ] at hn1
    linarith
  · rw [sc, inv_lt_comm₀ hp (by positivity), inv_div]
    exact hn2

/-! ### Grids -/

/-- Membership in the box `[-R, R]^d` from the Euclidean norm. -/
theorem mem_box_of_norm_le {R : ℝ} {z : Rd d} (hz : ‖z‖ ≤ R) : z ∈ HigherDimLFPP.Osc.box 0 R := by
  intro i
  have h := PiLp.norm_apply_le z i
  simp only [PiLp.zero_apply, sub_zero, Real.norm_eq_abs] at h ⊢
  exact h.trans hz

/-- The mesh `2^{-m}/(128√d)` of the level-`m` grid. -/
def bmMesh (d : ℕ) (m : ℕ) : ℝ := sc m / (128 * √(d : ℝ))

theorem bmMesh_pos [NeZero d] (m : ℕ) : 0 < bmMesh d m :=
  div_pos (sc_pos m) (mul_pos (by norm_num) Chaos.sqrt_dim_pos)

/-- The grid of level `m` in `[-R, R]^d`: mesh `2^{-m}/(128√d)`. -/
def bmGrid (d : ℕ) (R : ℝ) (m : ℕ) : Finset (Rd d) := HigherDimLFPP.Osc.grid 0 R (bmMesh d m)

/-- Rounding to the level-`m` grid. -/
def bmRound (d : ℕ) (R : ℝ) (m : ℕ) (z : Rd d) : Rd d := HigherDimLFPP.Osc.gridOf 0 R (bmMesh d m) z

theorem bmRound_mem [NeZero d] {R : ℝ} (m : ℕ) {z : Rd d} (hz : ‖z‖ ≤ R) : bmRound d R m z ∈ bmGrid d R m :=
  HigherDimLFPP.Osc.gridOf_mem_grid 0 (bmMesh_pos m) (mem_box_of_norm_le hz)

theorem norm_sub_bmRound_le [NeZero d] {R : ℝ} (m : ℕ) {z : Rd d} (hz : ‖z‖ ≤ R) :
    ‖z - bmRound d R m z‖ ≤ sc m / 128 := by
  refine (HigherDimLFPP.Osc.norm_sub_gridOf_le 0 (bmMesh_pos m) (mem_box_of_norm_le hz)).trans (le_of_eq ?_)
  have hs := Chaos.sqrt_dim_pos (d := d)
  unfold bmMesh
  field_simp

/-- `#bmGrid R m ≤ (256 R √d + 1)^d (2^d)^m`. -/
theorem card_bmGrid_le [NeZero d] {R : ℝ} (hR : 0 ≤ R) (m : ℕ) :
    ((bmGrid d R m).card : ℝ) ≤ (256 * R * √(d : ℝ) + 1) ^ d * ((2 : ℝ) ^ d) ^ m := by
  refine (HigherDimLFPP.Osc.card_grid_le 0 hR (bmMesh_pos m)).trans ?_
  have hs := Chaos.sqrt_dim_pos (d := d)
  have e1 : 2 * R / bmMesh d m = 256 * R * √(d : ℝ) * 2 ^ m := by
    unfold bmMesh; rw [div_div_eq_mul_div, ← inv_sc m]; field_simp; ring
  rw [e1, ← pow_mul, mul_comm d m, pow_mul, ← mul_pow]
  have h1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  gcongr
  nlinarith [show 0 ≤ 256 * R * √(d : ℝ) by positivity]

/-! ### Segment samples -/

/-- The point `a + t (b − a)` of the segment `[a, b]`. -/
def segPt (a b : Rd d) (t : ℝ) : Rd d := a + t • (b - a)

/-- The segment `[a, b]` as the image of `[0, 1]`. -/
def seg (a b : Rd d) : Set (Rd d) := segPt a b '' Icc 0 1

theorem continuous_segPt (a b : Rd d) : Continuous (segPt a b) := by
  unfold segPt; fun_prop

theorem isCompact_seg (a b : Rd d) : IsCompact (seg a b) :=
  isCompact_Icc.image (continuous_segPt a b)

theorem isConnected_seg (a b : Rd d) : IsConnected (seg a b) :=
  (isConnected_Icc zero_le_one).image _ (continuous_segPt a b).continuousOn

theorem left_mem_seg (a b : Rd d) : a ∈ seg a b := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [segPt]⟩

theorem right_mem_seg (a b : Rd d) : b ∈ seg a b := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [segPt]⟩

theorem norm_segPt_sub (a b : Rd d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖segPt a b t - a‖ ≤ ‖b - a‖ := by
  rw [segPt, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

theorem norm_segPt_sub_segPt (a b : Rd d) (s t : ℝ) : ‖segPt a b s - segPt a b t‖ = |s - t| * ‖b - a‖ := by
  rw [segPt, segPt, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]

/-- The `N + 1` equally spaced samples of `[a, b]`, rounded to the level-`m` grid. -/
def segGrid (d : ℕ) (R : ℝ) (m : ℕ) (a b : Rd d) (N : ℕ) : Finset (Rd d) :=
  (Finset.range (N + 1)).image fun i : ℕ => bmRound d R m (segPt a b ((i : ℝ) / N))

theorem card_segGrid_le (R : ℝ) (m : ℕ) (a b : Rd d) (N : ℕ) : (segGrid d R m a b N).card ≤ N + 1 :=
  Finset.card_image_le.trans (Finset.card_range _).le

/-- Every point of the segment is within `‖b − a‖/N + 2^{-m}/128` of a rounded sample. -/
theorem exists_segGrid_near [NeZero d] {R : ℝ} (m : ℕ) {a b : Rd d} (hR : ‖a‖ + ‖b - a‖ ≤ R) {N : ℕ}
    (hN : 0 < N) {z : Rd d} (hz : z ∈ seg a b) :
    ∃ w ∈ segGrid d R m a b N, ‖z - w‖ ≤ ‖b - a‖ / N + sc m / 128 := by
  obtain ⟨t, ht, rfl⟩ := hz
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set i : ℕ := ⌊t * N⌋₊ with hi
  have hi1 : (i : ℝ) ≤ t * N := Nat.floor_le (mul_nonneg ht.1 hNr.le)
  have hi2 : t * N < i + 1 := Nat.lt_floor_add_one _
  have hiN : i ≤ N := by
    have : t * N ≤ N := by nlinarith [ht.2]
    exact Nat.floor_le_of_le (by exact_mod_cast this) |>.trans (le_of_eq (by simp))
  have hiI : (i : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hNr).2 (by exact_mod_cast hiN)⟩
  have hpR : ‖segPt a b ((i : ℝ) / N)‖ ≤ R := by
    have h1 := norm_segPt_sub a b hiI
    have h2 := norm_sub_norm_le (segPt a b ((i : ℝ) / N)) a
    linarith
  refine ⟨_, Finset.mem_image.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hiN), rfl⟩, ?_⟩
  have hround := norm_sub_bmRound_le (R := R) m hpR
  have hsamp : ‖segPt a b t - segPt a b ((i : ℝ) / N)‖ ≤ ‖b - a‖ / N := by
    rw [norm_segPt_sub_segPt]
    have habs : |t - (i : ℝ) / N| ≤ 1 / N := by
      have e : t - (i : ℝ) / N = (t * N - i) / N := by field_simp
      rw [e, abs_div, abs_of_pos hNr]
      refine div_le_div_of_nonneg_right ?_ hNr.le
      rw [abs_le]
      constructor <;> linarith
    calc |t - (i : ℝ) / N| * ‖b - a‖ ≤ 1 / N * ‖b - a‖ :=
          mul_le_mul_of_nonneg_right habs (norm_nonneg _)
      _ = ‖b - a‖ / N := by ring
  calc ‖segPt a b t - bmRound d R m (segPt a b ((i : ℝ) / N))‖
      ≤ ‖segPt a b t - segPt a b ((i : ℝ) / N)‖ +
          ‖segPt a b ((i : ℝ) / N) - bmRound d R m (segPt a b ((i : ℝ) / N))‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖b - a‖ / N + sc m / 128 := add_le_add hsamp hround

/-- Rounded samples stay within `‖b − a‖ + 2^{-m}/128` of `a`. -/
theorem norm_sub_of_mem_segGrid [NeZero d] {R : ℝ} {m : ℕ} {a b : Rd d} (hR : ‖a‖ + ‖b - a‖ ≤ R) {N : ℕ}
    {w : Rd d} (hw : w ∈ segGrid d R m a b N) : ‖w - a‖ ≤ ‖b - a‖ + sc m / 128 := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hw
  have hiN : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hiI : (i : ℝ) / N ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rcases Nat.eq_zero_or_pos N with hN | hN
    · simp [hN]
    · exact (div_le_one (Nat.cast_pos.2 hN)).2 (by exact_mod_cast hiN)
  have h1 := norm_segPt_sub a b hiI
  have hpR : ‖segPt a b ((i : ℝ) / N)‖ ≤ R := by
    have h2 := norm_sub_norm_le (segPt a b ((i : ℝ) / N)) a
    linarith
  have h3 := norm_sub_bmRound_le (R := R) m hpR
  rw [norm_sub_rev] at h3
  calc ‖bmRound d R m (segPt a b ((i : ℝ) / N)) - a‖
      ≤ ‖bmRound d R m (segPt a b ((i : ℝ) / N)) - segPt a b ((i : ℝ) / N)‖ +
          ‖segPt a b ((i : ℝ) / N) - a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ sc m / 128 + ‖b - a‖ := add_le_add h3 h1
    _ = ‖b - a‖ + sc m / 128 := by ring

theorem segGrid_subset_bmGrid [NeZero d] {R : ℝ} {m : ℕ} {a b : Rd d} (hR : ‖a‖ + ‖b - a‖ ≤ R) (N : ℕ) :
    segGrid d R m a b N ⊆ bmGrid d R m := by
  intro w hw
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hw
  have hiN : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hiI : (i : ℝ) / N ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rcases Nat.eq_zero_or_pos N with hN | hN
    · simp [hN]
    · exact (div_le_one (Nat.cast_pos.2 hN)).2 (by exact_mod_cast hiN)
  have h1 := norm_segPt_sub a b hiI
  have h2 := norm_sub_norm_le (segPt a b ((i : ℝ) / N)) a
  exact bmRound_mem m (by linarith)

/-! ### Borel–Cantelli over grids -/

/-- **Borel–Cantelli over grids**: if `#G_m ≤ A B^m` and every event `E m w` (`w ∈ G_m`) has probability at most
`K r^m` with `B r < 1`, then a.s., for all large `m`, no event `E m w` (`w ∈ G_m`) occurs. -/
theorem ae_eventually_forall_mem {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} (G : ℕ → Finset ι)
    (E : ℕ → ι → Set Ω) {A B K r : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K) (hr : 0 ≤ r) (hBr : B * r < 1)
    (hG : ∀ m, ((G m).card : ℝ) ≤ A * B ^ m) (hE : ∀ m, ∀ w ∈ G m, P (E m w) ≤ ENNReal.ofReal (K * r ^ m)) :
    ∀ᵐ ω ∂P, ∀ᶠ m in atTop, ∀ w ∈ G m, ω ∉ E m w := by
  set F : ℕ → Set Ω := fun m => ⋃ w ∈ G m, E m w with hF
  have hFm : ∀ m, P (F m) ≤ ENNReal.ofReal (A * K * (B * r) ^ m) := by
    intro m
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun w hw => hE m w hw).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ((G m).card : ℝ) * (K * r ^ m) ≤ A * B ^ m * (K * r ^ m) :=
          mul_le_mul_of_nonneg_right (hG m) (by positivity)
      _ = A * K * (B * r) ^ m := by rw [mul_pow]; ring
  have hs : Summable fun m : ℕ => A * K * (B * r) ^ m :=
    (summable_geometric_of_lt_one (by positivity) hBr).mul_left _
  have hsum : ∑' m, P (F m) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hFm)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω] with m hm w hw hwE
  exact hm (mem_biUnion hw hwE)

end ConformalDimension.BallMass
