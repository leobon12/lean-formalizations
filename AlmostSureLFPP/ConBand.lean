import AlmostSureLFPP.ConStep

/-!
# Step B8, part 5: the bands, for large depths

Bands `[⌈b_i w/2⌉, ⌊b_i w⌋]` at depth `w`, `b_i = 8^{-i}/128`; `era w i` is the error allowed before the band `i`.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology AlmostSureLFPP.Skel

namespace AlmostSureLFPP.Con

/-- `b_i = 8^{-i}/128` -/
def bb (i : ℕ) : ℝ := 1 / 128 * (1 / 8) ^ i

theorem bb_pos (i : ℕ) : 0 < bb i := by unfold bb; positivity
theorem bb_succ (i : ℕ) : bb (i + 1) = bb i / 8 := by unfold bb; rw [pow_succ]; ring
theorem bb_anti {i j : ℕ} (h : i ≤ j) : bb j ≤ bb i := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) (by norm_num)
theorem bb_le (i : ℕ) : bb i ≤ 1 / 128 := (bb_anti (Nat.zero_le i)).trans (by unfold bb; norm_num)

def bLo (w : ℝ) (i : ℕ) : ℕ := ⌈bb i / 2 * w⌉₊
def bTop (w : ℝ) (i : ℕ) : ℕ := ⌊bb i * w⌋₊

/-- the error before the band `i` -/
def era (w : ℝ) : ℕ → ℝ
  | 0 => (2 : ℝ) ^ (-((⌊w / 8⌋₊ : ℝ) / 8))
  | i + 1 => 1000 * rad (bLo w i)

theorem era_nonneg (w : ℝ) : ∀ i, 0 ≤ era w i
  | 0 => Real.rpow_nonneg two_pos.le _
  | i + 1 => by have := rad_pos (bLo w i); rw [era]; linarith

theorem ev_pow {c A : ℝ} (hc : 0 < c) : ∀ᶠ w : ℝ in atTop, A ≤ (2 : ℝ) ^ (c * w) :=
  ((tendsto_rpow_atTop_of_base_gt_one 2 one_lt_two).comp (tendsto_id.const_mul_atTop hc)).eventually (eventually_ge_atTop A)

theorem rad_real (j : ℕ) : (rad j : ℝ) = (2 : ℝ) ^ (-(j : ℝ)) := rfl

theorem rad_bLo_le {w : ℝ} (i : ℕ) : (rad (bLo w i) : ℝ) ≤ (2 : ℝ) ^ (-(bb i / 2 * w)) :=
  Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (Nat.le_ceil _))

theorem le_rad_bTop {w : ℝ} (hw : 0 ≤ w) (i : ℕ) : (2 : ℝ) ^ (-(bb i * w)) ≤ rad (bTop w i) :=
  Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (Nat.floor_le (mul_nonneg (bb_pos i).le hw)))

/-- the facts about one band at large depth -/
structure BandOK (w η : ℝ) (m₁ i : ℕ) : Prop where
  top : m₁ ≤ bTop w i
  lo : 8 ≤ bLo w i
  four : 4 * (bTop w i : ℝ) ≤ w
  ne : bLo w i ≤ bTop w i
  card : bb i / 4 * w ≤ ((Finset.Icc (bLo w i) (bTop w i)).card : ℝ)
  card' : bTop w i ≤ 4 * (Finset.Icc (bLo w i) (bTop w i)).card
  rate : bb i * w - 1 ≤ bTop w i
  err : era w i ≤ η * rad (bTop w i)

theorem ev_band {η : ℝ} (hη : 0 < η) (m₁ i : ℕ) : ∀ᶠ w : ℝ in atTop, BandOK w η m₁ i := by
  have hb := bb_pos i
  have hb' := bb_le i
  have herr : ∀ᶠ w : ℝ in atTop, era w i ≤ η * rad (bTop w i) := by
    cases i with
    | zero =>
      filter_upwards [ev_pow (c := 1 / 128) (A := 2 / η) (by norm_num), eventually_ge_atTop 0] with w h1 h2
      rw [div_le_iff₀ hη] at h1
      have h3 : era w 0 ≤ (2 : ℝ) ^ (1 + -(1 / 64 * w)) := Real.rpow_le_rpow_of_exponent_le one_le_two (by have := Nat.lt_floor_add_one (w / 8); linarith)
      have h4 := le_rad_bTop h2 0
      rw [show bb 0 = 1 / 128 by unfold bb; norm_num] at h4
      have h5 : (2 : ℝ) ^ (1 + -(1 / 64 * w)) = 2 * ((2 : ℝ) ^ (-(1 / 128 * w)) * (2 : ℝ) ^ (-(1 / 128 * w))) := by
        rw [Real.rpow_add two_pos, Real.rpow_one, ← Real.rpow_add two_pos]; congr 2; ring
      have h6 : (2 : ℝ) ^ (1 / 128 * w) * (2 : ℝ) ^ (-(1 / 128 * w)) = 1 := by rw [← Real.rpow_add two_pos]; simp
      have h7 : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 128 * w)) := Real.rpow_pos_of_pos two_pos _
      calc era w 0 ≤ 2 * ((2 : ℝ) ^ (-(1 / 128 * w)) * (2 : ℝ) ^ (-(1 / 128 * w))) := h3.trans h5.le
        _ ≤ ((2 : ℝ) ^ (1 / 128 * w) * η) * ((2 : ℝ) ^ (-(1 / 128 * w)) * (2 : ℝ) ^ (-(1 / 128 * w))) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = η * (((2 : ℝ) ^ (1 / 128 * w) * (2 : ℝ) ^ (-(1 / 128 * w))) * (2 : ℝ) ^ (-(1 / 128 * w))) := by ring
        _ ≤ η * rad (bTop w 0) := by rw [h6, one_mul]; exact mul_le_mul_of_nonneg_left h4 hη.le
    | succ i =>
      have hbi := bb_pos i
      filter_upwards [ev_pow (c := 3 / 8 * bb i) (A := 1000 / η) (by positivity), eventually_ge_atTop 0] with w h1 h2
      rw [div_le_iff₀ hη] at h1
      have h4 := le_rad_bTop h2 (i + 1)
      rw [bb_succ] at h4
      have h6 : (2 : ℝ) ^ (3 / 8 * bb i * w) * (2 : ℝ) ^ (-(bb i / 2 * w)) = (2 : ℝ) ^ (-(bb i / 8 * w)) := by rw [← Real.rpow_add two_pos]; congr 1; ring
      calc era w (i + 1) ≤ 1000 * (2 : ℝ) ^ (-(bb i / 2 * w)) := mul_le_mul_of_nonneg_left (rad_bLo_le i) (by norm_num)
        _ ≤ ((2 : ℝ) ^ (3 / 8 * bb i * w) * η) * (2 : ℝ) ^ (-(bb i / 2 * w)) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = η * (2 : ℝ) ^ (-(bb i / 8 * w)) := by rw [← h6]; ring
        _ ≤ η * rad (bTop w (i + 1)) := mul_le_mul_of_nonneg_left h4 hη.le
  have h16 : ∀ᶠ w : ℝ in atTop, (m₁ : ℝ) + 16 ≤ bb i * w := (tendsto_id.const_mul_atTop hb).eventually (eventually_ge_atTop _)
  filter_upwards [herr, h16, eventually_ge_atTop 0] with w h1 h2 h3
  have hm := (Nat.cast_nonneg m₁ : (0 : ℝ) ≤ m₁)
  have e1 : (bTop w i : ℝ) ≤ bb i * w := Nat.floor_le (by positivity)
  have e2 : bb i * w < (bTop w i : ℝ) + 1 := Nat.lt_floor_add_one _
  have e3 : bb i / 2 * w ≤ (bLo w i : ℝ) := Nat.le_ceil _
  have e4 : (bLo w i : ℝ) < bb i / 2 * w + 1 := Nat.ceil_lt_add_one (by positivity)
  have e5 : bLo w i ≤ bTop w i := by
    have : (bLo w i : ℝ) ≤ bTop w i := by linarith
    exact_mod_cast this
  have e6 : ((Finset.Icc (bLo w i) (bTop w i)).card : ℝ) = bTop w i + 1 - bLo w i := by
    rw [Nat.card_Icc, Nat.cast_sub (by omega)]; push_cast; ring
  refine ⟨?_, ?_, ?_, e5, ?_, ?_, by linarith, h1⟩
  · have : (m₁ : ℝ) ≤ bTop w i := by linarith
    exact_mod_cast this
  · have : ((8 : ℕ) : ℝ) ≤ bLo w i := by push_cast; linarith
    exact_mod_cast this
  · nlinarith
  · rw [e6]; linarith
  · have : (bTop w i : ℝ) ≤ 4 * (Finset.Icc (bLo w i) (bTop w i)).card := by rw [e6]; linarith
    exact_mod_cast this

theorem BandOK.err_mono {w η : ℝ} {m₁ i : ℕ} (h : BandOK w η m₁ i) (hη : η ≤ 1) : era w i ≤ era w (i + 1) := by
  have h1 := rad_anti h.ne
  have h2 := rad_pos (bTop w i)
  have h3 := h.err
  rw [show era w (i + 1) = 1000 * rad (bLo w i) from rfl]
  nlinarith

/-- the probabilities of a step, in terms of the depth -/
theorem BandOK.pow_le {w η γ g : ℝ} {m₁ i : ℕ} (h : BandOK w η m₁ i) (hw : 0 ≤ w) (hγ : 0 ≤ γ) (hg : g ≤ γ * bb i) : (2 : ℝ) ^ (-(γ * bTop w i)) ≤ (2 : ℝ) ^ γ * (2 : ℝ) ^ (-(g * w)) := by
  rw [← Real.rpow_add two_pos]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have h1 := mul_le_mul_of_nonneg_left h.rate hγ
  have h2 := mul_le_mul_of_nonneg_right hg hw
  linarith

/-- the last error is a power of the depth -/
theorem ev_last (i : ℕ) : ∀ᶠ w : ℝ in atTop, era w (i + 1) ≤ (2 : ℝ) ^ (-(bb i / 4 * w)) := by
  have hbi := bb_pos i
  filter_upwards [ev_pow (c := bb i / 4) (A := 1000) (by positivity)] with w h1
  calc era w (i + 1) ≤ 1000 * (2 : ℝ) ^ (-(bb i / 2 * w)) := mul_le_mul_of_nonneg_left (rad_bLo_le i) (by norm_num)
    _ ≤ (2 : ℝ) ^ (bb i / 4 * w) * (2 : ℝ) ^ (-(bb i / 2 * w)) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (2 : ℝ) ^ (-(bb i / 4 * w)) := by rw [← Real.rpow_add two_pos]; congr 1; ring

theorem tendsto_pow {g : ℝ} (hg : 0 < g) : Tendsto (fun w : ℝ => (2 : ℝ) ^ (-(g * w))) atTop (𝓝 0) :=
  (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hg))

end AlmostSureLFPP.Con
