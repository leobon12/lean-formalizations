import PositiveQMetric.S21.T21R5R
import PositiveQMetric.S18.T18PDbField

/-!
# T21-R5W: the dense-working part of `T21R5InputR` is contradictory as typed

The working-label part of `T21R5InputRW` (`S21/T21R5R.lean`) asks, once `ℓ₀, ρm, Ecost, W₁, W₂`
are fixed, for `Work, G, Jf, εS` with
* `WL Work G` — for `T21R5InputR`, PR-SV-18's dense input
  `S18DenseWorkingLabelConcentrationInput (normLGFLaw p.d) Work G`, which quantifies over
  **every** radius `R > 0` (cover of the whole capped annulus `cappedConstraint 0 R`);
* level sets `Jf ε ⊆ scaleWin ε 1 ∩ G` of density `> 1/4` for every `ε ∈ (0, 1/64)`;
* `Work` supported on the level-`j` grid `gridPoint (64^j/4) '' gridIndex d (⌈4/(64^j/4)⌉₊+1)`,
  i.e. on sites `z` with `|z_i| ≤ 4 + 64^j/2`.

These three are contradictory for every `Work` (`t21r5w_dense_grid_false`): at `R = 2` and
`ε_m = 64^{-m}/4` the windows `scaleWin ε_m 1 = scaleWin ε_m 2` coincide (`m` levels), so `Jf ε_m`
is admissible at `R = 2`; the point `8·e₀ ∈ cappedConstraint 0 2` is at cubical distance
`≥ 4 - 64^j/2 > 64^j/2` from every grid site, so the cover fails for **every** field; the input then
forces `1 ≤ Cw e^{-aw m/4}` for all `m`. Hence `T21R5InputR`, `T21R5Input` and `T21R5InputFiber`
are uninhabited (`t21r5w_not_inputR`, `t21r5w_not_input`, `t21r5w_not_inputFiber`), and
`T21R5InputFieldR p` holds only where every template has probability zero
(`t21r5w_inputFieldR_template_null`).

The consumer (`t21r5_env_shell_dense` inside `t21r5_transferCountDataR`) uses the dense input at
the radius of the endpoint problem only, `R = 1`; the grid covers `cappedConstraint 0 1`
(`t21r5w_grid_covers_unit`), so the radius-one form is not refuted by this argument.

A second, independent obstruction to the intended route: the good levels of PR-SV-18's
locality route, `t18pdbGoodLevels p q₀ Work = {j | ∀ z, P(¬ Work z j) ≤ q₀}`, are **empty** for
every grid-supported `Work` when `q₀ < 1` (`t21r5w_goodLevels_grid_empty`), since an off-grid site
never works; so `t18wl_locality_restrict` + `t18pdb_denseWorking_of_locality` cannot produce a
nonempty `G` for T21-R5's grid labels.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15

/-- The level-`j` grid of T21-R5's bundles (spacing `64^j/4`, box `⌈4/(64^j/4)⌉₊ + 1`). -/
abbrev t21r5wGrid (d : ℕ) (j : ℤ) : Finset (Space d) :=
  (gridIndex d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image (gridPoint ((64 : ℝ) ^ j / 4))

/-- **Grid sites lie in the box of radius `4 + 64^j/2`.** -/
theorem t21r5w_grid_coord_le {d : ℕ} (j : ℤ) {z : Space d} (hz : z ∈ t21r5wGrid d j)
    (i : Fin d) : |z i| ≤ 4 + (64 : ℝ) ^ j / 2 := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hz
  set u : ℝ := (64 : ℝ) ^ j / 4 with hu
  have hu0 : 0 < u := by positivity
  have hki := (Fintype.mem_piFinset.1 hk) i
  rw [Finset.mem_Icc] at hki
  have hN : ((⌈4 / u⌉₊ : ℕ) : ℝ) < 4 / u + 1 := Nat.ceil_lt_add_one (by positivity)
  have hk1 : (-(((⌈4 / u⌉₊ + 1 : ℕ) : ℤ) : ℝ)) ≤ (k i : ℝ) := by exact_mod_cast hki.1
  have hk2 : (k i : ℝ) ≤ (((⌈4 / u⌉₊ + 1 : ℕ) : ℤ) : ℝ) := by exact_mod_cast hki.2
  push_cast at hk1 hk2
  have habs : |(k i : ℝ)| ≤ 4 / u + 2 := by rw [abs_le]; constructor <;> linarith
  have hval : (gridPoint u k) i = (k i : ℝ) * u := by simp [gridPoint]
  rw [hval, abs_mul, abs_of_pos hu0]
  calc |(k i : ℝ)| * u ≤ (4 / u + 2) * u := mul_le_mul_of_nonneg_right habs hu0.le
    _ = 4 + (64 : ℝ) ^ j / 2 := by rw [hu]; field_simp; ring

/-- **The windows at radii `1 ≤ R ≤ 2` coincide at `ε_m = 64^{-m}/4`**: both are the `m`
levels `-2m ≤ j ≤ -m-1`. -/
theorem t21r5w_scaleWin_eq (m : ℕ) {R : ℝ} (hR1 : 1 ≤ R) (hR2 : R ≤ 2) :
    scaleWin ((64 : ℝ) ^ (-(m : ℤ)) / 4) R =
      {j : ℤ | -(2 * (m : ℤ)) ≤ j ∧ j ≤ -(m : ℤ) - 1} := by
  ext j
  simp only [scaleWin]
  have h64 : (1 : ℝ) ≤ 64 := by norm_num
  have h640 : (64 : ℝ) ≠ 0 := by norm_num
  set t : ℝ := (64 : ℝ) ^ (-(m : ℤ)) with ht
  have ht0 : 0 < t := by positivity
  have ht2 : (64 : ℝ) ^ (-(2 * (m : ℤ))) = t ^ 2 := by
    rw [ht, ← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
  have hsq1 : (64 : ℝ) ^ (-(2 * (m : ℤ)) - 1) = t ^ 2 / 64 := by
    rw [zpow_sub₀ h640, ht2, zpow_one]
  have hm1 : (64 : ℝ) ^ (-(m : ℤ) - 1) = t / 64 := by
    rw [zpow_sub₀ h640, zpow_one]
  have hsq : (t / 4) ^ 2 = t ^ 2 / 16 := by ring
  have ht2pos : 0 < t ^ 2 := by positivity
  constructor
  · rintro ⟨h1, h2⟩
    rw [hsq] at h1
    constructor
    · by_contra hlt
      push Not at hlt
      have hle : (64 : ℝ) ^ j ≤ (64 : ℝ) ^ (-(2 * (m : ℤ)) - 1) :=
        zpow_le_zpow_right₀ h64 (by omega)
      rw [hsq1] at hle
      nlinarith
    · by_contra hlt
      push Not at hlt
      have hle : (64 : ℝ) ^ (-(m : ℤ)) ≤ (64 : ℝ) ^ j := zpow_le_zpow_right₀ h64 (by omega)
      rw [← ht] at hle
      nlinarith
  · rintro ⟨h1, h2⟩
    rw [hsq]
    constructor
    · have hle : (64 : ℝ) ^ (-(2 * (m : ℤ))) ≤ (64 : ℝ) ^ j := zpow_le_zpow_right₀ h64 h1
      rw [ht2] at hle
      nlinarith
    · have hle : (64 : ℝ) ^ j ≤ (64 : ℝ) ^ (-(m : ℤ) - 1) := zpow_le_zpow_right₀ h64 h2
      rw [hm1] at hle
      nlinarith

/-- The window `-2m ≤ j ≤ -m-1` has `m` levels. -/
theorem t21r5w_win_ncard (m : ℕ) :
    ({j : ℤ | -(2 * (m : ℤ)) ≤ j ∧ j ≤ -(m : ℤ) - 1} : Set ℤ).ncard = m := by
  have hset : ({j : ℤ | -(2 * (m : ℤ)) ≤ j ∧ j ≤ -(m : ℤ) - 1} : Set ℤ) =
      ↑(Finset.Icc (-(2 * (m : ℤ))) (-(m : ℤ) - 1)) := by
    ext j; simp
  rw [hset, Set.ncard_coe_finset, Int.card_Icc]
  omega

/-- The far point `8·e_{i₀}`. -/
def t21r5wFar {d : ℕ} (i₀ : Fin d) : Space d :=
  WithLp.toLp 2 (fun i => if i = i₀ then (8 : ℝ) else 0)

theorem t21r5wFar_apply {d : ℕ} (i₀ i : Fin d) :
    (t21r5wFar i₀ : Space d) i = if i = i₀ then (8 : ℝ) else 0 := by
  simp [t21r5wFar]

/-- `8·e_{i₀}` lies in the capped annulus of radius `2`. -/
theorem t21r5wFar_mem {d : ℕ} (i₀ : Fin d) :
    (t21r5wFar i₀ : Space d) ∈ cappedConstraint (0 : Space d) 2 := by
  have hup : cubicalRadius ((t21r5wFar i₀ : Space d) - 0) ≤ 8 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    simp only [sub_zero, t21r5wFar_apply, Real.norm_eq_abs]
    split_ifs <;> norm_num
  have hlow : (8 : ℝ) ≤ cubicalRadius ((t21r5wFar i₀ : Space d) - 0) := by
    have h := norm_le_pi_norm (fun i : Fin d => ((t21r5wFar i₀ : Space d) - 0) i) i₀
    have h8 : ‖((t21r5wFar i₀ : Space d) - 0) i₀‖ = 8 := by
      simp [t21r5wFar_apply]
    rw [h8] at h
    exact h
  exact ⟨by linarith, by linarith⟩

/-- **No grid site of a fine level is near `8·e_{i₀}`**: for `64^j ≤ 1`, every site of the level-`j`
grid is at cubical distance `≥ 64^j/2` from `8·e_{i₀}`. -/
theorem t21r5wFar_not_near {d : ℕ} (i₀ : Fin d) {j : ℤ} (hj : (64 : ℝ) ^ j ≤ 1) {z : Space d}
    (hz : z ∈ t21r5wGrid d j) :
    ¬ cubicalRadius ((t21r5wFar i₀ : Space d) - z) < (64 : ℝ) ^ j / 2 := by
  intro hlt
  have hzc := t21r5w_grid_coord_le j hz i₀
  have hc := norm_le_pi_norm (fun i : Fin d => ((t21r5wFar i₀ : Space d) - z) i) i₀
  simp only [PiLp.sub_apply, t21r5wFar_apply, ite_true, Real.norm_eq_abs] at hc
  have h1 : 8 - |z i₀| ≤ |8 - z i₀| := by
    have := abs_sub_abs_le_abs_sub (8 : ℝ) (z i₀)
    rwa [abs_of_pos (by norm_num : (0 : ℝ) < 8)] at this
  have hpos : 0 < (64 : ℝ) ^ j := by positivity
  change |8 - z i₀| ≤ cubicalRadius ((t21r5wFar i₀ : Space d) - z) at hc
  linarith

/-- **The dense working input, the density of the level sets and the grid support are
contradictory** (any probability space, any `d ≥ 1`): this is the working-label part of
`T21R5InputRW` with `WL := S18DenseWorkingLabelConcentrationInput P`. -/
theorem t21r5w_dense_grid_false {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Work : Ω → Space d → ℤ → Prop) (G : Set ℤ) (Jf : ℝ → Set ℤ)
    (hWL : S18DenseWorkingLabelConcentrationInput P Work G)
    (hJf : ∀ ε : ℝ, 0 < ε → ε < 1 / 64 → Jf ε ⊆ HigherDimLQGMetric.scaleWin ε 1 ∧ Jf ε ⊆ G ∧
      (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε 1).ncard < (Jf ε).ncard)
    (hgrid : ∀ ω z j, Work ω z j → z ∈ (gridIndex d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image
      (gridPoint ((64 : ℝ) ^ j / 4))) :
    False := by
  obtain ⟨Cw, aw, haw, hW⟩ := hWL
  obtain ⟨m, hm⟩ := exists_nat_ge (4 * max Cw 0 / aw + 4)
  have hCw0 : 0 ≤ max Cw 0 := le_max_right _ _
  have hm4 : (4 : ℝ) ≤ m := by
    have : 0 ≤ 4 * max Cw 0 / aw := by positivity
    linarith
  have hm1 : 1 ≤ m := by exact_mod_cast (by linarith : (1 : ℝ) ≤ m)
  set ε : ℝ := (64 : ℝ) ^ (-(m : ℤ)) / 4 with hε
  have h64m : (64 : ℝ) ^ (-(m : ℤ)) ≤ 1 / 64 := by
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 64) (by omega : -(m : ℤ) ≤ -1)
    simpa using this
  have hε0 : 0 < ε := by positivity
  have hε64 : ε < 1 / 64 := by rw [hε]; linarith
  obtain ⟨hJW, hJG, hJcard⟩ := hJf ε hε0 hε64
  have hW1 := t21r5w_scaleWin_eq m le_rfl (by norm_num : (1 : ℝ) ≤ 2)
  have hW2 := t21r5w_scaleWin_eq m (by norm_num : (1 : ℝ) ≤ 2) le_rfl
  have hwin : HigherDimLQGMetric.scaleWin ε 2 = HigherDimLQGMetric.scaleWin ε 1 := by
    rw [hε, hW1, hW2]
  have hcardW : (HigherDimLQGMetric.scaleWin ε 1).ncard = m := by
    rw [hε, hW1, t21r5w_win_ncard]
  set J := Jf ε with hJ
  have hJm : (m : ℝ) / 4 < J.ncard := by rw [hcardW] at hJcard; linarith
  have hbound := hW 2 two_pos ε hε0 hε64 J (by rw [hwin]; exact hJW) hJG
    (by rw [hwin]; exact hJcard)
  -- the bad event is everything
  have i₀ : Fin d := ⟨0, hd⟩
  have huniv : {ω | ¬ ∀ x ∈ cappedConstraint (0 : Space d) 2,
      J.ncard ≤ 2 * {j ∈ J | ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
        Work ω z j}.ncard} = univ := by
    refine eq_univ_of_forall fun ω => ?_
    intro hall
    have h := hall (t21r5wFar i₀) (t21r5wFar_mem i₀)
    have hempty : {j ∈ J | ∃ z : Space d,
        cubicalRadius ((t21r5wFar i₀ : Space d) - z) < (64 : ℝ) ^ j / 2 ∧ Work ω z j} = ∅ := by
      refine eq_empty_of_forall_notMem fun j hj => ?_
      obtain ⟨hjJ, z, hzlt, hzw⟩ := hj
      have hjw := hJW hjJ
      have hj1 : (64 : ℝ) ^ j ≤ 1 := by
        have := hjw.2
        rw [mul_one] at this
        linarith
      exact t21r5wFar_not_near i₀ hj1 (hgrid ω z j hzw) hzlt
    rw [hempty, ncard_empty, mul_zero] at h
    have : (J.ncard : ℝ) ≤ 0 := by exact_mod_cast h
    linarith
  rw [huniv, measure_univ] at hbound
  have h1 : (1 : ℝ) ≤ Cw * Real.exp (-aw * J.ncard) := by
    have := (ENNReal.one_le_ofReal).1 hbound
    exact this
  -- but `Cw e^{-aw |J|} < 1`
  have hexp : Real.exp (-aw * J.ncard) * (aw * J.ncard + 1) ≤ 1 := by
    have h := Real.add_one_le_exp (aw * J.ncard)
    have hpos := Real.exp_pos (aw * J.ncard)
    rw [neg_mul, Real.exp_neg]
    rw [inv_mul_le_iff₀ hpos, mul_one]
    exact h
  have hlarge : max Cw 0 < aw * J.ncard + 1 := by
    have h4 : 4 * max Cw 0 / aw + 4 ≤ (m : ℝ) := hm
    have h5 : max Cw 0 / aw < J.ncard := by
      have : max Cw 0 / aw ≤ (m : ℝ) / 4 - 1 := by
        rw [le_sub_iff_add_le, le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
        have : 4 * max Cw 0 / aw = 4 * (max Cw 0 / aw) := by ring
        linarith
      linarith
    rw [div_lt_iff₀ haw] at h5
    linarith
  have hE0 : 0 < Real.exp (-aw * J.ncard) := Real.exp_pos _
  have : Cw * Real.exp (-aw * J.ncard) < 1 := by
    calc Cw * Real.exp (-aw * J.ncard) ≤ max Cw 0 * Real.exp (-aw * J.ncard) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hE0.le
      _ < (aw * J.ncard + 1) * Real.exp (-aw * J.ncard) :=
          mul_lt_mul_of_pos_right hlarge hE0
      _ ≤ 1 := by rw [mul_comm]; exact hexp
  linarith

/-- **`T21R5InputRW` is uninhabited for every working-label field that implies the dense
input** (in particular `T21R5InputR`): its `∀ ℓ₀ ρm …` part, at any one choice, gives a `Work` with
the dense input, admissible dense level sets and grid support. -/
theorem t21r5w_not_inputRW (p : Parameters) (Ecan Dcomp : Rule p) (C AH : ℝ)
    (WL : (Distribution p.d → Space p.d → ℤ → Prop) → Set ℤ → Prop)
    (hWL : ∀ Work G, WL Work G → S18DenseWorkingLabelConcentrationInput (normLGFLaw p.d) Work G) :
    ¬ T21R5InputRW p Ecan Dcomp C AH WL := by
  intro hin
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, hsteps⟩ := hin
  obtain ⟨Work, G, Jf, _, _, hdense, hJf, hgrid, _⟩ :=
    hsteps 1 1 0 (fun _ => ∅) (fun _ => ∅) one_pos one_pos
  exact t21r5w_dense_grid_false (by omega) (normLGFLaw p.d) Work G Jf (hWL Work G hdense) hJf hgrid

/-- **T21-R5R's repaired bundle `T21R5InputR` is uninhabited** (for every pair, constant and cap). -/
theorem t21r5w_not_inputR (p : Parameters) (Ecan Dcomp : Rule p) (C AH : ℝ) :
    ¬ T21R5InputR p Ecan Dcomp C AH :=
  t21r5w_not_inputRW p Ecan Dcomp C AH _ fun _ _ h => h

/-- **`T21R5InputW` is uninhabited for every working-label field that implies the dense input**
(in particular T21-R5's `T21R5Input`), independently of T21-R5a's attachment refutation. -/
theorem t21r5w_not_inputW (p : Parameters) (Ecan Dcomp : Rule p) (C AH : ℝ)
    (WL : (Distribution p.d → Space p.d → ℤ → Prop) → Set ℤ → Prop)
    (hWL : ∀ Work G, WL Work G → S18DenseWorkingLabelConcentrationInput (normLGFLaw p.d) Work G) :
    ¬ T21R5InputW p Ecan Dcomp C AH WL := by
  intro hin
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, hsteps⟩ := hin
  obtain ⟨Work, G, Jf, _, _, hdense, hJf, hgrid, _⟩ :=
    hsteps 1 1 0 (fun _ => ∅) (fun _ => ∅) one_pos one_pos
  exact t21r5w_dense_grid_false (by omega) (normLGFLaw p.d) Work G Jf (hWL Work G hdense) hJf hgrid

theorem t21r5w_not_input (p : Parameters) (Ecan Dcomp : Rule p) (C AH : ℝ) :
    ¬ T21R5Input p Ecan Dcomp C AH :=
  t21r5w_not_inputW p Ecan Dcomp C AH _ fun _ _ h => h

theorem t21r5w_not_inputFiber (p : Parameters) (Ecan Dcomp : Rule p) (C AH : ℝ) :
    ¬ T21R5InputFiber p Ecan Dcomp C AH :=
  fun h => t21r5w_not_input p Ecan Dcomp C AH (t21r5_input_of_fiber h)

/-- **The grid covers the capped annulus of radius one**: at every level, every point of
`cappedConstraint 0 1` has a grid site at cubical distance `≤ 64^j/8 < 64^j/2`. So the radius-one
form of the dense input (the only radius the consumer uses) is not refuted by the argument of
`t21r5w_dense_grid_false`. -/
theorem t21r5w_grid_covers_unit {d : ℕ} (j : ℤ) {x : Space d}
    (hx : x ∈ cappedConstraint (0 : Space d) 1) :
    ∃ z ∈ t21r5wGrid d j, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 := by
  have hu : (0 : ℝ) < (64 : ℝ) ^ j / 4 := by positivity
  have hx4 : cubicalRadius x ≤ 4 := by
    have := hx.2; rw [sub_zero, mul_one] at this; exact this
  obtain ⟨k, hk, hnear⟩ := exists_gridPoint_near hu hx4
  refine ⟨gridPoint ((64 : ℝ) ^ j / 4) k, Finset.mem_image_of_mem _ hk, ?_⟩
  have hpos : (0 : ℝ) < (64 : ℝ) ^ j := by positivity
  linarith

/-- **"Every site" good levels are empty for grid-supported labels**: if `Work` is supported on
the level grids and `q₀ < 1`, no level has all its working events failing with probability
`≤ q₀` (an off-grid site never works). This is the `G` of `T21R5WorkingFiber` (with
`P = normLGFLaw p.d`) and of PR-SV-18's `t18pdbGoodLevels` (with `P = i11Law p`). -/
theorem t21r5w_allSiteLevels_grid_empty {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Work : Ω → Space d → ℤ → Prop) {q₀ : ℝ}
    (hq₀ : q₀ < 1)
    (hgrid : ∀ ω z j, Work ω z j → z ∈ (gridIndex d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image
      (gridPoint ((64 : ℝ) ^ j / 4))) :
    {j : ℤ | ∀ z, P {ω | ¬ Work ω z j} ≤ ENNReal.ofReal q₀} = ∅ := by
  refine eq_empty_of_forall_notMem fun j hj => ?_
  have i₀ : Fin d := ⟨0, hd⟩
  set z : Space d := WithLp.toLp 2 (fun i => if i = i₀ then 5 + (64 : ℝ) ^ j else 0) with hz
  have hpos : (0 : ℝ) < (64 : ℝ) ^ j := by positivity
  have hnot : ∀ ω, ¬ Work ω z j := by
    intro ω hw
    have h := t21r5w_grid_coord_le j (hgrid ω z j hw) i₀
    have hzi : z i₀ = 5 + (64 : ℝ) ^ j := by simp [hz]
    rw [hzi, abs_of_pos (by linarith)] at h
    linarith
  have huniv : {ω | ¬ Work ω z j} = univ := eq_univ_of_forall hnot
  have h := hj z
  rw [huniv, measure_univ] at h
  have := (ENNReal.one_le_ofReal).1 h
  linarith

theorem t21r5w_goodLevels_grid_empty (p : Parameters) (Work : Distribution p.d → Space p.d → ℤ → Prop)
    {q₀ : ℝ} (hq₀ : q₀ < 1)
    (hgrid : ∀ g z j, Work g z j → z ∈ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image
      (gridPoint ((64 : ℝ) ^ j / 4))) :
    t18pdbGoodLevels p q₀ Work = ∅ :=
  t21r5w_allSiteLevels_grid_empty (by have := p.dimension; omega) (Interfaces.i11Law p) Work hq₀ hgrid

namespace Interfaces

/-- **`T21R5InputFieldR` holds only where every template is null**: wherever the I15 template has
positive probability (the only case in which the field is used), it asks for the uninhabited
`T21R5InputR`. -/
theorem t21r5w_inputFieldR_template_null (p : Parameters) (h : T21R5InputFieldR p) :
    ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
      ∀ Dcomp : Rule p, Strong p Dcomp → ∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
        ∀ τ, normLGFLaw p.d (i15S21Template p Ecan Dcomp C τ) = 0 := by
  intro Ecan hcan hE hN Dcomp hD C hC τ
  by_contra hne
  obtain ⟨AH, -, -, hin⟩ := h Ecan hcan hE hN Dcomp hD C hC τ (pos_iff_ne_zero.2 hne) 0
  exact t21r5w_not_inputR p Ecan Dcomp C AH hin

end Interfaces

end PositiveQMetric

#print axioms PositiveQMetric.t21r5w_grid_coord_le
#print axioms PositiveQMetric.t21r5w_scaleWin_eq
#print axioms PositiveQMetric.t21r5w_win_ncard
#print axioms PositiveQMetric.t21r5wFar_mem
#print axioms PositiveQMetric.t21r5wFar_not_near
#print axioms PositiveQMetric.t21r5w_dense_grid_false
#print axioms PositiveQMetric.t21r5w_not_inputRW
#print axioms PositiveQMetric.t21r5w_not_inputR
#print axioms PositiveQMetric.t21r5w_not_inputW
#print axioms PositiveQMetric.t21r5w_not_input
#print axioms PositiveQMetric.t21r5w_not_inputFiber
#print axioms PositiveQMetric.t21r5w_grid_covers_unit
#print axioms PositiveQMetric.t21r5w_allSiteLevels_grid_empty
#print axioms PositiveQMetric.t21r5w_goodLevels_grid_empty
#print axioms PositiveQMetric.Interfaces.t21r5w_inputFieldR_template_null
