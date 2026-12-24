import ThickPoints.NiBand

/-!
# The slope is at least `0` (step S3)

`turn` is `x ↦ e₁ - e₂ + (-x₂, x₁, x₃, …)`; it maps the square `[0,2] × [-1,1] × {0}` to itself and exchanges its two pairs of opposite sides.
Two colours on this square: for every continuous `f` one of the annular heights of `f` and of `-f ∘ turn` is `≥ 0` (`annularHeight_or`).
If `H n` are bands, `-H n ∘ turn` are bands of another white noise on the same space (`isBandSequence_flip`), so both have the slope `a`, and `a < 0` is impossible.
No comparison of laws is needed for this. `half_le`: `P(A ≥ 0) ≥ 1/2` for every band, by equality of laws.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open scoped unitInterval ENNReal

namespace ThickPoints.Ni

variable {d : ℕ}

/-! ### The square and its rotation -/

/-- `(-x_j, x_i, …)`: the rotation by a right angle in the plane of the coordinates `i ≠ j`. -/
def rot (i j : Fin d) : Space d ≃ₗᵢ[ℝ] Space d :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)).trans
    (LinearIsometryEquiv.piLpCongrRight 2 fun k => if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

theorem rot_apply (i j : Fin d) (x : Space d) (k : Fin d) : rot i j x k = if k = i then -x (Equiv.swap i j k) else x (Equiv.swap i j k) := by
  have h : (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j) x) k = x (Equiv.swap i j k) := by
    rw [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, Equiv.symm_swap]
  change (if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ) ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j) x) k) = _
  rw [h]
  split_ifs <;> rfl

/-- The square `[0,2] × [-1,1]` in the plane of the coordinates `i, j`, with parameters in `[0,1]²`. -/
def sq (i j : Fin d) (p : ℝ × ℝ) : Space d := WithLp.toLp 2 fun k => if k = i then 2 * p.1 else if k = j then 2 * p.2 - 1 else 0

theorem sq_apply (i j k : Fin d) (p : ℝ × ℝ) : sq i j p k = if k = i then 2 * p.1 else if k = j then 2 * p.2 - 1 else 0 := rfl

theorem continuous_sq (i j : Fin d) : Continuous (sq i j) := by
  refine (PiLp.continuous_toLp 2 fun _ : Fin d => ℝ).comp (continuous_pi fun k => ?_)
  split_ifs <;> fun_prop

/-- The translation part of `turn`: `e_i - e_j`. -/
def shift (i j : Fin d) : Space d := WithLp.toLp 2 fun k => if k = i then 1 else if k = j then -1 else 0

theorem turn_sq {i j : Fin d} (hij : i ≠ j) (p : ℝ × ℝ) : shift i j + rot i j (sq i j (p.2, 1 - p.1)) = sq i j p := by
  ext k
  rw [PiLp.add_apply, rot_apply, sq_apply, sq_apply]
  change (if k = i then (1 : ℝ) else if k = j then -1 else 0) + _ = _
  by_cases hi : k = i
  · subst hi; simp only [ite_true, Equiv.swap_apply_left, ite_eq_right hij.symm]; ring
  · by_cases hj : k = j
    · subst hj; simp only [ite_eq_right hi, ite_true, Equiv.swap_apply_right]; ring
    · simp only [ite_eq_right hi, ite_eq_right hj, Equiv.swap_apply_of_ne_of_ne hi hj]; ring

/-- A path in the square from its side `x_i = 0` to its side `x_i = 2` is a crossing. -/
theorem sq_mem_crossings (i j : Fin d) (γ : C(I, ℝ × ℝ)) (h : ∀ t, γ t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (h0 : (γ 0).1 = 0) (h1 : (γ 1).1 = 1) :
    (⟨fun t => sq i j (γ t), (continuous_sq i j).comp γ.continuous⟩ : Curve d) ∈ crossings d := by
  have hb : ∀ t, sq i j (γ t) ∈ cube 2 := fun t k => by
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := h t
    rw [sq_apply, abs_le]
    split_ifs <;> constructor <;> linarith
  refine ⟨hb, fun k => ?_, (ST.mem_frontier_cube two_pos).2 ⟨hb 1, i, ?_⟩⟩
  · obtain ⟨-, a3, a4⟩ := h 0
    change |sq i j (γ 0) k| ≤ 1
    rw [sq_apply, abs_le, h0]
    split_ifs <;> constructor <;> linarith
  · change |sq i j (γ 1) i| = 2
    rw [sq_apply, ite_eq_left rfl, h1]; norm_num

/-- `-f ∘ turn`. -/
def flip (i j : Fin d) (f : Space d → ℝ) (x : Space d) : ℝ := -f (shift i j + rot i j x)

theorem continuous_flip (i j : Fin d) {f : Space d → ℝ} (hf : Continuous f) : Continuous (flip i j f) :=
  (hf.comp (continuous_const.add (rot i j).continuous)).neg

/-- **Two colours in the annulus**: for every continuous `f`, one of the two functions `f` and `-f ∘ turn` has annular height `≥ 0`. -/
theorem annularHeight_or {i j : Fin d} (hij : i ≠ j) {f : Space d → ℝ} (hf : Continuous f) : 0 ≤ annularHeight f ∨ 0 ≤ annularHeight (flip i j f) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  set ε := min (-annularHeight f) (-annularHeight (flip i j f)) / 2 with hε
  have hm : 0 < min (-annularHeight f) (-annularHeight (flip i j f)) := lt_min (by linarith) (by linarith)
  have m1 := min_le_left (-annularHeight f) (-annularHeight (flip i j f))
  have m2 := min_le_right (-annularHeight f) (-annularHeight (flip i j f))
  rcases main_F4 (fun p => f (sq i j p)) ε (hf.comp (continuous_sq i j)) (by linarith) with ⟨γ, a, b, c, e⟩ | ⟨γ, a, b, c, e⟩
  · have := (ST.le_height_iff hf _).2 (fun t => (e t).le) |>.trans (ST.le_annularHeight hf (sq_mem_crossings i j γ a b c))
    linarith
  · let γ' : C(I, ℝ × ℝ) := ⟨fun t => ((γ t).2, 1 - (γ t).1), by fun_prop⟩
    have ha : ∀ t, γ' t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun t =>
      ⟨(a t).2, by have := (a t).1.2; change 0 ≤ 1 - (γ t).1; linarith, by have := (a t).1.1; change 1 - (γ t).1 ≤ 1; linarith⟩
    have := (ST.le_height_iff (continuous_flip i j hf) _ (a := -ε)).2 (fun t => by
      change -ε ≤ -f (shift i j + rot i j (sq i j ((γ t).2, 1 - (γ t).1)))
      rw [turn_sq hij]; exact neg_le_neg (e t).le) |>.trans (ST.le_annularHeight (continuous_flip i j hf) (sq_mem_crossings i j γ' ha b c))
    linarith

/-! ### The bands -/

/-- **S3 (F16, now F12): the slope is at least `0`.** -/
theorem main_S3 : X.StS3 := by
  intro d K a hd hK ha
  obtain ⟨W, hW⟩ := HigherDimLFPP.exists_isWhiteNoise d
  obtain ⟨H, hH⟩ := ST.exists_isBandSequence hK hW
  have := hW.isProbabilityMeasure
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  obtain ⟨ω, h1, h2⟩ := ((ha _ W H hW hH).and (ha _ _ _ (isWhiteNoise_flip hW (rot i j) (shift i j)) (isBandSequence_flip hK hW hH (rot i j) (shift i j)))).exists
  by_contra hcon
  push Not at hcon
  obtain ⟨n, b1, b2⟩ := ((h1.eventually_lt_const hcon).and (h2.eventually_lt_const hcon)).exists
  have hn : 0 ≤ (n : ℝ) * Real.log 2 := mul_nonneg n.cast_nonneg (Real.log_nonneg one_le_two)
  rcases annularHeight_or hij ((hH n).continuous ω) with h | h
  · exact absurd (div_nonneg h hn) (not_le.2 b1)
  · exact absurd (div_nonneg h hn) (not_le.2 b2)

/-- **`P(A ≥ 0) ≥ 1/2` for every band**, `d ≥ 2`, on every probability space (every universe). -/
theorem half_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {K : Space d → ℝ} (hd : 2 ≤ d) (hK : IsBandKernel K) (hW : IsWhiteNoise P W)
    {s t : ℝ} {H : Space d → Ω → ℝ} (hH : IsBand P W K s t H) : 1 / 2 ≤ P {ω | 0 ≤ annularHeight fun x => H x ω} := by
  have := hW.isProbabilityMeasure
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  have hm := ST.measurable_annular (d := d) (by omega)
  have hH' := isBand_flip hK hW hH (rot i j) (shift i j)
  have hl := HigherDimLFPP.IsBandVersion.map_comp_eq_of_measurable hH' hH (isWhiteNoise_flip hW _ _) hW hm
  have he : P {ω | 0 ≤ annularHeight fun x => -H (shift i j + rot i j x) ω} = P {ω | 0 ≤ annularHeight fun x => H x ω} := by
    have e := congrArg (fun μ => μ (Ici (0 : ℝ))) hl
    rw [Measure.map_apply (HigherDimLFPP.IsBandVersion.measurable_comp hH' hm) measurableSet_Ici,
      Measure.map_apply (HigherDimLFPP.IsBandVersion.measurable_comp hH hm) measurableSet_Ici] at e
    exact e
  have hu : (1 : ℝ≥0∞) ≤ P {ω | 0 ≤ annularHeight fun x => H x ω} + P {ω | 0 ≤ annularHeight fun x => H x ω} := by
    rw [← measure_univ (μ := P)]
    nth_rewrite 2 [← he]
    refine (measure_mono fun ω _ => ?_).trans (measure_union_le _ _)
    exact annularHeight_or hij (hH.continuous ω)
  rw [ENNReal.div_le_iff two_ne_zero ENNReal.ofNat_ne_top, mul_two]
  exact hu

/-- `P(A_n ≥ 0) ≥ 1/2` for every `n`, without medians. -/
theorem half_le_model {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {K : Space d → ℝ} {H : ℕ → Space d → Ω → ℝ} (hd : 2 ≤ d) (hK : IsBandKernel K)
    (h : RT1.Model K P W H) (n : ℕ) : 1 / 2 ≤ P {ω | 0 ≤ annularHeight fun x => H n x ω} := half_le hd hK h.noise (h.bands n)

end ThickPoints.Ni
