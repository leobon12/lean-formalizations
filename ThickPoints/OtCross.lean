import ThickPoints.StatementCheckHeight

/-!
# From dyadic annuli to all rational annuli

* `exists_crossing`: a curve which starts in the cube `c + r Q_1` and leaves the interior of `c + r Q_2` contains a crossing of this annulus.
* `annular_of_dyadic`: if the annular heights around all rational centres, at all dyadic scales, are eventually at most `(a + η) t_n`, the same holds at all scales `s > 0`: a crossing of the annulus of scale `s` crosses one of finitely many small dyadic annuli.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open scoped unitInterval

namespace ThickPoints.Ot

variable {d : ℕ}

theorem exists_crossing (P : Curve d) (c : Space d) {r : ℝ} (hr : 0 < r) (h0 : ∀ i, |P 0 i - c i| ≤ r) (h1 : ∃ t i, 2 * r ≤ |P t i - c i|) :
    ∃ Q ∈ crossings d, ∀ t, ∃ s, c + r • Q t = P s := by
  have hcont : ∀ i, Continuous fun t : I => |P t i - c i| := fun i => by fun_prop
  let S : Set I := ⋃ i : Fin d, {t | 2 * r ≤ |P t i - c i|}
  have hSc : IsCompact S := (isClosed_iUnion_of_finite fun i => isClosed_le continuous_const (hcont i)).isCompact
  have hSn : S.Nonempty := by obtain ⟨t, i, h⟩ := h1; exact ⟨t, mem_iUnion.2 ⟨i, h⟩⟩
  obtain ⟨T, hTS, hTmin⟩ := hSc.exists_isLeast hSn
  have hlt : ∀ t : I, t < T → ∀ i, |P t i - c i| < 2 * r := fun t ht i => by
    by_contra h
    exact absurd (hTmin (mem_iUnion.2 ⟨i, not_lt.1 h⟩ : t ∈ S)) (not_le.2 ht)
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 hTS
  have hi₀ : 2 * r ≤ |P T i₀ - c i₀| := hi₀
  have hT0 : 0 < T := by
    rcases eq_or_lt_of_le (unitInterval.nonneg' (t := T)) with h | h
    · rw [← h] at hi₀; linarith [h0 i₀]
    · exact h
  have hle : ∀ t : I, t ≤ T → ∀ i, |P t i - c i| ≤ 2 * r := by
    intro t ht i
    rcases ht.lt_or_eq with h | rfl
    · exact (hlt t h i).le
    · have hcl : t ∈ closure (Iio t) := by
        rw [closure_Iio' (show (Iio t).Nonempty from ⟨0, hT0⟩)]; exact self_mem_Iic
      exact closure_minimal (fun u hu => (hlt u hu i).le) (isClosed_le (hcont i) continuous_const) hcl
  let Q : Curve d := ⟨fun t => r⁻¹ • (P (T * t) - c), by fun_prop⟩
  have hQ : ∀ t i, |Q t i| = |P (T * t) i - c i| / r := fun t i => by
    change |r⁻¹ * (P (T * t) i - c i)| = _
    rw [abs_mul, abs_of_pos (inv_pos.2 hr), inv_mul_eq_div]
  have hQ2 : ∀ t i, |Q t i| ≤ 2 := fun t i => by
    rw [hQ, div_le_iff₀ hr]; exact hle _ unitInterval.mul_le_left i
  refine ⟨Q, ⟨hQ2, fun i => ?_, (ST.mem_frontier_cube two_pos).2 ⟨hQ2 1, i₀, le_antisymm (hQ2 1 i₀) ?_⟩⟩, fun t => ⟨T * t, ?_⟩⟩
  · rw [hQ, mul_zero, div_le_one hr]; exact h0 i
  · rw [hQ, mul_one, le_div_iff₀ hr]; exact hi₀
  · change c + r • (r⁻¹ • (P (T * t) - c)) = _
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]

theorem annular_of_dyadic (hd : 0 < d) {H : ℕ → Space d → ℝ} (hc : ∀ n, Continuous (H n)) {b : ℕ → ℝ}
    (h : ∀ (m : ℕ) (q : Space d), (∀ i, ∃ c : ℚ, q i = c) → ∀ᶠ n : ℕ in atTop, annularHeight (fun x => H n (q + (2 : ℝ)⁻¹ ^ m • x)) ≤ b n)
    (c : Space d) (hcq : ∀ i, ∃ q : ℚ, c i = q) {s : ℝ} (hs : 0 < s) : ∀ᶠ n : ℕ in atTop, annularHeight (fun x => H n (c + s • x)) ≤ b n := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < s / 3 by positivity) (show (2 : ℝ)⁻¹ < 1 by norm_num)
  set r : ℝ := (2 : ℝ)⁻¹ ^ m with hrdef
  have hr : 0 < r := by positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (s / r + 1)
  let q : (Fin d → ℤ) → Space d := fun k => WithLp.toLp 2 fun i => c i + r * k i
  have hq : ∀ k i, ∃ e : ℚ, q k i = e := fun k i => by
    obtain ⟨e, he⟩ := hcq i
    exact ⟨e + (2 : ℚ)⁻¹ ^ m * k i, by change c i + r * k i = _; rw [he, hrdef]; push_cast; rfl⟩
  have hall : ∀ᶠ n : ℕ in atTop, ∀ k ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(N : ℤ)) N), annularHeight (fun x => H n (q k + r • x)) ≤ b n :=
    (Filter.eventually_all_finset _).2 fun k _ => h m (q k) (hq k)
  filter_upwards [hall] with n hn
  have hcs : Continuous fun x : Space d => H n (c + s • x) := (hc n).comp (by fun_prop)
  refine (ST.annularHeight_le_iff hd hcs).2 fun P hP => ?_
  let k : Fin d → ℤ := fun i => round (s * P 0 i / r)
  have hround : ∀ i, |s * P 0 i - r * k i| ≤ r := fun i => by
    have h1 := abs_sub_round (s * P 0 i / r)
    have h2 : s * P 0 i - r * k i = r * (s * P 0 i / r - round (s * P 0 i / r)) := by
      change _ - r * ((round (s * P 0 i / r) : ℤ) : ℝ) = _; field_simp
    rw [h2, abs_mul, abs_of_pos hr]; nlinarith
  have hk : k ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(N : ℤ)) N) := by
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 ?_)
    have h1 : |(k i : ℝ)| ≤ N := by
      refine le_trans ?_ hN
      have h2 := abs_sub_round (s * P 0 i / r)
      have h3 : |s * P 0 i / r| ≤ s / r := by
        rw [abs_div, abs_mul, abs_of_pos hs, abs_of_pos hr]
        exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hs.le (hP.2.1 i)) hr.le
      have h4 := abs_sub_abs_le_abs_sub (k i : ℝ) (s * P 0 i / r)
      rw [abs_sub_comm] at h4
      change |s * P 0 i / r - (k i : ℝ)| ≤ 1 / 2 at h2
      linarith
    exact_mod_cast h1
  let P' : Curve d := ⟨fun t => c + s • P t, by fun_prop⟩
  have hP' : ∀ t i, P' t i - q k i = s * P t i - r * k i := fun t i => by
    change c i + s * P t i - (c i + r * k i) = _; ring
  obtain ⟨Q, hQ, hQP⟩ := exists_crossing P' (q k) hr (fun i => by rw [hP']; exact hround i) (by
    obtain ⟨-, i, hi⟩ := (ST.mem_frontier_cube two_pos).1 hP.2.2
    refine ⟨1, i, ?_⟩
    rw [hP']
    have h1 : 2 * s - s ≤ |s * P 1 i - s * P 0 i| := by
      have := abs_sub_abs_le_abs_sub (s * P 1 i) (s * P 0 i)
      rw [abs_mul, abs_mul, abs_of_pos hs, hi] at this
      have := mul_le_of_le_one_right hs.le (hP.2.1 i)
      linarith
    have h2 := abs_sub_abs_le_abs_sub (s * P 1 i - s * P 0 i) (r * k i - s * P 0 i)
    rw [show s * P 1 i - s * P 0 i - (r * k i - s * P 0 i) = s * P 1 i - r * k i by ring, abs_sub_comm (r * (k i : ℝ))] at h2
    linarith [hround i])
  have hcq' : Continuous fun x : Space d => H n (q k + r • x) := (hc n).comp (by fun_prop)
  refine le_trans ((ST.le_height_iff hcq' Q).2 fun t => ?_) ((ST.le_annularHeight hcq' hQ).trans (hn k hk))
  obtain ⟨u, hu⟩ := hQP t
  rw [hu]
  exact ST.height_le hcs P u

end ThickPoints.Ot
