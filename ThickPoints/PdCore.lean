import ThickPoints.PdDefs

/-! P4a (Lemma 7.1), part 2: displacement, limit and height along the sequence of curves, and the proof from P1 and P2a. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open scoped unitInterval NNReal

namespace ThickPoints.Pd
open ThickPoints.RT4

variable {d : ℕ} {H : ℕ → Space d → ℝ} {a K : ℝ} {q : ℕ} {e : ℕ → ℝ} {p : ℕ → Space d → Space d} {n : ℕ} {Q : ℕ → Curve d}

/-- The total displacement from step `i` to step `i + m`. -/
theorem seq_disp (hQ : ∀ i, IsStep H a K q e p (2 ^ i * n) (Q i) (Q (i + 1))) (i m : ℕ) (u : I) :
    ‖Q (i + m) u - Q i u‖ ≤ ∑ h ∈ Finset.range m, (K + 1) * disp 1 q (2 ^ h * (2 ^ i * n)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := ((hQ (i + m)).2.2 u).1
    have h3 : ‖Q (i + m + 1) u - Q i u‖ ≤ ‖Q (i + m + 1) u - Q (i + m) u‖ + ‖Q (i + m) u - Q i u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h4 : 2 ^ (i + m) * n = 2 ^ m * (2 ^ i * n) := by ring
    rw [h4] at h1
    rw [Finset.sum_range_succ, ← add_assoc]
    linarith

/-- The endpoints of the curves are orbits. -/
theorem seq_end (hQ : ∀ i, IsStep H a K q e p (2 ^ i * n) (Q i) (Q (i + 1))) (i : ℕ) :
    Q i 0 = orb p n i (Q 0 0) ∧ Q i 1 = orb p n i (Q 0 1) := by
  induction i with
  | zero => exact ⟨rfl, rfl⟩
  | succ i ih => exact ⟨by rw [(hQ i).1, ih.1, orb], by rw [(hQ i).2.1, ih.2, orb]⟩

/-- The limit curve. -/
theorem seq_limit (hK : 0 ≤ K) (hn : 1 ≤ n) (hQ : ∀ i, IsStep H a K q e p (2 ^ i * n) (Q i) (Q (i + 1)))
    (hsum : ∀ m ≥ n, ∀ i : ℕ, ∑ h ∈ Finset.range i, disp 1 q (2 ^ h * m) ≤ 2 * disp 1 q m) (hlim : Tendsto (disp 1 q) atTop (𝓝 0)) :
    ∃ P' : Curve d, P' 0 = piLim p n (Q 0 0) ∧ P' 1 = piLim p n (Q 0 1) ∧ ∀ i u, ‖P' u - Q i u‖ ≤ (K + 1) * (2 * disp 1 q (2 ^ i * n)) := by
  have hb : ∀ i m u, ‖Q (i + m) u - Q i u‖ ≤ (K + 1) * (2 * disp 1 q (2 ^ i * n)) := fun i m u => by
    refine (seq_disp hQ i m u).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hsum _ (Nat.le_mul_of_pos_left n (by positivity)) m) (by linarith)
  have hpow : Tendsto (fun i : ℕ => 2 ^ i * n) atTop atTop :=
    tendsto_atTop_mono (fun i => (Nat.lt_two_pow_self).le.trans (Nat.le_mul_of_pos_right _ hn)) tendsto_id
  have ht : Tendsto (fun i : ℕ => (K + 1) * (2 * disp 1 q (2 ^ i * n))) atTop (𝓝 0) := by
    simpa using ((hlim.comp hpow).const_mul 2).const_mul (K + 1)
  have hc : CauchySeq Q := by
    refine cauchySeq_of_le_tendsto_0' _ (fun i m him => ?_) ht
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le him
    rw [dist_comm, ContinuousMap.dist_le (by have := (disp_one_pos q (2 ^ i * n)).le; positivity)]
    intro u
    rw [dist_eq_norm]
    exact hb i m u
  obtain ⟨P', hP'⟩ := cauchySeq_tendsto_of_complete hc
  have hpt : ∀ u, Tendsto (fun i => Q i u) atTop (𝓝 (P' u)) := fun u => ((ContinuousEvalConst.continuous_eval_const u).tendsto P').comp hP'
  refine ⟨P', ?_, ?_, fun i u => ?_⟩
  · exact (((hpt 0).congr fun i => (seq_end hQ i).1).limUnder_eq).symm
  · exact (((hpt 1).congr fun i => (seq_end hQ i).2).limUnder_eq).symm
  · refine le_of_tendsto ((((hpt u).comp (tendsto_add_atTop_nat i)).sub_const (Q i u)).norm) (Eventually.of_forall fun m => ?_)
    simpa only [Function.comp, add_comm m i] using hb i m u

/-- The height at step `i + 1`, for the depths between `2^i n` and `2^{i+1} n`: follow the times back. -/
theorem seq_height (hQ : ∀ i, IsStep H a K q e p (2 ^ i * n) (Q i) (Q (i + 1))) (i : ℕ) :
    ∀ j ∈ Icc (2 ^ i * n) (2 ^ (i + 1) * n), ∀ u, ∃ s, ‖Q (i + 1) u - Q 0 s‖ ≤ ∑ h ∈ Finset.range (i + 1), (K + 1) * disp 1 q (2 ^ h * n) ∧
      H n (Q 0 s) + a * ((j - n : ℝ) * Real.log 2) - ∑ h ∈ Finset.range (i + 1), e (2 ^ h * n) ≤ H j (Q (i + 1) u) := by
  induction i with
  | zero =>
    intro j hj u
    obtain ⟨s, hs, h⟩ := ((hQ 0).2.2 u).2
    refine ⟨s, by simpa using hs, ?_⟩
    simpa using h j (by simpa using hj)
  | succ i ih =>
    intro j hj u
    obtain ⟨v, hv, h⟩ := ((hQ (i + 1)).2.2 u).2
    obtain ⟨s, hs, h'⟩ := ih (2 ^ (i + 1) * n) ⟨Nat.mul_le_mul_right n (Nat.pow_le_pow_right two_pos i.le_succ), le_rfl⟩ v
    have h1 := h j ⟨hj.1, hj.2.trans_eq (by ring)⟩
    have h3 : ‖Q (i + 1 + 1) u - Q 0 s‖ ≤ ‖Q (i + 1 + 1) u - Q (i + 1) v‖ + ‖Q (i + 1) v - Q 0 s‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    refine ⟨s, ?_, ?_⟩ <;> rw [Finset.sum_range_succ _ (i + 1)]
    · linarith
    · linear_combination h1 + h'

/-- **P4a in the stronger form**: `π_n` is the limit of the orbit of the maps `p`, so it does not depend on `R`, `K`, `q`, `e`, `H`, `a`. -/
theorem refine_piLim (h1 : StP1) (h2 : StP2a) (H : ℕ → Space d → ℝ) (a R K : ℝ) (q : ℕ) (e : ℕ → ℝ) (p : ℕ → Space d → Space d) (n₀ : ℕ)
    (ho : Osc H) (hr : RoutesAt H a (R + 1) K q e p n₀) :
    ∃ (K' : ℝ) (e' : ℕ → ℝ) (n₁ : ℕ), Small e' ∧ ∀ n ≥ n₁,
      (∀ x, ‖x‖ ≤ R → ‖piLim p n x - x‖ ≤ disp K' q n) ∧
      ∀ P : Curve d, (∀ t, ‖P t‖ ≤ R) → ∃ P' : Curve d, P' 0 = piLim p n (P 0) ∧ P' 1 = piLim p n (P 1) ∧ ∀ u, ‖P' u - P u‖ ≤ disp K' q n ∧
        ∀ j ≥ n, ∃ s, ‖P' u - P s‖ ≤ disp K' q n ∧ H n (P s) + a * ((j - n : ℝ) * Real.log 2) - e' j ≤ H j (P' u) := by
  rcases lt_or_ge R 0 with hR | hR
  · exact ⟨0, 0, 0, by simp [RT4.Small], fun n _ => ⟨fun x hx => absurd (hx.trans_lt hR) (norm_nonneg x).not_gt,
      fun P hP => absurd ((hP 0).trans_lt hR) (norm_nonneg _).not_gt⟩⟩
  have hK : 0 ≤ K := by
    have h := (norm_nonneg _).trans (hr.2 n₀ le_rfl 0 (by simp; linarith)).1
    rw [disp_eq] at h
    exact nonneg_of_mul_nonneg_left h (disp_one_pos q n₀)
  obtain ⟨-, hb, hc, hd, hl⟩ := h1
  obtain ⟨e₁, he₁, hs₁⟩ := hb e hr.1
  obtain ⟨n₂, hn₂⟩ := hc q
  obtain ⟨C, hC, hCd⟩ := hd q
  obtain ⟨e₂, he₂, hs₂⟩ := ho (R + 1) ((K + 1) * 2 * C) q
  have hev : ∀ᶠ n in atTop, (K + 1) * (2 * disp 1 q n) ≤ 1 := by
    have ht : Tendsto (fun n : ℕ => (K + 1) * (2 * disp 1 q n)) atTop (𝓝 0) := by simpa using ((hl 1 q).const_mul 2).const_mul (K + 1)
    exact ht.eventually_le_const one_pos
  obtain ⟨n₃, hn₃⟩ := eventually_atTop.1 hev
  have main : ∀ n ≥ max 1 (max n₀ (max n₂ n₃)), ∀ P : Curve d, (∀ t, ‖P t‖ ≤ R) → ∃ P' : Curve d, P' 0 = piLim p n (P 0) ∧ P' 1 = piLim p n (P 1) ∧
      ∀ u, ‖P' u - P u‖ ≤ disp ((K + 1) * (2 * C + 2)) q n ∧ ∀ j ≥ n, ∃ s, ‖P' u - P s‖ ≤ disp ((K + 1) * (2 * C + 2)) q n ∧
        H n (P s) + a * ((j - n : ℝ) * Real.log 2) - (e₁ j + e₂ j) ≤ H j (P' u) := by
    intro n hn P hP
    simp only [ge_iff_le, max_le_iff] at hn
    obtain ⟨hn1, hn0, hn2, hn3⟩ := hn
    have hD := disp_one_pos q n
    have hsum : ∀ i : ℕ, ∑ h ∈ Finset.range i, (K + 1) * disp 1 q (2 ^ h * n) ≤ (K + 1) * (2 * disp 1 q n) := fun i => by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hn₂ n hn2 i) (by linarith)
    obtain ⟨Q, hQ0, hQ⟩ := exists_seq h2 hr hn0 (fun i => (hsum i).trans (hn₃ n hn3)) P hP
    obtain ⟨P', h0, h1', hlim⟩ := seq_limit hK hn1 hQ (fun m hm => hn₂ m (hn2.trans hm)) (hl 1 q)
    subst hQ0
    have hP'0 : ∀ u, ‖P' u - Q 0 u‖ ≤ (K + 1) * (2 * disp 1 q n) := fun u => by simpa using hlim 0 u
    have hKC : (K + 1) * (2 * disp 1 q n) + (K + 1) * (2 * (C * disp 1 q n)) = disp ((K + 1) * (2 * C + 2)) q n := by
      rw [disp_eq ((K + 1) * (2 * C + 2))]; ring
    have hpos : 0 ≤ (K + 1) * (2 * (C * disp 1 q n)) := by positivity
    refine ⟨P', h0, h1', fun u => ⟨by linarith [hP'0 u], fun j hj => ?_⟩⟩
    obtain ⟨i, hi1, hi2⟩ : ∃ i : ℕ, 2 ^ i * n ≤ j ∧ j ≤ 2 ^ (i + 1) * n := by
      have hne : j / n ≠ 0 := (Nat.div_pos hj hn1).ne'
      refine ⟨Nat.log 2 (j / n), ?_, ?_⟩
      · exact (Nat.le_div_iff_mul_le hn1).1 (Nat.pow_log_le_self 2 hne)
      · exact ((Nat.div_lt_iff_lt_mul hn1).1 (Nat.lt_pow_succ_log_self one_lt_two (j / n))).le
    obtain ⟨s, hs, hh⟩ := seq_height hQ i j ⟨hi1, hi2⟩ u
    have hPQ := hlim (i + 1) u
    have hdn : disp 1 q (2 ^ (i + 1) * n) ≤ C * disp 1 q n := hCd n _ (Nat.le_mul_of_pos_left n (by positivity))
    have hdj : disp 1 q (2 ^ (i + 1) * n) ≤ C * disp 1 q j := hCd j _ hi2
    refine ⟨s, ?_, ?_⟩
    · have h3 : ‖P' u - Q 0 s‖ ≤ ‖P' u - Q (i + 1) u‖ + ‖Q (i + 1) u - Q 0 s‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      have h4 : (K + 1) * (2 * disp 1 q (2 ^ (i + 1) * n)) ≤ (K + 1) * (2 * (C * disp 1 q n)) := by gcongr
      linarith [hsum (i + 1)]
    · have h4 : (K + 1) * (2 * disp 1 q (2 ^ (i + 1) * n)) ≤ (K + 1) * (2 * (C * disp 1 q j)) := by gcongr
      have h5 : ‖P' u‖ ≤ R + 1 := by
        have := norm_le_norm_add_norm_sub' (P' u) (Q 0 u)
        linarith [hP'0 u, hP u, hn₃ n hn3]
      have h6 := hs₂ j (P' u) (Q (i + 1) u) h5 (by rw [disp_eq]; linarith)
      have h7 := hs₁ n i j hn1 hi1
      linarith [(abs_le.1 h6).1]
  refine ⟨(K + 1) * (2 * C + 2), fun j => e₁ j + e₂ j, _, by simpa [RT4.Small, add_div] using he₁.add he₂, fun n hn => ⟨fun x hx => ?_, main n hn⟩⟩
  obtain ⟨P', h0, -, h⟩ := main n hn (ContinuousMap.const I x) fun _ => hx
  have := (h 0).1
  rw [h0] at this
  exact this

/-- P4a from P1 and P2a. -/
theorem main_P4a_of (h1 : StP1) (h2 : StP2a) : StP4a := by
  intro d H a R K q e p n₀ _ ho hr
  obtain ⟨K', e', n₁, he, h⟩ := refine_piLim h1 h2 H a R K q e p n₀ ho hr
  exact ⟨piLim p, K', e', n₁, he, fun n hn => ⟨fun x hx => ⟨piLim_shift p n x, (h n hn).1 x hx⟩, (h n hn).2⟩⟩

end ThickPoints.Pd
