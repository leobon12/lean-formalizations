import ThickPoints.SkelRT4

/-! Step P4b: the connectors from `π_{2n}(x)` to `π_n(x)`, pages 19 and 20, (7.8). -/

set_option autoImplicit false
noncomputable section
open Filter Topology Set
open PositiveQMetric
open scoped unitInterval

namespace ThickPoints.Pe
open ThickPoints.RT4

theorem disp_eq (K : ℝ) (q n : ℕ) : disp K q n = K * disp 1 q n := by unfold disp; ring

theorem disp_nonneg (q n : ℕ) : 0 ≤ disp 1 q n := by unfold disp; positivity

theorem small_abs {e : ℕ → ℝ} (h : Small e) : Small (fun n => |e n|) := by
  have h' : Tendsto (fun n : ℕ => |e n / n|) atTop (𝓝 0) := by simpa using Filter.Tendsto.abs h
  refine h'.congr fun n => ?_
  rw [abs_div, Nat.abs_cast]

theorem small_add {e f : ℕ → ℝ} (h : Small e) (h' : Small f) : Small (fun n => e n + f n) := by
  have := Filter.Tendsto.add h h'
  simp only [add_zero] at this
  exact this.congr fun n => by rw [add_div]

/-- P4b with more information: `π` satisfies `π_n(x) = π_{2n}(p_n(x))` for some maps `p_n`, and moves points by at most `disp K q n`. -/
theorem connectors (h1 : StP1) (h4 : StP4a) {d : ℕ} (H : ℕ → Space d → ℝ) (a R : ℝ) (hH : GoodBands H a) :
    ∃ (π p : ℕ → Space d → Space d) (K : ℝ) (q : ℕ) (e : ℕ → ℝ) (n₁ : ℕ), 0 ≤ K ∧ (∀ n, 0 ≤ e n) ∧ Small e ∧ ∀ n ≥ n₁,
      (∀ x, ‖x‖ ≤ R → π n x = π (2 * n) (p n x) ∧ ‖π n x - x‖ ≤ disp K q n) ∧
      (∀ P : Curve d, (∀ t, ‖P t‖ ≤ R) → ∃ P' : Curve d, P' 0 = π n (P 0) ∧ P' 1 = π n (P 1) ∧ ∀ u, ‖P' u - P u‖ ≤ disp K q n ∧
        ∀ j ≥ n, ∃ s, ‖P' u - P s‖ ≤ disp K q n ∧ H n (P s) + a * ((j - n : ℝ) * Real.log 2) - e j ≤ H j (P' u)) ∧
      ∀ x, ‖x‖ ≤ R → ∃ Λ : Path (π (2 * n) x) (π n x), ∀ u (j : ℕ), ∃ k ∈ Icc n (2 * n), ‖Λ u - x‖ ≤ disp K q k ∧
        H (min j k) x + a * ((j - (min j k : ℕ) : ℝ) * Real.log 2) - e j ≤ H j (Λ u) := by
  obtain ⟨hmaj, -, -, hcmp, hlim⟩ := h1
  obtain ⟨K, q, e, p, n₀, hR⟩ := hH.routes (R + 2)
  obtain ⟨π, K', e', n₁, he', hA⟩ := h4 H a (R + 1) K q e p n₀ hH.cont hH.osc (by convert hR using 1; ring)
  obtain ⟨he, hR⟩ := hR
  obtain ⟨E, hE, hEmono, hEe⟩ := hmaj e he
  obtain ⟨C, hC, hcmp⟩ := hcmp q
  set Kf : ℝ := C * |K'| + |K| with hKf
  have hKf0 : 0 ≤ Kf := by positivity
  have hC0 : 0 ≤ C := by linarith
  obtain ⟨o, ho, hosc⟩ := hH.osc (R + 1) (C * Kf) q
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1 ((hlim (C * |K|) q).eventually (gt_mem_nhds one_pos))
  -- the three comparisons of displacements
  have dK' : ∀ m k : ℕ, k ≤ m → disp K' q m ≤ C * |K'| * disp 1 q k := fun m k hkm => by
    rw [disp_eq]
    calc K' * disp 1 q m ≤ |K'| * disp 1 q m := mul_le_mul_of_nonneg_right (le_abs_self _) (disp_nonneg _ _)
      _ ≤ |K'| * (C * disp 1 q k) := mul_le_mul_of_nonneg_left (hcmp k m hkm) (abs_nonneg _)
      _ = _ := by ring
  have dK : ∀ k : ℕ, disp K q k ≤ |K| * disp 1 q k := fun k => by
    rw [disp_eq]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (disp_nonneg _ _)
  have dle : ∀ m k : ℕ, k ≤ m → disp K' q m ≤ disp Kf q k := fun m k hkm => by
    rw [disp_eq Kf, hKf, add_mul]
    have := dK' m k hkm
    have := mul_nonneg (abs_nonneg K) (disp_nonneg q k)
    linarith
  have dadd : ∀ m k : ℕ, k ≤ m → disp K' q m + disp K q k ≤ disp Kf q k := fun m k hkm => by
    rw [disp_eq Kf, hKf, add_mul]
    exact add_le_add (dK' m k hkm) (dK k)
  have dC : ∀ k j : ℕ, j ≤ k → disp Kf q k ≤ disp (C * Kf) q j := fun k j hjk => by
    rw [disp_eq Kf, disp_eq (C * Kf)]
    calc Kf * disp 1 q k ≤ Kf * (C * disp 1 q j) := mul_le_mul_of_nonneg_left (hcmp j k hjk) hKf0
      _ = _ := by ring
  refine ⟨π, p, Kf, q, fun j => E j + |e' j| + |o j|, max n₀ (max n₁ n₂), hKf0,
    fun j => by have := (hEe j).1; positivity, small_add (small_add hE (small_abs he')) (small_abs ho), fun n hn => ?_⟩
  have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn2 : n₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  refine ⟨fun x hx => ?_, fun P hP => ?_, fun x hx => ?_⟩
  · obtain ⟨h, h'⟩ := (hA n hn1).1 x (by linarith)
    exact ⟨h, h'.trans (dle n n le_rfl)⟩
  · obtain ⟨P', h0, h1, h⟩ := (hA n hn1).2 P (fun t => by linarith [hP t])
    refine ⟨P', h0, h1, fun u => ⟨(h u).1.trans (dle n n le_rfl), fun j hj => ?_⟩⟩
    obtain ⟨s, hs, hs'⟩ := (h u).2 j hj
    refine ⟨s, hs.trans (dle n n le_rfl), ?_⟩
    have := (hEe j).1
    linarith [le_abs_self (e' j), abs_nonneg (o j)]
  · obtain ⟨-, -, L, hL⟩ := hR n hn0 x (by linarith)
    have hLb : ∀ t, ‖L t‖ ≤ R + 1 := fun t => by
      obtain ⟨k, hk, hk', -⟩ := hL t
      have h1 : disp K q k ≤ 1 := by
        refine (dK k).trans ?_
        have h2 := (hn₂ n hn2).le
        rw [disp_eq] at h2
        calc |K| * disp 1 q k ≤ |K| * (C * disp 1 q n) := mul_le_mul_of_nonneg_left (hcmp n k hk.1) (abs_nonneg _)
          _ = C * |K| * disp 1 q n := by ring
          _ ≤ 1 := h2
      have := norm_add_le (L t - x) x
      rw [sub_add_cancel] at this
      linarith
    obtain ⟨P', h0, h1, h⟩ := (hA (2 * n) (by omega)).2 L.toContinuousMap hLb
    have hp : π n x = π (2 * n) (p n x) := ((hA n hn1).1 x (by linarith)).1
    refine ⟨⟨P', h0.trans (by simp), h1.trans (by rw [hp]; simp)⟩, fun u j => ?_⟩
    change ∃ k ∈ Icc n (2 * n), ‖P' u - x‖ ≤ disp Kf q k ∧ H (min j k) x + a * ((j - (min j k : ℕ) : ℝ) * Real.log 2) - (E j + |e' j| + |o j|) ≤ H j (P' u)
    have hE0 := (hEe j).1
    have tri : ∀ (v : I) (k : ℕ), k ≤ 2 * n → ‖P' u - L v‖ ≤ disp K' q (2 * n) → ‖L v - x‖ ≤ disp K q k → ‖P' u - x‖ ≤ disp Kf q k := fun v k hk h2 h3 =>
      (norm_sub_le_norm_sub_add_norm_sub _ (L v) _).trans ((add_le_add h2 h3).trans (dadd _ _ hk))
    rcases le_or_gt (2 * n) j with hj | hj
    · obtain ⟨v, hv, hv'⟩ := (h u).2 j hj
      obtain ⟨k, hk, hk', hk''⟩ := hL v
      refine ⟨k, hk, tri v k hk.2 hv hk', ?_⟩
      have h3 := hk'' (2 * n) ⟨hk.2, le_rfl⟩
      have h4 := (hEe n).2.trans (hEmono (by omega : n ≤ j))
      rw [min_eq_right (hk.2.trans hj)]
      change H (2 * n) (L v) + _ - _ ≤ _ at hv'
      have h5 : a * ((j - k : ℝ) * Real.log 2) = a * (((2 * n : ℕ) - k : ℝ) * Real.log 2) + a * ((j - (2 * n : ℕ) : ℝ) * Real.log 2) := by ring
      linarith [le_abs_self (e' j), abs_nonneg (o j)]
    · obtain ⟨k, hk, hk', hk''⟩ := hL u
      have hu : ‖P' u - L u‖ ≤ disp K' q (2 * n) := (h u).1
      have hd := tri u k hk.2 hu hk'
      refine ⟨k, hk, hd, ?_⟩
      rcases le_or_gt k j with hkj | hkj
      · rw [min_eq_right hkj]
        have h3 := hk'' j ⟨hkj, hj.le⟩
        have h4 := (hEe n).2.trans (hEmono (hk.1.trans hkj))
        have h5 := hosc j (L u) (P' u) (hLb u) (by
          rw [norm_sub_rev]; exact hu.trans ((dle _ _ hj.le).trans (dC j j le_rfl)))
        linarith [(abs_le.1 h5).2, le_abs_self (o j), abs_nonneg (e' j)]
      · rw [min_eq_left hkj.le]
        have h5 := hosc j x (P' u) (by linarith) (by rw [norm_sub_rev]; exact hd.trans (dC k j hkj.le))
        rw [sub_self, zero_mul, mul_zero, add_zero]
        linarith [(abs_le.1 h5).2, le_abs_self (o j), abs_nonneg (e' j)]

/-- **P4b**, from P1 and P4a. -/
theorem main_P4b_of (h1 : StP1) (h4 : StP4a) : StP4b := by
  intro d H a R hH
  obtain ⟨π, p, K, q, e, n₁, -, -, he, h⟩ := connectors h1 h4 H a R hH
  refine ⟨π, K, q, e, n₁, he, fun n hn => ⟨fun P hP => ?_, (h n hn).2.2⟩⟩
  obtain ⟨P', h0, h1, h2⟩ := (h n hn).2.1 P hP
  exact ⟨P', h0, h1, fun u => ⟨(h2 u).1, fun j hj => ((h2 u).2 j hj).imp fun s hs => hs.2⟩⟩

end ThickPoints.Pe
