import ConformalDimension.Radial.PB11Tools

/-!
# PB11 core: a thin band at a good scale forces a long physical window (deterministic)

The deterministic heart of blueprint B Proposition B10.1 (packet PB11), in the "count the cells" form:

* `dDiam_thinSet_le` — on a cell `k` with mark `M(t) ≤ E` whose lower mark (in the perturbed metric `M`) is at most
  `Δ`, the thin-band set `P'_k` of the unnormalized metric `D''` has `M`-diameter at most `Λ² E² Δ`
  (PB7's (M3) `M3_thin`, `M3_lowMark` and the Weyl comparison `J·M ∈ [Λ⁻¹, Λ]·D''`);
* `thinBand_window_bound` — if the hull spheres of `M` with radii in `(b₁R, b₂R)` lie (through their escape levels)
  in the Euclidean annulus `e^{t₁ − c_E} ≤ |x| < e^{t₂ + c_E}`, the marks are `≤ E` on the physical window
  `[t₁ − c_E − 7, t₂ + c_E + 7]`, and `M` has a thin band at scale `R` (`IsThinBand`: `diam_M Σ_v ≤ Δ` for a.e.
  `v ∈ [b₁R, b₂R]`), then `(b₂ − b₁)R ≤ (t₂ − t₁ + 2(c_E + 7) + 1)·Λ²E²Δ`.

Proof of the window bound: PA-1's (2.6) (`Hull.thinBand_count`) with the pieces `P'_k = thinSet D'' Θ k` (`k ∈ ℤ`,
preconnected, chained, shrinking to `0` and escaping to `∞`, so their escape levels cover `(0, ∞)`: SH6,
`Hull.Ioi_subset_iUnion_image_escLevel`), `U_k = diam_M P'_k`, `ℓ_k = Low_M` of the shell of `P'_k` (SH5,
`Hull.le_dDiam_hullSphere_of_subset_shell`). A cell contributing to (2.6) contains a point with escape level in
`(b₁R, b₂R)`, hence lies in the annulus, hence `k + Θ ∈ (t₁ − c_E − 7, t₂ + c_E)`; there its mark is `≤ E`, and
"thin" (`ℓ_k ≤ Δ`) gives `U_k ≤ Λ²E²Δ`. The number of such cells is at most `t₂ − t₁ + 2(c_E + 7) + 1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ConformalDimension.Radial.PB11

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The thin-band sets are bounded for every continuous metric (they lie in a closed Euclidean annulus). -/
theorem isBounded_pt_thinSet (hd : 2 ≤ d) (M : ContMetric d) {D'' : ContMetric d} (hD'' : D''.IsLength)
    (Θ : ℝ) (k : ℤ) : Bornology.IsBounded (M.pt '' Marks.thinSet D'' Θ k) := by
  have hsub := Marks.thinSet_subset hd hD'' Θ k
  have hK : IsCompact (Metric.closedBall (0 : Rd d) (2 * Marks.physR Θ (k + 2))) := isCompact_closedBall _ _
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (Hull.continuous_metric_left M 0).continuousOn
  refine Hull.isBounded_image_pt_of_subset M (x := 0) (r := C) fun z hz => ?_
  have hz' : z ∈ Metric.closedBall (0 : Rd d) (2 * Marks.physR Θ (k + 2)) := by
    have h2 : ‖z - 0‖ ≤ 2 * Marks.physR Θ (k + 2) := (hsub hz).2
    rw [Metric.mem_closedBall, dist_zero_right]
    rwa [sub_zero] at h2
  have := hC z hz'
  rw [Real.norm_eq_abs] at this
  exact (le_abs_self _).trans this

/-- **One cell.** If the cell mark of `D''` at cell `k` is `≤ E` and the lower mark of the cell's shell in the metric
`M` is `≤ Δ`, then `diam_M P'_k ≤ Λ² E² Δ`, where `J·M ≤ Λ·D''` and `D'' ≤ Λ·J·M` (Weyl comparison, `J > 0`). -/
theorem dDiam_thinSet_le (hd : 2 ≤ d) {M D'' : ContMetric d} (hD'' : D''.IsLength) {J Λ : ℝ} (hJ : 0 < J)
    (hΛ : 0 < Λ) (hw1 : ∀ x y, J * M.1 (x, y) ≤ Λ * D''.1 (x, y))
    (hw2 : ∀ x y, D''.1 (x, y) ≤ Λ * (J * M.1 (x, y))) {ξ Θ wt E Δ : ℝ} {k : ℤ} {mk : ℝ≥0∞}
    (heq : mk = Marks.cellMark D'' Θ k (-ξ * wt)) (hE : 0 ≤ E) (hmkE : mk ≤ ENNReal.ofReal E)
    (hℓ : Hull.lowMark M 0 (Marks.physR Θ k / 2) (2 * Marks.physR Θ (k + 2)) ≤ Δ) :
    Hull.dDiam M (Marks.thinSet D'' Θ k) ≤ Λ ^ 2 * E ^ 2 * Δ := by
  set a := Marks.physR Θ k / 2 with ha
  set b := 2 * Marks.physR Θ (k + 2) with hb
  have hΔ : 0 ≤ Δ := (Hull.lowMark_nonneg (D := M) 0 a b).trans hℓ
  have hΛJ : 0 ≤ Λ * J := by positivity
  -- the lower mark of `D''` against that of `M`
  have hlowcmp : Hull.lowMark D'' 0 a b ≤ (Λ * J) * Hull.lowMark M 0 a b :=
    lowMark_le_mul hΛJ (fun x y => by rw [mul_assoc]; exact hw2 x y) 0 a b
  -- `Z = e^{ξ w(t)} ≤ E · Low_{D''}`
  have hZ : Real.exp (ξ * wt) ≤ E * Hull.lowMark D'' 0 a b := by
    have h1 := Marks.M3_lowMark (ξ := ξ) hd hD'' heq
    have h2 : mk * ENNReal.ofReal (Hull.lowMark D'' 0 a b) ≤ ENNReal.ofReal (E * Hull.lowMark D'' 0 a b) := by
      rw [ENNReal.ofReal_mul hE]
      exact mul_le_mul' hmkE le_rfl
    have h0 : 0 ≤ E * Hull.lowMark D'' 0 a b := mul_nonneg hE (Hull.lowMark_nonneg (D := D'') 0 a b)
    exact (ENNReal.ofReal_le_ofReal_iff h0).1 (h1.trans h2)
  have hZ' : Real.exp (ξ * wt) ≤ E * (Λ * J) * Δ := by
    calc Real.exp (ξ * wt) ≤ E * Hull.lowMark D'' 0 a b := hZ
      _ ≤ E * ((Λ * J) * Hull.lowMark M 0 a b) := mul_le_mul_of_nonneg_left hlowcmp hE
      _ ≤ E * ((Λ * J) * Δ) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hℓ hΛJ) hE
      _ = E * (Λ * J) * Δ := by ring
  refine Hull.dDiam_le M (by positivity) fun z hz w hw => ?_
  have h1 := Marks.M3_thin (ξ := ξ) hd hD'' heq hz hw
  have h2 : ENNReal.ofReal (Real.exp (ξ * wt)) * mk ≤ ENNReal.ofReal (Real.exp (ξ * wt) * E) := by
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul' le_rfl hmkE
  have hD : D''.1 (z, w) ≤ Real.exp (ξ * wt) * E :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le hE)).1 (h1.trans h2)
  have hJM : J * M.1 (z, w) ≤ J * (Λ ^ 2 * E ^ 2 * Δ) := by
    calc J * M.1 (z, w) ≤ Λ * D''.1 (z, w) := hw1 z w
      _ ≤ Λ * (Real.exp (ξ * wt) * E) := mul_le_mul_of_nonneg_left hD hΛ.le
      _ ≤ Λ * ((E * (Λ * J) * Δ) * E) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hZ' hE) hΛ.le
      _ = J * (Λ ^ 2 * E ^ 2 * Δ) := by ring
  exact le_of_mul_le_mul_left hJM hJ

/-- **A thin band at a good scale forces a long window (deterministic core of B10.1).** -/
theorem thinBand_window_bound (hd : 2 ≤ d) {M D'' : ContMetric d} (hM : M.IsLength) [ProperSpace M.Space]
    (hD'' : D''.IsLength) {J Λ : ℝ} (hJ : 0 < J) (hΛ : 0 < Λ)
    (hw1 : ∀ x y, J * M.1 (x, y) ≤ Λ * D''.1 (x, y)) (hw2 : ∀ x y, D''.1 (x, y) ≤ Λ * (J * M.1 (x, y)))
    {ξ Θ : ℝ} {w : ℝ → ℝ} {mk : ℝ → ℝ≥0∞} (hmk : ∀ t, mk t = Marks.cellMark D'' Θ ⌈t - Θ⌉ (-ξ * w t))
    {R b₁ b₂ Δ E cE t₁ t₂ : ℝ} (hR : 0 < R) (hb₁ : 0 < b₁) (hb : b₁ < b₂) (hE : 0 ≤ E) (hΔ : 0 ≤ Δ)
    (hlow : ∀ x : Rd d, b₁ * R < Hull.escLevel M (cocompact (Rd d)) 0 x → Real.exp (t₁ - cE) ≤ ‖x‖)
    (hhigh : ∀ x : Rd d, Hull.escLevel M (cocompact (Rd d)) 0 x < b₂ * R → ‖x‖ < Real.exp (t₂ + cE))
    (hmark : ∀ t, t₁ - (cE + 7) ≤ t → t ≤ t₂ + (cE + 7) → mk t ≤ ENNReal.ofReal E)
    (hthin : volume (Icc (b₁ * R) (b₂ * R) ∩ Hull.bigSphereRadii M 0 Δ) = 0) :
    (b₂ - b₁) * R ≤ (t₂ - t₁ + 2 * (cE + 7) + 1) * (Λ ^ 2 * E ^ 2 * Δ) := by
  classical
  set P : ℤ → Set (Rd d) := fun k => Marks.thinSet D'' Θ k with hPdef
  set U : ℤ → ℝ := fun k => Hull.dDiam M (P k) with hUdef
  set ℓ : ℤ → ℝ := fun k => Hull.lowMark M 0 (Marks.physR Θ k / 2) (2 * Marks.physR Θ (k + 2)) with hℓdef
  have hsub : ∀ k, ∀ x ∈ P k, Marks.physR Θ k / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * Marks.physR Θ (k + 2) := by
    intro k x hx
    have h := Marks.thinSet_subset hd hD'' Θ k hx
    have h1 : Marks.physR Θ k / 2 ≤ ‖x - 0‖ := h.1
    have h2 : ‖x - 0‖ ≤ 2 * Marks.physR Θ (k + 2) := h.2
    rw [sub_zero] at h1 h2
    exact ⟨h1, h2⟩
  have hP : ∀ k, IsPreconnected (P k) := Marks.isPreconnected_thinSet hd hD'' Θ
  have hU : ∀ k, ∀ x ∈ P k, ∀ y ∈ P k, M.1 (x, y) ≤ U k := fun k x hx y hy =>
    Hull.metric_le_dDiam M (isBounded_pt_thinSet hd M hD'' Θ k) hx hy
  have hℓ : ∀ k v, 0 < v → (P k ∩ Hull.hullSphere M 0 v).Nonempty →
      ℓ k ≤ Hull.dDiam M (Hull.hullSphere M 0 v) := by
    intro k v hv hne
    exact Hull.le_dDiam_hullSphere_of_subset_shell hM (by have := Marks.physR_pos Θ k; positivity)
      (fun x hx => by rw [sub_zero]; exact hsub k x hx) le_rfl hv hne
  have he1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hsmall : ∀ δ > 0, ∃ k, ∀ x ∈ P k, ‖x - 0‖ < δ := by
    intro δ hδ
    refine ⟨⌊Real.log (δ / 2) - Θ⌋ - 7, fun x hx => ?_⟩
    rw [sub_zero]
    refine (hsub _ x hx).2.trans_lt ?_
    rw [Marks.physR]
    have hk : (((⌊Real.log (δ / 2) - Θ⌋ - 7 + 2 : ℤ)) : ℝ) + (Θ + 4) < Real.log (δ / 2) := by
      push_cast; linarith [Int.floor_le (Real.log (δ / 2) - Θ)]
    have := Real.exp_lt_exp.2 hk
    rw [Real.exp_log (by positivity)] at this
    linarith
  have hlarge : ∀ R', ∃ k, ∀ x ∈ P k, R' < ‖x - 0‖ := by
    intro R'
    refine ⟨⌈Real.log (2 * (|R'| + 1)) - Θ⌉, fun x hx => ?_⟩
    rw [sub_zero]
    refine lt_of_lt_of_le ?_ (hsub _ x hx).1
    rw [Marks.physR]
    have hk : Real.log (2 * (|R'| + 1)) < ((⌈Real.log (2 * (|R'| + 1)) - Θ⌉ : ℤ) : ℝ) + (Θ + 4) := by
      linarith [Int.le_ceil (Real.log (2 * (|R'| + 1)) - Θ)]
    have := Real.exp_lt_exp.2 hk
    rw [Real.exp_log (by positivity)] at this
    linarith [le_abs_self R']
  have hcov : Ioo (b₁ * R) (b₂ * R) ⊆ ⋃ k, Hull.escLevel M (cocompact (Rd d)) 0 '' P k := by
    refine Subset.trans ?_ (Hull.Ioi_subset_iUnion_image_escLevel hM hP
      (Marks.thinSet_inter_succ_nonempty hd hD'' Θ) hsmall hlarge)
    intro v hv
    exact (mul_pos hb₁ hR).trans hv.1
  have hΔ' : ∀ᵐ v ∂volume, v ∈ Ioo (b₁ * R) (b₂ * R) → Hull.dDiam M (Hull.hullSphere M 0 v) ≤ Δ := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hthin] with v hv hvI
    by_contra hcon
    exact hv ⟨Ioo_subset_Icc_self hvI, lt_of_not_ge hcon⟩
  have key := Hull.thinBand_count hM (c := 0) (P := P) (U := U) (ℓ := ℓ) (mul_pos hb₁ hR).le hP hU hℓ hcov hΔ'
  -- the window of relevant cells
  set Pc := cE + 7 with hPc
  set W : Finset ℤ := Finset.Icc ⌈t₁ - Pc - Θ⌉ ⌊t₂ + Pc - Θ⌋ with hW
  set V := Λ ^ 2 * E ^ 2 * Δ with hV
  have hV0 : 0 ≤ V := by positivity
  have hsumW : ∑' k : ℤ, (if k ∈ W then ENNReal.ofReal V else 0) = W.card * ENNReal.ofReal V := by
    rw [tsum_eq_sum (s := W) (fun k hk => by simp [hk])]
    rw [Finset.sum_congr rfl (fun k hk => by simp [hk] : ∀ k ∈ W, (if k ∈ W then ENNReal.ofReal V else 0) =
      ENNReal.ofReal V), Finset.sum_const, nsmul_eq_mul]
  -- a contributing cell lies in the window
  have hwin : ∀ k : ℤ, 0 < volume (Hull.escLevel M (cocompact (Rd d)) 0 '' P k ∩ Ioo (b₁ * R) (b₂ * R)) →
      t₁ - Pc < (k : ℝ) + Θ ∧ (k : ℝ) + Θ < t₂ + Pc := by
    intro k hc
    obtain ⟨v, ⟨x, hxP, hxv⟩, hvI⟩ := nonempty_of_measure_ne_zero hc.ne'
    have hx1 : Real.exp (t₁ - cE) ≤ ‖x‖ := hlow x (hxv ▸ hvI.1)
    have hx2 : ‖x‖ < Real.exp (t₂ + cE) := hhigh x (hxv ▸ hvI.2)
    obtain ⟨hxa, hxb⟩ := hsub k x hxP
    constructor
    · have h3 : Real.exp (t₁ - cE) < Real.exp ((k : ℝ) + Θ + 7) := by
        calc Real.exp (t₁ - cE) ≤ ‖x‖ := hx1
          _ ≤ 2 * Marks.physR Θ (k + 2) := hxb
          _ < Real.exp 1 * Marks.physR Θ (k + 2) := mul_lt_mul_of_pos_right he1 (Marks.physR_pos Θ _)
          _ = Real.exp ((k : ℝ) + Θ + 7) := by rw [Marks.physR, ← Real.exp_add]; push_cast; ring_nf
      have := Real.exp_lt_exp.1 h3
      linarith
    · have h3 : Real.exp ((k : ℝ) + Θ + 4) < Real.exp (t₂ + cE + 1) := by
        calc Real.exp ((k : ℝ) + Θ + 4) = Marks.physR Θ k := by rw [Marks.physR]; ring_nf
          _ ≤ 2 * ‖x‖ := by linarith
          _ < 2 * Real.exp (t₂ + cE) := by linarith
          _ < Real.exp 1 * Real.exp (t₂ + cE) := mul_lt_mul_of_pos_right he1 (Real.exp_pos _)
          _ = Real.exp (t₂ + cE + 1) := by rw [← Real.exp_add]; ring_nf
      have := Real.exp_lt_exp.1 h3
      linarith
  have hmain : ENNReal.ofReal ((b₂ - b₁) * R) ≤ W.card * ENNReal.ofReal V := by
    refine key.trans ((ENNReal.tsum_le_tsum fun k => ?_).trans hsumW.le)
    split_ifs with hc hkW hkW
    · -- a contributing cell: its marks are controlled and its diameter is small
      refine ENNReal.ofReal_le_ofReal ?_
      obtain ⟨hk1, hk2⟩ := hwin k hc.1
      set t := (k : ℝ) + Θ with ht
      have hceil : ⌈t - Θ⌉ = k := by rw [ht, add_sub_cancel_right, Int.ceil_intCast]
      have heq : mk t = Marks.cellMark D'' Θ k (-ξ * w t) := by rw [hmk t, hceil]
      exact dDiam_thinSet_le hd hD'' hJ hΛ hw1 hw2 heq hE (hmark t hk1.le hk2.le) hc.2
    · -- a contributing cell outside the window: impossible
      exfalso
      obtain ⟨hk1, hk2⟩ := hwin k hc.1
      apply hkW
      rw [hW, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
      constructor <;> linarith
    · exact bot_le
    · exact bot_le
  have hreal : (b₂ - b₁) * R ≤ W.card * V := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hmain
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) hV0)).1 hmain
  have hcard := card_Icc_int_le (t₁ - Pc - Θ) (t₂ + Pc - Θ)
  have hpos : 0 < (b₂ - b₁) * R := mul_pos (sub_pos.2 hb) hR
  rcases le_or_gt (t₂ + Pc - Θ - (t₁ - Pc - Θ) + 1) 0 with h0 | h0
  · rw [max_eq_left h0] at hcard
    have : (W.card : ℝ) * V ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcard hV0
    linarith
  · rw [max_eq_right h0.le] at hcard
    calc (b₂ - b₁) * R ≤ W.card * V := hreal
      _ ≤ (t₂ + Pc - Θ - (t₁ - Pc - Θ) + 1) * V := mul_le_mul_of_nonneg_right hcard hV0
      _ = (t₂ - t₁ + 2 * (cE + 7) + 1) * V := by rw [hPc]; ring

end ConformalDimension.Radial.PB11
