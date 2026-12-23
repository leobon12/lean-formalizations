import NonposCharge.Proofs.S10CanG
import NonposCharge.Proofs.S15Sep

/-!
# Proposition 10.5 (`prop:canonsystem`): the part `PartShell`

Text: Step 3 of the proof, from "For the other inequality" on. Let `P` be a `D₀`-path in `C_2 \ C_1°` of length `< c` from `x ∈ ∂C_1` to `y ∈ ∂C_2`.
* `connect_point`: in the coordinates of a certified label an arm across `{2 ≤ |·|_∞ ≤ 8}` is connected to a point of `C_1(w)`, `|w|_∞ = 5`, at a cost of at most a constant times its length.
* `label_point`: the same for a label `(z,j)` of a metric. `ring_small`: the length of `P` in the shell of the label at `x` tends to zero. `near_point`: so there are points as close to `P` as we like, in the direction `w` from `x`.
* `crossing_lt`: a metric with `D(u,v) < c`, `u` in the interior of `C_1`, `v` outside `C_2`, has `𝖳_D < c`.
With `w` directed to the interior of `C_1` at `x`, and away from `C_2` at `y`, this gives `D₀(u,v) < c` for such points, and the recovery sequences give `D_k(u_k,v_k) < c` for large `k`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S10Shl
open NonposCharge.Proofs.Bind (intDist_le_len_sub)

variable {d : ℕ}

private theorem tpos (x : ℝ) : (0 : ℝ) < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) _

/-- An arm in the coordinates of a certified label is connected to the cube `C_1(w)`, `|w|_∞ = 5`. -/
theorem connect_point (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) (L : ℕ) : ∃ Kc : ℝ≥0∞, Kc ≠ ∞ ∧
    ∀ (η : ℕ → Space d → ℝ) (X : ExtMetric (Space d)), (∀ l, Continuous (η l)) → IsLocallyRegular X → Certified ξ q L ⊤ η X X →
    ∀ (P : ℝ → Space d) (a b : ℝ), ShellArm X P a b → ∀ w : Space d, supD 0 w = 5 →
    ∃ s ∈ Icc a b, ∃ p ∈ cbox w 1, X (P s, p) ≤ Kc * X.len P a b := by
  obtain ⟨C, hC, h⟩ := certificate_consequences hd hξ q
  obtain ⟨T, hT, hTc, hKT, hTA⟩ := exists_shellCover (by omega : 2 ≤ d) L
  have hlb := level_bounds L
  set l := L + 20 with hl
  set A : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l)) with hA
  set M : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l) + 1) with hM
  set F : ℝ≥0∞ := ENNReal.ofReal (C * L ^ 2 * (2 : ℝ) ^ (-(9 / 10 : ℝ) * l)) with hF
  set B : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (C * L * l)) with hB
  set N : ℝ≥0∞ := M / ENNReal.ofReal (1 / 2 - 1 / 4) with hN
  have hN' : N ≠ ∞ := (ENNReal.div_lt_top ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.2 (by norm_num)).ne').ne
  refine ⟨(A + F * N) * B + F, ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hN'⟩) ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩, fun η X hη hX hc P a b hP w hw => ?_⟩
  have hd0 : 0 < d := by omega
  -- the level path of the arm
  obtain ⟨x, hx⟩ : ∃ x : ℝ → Space d, IsLevelPath X (supD 0) P a b 3 7 x l := by
    obtain ⟨t₁, ht₁, h₁⟩ := hP.lo
    obtain ⟨t₂, ht₂, h₂⟩ := hP.hi
    exact exists_isLevelPath hX (supD_lip hd0 0) hP.curve (fun t ht => shell_subset_annA (hP.maps ht)) hP.finite (hlb.1.trans (by norm_num)) ht₁ ht₂
      (h₁.trans (by norm_num)) (le_trans (by norm_num) h₂)
  -- the short path near `w`
  set i₀ : Fin d := ⟨0, hd0⟩
  set w' : Space d := w + EuclideanSpace.single i₀ (3 / 4) with hw'
  have hww : w' ∈ cbox w (3 / 4) := fun i => by
    rw [hw', PiLp.add_apply, add_sub_cancel_left, PiLp.single_apply]
    split_ifs <;> norm_num
  have near : ∀ p ∈ cbox w 1, p ∈ T := fun p hp => hKT ((mem_shell_S11Fin (by norm_num) (by norm_num)).2 (by
    have e := abs_le.1 (supD_lip hd0 0 _ _ _ hp)
    rw [hw] at e
    constructor <;> linarith [e.1, e.2]))
  have hwT : w ∈ T := near w fun i => by simp
  have hw'T : w' ∈ T := near w' (cbox_mono w (by norm_num) hww)
  obtain ⟨P', b', hP', hPm, hlen', h0, hb⟩ := exists_path_of_coarse hc (by omega : L ≤ l) hT hTc (hTA.trans shell_subset_annA) hwT hw'T
  obtain ⟨x', hx'⟩ : ∃ x' : ℝ → Space d, IsLevelPath X (supD w) P' 0 b' (1 / 4) (1 / 2) x' l := by
    refine exists_isLevelPath hX (supD_lip hd0 w) hP' (fun t ht => shell_subset_annA (hTA (hPm ht))) (hlen'.trans_lt ENNReal.ofReal_lt_top).ne
      (hlb.1.trans (by norm_num)) (left_mem_Icc.2 hP'.1) (right_mem_Icc.2 hP'.1) (((supD_le_iff (by positivity)).2 h0).trans (hlb.2.1.trans (by norm_num))) ?_
    by_contra! hlt
    have e1 := ((supD_lt_iff (by norm_num)).1 hlt) i₀
    have e2 := (hb i₀).trans hlb.2.1
    have e3 : w' i₀ = w i₀ + 3 / 4 := by simp [hw']
    rw [e3] at e2
    have e4 := abs_lt.1 e1; have e5 := abs_le.1 e2
    linarith [e4.1, e4.2, e5.1, e5.2]
  have hin : ∀ τ ∈ Icc (3 : ℝ) 7, x τ ∈ T := fun τ hτ => by
    obtain ⟨s, -, h1, h2, -⟩ := hx.first τ hτ
    refine hKT ((mem_shell_S11Fin (by norm_num) (by norm_num)).2 ?_)
    rw [h2, h1]; exact hτ
  have hin' : ∀ τ ∈ Icc (1 / 4 : ℝ) (1 / 2), x' τ ∈ cbox w 1 := fun τ hτ => by
    obtain ⟨s, -, h1, h2, -⟩ := hx'.first τ hτ
    rw [← supD_le_iff (by norm_num), h2, h1]
    linarith [hτ.2]
  obtain ⟨-, hlow, hjoin⟩ := h L ⊤ η X X hη hX hX hc X (Or.inl rfl) l (by omega) le_top (supD 0) P a b 3 7 x hx
  obtain ⟨τ, hτ, τ', hτ', hle⟩ := hjoin T hT hTc (hTA.trans shell_subset_annA) X (Or.inl rfl) (supD w) P' 0 b' (1 / 4) (1 / 2) x' hx' hin
    fun τ hτ => near _ (hin' τ hτ)
  obtain ⟨s, hs, -, h2, -⟩ := hx.first τ hτ
  refine ⟨s, hs, x' τ', hin' τ' hτ', ?_⟩
  rw [h2] at hle
  refine (NonposCharge.le_intDist X _ _ _).trans (hle.trans ?_)
  have k1 : (1 : ℝ≥0∞) ≤ B * X.len P a b := by
    refine le_trans ?_ (mul_le_mul' le_rfl hlow)
    rw [hB, ← ENNReal.ofReal_mul (tpos _).le, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : (2 : ℝ) ^ (C * L * l) * (2 : ℝ) ^ (-(C * L * l)) = 1 := by rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
    rw [mul_left_comm, e]; norm_num
  have k2 : X.len P a b / ENNReal.ofReal (7 - 3) ≤ X.len P a b :=
    ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)))
  calc _ ≤ A + F * (X.len P a b + N) := add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add k2 (ENNReal.div_le_div_right hlen' _)))
    _ = (A + F * N) * 1 + F * X.len P a b := by ring
    _ ≤ (A + F * N) * (B * X.len P a b) + F * X.len P a b := add_le_add (mul_le_mul' le_rfl k1) le_rfl
    _ = _ := by ring

/-- A path which crosses the shell of a certified label `(z,j)` comes close to a point of `z + 2^{-j} C_1(w)`. -/
theorem label_point (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) (L : ℕ) : ∃ Kc : ℝ≥0∞, Kc ≠ ∞ ∧
    ∀ (κ : ℕ → PosReal) (f : ℕ → Space d → ℝ) (X : ExtMetric (Space d)), (∀ l, Continuous (f l)) → IsLocallyRegular X →
    ∀ (y : Space d) (j : ℕ), LabelCertified ξ q κ κ f X X L ⊤ (centerAt j y) j →
    ∀ (P : ℝ → Space d) (a b : ℝ) (hP : X.IsCurve P a b) (hL : X.len P a b ≠ ∞),
      (∃ t ∈ Icc a b, P t ∈ cbox (centerAt j y) (2 * (2 : ℝ) ^ (-(j : ℝ)))) → (∃ t ∈ Icc a b, P t ∉ obox (centerAt j y) (8 * (2 : ℝ) ^ (-(j : ℝ)))) →
      ∀ w : Space d, supD 0 w = 5 → ∃ t ∈ Icc a b, ∃ p : Space d, (∀ i, |p i - centerAt j y i - (2 : ℝ) ^ (-(j : ℝ)) * w i| ≤ (2 : ℝ) ^ (-(j : ℝ))) ∧
        X (P t, p) ≤ Kc * lenMeasure X P hP hL (ring j y) := by
  obtain ⟨Kc, hK, h⟩ := connect_point hd hξ q L
  refine ⟨Kc, hK, fun κ f X hf hX y j hc P a b hP hL h1 h2 w hw => ?_⟩
  set z : Space d := centerAt j y with hz
  set c : PosReal := (unitAt ξ κ f z j)⁻¹ with hcdef
  set r : PosReal := twoPow (-(j : ℝ)) with hr
  have hη : ∀ l, Continuous (labelEta f z j l) := fun l =>
    ((hf (j + l)).comp (continuous_const.add (continuous_id.const_smul ((2 : ℝ) ^ (-(j : ℝ)))))).sub continuous_const
  obtain ⟨u, v, huv, harm, hlen⟩ := exists_shellArm hX hP hL c r z h1 h2
  obtain ⟨s, hs, p, hp, hle⟩ := h (labelEta f z j) (affMet c r z X) hη (affMet_isLocallyRegular hX c r z) hc _ u v harm w hw
  refine ⟨s, huv hs, affE r z p, fun i => ?_, ?_⟩
  · have e : affE r z p i - z i - (2 : ℝ) ^ (-(j : ℝ)) * w i = (2 : ℝ) ^ (-(j : ℝ)) * (p i - w i) := by
      rw [affE_coord]; change z i + (2 : ℝ) ^ (-(j : ℝ)) * p i - z i - _ = _; ring
    rw [e, abs_mul, abs_of_pos (tpos _)]
    exact mul_le_of_le_one_right (tpos _).le (hp i)
  · have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 c.2).ne'
    have e : affMet c r z X (((affE r z).symm ∘ P) s, p) = ENNReal.ofReal c * X (P s, affE r z p) := by
      change _ * X (affE r z ((affE r z).symm (P s)), _) = _
      rw [Equiv.apply_symm_apply]; rfl
    rw [e] at hle
    refine (ENNReal.mul_le_mul_iff_right hc0 ENNReal.ofReal_ne_top).1 (hle.trans ((mul_le_mul' le_rfl hlen).trans_eq ?_))
    rw [mul_left_comm]; rfl

/-- The mass in the shells of the labels at `x` tends to zero. -/
theorem ring_small {ν : Measure (Space d)} (hν : ν univ ≠ ∞) (x : Space d) : Tendsto (fun j : ℕ => ν (ring j x)) atTop (𝓝 0) := by
  refine ENNReal.tendsto_atTop_zero_of_tsum_ne_top (ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num : (3 : ℝ≥0∞) ≠ ∞) hν) ?_)
  rw [ENNReal.tsum_eq_iSup_sum]
  exact iSup_le fun F => sum_measure_ring_le ν F x

/-- Points close to a path in the direction `w` from one of its points `x`, if there are infinitely many certified labels at `x`. -/
theorem near_point (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {q : ℝ} {L : ℕ} {κ : ℕ → PosReal} {f : ℕ → Space d → ℝ} {X : ExtMetric (Space d)}
    (hf : ∀ l, Continuous (f l)) (hX : IsLocallyRegular X) {x : Space d} (hc : ∃ᶠ j : ℕ in atTop, LabelCertified ξ q κ κ f X X L ⊤ (centerAt j x) j)
    {P : ℝ → Space d} {a b : ℝ} (hP : X.IsCurve P a b) (hL : X.len P a b ≠ ∞) (hx : ∃ t ∈ Icc a b, P t = x) (hne : ∃ t ∈ Icc a b, P t ∉ obox x 1)
    {w : Space d} (hw : supD 0 w = 5) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 16 ∧ ∃ t ∈ Icc a b, ∃ p : Space d, (∀ i, |p i - x i - r * w i| ≤ 2 * r) ∧ X (P t, p) ≤ ε := by
  obtain ⟨Kc, hK, h⟩ := label_point hd hξ q L
  have h1 : Tendsto (fun j : ℕ => Kc * lenMeasure X P hP hL (ring j x)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := Kc) (ring_small (ν := lenMeasure X P hP hL) (by rwa [lenMeasure_univ hX]) x) (Or.inr hK)
    rwa [mul_zero] at this
  obtain ⟨j, hj, h2, hj4⟩ := (hc.and_eventually ((h1.eventually (ge_mem_nhds hε)).and (eventually_ge_atTop 4))).exists
  set r : ℝ := (2 : ℝ) ^ (-(j : ℝ)) with hr
  have hr0 : 0 < r := tpos _
  have hr1 : r ≤ 1 / 16 := by
    have : (4 : ℝ) ≤ j := by exact_mod_cast hj4
    calc r ≤ (2 : ℝ) ^ (-(4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 16 := by rw [show (-4 : ℝ) = ((-4 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  have hz : ∀ i, |x i - centerAt j x i| ≤ 1 / 1024 * r := centerAt_near' j x
  obtain ⟨t, ht, p, hp, hle⟩ := h κ f X hf hX x j hj P a b hP hL
    (by
      obtain ⟨t, ht, e⟩ := hx
      exact ⟨t, ht, fun i => by rw [e]; exact (hz i).trans (by linarith)⟩)
    (hne.imp fun t ht => ⟨ht.1, fun hin => ht.2 fun i => by
      have k1 := abs_lt.1 (hin i); have k2 := abs_le.1 (hz i)
      rw [abs_lt]; constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]⟩) w hw
  refine ⟨r, hr0, hr1, t, ht, p, fun i => ?_, hle.trans h2⟩
  have k1 := abs_le.1 (hp i); have k2 := abs_le.1 (hz i)
  rw [abs_le]; constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]

/-- A short path from the interior of `C_1` to the complement of `C_2` contains a crossing. -/
theorem crossing_lt {X : ExtMetric (Space d)} (hX : IsLocallyRegular X) {u v : Space d} (hu : u ∈ obox 0 1) (hv : v ∉ cbox 0 2) {c : ℝ≥0∞}
    (h : X (u, v) < c) : shellDist X < c := by
  obtain ⟨P, a, b, hP, h0, h1, hlen⟩ := exists_isCurve_len_lt hX.isLength h
  obtain ⟨s, hs, t, ht, hst, hin, hends⟩ := exists_arm (continuousOn_of_isCurve hX hP) (0 : Space d) (r₁ := 1) (r₂ := 2) one_pos one_lt_two
    ⟨a, left_mem_Icc.2 hP.1, h0 ▸ fun i => (hu i).le⟩ ⟨b, right_mem_Icc.2 hP.1, h1 ▸ fun h' => hv fun i => (h' i).le⟩
  have hsub := Bind.isCurve_sub hP hs.1 hst.le ht.2
  refine lt_of_le_of_lt ?_ hlen
  refine le_trans ?_ (Bind.len_mono X P hs.1 ht.2)
  have hl : s ∈ Icc s t := left_mem_Icc.2 hst.le
  have hr : t ∈ Icc s t := right_mem_Icc.2 hst.le
  rcases hends with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact ((iInf₂_le (P s) e1).trans (iInf₂_le (P t) e2)).trans (intDist_le_len_sub hsub hin hl hr)
  · exact ((iInf₂_le (P t) e2).trans (iInf₂_le (P s) e1)).trans (intDist_le_len_sub hsub hin hr hl)

/-- A vector with entries `±5`. -/
theorem supD_sign (hd : 0 < d) (e : Fin d → ℝ) (he : ∀ i, |e i| = 5) : supD (0 : Space d) (WithLp.toLp 2 e) = 5 := by
  apply le_antisymm
  · exact (supD_le_iff (by norm_num)).2 fun i => by simp [he i]
  · by_contra! hlt
    have := (supD_lt_iff (by norm_num)).1 hlt ⟨0, hd⟩
    simp [he] at this

/-- What is needed of the inequality `eq:rightcont` of the text: `D₀` has points `u` in the interior of `C_1` and `v` outside `C_2` with `D₀(u,v) < c`. -/
theorem exists_outer_points (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {q : ℝ} {L : ℕ} {κ : ℕ → PosReal} {f : ℕ → Space d → ℝ} {X : ExtMetric (Space d)}
    (hf : ∀ l, Continuous (f l)) (hX : IsLocallyRegular X)
    (hc : ∀ x ∈ cbox (0 : Space d) 2, ∃ᶠ j : ℕ in atTop, LabelCertified ξ q κ κ f X X L ⊤ (centerAt j x) j) {c : ℝ≥0∞} (h : shellDist X < c) :
    ∃ u v : Space d, u ∈ obox 0 1 ∧ v ∉ cbox 0 2 ∧ X (u, v) < c := by
  have hd0 : 0 < d := by omega
  simp only [shellDist, intSetDist, iInf_lt_iff] at h
  obtain ⟨x, hx, y, hy, h⟩ := h
  obtain ⟨l, P, hl, -, h0, h1, hlt, hlip⟩ := exists_unit_path h
  have hLip := lip_iff.2 hlip
  have hP : X.IsCurve P 0 l := ⟨hl, hLip.continuousOn⟩
  have hlen : X.len P 0 l < c := (len_le_of_lip hLip).trans_lt (by rwa [sub_zero])
  obtain ⟨ε, hε, hεc⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 hlen
  have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.half_pos (ENNReal.coe_pos.2 hε).ne'
  have hm0 : (0 : ℝ) ∈ Icc 0 l := left_mem_Icc.2 hl
  have hml : l ∈ Icc 0 l := right_mem_Icc.2 hl
  -- a coordinate in which `y` has absolute value `2`
  obtain ⟨m, hm⟩ : ∃ m, 2 ≤ |y m| := by
    by_contra! hcon
    exact hy.2 fun i => by simpa using hcon i
  have hx1 : ∀ i, |x i| ≤ 1 := fun i => by simpa using hx.1 i
  have hxy : ¬ |y m - x m| < 1 := fun hlt' => by
    have := abs_sub_abs_le_abs_sub (y m) (x m)
    linarith [hx1 m]
  -- the two directions
  set e : Fin d → ℝ := fun i => if 0 ≤ x i then -5 else 5 with he
  set e' : Fin d → ℝ := fun i => if 0 ≤ y i then 5 else -5 with he'
  have he5 : ∀ i, |e i| = 5 := fun i => by rw [he]; dsimp only; split_ifs <;> norm_num
  have he5' : ∀ i, |e' i| = 5 := fun i => by rw [he']; dsimp only; split_ifs <;> norm_num
  obtain ⟨r, hr0, hr1, s, hs, u, hu, hsu⟩ := near_point hd hξ hf hX (hc x fun i => (hx.1 i).trans one_le_two) hP hlen.ne_top ⟨0, hm0, h0⟩
    ⟨l, hml, h1 ▸ fun hin => hxy (hin m)⟩ (supD_sign hd0 e he5) hε2
  obtain ⟨r', hr0', -, t, ht, v, hv, htv⟩ := near_point hd hξ hf hX (hc y hy.1) hP hlen.ne_top ⟨l, hml, h1⟩
    ⟨0, hm0, h0 ▸ fun hin => hxy (by rw [abs_sub_comm]; exact hin m)⟩ (supD_sign hd0 e' he5') hε2
  refine ⟨u, v, fun i => ?_, fun hin => ?_, ?_⟩
  · have k1 : |u i - x i - r * e i| ≤ 2 * r := hu i
    have k2 := abs_le.1 k1; have k3 := abs_le.1 (hx1 i)
    rw [PiLp.zero_apply, sub_zero, abs_lt]
    rw [he] at k2; dsimp only at k2
    split_ifs at k2 with hpos <;> constructor <;> linarith [k2.1, k2.2, k3.1, k3.2]
  · have k1 : |v m - y m - r' * e' m| ≤ 2 * r' := hv m
    have k2 := abs_le.1 k1
    have k3 : |v m| ≤ 2 := by simpa using hin m
    have k4 := abs_le.1 k3
    rw [he'] at k2; dsimp only at k2
    split_ifs at k2 with hpos
    · rw [abs_of_nonneg hpos] at hm; linarith [k2.1, k4.2]
    · rw [abs_of_neg (not_le.1 hpos)] at hm; linarith [k2.2, k4.1]
  · have k : X (P s, P t) ≤ X.len P 0 l :=
      (NonposCharge.le_intDist X univ _ _).trans (intDist_le_len_sub hP (mapsTo_univ _ _) hs ht)
    calc X (u, v) ≤ X (u, P s) + X (P s, v) := X.triangle _ _ _
      _ ≤ X (u, P s) + (X (P s, P t) + X (P t, v)) := add_le_add le_rfl (X.triangle _ _ _)
      _ ≤ ε / 2 + (X.len P 0 l + ε / 2) := add_le_add ((X.comm _ _).trans_le hsu) (add_le_add k htv)
      _ = X.len P 0 l + (ε / 2 + ε / 2) := by ring
      _ = X.len P 0 l + ε := by rw [ENNReal.add_halves]
      _ < c := hεc

end NonposCharge.Proofs.S10Shl

namespace NonposCharge.Proofs.S10Can

/-- **Part `PartShell`** of Proposition 10.5. -/
theorem part_shell (d : ℕ) (ξ : ℝ) : PartShell d ξ := by
  intro hd hξ q L κ f D D₀ c hD hD₀ hlim hcert hc
  by_contra! hlt
  obtain ⟨u, v, hu, hv, huv⟩ := S10Shl.exists_outer_points hd hξ (fun l => (f l).continuous) hD₀ hcert hlt
  obtain ⟨x, y, hx, hy, h⟩ := hlim.lo u v c huv
  obtain ⟨k, h1, h2, h3⟩ := (h.and ((hx.eventually ((HigherDimLFPP.DGZ.isOpen_obox _ _).mem_nhds hu)).and
    (hy.eventually ((HigherDimLFPP.DGZ.isClosed_cbox _ _).isOpen_compl.mem_nhds hv)))).exists
  exact absurd (hc k) (not_le.2 (S10Shl.crossing_lt (hD k) h2 h3 h1))

end NonposCharge.Proofs.S10Can
