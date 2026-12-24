import AlmostSureLFPP.PrtDet

/-!
# Step C10a, second part: recovery

`T_k` are metrics (path metrics of the cutoffs), `rad k = 2^{-k}`.
* `Shells T k R C`: around every point of the mesh `(2^{-k}/100)ℤ^d` in `Q_R` there are at least `k/16` even levels `j ∈ [k/2, k]` with contact for `T` in `A_{2^{-j}}`.
* `Reach T x y c`: for `k` large, points within `2^{-k}/1000` of `x`, `y` have `T_k`-distance `< c`.
* `Reach.trans`: two such statements with a common point `z ≠ x, y` can be added: the two curves cross `≥ k/16 → ∞` shells around `z`. (Without shells of `T_k` this step fails: the two curves are close to each other, but need not meet.)
* `reach_piece`: the ends of a `D`-curve of small length are joined by a `D`-geodesic which stays in the cube, so `GeoPart` applies.
* `recover`: a nearly shortest `D`-curve is cut into finitely many short pieces.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open NonposCharge.Proofs.Bind (isCurve_sub len_mono cbox_trans cbox_le cbox_symm)
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Prt
variable {d : ℕ}

/-! ### The shells -/

def Shells (T : ExtMetric (Space d)) (k : ℕ) (R C : ℝ) : Prop :=
  ∀ z ∈ mesh d k ∩ cbox 0 R, ∃ S : Finset ℕ, (k : ℝ) / 16 ≤ S.card ∧ ∀ j ∈ S, k ≤ 2 * j ∧ j ≤ k ∧ Even j ∧ Contact T z (rad j) C

theorem rad_pos (j : ℕ) : (0 : ℝ) < rad j := (rad j).2

theorem rad_anti {i j : ℕ} (h : i ≤ j) : (rad j : ℝ) ≤ rad i :=
  Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (Nat.cast_le.2 h))

theorem rad_disjoint {i j : ℕ} (hi : Even i) (hj : Even j) (hij : i ≠ j) (z : Space d) : Disjoint (buf z (rad i)) (buf z (rad j)) := by
  have key : ∀ {i j : ℕ}, Even i → Even j → i < j → 3 * (rad j : ℝ) ≤ rad i := fun {i j} hi hj h => by
    have h1 : i + 2 ≤ j := by obtain ⟨a, rfl⟩ := hi; obtain ⟨b, rfl⟩ := hj; omega
    have h2 := rad_anti h1
    have h3 : (rad (i + 2) : ℝ) = rad i / 4 := by rw [rad_eq, rad_eq, pow_add]; ring
    linarith [rad_pos i]
  rcases hij.lt_or_gt with h | h
  · exact (disjoint_buf z (key hi hj h)).symm
  · exact disjoint_buf z (key hj hi h)

theorem tendsto_rad : Tendsto (fun k => (rad k : ℝ)) atTop (𝓝 0) := by
  simp only [rad_eq, one_mul]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- the levels `j ≥ k/2` have small radii -/
theorem eventually_rad {r : ℝ} (hr : 0 < r) : ∀ᶠ k : ℕ in atTop, ∀ j, k ≤ 2 * j → (rad j : ℝ) ≤ r := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_rad.eventually (Iio_mem_nhds hr))
  filter_upwards [eventually_ge_atTop (2 * N)] with k hk j hj
  exact (hN j (by omega)).le

theorem exists_mesh (k : ℕ) {R : ℝ} {x : Space d} (hx : x ∈ cbox 0 R) : ∃ z ∈ mesh d k ∩ cbox 0 (R + 1), x ∈ cbox z (rad k / 200) := by
  have h0 := rad_pos k
  have h1 : (rad k : ℝ) ≤ 1 := by simpa [rad_eq] using rad_anti (Nat.zero_le k)
  set s : ℝ := rad k / 100 with hs
  have hs0 : 0 < s := by positivity
  have hd : ∀ i, |x i - round (x i / s) * s| ≤ rad k / 200 := fun i => by
    have h2 := abs_sub_round (x i / s)
    have h3 : x i - round (x i / s) * s = (x i / s - round (x i / s)) * s := by field_simp
    rw [h3, abs_mul, abs_of_pos hs0]
    calc _ ≤ 1 / 2 * s := by gcongr
      _ = _ := by rw [hs]; ring
  refine ⟨WithLp.toLp 2 fun i => round (x i / s) * s, ⟨⟨fun i => round (x i / s), fun i => rfl⟩, fun i => ?_⟩, hd⟩
  have h4 := hx i
  have h5 := hd i
  simp only [PiLp.zero_apply, sub_zero] at h4 ⊢
  have h6 := abs_sub_abs_le_abs_sub (round (x i / s) * s : ℝ) (x i)
  rw [abs_sub_comm] at h6
  linarith

/-! ### Joining two curves at a point -/

theorem join_near (hJ : StJ1 d) {T : ExtMetric (Space d)} (hl : T.IsLength) (hT : EucCont T) {w : Space d} {S : Finset ℕ} (hS : S.Nonempty) {C : ℝ} (hC : 0 ≤ C) (he : ∀ j ∈ S, Even j ∧ Contact T w (rad j) C)
    {p q q' y : Space d} {c₁ c₂ : ℝ≥0∞} (h₁ : T (p, q) < c₁) (h₂ : T (q', y) < c₂) (hq : ∀ j ∈ S, q ∈ cbox w (rad j)) (hq' : ∀ j ∈ S, q' ∈ cbox w (rad j)) (hp : ∀ j ∈ S, p ∉ obox w (2 * rad j)) (hy : ∀ j ∈ S, y ∉ obox w (2 * rad j)) :
    T (p, y) ≤ ENNReal.ofReal (1 + C / S.card) * (c₁ + c₂) := by
  obtain ⟨A, a, b, hA, rfl, rfl, hAl⟩ := NonposCharge.Proofs.exists_isCurve_len_lt hl h₁
  rw [T.comm] at h₂
  obtain ⟨B, a', b', hB, rfl, rfl, hBl⟩ := NonposCharge.Proofs.exists_isCurve_len_lt hl h₂
  refine (join_at hJ hS hC (fun j _ => rad_pos j) (fun i hi j hj hij => rad_disjoint (he i hi).1 (he j hj).1 hij w) (fun j hj => (he j hj).2)
    (fun j hj => hasArm hT w hA hAl.ne_top (rad_pos j) ⟨b, right_mem_Icc.2 hA.1, hq j hj⟩ ⟨a, left_mem_Icc.2 hA.1, hp j hj⟩)
    (fun j hj => hasArm hT w hB hBl.ne_top (rad_pos j) ⟨b', right_mem_Icc.2 hB.1, hq' j hj⟩ ⟨a', left_mem_Icc.2 hB.1, hy j hj⟩)).trans ?_
  gcongr

/-- for `k` large there are points close to `x` and `y` with `T_k`-distance `< c` -/
def Reach (T : ℕ → ExtMetric (Space d)) (x y : Space d) (c : ℝ) : Prop :=
  ∀ᶠ k in atTop, ∃ p ∈ cbox x (rad k / 1000), ∃ q ∈ cbox y (rad k / 1000), T k (p, q) < ENNReal.ofReal c

theorem Reach.mono {T : ℕ → ExtMetric (Space d)} {x y : Space d} {c c' : ℝ} (h : Reach T x y c) (hc : c ≤ c') : Reach T x y c' :=
  Filter.Eventually.mono h fun _ ⟨p, hp, q, hq, hl⟩ => ⟨p, hp, q, hq, hl.trans_le (ENNReal.ofReal_le_ofReal hc)⟩

/-- `x` is outside of a small cube around `z ≠ x` -/
theorem exists_coord {x z : Space d} (h : x ≠ z) : ∃ i, 0 < |x i - z i| := by
  by_contra! hno
  exact h (by ext i; exact sub_eq_zero.1 (abs_nonpos_iff.1 (hno i)))

theorem far {x z w p : Space d} {i : Fin d} {k j : ℕ} (hjk : j ≤ k) (hj : (rad j : ℝ) ≤ |x i - z i| / 4) (hw : z ∈ cbox w (rad k / 200)) (hp : p ∈ cbox x (rad k / 1000)) : p ∉ obox w (2 * rad j) := fun h => by
  have h1 := h i
  have h2 := hw i
  have h3 := hp i
  have h4 := rad_anti hjk
  have h5 := rad_pos k
  have h6 : |x i - z i| ≤ |p i - x i| + |p i - w i| + |z i - w i| := by
    have e : x i - z i = -(p i - x i) + (p i - w i) + -(z i - w i) := by ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg, abs_neg]
  linarith

theorem Reach.trans (hJ : StJ1 d) {T : ℕ → ExtMetric (Space d)} (hl : ∀ k, (T k).IsLength) (hT : ∀ k, EucCont (T k)) {C : ℝ} (hC : 0 ≤ C) (hS : ∀ R : ℕ, ∀ᶠ k in atTop, Shells (T k) k R C)
    {x z y : Space d} (hx : x ≠ z) (hy : y ≠ z) {c₁ c₂ c : ℝ} (h₁ : Reach T x z c₁) (h₂ : Reach T z y c₂) (h01 : 0 ≤ c₁) (h02 : 0 ≤ c₂) (hc : c₁ + c₂ < c) : Reach T x y c := by
  obtain ⟨i, hi⟩ := exists_coord hx
  obtain ⟨i', hi'⟩ := exists_coord hy
  obtain ⟨R, hR⟩ := exists_nat_ge (‖z‖ + 1)
  have hlim : Tendsto (fun k : ℕ => (1 + 16 * C / k) * (c₁ + c₂)) atTop (𝓝 ((1 + 0) * (c₁ + c₂))) := (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)).mul_const _
  filter_upwards [h₁, h₂, hS R, eventually_rad (by linarith : 0 < |x i - z i| / 4), eventually_rad (by linarith : 0 < |y i' - z i'| / 4), hlim.eventually (Iio_mem_nhds (by linarith : (1 + 0) * (c₁ + c₂) < c)), eventually_ge_atTop 1]
    with k ⟨p, hp, q, hq, hpq⟩ ⟨q', hq', r, hr, hqr⟩ hSh hr1 hr2 hk hk1
  obtain ⟨w, ⟨hw1, hw2⟩, hzw⟩ := exists_mesh k (Acv.mem_cbox_norm z)
  obtain ⟨S, hcard, hSj⟩ := hSh w ⟨hw1, cbox_le hw2 hR⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hS0 : (0 : ℝ) < S.card := by linarith
  have h5 := rad_pos k
  have hin : ∀ {q : Space d}, q ∈ cbox z (rad k / 1000) → ∀ j ∈ S, q ∈ cbox w (rad j) := fun hq j hj => cbox_le (cbox_trans hq hzw) (by linarith [rad_anti (hSj j hj).2.1])
  have h6 := join_near hJ (hl k) (hT k) (Finset.card_pos.1 (by exact_mod_cast hS0)) hC (fun j hj => (hSj j hj).2.2) hpq hqr (hin hq) (hin hq')
    (fun j hj => far (hSj j hj).2.1 (hr1 j (hSj j hj).1) hzw hp) (fun j hj => far (hSj j hj).2.1 (hr2 j (hSj j hj).1) hzw hr)
  refine ⟨p, hp, r, hr, h6.trans_lt ?_⟩
  rw [← ENNReal.ofReal_add h01 h02, ← ENNReal.ofReal_mul (by positivity)]
  refine (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (lt_of_le_of_lt ?_ hk)
  have h7 : C / S.card ≤ 16 * C / k := by
    rw [div_le_div_iff₀ hS0 hk0]
    nlinarith
  gcongr

/-! ### Short pieces -/

theorem dist_coord {x y : Space d} (i : Fin d) : |x i - y i| ≤ dist x y := by
  rw [dist_eq_norm]; exact PiLp.norm_apply_le (x - y) i

/-- curves of small length which start in `Q_R` stay in `Q_{R+1}` -/
theorem exists_kappa (D : LSCMetric (Space d)) (R : ℝ) : ∃ κ : ℝ, 0 < κ ∧ ∀ u ∈ cbox 0 R, ∀ v ∈ cbox (0 : Space d) (R + 2), D (u, v) < ENNReal.ofReal κ → v ∈ cbox 0 (R + 1) := by
  obtain ⟨κ, hκ, h⟩ := D.compact_pair_separation (isCompact_cbox (0 : Space d) (R + 2)) one_pos
  refine ⟨κ, hκ, fun u hu v hv huv i => ?_⟩
  have h1 : dist u v < 1 := not_le.1 fun h1 => absurd huv (not_lt.2 (h u (cbox_le hu (by linarith)) v hv h1))
  have h2 := dist_coord (x := v) (y := u) i
  rw [dist_comm] at h2
  have h3 := hu i
  simp only [PiLp.zero_apply, sub_zero] at h3 ⊢
  linarith [abs_sub_abs_le_abs_sub (v i) (u i)]

theorem reach_piece {D : LSCMetric (Space d)} (hD : IsLocallyRegular D.toExtMetric) {T : ℕ → ExtMetric (Space d)}
    (H : ∀ (R : ℕ) (M u : ℝ), 1 ≤ R → 0 < u → ∀ᶠ k in atTop, GeoPart D.toExtMetric (T k) R M (1 + u) (rad k / 1000)) {R : ℕ} {κ : ℝ}
    (hκ : ∀ u ∈ cbox 0 (R : ℝ), ∀ v ∈ cbox (0 : Space d) (R + 2), D (u, v) < ENNReal.ofReal κ → v ∈ cbox 0 (R + 1)) {P : ℝ → Space d} {a b l c : ℝ} (hP : FinCurve D.toExtMetric (cbox 0 R) P a b)
    (h0 : 0 ≤ l) (hl : D.toExtMetric.len P a b ≤ ENNReal.ofReal l) (hlκ : l < κ) (hc : l < c) : Reach T (P a) (P b) c := by
  obtain ⟨G, s, t, h1, h2, h3, h4⟩ := exists_geod hD (isCompact_cbox 0 ((R : ℝ) + 2)) (P := P) (a := a) (b := b) ⟨hP.1, hP.2, fun u hu => cbox_le (hP.3 hu) (by linarith)⟩
  have h5 := h4.trans hl
  have hin : MapsTo G (Icc s t) (cbox 0 ((R + 1 : ℕ) : ℝ)) := fun u hu => by
    push_cast
    refine hκ (G s) (h2 ▸ hP.3 (left_mem_Icc.2 hP.1.1)) _ (h1.mapsTo hu) ?_
    exact ((Acv.dist_le_len_sub (D := D.toExtMetric) hu).trans h5).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (h0.trans_lt hlκ)).2 hlκ)
  have h1' : IsGeod D.toExtMetric (cbox 0 (((R + 1 : ℕ) : ℝ) + 1)) G s t := by
    have e : ((R + 1 : ℕ) : ℝ) + 1 = R + 2 := by push_cast; ring
    rw [e]; exact h1
  obtain ⟨u, hu, huc⟩ : ∃ u : ℝ, 0 < u ∧ (1 + u) * l < c := by
    refine ⟨(c - l) / (2 * (l + 1)), div_pos (by linarith) (by linarith), ?_⟩
    have h6 : (c - l) / (2 * (l + 1)) * l ≤ (c - l) / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) two_pos]
      nlinarith
    linarith
  filter_upwards [H (R + 1) l u (by omega) hu] with k hk
  obtain ⟨Q, s', t', q1, q2, q3, -, q5⟩ := hk G s t h1' hin h5
  refine ⟨Q s', h2 ▸ q2, Q t', h3 ▸ q3, (((T k).le_len Q q1.1).trans q5).trans_lt ?_⟩
  refine (mul_le_mul_right h5 _).trans_lt ?_
  rw [← ENNReal.ofReal_mul (by linarith)]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 huc

/-! ### Recovery -/

theorem reach_curve (hJ : StJ1 d) {D : LSCMetric (Space d)} (hD : IsLocallyRegular D.toExtMetric) (hDc : EucCont D.toExtMetric) {T : ℕ → ExtMetric (Space d)} (hl : ∀ k, (T k).IsLength) (hT : ∀ k, EucCont (T k))
    {C : ℝ} (hC : 0 ≤ C) (hS : ∀ R : ℕ, ∀ᶠ k in atTop, Shells (T k) k R C) (H : ∀ (R : ℕ) (M u : ℝ), 1 ≤ R → 0 < u → ∀ᶠ k in atTop, GeoPart D.toExtMetric (T k) R M (1 + u) (rad k / 1000))
    {P : ℝ → Space d} {a b c : ℝ} (hP : D.toExtMetric.IsCurve P a b) (hlen : D.toExtMetric.len P a b < ENNReal.ofReal c) (hab : P a ≠ P b) : Reach T (P a) (P b) c := by
  obtain ⟨Q, hQ, hQ0, hQ1, -, hQl⟩ := Loc.exists_unit_param D.toExtMetric hP hlen.ne_top
  rw [← hQ0, ← hQ1] at hab ⊢
  set L := (D.toExtMetric.len P a b).toReal with hLdef
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hL : D.toExtMetric.len P a b = ENNReal.ofReal L := (ENNReal.ofReal_toReal hlen.ne_top).symm
  have hLc : L < c := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hL0).1 (hL ▸ hlen)
  have hQl' : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → D.toExtMetric.len Q s t = ENNReal.ofReal ((t - s) * L) := fun s t h1 h2 h3 => by rw [hQl s t h1 h2 h3, hL, ENNReal.ofReal_mul (by linarith)]
  have hfin : D.toExtMetric.len Q 0 1 ≠ ∞ := by rw [hQl' 0 1 le_rfl zero_le_one le_rfl]; exact ENNReal.ofReal_ne_top
  obtain ⟨R, hR⟩ : ∃ R : ℕ, MapsTo Q (Icc 0 1) (cbox 0 R) := by
    obtain ⟨r, hr⟩ := (isCompact_Icc.image_of_continuousOn (hDc Q 0 1 hQ hfin)).isBounded.exists_norm_le
    obtain ⟨R, hR⟩ := exists_nat_ge r
    exact ⟨R, fun t ht => cbox_le (Acv.mem_cbox_norm _) ((hr _ (mem_image_of_mem _ ht)).trans hR)⟩
  obtain ⟨κ, hκ, hκR⟩ := exists_kappa D R
  obtain ⟨K, hK⟩ := exists_nat_gt (L / κ)
  have hK0 : (0 : ℝ) < K := (div_nonneg hL0 hκ.le).trans_lt hK
  have hLK : L / K < κ := by rw [div_lt_iff₀ hK0]; have := (div_lt_iff₀ hκ).1 hK; linarith
  have hLK0 : 0 ≤ L / K := by positivity
  have claim : ∀ i : ℕ, i ≤ K → Q ((i : ℝ) / K) = Q 0 ∨ ∀ c : ℝ, i * (L / K) < c → Reach T (Q 0) (Q ((i : ℝ) / K)) c := by
    intro i
    induction i with
    | zero => exact fun _ => .inl (by simp)
    | succ i ih =>
      intro hi
      by_cases h1 : Q (((i + 1 : ℕ) : ℝ) / K) = Q 0
      · exact .inl h1
      refine .inr fun c hc => ?_
      push_cast at hc
      have hi' : ((i + 1 : ℕ) : ℝ) ≤ K := Nat.cast_le.2 hi
      have ht0 : (0 : ℝ) ≤ i / K := by positivity
      have ht1 : (i : ℝ) / K ≤ ((i + 1 : ℕ) : ℝ) / K := by gcongr; omega
      have ht2 : ((i + 1 : ℕ) : ℝ) / K ≤ 1 := (div_le_one hK0).2 hi'
      have hi0 : (0 : ℝ) ≤ i * (L / K) := by positivity
      have hpl : D.toExtMetric.len Q ((i : ℝ) / K) (((i + 1 : ℕ) : ℝ) / K) = ENNReal.ofReal (L / K) := by
        rw [hQl' _ _ ht0 ht1 ht2]; congr 1; push_cast; field_simp; ring
      have hpc : FinCurve D.toExtMetric (cbox 0 R) Q ((i : ℝ) / K) (((i + 1 : ℕ) : ℝ) / K) := ⟨isCurve_sub hQ ht0 ht1 ht2, by rw [hpl]; exact ENNReal.ofReal_ne_top, hR.mono_left (Icc_subset_Icc ht0 ht2)⟩
      have hpiece : ∀ c' : ℝ, L / K < c' → Reach T (Q ((i : ℝ) / K)) (Q (((i + 1 : ℕ) : ℝ) / K)) c' := fun c' hc' => reach_piece hD H hκR hpc hLK0 hpl.le hLK hc'
      by_cases h2 : Q ((i : ℝ) / K) = Q 0
      · rw [← h2]; exact hpiece c (by linarith)
      have ih' := (ih (by omega)).resolve_left h2
      by_cases h3 : Q (((i + 1 : ℕ) : ℝ) / K) = Q ((i : ℝ) / K)
      · rw [h3]; exact ih' c (by linarith)
      set e := (c - (i + 1) * (L / K)) / 4 with he
      have he0 : 0 < e := by rw [he]; linarith
      exact Reach.trans hJ hl hT hC hS (Ne.symm h2) h3 (ih' (i * (L / K) + e) (by linarith)) (hpiece (L / K + e) (by linarith)) (by linarith) (by linarith) (by linarith)
  have h1 := claim K le_rfl
  rw [div_self hK0.ne'] at h1
  refine (h1.resolve_left (Ne.symm hab)) c ?_
  rwa [mul_div_cancel₀ _ hK0.ne']

/-- **recovery**: `D`-geodesics have `T_k`-partners with factor `1+u` for every `u > 0`, and shells with contact for `T_k` -/
theorem recover (hJ : StJ1 d) {D : LSCMetric (Space d)} (hD : IsLocallyRegular D.toExtMetric) (hDc : EucCont D.toExtMetric) {T : ℕ → ExtMetric (Space d)} (hl : ∀ k, (T k).IsLength) (hT : ∀ k, EucCont (T k))
    {C : ℝ} (hC : 0 ≤ C) (hS : ∀ R : ℕ, ∀ᶠ k in atTop, Shells (T k) k R C) (H : ∀ (R : ℕ) (M u : ℝ), 1 ≤ R → 0 < u → ∀ᶠ k in atTop, GeoPart D.toExtMetric (T k) R M (1 + u) (rad k / 1000))
    (x : Space d × Space d) (c : ℝ≥0∞) (ε : ℝ) (hc : D x < c) (hε : 0 < ε) : ∀ᶠ k in atTop, ∃ z, dist z x < ε ∧ T k z < c := by
  obtain ⟨x, y⟩ := x
  by_cases hxy : x = y
  · subst hxy
    refine Eventually.of_forall fun k => ⟨(x, x), by simpa using hε, ?_⟩
    rw [(T k).self]
    exact bot_le.trans_lt hc
  obtain ⟨m, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
  rw [← ENNReal.ofReal_coe_nnreal] at h1
  obtain ⟨P, a, b, hP, rfl, rfl, hlen⟩ := NonposCharge.Proofs.exists_isCurve_len_lt hD.isLength (x := x) (y := y) h1
  obtain ⟨r, hr, hrx⟩ := Lcz.exists_cbox_sub_ball (P a) hε
  obtain ⟨r', hr', hry⟩ := Lcz.exists_cbox_sub_ball (P b) hε
  filter_upwards [reach_curve hJ hD hDc hl hT hC hS H hP hlen hxy, tendsto_rad.eventually (Iio_mem_nhds hr), tendsto_rad.eventually (Iio_mem_nhds hr')] with k ⟨p, hp, q, hq, hpq⟩ h3 h4
  have h5 := rad_pos k
  have h3 : (rad k : ℝ) < r := h3
  have h4 : (rad k : ℝ) < r' := h4
  refine ⟨(p, q), max_lt (hrx (cbox_le hp (by linarith))) (hry (cbox_le hq (by linarith))), hpq.trans ?_⟩
  rwa [ENNReal.ofReal_coe_nnreal]

end AlmostSureLFPP.Prt
