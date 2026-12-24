import ChargeContinuity.P1

/-!
# `StP2`, deterministic part: from estimates without weight to the rough comparison `StP1`

`D`, `E` locally regular, `P` a `D`-path, `T` the closed tube of radius `e^{-ε}` about `P`, `w` a weight with `|log w| ≤ ε` on `T`, `log w` Lipschitz with constant `e^ε` at distances `≤ e^{-ε}`.
* `LvJoin D E z r η B`: one level of the comparison, without weight.
* `mixLvl_of_lvJoin`: near the band the weight varies by a factor `≤ 2`, so the level is mixed for the weight, with `4η`, `4B`.
* `det`: `StP1` in the tube.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology PositiveQMetric NonposCharge LQGMetric.MetricGeometry StrongConfluence
open StrongConfluence.Tkt (Reg IsArc)
open ChargeContinuity.Skel (Sh gau cband oband IsPath IsArm Join wlen wdist MixLvl)
open scoped ENNReal

namespace ChargeContinuity.P2
variable {d : ℕ} {D E : ExtMetric (Space d)} {U V T : Set (Space d)} {w : Space d → ℝ} {P : ℝ → Space d} {u v : ℝ} {x y z : Space d}

/-! ### Weighted lengths and distances -/

theorem le_wlen (hP : IsPath D P u v) {c : ℝ} (h : ∀ t ∈ Icc u v, c ≤ w (P t)) : ENNReal.ofReal c * D.len P u v ≤ wlen D w P u v := by
  rw [wlen, dite_eq_left hP]; exact NonposCharge.Proofs.Bind.le_arcIntegral hP.curve hP.finite h

theorem wlen_le (hP : IsPath D P u v) {c : ℝ} (h : ∀ t ∈ Icc u v, w (P t) ≤ c) : wlen D w P u v ≤ ENNReal.ofReal c * D.len P u v := by
  rw [wlen, dite_eq_left hP]; exact NonposCharge.Proofs.Bind.arcIntegral_le hP.curve hP.finite h

theorem wdist_anti (h : V ⊆ U) (x y : Space d) : wdist D w U x y ≤ wdist D w V x y :=
  iInf₂_mono fun _ _ => iInf₂_mono fun _ _ => iInf_mono' fun h1 => ⟨h1.mono_right h, le_rfl⟩

/-- `w ≤ c` on `F`: the weighted distance is at most `c` times the internal distance -/
theorem wdist_le_mul {F : Set (Space d)} {c : ℝ} (hc : 0 < c) (h : ∀ p ∈ F, w p ≤ c) (x y : Space d) : wdist D w F x y ≤ ENNReal.ofReal c * intDist D F x y := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  rw [mul_comm, ← ENNReal.div_le_iff hc0 ENNReal.ofReal_ne_top]
  refine le_of_forall_gt fun e he => ?_
  obtain ⟨Q, L, hQ, h0, h1, hL⟩ := Tkt.exists_arc_lt he
  have hp := A7.isPath_of_arc hQ
  have h2 : wdist D w F x y ≤ ENNReal.ofReal c * ENNReal.ofReal L := by
    refine (iInf₂_le_of_le Q 0 <| iInf₂_le_of_le L hp <| iInf₂_le_of_le hQ.mapsTo h0 <| iInf_le_of_le h1 le_rfl).trans ?_
    rw [← hQ.len]; exact wlen_le hp fun t ht => h _ (hQ.mapsTo ht)
  refine lt_of_le_of_lt ?_ hL
  rw [ENNReal.div_le_iff hc0 ENNReal.ofReal_ne_top, mul_comm]; exact h2

/-- `c ≤ w` on `F`: the weighted distance is at least `c` times the distance -/
theorem mul_le_wdist {F : Set (Space d)} {c : ℝ} (h : ∀ p ∈ F, c ≤ w p) (x y : Space d) : ENNReal.ofReal c * D (x, y) ≤ wdist D w F x y := by
  refine le_iInf₂ fun Q a => le_iInf₂ fun b hQ => le_iInf₂ fun hm h0 => le_iInf fun h1 => ?_
  refine (mul_le_mul_right ?_ _).trans (le_wlen hQ fun t ht => h _ (hm ht))
  rw [← h0, ← h1]
  exact Tkt.le_intDist.trans (Tkt.intDist_le_len' hQ.curve (mapsTo_univ _ _) le_rfl hQ.curve.1 le_rfl)

/-! ### One level -/

/-- **One level without weight**: a `D`-arm and an `E`-arm of the band `6r, 7r` are `E`-joined in the buffer `5.5r, 8r` at cost `≤ η ℓ_E + B ℓ_D`. -/
def LvJoin (D E : ExtMetric (Space d)) (z : Space d) (r η B : ℝ) : Prop :=
  ∀ (P : ℝ → Space d) (u v : ℝ) (Q : ℝ → Space d) (u' v' : ℝ), IsArm .round D z r 6 7 P u v → IsArm .round E z r 6 7 Q u' v' →
    Join E (oband .round z r (11 / 2) 8) P u v Q u' v' (ENNReal.ofReal η * E.len Q u' v' + ENNReal.ofReal B * D.len P u v)

/-- the weight varies by a factor `≤ 2` around `p`: the level is mixed for the weight -/
theorem mixLvl_of_lvJoin {p : Space d} {r η B : ℝ} (hr : 0 < r) (hη : 0 ≤ η) (hB : 0 ≤ B) (h : LvJoin D E z r η B) (hz : ‖z - p‖ ≤ r) (hT : Metric.closedBall p (9 * r) ⊆ T) (hp : 0 < w p)
    (hw : ∀ q ∈ Metric.closedBall p (9 * r), w p / 2 ≤ w q ∧ w q ≤ 2 * w p) : MixLvl D E w T z r (4 * η) (4 * B) := by
  intro P u v Q u' v' hP hQ
  have hc : ∀ q, q ∈ cband .round z r 6 7 → q ∈ Metric.closedBall p (9 * r) := fun q hq => by
    have h1 : ‖q - z‖ ≤ r * 7 := hq.2
    rw [mem_closedBall_iff_norm]
    calc ‖q - p‖ = ‖(q - z) + (z - p)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖q - z‖ + ‖z - p‖ := norm_add_le _ _
      _ ≤ 9 * r := by linarith
  have ho : oband .round z r (11 / 2) 8 ⊆ Metric.closedBall p (9 * r) := fun q hq => by
    have h1 : ‖q - z‖ < r * 8 := hq.2
    rw [mem_closedBall_iff_norm]
    calc ‖q - p‖ = ‖(q - z) + (z - p)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖q - z‖ + ‖z - p‖ := norm_add_le _ _
      _ ≤ 9 * r := by linarith
  obtain ⟨q, hq, q', hq', h1⟩ := h P u v Q u' v' hP hQ
  refine ⟨q, hq, q', hq', (wdist_anti (ho.trans hT) _ _).trans ((wdist_le_mul (by positivity : 0 < 2 * w p) (fun s hs => (hw s (ho hs)).2) _ _).trans ?_)⟩
  have h2 : ENNReal.ofReal (w p / 2) * D.len P u v ≤ wlen D w P u v := le_wlen hP.toIsPath fun t ht => (hw _ (hc _ (hP.mapsTo ht))).1
  have h3 : ENNReal.ofReal (w p / 2) * E.len Q u' v' ≤ wlen E w Q u' v' := le_wlen hQ.toIsPath fun t ht => (hw _ (hc _ (hQ.mapsTo ht))).1
  have key : ∀ (c : ℝ) (_ : 0 ≤ c) (l m : ℝ≥0∞), ENNReal.ofReal (w p / 2) * l ≤ m → ENNReal.ofReal (2 * w p) * (ENNReal.ofReal c * l) ≤ ENNReal.ofReal (4 * c) * m := fun c hc l m hlm => by
    calc ENNReal.ofReal (2 * w p) * (ENNReal.ofReal c * l) = ENNReal.ofReal (4 * c) * (ENNReal.ofReal (w p / 2) * l) := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring
      _ ≤ _ := by gcongr
  calc ENNReal.ofReal (2 * w p) * intDist E (oband .round z r (11 / 2) 8) (P q) (Q q')
      ≤ ENNReal.ofReal (2 * w p) * (ENNReal.ofReal η * E.len Q u' v' + ENNReal.ofReal B * D.len P u v) := by gcongr
    _ = ENNReal.ofReal (2 * w p) * (ENNReal.ofReal η * E.len Q u' v') + ENNReal.ofReal (2 * w p) * (ENNReal.ofReal B * D.len P u v) := mul_add _ _ _
    _ ≤ _ := add_le_add (key η hη _ _ h3) (key B hB _ _ h2)

/-! ### The comparison in the tube -/

/-- the hypotheses on the weight in the tube `T`: `|log w| ≤ ε`, and `log w` has the Lipschitz constant `e^ε` at distances `≤ e^{-ε}` -/
structure WtOk (w : Space d → ℝ) (T : Set (Space d)) (ε : ℝ) : Prop where
  pos : ∀ x ∈ T, 0 < w x
  log : ∀ x ∈ T, |Real.log (w x)| ≤ ε
  lip : ∀ x ∈ T, ∀ y ∈ T, ‖x - y‖ ≤ Real.exp (-ε) → |Real.log (w x) - Real.log (w y)| ≤ Real.exp ε * ‖x - y‖

theorem WtOk.bounds {ε : ℝ} (h : WtOk w T ε) (hx : x ∈ T) : Real.exp (-ε) ≤ w x ∧ w x ≤ Real.exp ε := by
  have h1 := abs_le.1 (h.log x hx)
  exact ⟨(Real.le_log_iff_exp_le (h.pos x hx)).1 h1.1, (Real.log_le_iff_le_exp (h.pos x hx)).1 h1.2⟩

theorem WtOk.continuousOn {ε : ℝ} (h : WtOk w T ε) : ContinuousOn w T := by
  have h1 : ContinuousOn (fun x => Real.log (w x)) T := by
    refine Metric.continuousOn_iff.2 fun x hx e he => ⟨min (Real.exp (-ε)) (e * Real.exp (-ε)), by positivity, fun y hy hyx => ?_⟩
    rw [dist_eq_norm] at hyx
    have h2 := h.lip y hy x hx (hyx.le.trans (min_le_left _ _))
    rw [Real.dist_eq]
    refine h2.trans_lt ?_
    calc Real.exp ε * ‖y - x‖ < Real.exp ε * (e * Real.exp (-ε)) := mul_lt_mul_of_pos_left (hyx.trans_le (min_le_right _ _)) (Real.exp_pos _)
      _ = e := by rw [mul_left_comm, ← Real.exp_add]; simp
  exact (Real.continuous_exp.comp_continuousOn h1).congr fun x hx => (Real.exp_log (h.pos x hx)).symm

/-- the weight varies by a factor `≤ 2` in small balls in the tube -/
theorem WtOk.osc {ε s : ℝ} (h : WtOk w T ε) (hs : s ≤ Real.exp (-ε) / 2) (hx : x ∈ T) (hy : y ∈ T) (hxy : ‖x - y‖ ≤ s) : w y / 2 ≤ w x ∧ w x ≤ 2 * w y := by
  have he := Real.exp_pos (-ε)
  have h1 := h.lip x hx y hy (by linarith)
  have h2 : Real.exp ε * ‖x - y‖ ≤ 1 / 2 := by
    calc Real.exp ε * ‖x - y‖ ≤ Real.exp ε * (Real.exp (-ε) / 2) := by gcongr; exact hxy.trans hs
      _ = 1 / 2 := by rw [← mul_div_assoc, ← Real.exp_add]; simp
  have h3 := abs_le.1 (h1.trans h2)
  have hl : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hwx := h.pos x hx
  have hwy := h.pos y hy
  constructor
  · rw [← Real.log_le_log_iff (by positivity) hwx, Real.log_div hwy.ne' (by norm_num)]; linarith
  · rw [← Real.log_le_log_iff hwx (by positivity), Real.log_mul (by norm_num) hwy.ne']; linarith

theorem ball_subset_tube {τ : ℝ} {t : ℝ} (ht : t ∈ Icc u v) : Metric.closedBall (P t) τ ⊆ Metric.cthickening τ (P '' Icc u v) := Metric.closedBall_subset_cthickening (mem_image_of_mem P ht) τ

/-- **`StP1` in the tube**, for one realization. The hypotheses speak of `D`, `E` without weight. -/
theorem det {A C₇ η B ε ζ : ℝ} {n : ℕ} {z : ℕ → Space d → Space d} (hA : 2 ≤ A) (hC₇ : 1 ≤ C₇) (hη : 0 ≤ η) (hηB : η ≤ B) (hηθ : 4 * η ≤ P1.th C₇)
    (hn : 4 ≤ n) (hn' : 4 * B / P1.th C₇ + 1 ≤ Real.exp n) (hD : Reg D) (hE : Reg E) (hP : IsPath D P u v) (hεn : ε ≤ n) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hw : WtOk w (Metric.cthickening (Real.exp (-ε)) (P '' Icc u v)) ε) (hL : wlen D w P u v ≤ ENNReal.ofReal (Real.exp ε))
    (hz : ∀ i, ∀ q ∈ Icc u v, ‖z i (P q) - P q‖ ≤ A⁻¹ ^ i / 1000) (hr : 9 * A⁻¹ ^ (n / 2) ≤ Real.exp (-ε) / 2)
    (h1 : ∀ q ∈ Icc u v, ∃ s ⊆ Finset.Icc n (2 * n), 3 / 4 * (n : ℝ) ≤ s.card ∧ ∀ i ∈ s, LvJoin D E (z i (P q)) (A⁻¹ ^ i) η B)
    (h2 : ∃ i ∈ Finset.Icc (n / 2) (3 * n / 4), LvJoin E E (z i (P v)) (A⁻¹ ^ i) η B)
    (h3 : ∀ q ∈ Icc u v, ∀ y ∈ Metric.cthickening (Real.exp (-ε)) (P '' Icc u v), A⁻¹ ^ (2 * n) ≤ ‖y - P q‖ → ENNReal.ofReal (Real.exp (ε - C₇ * n)) ≤ D (P q, y) ∧ ENNReal.ofReal (Real.exp (ε - C₇ * n)) ≤ E (P q, y))
    (h4 : ∀ q ∈ ({u, v} : Set ℝ), ∃ y, 10 * A⁻¹ ^ (n / 2) ≤ ‖y - P q‖ ∧ intDist E (Metric.closedBall (P q) (Real.exp (-ε))) (P q) y ≤ ENNReal.ofReal (Real.exp (-ε) * (ζ / 3)))
    (h5 : ‖P u - P v‖ ≤ 10 * A⁻¹ ^ (n / 2) → intDist E (Metric.closedBall (P u) (Real.exp (-ε))) (P u) (P v) ≤ ENNReal.ofReal (Real.exp (-ε) * (ζ / 3))) :
    wdist E w (Metric.cthickening (Real.exp (-ε)) (P '' Icc u v)) (P u) (P v) ≤ ENNReal.ofReal ((1 + 4 * B) * (4 * B / P1.th C₇ + 2)) * (wlen D w P u v + ENNReal.ofReal ζ) := by
  classical
  set T := Metric.cthickening (Real.exp (-ε)) (P '' Icc u v) with hT
  have huv : u ≤ v := hP.curve.1
  have hB : 0 ≤ B := hη.trans hηB
  have he := Real.exp_pos (-ε)
  have hA0 : 0 < A := by linarith
  have hTc : IsCompact T := (isCompact_Icc.image_of_continuousOn (NonposCharge.Proofs.isCurve_continuousOn hD hP.curve)).cthickening
  have hPT : MapsTo P (Icc u v) T := fun q hq => ball_subset_tube hq (Metric.mem_closedBall_self he.le)
  have hLt : wlen D w P u v ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hL
  have hlev : ∀ {M : ExtMetric (Space d)} {q : ℝ} {i : ℕ}, q ∈ Icc u v → n / 2 ≤ i → LvJoin M E (z i (P q)) (A⁻¹ ^ i) η B → MixLvl M E w T (z i (P q)) (A⁻¹ ^ i) (4 * η) (4 * B) := fun {M q i} hq hi h => by
    have hri : 0 < A⁻¹ ^ i := P1.rad_pos hA i
    have h6 : 9 * A⁻¹ ^ i ≤ Real.exp (-ε) / 2 := (mul_le_mul_of_nonneg_left (P1.rad_le hA hi) (by norm_num)).trans hr
    have h7 : Metric.closedBall (P q) (9 * A⁻¹ ^ i) ⊆ T := (Metric.closedBall_subset_closedBall (by linarith)).trans (ball_subset_tube hq)
    refine mixLvl_of_lvJoin hri hη hB h ((hz i q hq).trans (by linarith)) h7 (hw.pos _ (hPT hq)) fun y hy => ?_
    exact hw.osc h6 (h7 hy) (hPT hq) (mem_closedBall_iff_norm.1 hy)
  have hcost : ∀ {q : ℝ} {y : Space d} {c : ℝ}, q ∈ Icc u v → intDist E (Metric.closedBall (P q) (Real.exp (-ε))) (P q) y ≤ ENNReal.ofReal (Real.exp (-ε) * c) → wdist E w T (P q) y ≤ ENNReal.ofReal c := fun {q y c} hq h => by
    refine (wdist_anti (ball_subset_tube hq) _ _).trans ((wdist_le_mul (Real.exp_pos ε) (fun s hs => (hw.bounds (ball_subset_tube hq hs)).2) _ _).trans ?_)
    refine (mul_le_mul_right h _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]; simp
  have hlow : ∀ {M : ExtMetric (Space d)} {x y : Space d}, ENNReal.ofReal (Real.exp (ε - C₇ * n)) ≤ M (x, y) → ENNReal.ofReal (Real.exp (-(C₇ * n))) ≤ wdist M w T x y := fun {M x y} h => by
    refine le_trans ?_ (mul_le_wdist (fun s hs => (hw.bounds hs).1) x y)
    refine le_trans (le_of_eq ?_) (mul_le_mul_right h _)
    rw [← ENNReal.ofReal_mul he.le, ← Real.exp_add]; congr 2; ring
  have hL1 : (wlen D w P u v).toReal ≤ Real.exp (C₇ * n) := by
    refine (ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hL).trans (Real.exp_le_exp.2 ?_)
    have h6 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have key := P1.rough_comparison (z := z) hA (zero_le_one.trans hC₇) (by positivity : 0 ≤ 4 * B) (by positivity : 0 ≤ 4 * B) (by positivity : 0 ≤ 4 * η) hηθ hn hn' hD hE hTc hw.continuousOn hw.pos hP hPT hζ hζ1
    ENNReal.toReal_nonneg hL1 (ENNReal.ofReal_toReal hLt).ge hz (fun q hq => ?_) ?_ (fun q hq y hy hyq => ?_) (fun q hq => ?_) fun h => ?_
  · refine key.trans_eq ?_
    have h6 : 0 ≤ 4 * B / P1.th C₇ := div_nonneg (by positivity) (P1.th_pos _).le
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add ENNReal.toReal_nonneg hζ.le, ENNReal.ofReal_toReal hLt]
  · obtain ⟨s, hs, hc, h⟩ := h1 q hq
    refine hc.trans (Nat.cast_le.2 (Finset.card_le_card fun i hi => Finset.mem_filter.2 ⟨hs hi, hlev hq ?_ (h i hi)⟩))
    have := (Finset.mem_Icc.1 (hs hi)).1; omega
  · obtain ⟨i, hi, h⟩ := h2
    exact ⟨i, hi, (hlev (right_mem_Icc.2 huv) (Finset.mem_Icc.1 hi).1 h).mono (by linarith) le_rfl⟩
  · exact ⟨hlow (h3 q hq y hy hyq).1, hlow (h3 q hq y hy hyq).2⟩
  · have hq' : q ∈ Icc u v := by
      rcases hq with h | h
      · rw [h]; exact left_mem_Icc.2 huv
      · rw [mem_singleton_iff.1 h]; exact right_mem_Icc.2 huv
    obtain ⟨y, hy, h⟩ := h4 q hq
    exact ⟨y, hy, hcost hq' h⟩
  · exact (hcost (left_mem_Icc.2 huv) (h5 h)).trans (ENNReal.ofReal_le_ofReal (by linarith))

end ChargeContinuity.P2
