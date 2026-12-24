import ThickPoints.SkelRT5
import ThickPoints.LhMain
import ThickPoints.StatementBCheckNoise

/-!
# Corollary 9.1 for one outcome

`H_j` continuous functions, `B_j(β) = insertedHeight β x y U j (H j)`, `t_j = bandTime j`.

* `insertion_le`: `C_j(z,x) + C_j(z,y) ≤ t_j + C` for all `z`, `x ≠ y`.
* `insertedHeight_le_end`: `B_j(β) ≤ H_j(v) + β t_j + |β| C` at both endpoints `v`, for every real `β`.
* `liminf_eq`: (9.1), from the upper bound by the annulus (`Upper`) and one curve with the lower bound.
* `tendsto_fixed`: (9.2), if both endpoints have slope zero.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open scoped unitInterval

namespace ThickPoints.Ot

variable {d : ℕ}

/-- The upper bound by an annulus between the endpoints: the conclusion of D18a, for one outcome. -/
def Upper (H : ℕ → Space d → ℝ) (a : ℝ) : Prop :=
  ∀ (U : Set (Space d)) (x y : Space d), x ≠ y → ∀ β : ℝ, 0 ≤ β → ∀ η > 0, ∀ᶠ j : ℕ in atTop, ∀ γ ∈ pathsBetween {x} {y} U,
    height (fun z => H j z + β * insertion j x y z) γ ≤ (a + η) * bandTime j

/-- The right side of (9.1). -/
def rhs (H : ℕ → Space d → ℝ) (a : ℝ) (x y : Space d) (β : ℝ) : EReal := min (a : EReal) (min (bandSlope H x + β) (bandSlope H y + β))

theorem insertion_le {x y : Space d} (hxy : x ≠ y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, 0 ≤ bandCov (ballKernel d) 0 j x y ∧ bandCov (ballKernel d) 0 j x y ≤ C ∧ ∀ z, insertion j x y z ≤ bandTime j + C := by
  have hK : IsBandKernel (ballKernel d) := by
    have : NeZero d := ⟨by rintro rfl; exact hxy (Subsingleton.elim _ _)⟩
    exact ST.isBandKernel_ballKernel
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  set δ := ‖x - y‖ / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have far : ∀ (j : ℕ) (z v : Space d), δ ≤ ‖z - v‖ → bandCov (ballKernel d) 0 j z v ≤ max 0 (Real.log (1 / δ)) + Real.log 2 := by
    intro j z v h
    have hzv : z ≠ v := by rintro rfl; rw [sub_self, norm_zero] at h; linarith
    refine (Lh.bandCov_le_log hK j hzv).trans (add_le_add (max_le_max le_rfl ?_) le_rfl)
    exact Real.log_le_log (by have := hδ0.trans_le h; positivity) (one_div_le_one_div_of_le hδ0 h)
  refine ⟨max 0 (Real.log (1 / δ)) + Real.log 2, add_nonneg (le_max_left _ _) (Real.log_nonneg one_le_two), fun j => ⟨Lh.bandCov_nonneg hK j x y, far j x y (by linarith), fun z => ?_⟩⟩
  have hx := Lh.bandCov_le_bandTime hK j z x
  have hy := Lh.bandCov_le_bandTime hK j z y
  rcases le_total δ ‖z - x‖ with h | h
  · have := far j z x h; rw [insertion]; linarith
  · have h2 : δ ≤ ‖z - y‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub x z y
      rw [norm_sub_rev x z] at this; linarith
    have := far j z y h2; rw [insertion]; linarith

/-- The value at each of the two endpoints bounds the inserted height, for every real `β`. -/
theorem insertedHeight_le_end {x y : Space d} (hxy : x ≠ y) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : Space d → ℝ}, Continuous f → ∀ (β : ℝ) {U : Set (Space d)}, IsOpen U → IsConnected U → x ∈ U → y ∈ U →
    ∀ j : ℕ, ∀ v, (v = x ∨ v = y) → insertedHeight β x y U j f ≤ f v + β * bandTime j + |β| * C := by
  obtain ⟨C, hC, hb⟩ := insertion_le hxy
  obtain ⟨C', hC', hb'⟩ := insertion_le hxy.symm
  refine ⟨max C C', hC.trans (le_max_left _ _), fun {f} hf β U hU hUc hx hy j v hv => ?_⟩
  have key : ∀ w e : ℝ, 0 ≤ w → w ≤ e → e ≤ max C C' → β * w ≤ |β| * max C C' := fun w e h0 h1 h2 =>
    (mul_le_mul_of_nonneg_right (le_abs_self β) h0).trans (mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg β))
  rcases hv with rfl | rfl
  · have h := ST2.insertedHeight_le hf β hU hUc hx hy j
    rw [ST2.insertion_self, mul_add] at h
    linarith [key _ _ (hb j).1 (hb j).2.1 (le_max_left _ _)]
  · have h : insertedHeight β x v U j f ≤ f v + β * insertion j x v v := (isLUB_le_iff (ST2.insertedHeight_isLUB hf β hU hUc hx hy j)).2 (by
      rintro _ ⟨P, hP, rfl⟩
      have h := ST.height_le (hf.add (continuous_const.mul (ST2.continuous_insertion j x v)) : Continuous fun z => f z + β * insertion j x v z) P 1
      have h1 : P 1 = v := hP.2.1
      rwa [h1] at h)
    rw [ST2.insertion_comm, ST2.insertion_self, mul_add] at h
    linarith [key _ _ (hb' j).1 (hb' j).2.1 (le_max_right _ _)]

/-- `B_j/t_j ≤ H_j(v)/t_j + w_j` with `w_j → β`. -/
theorem ratio_le_end {H : ℕ → Space d → ℝ} (hH : ∀ n, Continuous (H n)) {x y : Space d} (hxy : x ≠ y) (β : ℝ) : ∃ w : ℕ → ℝ, Tendsto w atTop (𝓝 β) ∧
    ∀ {U : Set (Space d)}, IsOpen U → IsConnected U → x ∈ U → y ∈ U → ∀ v, (v = x ∨ v = y) → ∀ᶠ j : ℕ in atTop, insertedHeight β x y U j (H j) / bandTime j ≤ H j v / bandTime j + w j := by
  obtain ⟨C, -, h⟩ := insertedHeight_le_end hxy
  refine ⟨fun j => β + |β| * C / bandTime j, ?_, fun {U} hU hUc hx hy v hv => ?_⟩
  · simpa using (tendsto_const_nhds (x := β)).add (Lh.tendsto_bandTime.const_div_atTop (|β| * C))
  · filter_upwards [Lh.tendsto_bandTime.eventually_gt_atTop 0] with j hj
    refine (div_le_div_of_nonneg_right (h (hH j) β hU hUc hx hy j v hv) hj.le).trans (le_of_eq ?_)
    field_simp
    ring

/-- `B_j/t_j ≤ a + η` for large `j`, for `β ≥ 0`. -/
theorem ratio_le_slope {H : ℕ → Space d → ℝ} {a : ℝ} (hH : ∀ n, Continuous (H n)) (hup : Upper H a) {x y : Space d} (hxy : x ≠ y) {β : ℝ} (hβ : 0 ≤ β)
    {U : Set (Space d)} (hU : IsOpen U) (hUc : IsConnected U) (hx : x ∈ U) (hy : y ∈ U) {η : ℝ} (hη : 0 < η) : ∀ᶠ j : ℕ in atTop, insertedHeight β x y U j (H j) / bandTime j ≤ a + η := by
  filter_upwards [hup U x y hxy β hβ η hη, Lh.tendsto_bandTime.eventually_gt_atTop 0] with j h hj
  rw [div_le_iff₀ hj]
  exact (isLUB_le_iff (ST2.insertedHeight_isLUB (hH j) β hU hUc hx hy j)).2 (by rintro _ ⟨γ, hγ, rfl⟩; exact h γ hγ)

/-- The curve slope is at most the lower limit of `B_j/t_j`. -/
theorem curveSlope_le {H : ℕ → Space d → ℝ} (hH : ∀ n, Continuous (H n)) {x y : Space d} (β : ℝ) {U : Set (Space d)} (hU : IsOpen U) (hUc : IsConnected U) (hx : x ∈ U) (hy : y ∈ U)
    {γ : Curve d} (hγ : γ ∈ pathsBetween {x} {y} U) :
    bandCurveSlope (fun j z => H j z + β * insertion j x y z) γ ≤ liminf (fun j : ℕ => ((insertedHeight β x y U j (H j) / bandTime j : ℝ) : EReal)) atTop :=
  liminf_le_liminf (Eventually.of_forall fun j => EReal.coe_le_coe_iff.2
    (div_le_div_of_nonneg_right ((ST2.insertedHeight_isLUB (hH j) β hU hUc hx hy j).1 ⟨γ, hγ, rfl⟩) (Lh.bandTime_nonneg j)))

theorem liminf_le_rhs {H : ℕ → Space d → ℝ} {a : ℝ} (hH : ∀ n, Continuous (H n)) (hup : Upper H a) {x y : Space d} (hxy : x ≠ y) {β : ℝ} (hβ : 0 ≤ β)
    {U : Set (Space d)} (hU : IsOpen U) (hUc : IsConnected U) (hx : x ∈ U) (hy : y ∈ U) :
    liminf (fun j : ℕ => ((insertedHeight β x y U j (H j) / bandTime j : ℝ) : EReal)) atTop ≤ rhs H a x y β := by
  obtain ⟨w, hw, h⟩ := ratio_le_end hH hxy β
  have hend : ∀ v, (v = x ∨ v = y) → liminf (fun j : ℕ => ((insertedHeight β x y U j (H j) / bandTime j : ℝ) : EReal)) atTop ≤ bandSlope H v + β := by
    intro v hv
    have hw' : limsup (fun j => (w j : EReal)) atTop = β := ((continuous_coe_real_ereal.tendsto β).comp hw).limsup_eq
    have h1 : liminf (fun j : ℕ => ((insertedHeight β x y U j (H j) / bandTime j : ℝ) : EReal)) atTop ≤
        liminf ((fun j => (w j : EReal)) + fun j : ℕ => ((H j v / bandTime j : ℝ) : EReal)) atTop :=
      liminf_le_liminf ((h hU hUc hx hy v hv).mono fun j hj => by
        rw [Pi.add_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith)
    refine h1.trans ((EReal.liminf_add_le (Or.inl (by rw [hw']; exact EReal.coe_ne_bot β)) (Or.inl (by rw [hw']; exact EReal.coe_ne_top β))).trans ?_)
    rw [hw', add_comm]; exact le_rfl
  refine le_min (EReal.le_of_forall_lt_iff_le.1 fun c hc => ?_) (le_min (hend x (Or.inl rfl)) (hend y (Or.inr rfl)))
  have hc' : 0 < c - a := sub_pos.2 (EReal.coe_lt_coe_iff.1 hc)
  have h2 := ratio_le_slope hH hup hxy hβ hU hUc hx hy hc'
  exact (liminf_le_liminf (h2.mono fun j hj => EReal.coe_le_coe_iff.2 (by linarith : _ ≤ c))).trans (by rw [liminf_const])

/-- (9.1) for one outcome and one pair. -/
theorem liminf_eq {H : ℕ → Space d → ℝ} {a : ℝ} (hH : ∀ n, Continuous (H n)) (hup : Upper H a) {x y : Space d} (hxy : x ≠ y)
    {U : Set (Space d)} (hU : IsOpen U) (hUc : IsConnected U) (hx : x ∈ U) (hy : y ∈ U) {γ : Curve d} (hγ : γ ∈ pathsBetween {x} {y} U)
    {β : ℝ} (hβ : 0 ≤ β) (hlow : rhs H a x y β ≤ bandCurveSlope (fun j z => H j z + β * insertion j x y z) γ) :
    liminf (fun j : ℕ => ((insertedHeight β x y U j (H j) / bandTime j : ℝ) : EReal)) atTop = rhs H a x y β ∧
      bandCurveSlope (fun j z => H j z + β * insertion j x y z) γ = rhs H a x y β := by
  have h1 := curveSlope_le hH β hU hUc hx hy hγ
  have h2 := liminf_le_rhs hH hup hxy hβ hU hUc hx hy
  exact ⟨le_antisymm h2 (hlow.trans h1), le_antisymm (h1.trans h2) hlow⟩

/-- (9.2) for one outcome in which both endpoints have slope zero, for every real `β`. -/
theorem tendsto_fixed {H : ℕ → Space d → ℝ} {a : ℝ} (ha : 0 < a) (hH : ∀ n, Continuous (H n)) (hup : Upper H a) {x y : Space d} (hxy : x ≠ y)
    (h0x : Tendsto (fun n : ℕ => H n x / bandTime n) atTop (𝓝 0)) (h0y : Tendsto (fun n : ℕ => H n y / bandTime n) atTop (𝓝 0))
    {U : Set (Space d)} (hU : IsOpen U) (hUc : IsConnected U) (hx : x ∈ U) (hy : y ∈ U) {γ : Curve d} (hγ : γ ∈ pathsBetween {x} {y} U)
    (hlow : ∀ β : ℝ, 0 ≤ β → rhs H a x y β ≤ bandCurveSlope (fun j z => H j z + β * insertion j x y z) γ) (β : ℝ) :
    Tendsto (fun j : ℕ => insertedHeight β x y U j (H j) / bandTime j) atTop (𝓝 (min a β)) := by
  have hsl : ∀ v, Tendsto (fun n : ℕ => H n v / bandTime n) atTop (𝓝 0) → bandSlope H v = 0 := fun v h =>
    ((continuous_coe_real_ereal.tendsto 0).comp h).liminf_eq
  have hr : ∀ β : ℝ, rhs H a x y β = ((min a β : ℝ) : EReal) := fun β => by
    rw [rhs, hsl x h0x, hsl y h0y, zero_add, min_self, EReal.coe_strictMono.monotone.map_min]
  obtain ⟨w, hw, hend⟩ := ratio_le_end hH hxy β
  have hupβ : ∀ c > β, ∀ᶠ j : ℕ in atTop, insertedHeight β x y U j (H j) / bandTime j < c := fun c hc => by
    have h1 : Tendsto (fun j : ℕ => H j x / bandTime j + w j) atTop (𝓝 β) := by simpa using h0x.add hw
    filter_upwards [hend hU hUc hx hy x (Or.inl rfl), h1.eventually_lt_const hc] with j h2 h3 using h2.trans_lt h3
  rcases le_or_gt 0 β with hβ | hβ
  · refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
    · have h1 : (c : EReal) < liminf (fun j : ℕ => ((insertedHeight β x y U j (H j) / bandTime j : ℝ) : EReal)) atTop := by
        rw [(liminf_eq hH hup hxy hU hUc hx hy hγ hβ (hlow β hβ)).1, hr]; exact EReal.coe_lt_coe_iff.2 hc
      exact (eventually_lt_of_lt_liminf h1).mono fun j hj => EReal.coe_lt_coe_iff.1 hj
    · rcases min_lt_iff.1 hc with h | h
      · filter_upwards [ratio_le_slope hH hup hxy hβ hU hUc hx hy (half_pos (sub_pos.2 h))] with j hj
        linarith
      · exact hupβ c h
  · rw [min_eq_right (hβ.le.trans ha.le)]
    refine tendsto_order.2 ⟨fun c hc => ?_, hupβ⟩
    obtain ⟨C, hC, hins⟩ := insertion_le hxy
    have h1 : ((c - β) / 2 : ℝ) < bandCurveSlope (fun j z => H j z + 0 * insertion j x y z) γ :=
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (show (c - β) / 2 < min a 0 by rw [min_eq_right ha.le]; linarith)) ((hr 0).symm.le.trans (hlow 0 le_rfl))
    have h2 : Tendsto (fun j : ℕ => β * C / bandTime j) atTop (𝓝 0) := Lh.tendsto_bandTime.const_div_atTop (β * C)
    filter_upwards [eventually_lt_of_lt_liminf h1, h2.eventually_const_lt (show (c - β) / 2 < 0 by linarith), Lh.tendsto_bandTime.eventually_gt_atTop 0] with j h3 h4 hj
    have h3 : (c - β) / 2 < height (fun z => H j z + 0 * insertion j x y z) γ / bandTime j := EReal.coe_lt_coe_iff.1 h3
    have h5 : height (fun z => H j z + 0 * insertion j x y z) γ + β * (bandTime j + C) ≤ height (fun z => H j z + β * insertion j x y z) γ := by
      refine (ST.le_height_iff ((hH j).add (continuous_const.mul (ST2.continuous_insertion j x y))) γ).2 fun t => ?_
      have h6 : height (fun z => H j z + 0 * insertion j x y z) γ ≤ H j (γ t) + 0 * insertion j x y (γ t) :=
        ST.height_le ((hH j).add (continuous_const.mul (ST2.continuous_insertion j x y)) : Continuous fun z => H j z + 0 * insertion j x y z) γ t
      have h7 := mul_le_mul_of_nonpos_left ((hins j).2.2 (γ t)) hβ.le
      change _ ≤ H j (γ t) + β * insertion j x y (γ t)
      linarith
    have h8 := h5.trans ((ST2.insertedHeight_isLUB (hH j) β hU hUc hx hy j).1 ⟨γ, hγ, rfl⟩)
    refine lt_of_lt_of_le ?_ (div_le_div_of_nonneg_right h8 hj.le)
    have h9 : (height (fun z => H j z + 0 * insertion j x y z) γ + β * (bandTime j + C)) / bandTime j =
        height (fun z => H j z + 0 * insertion j x y z) γ / bandTime j + β + β * C / bandTime j := by field_simp; ring
    rw [h9]; linarith

end ThickPoints.Ot
