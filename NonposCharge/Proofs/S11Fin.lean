import NonposCharge.Proofs.S11FinD

/-!
# Lemma 11.10 (`lem:finite`), finite points: parts (c), (d) and the assembly
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

private theorem tpos (x : ℝ) : (0 : ℝ) < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) _

/-! ### Geometry of one scale -/

theorem scale_le_S11Fin {J j : ℕ} (h : J ≤ j) (m : ℝ) : (2 : ℝ) ^ m * (2 : ℝ) ^ (-(j : ℝ)) ≤ (2 : ℝ) ^ (m - (J : ℝ)) := by
  rw [← Real.rpow_add (by norm_num)]
  have : (J : ℝ) ≤ j := by exact_mod_cast h
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

theorem scale_le_four {J j : ℕ} (h : J ≤ j) : 16 * (2 : ℝ) ^ (-(j : ℝ)) ≤ (2 : ℝ) ^ (4 - (J : ℝ)) := by
  have h1 := scale_le_S11Fin h 4
  rwa [show (2 : ℝ) ^ (4 : ℝ) = 16 by norm_num] at h1

theorem scale_le_five {J j : ℕ} (h : J ≤ j) : 32 * (2 : ℝ) ^ (-(j : ℝ)) ≤ (2 : ℝ) ^ (5 - (J : ℝ)) := by
  have h1 := scale_le_S11Fin h 5
  rwa [show (2 : ℝ) ^ (5 : ℝ) = 32 by norm_num] at h1

theorem scale_inner {J j : ℕ} (h : j ≤ 2 * J) {x p : Space d} (hp : p ∈ cbox x ((2 : ℝ) ^ (-(2 * (J : ℝ))))) :
    p ∈ cbox (centerAt j x) (2 * (2 : ℝ) ^ (-(j : ℝ))) := fun i => by
  have h0 : (j : ℝ) ≤ 2 * J := by exact_mod_cast h
  have h1 : (2 : ℝ) ^ (-(2 * (J : ℝ))) ≤ (2 : ℝ) ^ (-(j : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2 := centerAt_near' j x i
  have h3 := abs_sub_le (p i) (x i) (centerAt j x i)
  linarith [hp i, tpos (-(j : ℝ))]

theorem scale_outer {J j : ℕ} (h : J ≤ j) {x p : Space d} (hp : p ∈ lsph x ((2 : ℝ) ^ (4 - (J : ℝ)))) :
    p ∉ obox (centerAt j x) (8 * (2 : ℝ) ^ (-(j : ℝ))) := fun hp' => hp.2 fun i => by
  have h1 := scale_le_four h
  have h2 := centerAt_near' j x i
  rw [abs_sub_comm] at h2
  have h3 := abs_sub_le (p i) (centerAt j x i) (x i)
  linarith [hp' i, tpos (-(j : ℝ))]

theorem scale_image {J j : ℕ} (h : J ≤ j) (x : Space d) :
    affE (twoPow (-(j : ℝ))) (centerAt j x) '' shell d 2 8 ⊆ cbox x ((2 : ℝ) ^ (4 - (J : ℝ))) := by
  rintro _ ⟨y, hy, rfl⟩ i
  have h1 := scale_le_four h
  have h2 := centerAt_near' j x i
  rw [abs_sub_comm] at h2
  have h3 : affE (twoPow (-(j : ℝ))) (centerAt j x) y ∈ cbox (centerAt j x) (8 * (2 : ℝ) ^ (-(j : ℝ))) :=
    affE_mem_cbox.2 hy.1
  have h4 := abs_sub_le (affE (twoPow (-(j : ℝ))) (centerAt j x) y i) (centerAt j x i) (x i)
  linarith [h3 i, tpos (-(j : ℝ))]

/-- Back to the original coordinates. -/
theorem transfer {c r : PosReal} {z p p' : Space d} {E : ExtMetric (Space d)} {W : Set (Space d)} {K C J : ℝ} (hK : 0 ≤ K)
    (hJ : 0 < J) (hC : 4 * K ≤ C) {S V N : ℝ≥0∞} (hV : V ≤ ENNReal.ofReal (4 / J) * N) (hW : affE r z '' shell d 2 8 ⊆ W)
    (hS : S ≤ ENNReal.ofReal c * V)
    (h : intDist (affMet c r z E) (shell d 2 8) ((affE r z).symm p) ((affE r z).symm p') ≤ ENNReal.ofReal K * S) :
    intDist E W p p' ≤ ENNReal.ofReal (C / J) * N := by
  have hc : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 c.2).ne'
  rw [affMet_intDist, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  have h1 := h.trans (mul_le_mul' le_rfl hS)
  rw [mul_left_comm] at h1
  refine (intDist_anti E hW p p').trans (((ENNReal.mul_le_mul_iff_right hc ENNReal.ofReal_ne_top).1 h1).trans ?_)
  refine (mul_le_mul' le_rfl hV).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hK]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right (by linarith) hJ.le

/-! ### The points `5ε`, `ε ∈ {-1,1}^d`, and the centers -/

/-- The point `5ε`, where `ε_i = 1` if `e i` and `ε_i = -1` otherwise. -/
def signPt (e : Fin d → Bool) : Space d := WithLp.toLp 2 fun i => if e i then 5 else -5

theorem signPt_apply (e : Fin d → Bool) (i : Fin d) : signPt e i = if e i then 5 else -5 := rfl

theorem signPt_subset (hd : 0 < d) (e : Fin d → Bool) : cbox (signPt e) (1 / 4) ⊆ shell d 3 7 := fun y hy => by
  have h : ∀ i, 3 ≤ |y i| ∧ |y i| ≤ 7 := fun i => by
    have h1 := abs_le.1 (hy i)
    rw [signPt_apply] at h1
    split_ifs at h1
    · rw [abs_of_pos (by linarith [h1.1])]; constructor <;> linarith [h1.1, h1.2]
    · rw [abs_of_neg (by linarith [h1.2])]; constructor <;> linarith [h1.1, h1.2]
  refine ⟨fun i => by simpa using (h i).2, fun h' => ?_⟩
  have h2 := h' ⟨0, hd⟩
  simp only [PiLp.zero_apply, sub_zero] at h2
  linarith [(h ⟨0, hd⟩).1]

theorem finite_centers {s : ℝ} (hs : 0 < s) (M : ℝ) : (range (latPt s : Zd d → Space d) ∩ cbox 0 M).Finite := by
  refine ((Set.finite_Icc (fun _ => -⌈M / s⌉ : Zd d) (fun _ => ⌈M / s⌉)).image (latPt s)).subset ?_
  rintro _ ⟨⟨v, rfl⟩, hv⟩
  refine mem_image_of_mem _ ?_
  have h0 := Int.le_ceil (M / s)
  have h1 : ∀ i, |(v i : ℝ)| ≤ M / s := fun i => by
    have h2 := hv i
    rw [HigherDimLFPP.DGZ.latPt_apply, PiLp.zero_apply, sub_zero, abs_mul, abs_of_pos hs] at h2
    rw [le_div_iff₀ hs]; linarith
  constructor <;> intro i
  · have := (abs_le.1 (h1 i)).1
    have h4 : -((⌈M / s⌉ : ℤ) : ℝ) ≤ v i := by linarith
    exact_mod_cast h4
  · have := (abs_le.1 (h1 i)).2
    have h4 : (v i : ℝ) ≤ (⌈M / s⌉ : ℤ) := by linarith
    exact_mod_cast h4

/-- The point of `Θ_J` is in the interior of the cube `C_h(y₀)`. -/
theorem target_mem {J j : ℕ} (hj : J ≤ j) {y₀ x w : Space d} {h : ℝ} (hh : (2 : ℝ) ^ (5 - (J : ℝ)) ≤ h) (hx : x ∈ cbox y₀ h)
    (hw : w ∈ cbox (signPt fun i => decide (x i ≤ y₀ i)) (1 / 4)) :
    affE (twoPow (-(j : ℝ))) (centerAt j x) w ∈ obox y₀ h := fun i => by
  have h1 := (scale_le_five hj).trans hh
  have hu := tpos (-(j : ℝ))
  have h2 := abs_le.1 (centerAt_near' j x i)
  have h3 := abs_le.1 (hx i)
  have h4 := abs_le.1 (hw i)
  have h5 : affE (twoPow (-(j : ℝ))) (centerAt j x) w i = centerAt j x i + (2 : ℝ) ^ (-(j : ℝ)) * w i := rfl
  rw [signPt_apply] at h4
  rw [h5, abs_lt]
  set u := (2 : ℝ) ^ (-(j : ℝ))
  by_cases hi : x i ≤ y₀ i
  · simp only [hi, decide_true, ite_true] at h4
    constructor <;> nlinarith [h4.1, h4.2, h3.1, h3.2, h2.1, h2.2]
  · simp only [hi, decide_false, Bool.false_eq_true, ite_false] at h4
    have hi' := not_le.1 hi
    constructor <;> nlinarith [h4.1, h4.2, h3.1, h3.2, h2.1, h2.2]

/-! ### The lemma -/

/-- **Lemma 11.10** (`lem:finite`), finite points. -/
theorem finite_points (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) :
    ∀ L₅ : ℕ, ∃ C₅ : ℝ, 0 < C₅ ∧ ∀ (C₇ : ℝ) (κ : ℕ → PosReal) (η : ℕ → Space d → ℝ) (D E : ExtMetric (Space d)) (J₅ L : ℕ), 1 ≤ C₇ →
      IsRegularTriple ξ q C₇ κ η D E L₅ J₅ → Certified ξ q L ⊤ η D E → ∀ X : ExtMetric (Space d), X = D ∨ X = E →
      (∀ (Q : ℝ → Space d) (a b : ℝ), X.IsCurve Q a b → X.len Q a b < ∞ → MapsTo Q (Icc a b) annA → (∃ s ∈ Icc a b, Q s ≠ Q a) →
        ∃ s ∈ Icc a b, IsFinitePt ξ q η (Q s)) ∧
      (∀ Y : Set (Space d), IsOpen Y → IsConnected Y → Y ⊆ interior annA →
        (∀ y ∈ Y, ∀ y' ∈ Y, IsFinitePt ξ q η y → IsFinitePt ξ q η y' → intDist E Y y y' < ∞) ∧
        ∀ U : Set (Space d), IsOpen U → U.Nonempty → U ⊆ Y → ∃ y ∈ U, IsFinitePt ξ q η y) ∧
      (∀ J : ℕ, ∃ Θ : Set (Space d), Θ.Finite ∧ (∀ y ∈ Θ, IsFinitePt ξ q η y) ∧ (J₅ ≤ J →
        ∀ (y₀ : Space d) (h : ℝ), cbox y₀ h ⊆ cbox 0 11 → (2 : ℝ) ^ (5 - (J : ℝ)) ≤ h → ∀ x ∈ cbox y₀ h, ∀ (Q : ℝ → Space d) (a b : ℝ),
          X.IsCurve Q a b → X.len Q a b < ∞ → MapsTo Q (Icc a b) (cbox x ((2 : ℝ) ^ (4 - (J : ℝ)))) →
          (∃ s ∈ Icc a b, Q s ∈ cbox x ((2 : ℝ) ^ (-(2 * (J : ℝ))))) → (∃ s ∈ Icc a b, Q s ∈ lsph x ((2 : ℝ) ^ (4 - (J : ℝ)))) →
          ∃ s ∈ Icc a b, ∃ y' ∈ Θ ∩ obox y₀ h,
            intDist E (cbox x ((2 : ℝ) ^ (4 - (J : ℝ)))) (Q s) y' ≤ ENNReal.ofReal (C₅ / J) * X.len Q a b)) ∧
      ∀ J : ℕ, J₅ ≤ J → ∀ x ∈ cbox (0 : Space d) 11, ∀ X' : ExtMetric (Space d), X' = D ∨ X' = E →
        ∀ (Q Q' : ℝ → Space d) (a b a' b' : ℝ), X.IsCurve Q a b → X'.IsCurve Q' a' b' → X.len Q a b < ∞ → X'.len Q' a' b' < ∞ →
          MapsTo Q (Icc a b) (cbox x ((2 : ℝ) ^ (4 - (J : ℝ)))) → MapsTo Q' (Icc a' b') (cbox x ((2 : ℝ) ^ (4 - (J : ℝ)))) →
          (∃ s ∈ Icc a b, Q s ∈ cbox x ((2 : ℝ) ^ (-(2 * (J : ℝ))))) → (∃ s ∈ Icc a b, Q s ∈ lsph x ((2 : ℝ) ^ (4 - (J : ℝ)))) →
          (∃ s ∈ Icc a' b', Q' s ∈ cbox x ((2 : ℝ) ^ (-(2 * (J : ℝ))))) → (∃ s ∈ Icc a' b', Q' s ∈ lsph x ((2 : ℝ) ^ (4 - (J : ℝ)))) →
          ∃ s ∈ Icc a b, ∃ s' ∈ Icc a' b', intDist E (cbox x ((2 : ℝ) ^ (4 - (J : ℝ)))) (Q s) (Q' s') ≤
            ENNReal.ofReal (C₅ / J) * (X.len Q a b + X'.len Q' a' b') := by
  intro L₅
  have hd0 : 0 < d := by omega
  obtain ⟨K₁, hK₁, hA⟩ := connect_arms (by omega : 2 ≤ d) hξ q L₅
  obtain ⟨M₃, hM₃, hG⟩ := exists_good_point hd0 hξ q L₅
  obtain ⟨K₂, hK₂, hB⟩ := connect_point (by omega : 2 ≤ d) hξ q L₅ hM₃
  refine ⟨4 * K₁ + 4 * K₂ + 1, by positivity, fun C₇ κ η D E J₅ L _ hR hc X hDE => ?_⟩
  have hreg : ∀ Y : ExtMetric (Space d), Y = D ∨ Y = E → IsLocallyRegular Y := by
    rintro Y (rfl | rfl)
    exacts [hR.regular_D, hR.regular_E]
  have hXr := hreg X hDE
  have hlab : ∀ (z : Space d) (j : ℕ) (Y : ExtMetric (Space d)), Y = D ∨ Y = E →
      labelMet ξ κ η Y z j = labelMet ξ κ η D z j ∨ labelMet ξ κ η Y z j = labelMet ξ κ η E z j :=
    fun z j Y hY => hY.imp (fun h => by rw [h]) fun h => by rw [h]
  have h12 : ∀ x ∈ cbox (0 : Space d) 11, x ∈ cbox (0 : Space d) 12 := fun x hx i => (hx i).trans (by norm_num)
  refine ⟨fun Q a b hQ hL hm hne => finite_point_on_path hd0 hξ hXr hc hDE hQ hL hm hne, fun Y hY hYc hYA => ?_, fun J => ?_, ?_⟩
  · have hYA' := hYA.trans interior_subset
    exact ⟨fun y hy y' hy' hf hf' => intDist_finite_points hc hY hYc hYA' hy hy' hf hf',
      fun U hU hne hUY => exists_finite_point hd0 hξ hR.regular_E hc hU hne (hUY.trans hYA')⟩
  · have hw : ∀ (z : Space d) (j : ℕ) (e : Fin d → Bool), ∃ y : Space d, LabelCertified ξ q κ κ η D E L₅ ⊤ z j →
        y ∈ cbox (signPt e) (1 / 4) ∧ gFun ξ q (labelEta η z j) ⊤ (L₅ + 20) y ≤ ENNReal.ofReal M₃ := fun z j e => by
      by_cases hcert : LabelCertified ξ q κ κ η D E L₅ ⊤ z j
      · obtain ⟨y, hy, hy'⟩ := hG _ _ _ (affMet_isLocallyRegular hR.regular_E _ _ z) hcert _ (signPt_subset hd0 e)
        exact ⟨y, fun _ => ⟨hy, hy'⟩⟩
      · exact ⟨0, fun h => absurd h hcert⟩
    choose w hw using hw
    let Z : ℕ → Set (Space d) := fun j => range (latPt ((2 : ℝ) ^ (-((j : ℤ) : ℝ) - 9)) : Zd d → Space d) ∩ cbox 0 12
    refine ⟨{p | ∃ j ∈ Icc J (2 * J), ∃ z ∈ Z j, LabelCertified ξ q κ κ η D E L₅ ⊤ z j ∧
      ∃ e : Fin d → Bool, affE (twoPow (-(j : ℝ))) z (w z j e) = p}, ?_, ?_, fun hJ y₀ h hcube hh x hx Q a b hQ hL _ h1 h2 => ?_⟩
    · refine ((Set.finite_Icc J (2 * J)).biUnion fun j _ => (finite_centers (tpos (-((j : ℤ) : ℝ) - 9)) 12).image2
        (fun z e => affE (twoPow (-(j : ℝ))) z (w z j e)) (finite_univ (α := Fin d → Bool))).subset ?_
      rintro p ⟨j, hj, z, hz, -, e, rfl⟩
      exact mem_iUnion₂.2 ⟨j, hj, z, hz, e, mem_univ e, rfl⟩
    · rintro p ⟨j, -, z, -, hcert, e, rfl⟩
      exact isFinitePt_of_label ((hw z j e hcert).2.trans_lt ENNReal.ofReal_lt_top)
    · have hx11 := hcube hx
      have hJ1 := hR.one_le.trans hJ
      obtain ⟨j, hj, hj', hcert, hν⟩ := exists_good_scale (lenMeasure X Q hQ hL.ne) x hJ1 (hR.certified J hJ x (h12 x hx11))
      rw [lenMeasure_univ hXr] at hν
      obtain ⟨a₁, b₁, hsub, harm, hlen⟩ := exists_shellArm hXr hQ hL.ne (unitAt ξ κ η (centerAt j x) j)⁻¹ (twoPow (-(j : ℝ)))
        (centerAt j x) (h1.imp fun t ht => ⟨ht.1, scale_inner hj' ht.2⟩) (h2.imp fun t ht => ⟨ht.1, scale_outer hj ht.2⟩)
      set e : Fin d → Bool := fun i => decide (x i ≤ y₀ i) with he
      obtain ⟨hw1, hw2⟩ := hw (centerAt j x) j e hcert
      obtain ⟨s, hs, hconn⟩ := hB _ _ _ _ (affMet_isLocallyRegular hXr _ _ (centerAt j x)) hcert (hlab (centerAt j x) j X hDE)
        _ _ _ harm _ (signPt_subset hd0 e hw1) hw2
      refine ⟨s, hsub hs, affE (twoPow (-(j : ℝ))) (centerAt j x) (w (centerAt j x) j e), ⟨⟨j, ⟨hj, hj'⟩, centerAt j x,
        ⟨⟨_, rfl⟩, fun i => ?_⟩, hcert, e, rfl⟩, target_mem hj hh hx hw1⟩, ?_⟩
      · have h3 := abs_le.1 (centerAt_near' j x i)
        have h4 := abs_le.1 (hx11 i)
        have h5 : (2 : ℝ) ^ (-(j : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
        rw [PiLp.zero_apply, sub_zero] at h4 ⊢
        rw [abs_le]
        constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
      · refine transfer (c := (unitAt ξ κ η (centerAt j x) j)⁻¹) (r := twoPow (-(j : ℝ))) (z := centerAt j x) hK₂
          (by exact_mod_cast hJ1) (by linarith) hν (scale_image hj x) hlen ?_
        rw [Equiv.symm_apply_apply]
        exact hconn
  · intro J hJ x hx X' hDE' Q Q' a b a' b' hQ hQ' hL hL' _ _ h1 h2 h1' h2'
    have hXr' := hreg X' hDE'
    have hJ1 := hR.one_le.trans hJ
    obtain ⟨j, hj, hj', hcert, hν⟩ := exists_good_scale (lenMeasure X Q hQ hL.ne + lenMeasure X' Q' hQ' hL'.ne) x hJ1
      (hR.certified J hJ x (h12 x hx))
    rw [Measure.add_apply, Measure.add_apply, lenMeasure_univ hXr, lenMeasure_univ hXr'] at hν
    obtain ⟨a₁, b₁, hsub, harm, hlen⟩ := exists_shellArm hXr hQ hL.ne (unitAt ξ κ η (centerAt j x) j)⁻¹ (twoPow (-(j : ℝ)))
      (centerAt j x) (h1.imp fun t ht => ⟨ht.1, scale_inner hj' ht.2⟩) (h2.imp fun t ht => ⟨ht.1, scale_outer hj ht.2⟩)
    obtain ⟨a₂, b₂, hsub', harm', hlen'⟩ := exists_shellArm hXr' hQ' hL'.ne (unitAt ξ κ η (centerAt j x) j)⁻¹
      (twoPow (-(j : ℝ))) (centerAt j x) (h1'.imp fun t ht => ⟨ht.1, scale_inner hj' ht.2⟩)
      (h2'.imp fun t ht => ⟨ht.1, scale_outer hj ht.2⟩)
    obtain ⟨s, hs, s', hs', hconn⟩ := hA _ _ _ _ _ (affMet_isLocallyRegular hXr _ _ (centerAt j x))
      (affMet_isLocallyRegular hXr' _ _ (centerAt j x)) hcert (hlab (centerAt j x) j X hDE) (hlab (centerAt j x) j X' hDE')
      _ _ _ _ _ _ harm harm'
    refine ⟨s, hsub hs, s', hsub' hs', ?_⟩
    refine transfer (c := (unitAt ξ κ η (centerAt j x) j)⁻¹) (r := twoPow (-(j : ℝ))) (z := centerAt j x) hK₁
      (by exact_mod_cast hJ1) (by linarith) hν (scale_image hj x) ?_ hconn
    rw [mul_add]
    exact add_le_add hlen hlen'

end NonposCharge.Proofs
