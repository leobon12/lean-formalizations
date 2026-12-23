import NonposCharge.Proofs.S11WinE

/-!
# Lemma 11.3 (`lem:windows`): (d), (e) and the target

`low_um`: for a closed set `C` of pairs, "`D ≥ a` on `C`" is a universally measurable condition on locally regular `D`. `u_lower`: (9.6) gives `u_ℓ ≥ 2^{-(1/40 + ξc/log 2)ℓ}` for `q ≤ 0`. So (d) and (e) follow from (S6) by `transfer`,
with `C_7 = 2 + 3ξC_♯/log 2`. `window_properties` is the statement of the text.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

namespace Win
open NonposCharge.Proofs.Sys

variable {d : ℕ}

/-! ### Lower bounds as events -/

/-- The metrics whose internal metrics for polycubes are at least `a` on `C`. -/
def lowSet (C : Set (Space d × Space d)) (a : ℝ≥0∞) : Set (ExtMetric (Space d)) :=
  {D | ∀ F : Polycube d, ∀ w : Space d × Space d, w ∈ C → a ≤ evF F.1 (D.fam F) w.1 w.2}

theorem low_um {C : Set (Space d × Space d)} (hC : IsClosed C) (a : ℝ≥0∞) (μ : Measure (ExtMetric (Space d))) [IsFiniteMeasure μ] : NullMeasurableSet (lowSet C a) μ := by
  have h : lowSet C a = ⋂ F : Polycube d, (fun D : ExtMetric (Space d) => D.fam F) ⁻¹' {m | ∀ w : Space d × Space d, w ∈ C → a ≤ evF F.1 m w.1 w.2} := by
    ext D; simp only [lowSet, mem_ofPred_eq, mem_iInter, mem_preimage]
  rw [h]
  refine NullMeasurableSet.iInter fun F => um_preimage ((measurable_pi_apply F).comp measurable_fam) (fun ν _ => ?_) μ
  have := (lscOn_compact_metrizable F.1).1
  have := (lscOn_compact_metrizable F.1).2
  have := Nor.secondCountable_lscOn (d := d) F.1
  let _ := metrizableSpaceMetric (LSCOn F.1)
  have : PolishSpace (LSCOn F.1) := inferInstance
  have h1 : MeasurableSet {p : LSCOn F.1 × (Space d × Space d) | p.2 ∈ C} := (hC.preimage continuous_snd).measurableSet
  have h2 : Measurable fun p : LSCOn F.1 × (Space d × Space d) => evF F.1 p.1 p.2.1 p.2.2 := (lsc_evF F.1).measurable
  exact null_forall (R := {p : LSCOn F.1 × (Space d × Space d) | p.2 ∈ C → a ≤ evF F.1 p.1 p.2.1 p.2.2}) (h1.imp (measurableSet_le measurable_const h2)) ν

theorem mem_lowSet {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (C : Set (Space d × Space d)) (a : ℝ≥0∞) : D ∈ lowSet C a ↔ ∀ w ∈ C, a ≤ D w := by
  constructor
  · intro h w hw
    rw [← famInf_fam hD]
    refine le_iInf fun F => le_iInf fun h1 => le_iInf fun h2 => ?_
    have h3 := h F w hw
    rwa [evF, dite_eq_left ⟨h1, h2⟩] at h3
  · intro h F w hw
    rw [evF]
    split_ifs with h1
    · rw [hD.fam_apply]
      exact (h w hw).trans (edist_le_internalEDist _ (D.pt w.1) (D.pt w.2))
    · exact le_top

/-- The pairs `x ∈ C_12`, `|x - y|_∞ ≥ r`. -/
def farP (d : ℕ) (r : ℝ) : Set (Space d × Space d) := {w | w.1 ∈ cbox (0 : Space d) 12 ∧ w.2 ∉ obox w.1 r}

theorem isClosed_farP (r : ℝ) : IsClosed (farP d r) :=
  (isClosed_mem_cbox continuous_const continuous_fst continuous_const).inter (isClosed_notMem_obox continuous_fst continuous_snd continuous_const)

/-! ### Numbers -/

theorem u_lower {ξ q c : ℝ} (hξ : 0 < ξ) (hq : q ≤ 0) {η : ℕ → Space d → ℝ} {l : ℕ} {x : Space d} (h : |η l x| ≤ c * l) :
    (2 : ℝ) ^ (-((1 / 40 + ξ * c / Real.log 2) * l)) ≤ uFun ξ q η l x := by
  have hl : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have e : (2 : ℝ) ^ (-((1 / 40 + ξ * c / Real.log 2) * l)) = (2 : ℝ) ^ (-(1 / 40 : ℝ) * l) * Real.exp (ξ * (-(c * l))) := by
    rw [show -((1 / 40 + ξ * c / Real.log 2) * l) = -(1 / 40 : ℝ) * l + (-(ξ * c / Real.log 2 * l)) by ring, Real.rpow_add two_pos]
    congr 1
    rw [Real.rpow_def_of_pos two_pos]
    congr 1; field_simp
  rw [e, uFun]
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (abs_le.1 h).1 hξ.le))
    (Real.exp_pos _).le (Real.rpow_pos_of_pos two_pos _).le
  nlinarith [mul_nonneg hl0 (mul_nonneg hξ.le (neg_nonneg.2 hq))]

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {O : Type*} {A : ScaleData d O}

/-- (S6) for windows: outside an event of probability at most `C 2^{-K' J}`, for all `ℓ ≥ J` both metrics are at least `a ℓ` between `x ∈ C_12` and `y` with `|x - y|_∞ ≥ s ℓ`, if `s ℓ ≥ 2^{2-ℓ}` and `a ℓ ≤ C⁻¹ 2^{-(1/40 + ξ C_♯ √K'/log 2) ℓ}`. -/
theorem window_low (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (hA : IsScaleFamily K ξ A) {Cs K' C : ℝ} (hC0 : 0 < C)
    (hC : ∀ (ω : O) (V : A.Field K ω) (b J : ℕ), 1 ≤ J →
      A.law ω {p | ¬ ∀ l : ℕ, J ≤ l → FieldReg ξ (Cs * √K') (labelEta (V.1.levels p) 0 b) l ∧
        ∀ x ∈ cbox (0 : Space d) 16, ∀ y, y ∉ obox x ((2 : ℝ) ^ (2 - (l : ℝ))) →
          ENNReal.ofReal (C⁻¹ * uFun ξ (charge K ξ) (labelEta (V.1.levels p) 0 b) l x) ≤ labelMet ξ (A.kD · ω) (V.1.levels p) p.2.1 0 b (x, y) ∧
            ENNReal.ofReal (C⁻¹ * uFun ξ (charge K ξ) (labelEta (V.1.levels p) 0 b) l x) ≤ labelMet ξ (A.kE · ω) (V.1.levels p) p.2.2 0 b (x, y)} ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ (-(K' * J))))
    {ω : O} (hω : ω ∈ goodO A) (V : A.Field K ω) (b : ℕ) {J : ℕ} (hJ : 1 ≤ J) (s a : ℕ → ℝ) (hs : ∀ l, J ≤ l → (2 : ℝ) ^ (2 - (l : ℝ)) ≤ s l)
    (ha : ∀ l : ℕ, J ≤ l → a l ≤ C⁻¹ * (2 : ℝ) ^ (-((1 / 40 + ξ * (Cs * √K') / Real.log 2) * l))) :
    V.windowLaw b {p | ¬ ∀ l : ℕ, J ≤ l → ∀ x ∈ cbox (0 : Space d) 12, ∀ y, y ∉ obox x (s l) →
      ENNReal.ofReal (a l) ≤ V.winD ξ p (x, y) ∧ ENNReal.ofReal (a l) ≤ V.winE ξ p (x, y)} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(K' * J))) := by
  obtain ⟨ω', rfl⟩ := hω.2 b
  obtain ⟨V'⟩ := hA.nonempty_field ω'
  have h := transfer hd hξ.le hA b V' V (T := {t | ∀ l : ℕ, J ≤ l → t.2.1 ∈ lowSet (farP d (s l)) (ENNReal.ofReal (a l)) ∧ t.2.2 ∈ lowSet (farP d (s l)) (ENNReal.ofReal (a l))})
    (fun μ _ => by
      simp only [ofPred_forall]
      refine NullMeasurableSet.iInter fun l => null_imp _ fun _ => ?_
      exact (um_preimage (measurable_fst.comp measurable_snd) (fun ν _ => low_um (isClosed_farP (s l)) _ ν) μ).inter
        (um_preimage (measurable_snd.comp measurable_snd) (fun ν _ => low_um (isClosed_farP (s l)) _ ν) μ))
    (Q := fun t => ∀ l : ℕ, J ≤ l → ∀ x ∈ cbox (0 : Space d) 12, ∀ y, y ∉ obox x (s l) →
      ENNReal.ofReal (a l) ≤ t.2.1 (x, y) ∧ ENNReal.ofReal (a l) ≤ t.2.2 (x, y)) fun t ht => by
        refine forall_congr' fun l => forall_congr' fun _ => ?_
        rw [mem_lowSet ht.1, mem_lowSet ht.2]
        exact ⟨fun h x hx y hy => ⟨h.1 (x, y) ⟨hx, hy⟩, h.2 (x, y) ⟨hx, hy⟩⟩, fun h => ⟨fun w hw => (h w.1 hw.1 w.2 hw.2).1, fun w hw => (h w.1 hw.1 w.2 hw.2).2⟩⟩
  refine h.trans_le (le_trans (measure_mono ?_) (hC ω' V' b J hJ))
  intro p hp hc
  refine hp fun l hl x hx y hy => ?_
  obtain ⟨h1, h2⟩ := hc l hl
  have hx16 : x ∈ cbox (0 : Space d) 16 := fun i => (hx i).trans (by norm_num)
  have hx17 : x ∈ cbox (0 : Space d) 17 := fun i => (hx i).trans (by norm_num)
  have h3 : ENNReal.ofReal (a l) ≤ ENNReal.ofReal (C⁻¹ * uFun ξ (charge K ξ) (labelEta (V'.1.levels p) 0 b) l x) :=
    ENNReal.ofReal_le_ofReal ((ha l hl).trans (mul_le_mul_of_nonneg_left (u_lower hξ hq (h1.1 x hx17)) (inv_pos.2 hC0).le))
  have h4 := h2 x hx16 y fun hy' => hy fun i => (hy' i).trans_le (hs l hl)
  exact ⟨h3.trans h4.1, h3.trans h4.2⟩

theorem inv_ge_two_pow {C : ℝ} (hC : 0 < C) {n : ℝ} (h : C ≤ (2 : ℝ) ^ n) : (2 : ℝ) ^ (-n) ≤ C⁻¹ := by
  rw [Real.rpow_neg two_pos.le]; exact inv_anti₀ hC h

/-- (d) -/
theorem part_d (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) [MeasurableSpace O] {Pi : Measure O} (hA : IsScaleFamily K ξ A) (hG : goodO A ∈ ae Pi) :
    ∃ C₇ : ℝ, IsWindowExponent K ξ A Pi C₇ := by
  obtain ⟨Cs, hCs, hS⟩ := hA.bounds
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  set r := ξ * Cs / Real.log 2 with hr
  have hr0 : 0 < r := by positivity
  refine ⟨2 + 3 * r, by linarith, goodO A, hG, fun B hB => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hS (2 * B + 4) (by linarith)
  obtain ⟨n, hn⟩ := exists_le_two_pow C
  refine ⟨max 1 n, fun J hJ ω hω V b => ?_⟩
  have hJ1 : 1 ≤ J := (le_max_left _ _).trans hJ
  have hJn : (n : ℝ) ≤ J := Nat.cast_le.2 ((le_max_right _ _).trans hJ)
  have hJ1' : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have hCJ : C ≤ (2 : ℝ) ^ (J : ℝ) := hn.trans (Real.rpow_le_rpow_of_exponent_le one_le_two hJn)
  have hB1 : 1 ≤ √B := Real.one_le_sqrt.2 hB
  have hBs : √(2 * B + 4) ≤ 3 * √B := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith
  refine (window_low hd hξ hq hA hC0 hC hω V b hJ1 (fun l => (2 : ℝ) ^ (2 - (l : ℝ))) (fun l => (2 : ℝ) ^ (-((2 + 3 * r) * √B * l))) (fun _ _ => le_rfl) fun l hl => ?_).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · have hl' : (J : ℝ) ≤ l := Nat.cast_le.2 hl
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have h1 := inv_ge_two_pow hC0 (hCJ.trans (Real.rpow_le_rpow_of_exponent_le one_le_two hl'))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos two_pos _).le)
    rw [← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have h2 : ξ * (Cs * √(2 * B + 4)) / Real.log 2 = r * √(2 * B + 4) := by rw [hr]; ring
    rw [h2]
    have h3 : 1 + (1 / 40 + r * √(2 * B + 4)) ≤ (2 + 3 * r) * √B := by
      have := mul_le_mul_of_nonneg_left hBs hr0.le
      linarith
    have h4 := mul_le_mul_of_nonneg_right h3 hl0
    linarith
  · refine (mul_le_mul_of_nonneg_right hCJ (Real.rpow_pos_of_pos two_pos _).le).trans ?_
    rw [← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    nlinarith

/-- (e) -/
theorem part_e (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (hA : IsScaleFamily K ξ A) {B : ℝ} (hB : 1 ≤ B) {κ₀ : ℝ} (hκ : 0 < κ₀) :
    ∃ m₀ : ℕ, ∀ ω ∈ goodO A, ∀ (V : A.Field K ω) (b m : ℕ), m₀ ≤ m →
      V.windowLaw b {p | ¬ ∀ x ∈ cbox (0 : Space d) 12, ∀ y, y ∉ obox x 1 → ENNReal.ofReal ((2 : ℝ) ^ (-(κ₀ * m))) ≤ V.winD ξ p (x, y)} ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-((B + 2) * m))) := by
  obtain ⟨Cs, hCs, hS⟩ := hA.bounds
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  set r := ξ * Cs / Real.log 2 with hr
  have hr0 : 0 < r := by positivity
  set a₀ := 1 / 40 + r with ha₀
  have ha0 : 0 < a₀ := by positivity
  set s := max 1 (2 * a₀ * (2 * B + 4) / κ₀) with hs
  have hs1 : 1 ≤ s := le_max_left _ _
  have hs0 : 0 < s := by linarith
  have hs2 : 2 * a₀ * (2 * B + 4) ≤ κ₀ * s := by
    have := (div_le_iff₀ hκ).1 (le_max_right 1 (2 * a₀ * (2 * B + 4) / κ₀))
    linarith
  obtain ⟨C, hC0, hC⟩ := hS (s ^ 2) (one_le_pow₀ hs1)
  obtain ⟨n, hn⟩ := exists_le_two_pow C
  obtain ⟨m₁, hm₁⟩ := exists_nat_ge (2 * (n + a₀ * s) / κ₀)
  obtain ⟨m₂, hm₂⟩ := exists_nat_gt (s ^ 2)
  refine ⟨max (max m₁ m₂) n, fun ω hω V b m hm => ?_⟩
  have h1 : 2 * (n + a₀ * s) / κ₀ ≤ m := hm₁.trans (Nat.cast_le.2 (((le_max_left _ _).trans (le_max_left _ _)).trans hm))
  have h2 : s ^ 2 < m := hm₂.trans_le (Nat.cast_le.2 (((le_max_right _ _).trans (le_max_left _ _)).trans hm))
  have h3 : (n : ℝ) ≤ m := Nat.cast_le.2 ((le_max_right _ _).trans hm)
  have hm0 : (0 : ℝ) < m := (by positivity : (0 : ℝ) < s ^ 2).trans h2
  have hs20 : (0 : ℝ) < s ^ 2 := by positivity
  rw [div_le_iff₀ hκ] at h1
  set J := ⌈(2 * B + 4) * m / s ^ 2⌉₊ with hJ
  have hJl : (2 * B + 4) * m / s ^ 2 ≤ J := Nat.le_ceil _
  have hJu : (J : ℝ) < (2 * B + 4) * m / s ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hJ1 : (1 : ℝ) < J := lt_of_lt_of_le ((one_lt_div hs20).2 (by nlinarith)) hJl
  have hJ2 : 2 ≤ J := by exact_mod_cast hJ1
  have hJ2' : (2 : ℝ) ≤ J := by exact_mod_cast hJ2
  -- the exponent of the lower bound at the scale `J`
  have h4 : (1 / 40 + ξ * (Cs * √(s ^ 2)) / Real.log 2) * J ≤ κ₀ * m / 2 + a₀ * s := by
    have e : ξ * (Cs * √(s ^ 2)) / Real.log 2 = r * s := by rw [Real.sqrt_sq hs0.le, hr]; ring
    have h5 : 1 / 40 + r * s ≤ a₀ * s := by rw [ha₀]; nlinarith
    have h6 : a₀ * s * ((2 * B + 4) * m / s ^ 2) ≤ κ₀ * m / 2 := by
      have e2 : a₀ * s * ((2 * B + 4) * m / s ^ 2) = a₀ * (2 * B + 4) * m / s := by field_simp
      rw [e2, div_le_iff₀ hs0]
      nlinarith
    rw [e]
    calc (1 / 40 + r * s) * J ≤ a₀ * s * J := mul_le_mul_of_nonneg_right h5 (by linarith)
      _ ≤ a₀ * s * ((2 * B + 4) * m / s ^ 2 + 1) := mul_le_mul_of_nonneg_left hJu.le (by positivity)
      _ ≤ _ := by rw [mul_add, mul_one]; linarith
  have hlow := window_low hd hξ hq hA hC0 hC hω V b (by omega : 1 ≤ J) (fun l => (2 : ℝ) ^ (2 - (l : ℝ)))
    (fun l => C⁻¹ * (2 : ℝ) ^ (-((1 / 40 + ξ * (Cs * √(s ^ 2)) / Real.log 2) * l))) (fun _ _ => le_rfl) fun _ _ => le_rfl
  refine le_trans (measure_mono ?_) (hlow.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro p hp hc
    refine hp fun x hx y hy => le_trans (ENNReal.ofReal_le_ofReal ?_) (hc J le_rfl x hx y fun hy' => hy fun i => (hy' i).trans_le ?_).1
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (inv_ge_two_pow hC0 hn) (Real.rpow_pos_of_pos two_pos _).le)
      rw [← Real.rpow_add two_pos]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    · exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  · refine (mul_le_mul_of_nonneg_right hn (Real.rpow_pos_of_pos two_pos _).le).trans ?_
    rw [← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have h7 := (div_le_iff₀ hs20).1 hJl
    nlinarith

end Win

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {O : Type*} [MeasurableSpace O] {A : ScaleData d O} {Pi : Measure O}

/-- **Lemma 11.3** (`lem:windows`), properties of windows. -/
theorem window_properties (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (hS : IsScaleSystem K ξ A Pi) (hN : IsNormalized A Pi) :
    (∃ 𝔊 ∈ ae Pi,
      (∀ ω ∈ 𝔊, ∀ (V : A.Field K ω) (b : ℕ) (z : Space d), IsDyadic z →
        (∀ (ω' : O) (V' : A.Field K ω'), A.shift^[b] ω' = ω →
          (A.law ω').map (fun p => V'.labelTriple ξ p z b) = (V.windowLaw b).map (V.winTriple ξ)) ∧
        ∀ (j : ℕ) (V' : A.Field K (A.shift^[j] ω)),
          (V.windowLaw b).map (fun p => V.subTriple ξ p z j) = (V'.windowLaw (b + j)).map (V'.winTriple ξ)) ∧
      (∀ p₀ : ℝ, 0 < p₀ → ∃ L : ℕ, ∀ ω ∈ 𝔊, ∀ (V : A.Field K ω) (b : ℕ),
        V.windowLaw b {p | ¬ Certified ξ (charge K ξ) L ⊤ (V.winEta p) (V.winD ξ p) (V.winE ξ p)} ≤ ENNReal.ofReal p₀) ∧
      (∀ ϑ ∈ Ioo (0 : ℝ) 1, ∀ B : ℝ, ∃ L Js : ℕ, ∀ ω ∈ 𝔊, ∀ (V : A.Field K ω) (b J : ℕ), Js ≤ J →
        V.windowLaw b {p | ¬ ∀ x ∈ cbox (0 : Space d) 12,
          (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ V.SubCertified ξ L p (centerAt j x) j} : ℝ) ≤ ϑ * J} ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(B * J)))) ∧
      ∀ B : ℝ, 1 ≤ B → ∀ κ₀ : ℝ, 0 < κ₀ → ∃ m₀ : ℕ, ∀ ω ∈ 𝔊, ∀ (V : A.Field K ω) (b m : ℕ), m₀ ≤ m →
        V.windowLaw b {p | ¬ ∀ x ∈ cbox (0 : Space d) 12, ∀ y, y ∉ obox x 1 → ENNReal.ofReal ((2 : ℝ) ^ (-(κ₀ * m))) ≤ V.winD ξ p (x, y)} ≤
          ENNReal.ofReal ((2 : ℝ) ^ (-((B + 2) * m)))) ∧
    ∃ C₇ : ℝ, IsWindowExponent K ξ A Pi C₇ := by
  have hA := hS.toIsScaleFamily
  have hG := Win.goodO_mem hS hN
  refine ⟨⟨Win.goodO A, hG, fun ω hω V b z hz => ⟨fun ω' V' h => ?_, fun j V' => ?_⟩, fun p₀ hp₀ => Win.part_b hd hξ hA hp₀, fun ϑ hϑ B => Win.part_c hd hξ hq hA hϑ B,
    fun B hB κ₀ hκ => Win.part_e hd hξ hq hA hB hκ⟩, Win.part_d hd hξ hq hA hG⟩
  · subst h
    obtain ⟨m1, l1⟩ := Win.law_win hd hξ.le hA V' b hz V
    have e1 := AEMeasurable.map_map_of_aemeasurable (g := Win.co3) Win.measurable_co3.aemeasurable m1
    have e2 := AEMeasurable.map_map_of_aemeasurable (g := Win.co3) Win.measurable_co3.aemeasurable (Win.aemeasurable_winC hξ.le hA V b)
    rw [l1, e2] at e1
    exact e1.symm
  · obtain ⟨ω', rfl⟩ := hω.2 b
    have hs : A.shift^[b + j] ω' = A.shift^[j] (A.shift^[b] ω') := by rw [add_comm, Function.iterate_add_apply]
    generalize A.shift^[j] (A.shift^[b] ω') = ω₂ at V' hs
    subst hs
    obtain ⟨m1, l1⟩ := Win.law_sub hd hξ.le hA b j hz (hω.1 j) V V'
    have e1 := AEMeasurable.map_map_of_aemeasurable (g := Win.co3) Win.measurable_co3.aemeasurable m1
    have e2 := AEMeasurable.map_map_of_aemeasurable (g := Win.co3) Win.measurable_co3.aemeasurable (Win.aemeasurable_winC hξ.le hA V' (b + j))
    rw [l1, e2] at e1
    exact e1.symm

end NonposCharge.Proofs
