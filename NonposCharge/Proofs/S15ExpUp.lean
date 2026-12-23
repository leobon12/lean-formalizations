import NonposCharge.Proofs.S15ExpBox

/-!
# Lemma 15.4 (`lem:exp2`): upper bound for the distance of two sets

For `t = log₂(1/ε)` and `n = ⌊t⌋`: two disjoint cubes `K₁ ⊆ A`, `K₂ ⊆ B` have `D_{H_n}(K₁,K₂;C°_M) ≤ 2^{-(χ-δ/2)n}` with probability near one (`setDistQuantile_upper_box`),
and `sup_{C_M} |H_{n,t}| = O(√n)`, `sup_{C_M} |G^p| = O(1)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

theorem exists_cbox_subset {U : Set (Space d)} (hU : IsOpen U) {a : Space d} (ha : a ∈ U) : ∃ e : ℝ, 0 < e ∧ cbox a e ⊆ U := by
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 hU a ha
  refine ⟨r / (Real.sqrt d + 1), by positivity, fun x hx => h ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  refine (HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le fun i => hx i).trans_lt ?_
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  linarith

/-- Two sets with nonempty interiors contain disjoint cubes of positive radius. -/
theorem exists_disjoint_cubes [NeZero d] {A B : Set (Space d)} (hA : (interior A).Nonempty) (hB : (interior B).Nonempty) :
    ∃ (a b : Space d) (e₁ e₂ : ℝ), 0 < e₁ ∧ 0 < e₂ ∧ cbox a e₁ ⊆ A ∧ cbox b e₂ ⊆ B ∧ Disjoint (cbox a e₁) (cbox b e₂) := by
  obtain ⟨b, hb⟩ := hB
  obtain ⟨a, ha, hab⟩ := (dense_compl_singleton b).inter_open_nonempty _ isOpen_interior hA
  obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := t2_separation (show a ≠ b from hab)
  obtain ⟨e₁, he₁, h₁⟩ := exists_cbox_subset (isOpen_interior.inter hU) ⟨ha, haU⟩
  obtain ⟨e₂, he₂, h₂⟩ := exists_cbox_subset (isOpen_interior.inter hV) ⟨hb, hbV⟩
  exact ⟨a, b, e₁, e₂, he₁, he₂, fun x hx => interior_subset (h₁ hx).1, fun x hx => interior_subset (h₂ hx).1,
    hUV.mono (fun x hx => (h₁ hx).2) fun x hx => (h₂ hx).2⟩

/-- `A √(n+1) + B ≤ c n` for large `n`. -/
theorem eventually_sqrt_le (A B : ℝ) {c : ℝ} (hc : 0 < c) : ∀ᶠ n : ℕ in atTop, A * Real.sqrt ((n : ℝ) + 1) + B ≤ c * n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ((c / 2 + A ^ 2 / (2 * c) + B) / (c / 2))] with n hn
  rw [div_le_iff₀ (by positivity)] at hn
  have h1 : Real.sqrt ((n : ℝ) + 1) ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
  have h2 : A ^ 2 / (2 * c) + c / 2 * Real.sqrt ((n : ℝ) + 1) ^ 2 - A * Real.sqrt ((n : ℝ) + 1) = c / 2 * (Real.sqrt ((n : ℝ) + 1) - A / c) ^ 2 := by
    field_simp; ring
  have h3 : 0 ≤ c / 2 * (Real.sqrt ((n : ℝ) + 1) - A / c) ^ 2 := by positivity
  rw [h1] at h2
  linarith

variable [NeZero d] {K : NoiseKernel d}

/-- The last band `H_{⌊t⌋,t}` is `O(√t)` on a cube, with probability near one. -/
theorem exists_band_sup (K : NoiseKernel d) (M : ℕ) (hM : 1 ≤ M) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0),
      P {ω | ∃ x ∈ cbox (0 : Space d) M, C * Real.sqrt ((⌊t⌋₊ : ℝ) + 1) < |S.H ⌊t⌋₊ t x ω|} ≤ ENNReal.ofReal η := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨L, hL, H⟩ := HigherDimLFPP.exists_bandSup_bounds (d := d) K.2
  obtain ⟨Kd, hKd, hK⟩ := sqrt_one_add_log_dyadic_le d (c := 4 * M) (by positivity)
  set Cs : ℝ := 2 * Real.sqrt (1 / 2) + HigherDimLFPP.Osc.blockConst d L (Real.sqrt d) +
    2 * Real.sqrt (Real.pi ^ 2 * (Real.sqrt (d : ℝ) ^ 2 * L) / 8) with hCs
  have hCs0 : 0 ≤ Cs := by
    have := HigherDimLFPP.Osc.blockConst_nonneg d (L := L) (Real.sqrt_nonneg (d : ℝ))
    positivity
  have hlogη : 0 ≤ Real.log (2 / η + 1) := Real.log_nonneg (by linarith [show 0 < 2 / η by positivity])
  set u₀ : ℝ := Real.sqrt (2 * Real.log (2 / η + 1)) with hu₀
  refine ⟨Cs * Kd + u₀, by positivity, fun {Ω} _ {P} S t => ?_⟩
  set n : ℕ := ⌊t⌋₊ with hn
  have hnt : (n : ℝ) ≤ t := by exact_mod_cast Nat.floor_le (zero_le (a := t))
  have hnt' : (t : ℝ) < n + 1 := by exact_mod_cast Nat.lt_floor_add_one t
  have h2 : ∀ q : ℝ, (0 : ℝ) < (2 : ℝ) ^ q := fun q => Real.rpow_pos_of_pos two_pos _
  have hlog : Real.log ((2 : ℝ) ^ (-(n : ℝ)) / (2 : ℝ) ^ (-(t : ℝ))) ≤ 1 := by
    rw [← Real.rpow_sub two_pos, Real.log_rpow two_pos]
    have h3 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
    have h4 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    nlinarith
  obtain ⟨-, -, -, h⟩ := H S.whiteNoise (h2 _) (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hnt)) (S.band_le hnt) one_pos hlog 0 hM0.le
  have harg : 2 * (M : ℝ) / (2 : ℝ) ^ (-(t : ℝ)) + 1 ≤ 4 * M * (2 : ℝ) ^ n + 1 := by
    have h3 : (2 : ℝ) ^ (t : ℝ) ≤ 2 * (2 : ℝ) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_one_add' two_pos.le (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    rw [Real.rpow_neg two_pos.le, div_inv_eq_mul]
    nlinarith
  have hl0 : 0 ≤ (d : ℝ) * Real.log (2 * (M : ℝ) / (2 : ℝ) ^ (-(t : ℝ)) + 1) :=
    mul_nonneg d.cast_nonneg (Real.log_nonneg (by linarith [show 0 < 2 * (M : ℝ) / (2 : ℝ) ^ (-(t : ℝ)) from div_pos (by positivity) (h2 _)]))
  have hmean : HigherDimLFPP.SupB.supMean d L 1 (d * Real.log (2 * (M : ℝ) / (2 : ℝ) ^ (-(t : ℝ)) + 1)) ≤ Cs * (Kd * Real.sqrt ((n : ℝ) + 1)) := by
    refine (supMean_le_sqrt hL.le zero_le_one hl0).trans (mul_le_mul_of_nonneg_left (le_trans (Real.sqrt_le_sqrt ?_) (hK n)) hCs0)
    have h3 := Real.log_le_log (by have := div_pos (mul_pos two_pos hM0) (h2 (-(t : ℝ))); linarith) harg
    linarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) d)]
  have hs1 : 1 ≤ Real.sqrt ((n : ℝ) + 1) := Real.one_le_sqrt.2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  refine (measure_mono ?_).trans ((h (u := u₀) (Real.sqrt_nonneg _)).trans (ENNReal.ofReal_le_ofReal ?_))
  · rintro ω ⟨x, hx, hlt⟩
    refine ⟨x, hx, lt_of_le_of_lt ?_ hlt⟩
    have h3 : u₀ ≤ u₀ * Real.sqrt ((n : ℝ) + 1) := le_mul_of_one_le_right (Real.sqrt_nonneg _) hs1
    linarith
  · have h3 : u₀ ^ 2 = 2 * Real.log (2 / η + 1) := Real.sq_sqrt (by positivity)
    rw [h3, show -(2 * Real.log (2 / η + 1)) / (2 * 1) = -Real.log (2 / η + 1) by ring, Real.exp_neg, Real.exp_log (by positivity),
      ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have h4 : η * (2 / η + 1) = 2 + η := by field_simp
    linarith

omit [NeZero d] in
/-- The distance in `H_n + F + G` is at most `e^{ξ m}` times the distance in `H_n` in a cube, if `|F + G| ≤ m` there. -/
theorem setDist_le_box {ξ : ℝ} (hξ : 0 ≤ ξ) {f g : C(Space d, ℝ)} {A B K₁ K₂ : Set (Space d)} {M m : ℝ} (hA : K₁ ⊆ A) (hB : K₂ ⊆ B)
    (h1 : K₁.Nonempty) (h2 : K₂.Nonempty) (hM₁ : K₁ ⊆ obox 0 M) (hM₂ : K₂ ⊆ obox 0 M) (h : ∀ x ∈ obox (0 : Space d) M, |f x - g x| ≤ m) :
    setDist (fun p => plDist ξ f p.1 p.2) A B ≤ ENNReal.ofReal (Real.exp (ξ * m) * lfppSetDist ξ g (obox 0 M) K₁ K₂) := by
  have h3 : setDist (fun p => plDist ξ f p.1 p.2) A B ≤ weightedSetDistanceIn ξ f (obox 0 M) K₁ K₂ := by
    refine le_iInf fun p => ?_
    refine (iInf₂_le_of_le p.1.1 (hA p.1.2) (iInf₂_le p.2.1 (hB p.2.2))).trans ?_
    change plDist ξ f p.1.1 p.2.1 ≤ _
    rw [plDist_eq ξ f.continuous]
    exact weightedDistanceIn_anti ξ f (subset_univ _) p.1.1 p.2.1
  refine h3.trans ((weightedSetDistanceIn_le_of_abs_le hξ h K₁ K₂).trans (le_of_eq ?_))
  rw [weightedSetDistanceIn_eq_ofReal ξ g.continuous h1 h2 fun x hx y hy =>
    HigherDimLFPP.PcwJoined.of_convex (HigherDimLFPP.DGZ.convex_obox 0 M) (hM₁ hx) (hM₂ hy), ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- **Lemma 15.4** (`lem:exp2`). -/
theorem setDist_upper_exponent (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (pin : Pinning d)
    {A B : Set (Space d)} (hA : (interior A).Nonempty) (hB : (interior B).Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun ε : ℝ => P {ω | ENNReal.ofReal (ε ^ (chi K ξ - δ)) < setDist (S.distE pin ξ ε ω) A B}) (𝓝[>] 0) (𝓝 0) := by
  have := S.isProbabilityMeasure
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨a, b, e₁, e₂, he₁, he₂, hA₁, hB₁, hdis⟩ := exists_disjoint_cubes hA hB
  have hne₁ : (cbox a e₁).Nonempty := ⟨a, fun i => by simp [he₁.le]⟩
  have hne₂ : (cbox b e₂).Nonempty := ⟨b, fun i => by simp [he₂.le]⟩
  obtain ⟨M, hM1, hM₁, hM₂, hquant⟩ := setDistQuantile_upper_box hd K hξ he₁ he₂ hdis S.isDyadicRealization
  refine tendsto_zero_of_real fun η₀ hη₀ => ?_
  set η : ℝ := min η₀ 1 / 3 with hηdef
  have hη : 0 < η := by positivity
  have hη1 : η < 1 := by have := min_le_right η₀ 1; linarith
  have hη3 : η + η + η ≤ η₀ := by have := min_le_left η₀ 1; linarith
  obtain ⟨m, hm, hGm⟩ := exists_Gp_bound S pin M hη
  obtain ⟨C, hC, hband⟩ := exists_band_sup K M hM1 hη
  obtain ⟨up, hup, hupq⟩ := hquant (1 - η) (by linarith) (by linarith)
  -- the numerical condition on `n = ⌊t⌋`
  have hnum : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ ξ * (C * Real.sqrt ((n : ℝ) + 1) + m) + up n ≤ (-(chi K ξ - δ) * n - |chi K ξ - δ|) * Real.log 2 := by
    filter_upwards [eventually_ge_atTop 1, eventually_sqrt_le (ξ * C) (ξ * m + |chi K ξ - δ| * Real.log 2) (show 0 < δ / 2 * Real.log 2 by positivity),
      hup.eventually_lt_const (show -chi K ξ < -chi K ξ + δ / 2 by linarith)] with n hn h1 h2
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_div, div_lt_iff₀ (by positivity)] at h2
    exact ⟨hn, by linarith⟩
  have hfloor : Tendsto (fun ε : ℝ => ⌊cutT ε⌋₊) (𝓝[>] 0) atTop :=
    tendsto_nat_floor_atTop.comp (NNReal.tendsto_coe_atTop.1 tendsto_cutT)
  filter_upwards [eventually_unit, hfloor.eventually hnum] with ε hε hn
  set t := cutT ε with ht
  set n : ℕ := ⌊t⌋₊ with hndef
  have hnt : (n : ℝ) ≤ t := by exact_mod_cast Nat.floor_le (zero_le (a := t))
  have hnt' : (t : ℝ) < n + 1 := by exact_mod_cast Nat.lt_floor_add_one t
  set D : Ω → ℝ := fun ω => lfppSetDist ξ (fun x => S.H 0 n x ω) (obox 0 M) (cbox a e₁) (cbox b e₂) with hD
  have hDm : Measurable D := measurable_lfppSetDist (S.continuous_H n.cast_nonneg) (S.measurable_H n.cast_nonneg) (HigherDimLFPP.DGZ.isOpen_obox 0 M)
    (HigherDimLFPP.DGZ.convex_obox 0 M).isPreconnected hM₁ hM₂ ξ
  have hDpos : ∀ ω, 0 < D ω := fun ω => lfppSetDist_pos (S.continuous_H n.cast_nonneg ω) (isCompact_cbox a e₁) hne₁ (HigherDimLFPP.DGZ.isClosed_cbox b e₂) hne₂ hdis
    (fun x hx y hy => HigherDimLFPP.PcwJoined.of_convex (HigherDimLFPP.DGZ.convex_obox 0 M) (hM₁ hx) (hM₂ hy))
  -- the quantile of order `1 - η`
  have hu0 : 0 < ENNReal.ofReal (1 - η) := ENNReal.ofReal_pos.2 (by linarith)
  have hu1 : ENNReal.ofReal (1 - η) < 1 := ENNReal.ofReal_lt_one.2 (by linarith)
  have hE₃ : P {ω | Real.exp (up n) < D ω} ≤ ENNReal.ofReal η := by
    have h1 := (LQGMetric.le_measure_Iic_iff_lowerQuantile_le (μ := P.map D) hu0 hu1).2 le_rfl
    have hq0 := HigherDimLFPP.Conc.lowerQuantile_map_pos (P := P) hDm.aemeasurable (ae_of_all _ hDpos) hu0 hu1
    rw [Measure.map_apply hDm measurableSet_Iic] at h1
    have h2 : LQGMetric.lowerQuantile (P.map D) (ENNReal.ofReal (1 - η)) ≤ Real.exp (up n) := (Real.log_le_iff_le_exp hq0).1 (hupq n hn.1)
    have h3 : {ω | Real.exp (up n) < D ω} ⊆ (D ⁻¹' Iic (LQGMetric.lowerQuantile (P.map D) (ENNReal.ofReal (1 - η))))ᶜ := fun ω hω hω' =>
      absurd (hω : _ < _) (not_lt.2 (le_trans hω' h2))
    refine (measure_mono h3).trans ?_
    rw [prob_compl_eq_one_sub (hDm measurableSet_Iic), tsub_le_iff_right]
    calc (1 : ℝ≥0∞) = ENNReal.ofReal η + ENNReal.ofReal (1 - η) := by
          rw [← ENNReal.ofReal_add hη.le (by linarith), add_sub_cancel, ENNReal.ofReal_one]
      _ ≤ _ := add_le_add le_rfl h1
  have hN : P {ω | ¬ ∀ x, S.H 0 t x ω = S.H 0 n x ω + S.H n t x ω} = 0 := ae_iff.1 (ae_band_add S n.cast_nonneg hnt)
  have hsub : {ω | ENNReal.ofReal (ε ^ (chi K ξ - δ)) < setDist (S.distE pin ξ ε ω) A B} ⊆
      {ω | ¬ ∀ x, S.H 0 t x ω = S.H 0 n x ω + S.H n t x ω} ∪ ({ω | ∃ x ∈ cbox (0 : Space d) M, m < |S.Gp pin ω x|} ∪
        ({ω | ∃ x ∈ cbox (0 : Space d) M, C * Real.sqrt ((n : ℝ) + 1) < |S.H n t x ω|} ∪ {ω | Real.exp (up n) < D ω})) := by
    intro ω hω
    by_contra hno
    simp only [mem_union, not_or] at hno
    obtain ⟨h1, h2, h3, h4⟩ := hno
    have h1' := not_not.1 h1
    simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at h2 h3 h4
    have h5 : setDist (S.distE pin ξ ε ω) A B ≤ ENNReal.ofReal (Real.exp (ξ * (C * Real.sqrt ((n : ℝ) + 1) + m)) * D ω) := by
      refine setDist_le_box (g := ⟨fun x => S.H 0 n x ω, S.continuous_H n.cast_nonneg ω⟩) hξ.le hA₁ hB₁ hne₁ hne₂ hM₁ hM₂ fun x hx => ?_
      have hx' := HigherDimLFPP.DGZ.obox_subset_cbox _ _ hx
      have e : S.hcut pin ε ω x - S.H 0 n x ω = S.H n t x ω + S.Gp pin ω x := by
        change S.H 0 t x ω + S.Gp pin ω x - S.H 0 n x ω = _
        rw [h1' x]; ring
      change |S.hcut pin ε ω x - S.H 0 n x ω| ≤ _
      rw [e]
      exact (abs_add_le _ _).trans (add_le_add (h3 x hx') (h2 x hx'))
    refine absurd (hω : _ < _) (not_lt.2 (h5.trans (ENNReal.ofReal_le_ofReal ?_)))
    refine (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le).trans ?_
    rw [rpow_eq_cutT hε.1 hε.2, ← ht, ← Real.exp_add, Real.rpow_def_of_pos two_pos]
    refine Real.exp_le_exp.2 (hn.2.trans ?_)
    have h6 : (chi K ξ - δ) * (t - n) ≤ |chi K ξ - δ| * 1 := mul_le_mul (le_abs_self _) (by linarith) (by linarith) (abs_nonneg _)
    rw [mul_comm (Real.log 2)]
    exact mul_le_mul_of_nonneg_right (by linarith) hlog2.le
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [hN, zero_add]
  refine (measure_union_le _ _).trans ((add_le_add hGm ((measure_union_le _ _).trans (add_le_add (hband S t) hE₃))).trans ?_)
  rw [← ENNReal.ofReal_add hη.le hη.le, ← ENNReal.ofReal_add hη.le (by positivity), ← add_assoc]
  exact ENNReal.ofReal_le_ofReal hη3

end NonposCharge.Proofs
