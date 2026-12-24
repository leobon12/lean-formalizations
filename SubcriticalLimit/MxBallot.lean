import SubcriticalLimit.MxWalk

/-! # The ballot estimate, for Lemma 2.2

* `ballot_window`: `P[S_k ≤ 2A (k ≤ n), |S_n| ≤ A] ≤ 1920 A³ n^{-3/2}`: the first third, the reversed last third and the sum over the middle are independent
* `bridge_below`: `P[S_k - (k/n) S_n ≤ A (k ≤ n)] ≤ 7680 A³ / n`
* `line_ballot`: `P[S_k ≤ qk + L (k ≤ n), S_n > qn - l] ≤ 7680 (L+l)⁴ n^{-3/2} e^{-q²n/2 + ql}` -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge NonposCharge.Proofs
open scoped ENNReal NNReal RealInnerProductSpace

namespace SubcriticalLimit.Mx

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}

/-- An independent Gaussian variable makes every window improbable. -/
theorem smear {E : Type*} [MeasurableSpace E] (hW : IsWhiteNoise P W) {Y : Ω → E} (hY : Measurable Y) (f : WhiteNoiseIndex d)
    (hi : IndepFun Y (W f) P) {v : ℝ} (hv : 0 < v) (hf : ‖f‖ ^ 2 = v) {B : Set E} (hB : MeasurableSet B) {g : E → ℝ} (hg : Measurable g) {A : ℝ} (hA : 0 ≤ A) :
    P.real {ω | Y ω ∈ B ∧ |g (Y ω) + W f ω| ≤ A} ≤ P.real {ω | Y ω ∈ B} * (2 * A / √v) := by
  have := hW.isProbabilityMeasure
  have hl := hW.hasLaw_single f
  rw [hf] at hl
  have hm : MeasurableSet {p : E × ℝ | p.1 ∈ B ∧ |g p.1 + p.2| ≤ A} :=
    (measurable_fst hB).inter (measurableSet_le ((hg.comp measurable_fst).add measurable_snd).abs (measurable_const (a := A)))
  have hj := (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable (hW.measurable f).aemeasurable).1 hi
  have h1 : P {ω | Y ω ∈ B ∧ |g (Y ω) + W f ω| ≤ A} ≤ P {ω | Y ω ∈ B} * ENNReal.ofReal (2 * A / √v) := by
    have e : {ω | Y ω ∈ B ∧ |g (Y ω) + W f ω| ≤ A} = (fun ω => (Y ω, W f ω)) ⁻¹' {p : E × ℝ | p.1 ∈ B ∧ |g p.1 + p.2| ≤ A} := rfl
    rw [e, ← Measure.map_apply (hY.prodMk (hW.measurable f)) hm, hj, hl.map_eq, Measure.prod_apply hm]
    calc _ ≤ ∫⁻ y, B.indicator (fun _ => ENNReal.ofReal (2 * A / √v)) y ∂(P.map Y) := by
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ B
          · rw [indicator_of_mem hy]
            refine (measure_mono (t := Icc (-A - g y) (A - g y)) fun x hx => ?_).trans ((gauss_Icc_le' hv (by linarith)).trans_eq (by congr 2; ring))
            have := abs_le.1 hx.2
            exact ⟨by linarith [this.1], by linarith [this.2]⟩
          · rw [indicator_of_notMem hy, nonpos_iff_eq_zero]
            convert measure_empty (μ := gaussianReal 0 v.toNNReal)
            ext x; exact ⟨fun h => hy h.1, fun h => h.elim⟩
      _ = _ := by
          rw [lintegral_indicator hB, setLIntegral_const, Measure.map_apply hY hB, mul_comm]; rfl
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2

variable {s : ℕ → WhiteNoiseIndex d} {n : ℕ}

theorem IsWalk.mono {m : ℕ} (hs : IsWalk s n) (h : m ≤ n) : IsWalk s m := fun j hj k hk => hs j (hj.trans h) k (hk.trans h)

/-- the walk seen from its end -/
theorem IsWalk.reverse (hs : IsWalk s n) : IsWalk (fun k => s (n - k) - s n) n := fun j hj k hk => by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, hs _ (Nat.sub_le _ _) _ (Nat.sub_le _ _), hs _ (Nat.sub_le _ _) _ le_rfl, hs _ le_rfl _ (Nat.sub_le _ _),
    hs _ le_rfl _ le_rfl, min_self, min_eq_left (Nat.sub_le n j), min_eq_right (Nat.sub_le n k), Nat.cast_sub hk, Nat.cast_sub hj]
  rcases le_total j k with h | h
  · rw [min_eq_right (Nat.sub_le_sub_left h n), min_eq_left h, Nat.cast_sub hk]; ring
  · rw [min_eq_left (Nat.sub_le_sub_left h n), min_eq_right h, Nat.cast_sub hj]; ring

theorem ballot_window (hW : IsWhiteNoise P W) (hs : IsWalk s n) (hn : 3 ≤ n) {A : ℝ} (hA : 2 ≤ A) (hAn : 2 * Real.log n ≤ A) :
    P.real {ω | (∀ k ≤ n, W (s k) ω ≤ 2 * A) ∧ |W (s n) ω| ≤ A} ≤ 1920 * A ^ 3 / (n * √n) := by
  have := hW.isProbabilityMeasure
  obtain ⟨m, hm⟩ : ∃ m, m = n / 3 := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hm3 : 3 * m ≤ n := by omega
  have hm5 : n ≤ 5 * m := by omega
  have hmn : m ≤ n := by omega
  have hnm : n - m ≤ n := Nat.sub_le _ _
  have hA0 : 0 ≤ A := by linarith
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm1
  have hlogm : 2 * Real.log m ≤ A := le_trans (by gcongr) hAn
  set r : ℕ → WhiteNoiseIndex d := fun k => s (n - k) - s n with hr
  have hrw : IsWalk r n := hs.reverse
  have h1 := walk_below' hW (hs.mono hmn) hm1 (by linarith : 0 ≤ 2 * A) hA hlogm
  have h3 := walk_below' hW (hrw.mono hmn) hm1 (by linarith : 0 ≤ 3 * A) hA hlogm
  -- first and last third are independent
  have hi13 := hW.indepFun_of_inner_eq_zero (fun j : {j // j ≤ m} => s j) (fun j : {j // j ≤ m} => r j) fun j k => by
    have hj := j.2; have hk := k.2
    rw [hr, inner_sub_right, hs _ (hj.trans hmn) _ (Nat.sub_le _ _), hs _ (hj.trans hmn) _ le_rfl, min_eq_left (by omega), min_eq_left (by omega), sub_self]
  have hB : ∀ L : ℝ, MeasurableSet {y : {j // j ≤ m} → ℝ | ∀ j, y j ≤ L} := fun L =>
    (MeasurableSet.iInter fun j => measurableSet_le (measurable_pi_apply j) (measurable_const (a := L))).congr (by ext ω; simp)
  have h13 : P.real {ω | (∀ k ≤ m, W (s k) ω ≤ 2 * A) ∧ ∀ k ≤ m, W (r k) ω ≤ 3 * A} =
      P.real {ω | ∀ k ≤ m, W (s k) ω ≤ 2 * A} * P.real {ω | ∀ k ≤ m, W (r k) ω ≤ 3 * A} := by
    have h := hi13.measure_inter_preimage_eq_mul _ _ (hB (2 * A)) (hB (3 * A))
    have e : ∀ (f : ℕ → WhiteNoiseIndex d) (L : ℝ), (fun ω (j : {j // j ≤ m}) => W (f j) ω) ⁻¹' {y | ∀ j, y j ≤ L} = {ω | ∀ k ≤ m, W (f k) ω ≤ L} := fun f L => by
      ext ω; exact ⟨fun h k hk => h ⟨k, hk⟩, fun h j => h j j.2⟩
    rw [e, e] at h
    rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]; exact congrArg _ h
  -- the middle
  let F : Bool × {j // j ≤ m} → WhiteNoiseIndex d := fun p => if p.1 then s p.2 else r p.2
  have hi2 := hW.indepFun_of_inner_eq_zero F (fun _ : Unit => s (n - m) - s m) fun p _ => by
    obtain ⟨b, j, hj⟩ := p
    cases b
    · change ⟪s (n - j) - s n, s (n - m) - s m⟫ = 0
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hs _ (Nat.sub_le _ _) _ hnm, hs _ (Nat.sub_le _ _) _ hmn, hs _ le_rfl _ hnm, hs _ le_rfl _ hmn,
        min_eq_right (by omega), min_eq_right (by omega), min_eq_right (by omega), min_eq_right (by omega), sub_self]
    · change ⟪s j, s (n - m) - s m⟫ = 0
      rw [inner_sub_right, hs _ (hj.trans hmn) _ hnm, hs _ (hj.trans hmn) _ hmn, min_eq_left (by omega), min_eq_left hj, sub_self]
  have hi2' : IndepFun (fun ω p => W (F p) ω) (W (s (n - m) - s m)) P := hi2.comp measurable_id (measurable_pi_apply ())
  have hv : ‖s (n - m) - s m‖ ^ 2 = (n : ℝ) - 2 * m := by
    rw [norm_sub_sq_real, hs.norm_sq hnm, hs.norm_sq hmn, hs _ hnm _ hmn, min_eq_right (by omega), Nat.cast_sub hmn]; ring
  have hvm : (m : ℝ) ≤ (n : ℝ) - 2 * m := by
    have : (3 : ℝ) * m ≤ n := by exact_mod_cast hm3
    linarith
  have hB2 : MeasurableSet {y : Bool × {j // j ≤ m} → ℝ | (∀ j, y (true, j) ≤ 2 * A) ∧ ∀ j, y (false, j) ≤ 3 * A} :=
    MeasurableSet.inter ((MeasurableSet.iInter fun j => measurableSet_le (measurable_pi_apply (true, j)) (measurable_const (a := 2 * A))).congr (by ext ω; simp only [mem_iInter]; exact Iff.rfl))
      ((MeasurableSet.iInter fun j => measurableSet_le (measurable_pi_apply (false, j)) (measurable_const (a := 3 * A))).congr (by ext ω; simp only [mem_iInter]; exact Iff.rfl))
  have h2 := smear hW (measurable_pi_iff.2 fun p => hW.measurable (F p)) _ hi2' (hmR.trans_le hvm) hv hB2
    (g := fun y => y (true, ⟨m, le_rfl⟩) - y (false, ⟨m, le_rfl⟩)) ((measurable_pi_apply _).sub (measurable_pi_apply _)) hA0
  have e2 : {ω | (fun p => W (F p) ω) ∈ {y : Bool × {j // j ≤ m} → ℝ | (∀ j, y (true, j) ≤ 2 * A) ∧ ∀ j, y (false, j) ≤ 3 * A}} =
      {ω | (∀ k ≤ m, W (s k) ω ≤ 2 * A) ∧ ∀ k ≤ m, W (r k) ω ≤ 3 * A} := by
    ext ω
    exact and_congr ⟨fun h k hk => h ⟨k, hk⟩, fun h j => h j j.2⟩ ⟨fun h k hk => h ⟨k, hk⟩, fun h j => h j j.2⟩
  rw [e2, h13] at h2
  -- assembly
  have hsub : ∀ᵐ ω ∂P, ω ∈ {ω | (∀ k ≤ n, W (s k) ω ≤ 2 * A) ∧ |W (s n) ω| ≤ A} →
      ω ∈ {ω | (fun p => W (F p) ω) ∈ {y : Bool × {j // j ≤ m} → ℝ | (∀ j, y (true, j) ≤ 2 * A) ∧ ∀ j, y (false, j) ≤ 3 * A} ∧
        |(fun y : Bool × {j // j ≤ m} → ℝ => y (true, ⟨m, le_rfl⟩) - y (false, ⟨m, le_rfl⟩)) (fun p => W (F p) ω) + W (s (n - m) - s m) ω| ≤ A} := by
    filter_upwards [ae_all_iff.2 fun k => hW.sub_ae (s (n - k)) (s n), hW.sub_ae (s (n - m)) (s m)] with ω a1 a2 ⟨b1, b2⟩
    refine ⟨⟨fun j => b1 j (j.2.trans hmn), fun j => ?_⟩, ?_⟩
    · change W (s (n - j) - s n) ω ≤ _
      rw [a1]; linarith [b1 (n - j) (Nat.sub_le _ _), (abs_le.1 b2).1]
    · change |W (s m) ω - W (s (n - m) - s n) ω + W (s (n - m) - s m) ω| ≤ A
      rw [a1, a2]; convert b2 using 2; ring
  refine (real_le_of_ae hsub).trans (h2.trans ?_)
  have hsm : 0 < √(m : ℝ) := Real.sqrt_pos.2 hmR
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnR
  have h5 : (n : ℝ) ≤ 5 * m := by exact_mod_cast hm5
  have h6 : √(n : ℝ) ≤ 12 / 5 * √m := by
    rw [show (12 / 5 : ℝ) * √m = √((12 / 5) ^ 2 * m) by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  calc _ ≤ (2 * (2 * A) + 4 * A) / √m * ((2 * (3 * A) + 4 * A) / √m) * (2 * A / √m) := by
        gcongr
    _ = 160 * A ^ 3 / (m * √m) := by
        rw [show (m : ℝ) * √m = √m * √m * √m by rw [Real.mul_self_sqrt hmR.le]]; field_simp; ring
    _ ≤ 1920 * A ^ 3 / (n * √n) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h7 : (n : ℝ) * √n ≤ 12 * (m * √m) := by
          calc (n : ℝ) * √n ≤ 5 * m * (12 / 5 * √m) := by gcongr
            _ = _ := by ring
        nlinarith [mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 160 * A ^ 3)]

theorem bridge_indep (hW : IsWhiteNoise P W) (hs : IsWalk s n) (hn : 1 ≤ n) :
    IndepFun (fun ω (j : {j // j ≤ n}) => W (s j - ((j : ℕ) / n : ℝ) • s n) ω) (W (s n)) P := by
  have h := hW.indepFun_of_inner_eq_zero (fun j : {j // j ≤ n} => s j - ((j : ℕ) / n : ℝ) • s n) (fun _ : Unit => s n) fun j _ => by
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [inner_sub_left, real_inner_smul_left, hs _ j.2 _ le_rfl, hs _ le_rfl _ le_rfl, min_self, min_eq_left j.2, div_mul_cancel₀ _ hnR, sub_self]
  exact h.comp measurable_id (measurable_pi_apply ())

theorem bridge_inter (hW : IsWhiteNoise P W) (hs : IsWalk s n) (hn : 1 ≤ n) (A : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    P.real {ω | (∀ k ≤ n, W (s k - ((k : ℕ) / n : ℝ) • s n) ω ≤ A) ∧ W (s n) ω ∈ B} =
      P.real {ω | ∀ k ≤ n, W (s k - ((k : ℕ) / n : ℝ) • s n) ω ≤ A} * P.real {ω | W (s n) ω ∈ B} := by
  have hA : MeasurableSet {y : {j // j ≤ n} → ℝ | ∀ j, y j ≤ A} :=
    (MeasurableSet.iInter fun j => measurableSet_le (measurable_pi_apply j) (measurable_const (a := A))).congr (by ext ω; simp)
  have h := (bridge_indep hW hs hn).measure_inter_preimage_eq_mul _ _ hA hB
  have e : (fun ω (j : {j // j ≤ n}) => W (s j - ((j : ℕ) / n : ℝ) • s n) ω) ⁻¹' {y | ∀ j, y j ≤ A} = {ω | ∀ k ≤ n, W (s k - ((k : ℕ) / n : ℝ) • s n) ω ≤ A} := by
    ext ω; exact ⟨fun h k hk => h ⟨k, hk⟩, fun h j => h j j.2⟩
  rw [e] at h
  rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]; exact congrArg _ h

theorem ae_bridge (hW : IsWhiteNoise P W) (s : ℕ → WhiteNoiseIndex d) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, W (s k - ((k : ℕ) / n : ℝ) • s n) ω = W (s k) ω - (k / n : ℝ) * W (s n) ω := by
  filter_upwards [ae_all_iff.2 fun k : ℕ => hW.sub_ae (s k) ((k / n : ℝ) • s n), ae_all_iff.2 fun k : ℕ => hW.smul_ae (k / n : ℝ) (s n)] with ω h1 h2 k
  rw [h1, h2]

theorem bridge_below (hW : IsWhiteNoise P W) (hs : IsWalk s n) (hn : 3 ≤ n) {A : ℝ} (hA : 2 ≤ A) (hAn : 2 * Real.log n ≤ A) :
    P.real {ω | ∀ k ≤ n, W (s k - ((k : ℕ) / n : ℝ) • s n) ω ≤ A} ≤ 7680 * A ^ 3 / n := by
  have := hW.isProbabilityMeasure
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnR
  have h1 := bridge_inter hW hs (by omega) A (B := Icc (-1) 1) measurableSet_Icc
  have h2 : 1 / (4 * √n) ≤ P.real {ω | W (s n) ω ∈ Icc (-1 : ℝ) 1} := by
    have hl := hW.hasLaw_single (s n)
    rw [hs.norm_sq le_rfl] at hl
    have h := gauss_Icc_ge (v := (n : ℝ)) (Nat.one_le_cast.2 (by omega))
    rw [← hl.map_eq, Measure.map_apply (hW.measurable _) measurableSet_Icc] at h
    have h' := ENNReal.toReal_mono (measure_ne_top _ _) h
    rwa [ENNReal.toReal_ofReal (by positivity)] at h'
  have h3 : P.real {ω | (∀ k ≤ n, W (s k - ((k : ℕ) / n : ℝ) • s n) ω ≤ A) ∧ W (s n) ω ∈ Icc (-1 : ℝ) 1} ≤ 1920 * A ^ 3 / (n * √n) := by
    refine (real_le_of_ae ?_).trans (ballot_window hW hs hn hA hAn)
    filter_upwards [ae_bridge hW s n] with ω a ⟨b1, b2⟩
    have b3 : |W (s n) ω| ≤ 1 := abs_le.2 b2
    refine ⟨fun k hk => ?_, by linarith⟩
    have b4 := b1 k hk
    rw [a] at b4
    have b5 : (k / n : ℝ) ≤ 1 := (div_le_one hnR).2 (Nat.cast_le.2 hk)
    have b6 : (k / n : ℝ) * W (s n) ω ≤ 1 := (le_abs_self _).trans (by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k / n)]
      exact (mul_le_mul b5 b3 (abs_nonneg _) zero_le_one).trans (one_mul 1).le)
    linarith
  rw [h1] at h3
  set p := P.real {ω | ∀ k ≤ n, W (s k - ((k : ℕ) / n : ℝ) • s n) ω ≤ A}
  have hp : 0 ≤ p := measureReal_nonneg
  have h4 := (mul_le_mul_of_nonneg_left h2 hp).trans h3
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)] at h4
  rw [le_div_iff₀ hnR]
  have h5 : (p * n) * √n ≤ (7680 * A ^ 3) * √n := by linarith
  exact le_of_mul_le_mul_right h5 hsn

/-- **The ballot estimate** below the line `q k + L`, ending above `q n - l`. -/
theorem line_ballot (hW : IsWhiteNoise P W) (hs : IsWalk s n) (hn : 3 ≤ n) {q L l : ℝ} (hq : 0 ≤ q) (hl : 0 ≤ l) (hA : 2 ≤ L + l) (hAn : 2 * Real.log n ≤ L + l) :
    P.real {ω | (∀ k ≤ n, W (s k) ω ≤ q * k + L) ∧ q * n - l < W (s n) ω} ≤
      7680 * (L + l) ^ 4 / (n * √n) * Real.exp (-(q ^ 2 / 2) * n + q * l) := by
  have := hW.isProbabilityMeasure
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnR
  have h1 := bridge_inter hW hs (by omega) (L + l) (B := Icc (q * n - l) (q * n + L)) measurableSet_Icc
  have h2 := bridge_below hW hs hn hA hAn
  have h3 : P.real {ω | W (s n) ω ∈ Icc (q * n - l) (q * n + L)} ≤ (L + l) / √n * Real.exp (-(q ^ 2 / 2) * n + q * l) := by
    have hlw := hW.hasLaw_single (s n)
    rw [hs.norm_sq le_rfl] at hlw
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    have h := gauss_Icc_le hnR (a := q * n - l) (b := q * n + L) (D := Real.exp (-(q ^ 2 / 2) * n + q * l)) (by linarith) fun x hx => by
      refine Real.exp_le_exp.2 ?_
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (x - q * n), mul_nonneg (mul_nonneg hq hnR.le) (by linarith [hx.1] : 0 ≤ x - q * n + l)]
    rw [show q * n + L - (q * n - l) = L + l by ring] at h
    rwa [← hlw.map_eq, Measure.map_apply (hW.measurable _) measurableSet_Icc] at h
  refine (real_le_of_ae ?_).trans (h1.trans_le ((mul_le_mul h2 h3 measureReal_nonneg (by positivity)).trans_eq ?_))
  · filter_upwards [ae_bridge hW s n] with ω a ⟨b1, b2⟩
    refine ⟨fun k hk => ?_, b2.le, b1 n le_rfl⟩
    rw [a]
    have b5 : (k / n : ℝ) ≤ 1 := (div_le_one hnR).2 (Nat.cast_le.2 hk)
    have b6 : (0 : ℝ) ≤ k / n := by positivity
    have b7 := mul_le_mul_of_nonneg_left b2.le b6
    have b8 : (k / n : ℝ) * (q * n - l) = q * k - k / n * l := by field_simp
    have b9 := mul_le_mul_of_nonneg_right b5 hl
    linarith [b1 k hk]
  · field_simp

end SubcriticalLimit.Mx
