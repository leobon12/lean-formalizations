import GMCTilings.Forgetting.Forget
import GMCTilings.Field.RadialLaw
import GMCTilings.Field.ConeInput

/-!
# The conditional future of `S` (Lemma 2.G)

For two-sided Brownian motion `ω` and `R ≥ 0`, the path stopped at `R`, `pa = stopAt R ω`, and the increments after `R`, `y = futAt R ω`, are independent, `ω = glue R pa y`, and
`y` is a Brownian motion. The future of `S_d(ω)` is an explicit function of `(pa, y)`: `maPath_glue`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal

namespace GMCTilings.Forgetting

variable {d : ℕ}

/-- The path stopped at `R`. -/
def stopAt (R : ℝ) (ω : C(ℝ, ℝ)) : C(ℝ, ℝ) := ⟨fun t => ω (min t R), by fun_prop⟩

/-- The increments after `R`, flat on `(-∞, 0]`. -/
def futAt (R : ℝ) (ω : C(ℝ, ℝ)) : C(ℝ, ℝ) := ⟨fun t => ω (R + max t 0) - ω R, by fun_prop⟩

/-- `pa` followed by `y` after time `R`. -/
def glue (R : ℝ) (pa y : C(ℝ, ℝ)) : C(ℝ, ℝ) := ⟨fun t => pa t + y (t - R), by fun_prop⟩

lemma measurable_stopAt (R : ℝ) : Measurable (stopAt R) :=
  ContinuousMap.measurable_iff_eval.2 fun _ => ContinuousMap.measurable_eval _

lemma measurable_futAt (R : ℝ) : Measurable (futAt R) :=
  ContinuousMap.measurable_iff_eval.2 fun _ => (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)

lemma measurable_glue (R : ℝ) : Measurable fun p : C(ℝ, ℝ) × C(ℝ, ℝ) => glue R p.1 p.2 :=
  ContinuousMap.measurable_iff_eval.2 fun t =>
    ((ContinuousMap.measurable_eval t).comp measurable_fst).add ((ContinuousMap.measurable_eval _).comp measurable_snd)

lemma glue_stopAt_futAt (R : ℝ) (ω : C(ℝ, ℝ)) : glue R (stopAt R ω) (futAt R ω) = ω := by
  ext t
  show ω (min t R) + (ω (R + max (t - R) 0) - ω R) = ω t
  rcases le_total t R with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]
    simp
  · rw [min_eq_right h, max_eq_left (by linarith)]
    rw [show R + (t - R) = t by ring]
    ring

/-- The stopped paths. -/
def IsStopped (R : ℝ) (pa : C(ℝ, ℝ)) : Prop := ∀ t, R ≤ t → pa t = pa R

/-- The paths starting after `0`. -/
def IsFlat (y : C(ℝ, ℝ)) : Prop := ∀ t, t ≤ 0 → y t = 0

lemma isStopped_stopAt (R : ℝ) (ω : C(ℝ, ℝ)) : IsStopped R (stopAt R ω) := fun t ht => by
  show ω (min t R) = ω (min R R)
  rw [min_eq_right ht, min_self]

lemma isFlat_futAt (R : ℝ) (ω : C(ℝ, ℝ)) : IsFlat (futAt R ω) := fun t ht => by
  show ω (R + max t 0) - ω R = 0
  rw [max_eq_right ht, add_zero, sub_self]

lemma measurableSet_isStopped (R : ℝ) : MeasurableSet {pa | IsStopped R pa} := by
  have : {pa : C(ℝ, ℝ) | IsStopped R pa} = ⋂ t : ℝ, ⋂ _ : R ≤ t, {pa | pa t = pa R} := by
    ext pa; simp [IsStopped]
  rw [this]
  refine IsClosed.measurableSet (isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_eq ?_ ?_)
  · exact continuous_eval_const t
  · exact continuous_eval_const R

lemma measurableSet_isFlat : MeasurableSet {y | IsFlat y} := by
  have : {y : C(ℝ, ℝ) | IsFlat y} = ⋂ t : ℝ, ⋂ _ : t ≤ 0, {y | y t = 0} := by
    ext y; simp [IsFlat]
  rw [this]
  refine IsClosed.measurableSet (isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_eq ?_ continuous_const)
  exact continuous_eval_const t

lemma stopAt_glue {R : ℝ} {pa y : C(ℝ, ℝ)} (hpa : IsStopped R pa) (hy : IsFlat y) : stopAt R (glue R pa y) = pa := by
  ext t
  show pa (min t R) + y (min t R - R) = pa t
  rw [hy _ (by linarith [min_le_right t R]), add_zero]
  rcases le_total t R with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, hpa t h]

lemma futAt_glue {R : ℝ} {pa y : C(ℝ, ℝ)} (hpa : IsStopped R pa) (hy : IsFlat y) : futAt R (glue R pa y) = y := by
  ext t
  show (pa (R + max t 0) + y (R + max t 0 - R)) - (pa R + y (R - R)) = y t
  rw [hpa _ (by linarith [le_max_right t 0]), sub_self, hy 0 le_rfl, add_zero, add_sub_cancel_left]
  rw [show R + max t 0 - R = max t 0 by ring]
  rcases le_total t 0 with h | h
  · rw [max_eq_right h, hy t h, hy 0 le_rfl]
  · rw [max_eq_left h]

/-! ### Polynomial growth -/

lemma polyGrowth_comp_contraction {ω : ℝ → ℝ} (h : PolyGrowth ω) {g : ℝ → ℝ} {a : ℝ} (hg : ∀ t, |g t| ≤ |a| + |t|) :
    PolyGrowth fun t => ω (g t) := by
  obtain ⟨C, N, hC⟩ := h
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hC 0)
    simpa using this
  refine ⟨C * (1 + |a|) ^ N, N, fun t => (hC _).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ N) hC0
  have := hg t
  nlinarith [abs_nonneg a, abs_nonneg t]

lemma polyGrowth_stopAt {ω : C(ℝ, ℝ)} (h : PolyGrowth ω) (R : ℝ) : PolyGrowth (stopAt R ω) := by
  refine polyGrowth_comp_contraction (a := R) h fun t => ?_
  rcases le_total t R with h | h
  · rw [min_eq_left h]; linarith [abs_nonneg R]
  · rw [min_eq_right h]; linarith [abs_nonneg t]

lemma polyGrowth_sub {ω ω' : ℝ → ℝ} (h : PolyGrowth ω) (h' : PolyGrowth ω') : PolyGrowth fun t => ω t - ω' t := by
  obtain ⟨C, N, hC⟩ := h
  obtain ⟨C', N', hC'⟩ := h'
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hC 0)
    simpa using this
  have hC0' : 0 ≤ C' := by
    have := (abs_nonneg _).trans (hC' 0)
    simpa using this
  refine ⟨C + C', N + N', fun t => ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
  have h2 : (1 + |t|) ^ N ≤ (1 + |t|) ^ (N + N') := pow_le_pow_right₀ h1 (by omega)
  have h3 : (1 + |t|) ^ N' ≤ (1 + |t|) ^ (N + N') := pow_le_pow_right₀ h1 (by omega)
  have := abs_sub (ω t) (ω' t)
  have h4 := (hC t).trans (mul_le_mul_of_nonneg_left h2 hC0)
  have h5 := (hC' t).trans (mul_le_mul_of_nonneg_left h3 hC0')
  linarith

lemma polyGrowth_add {ω ω' : ℝ → ℝ} (h : PolyGrowth ω) (h' : PolyGrowth ω') : PolyGrowth fun t => ω t + ω' t := by
  have hneg : PolyGrowth fun t => -ω' t := by
    obtain ⟨C, N, hC⟩ := h'
    exact ⟨C, N, fun t => by rw [abs_neg]; exact hC t⟩
  have := polyGrowth_sub h hneg
  simpa using this

lemma polyGrowth_const (c : ℝ) : PolyGrowth fun _ => c := ⟨|c|, 0, fun t => by simp⟩

lemma polyGrowth_futAt {ω : C(ℝ, ℝ)} (h : PolyGrowth ω) (R : ℝ) : PolyGrowth (futAt R ω) := by
  have h1 : PolyGrowth fun t => ω (R + max t 0) := by
    refine polyGrowth_comp_contraction (a := R) h fun t => (abs_add_le _ _).trans ?_
    refine add_le_add le_rfl ?_
    rcases le_total t 0 with h | h
    · rw [max_eq_right h, abs_zero]; exact abs_nonneg t
    · rw [max_eq_left h]
  exact polyGrowth_sub h1 (polyGrowth_const _)

lemma polyGrowth_glue {pa y : C(ℝ, ℝ)} (hpa : PolyGrowth pa) (hy : PolyGrowth y) (R : ℝ) : PolyGrowth (glue R pa y) := by
  refine polyGrowth_add hpa (polyGrowth_comp_contraction (a := R) hy fun t => ?_)
  have := abs_sub t R
  linarith

/-! ### The law -/

section Law

variable {Ω : Type*} [MeasurableSpace Ω] {B : Ω → C(ℝ, ℝ)} {P : Measure Ω}

theorem isFutBM_futAt (hB : IsBMPath B P) (R : ℝ) : IsFutBM (fun ω => futAt R (B ω)) P where
  measurable := (measurable_futAt R).comp hB.measurable
  gaussian := by
    refine isGaussianProcess_finsetSum hB.gaussian (ι := Bool) (fun _ => Finset.univ)
      (fun _ b => if b then 1 else -1) (fun t b => if b then R + max t 0 else R) (fun t ω => ?_)
    simp [futAt, sub_eq_add_neg]
  centered t := by
    have := hB.isProbabilityMeasure
    have hI : ∀ a, Integrable (fun ω => B ω a) P := fun a => (hB.memLp_eval a).integrable one_le_two
    show ∫ ω, B ω (R + max t 0) - B ω R ∂P = 0
    rw [integral_sub (hI _) (hI _), hB.centered, hB.centered, sub_zero]
  cov s t := by
    have h := hB.covariance_incr (R + max s 0) R (R + max t 0) R
    have h0 : ∀ x : ℝ, 0 ≤ max x 0 := fun x => le_max_right _ _
    show cov[fun ω => B ω (R + max s 0) - B ω R, fun ω => B ω (R + max t 0) - B ω R; P] = _
    rw [h]
    have e1 : |R + max s 0 - R| = max s 0 := by rw [add_sub_cancel_left, abs_of_nonneg (h0 s)]
    have e2 : |R - (R + max t 0)| = max t 0 := by rw [sub_add_cancel_left, abs_neg, abs_of_nonneg (h0 t)]
    have e3 : |R + max s 0 - (R + max t 0)| = |max s 0 - max t 0| := by rw [add_sub_add_left_eq_sub]
    rw [e1, e2, e3, sub_self, abs_zero]
    rcases le_total (max s 0) (max t 0) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  polyGrowth := by
    filter_upwards [hB.ae_polyGrowth] with ω hω using polyGrowth_futAt hω R

omit [MeasurableSpace Ω] in
lemma comap_le_comap_coord (Z : Ω → C(ℝ, ℝ)) :
    MeasurableSpace.comap Z inferInstance ≤ MeasurableSpace.comap (fun ω (t : ℝ) => Z ω t) MeasurableSpace.pi := by
  rintro _ ⟨A, hA, rfl⟩
  obtain ⟨A₀, hA₀, rfl⟩ := exists_pi_set hA
  exact ⟨A₀, hA₀, rfl⟩

/-- The past and the future increments are independent, for `R ≥ 0`. -/
theorem indepFun_stopAt_futAt (hB : IsBMPath B P) {R : ℝ} (hR : 0 ≤ R) :
    IndepFun (fun ω => stopAt R (B ω)) (fun ω => futAt R (B ω)) P := by
  have := hB.isProbabilityMeasure
  have hL := hB.memLp_eval
  have hG : IsGaussianProcess (Sum.elim (fun (s : ℝ) ω => stopAt R (B ω) s) (fun (t : ℝ) ω => futAt R (B ω) t)) P := by
    refine isGaussianProcess_finsetSum hB.gaussian (ι := Bool)
      (Sum.elim (fun _ => {true}) (fun _ => Finset.univ))
      (Sum.elim (fun _ _ => 1) (fun _ b => if b then 1 else -1))
      (Sum.elim (fun s _ => min s R) (fun t b => if b then R + max t 0 else R)) ?_
    rintro (s | t) ω
    · simp [stopAt]
    · simp [futAt, sub_eq_add_neg]
  have hind := IsGaussianProcess.indepFun_of_covariance_eq_zero
    (X := fun (s : ℝ) ω => stopAt R (B ω) s) (Y := fun (t : ℝ) ω => futAt R (B ω) t) hG
    (fun s => ((ContinuousMap.measurable_eval s).comp ((measurable_stopAt R).comp hB.measurable)).aemeasurable)
    (fun t => ((ContinuousMap.measurable_eval t).comp ((measurable_futAt R).comp hB.measurable)).aemeasurable)
    (fun s t => by
      show cov[fun ω => B ω (min s R), fun ω => B ω (R + max t 0) - B ω R; P] = 0
      rw [covariance_fun_sub_right (hL _) (hL _) (hL _), hB.covariance_eq, hB.covariance_eq]
      have h1 : min s R ≤ R := min_le_right _ _
      have h2 : 0 ≤ max t 0 := le_max_right _ _
      have e1 : |min s R - (R + max t 0)| = R + max t 0 - min s R := by
        rw [abs_of_nonpos (by linarith)]; ring
      have e2 : |min s R - R| = R - min s R := by rw [abs_of_nonpos (by linarith)]; ring
      rw [e1, e2, abs_of_nonneg (by linarith : 0 ≤ R + max t 0), abs_of_nonneg hR]
      ring)
  rw [IndepFun_iff_Indep] at hind ⊢
  exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hind (comap_le_comap_coord _)) (comap_le_comap_coord _)

end Law

/-! ### The future of `S`, as a function of the past and of the increments -/

/-- The past path `v ↦ π(R - v) - π(R)`. -/
def etaP (R : ℝ) (pa : C(ℝ, ℝ)) (v : ℝ) : ℝ := pa (R - v) - pa R

/-- The height of the state, at the shift `t`. -/
noncomputable def hgt (d : ℕ) (R : ℝ) (pa : C(ℝ, ℝ)) (t : ℝ) : ℝ := Sd d pa R - Sd d pa (-t) - Mt d pa R 0

/-- The future: `s ↦ hgt + M(u + s) + Λ_{u+s}(y)`. -/
noncomputable def futG (d : ℕ) (R t u : ℝ) (pa y : C(ℝ, ℝ)) (s : ℝ≥0) : ℝ :=
  hgt d R pa t + Mt d pa R (u + s) + Lam d (u + s) y

lemma isPast_etaP {pa : C(ℝ, ℝ)} (h : PolyGrowth pa) (R : ℝ) : IsPast (etaP R pa) := by
  have hc : Continuous (etaP R pa) := by unfold etaP; fun_prop
  refine ⟨hc, ?_⟩
  have hg : PolyGrowth (etaP R pa) := by
    refine polyGrowth_sub (polyGrowth_comp_contraction (a := R) h fun t => ?_) (polyGrowth_const _)
    exact abs_sub _ _
  exact integrableOn_expDecay_mul (f := fun v => exp (-2 * v)) (by fun_prop)
    ⟨1, fun s => by rw [abs_of_pos (exp_pos _), one_mul]⟩ hc hg

lemma Sd_congr_past {R : ℝ} (hR : 0 ≤ R) {ω ω' : ℝ → ℝ} (h : ∀ x, x ≤ R → ω x = ω' x) {v : ℝ} (hv : v ≤ R) :
    Sd d ω v = Sd d ω' v := by
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu0 : (0 : ℝ) < u := hu
  rw [h _ (by linarith), h _ (by linarith)]

lemma Mt_congr_past {R : ℝ} {ω ω' : ℝ → ℝ} (h : ∀ x, x ≤ R → ω x = ω' x) (r : ℝ) : Mt d ω R r = Mt d ω' R r := by
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  have hv0 : (0 : ℝ) < v := hv
  rw [h _ (by linarith), h _ le_rfl]

/-- **The decomposition of the future (Lemma 2.B(b), Lemma 2.G).** -/
theorem Sd_glue_future (hd : 3 ≤ d) {R : ℝ} (hR : 0 ≤ R) {pa y : C(ℝ, ℝ)} (hpa : IsStopped R pa) (hy : IsFlat y)
    (hpaG : PolyGrowth pa) (hyG : PolyGrowth y) {t : ℝ} (ht : 0 ≤ t) {w : ℝ} (hw : 0 ≤ w) :
    Sd d (glue R pa y) (R + w) - Sd d (glue R pa y) (-t) = hgt d R pa t + Mt d pa R w + Lam d w y := by
  have hω : PolyGrowth (glue R pa y) := polyGrowth_glue hpaG hyG R
  have hpast : ∀ x, x ≤ R → glue R pa y x = pa x := fun x hx => by
    show pa x + y (x - R) = pa x
    rw [hy _ (by linarith), add_zero]
  have h1 := Sd_add (d := d) hd (glue R pa y).continuous hω R hw
  have h2 : Sd d (glue R pa y) R = Sd d pa R := Sd_congr_past hR hpast le_rfl
  have h3 : Sd d (glue R pa y) (-t) = Sd d pa (-t) := Sd_congr_past hR hpast (by linarith)
  have h4 : ∀ r, Mt d (glue R pa y) R r = Mt d pa R r := Mt_congr_past hpast
  have h5 : Lam d w (shiftFun R (glue R pa y)) = Lam d w y := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hw] at hs
    show qd d (w - s) * (glue R pa y (R + s) - glue R pa y R) = qd d (w - s) * y s
    have h6 : glue R pa y (R + s) - glue R pa y R = y s := by
      show pa (R + s) + y (R + s - R) - (pa R + y (R - R)) = y s
      rw [hpa (R + s) (by linarith [hs.1]), sub_self, hy 0 le_rfl, add_sub_cancel_left]
      ring
    rw [h6]
  rw [h1, h2, h3, h4, h4, h5, hgt]
  ring

/-- The norm of the state at time `R`. -/
noncomputable def stateNorm (d : ℕ) (R : ℝ) (pa : C(ℝ, ℝ)) : ℝ :=
  |Sd d pa R| + |Mt d pa R 0| + supBack (maPath d pa) + pastNorm (etaP R pa)

lemma stateNorm_nonneg (d : ℕ) (R : ℝ) (pa : C(ℝ, ℝ)) : 0 ≤ stateNorm d R pa := by
  unfold stateNorm
  have h1 := pastNorm_nonneg (etaP R pa)
  have h2 : 0 ≤ supBack (maPath d pa) := norm_nonneg _
  positivity

lemma abs_hgt_le (hd : 3 ≤ d) {R : ℝ} {pa : C(ℝ, ℝ)} (h : PolyGrowth pa) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |hgt d R pa t| ≤ |Sd d pa R| + |Mt d pa R 0| + supBack (maPath d pa) := by
  have h1 : |Sd d pa (-t)| ≤ supBack (maPath d pa) := by
    rw [← maPath_apply hd h]
    exact abs_le_supBack _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  unfold hgt
  have h2 := abs_sub (Sd d pa R - Sd d pa (-t)) (Mt d pa R 0)
  have h3 := abs_sub (Sd d pa R) (Sd d pa (-t))
  linarith

/-- **State forgetting, for two past paths.** -/
theorem tv_state (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → C(ℝ, ℝ)} {P : Measure Ω} (hY : IsFutBM Y P) {u : ℝ} (hu : 3 ≤ u) (R : ℝ)
    {pa pa' : C(ℝ, ℝ)} (h : PolyGrowth pa) (h' : PolyGrowth pa') {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    {B : Set (ℝ≥0 → ℝ)} (hB : MeasurableSet B) :
    |P.real {ω | futG d R t u pa (Y ω) ∈ B} - P.real {ω | futG d R t' u pa' (Y ω) ∈ B}| ≤
      Delta d u (stateNorm d R pa + stateNorm d R pa') := by
  have h1 := isPast_etaP h R
  have h2 := isPast_etaP h' R
  set η : ℝ → ℝ := fun v => etaP R pa v - etaP R pa' v with hη
  have hηP : IsPast η := by
    refine ⟨h1.continuous.sub h2.continuous, ?_⟩
    refine (h1.integrable.sub h2.integrable).congr (ae_of_all _ fun v => ?_)
    simp only [Pi.sub_apply, hη]
    ring
  set c := hgt d R pa t - hgt d R pa' t' with hc
  have hm : ∀ s : ℝ≥0, hgt d R pa t + Mt d pa R (u + s) =
      (hgt d R pa' t' + Mt d pa' R (u + s)) + (c + ∫ v in Ioi 0, qd d (u + s + v) * η v) := fun s => by
    have hr : 0 ≤ u + s := by
      have := NNReal.coe_nonneg s
      linarith
    have e : ∫ v in Ioi 0, qd d (u + s + v) * η v = Mt d pa R (u + s) - Mt d pa' R (u + s) := by
      simp only [Mt]
      rw [← integral_sub (integrableOn_Mt hd pa.continuous h R hr) (integrableOn_Mt hd pa'.continuous h' R hr)]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      simp only [hη, etaP]
      ring
    rw [e, hc]
    ring
  have key := tv_future hd hY hu c hηP (fun s => hgt d R pa t + Mt d pa R (u + s))
    (fun s => hgt d R pa' t' + Mt d pa' R (u + s)) hm hB
  refine (le_of_eq ?_).trans (key.trans (Delta_mono_right d u (add_nonneg (abs_nonneg _) (pastNorm_nonneg _)) ?_))
  · rfl
  · have e1 := abs_hgt_le (R := R) hd h ht
    have e2 := abs_hgt_le (R := R) hd h' ht'
    have e3 : pastNorm η ≤ pastNorm (etaP R pa) + pastNorm (etaP R pa') := by
      unfold pastNorm
      rw [← integral_add h1.integrable_abs h2.integrable_abs]
      refine integral_mono hηP.integrable_abs (h1.integrable_abs.add h2.integrable_abs) fun v => ?_
      have : |η v| ≤ |etaP R pa v| + |etaP R pa' v| := abs_sub _ _
      simp only
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left this (exp_pos _).le
    have e4 : |c| ≤ |hgt d R pa t| + |hgt d R pa' t'| := abs_sub _ _
    unfold stateNorm
    linarith

end GMCTilings.Forgetting
