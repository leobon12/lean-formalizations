import NonposCharge.Defs.S09Cert
import NonposCharge.Defs.S11Con
import NonposCharge.Checks.S10

/-!
# Checks of the definitions for Section 11

Small proved statements which show that the notions of `Defs/S11.lean` and `Defs/S11Con.lean` are neither empty nor trivial. The examples use the metrics `eucl c = c |x - y|` and the ray `ray s = s e_0`.

The existence of the constants `ℓ_0(Λ)`, `Λ(Λ_1,a)` and of the enumeration of the profiles is proved in `Proofs/S11CntAE.lean`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge

variable {d : ℕ}

/-! ### The metrics `c |x - y|` and the ray -/

/-- The metric `c |x - y|`. -/
def eucl (c : PosReal) : ExtMetric (Space d) := smulMet c (pathMet 1 0)

theorem eucl_apply (c : PosReal) (x y : Space d) : eucl c (x, y) = ENNReal.ofReal (c * ‖y - x‖) := by
  rw [eucl, smulMet_apply, pathMet_zero, ENNReal.ofReal_mul c.2.le]

/-- A path with `D(P(s),P(s')) = c (s' - s)` is a `D`-path, and its length is `c (s' - s)`. -/
theorem isCurve_of_linear {D : ExtMetric (Space d)} {P : ℝ → Space d} {c a b : ℝ} (hab : a ≤ b)
    (h : ∀ s s' : ℝ, a ≤ s → s ≤ s' → s' ≤ b → D (P s, P s') = ENNReal.ofReal (c * (s' - s))) : D.IsCurve P a b := by
  refine ⟨hab, fun s hs => ?_⟩
  refine tendsto_iff_edist_tendsto_0.2 ?_
  have h1 : Tendsto (fun s' : ℝ => ENNReal.ofReal (c * |s' - s|)) (𝓝[Icc a b] s) (𝓝 0) := by
    have h2 : Continuous fun s' : ℝ => ENNReal.ofReal (c * |s' - s|) := ENNReal.continuous_ofReal.comp (by fun_prop)
    have h3 := h2.tendsto s
    simp only [sub_self, abs_zero, mul_zero, ENNReal.ofReal_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s' hs'
  change _ = D (P s', P s)
  rcases le_total s s' with hle | hle
  · rw [D.comm, h s s' hs.1 hle hs'.2, abs_of_nonneg (sub_nonneg.2 hle)]
  · rw [h s' s hs'.1 hle hs.2, abs_of_nonpos (sub_nonpos.2 hle), neg_sub]

theorem len_of_linear {D : ExtMetric (Space d)} {P : ℝ → Space d} {c a b : ℝ} (hc : 0 ≤ c) (hab : a ≤ b)
    (h : ∀ s s' : ℝ, a ≤ s → s ≤ s' → s' ≤ b → D (P s, P s') = ENNReal.ofReal (c * (s' - s))) :
    D.len P a b = ENNReal.ofReal (c * (b - a)) := by
  apply le_antisymm
  · have h1 : LipschitzOnWith c.toNNReal (D.pt ∘ P) (Icc a b) := fun s hs s' hs' => by
      change D (P s, P s') ≤ _
      have h0 : (c.toNNReal : ℝ≥0∞) = ENNReal.ofReal c := rfl
      rw [h0, edist_dist, ← ENNReal.ofReal_mul hc, Real.dist_eq]
      rcases le_total s s' with hle | hle
      · rw [h s s' hs.1 hle hs'.2, abs_of_nonpos (sub_nonpos.2 hle), neg_sub]
      · rw [D.comm, h s' s hs'.1 hle hs.2, abs_of_nonneg (sub_nonneg.2 hle)]
    calc D.len P a b = eVariationOn ((D.pt ∘ P) ∘ id) (Icc a b) := rfl
      _ ≤ (c.toNNReal : ℝ≥0∞) * eVariationOn id (Icc a b) := h1.comp_eVariationOn_le (mapsTo_id _)
      _ = ENNReal.ofReal (c * (b - a)) := by rw [eVariationOn_id_Icc, ENNReal.ofReal_mul hc]; rfl
  · rw [← h a b le_rfl hab le_rfl]; exact D.le_len P hab

variable [NeZero d]

/-- The point `s e_0`. -/
def ray (s : ℝ) : Space d := EuclideanSpace.single 0 s

theorem norm_ray_sub (s s' : ℝ) : ‖(ray s' : Space d) - ray s‖ = |s' - s| := by
  have h : (ray s' : Space d) - ray s = EuclideanSpace.single 0 (s' - s) := by
    ext i; by_cases hi : i = 0 <;> simp [ray, hi]
  rw [h, PiLp.norm_single, Real.norm_eq_abs]

theorem ray_mem_cbox {s r : ℝ} : (ray s : Space d) ∈ cbox 0 r ↔ |s| ≤ r := by
  refine ⟨fun h => by simpa [ray] using h 0, fun h i => ?_⟩
  by_cases hi : i = 0
  · subst hi; simpa [ray] using h
  · simpa [ray, hi] using (abs_nonneg s).trans h

theorem ray_mem_obox {s r : ℝ} : (ray s : Space d) ∈ obox 0 r ↔ |s| < r := by
  refine ⟨fun h => by simpa [ray] using h 0, fun h i => ?_⟩
  by_cases hi : i = 0
  · subst hi; simpa [ray] using h
  · simpa [ray, hi] using (abs_nonneg s).trans_lt h

theorem ray_mem_lsph {s : ℝ} (hs : 0 ≤ s) : (ray s : Space d) ∈ lsph 0 s :=
  ⟨ray_mem_cbox.2 (abs_of_nonneg hs).le, fun h => (ray_mem_obox.1 h).ne (abs_of_nonneg hs)⟩

theorem eucl_ray (c : PosReal) (r : ℝ) {s s' : ℝ} (h : s ≤ s') : eucl c ((ray (s - r) : Space d), ray (s' - r)) = ENNReal.ofReal (c * (s' - s)) := by
  rw [eucl_apply, norm_ray_sub, sub_sub_sub_cancel_right, abs_of_nonneg (sub_nonneg.2 h)]

theorem isCurve_ray (c : PosReal) (r : ℝ) {a b : ℝ} (h : a ≤ b) : (eucl c).IsCurve (fun s => (ray (s - r) : Space d)) a b :=
  isCurve_of_linear h fun _ _ _ hs _ => eucl_ray c r hs

theorem len_ray (c : PosReal) (r : ℝ) {a b : ℝ} (h : a ≤ b) : (eucl c).len (fun s => (ray (s - r) : Space d)) a b = ENNReal.ofReal (c * (b - a)) :=
  len_of_linear c.2.le h fun _ _ _ hs _ => eucl_ray c r hs

/-! ### Weights, marks, paths -/

omit [NeZero d] in
/-- `X^0 = X` for a length metric. -/
theorem tiltMet_zero (ξ : ℝ) {X : ExtMetric (Space d)} (hX : X.IsLength) : tiltMet ξ (fun _ => 0) X = X := by
  refine ExtMetric.ext fun p => ?_
  have h : (fun _ : Space d => Real.exp (ξ * 0)) = fun _ => (1 : ℝ) := by simp
  rw [tiltMet, h, weylMet_apply continuous_const fun _ => one_pos, weyl_const X hX one_pos, ENNReal.ofReal_one, one_mul]

omit [NeZero d] in
/-- `X_0 = X` for a length metric. -/
theorem discMet_zero (ξ : ℝ) {X : ExtMetric (Space d)} (hX : X.IsLength) : discMet ξ (fun _ => 0) X = X := by
  have h : discMet ξ (fun _ => 0) X = tiltMet ξ (fun _ => 0) X := by simp [discMet, tiltMet]
  rw [h, tiltMet_zero ξ hX]

omit [NeZero d] in
/-- If `D = E` there is no mark; so Lemma 11.4 needs the assumption (11.1). -/
theorem not_hasMark_self (D : ExtMetric (Space d)) (U : Set (Space d)) : ¬ HasMark D D U := fun ⟨_, _, _, _, _, _, h⟩ => h.false

/-- `(2|x-y|, |x-y|)` has a mark in `C_1`. -/
theorem hasMark_eucl : HasMark (eucl ⟨2, two_pos⟩) (eucl 1) (cbox (0 : Space d) 1) := by
  refine ⟨fun s => ray (s - 0), 0, 1, isCurve_ray _ _ zero_le_one, fun s hs => ray_mem_cbox.2 ?_, ?_, ?_⟩
  · rw [sub_zero, abs_of_nonneg hs.1]; exact hs.2
  · rw [len_ray _ _ zero_le_one]; exact ENNReal.ofReal_lt_top
  · rw [len_ray _ _ zero_le_one, len_ray _ _ zero_le_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)

/-- The ray is parametrized by Euclidean length. -/
theorem isLengthParam_ray {l : ℝ} (hl : 0 ≤ l) : IsLengthParam (eucl 1) (fun s => (ray (s - 0) : Space d)) l :=
  ⟨isCurve_ray _ _ hl, fun s s' _ h _ => by rw [len_ray _ _ h]; simp⟩

private theorem ray_maps_ringR : MapsTo (fun s => (ray (s - 0) : Space d)) (Icc 4 8) ringR := fun s hs => by
  have h0 : |s - 0| = s := by rw [sub_zero, abs_of_nonneg (by linarith [hs.1])]
  exact ⟨ray_mem_cbox.2 (h0.trans_le hs.2), fun h => absurd (ray_mem_obox.1 h) (by rw [h0]; exact not_lt.2 hs.1)⟩

/-- For the Euclidean metric the segment from `4e_0` to `8e_0` shows that `𝒬_{δ,4}` occurs for all `δ`. -/
theorem nearExtremal_eucl (δ : ℝ) : NearExtremal δ 4 (eucl 1 : ExtMetric (Space d)) (eucl 1) := by
  refine ⟨fun s => ray (s - 0), 4, 8, isCurve_ray _ _ (by norm_num), ray_maps_ringR, ?_, ?_, ?_, ?_⟩
  · simpa using ray_mem_lsph (d := d) (s := 4) (by norm_num)
  · simpa using ray_mem_lsph (d := d) (s := 8) (by norm_num)
  · rw [len_ray _ _ (by norm_num)]; norm_num
  · rw [len_ray _ _ (by norm_num), ← eucl_ray (d := d) 1 0 (by norm_num : (4 : ℝ) ≤ 8)]
    exact (le_intDist _ _ _ _).trans le_self_add

omit [NeZero d] in
/-- The Euclidean distance of `∂C_4` and `∂C_8` is at least `4`; so `𝒬_{δ,A}` does not occur for `A < 4`. -/
theorem not_nearExtremal_eucl {δ A : ℝ} (hA : A < 4) (E : ExtMetric (Space d)) : ¬ NearExtremal δ A (eucl 1) E := by
  rintro ⟨Q, a, b, hQ, -, ha, hb, hlen, -⟩
  obtain ⟨i, hi⟩ : ∃ i, 8 ≤ |Q b i - (0 : Space d) i| := by
    by_contra h; exact hb.2 fun i => not_le.1 fun h' => h ⟨i, h'⟩
  have h1 : (4 : ℝ) ≤ ‖Q b - Q a‖ := by
    have h2 := PiLp.norm_apply_le (Q b - Q a) i
    rw [Real.norm_eq_abs, PiLp.sub_apply] at h2
    have h3 := ha.1 i
    simp only [PiLp.zero_apply, sub_zero] at hi h3
    have h4 := abs_sub_abs_le_abs_sub (Q b i) (Q a i)
    linarith
  have h5 := ((eucl 1).le_len Q hQ.1).trans hlen
  rw [eucl_apply] at h5
  have h6 := (ENNReal.ofReal_le_ofReal_iff' .. |>.1 h5)
  rcases h6 with h6 | h6 <;> · simp only [Positive.val_one, one_mul] at h6; linarith

/-! ### Bumps and admissible paths -/

omit [NeZero d] in
theorem isBump_zero : IsBump fun _ : Space d => 0 := ⟨continuous_const, fun _ => le_rfl, fun _ _ => rfl⟩

/-- There is a bump which is not zero. -/
theorem exists_isBump_ne_zero : ∃ f : Space d → ℝ, IsBump f ∧ f (ray 5.5) = 1 := by
  have hn : Continuous fun x : Space d => ‖WithLp.ofLp x‖ := continuous_norm.comp (PiLp.continuous_ofLp 2 _)
  refine ⟨fun x => max 0 (min (‖WithLp.ofLp x‖ - 4.5) (6.5 - ‖WithLp.ofLp x‖)), ⟨by fun_prop, fun x => le_max_left _ _, fun x hx => ?_⟩, ?_⟩
  · refine max_eq_left (not_lt.1 fun h => hx ⟨fun h1 => ?_, fun i => ?_⟩)
    · have h2 : ‖WithLp.ofLp x‖ ≤ 4.5 := (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => by simpa using h1 i
      linarith [(lt_min_iff.1 h).1]
    · have h2 := norm_le_pi_norm (WithLp.ofLp x) i
      rw [Real.norm_eq_abs] at h2
      simpa using h2.trans_lt (by linarith [(lt_min_iff.1 h).2])
  · have h1 : ‖WithLp.ofLp (ray 5.5 : Space d)‖ = 5.5 := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_) ?_
      · have h := (ray_mem_cbox (d := d) (s := 5.5) (r := 5.5)).2 (by norm_num) i
        simpa using h
      · have h := norm_le_pi_norm (WithLp.ofLp (ray 5.5 : Space d)) 0
        simpa [ray, abs_of_pos (by norm_num : (0 : ℝ) < 5.5)] using h
    simp only [h1]; norm_num

omit [NeZero d] in
theorem isLength_eucl_one : (eucl 1 : ExtMetric (Space d)).IsLength := by
  have h : (eucl 1 : ExtMetric (Space d)) = pathMet 1 0 := ExtMetric.ext fun ⟨x, y⟩ => by
    rw [eucl, smulMet_apply]; simp
  rw [h]; exact pathMet_isLength 1 0

/-- The straight line from `-9e_0` to `9e_0` is `0`-admissible for the Euclidean metric. -/
theorem isAdmissible_ray (ξ : ℝ) : IsAdmissible ξ (fun _ => 0) (eucl 1) (fun s => (ray (s - 9) : Space d)) 18 where
  continuousOn := by
    refine Continuous.continuousOn (continuous_iff_continuousAt.2 fun s => tendsto_iff_norm_sub_tendsto_zero.2 ?_)
    simp only [norm_ray_sub]
    have h : Continuous fun s' : ℝ => |s' - 9 - (s - 9)| := by fun_prop
    simpa using h.tendsto s
  start h := absurd (ray_mem_cbox.1 h) (by norm_num)
  stop h := absurd (ray_mem_cbox.1 h) (by norm_num)
  meets := ⟨9, by norm_num, ray_mem_cbox.2 (by norm_num)⟩
  param s s' _ h _ _ := ⟨isCurve_ray _ _ h, by rw [discMet_zero ξ isLength_eucl_one, len_ray _ _ h]; simp⟩

omit [NeZero d] in
/-- The zero bump is not a binding bump with small constants: no admissible path meets its support, so the condition is empty. (The gain (11.10) excludes it in `IsContracted`.) -/
theorem isBinding_zero (ξ : ℝ) {c b ε : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (hb : 0 < b) (hε : 0 < ε) (D E : ExtMetric (Space d)) :
    IsBinding ξ (fun _ => 0) c b ε D E :=
  ⟨hc, hb, hε, isBump_zero, fun P T _ tm tp h _ => by
    have h1 := h.1.2
    rw [show tsupport (fun _ : Space d => (0 : ℝ)) = ∅ from tsupport_eq_empty_iff.2 rfl] at h1
    exact h1.elim⟩

/-- `𝒦(D,1)` is not empty for the Euclidean metric. -/
theorem inLevelClass_ray : InLevelClass (eucl 1) 1 1 (fun s => (ray (s - (-5)) : Space d)) where
  pos := one_pos
  le := le_rfl
  curve := isCurve_ray _ _ zero_le_one
  mapsTo s hs := by
    have h0 : |s - (-5)| = s + 5 := by rw [sub_neg_eq_add, abs_of_nonneg (by linarith [hs.1])]
    exact ⟨ray_mem_cbox.2 (by rw [h0]; linarith [hs.2]), fun h => absurd (ray_mem_obox.1 h) (by rw [h0]; linarith [hs.1])⟩
  start := by simpa using ray_mem_lsph (d := d) (s := 5) (by norm_num)
  stop := by
    have h : (1 : ℝ) - (-5) = 6 := by norm_num
    simpa only [h] using ray_mem_lsph (d := d) (s := 6) (by norm_num)
  len_le s s' _ h _ := by rw [len_ray _ _ h]; simp

omit [NeZero d] in
theorem isCoarseFn_zero {a : ℝ} (ha : 0 ≤ a) : IsCoarseFn a fun _ : Space d => 0 :=
  ⟨fun _ _ => by simpa using ha, fun x _ y _ r h => by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have hr : 0 ≤ r := (abs_nonneg _).trans (h ⟨0, hd⟩)
      simpa using by positivity, fun _ => rfl⟩

omit [NeZero d] in
/-- `π` is the identity on `C_r`. -/
theorem cubeProj_eq {r : ℝ} {x : Space d} (hx : x ∈ cbox 0 r) : cubeProj r x = x := by
  ext i
  have h := abs_le.1 (by simpa using hx i : |x i| ≤ r)
  change max (-r) (min r (x i)) = x i
  rw [min_eq_right h.2, max_eq_right h.1]

/-- The time which the ray on `[0,8]` spends in `C_4` has a smallest interval of length `4`. -/
theorem visitSpan_ray : visitSpan (fun s => (ray (s - 0) : Space d)) 8 0 4 = 4 := by
  have h : {s : ℝ | s ∈ Icc 0 8 ∧ (ray (s - 0) : Space d) ∈ cbox 0 4} = Icc 0 4 := by
    ext s
    simp only [mem_ofPred_eq, ray_mem_cbox, sub_zero, abs_le, mem_Icc]
    constructor
    · rintro ⟨⟨h1, -⟩, -, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith⟩, by linarith, h2⟩
  rw [visitSpan, h, csSup_Icc (by norm_num), csInf_Icc (by norm_num)]; norm_num

omit [NeZero d] in
/-- For `η = 0` and `q = 0` no point is finite. -/
theorem not_isFinitePt_zero (ξ : ℝ) (y : Space d) : ¬ IsFinitePt ξ 0 (fun _ _ => 0) y := by
  have h : gFun ξ 0 (fun _ (_ : Space d) => 0) ⊤ 0 y = ∞ := by
    refine top_le_iff.1 ((ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) one_ne_zero).symm.le.trans (ENNReal.tsum_le_tsum fun i => ?_))
    simp only [zero_le, le_top, and_self, ite_true, mul_zero, Real.exp_zero, mul_one, neg_zero, zero_add]
    exact ENNReal.one_le_ofReal.2 (Real.one_le_rpow one_le_two (by positivity))
  exact fun h1 => (lt_top_iff_ne_top.1 h1) h

omit [NeZero d] in
/-- For `η_i = -ξ^{-1} i log 2` and `q = 0` all points are finite. -/
theorem isFinitePt_linear {ξ : ℝ} (hξ : 0 < ξ) (y : Space d) : IsFinitePt ξ 0 (fun i _ => -(ξ⁻¹ * (i * Real.log 2))) y := by
  have hr0 : (0 : ℝ) ≤ 2 ^ (-(19 / 20) : ℝ) := (Real.rpow_pos_of_pos two_pos _).le
  have hr1 : (2 : ℝ) ^ (-(19 / 20) : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have h := (summable_geometric_of_lt_one hr0 hr1).tsum_ofReal_lt_top
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun i => ?_) h
  simp only [zero_le, le_top, and_self, ite_true, mul_zero, neg_zero, zero_add]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have h1 : ξ * -(ξ⁻¹ * (i * Real.log 2)) = Real.log 2 * (-(i : ℝ)) := by field_simp
  rw [h1, ← Real.rpow_def_of_pos two_pos, ← Real.rpow_add two_pos, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
  congr 1; ring

/-- "`1`-contracted" is impossible as soon as `𝒦(D,A_P)` is not empty, because `1 - 1/M` must be positive. -/
theorem not_isContracted_one (K : NoiseKernel d) (ξ : ℝ) (v : ℕ → TestNoise d) (ell0 ε₀ : ℝ) (E : ExtMetric (Space d)) :
    ¬ IsContracted K ξ v 1 ell0 ε₀ 1 (eucl 1) E := fun h => by
  obtain ⟨i, -, hb, -⟩ := h 1 _ inLevelClass_ray
  simpa using hb.c_mem.1

/-! ### Windows -/

variable {O : Type*} {A : ScaleData d O} {K : NoiseKernel d} {ξ : ℝ} {ω : O}

theorem ScaleData.Field.measurable_coarseC (V : A.Field K ω) (b : ℕ) : Measurable (V.coarseC b) :=
  ContinuousMap.measurable_iff_eval.2 fun _ => (V.1.measurable_H b.cast_nonneg _).sub (V.1.measurable_H b.cast_nonneg _)

/-- The law of a window is a probability measure. -/
theorem isProbabilityMeasure_windowLaw (hA : IsScaleFamily K ξ A) (V : A.Field K ω) (b : ℕ) : IsProbabilityMeasure (V.windowLaw b) := by
  have := hA.isProbabilityMeasure ω
  have := (Measure.isProbabilityMeasure_map_iff (V.measurable_coarseC b).aemeasurable (μ := A.law ω)).2 inferInstance
  unfold ScaleData.Field.windowLaw
  infer_instance

/-- The second component `(W,D°,E°)` of a window has the law `P_ω`. -/
theorem map_snd_windowLaw (hA : IsScaleFamily K ξ A) (V : A.Field K ω) (b : ℕ) : (V.windowLaw b).map Prod.snd = A.law ω := by
  have := hA.isProbabilityMeasure ω
  have := (Measure.isProbabilityMeasure_map_iff (V.measurable_coarseC b).aemeasurable (μ := A.law ω)).2 inferInstance
  rw [ScaleData.Field.windowLaw, Measure.map_snd_prod]; simp

/-! ### Data of profiles exist -/

omit [NeZero d] in
theorem isProfileData_empty : IsProfileData (∅ : Set (Space d)) ∅ ∅ ∅ (1 / 4 : ℚ) (1 / 2 : ℚ) where
  cubical B hB := ⟨∅, by have : B = ∅ := by simpa using hB
                         simp [this, cubeUnion]⟩
  core := empty_subset _
  mark := empty_subset _
  shell := by simp
  pos := by norm_num
  lt := by norm_num
  lt_one := by norm_num

end NonposCharge
