import PositiveQMetric.S10.LimitStdFrac
import PositiveQMetric.S13.EscapeLaw

/-!
# PR-SV-10 round 7: SV-10.14 at real cutoffs from integer cutoffs

For the pinned field under `normLGFLaw`, SV-10.14 at every real cutoff on the standard annulus
follows from SV-10.14 at integer cutoffs on two fixed annuli (`s10f_pinnedStdMenu_of_int`). For
`t = N + θ` put `r = 2^{-θ} ∈ (1/2, 1]`. Then:

* `ψ_t(r u) = Φ_N(u) + h_r(0)`, where `Φ_N` is the cutoff-`N` field of the normalized dilation
  `T_r h`. `T_r h` has the law `normLGFLaw` (`s19_map_normalizedDilation`), and `h_r(0)` is
  centred Gaussian with variance at most `log 2 + K` (Chebyshev, `s10f_sphereAvg_tail`);
* every standard arm, shrunk by `r`, contains an arm of the fixed annulus serving `r`
  (`s10f_std_subArm`);
* the integer core is dilated by `r`. Its eligible vertices `r v` are moved to the fixed grid
  points `r' v` (`r' = ⌈rJ⌉/J`). The moving cost is controlled by Theorem 11.1(3)'s Hölder
  moments at the fixed cutoff `t` (`s10f_rounding_tail`); the event may depend on `t`, so
  pointwise moments suffice. Pairwise distances of the moved vertices then rebuild a core
  (`s10b_exists_core_of_pairwise`);
* units: `k a_t ≤ a_N ≤ K a_t` from Theorem 11.1(1) (`s10f_normalizer_int`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric ProbabilityTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S11

open Assembly Interfaces

variable (p : Parameters)

/-- **SV-10.14 for the pinned field at integer cutoffs** on the annulus `A`. -/
def S10IntPinnedMenu (A : Annulus p.d) : Prop :=
  ∀ ε pStar : ℝ, 0 < ε → 0 < pStar → pStar < 1 →
    ∃ (S : Finset (Space p.d)) (N₀ : ℕ) (T a : ℝ), (↑S : Set (Space p.d)) ⊆ annularBuffer A ∧
      0 < T ∧ 0 < a ∧ ∀ N : ℕ, N₀ ≤ N → ∃ G : Set (Distribution p.d), MeasurableSet G ∧
        ENNReal.ofReal (1 - 3 * pStar / 4) ≤ HigherDimLQGMetric.normLGFLaw p.d G ∧
        ∀ h ∈ G, ∃ Gc : S10BFieldCore p.ξ.1 (i07cField p N h) (annularBuffer A),
          (∀ v ∈ Gc.eligible, Gc.vertex v ∈ S) ∧
          Gc.mass ≤ ENNReal.ofReal (T * i07cNormalizer p N) ∧
          (∀ P, S10BIsArm (annularBuffer A) (i07cInner A) (i07cOuter A) P →
            ENNReal.ofReal (a * i07cNormalizer p N) ≤ weightedLength p.ξ.1 (i07cField p N h) P) ∧
          ∀ P, S10BIsArm (annularBuffer A) (i07cInner A) (i07cOuter A) P →
            ∃ v ∈ Gc.eligible, ∃ s ∈ Icc (0 : ℝ) 1,
              weightedDistanceIn p.ξ.1 (i07cField p N h) (annularBuffer A) (P s) (Gc.vertex v) ≤
                ENNReal.ofReal ε * weightedLength p.ξ.1 (i07cField p N h) P

/-- The real-cutoff menu restricts to integer cutoffs. -/
theorem s10f_intMenu_of_real (A : Annulus p.d)
    (h : S10BCappedMenuInput (HigherDimLQGMetric.normLGFLaw p.d) p.ξ.1 (i07cField p)
      (annularBuffer A) (i07cInner A) (i07cOuter A) (i07cNormalizer p)) :
    S10IntPinnedMenu p A := by
  intro ε pStar hε hp0 hp1
  obtain ⟨S, t₀, T, a, hSV, hT, ha, hG⟩ := h ε pStar hε hp0 hp1
  exact ⟨S, ⌈t₀⌉₊, T, a, hSV, hT, ha, fun N hN => hG N (Nat.ceil_le.mp hN)⟩

/-! ### The sphere average at radii in `[1/2, 1]` -/

theorem s10f_sphereAvg_tail {q : ℝ} (hq : 0 < q) :
    ∃ M : ℝ, 0 < M ∧ ∀ r : ℝ, 1 / 2 ≤ r → r ≤ 1 →
      HigherDimLQGMetric.normLGFLaw p.d {h | M < |HigherDimLQGMetric.sphereAvg h r 0|} ≤
        ENNReal.ofReal q := by
  have hd : 2 ≤ p.d := s19_two_le_dim p
  have := (HigherDimLQGMetric.normLGFLaw_spec_holds p.d hd).1
  obtain ⟨K, hK⟩ := HigherDimLQGContinuity.exists_variance_sphereAvg_le (d := p.d) hd
  set W : ℝ := Real.log 2 + |K| + 1 with hW
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hW0 : 0 < W := by positivity
  set M : ℝ := W / q + 1 with hMdef
  have hM1 : 1 ≤ M := by have : 0 ≤ W / q := by positivity
                         linarith
  refine ⟨M, by linarith, fun r hr1 hr2 => ?_⟩
  have hr0 : 0 < r := by linarith
  obtain ⟨hg, hmean⟩ := HigherDimLQGContinuity.hasGaussianLaw_sphereAvg_normLGFLaw hd hr0
  have hv : Var[fun h : Distribution p.d => HigherDimLQGMetric.sphereAvg h r 0;
      HigherDimLQGMetric.normLGFLaw p.d] ≤ W := by
    have h1 := hK r hr0
    have hlr : |Real.log r| ≤ Real.log 2 := by
      rw [abs_of_nonpos (Real.log_nonpos hr0.le hr2)]
      have : Real.log (1 / 2) ≤ Real.log r := Real.log_le_log (by norm_num) hr1
      rw [one_div, Real.log_inv] at this
      linarith
    have := le_abs_self K
    linarith
  have hincl : {h : Distribution p.d | M < |HigherDimLQGMetric.sphereAvg h r 0|} ⊆
      {h | M ≤ |HigherDimLQGMetric.sphereAvg h r 0 -
        (∫ g, HigherDimLQGMetric.sphereAvg g r 0 ∂HigherDimLQGMetric.normLGFLaw p.d)|} := by
    intro h hh
    simp only [mem_ofPred_eq] at hh ⊢
    rw [hmean, sub_zero]
    exact hh.le
  refine (measure_mono hincl).trans
    ((meas_ge_le_variance_div_sq hg.memLp_two (by linarith)).trans
      (ENNReal.ofReal_le_ofReal ?_))
  have hMq : W ≤ q * M ^ 2 := by
    have : q * M ≤ q * M ^ 2 := by
      have := mul_le_mul_of_nonneg_left (le_self_pow₀ hM1 (by norm_num : (2 : ℕ) ≠ 0)) hq.le
      simpa using this
    have e : q * M = W + q := by rw [hMdef]; field_simp
    linarith
  rw [div_le_iff₀ (by positivity)]
  linarith

/-! ### The rounding cost from Theorem 11.1(3) -/

theorem s10f_rounding_tail (est : UniformEstimates p) {K : Set (Space p.d)} (hK : IsCompact K)
    (hKV : K ⊆ annularBuffer (stdAnnulus p.d)) :
    ∃ q β C ρ₀ : ℝ, 0 < q ∧ 0 < β ∧ 0 < C ∧ 0 < ρ₀ ∧ ∀ ε : Scale, ε.1 ≤ 1 →
      ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ ρ₀ → ∀ η : ℝ, 0 < η →
        HigherDimLQGMetric.normLGFLaw p.d {h | ENNReal.ofReal (η * a p ε) <
          lfppDistanceIn p.ξ.1 p.ρ ε h (annularBuffer (stdAnnulus p.d)) x y} ≤
          ENNReal.ofReal (C * ‖x - y‖ ^ β / η ^ q) := by
  obtain ⟨-, -, q, β, hq, hβ, -, hhol⟩ := est
  set U : TopologicalSpace.Opens (Space p.d) := ⟨s08Band (d := p.d) 1 6, isOpen_s08Band 1 6⟩
    with hUdef
  have hUc : IsConnected (U : Set (Space p.d)) :=
    (isPathConnected_s08Band (s10m_two_le_dim p) zero_le_one (by norm_num)).isConnected
  have hUeq : (U : Set (Space p.d)) = annularBuffer (stdAnnulus p.d) := (s10m_buffer_eq p.d).symm
  obtain ⟨C, ρ₀, hC, hρ₀, hmom⟩ := hhol U hUc K hK (hUeq ▸ hKV)
  refine ⟨q, β, C, ρ₀, hq, hβ, hC, hρ₀, fun ε hε x hx y hy hxy η hη => ?_⟩
  have ha : 0 < a p ε := (i01_holds p).1 ε
  set X : Distribution p.d → ℝ≥0∞ := fun h =>
    ENNReal.ofReal (a p ε)⁻¹ * lfppDistanceIn p.ξ.1 p.ρ ε h U x y with hXdef
  have hXm : Measurable X :=
    measurable_const.mul (s10m_measurable_lfppDistanceIn p ε U.isOpen x y)
  have hsub : {h : Distribution p.d | ENNReal.ofReal (η * a p ε) <
      lfppDistanceIn p.ξ.1 p.ρ ε h (annularBuffer (stdAnnulus p.d)) x y} ⊆
      {h | ENNReal.ofReal η < X h} := by
    intro h hh
    simp only [mem_ofPred_eq] at hh ⊢
    rw [← hUeq] at hh
    have hb0 : ENNReal.ofReal (a p ε)⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr ha)).ne'
    have e : ENNReal.ofReal η = ENNReal.ofReal (a p ε)⁻¹ * ENNReal.ofReal (η * a p ε) := by
      rw [← ENNReal.ofReal_mul (inv_pos.mpr ha).le]
      congr 1
      field_simp
    rw [e]
    exact ENNReal.mul_lt_mul_right hb0 ENNReal.ofReal_ne_top hh
  refine (measure_mono hsub).trans ((s10m_markov _ hXm.aemeasurable hq hη).trans ?_)
  rw [ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hη q)]
  exact ENNReal.div_le_div_right (hmom ε hε x hx y hy hxy) _

/-! ### Units over one unit of cutoff -/

theorem s10f_normalizer_int (est : UniformEstimates p) :
    ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ ∀ (N : ℕ) (t : ℝ), (N : ℝ) ≤ t → t ≤ N + 1 →
      k * i07cNormalizer p t ≤ i07cNormalizer p N ∧ i07cNormalizer p N ≤ K * i07cNormalizer p t := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hrat⟩ := est.1 1 one_pos
  refine ⟨c₁ * (2 : ℝ) ^ (-|χ p - 1|), C₁ * (2 : ℝ) ^ (|χ p + 1|), by positivity, by positivity,
    fun N t hN ht => ?_⟩
  have ht0 : 0 ≤ t := (Nat.cast_nonneg N).trans hN
  have hat : 0 < i07cNormalizer p t := (i01_holds p).1 _
  have h := hrat (Real.toNNReal N) (Real.toNNReal t) (Real.toNNReal_le_toNNReal hN)
  rw [Real.coe_toNNReal _ (Nat.cast_nonneg N), Real.coe_toNNReal _ ht0] at h
  obtain ⟨h1, h2⟩ := h
  change c₁ * _ ≤ i07cNormalizer p N / i07cNormalizer p t at h1
  change i07cNormalizer p N / i07cNormalizer p t ≤ C₁ * _ at h2
  have hθ0 : 0 ≤ t - N := sub_nonneg.mpr hN
  have hθ1 : t - N ≤ 1 := by linarith
  have e1 : (2 : ℝ) ^ (-|χ p - 1|) ≤ (2 : ℝ) ^ ((χ p - 1) * (t - N)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have := neg_abs_le (χ p - 1)
    nlinarith [abs_nonneg (χ p - 1), neg_abs_le (χ p - 1), le_abs_self (χ p - 1)]
  have e2 : (2 : ℝ) ^ ((χ p + 1) * (t - N)) ≤ (2 : ℝ) ^ (|χ p + 1|) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith [abs_nonneg (χ p + 1), le_abs_self (χ p + 1)]
  constructor
  · have := (le_div_iff₀ hat).mp ((mul_le_mul_of_nonneg_left e1 hc₁.le).trans h1)
    linarith
  · have := (div_le_iff₀ hat).mp (h2.trans (mul_le_mul_of_nonneg_left e2 hC₁.le))
    linarith

/-! ### The reduction -/

/-- **SV-10.14 at real cutoffs on the standard annulus from integer cutoffs on two fixed
annuli**, for the pinned field under `normLGFLaw`, in the pinned units `a_{2^{-t}}`. -/
theorem s10f_pinnedStdMenu_of_int (est : UniformEstimates p)
    (hint : ∀ b : Bool, S10IntPinnedMenu p (s10fA p.d b)) :
    S10BCappedMenuInput (HigherDimLQGMetric.normLGFLaw p.d) p.ξ.1 (i07cField p)
      (annularBuffer (stdAnnulus p.d)) (i07cInner (stdAnnulus p.d)) (i07cOuter (stdAnnulus p.d))
      (i07cNormalizer p) := by
  classical
  have hd : 2 ≤ p.d := s19_two_le_dim p
  have := (HigherDimLQGMetric.normLGFLaw_spec_holds p.d hd).1
  have hξ : 0 ≤ p.ξ.1 := p.ξ.2.le
  set μ := HigherDimLQGMetric.normLGFLaw p.d with hμ
  set V := annularBuffer (stdAnnulus p.d) with hVdef
  have hVo : IsOpen V := i07c_isOpen_annularBuffer _
  intro ε pStar hε hp0 hp1
  obtain ⟨kN, KN, hkN, hKN, hrat⟩ := s10f_normalizer_int p est
  -- the integer menus at `ε/2`, `p*/2`
  have hI := fun b => hint b (ε / 2) (pStar / 2) (by positivity) (by positivity) (by linarith)
  choose S N₀ T ai hSV hT ha hG using hI
  have hSU : ∀ b, S b ⊆ S false ∪ S true := fun b => by
    cases b
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  -- the sphere-average level
  obtain ⟨M, hM0, hMP⟩ := s10f_sphereAvg_tail p (q := pStar / 8) (by positivity)
  set cM : ℝ := Real.exp (p.ξ.1 * M) with hcM
  have hcM0 : 0 < cM := Real.exp_pos _
  have hcM1 : 1 ≤ cM := Real.one_le_exp (by positivity)
  set amin : ℝ := min (ai false) (ai true) with hamin
  have hamin0 : 0 < amin := lt_min (ha false) (ha true)
  have hamin_le : ∀ b, amin ≤ ai b := fun b => by
    cases b
    · exact min_le_left _ _
    · exact min_le_right _ _
  set afin : ℝ := amin * kN / (2 * cM) with hafin
  have hafin0 : 0 < afin := by positivity
  set η' : ℝ := ε * afin / 2 with hη'
  have hη'0 : 0 < η' := by positivity
  set Tmax : ℝ := max (T false) (T true) with hTmax
  have hTmax0 : 0 < Tmax := lt_max_of_lt_left (hT false)
  have hT_le : ∀ b, T b ≤ Tmax := fun b => by
    cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
  -- the compact set of rounding endpoints
  set K : Set (Space p.d) := ⋃ b : Bool, ⋃ v ∈ S b, (fun s : ℝ => s • v) '' s10fI b with hKdef
  have hKc : IsCompact K := isCompact_iUnion fun b => (S b).isCompact_biUnion fun v _ =>
    (s10f_isCompact_I b).image (continuous_id.smul continuous_const)
  have hKV : K ⊆ V := by
    intro x hx
    simp only [hKdef, mem_iUnion, mem_image] at hx
    obtain ⟨b, v, hv, s, hs, rfl⟩ := hx
    exact s10f_dilate_mem_buffer hs (hSV b hv)
  have hmemK : ∀ b, ∀ v ∈ S b, ∀ s ∈ s10fI b, s • v ∈ K := fun b v hv s hs => by
    simp only [hKdef, mem_iUnion, mem_image]
    exact ⟨b, v, hv, s, hs, rfl⟩
  obtain ⟨q, β, C, ρ₀, hq, hβ, hC, hρ₀, htail⟩ := s10f_rounding_tail p est hKc hKV
  set Rv : ℝ := ∑ v ∈ S false ∪ S true, ‖v‖ + 1 with hRv
  have hRv0 : 0 < Rv := by positivity
  have hvRv : ∀ b, ∀ v ∈ S b, ‖v‖ ≤ Rv := fun b v hv => by
    have := Finset.single_le_sum (f := fun v => ‖v‖) (fun v _ => norm_nonneg v) (hSU b hv)
    linarith
  set nS : ℝ := ((S false ∪ S true).card : ℝ) with hnS
  have hcard : ∀ b, ((S b).card : ℝ) ≤ nS := fun b => by
    rw [hnS]
    exact_mod_cast Finset.card_le_card (hSU b)
  -- the grid size
  have hlim : Tendsto (fun J : ℕ => Rv / (J : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat Rv
  have hlim2 : Tendsto (fun J : ℕ => nS * (C * (Rv / (J : ℝ)) ^ β / η' ^ q)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun J : ℕ => (Rv / (J : ℝ)) ^ β) atTop (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 β (Or.inr hβ.le)).tendsto).comp hlim
      rwa [Real.zero_rpow hβ.ne'] at this
    have := ((h1.const_mul C).div_const (η' ^ q)).const_mul nS
    simpa using this
  obtain ⟨J, hJ2000, hJρ, hJtail⟩ := ((eventually_ge_atTop 2000).and
    ((hlim.eventually (ge_mem_nhds hρ₀)).and
      (hlim2.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < pStar / 8))))).exists
  have hJpos : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hJ2000' : (2000 : ℝ) ≤ J := by exact_mod_cast hJ2000
  -- the deterministic menu
  set Sfin : Finset (Space p.d) := ((Finset.range (J + 1) ×ˢ (S false ∪ S true)).image
    fun jv : ℕ × Space p.d => ((jv.1 : ℝ) / J) • jv.2).filter (· ∈ V) with hSfin
  set Tfin : ℝ := ((Sfin.card : ℝ) ^ 2 + 1) * (2 * (2 * η' + cM * Tmax * KN)) with hTfin
  refine ⟨Sfin, ((max (N₀ false) (N₀ true) : ℕ) : ℝ) + 1, Tfin, afin,
    fun x hx => (Finset.mem_filter.mp hx).2, by positivity, hafin0, fun t ht => ?_⟩
  -- the cutoff `t = N + θ` and the dilation factor `r = 2^{-θ}`
  have ht0 : 0 ≤ t := by
    have : (0 : ℝ) ≤ ((max (N₀ false) (N₀ true) : ℕ) : ℝ) + 1 := by positivity
    linarith
  set N : ℕ := ⌊t⌋₊ with hN
  have hNt : (N : ℝ) ≤ t := Nat.floor_le ht0
  have htN : t < N + 1 := Nat.lt_floor_add_one t
  set θ : ℝ := t - N with hθ
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr hNt
  have hθ1 : θ < 1 := by linarith
  have htθ : (N : ℝ) + θ = t := by ring
  have hNN₀ : ∀ b, N₀ b ≤ N := fun b => by
    have h2 : max (N₀ false) (N₀ true) + 1 ≤ N := Nat.le_floor (by
      have := ht
      push_cast at this ⊢
      linarith)
    cases b
    · exact (le_max_left _ _).trans (Nat.le_of_succ_le h2)
    · exact (le_max_right _ _).trans (Nat.le_of_succ_le h2)
  set r : ℝ := (2 : ℝ) ^ (-θ) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hr2 : 1 / 2 < r := by
    have : (2 : ℝ) ^ (-1 : ℝ) < (2 : ℝ) ^ (-θ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    rwa [Real.rpow_neg_one, ← one_div] at this
  set j : ℕ := ⌈r * J⌉₊ with hj
  set r' : ℝ := (j : ℝ) / J with hr'
  have hrr' : r ≤ r' := by
    rw [hr', le_div_iff₀ hJpos]
    exact Nat.le_ceil _
  have hr'lt : r' < r + 1 / J := by
    have h1 : (j : ℝ) < r * J + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [hr', div_lt_iff₀ hJpos, add_mul, one_div, inv_mul_cancel₀ hJpos.ne']
    linarith
  have hJinv : (1 : ℝ) / J ≤ 1 / 2000 := one_div_le_one_div_of_le (by norm_num) hJ2000'
  have hr'r : r' ≤ r + 1 / 2000 := by linarith
  have hjJ : j ≤ J := Nat.ceil_le.mpr (by nlinarith)
  have hr'1 : r' ≤ 1 := by
    rw [hr', div_le_one hJpos]
    exact_mod_cast hjJ
  obtain ⟨hrI, hr'I⟩ := s10f_mem_I hr2 hr1 hrr' hr'1 hr'r
  set b : Bool := s10fCase r with hb
  -- the integer event at `N`, for the dilated field
  obtain ⟨Gi, hGim, hGiP, hGi⟩ := hG b N (hNN₀ b)
  set at' : ℝ := i07cNormalizer p t with hat'
  have hat'0 : 0 < at' := (i01_holds p).1 _
  set aN : ℝ := i07cNormalizer p N with haN
  obtain ⟨hkat, haNK⟩ := hrat N t hNt htN.le
  set E1 : Set (Distribution p.d) := s19NormalizedDilation p r ⁻¹' Gi with hE1
  set B2 : Set (Distribution p.d) := {h | M < |HigherDimLQGMetric.sphereAvg h r 0|} with hB2
  set B3 : Set (Distribution p.d) := ⋃ v ∈ S b, {h | ENNReal.ofReal (η' * a p (i07cScale t)) <
    lfppDistanceIn p.ξ.1 p.ρ (i07cScale t) h V (r • v) (r' • v)} with hB3
  have hB3m : MeasurableSet B3 := Finset.measurableSet_biUnion (S b) fun v _ =>
    measurableSet_lt measurable_const (s10m_measurable_lfppDistanceIn p _ hVo _ _)
  have hB2m : MeasurableSet B2 := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (HigherDimLQGMetric.measurable_sphereAvg_left r 0))
  have hE1m : MeasurableSet E1 := (s19_measurable_normalizedDilation p r) hGim
  refine ⟨E1 \ (B2 ∪ B3), hE1m.diff (hB2m.union hB3m), ?_, fun h hh => ?_⟩
  · -- probability
    have hE1P : μ E1 = μ Gi := by
      have := Measure.map_apply (μ := μ) (s19_measurable_normalizedDilation p r) hGim
      rw [s19_map_normalizedDilation p hr0] at this
      exact this.symm
    have hB2P : μ B2 ≤ ENNReal.ofReal (pStar / 8) := hMP r (by linarith) hr1
    have hB3P : μ B3 ≤ ENNReal.ofReal (pStar / 8) := by
      refine (measure_biUnion_finset_le _ _).trans ?_
      have hscale : (i07cScale t).1 ≤ 1 := by
        show (2 : ℝ) ^ (-((Real.toNNReal t : ℝ))) ≤ 1
        exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
      have hterm : ∀ v ∈ S b, μ {h | ENNReal.ofReal (η' * a p (i07cScale t)) <
          lfppDistanceIn p.ξ.1 p.ρ (i07cScale t) h V (r • v) (r' • v)} ≤
          ENNReal.ofReal (C * (Rv / J) ^ β / η' ^ q) := by
        intro v hv
        have hdist : ‖r • v - r' • v‖ ≤ Rv / J := by
          rw [← sub_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr hrr')]
          calc (r' - r) * ‖v‖ ≤ (1 / J) * Rv :=
                mul_le_mul (by linarith) (hvRv b v hv) (norm_nonneg _) (by positivity)
            _ = Rv / J := by ring
        refine (htail (i07cScale t) hscale (r • v) (hmemK b v hv r hrI) (r' • v)
          (hmemK b v hv r' hr'I) (hdist.trans hJρ) η' hη'0).trans (ENNReal.ofReal_le_ofReal ?_)
        have : ‖r • v - r' • v‖ ^ β ≤ (Rv / J) ^ β :=
          Real.rpow_le_rpow (norm_nonneg _) hdist hβ.le
        have hη'q : 0 < η' ^ q := Real.rpow_pos_of_pos hη'0 q
        gcongr
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ hJtail)
      have h0 : 0 ≤ C * (Rv / J) ^ β / η' ^ q := by positivity
      exact mul_le_mul_of_nonneg_right (hcard b) h0
    have hsplit : μ E1 ≤ μ (E1 \ (B2 ∪ B3)) + (μ B2 + μ B3) :=
      calc μ E1 ≤ μ ((E1 \ (B2 ∪ B3)) ∪ (B2 ∪ B3)) := measure_mono fun x hx => by
            by_cases hx' : x ∈ B2 ∪ B3
            · exact Or.inr hx'
            · exact Or.inl ⟨hx, hx'⟩
        _ ≤ μ (E1 \ (B2 ∪ B3)) + μ (B2 ∪ B3) := measure_union_le _ _
        _ ≤ μ (E1 \ (B2 ∪ B3)) + (μ B2 + μ B3) := add_le_add le_rfl (measure_union_le _ _)
    calc ENNReal.ofReal (1 - 3 * pStar / 4)
        ≤ ENNReal.ofReal (1 - 3 * (pStar / 2) / 4) - ENNReal.ofReal (pStar / 8 + pStar / 8) := by
          rw [← ENNReal.ofReal_sub _ (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ μ E1 - (μ B2 + μ B3) := by
          rw [hE1P, ENNReal.ofReal_add (by positivity) (by positivity)]
          exact tsub_le_tsub hGiP (add_le_add hB2P hB3P)
      _ ≤ μ (E1 \ (B2 ∪ B3)) := tsub_le_iff_right.mpr hsplit
  · -- the core on the event
    obtain ⟨hhE1, hnot⟩ := hh
    have hB2h : |HigherDimLQGMetric.sphereAvg h r 0| ≤ M := by
      by_contra hcon
      push Not at hcon
      exact hnot (Or.inl hcon)
    have hB3h : ∀ v ∈ S b, lfppDistanceIn p.ξ.1 p.ρ (i07cScale t) h V (r • v) (r' • v) ≤
        ENNReal.ofReal (η' * at') := fun v hv => by
      by_contra hcon
      push Not at hcon
      exact hnot (Or.inr (mem_biUnion hv hcon))
    set c : ℝ := HigherDimLQGMetric.sphereAvg h r 0 with hc
    set ψ : Space p.d → ℝ := i07cField p t h with hψ
    set Φ : Space p.d → ℝ := i07cField p N (s19NormalizedDilation p r h) with hΦ
    obtain ⟨Gc, hGcS, hGcmass, hGccross, hGcatt⟩ := hGi _ hhE1
    have hψc : Continuous ψ := continuous_mollify p.ρ _ h
    have hΦc : Continuous Φ := continuous_mollify p.ρ _ _
    have hψΦ : ∀ u, ψ (r • u) = Φ u + c := fun u => by
      have := s10f_field_dilate p N hθ0 h u
      rwa [htθ] at this
    have hec : Real.exp (p.ξ.1 * c) ≤ cM := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ((le_abs_self c).trans hB2h) hξ)
    have hec' : cM⁻¹ ≤ Real.exp (p.ξ.1 * c) := by
      rw [hcM, ← Real.exp_neg]
      apply Real.exp_le_exp.mpr
      have h1 : -M ≤ c := by have := neg_abs_le c; linarith
      have := mul_le_mul_of_nonneg_left h1 hξ
      linarith
    have hVV : ∀ x ∈ annularBuffer (s10fA p.d b), r • x ∈ V := fun x hx =>
      s10f_dilate_mem_buffer hrI hx
    have hround : ∀ v ∈ S b, weightedDistanceIn p.ξ.1 ψ V (r • v) (r' • v) ≤
        ENNReal.ofReal (η' * at') := hB3h
    have hround' : ∀ v ∈ S b, weightedDistanceIn p.ξ.1 ψ V (r' • v) (r • v) ≤
        ENNReal.ofReal (η' * at') := fun v hv => by
      rw [weightedDistanceIn_comm _ hψc]
      exact hround v hv
    -- arms: sub-arms of the serving annulus, with the length comparison
    have hsub : ∀ P, S10BIsArm V (i07cInner (stdAnnulus p.d)) (i07cOuter (stdAnnulus p.d)) P →
        ∃ s₁ s₂ : ℝ, 0 ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ 1 ∧
          S10BIsArm (annularBuffer (s10fA p.d b)) (i07cInner (s10fA p.d b))
            (i07cOuter (s10fA p.d b)) (HigherDimLFPP.subPath (fun u => r⁻¹ • P u) s₁ s₂) ∧
          ENNReal.ofReal r * (ENNReal.ofReal (Real.exp (p.ξ.1 * c)) *
            weightedLength p.ξ.1 Φ (HigherDimLFPP.subPath (fun u => r⁻¹ • P u) s₁ s₂)) ≤
            weightedLength p.ξ.1 ψ P := by
      intro P hP
      obtain ⟨s₁, s₂, h0s, h12, h2s, hQ⟩ := s10f_std_subArm hP hrI
      refine ⟨s₁, s₂, h0s, h12, h2s, hQ, ?_⟩
      rw [← s10f_wl_dilate p.ξ.1 hr0 hψΦ, ← s10f_subPath_smul_inv P hr0.ne']
      exact s10f_weightedLength_subPath_le _ _ _ h0s h12 h2s
    have hcross : ∀ P, S10BIsArm V (i07cInner (stdAnnulus p.d)) (i07cOuter (stdAnnulus p.d)) P →
        ENNReal.ofReal (afin * at') ≤ weightedLength p.ξ.1 ψ P := by
      intro P hP
      obtain ⟨s₁, s₂, -, -, -, hQ, hlen⟩ := hsub P hP
      refine le_trans ?_ (le_trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hGccross _ hQ))) hlen)
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hr0.le]
      apply ENNReal.ofReal_le_ofReal
      have h1 : afin * at' ≤ (1 / 2) * cM⁻¹ * (ai b * aN) := by
        rw [hafin]
        have : amin * (kN * at') ≤ ai b * aN :=
          mul_le_mul (hamin_le b) hkat (by positivity) (ha b).le
        calc amin * kN / (2 * cM) * at' = amin * (kN * at') / (2 * cM) := by ring
          _ ≤ ai b * aN / (2 * cM) := div_le_div_of_nonneg_right this (by positivity)
          _ = (1 / 2) * cM⁻¹ * (ai b * aN) := by ring
      have h2 : (1 / 2) * cM⁻¹ * (ai b * aN) ≤ r * (Real.exp (p.ξ.1 * c) * (ai b * aN)) := by
        have hab : 0 ≤ ai b * aN := mul_nonneg (ha b).le ((i01_holds p).1 _).le
        have := mul_le_mul hr2.le hec' (by positivity) hr0.le
        calc (1 / 2) * cM⁻¹ * (ai b * aN) ≤ r * Real.exp (p.ξ.1 * c) * (ai b * aN) :=
              mul_le_mul_of_nonneg_right this hab
          _ = r * (Real.exp (p.ξ.1 * c) * (ai b * aN)) := by ring
      linarith
    -- the moved vertices
    set S' : Finset (Space p.d) := Gc.eligible.image fun u => r' • Gc.vertex u with hS'
    have hS'Sfin : S' ⊆ Sfin := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(j, Gc.vertex u), ?_, rfl⟩,
        s10f_dilate_mem_buffer hr'I (hSV b (hGcS u hu))⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hSU b (hGcS u hu)⟩
    have hS'V : (↑S' : Set (Space p.d)) ⊆ V := fun x hx =>
      (Finset.mem_filter.mp (hS'Sfin hx)).2
    have hS'ne : S'.Nonempty := Gc.eligible_nonempty.image _
    set Tb : ℝ := (2 * η' + cM * Tmax * KN) * at' with hTb
    have hcoreD : ∀ u w : Fin Gc.vertexCount, weightedDistanceIn p.ξ.1 ψ V (r • Gc.vertex u)
        (r • Gc.vertex w) ≤ ENNReal.ofReal (cM * Tmax * KN * at') := by
      intro u w
      refine (s10f_wdi_dilate p.ξ.1 hψc hΦc hr0 hψΦ hVV _ _).trans ?_
      refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl
        (s10b_core_vertex_dist_le_mass hΦc Gc u w))).trans ?_
      refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hGcmass)).trans ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hr0.le]
      apply ENNReal.ofReal_le_ofReal
      have hTa : T b * aN ≤ Tmax * (KN * at') :=
        mul_le_mul (hT_le b) haNK ((i01_holds p).1 _).le hTmax0.le
      have h1 : Real.exp (p.ξ.1 * c) * (T b * aN) ≤ cM * (Tmax * (KN * at')) :=
        mul_le_mul hec hTa (mul_nonneg (hT b).le ((i01_holds p).1 _).le) hcM0.le
      have h2 : r * (Real.exp (p.ξ.1 * c) * (T b * aN)) ≤ Real.exp (p.ξ.1 * c) * (T b * aN) :=
        mul_le_of_le_one_left (mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (hT b).le ((i01_holds p).1 _).le)) hr1
      exact h2.trans (h1.trans (le_of_eq (by ring)))
    have hpair : ∀ x ∈ S', ∀ y ∈ S', weightedDistanceIn p.ξ.1 ψ V x y ≤ ENNReal.ofReal Tb := by
      intro x hx y hy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      calc weightedDistanceIn p.ξ.1 ψ V (r' • Gc.vertex u) (r' • Gc.vertex w)
          ≤ weightedDistanceIn p.ξ.1 ψ V (r' • Gc.vertex u) (r • Gc.vertex u) +
              (weightedDistanceIn p.ξ.1 ψ V (r • Gc.vertex u) (r • Gc.vertex w) +
                weightedDistanceIn p.ξ.1 ψ V (r • Gc.vertex w) (r' • Gc.vertex w)) :=
            (weightedDistanceIn_triangle _ hψc V _ (r • Gc.vertex u) _).trans
              (add_le_add le_rfl (weightedDistanceIn_triangle _ hψc V _ (r • Gc.vertex w) _))
        _ ≤ ENNReal.ofReal (η' * at') + (ENNReal.ofReal (cM * Tmax * KN * at') +
              ENNReal.ofReal (η' * at')) :=
            add_le_add (hround' _ (hGcS u hu))
              (add_le_add (hcoreD u w) (hround _ (hGcS w hw)))
        _ = ENNReal.ofReal Tb := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity), hTb]
            congr 1
            ring
    obtain ⟨Gf, hGfS', hall, hmassf⟩ := s10b_exists_core_of_pairwise hψc S' hS'V hS'ne
      (Tb := Tb) (by positivity) hpair
    refine ⟨Gf, fun v hv => hS'Sfin (hGfS' v hv), ?_, hcross, ?_⟩
    · -- mass
      refine hmassf.trans (ENNReal.ofReal_le_ofReal ?_)
      have hc1 : (S'.card : ℝ) ≤ Sfin.card := by exact_mod_cast Finset.card_le_card hS'Sfin
      have hc2 : (S'.card : ℝ) ^ 2 ≤ (Sfin.card : ℝ) ^ 2 + 1 := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg _) hc1 2
        linarith
      have hTb0 : 0 ≤ 2 * Tb := by positivity
      calc (S'.card : ℝ) ^ 2 * (2 * Tb) ≤ ((Sfin.card : ℝ) ^ 2 + 1) * (2 * Tb) :=
            mul_le_mul_of_nonneg_right hc2 hTb0
        _ = Tfin * at' := by rw [hTfin, hTb]; ring
    · -- attachment
      intro P hP
      obtain ⟨s₁, s₂, h0s, h12, h2s, hQ, hlen⟩ := hsub P hP
      set Q := HigherDimLFPP.subPath (fun u => r⁻¹ • P u) s₁ s₂ with hQdef
      obtain ⟨u, hu, s, hs, hdist⟩ := hGcatt Q hQ
      obtain ⟨v, hv, hvx⟩ := hall (r' • Gc.vertex u) (Finset.mem_image_of_mem _ hu)
      have hs' := HigherDimLFPP.affine_mem_Icc h12 hs
      refine ⟨v, hv, (s₂ - s₁) * s + s₁, ⟨h0s.trans hs'.1, hs'.2.trans h2s⟩, ?_⟩
      rw [hvx]
      have hPs : P ((s₂ - s₁) * s + s₁) = r • Q s := by
        simp only [hQdef, HigherDimLFPP.subPath, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
      have hcrossP := hcross P hP
      have hη'le : ENNReal.ofReal (η' * at') ≤
          ENNReal.ofReal (ε / 2) * weightedLength p.ξ.1 ψ P := by
        refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl hcrossP)
        rw [← ENNReal.ofReal_mul (by positivity), hη']
        congr 1
        ring
      calc weightedDistanceIn p.ξ.1 ψ V (P ((s₂ - s₁) * s + s₁)) (r' • Gc.vertex u)
          ≤ weightedDistanceIn p.ξ.1 ψ V (r • Q s) (r • Gc.vertex u) +
              weightedDistanceIn p.ξ.1 ψ V (r • Gc.vertex u) (r' • Gc.vertex u) := by
            rw [hPs]
            exact weightedDistanceIn_triangle _ hψc V _ _ _
        _ ≤ ENNReal.ofReal r * (ENNReal.ofReal (Real.exp (p.ξ.1 * c)) *
              (ENNReal.ofReal (ε / 2) * weightedLength p.ξ.1 Φ Q)) +
              ENNReal.ofReal (η' * at') := by
            refine add_le_add ?_ (hround _ (hGcS u hu))
            exact (s10f_wdi_dilate p.ξ.1 hψc hΦc hr0 hψΦ hVV _ _).trans
              (mul_le_mul' le_rfl (mul_le_mul' le_rfl hdist))
        _ = ENNReal.ofReal (ε / 2) * (ENNReal.ofReal r *
              (ENNReal.ofReal (Real.exp (p.ξ.1 * c)) * weightedLength p.ξ.1 Φ Q)) +
              ENNReal.ofReal (η' * at') := by ring
        _ ≤ ENNReal.ofReal (ε / 2) * weightedLength p.ξ.1 ψ P +
              ENNReal.ofReal (ε / 2) * weightedLength p.ξ.1 ψ P :=
            add_le_add (mul_le_mul' le_rfl hlen) hη'le
        _ = ENNReal.ofReal ε * weightedLength p.ξ.1 ψ P := by
            rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 2
            ring

/-- **`S11StdCappedInput p` from SV-10.14 at integer cutoffs** for the pinned field on the two
fixed annuli `(71/25, 3)` and `(4, 17/4)` (`s10fA p.d false`, `s10fA p.d true`). -/
theorem s10f_stdCappedInput_of_int (est : UniformEstimates p)
    (hint : ∀ b : Bool, S10IntPinnedMenu p (s10fA p.d b)) : S11StdCappedInput p :=
  s10m_stdCappedInput_of_pinned p est (s10f_pinnedStdMenu_of_int p est hint)

/-- The integer-cutoff input follows from I07's pinned capped menu (so it is never stronger). -/
theorem s10f_intMenu_of_i07c (hQ : 0 < Q p) (est : UniformEstimates p)
    (hMenu : I07cCappedMenuInput p) (b : Bool) : S10IntPinnedMenu p (s10fA p.d b) :=
  s10f_intMenu_of_real p _ (hMenu hQ est _)

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.s10f_sphereAvg_tail
#print axioms PositiveQMetric.S11.s10f_rounding_tail
#print axioms PositiveQMetric.S11.s10f_normalizer_int
#print axioms PositiveQMetric.S11.s10f_pinnedStdMenu_of_int
#print axioms PositiveQMetric.S11.s10f_stdCappedInput_of_int
#print axioms PositiveQMetric.S11.s10f_intMenu_of_i07c
