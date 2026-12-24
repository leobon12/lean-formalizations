import StrongConfluence.CmaApprox
import StrongConfluence.StatementCheckPin
import HigherDimLQGMetric.CM.Direction
import PositiveQMetric.Field.AnnularBlock

/-!
# Closure in the Cameron–Martin space

For the log-correlated field `h` on `ℝ^d`, `d ≥ 1`:

* `pair hh ψ`: the variable `(h,ψ)` in `L²(P)`, for a test function `ψ` of integral zero;
* `fieldSpan hh U`: the closed span of the `(h,ψ)` with `ψ` supported in `U`;
* `shiftVar hd hh f`: the variable `ξ_f` in `fieldSpan hh univ` with `E[ξ_f (h,ψ)] = ∫ f ψ`, for a test function `f`.

`mem_fieldSpan_of_vanish`: if `η` is in the closed span of all `(h,ψ)` and `E[η ξ_f] = 0` for every test function `f` which vanishes near the compact set `K`, then `η ∈ fieldSpan hh U` for every open `U ⊇ K`. The same is used below for all `f` which are constant near `K`
(`mem_fieldSpan_of_const`, `cameronMartin_closure`); fewer shifts suffice.

`mem_shiftSpan`: these shifts approximate every member of `H_U^⊥`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLFPP (Rd)
open HigherDimLQGMetric
open scoped ENNReal RealInnerProductSpace Distributions

namespace StrongConfluence.Cma

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

theorem memLp_pair (hh : IsWholeSpaceLGF h P) (φ : TestRd0 d) : MemLp (fun ω => h ω φ.1) 2 P := (hh.gaussian.hasGaussianLaw_eval φ).memLp_two

/-- `(h,φ)` as an element of `L²(P)`. -/
def pair (hh : IsWholeSpaceLGF h P) (φ : TestRd0 d) : Lp ℝ 2 P := (memLp_pair hh φ).toLp _

/-- The closed span in `L²(P)` of the pairings of `h` with test functions of integral zero supported in `U`. -/
def fieldSpan (hh : IsWholeSpaceLGF h P) (U : Set (Rd d)) : Submodule ℝ (Lp ℝ 2 P) :=
  (Submodule.span ℝ (pair hh '' {φ | tsupport (φ.1 : Rd d → ℝ) ⊆ U})).topologicalClosure

theorem pair_mem (hh : IsWholeSpaceLGF h P) {U : Set (Rd d)} {φ : TestRd0 d} (hφ : tsupport (φ.1 : Rd d → ℝ) ⊆ U) : pair hh φ ∈ fieldSpan hh U :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ, hφ, rfl⟩)

theorem isClosed_fieldSpan (hh : IsWholeSpaceLGF h P) (U : Set (Rd d)) : IsClosed (fieldSpan hh U : Set (Lp ℝ 2 P)) := Submodule.isClosed_topologicalClosure _

theorem fieldSpan_mono (hh : IsWholeSpaceLGF h P) {U V : Set (Rd d)} (hUV : U ⊆ V) : fieldSpan hh U ≤ fieldSpan hh V :=
  Submodule.topologicalClosure_mono (Submodule.span_mono (image_mono fun _ hφ => hφ.trans hUV))

/-- For `U = ℝ^d` this is the Gaussian space of the library, so its elements are jointly Gaussian with `h`. -/
theorem fieldSpan_univ (hh : IsWholeSpaceLGF h P) : fieldSpan hh univ = LQGMetric.MarkovGauss.gaussSpace (fun (φ : TestRd0 d) (ω : Ω) => h ω φ.1) (memLp_pair hh) := by
  simp only [fieldSpan, subset_univ, ofPred_true, image_univ]; rfl

/-- The elements of `fieldSpan hh U` are measurable for the restriction of `h` to `U` modulo constants, up to null sets. -/
theorem aestronglyMeasurable_of_mem (hh : IsWholeSpaceLGF h P) {U : Set (Rd d)} {η : Lp ℝ 2 P} (hη : η ∈ fieldSpan hh U) :
    AEStronglyMeasurable[PositiveQMetric.restrictionSigma h U] η P := by
  have hle := PositiveQMetric.restrictionSigma_le_ambient hh.measurable U
  have h1 : Submodule.span ℝ (pair hh '' {φ | tsupport (φ.1 : Rd d → ℝ) ⊆ U}) ≤ lpMeas ℝ ℝ (PositiveQMetric.restrictionSigma h U) 2 P := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨φ, hφ, rfl⟩
    refine mem_lpMeas_iff_aestronglyMeasurable.2 (AEStronglyMeasurable.congr (Measurable.stronglyMeasurable ?_).aestronglyMeasurable (memLp_pair hh φ).coeFn_toLp.symm)
    have hsrc : Measurable[PositiveQMetric.restrictionSigma h U] (fun ω (ψ : {φ : TestRd0 d // tsupport (φ.1 : Rd d → ℝ) ⊆ U}) => h ω ψ.1.1) := Measurable.of_comap_le le_rfl
    exact (measurable_pi_apply (⟨φ, hφ⟩ : {φ : TestRd0 d // tsupport (φ.1 : Rd d → ℝ) ⊆ U})).comp hsrc
  exact closure_minimal (fun x hx => mem_lpMeas_iff_aestronglyMeasurable.1 (h1 hx)) (isClosed_aestronglyMeasurable hle) hη

theorem pair_comb (hh : IsWholeSpaceLGF h P) (a : ℝ) (φ ψ χ : TestRd0 d) (e : χ.1 = a • φ.1 + ψ.1) : pair hh χ = a • pair hh φ + pair hh ψ := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (a • pair hh φ) (pair hh ψ), Lp.coeFn_smul a (pair hh φ), (memLp_pair hh φ).coeFn_toLp, (memLp_pair hh ψ).coeFn_toLp, (memLp_pair hh χ).coeFn_toLp] with ω h1 h2 h3 h4 h5
  rw [h1, Pi.add_apply, h2, Pi.smul_apply]
  change (pair hh φ : Ω → ℝ) ω = _ at h3
  change (pair hh ψ : Ω → ℝ) ω = _ at h4
  change (pair hh χ : Ω → ℝ) ω = _ at h5
  rw [h3, h4, h5, e, map_add, map_smul]

theorem exists_comb (a : ℝ) (φ ψ : TestRd0 d) : ∃ χ : TestRd0 d, χ.1 = a • φ.1 + ψ.1 := by
  refine ⟨⟨a • φ.1 + ψ.1, ?_⟩, rfl⟩
  change ∫ z, (a * φ.1 z + ψ.1 z) = 0
  rw [integral_add ((integrable_test _).const_mul a) (integrable_test _), integral_const_mul, φ.2, ψ.2, mul_zero, add_zero]

theorem exists_pair_of_mem_span (hh : IsWholeSpaceLGF h P) {v : Lp ℝ 2 P} (hv : v ∈ Submodule.span ℝ (pair hh '' {φ | tsupport (φ.1 : Rd d → ℝ) ⊆ univ})) :
    ∃ φ, pair hh φ = v := by
  let z : TestRd0 d := ⟨0, by change ∫ _ : Rd d, (0 : ℝ) = 0; exact integral_zero _ _⟩
  have hz : pair hh z = 0 := by
    have := pair_comb hh (-1) z z z (by simp [z])
    rwa [neg_one_smul, neg_add_cancel] at this
  induction hv using Submodule.span_induction with
  | mem x hx => obtain ⟨φ, -, rfl⟩ := hx; exact ⟨φ, rfl⟩
  | zero => exact ⟨z, hz⟩
  | add x y _ _ hx hy =>
    obtain ⟨φ, rfl⟩ := hx; obtain ⟨ψ, rfl⟩ := hy
    obtain ⟨χ, e⟩ := exists_comb 1 φ ψ
    exact ⟨χ, by rw [pair_comb hh 1 φ ψ χ e, one_smul]⟩
  | smul a x _ hx =>
    obtain ⟨φ, rfl⟩ := hx
    obtain ⟨χ, e⟩ := exists_comb a φ z
    exact ⟨χ, by rw [pair_comb hh a φ z χ e, hz, add_zero]⟩

/-- Every element of the closed span is a limit of pairings. -/
theorem exists_seq (hh : IsWholeSpaceLGF h P) {η : Lp ℝ 2 P} (hη : η ∈ fieldSpan hh univ) : ∃ ψ : ℕ → TestRd0 d, Tendsto (fun n => pair hh (ψ n)) atTop (𝓝 η) := by
  obtain ⟨x, hx, hl⟩ := mem_closure_iff_seq_limit.1 (show η ∈ closure _ from hη)
  choose ψ hψ using fun n => exists_pair_of_mem_span hh (hx n)
  exact ⟨ψ, by simpa only [hψ] using hl⟩

variable [IsProbabilityMeasure P]

theorem norm_pair (hh : IsWholeSpaceLGF h P) (φ : TestRd0 d) : ‖pair hh φ‖ = logNorm φ.1 := by
  have hc : ⟪pair hh φ, pair hh φ⟫ = logCovRd φ.1 φ.1 := (LQGMetric.MarkovZB.inner_toLp_eq_cov (memLp_pair hh φ) (memLp_pair hh φ) (hh.centered φ)).trans (hh.covariance_eq φ φ)
  rw [logNorm, ← hc, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem norm_pair_sub (hh : IsWholeSpaceLGF h P) (φ ψ : TestRd0 d) : ‖pair hh φ - pair hh ψ‖ = logNorm (sub0 φ ψ).1 := by
  have e := pair_comb hh (-1) ψ φ (sub0 φ ψ) (by rw [neg_one_smul, neg_add_eq_sub]; rfl)
  rw [← norm_pair hh, e, neg_one_smul, neg_add_eq_sub]

/-- The covariance isometry, up to a constant, into `L²(|ζ|^{-d}dζ)`. -/
theorem exists_norm_pair_sub (hd : 1 ≤ d) (hh : IsWholeSpaceLGF h P) : ∃ a : ℝ, 0 < a ∧ ∀ φ ψ : TestRd0 d, ‖pair hh φ - pair hh ψ‖ = a * ‖J hd φ - J hd ψ‖ := by
  obtain ⟨a, ha, hn⟩ := exists_logNorm_eq hd
  refine ⟨a, ha, fun φ ψ => ?_⟩
  rw [norm_pair_sub, hn, FT_sub0, J, J, ← MemLp.toLp_sub, Lp.norm_toLp]

/-! ## The variable of a shift -/

theorem exists_shiftVar (hd : 1 ≤ d) (hh : IsWholeSpaceLGF h P) (f : TestRd d) : ∃ ξ ∈ fieldSpan hh univ, ∀ φ : TestRd0 d, ⟪ξ, pair hh φ⟫ = ∫ x, f x * φ.1 x := by
  obtain ⟨C, _, hC⟩ := exists_isCMBounded hd f.contDiff f.hasCompactSupport
  obtain ⟨Y, -, -, hY, hG, -⟩ := lgf_cameronMartin_aug hh ⟨f, f.continuous⟩ hC
  have hY2 : MemLp Y 2 P := (hG.hasGaussianLaw_eval (Sum.inl ())).memLp_two
  have : CompleteSpace (fieldSpan hh univ) := (isClosed_fieldSpan hh univ).completeSpace_coe
  refine ⟨(fieldSpan hh univ).orthogonalProjectionOnto (hY2.toLp Y), Subtype.coe_prop _, fun φ => ?_⟩
  have h1 := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (K := fieldSpan hh univ) ⟨pair hh φ, pair_mem hh (subset_univ _)⟩ (hY2.toLp Y)
  rw [Submodule.coe_inner] at h1
  refine h1.trans (Eq.trans ?_ (hY φ))
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hY2.coeFn_toLp, (memLp_pair hh φ).coeFn_toLp] with ω h2 h3
  change (pair hh φ : Ω → ℝ) ω = _ at h3
  rw [h2, h3]; simp [mul_comm]

/-- `ξ_f`: the variable in the closed span of the field with `E[ξ_f (h,φ)] = ∫ f φ`. -/
def shiftVar (hd : 1 ≤ d) (hh : IsWholeSpaceLGF h P) (f : TestRd d) : Lp ℝ 2 P := (exists_shiftVar hd hh f).choose

theorem shiftVar_mem (hd : 1 ≤ d) (hh : IsWholeSpaceLGF h P) (f : TestRd d) : shiftVar hd hh f ∈ fieldSpan hh univ := (exists_shiftVar hd hh f).choose_spec.1

theorem inner_shiftVar (hd : 1 ≤ d) (hh : IsWholeSpaceLGF h P) (f : TestRd d) (φ : TestRd0 d) : ⟪shiftVar hd hh f, pair hh φ⟫ = ∫ x, f x * φ.1 x := (exists_shiftVar hd hh f).choose_spec.2 φ

/-- Any other variable with the same pairings gives the same products with the closed span. -/
theorem inner_eq_shiftVar (hd : 1 ≤ d) (hh : IsWholeSpaceLGF h P) (f : TestRd d) {ξ : Lp ℝ 2 P} (hξ : ∀ φ : TestRd0 d, ⟪ξ, pair hh φ⟫ = ∫ x, f x * φ.1 x)
    {η : Lp ℝ 2 P} (hη : η ∈ fieldSpan hh univ) : ⟪η, ξ⟫ = ⟪η, shiftVar hd hh f⟫ := by
  obtain ⟨ψ, hψ⟩ := exists_seq hh hη
  refine tendsto_nhds_unique (hψ.inner tendsto_const_nhds) ((hψ.inner tendsto_const_nhds).congr fun n => ?_)
  rw [real_inner_comm, inner_shiftVar, ← hξ, real_inner_comm]

/-! ## The closure theorem -/

/-- **Closure in the Cameron–Martin space, with the shifts which vanish near `K`.** -/
theorem mem_fieldSpan_of_vanish (hd : 1 ≤ d) (hh : IsWholeSpaceLGF h P) {K U : Set (Rd d)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {η : Lp ℝ 2 P} (hη : η ∈ fieldSpan hh univ)
    (horth : ∀ f : TestRd d, (∀ᶠ x in 𝓝ˢ K, f x = 0) → ⟪η, shiftVar hd hh f⟫ = 0) : η ∈ fieldSpan hh U := by
  obtain ⟨a, ha, hn⟩ := exists_norm_pair_sub hd hh
  obtain ⟨ψ, hψ⟩ := exists_seq hh hη
  have hJ : CauchySeq fun n => J hd (ψ n) := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hψ.cauchySeq (a * ε) (mul_pos ha hε)
    refine ⟨N, fun m hm n hn' => ?_⟩
    have := hN m hm n hn'
    rw [dist_eq_norm, hn] at this
    rw [dist_eq_norm]; exact lt_of_mul_lt_mul_left this ha.le
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hJ
  have hu2 : MemLp u 2 (wt d) := Lp.memLp u
  have hlim : Tendsto (fun n => eLpNorm (FT (ψ n).1 - (u : Rd d → ℂ)) 2 (wt d)) atTop (𝓝 0) := by
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => FT (ψ n).1) (fun n => memLp_test hd (ψ n)) u hu2).1 ?_
    rwa [Lp.toLp_coeFn]
  have h0 : ∀ f : TestRd d, (∀ᶠ x in 𝓝ˢ K, f x = 0) → Tendsto (fun n => ∫ x, f x * (ψ n).1 x) atTop (𝓝 0) := fun f hf => by
    have h1 : Tendsto (fun n => ⟪pair hh (ψ n), shiftVar hd hh f⟫) atTop (𝓝 0) := horth f hf ▸ hψ.inner tendsto_const_nhds
    exact h1.congr fun n => by rw [real_inner_comm, inner_shiftVar]
  refine (Metric.mem_of_closed' (isClosed_fieldSpan hh U)).2 fun ε hε => ?_
  obtain ⟨χ, hχU, hχ⟩ := exists_test_near hd hK hU hKU hu2 hlim h0 (ε := ENNReal.ofReal (ε / a)) (ENNReal.ofReal_pos.2 (div_pos hε ha))
  refine ⟨pair hh χ, pair_mem hh hχU, ?_⟩
  have h1 : ‖pair hh χ - η‖ = a * ‖J hd χ - u‖ :=
    tendsto_nhds_unique (tendsto_const_nhds.sub hψ).norm (((tendsto_const_nhds.sub hu).norm.const_mul a).congr fun n => (hn χ (ψ n)).symm)
  have h2 : ‖J hd χ - u‖ < ε / a := by
    have e : J hd χ - u = ((memLp_test hd χ).sub hu2).toLp _ := by
      rw [MemLp.toLp_sub (memLp_test hd χ) hu2, Lp.toLp_coeFn]; rfl
    rw [e, Lp.norm_toLp]
    exact (ENNReal.lt_ofReal_iff_toReal_lt hχ.ne_top).1 hχ
  rw [dist_comm, dist_eq_norm, h1, mul_comm]
  exact (lt_div_iff₀ ha).1 h2

/-- **Closure in the Cameron–Martin space**: orthogonality to the shifts which are constant near `K`. -/
theorem mem_fieldSpan_of_const (hd : 1 ≤ d) (hh : IsWholeSpaceLGF h P) {K U : Set (Rd d)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {η : Lp ℝ 2 P} (hη : η ∈ fieldSpan hh univ)
    (horth : ∀ (f : TestRd d) (c : ℝ), (∀ᶠ x in 𝓝ˢ K, f x = c) → ⟪η, shiftVar hd hh f⟫ = 0) : η ∈ fieldSpan hh U :=
  mem_fieldSpan_of_vanish hd hh hK hU hKU hη fun f hf => horth f 0 hf

/-- An element of the Gaussian space which is orthogonal to the field on `U` is a limit of linear combinations of the shift variables `ξ_f`, `f` a test function which vanishes near the compact set `K ⊆ U`. -/
theorem mem_shiftSpan (hd : 1 ≤ d) (hh : IsWholeSpaceLGF h P) {K U : Set (Rd d)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {η : Lp ℝ 2 P} (hη : η ∈ fieldSpan hh univ)
    (horth : ∀ φ : TestRd0 d, tsupport (φ.1 : Rd d → ℝ) ⊆ U → ⟪η, pair hh φ⟫ = 0) :
    η ∈ (Submodule.span ℝ (shiftVar hd hh '' {f | ∀ᶠ x in 𝓝ˢ K, f x = 0})).topologicalClosure := by
  set S := (Submodule.span ℝ (shiftVar hd hh '' {f | ∀ᶠ x in 𝓝ˢ K, f x = 0})).topologicalClosure with hS
  have : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hSG : S ≤ fieldSpan hh univ := Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 (by rintro _ ⟨f, -, rfl⟩; exact shiftVar_mem hd hh f)) (isClosed_fieldSpan hh univ)
  set p : Lp ℝ 2 P := S.starProjection η with hp
  have hpS : p ∈ S := Submodule.starProjection_apply_mem _ _
  have hper : ∀ w ∈ S, ⟪η - p, w⟫ = 0 := fun w hw => Submodule.starProjection_inner_eq_zero η w hw
  have h1 : η - p ∈ fieldSpan hh U := mem_fieldSpan_of_vanish hd hh hK hU hKU (Submodule.sub_mem _ hη (hSG hpS)) fun f hf =>
    hper _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, hf, rfl⟩))
  have h2 : ∀ v ∈ fieldSpan hh U, ⟪η, v⟫ = 0 := by
    have hc : IsClosed {v : Lp ℝ 2 P | ⟪η, v⟫ = 0} := isClosed_eq (continuous_const.inner continuous_id) continuous_const
    refine fun v hv => closure_minimal (fun x hx => ?_) hc hv
    have : Submodule.span ℝ (pair hh '' {φ | tsupport (φ.1 : Rd d → ℝ) ⊆ U}) ≤ LinearMap.ker (innerₗ (Lp ℝ 2 P) η) :=
      Submodule.span_le.2 (by rintro _ ⟨φ, hφ, rfl⟩; exact horth φ hφ)
    exact this hx
  have h3 : ⟪η - p, η - p⟫ = 0 := by
    rw [inner_sub_right, hper p hpS, sub_zero, real_inner_comm, h2 _ h1]
  rwa [sub_eq_zero.1 (inner_self_eq_zero.1 h3)]

/-- **The closure in the Cameron–Martin space for the `ρ`-pinned field of the statement**, `Space d`. -/
theorem cameronMartin_closure (hd : 1 ≤ d) {ρ : PinDensity (PositiveQMetric.Space d)} {h : Ω → Dist (PositiveQMetric.Space d)} (hh : IsPinnedField ρ h P) {K U : Set (PositiveQMetric.Space d)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {η : Lp ℝ 2 P} (hη : η ∈ fieldSpan (Pin.field_iff.1 hh.field) univ)
    (horth : ∀ (f : TestRd d) (c : ℝ), (∀ᶠ x in 𝓝ˢ K, f x = c) → ⟪η, shiftVar hd (Pin.field_iff.1 hh.field) f⟫ = 0) : η ∈ fieldSpan (Pin.field_iff.1 hh.field) U :=
  mem_fieldSpan_of_const hd _ hK hU hKU hη horth

end StrongConfluence.Cma
