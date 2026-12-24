import SubcriticalLimit.StatementCheckForms

/-!
# Epigraph convergence and a common modulus give locally uniform convergence (deterministic)

In the paper this is the net argument at the end of Section 9.

`D i → D₀` in the topology of `LSCMetric (Space d)` along a countably generated filter `l` (for example `𝓝[<] c`, or `c` approached through the rational numbers below it), and the `D i` have a common modulus on every ball.

* `CommonModulus D l`: the hypothesis in the form `ε`, `δ`; `CommonModulus.of_omega`, `CommonModulus.of_log`: from a modulus function `ω_R`, and from the bound `C (log(1/|x-y|))^{-θ}` of `StB04`.
* `tendsto_joint`: `D i (x', y') → D₀ (x, y)` in `[0,∞]` as `i → l`, `(x', y') → (x, y)`. No finiteness is needed.
* `epigraph_modulus_uniform_scaled`: `sup_{K×K} |M i - N| → 0` if `D i = a i · M i`, `D₀ = a · N` with real factors `a i → a > 0`. The factor is the median in `StB06`.
* `epigraph_modulus_uniform`: the case `a i = 1`; `epigraph_modulus_uniform_omega`: the same for sequences and modulus functions `ω_R`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open PositiveQMetric
open HigherDimLQGMetric (ContMetric)
open scoped ENNReal

namespace SubcriticalLimit.B05

variable {d : ℕ} {ι : Type*}

/-- **A common modulus on every ball**: for all `R` and `ε > 0` there is `δ > 0` such that, for all `i` near the limit, `D i (x,y) ≤ ε` for `x, y` in the closed ball of radius `R` with `|x-y| < δ`. How near `i` must be may depend on `R` and `ε`. -/
def CommonModulus (D : ι → LSCMetric (Space d)) (l : Filter ι) : Prop :=
  ∀ R : ℝ, ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in l, ∀ x y : Space d, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖x - y‖ < δ → D i (x, y) ≤ ε

/-- From modulus functions `ω_R` with `ω_R(0+) = 0`. -/
theorem CommonModulus.of_omega {D : ι → LSCMetric (Space d)} {l : Filter ι}
    (h : ∀ R : ℝ, ∃ ω : ℝ → ℝ≥0∞, Tendsto ω (𝓝[>] 0) (𝓝 0) ∧ ∀ᶠ i in l, ∀ x y : Space d, ‖x‖ ≤ R → ‖y‖ ≤ R → x ≠ y → D i (x, y) ≤ ω ‖x - y‖) :
    CommonModulus D l := by
  intro R ε hε
  obtain ⟨ω, hω, hD⟩ := h R
  obtain ⟨δ, hδ, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (ENNReal.tendsto_nhds_zero.1 hω ε hε)
  refine ⟨δ, hδ, hD.mono fun i hi x y hx hy hxy => ?_⟩
  by_cases he : x = y
  · subst he
    exact (((D i).2.1.1 x).le).trans hε.le
  · exact (hi x y hx hy he).trans (hs ⟨norm_pos_iff.2 (sub_ne_zero.2 he), hxy⟩)

/-- From the logarithmic modulus of `StB04`, (1.4). -/
theorem CommonModulus.of_log {D : ι → LSCMetric (Space d)} {l : Filter ι} {θ : ℝ} (hθ : 0 < θ)
    (h : ∀ R : ℝ, ∃ C : ℝ, ∀ᶠ i in l, ∀ x y : Space d, ‖x‖ ≤ R → ‖y‖ ≤ R → 0 < ‖x - y‖ → ‖x - y‖ ≤ 1 / 2 →
      D i (x, y) ≤ ENNReal.ofReal (C * Real.log (1 / ‖x - y‖) ^ (-θ))) : CommonModulus D l := by
  have hlog : Tendsto (fun r : ℝ => Real.log (1 / r)) (𝓝[>] 0) atTop := by
    simpa only [one_div, Function.comp_def] using Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  refine .of_omega fun R => ?_
  obtain ⟨C, hC⟩ := h R
  refine ⟨fun r => if r ≤ 1 / 2 then ENNReal.ofReal (C * Real.log (1 / r) ^ (-θ)) else ⊤, ?_, hC.mono fun i hi x y hx hy hxy => ?_⟩
  · have h1 : Tendsto (fun r : ℝ => ENNReal.ofReal (C * Real.log (1 / r) ^ (-θ))) (𝓝[>] 0) (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (((tendsto_rpow_neg_atTop hθ).comp hlog).const_mul C)
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with r hr
    rw [ite_eq_left hr.2.le]
  · by_cases h2 : ‖x - y‖ ≤ 1 / 2
    · simpa only [ite_eq_left h2] using hi x y hx hy (norm_pos_iff.2 (sub_ne_zero.2 hxy)) h2
    · simp only [ite_eq_right h2, le_top]

/-- The modulus along two sequences with the same limit. -/
theorem CommonModulus.tendsto_zero {D : ι → LSCMetric (Space d)} {l : Filter ι} (h : CommonModulus D l) {u : ℕ → ι} (hu : Tendsto u atTop l)
    {x y : ℕ → Space d} {z : Space d} (hx : Tendsto x atTop (𝓝 z)) (hy : Tendsto y atTop (𝓝 z)) : Tendsto (fun n => D (u n) (x n, y n)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ, hδ, hD⟩ := h (‖z‖ + 1) ε hε
  have hxy : Tendsto (fun n => ‖x n - y n‖) atTop (𝓝 0) := by simpa using (hx.sub hy).norm
  filter_upwards [hu.eventually hD, hx.norm.eventually_le_const (lt_add_one ‖z‖), hy.norm.eventually_le_const (lt_add_one ‖z‖), hxy.eventually_lt_const hδ]
    with n h1 h2 h3 h4 using h1 _ _ h2 h3 h4

/-- **Continuous convergence**, with values in `[0,∞]`: `D i (x', y') → D₀ (x, y)` as `i → l` and `(x', y') → (x, y)`. -/
theorem tendsto_joint {l : Filter ι} [l.IsCountablyGenerated] {D : ι → LSCMetric (Space d)} {D₀ : LSCMetric (Space d)} (hD : Tendsto D l (𝓝 D₀))
    (hω : CommonModulus D l) (q : Space d × Space d) : Tendsto (fun p : ι × (Space d × Space d) => D p.1 p.2) (l ×ˢ 𝓝 q) (𝓝 (D₀ q)) := by
  refine tendsto_of_seq_tendsto fun u hu => ?_
  have h1 : Tendsto (fun n => (u n).1) atTop l := tendsto_fst.comp hu
  have h2 : Tendsto (fun n => (u n).2) atTop (𝓝 q) := tendsto_snd.comp hu
  obtain ⟨hL, hR⟩ := (LSCMetric.tendsto_iff_epigraphCriterion _ _).1 (hD.comp h1)
  obtain ⟨p, hp, hpD⟩ := hR q
  refine tendsto_of_le_liminf_of_limsup_le (hL _ q h2) ?_
  -- the recovery sequence `p`, moved to the given points
  have h3 : Tendsto (fun n => D (u n).1 ((u n).2.1, (p n).1) + D (u n).1 (p n) + D (u n).1 ((p n).2, (u n).2.2)) atTop (𝓝 (D₀ q)) := by
    simpa using ((hω.tendsto_zero h1 h2.fst_nhds hp.fst_nhds).add hpD).add (hω.tendsto_zero h1 hp.snd_nhds h2.snd_nhds)
  refine (limsup_le_limsup (.of_forall fun n => ?_)).trans h3.limsup_eq.le
  exact ((D (u n).1).toExtMetric.triangle _ (p n).2 _).trans (add_le_add ((D (u n).1).toExtMetric.triangle _ (p n).1 _) le_rfl)

/-- **`B05Epigraph` with real factors**: `D i = a i · M i`, `D₀ = a · N`, `a i → a > 0`. In `StB06`, `D ζ = B^ζ_h`, `a ζ` is the median of `B^ζ_h(0,e₁)` and `M ζ = D^ζ_h`. -/
theorem epigraph_modulus_uniform_scaled {l : Filter ι} [l.IsCountablyGenerated] {D : ι → LSCMetric (Space d)} {D₀ : LSCMetric (Space d)}
    (hD : Tendsto D l (𝓝 D₀)) (hω : CommonModulus D l) {a : ι → ℝ} {a₀ : ℝ} (ha : Tendsto a l (𝓝 a₀)) (ha₀ : 0 < a₀) {M : ι → ContMetric d} {N : ContMetric d}
    (hM : ∀ᶠ i in l, ∀ x y : Space d, D i (x, y) = ENNReal.ofReal (a i * (M i).1 (x, y))) (hN : ∀ x y : Space d, D₀ (x, y) = ENNReal.ofReal (a₀ * N.1 (x, y)))
    {K : Set (Space d)} (hK : IsCompact K) : Tendsto (fun i => supDiff K (M i) N) l (𝓝 0) := by
  have nonneg : ∀ (M : ContMetric d) (p : Space d × Space d), 0 ≤ M.1 p := fun M p => by
    have h1 := M.2.triangle p.1 p.2 p.1
    rw [M.2.self_eq_zero, M.2.symm p.2 p.1] at h1
    change 0 ≤ M.1 (p.1, p.2)
    linarith
  rw [ST.tendsto_supDiff_iff]
  refine (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (hK.prod hK)).1 (TendstoLocallyUniformly.tendstoLocallyUniformlyOn ?_)
  refine tendstoLocallyUniformly_iff_forall_tendsto.2 fun q => ?_
  have h1 : Tendsto (fun p : ι × (Space d × Space d) => (a p.1)⁻¹ * (D p.1 p.2).toReal) (l ×ˢ 𝓝 q) (𝓝 (N.1 q)) := by
    have h2 := (ENNReal.tendsto_toReal (by rw [show D₀ q = _ from hN q.1 q.2]; exact ENNReal.ofReal_ne_top)).comp (tendsto_joint hD hω q)
    have h3 := ((ha.inv₀ ha₀.ne').comp (tendsto_fst (g := 𝓝 q))).mul h2
    rwa [show D₀ q = _ from hN q.1 q.2, ENNReal.toReal_ofReal (mul_nonneg ha₀.le (nonneg N _)), inv_mul_cancel_left₀ ha₀.ne'] at h3
  have h4 : Tendsto (fun p : ι × (Space d × Space d) => (M p.1).1 p.2) (l ×ˢ 𝓝 q) (𝓝 (N.1 q)) := by
    refine h1.congr' ?_
    filter_upwards [tendsto_fst.eventually hM, tendsto_fst.eventually (ha.eventually_const_lt ha₀)] with p hp hp0
    rw [show D p.1 p.2 = _ from hp p.2.1 p.2.2, ENNReal.toReal_ofReal (mul_nonneg hp0.le (nonneg _ _)), inv_mul_cancel_left₀ hp0.ne']
  exact (((N.1.continuous.tendsto q).comp tendsto_snd).prodMk_nhds h4).mono_right (nhds_le_uniformity _)

/-- **`B05Epigraph` (Epigraph convergence and a common modulus give locally uniform convergence).** `D i → D₀` in the topology of `LSCMetric`, the `D i` have a common modulus on every ball, and `D i`, `D₀` are the finite continuous metrics `M i`, `N`. Then `sup_{x,y ∈ K} |M i (x,y) - N(x,y)| → 0` for every compact `K`. -/
theorem epigraph_modulus_uniform {l : Filter ι} [l.IsCountablyGenerated] {D : ι → LSCMetric (Space d)} {D₀ : LSCMetric (Space d)}
    (hD : Tendsto D l (𝓝 D₀)) (hω : CommonModulus D l) {M : ι → ContMetric d} {N : ContMetric d}
    (hM : ∀ᶠ i in l, ∀ x y : Space d, D i (x, y) = ENNReal.ofReal ((M i).1 (x, y))) (hN : ∀ x y : Space d, D₀ (x, y) = ENNReal.ofReal (N.1 (x, y)))
    {K : Set (Space d)} (hK : IsCompact K) : Tendsto (fun i => supDiff K (M i) N) l (𝓝 0) :=
  epigraph_modulus_uniform_scaled hD hω (a := fun _ => 1) tendsto_const_nhds one_pos (by simpa only [one_mul] using hM) (by simpa only [one_mul] using hN) hK

/-- `B05Epigraph` for sequences, and a modulus `ω_R` for all `k`. -/
theorem epigraph_modulus_uniform_omega {D : ℕ → LSCMetric (Space d)} {D₀ : LSCMetric (Space d)} {M : ℕ → ContMetric d} {N : ContMetric d}
    (hM : ∀ k, ∀ x y : Space d, D k (x, y) = ENNReal.ofReal ((M k).1 (x, y))) (hN : ∀ x y : Space d, D₀ (x, y) = ENNReal.ofReal (N.1 (x, y)))
    (hD : Tendsto D atTop (𝓝 D₀)) {ω : ℝ → ℝ → ℝ} (hω : ∀ R, Tendsto (ω R) (𝓝[>] 0) (𝓝 0))
    (h : ∀ R k, ∀ x y : Space d, ‖x‖ ≤ R → ‖y‖ ≤ R → x ≠ y → (M k).1 (x, y) ≤ ω R ‖x - y‖) {K : Set (Space d)} (hK : IsCompact K) :
    Tendsto (fun k => supDiff K (M k) N) atTop (𝓝 0) :=
  epigraph_modulus_uniform hD (.of_omega fun R => ⟨fun r => ENNReal.ofReal (ω R r), by simpa using ENNReal.tendsto_ofReal (hω R),
    .of_forall fun k x y hx hy hxy => (hM k x y).trans_le (ENNReal.ofReal_le_ofReal (h R k x y hx hy hxy))⟩) (.of_forall hM) hN hK

/-! ### Tests -/

/-- The hypothesis is not contradictory: a constant family of one finite continuous metric has a common modulus. -/
theorem commonModulus_const {D : LSCMetric (Space d)} {N : ContMetric d} (hN : ∀ x y : Space d, D (x, y) = ENNReal.ofReal (N.1 (x, y))) (l : Filter ι) :
    CommonModulus (fun _ => D) l := by
  intro R ε hε
  obtain ⟨e, he, hle⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e ≤ ε := by
    obtain ⟨r, h0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    exact ⟨r, by exact_mod_cast h0, by simpa using hr.le⟩
  have hc := ((isCompact_closedBall (0 : Space d) R).prod (isCompact_closedBall (0 : Space d) R)).uniformContinuousOn_of_continuous N.1.continuous.continuousOn
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hc e he
  refine ⟨δ, hδ, .of_forall fun _ x y hx hy hxy => ?_⟩
  have h1 := h (x, y) ⟨by simpa using hx, by simpa using hy⟩ (y, y) ⟨by simpa using hy, by simpa using hy⟩ (by simpa [Prod.dist_eq, dist_eq_norm, hδ] using hxy)
  have h2 : N.1 (y, y) = 0 := N.2.self_eq_zero y
  rw [h2, dist_zero_right, Real.norm_eq_abs] at h1
  exact (hN x y).trans_le ((ENNReal.ofReal_le_ofReal ((le_abs_self _).trans h1.le)).trans hle)

/-- The filter of `StB06`: `c` approached from below through the rational numbers. -/
example (c : ℝ) : (𝓝[range ((↑) : ℚ → ℝ) ∩ Iio c] c).IsCountablyGenerated := inferInstance

end SubcriticalLimit.B05
