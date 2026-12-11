import PositiveQMetric.Interfaces.I12CloseCharacter
import HigherDimLQGMetric.Field.SphereBump
import HigherDimLQGMetric.Thm13.Coupling

/-!
# IF-12-c: affine images of canonical rules are canonical (the coupling half of 13.11)

Proposition 13.11, paper text lines 3330–3333: "The family of normalized
deterministic recenterings and rescalings of canonical weak assignments is
closed under enhanced subsequential limits whenever its quantitative constants
are uniform." Proposition 13.33's proof applies it to `E^[r]`, and SV-19.5's
translation step applies it to recenterings.

For the affine map `A(x) = r x + z` and a canonical rule `D`, this file builds
an explicit joint coupled LFPP limit for the transformed rule
`E_g(x,y) = b⁻¹ D_{g(A⁻¹·)}(Ax, Ay)` (`i12cAffineRule`). The deterministic
`b > 0` is a subsequential limit of the bounded normalizer ratios
`r a_{ε/r}/a_ε`. The result is `i12c_canonical_affine`. Ingredients:

* the affine transform of separating lsc metrics and of epigraph convergence
  (scalars converging in `(0,∞)`, a homeomorphism of the base, subsequences),
  hence of `BorelRule` (Lemma A.4's sequential topology);
* convergence of the spherical averages of the coupled fields along a
  subsequence (`i12c_sphereAvg_subseq`). Mollified sphere averages are test
  pairings (`HigherDimLQGMetric.sphereAvgSeq_eq_apply_sphBump`); every field
  has the pinned law; the convergence is first in probability, then a.s. along
  a subsequence;
* the exact affine LFPP identity (`S11.lfppDistance_affine`).

The `PreStrong` half (deterministic transport of the axioms of Definition 1.1
under `A`) is separate.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric.Interfaces

open Assembly

local instance i12tEpiMeasurableSpace {α : Type*} [TopologicalSpace α] [LocallyCompactSpace α]
    [SecondCountableTopology α] : MeasurableSpace (Appendix.EpigraphFun α) := borel _

local instance i12tEpiBorelSpace {α : Type*} [TopologicalSpace α] [LocallyCompactSpace α]
    [SecondCountableTopology α] : BorelSpace (Appendix.EpigraphFun α) := ⟨rfl⟩

/-! ## Epigraph convergence under scalars, homeomorphisms and subsequences -/

/-- Epigraph convergence is preserved by multiplying with scalars converging in
`(0,∞)` and by composing with a homeomorphism of the base. -/
theorem i12c_epiConverges_smul_comp {α : Type*} [TopologicalSpace α]
    {F : ℕ → α → ℝ≥0∞} {f : α → ℝ≥0∞} (hF : EpiConverges F f) (Φ : α ≃ₜ α)
    {s : ℕ → ℝ≥0∞} {s₀ : ℝ≥0∞} (hs : Tendsto s atTop (𝓝 s₀)) (hs0 : s₀ ≠ 0)
    (hstop : s₀ ≠ ⊤) :
    EpiConverges (fun n q => s n * F n (Φ q)) (fun q => s₀ * f (Φ q)) := by
  refine ⟨fun p q hp => ?_, fun q => ?_⟩
  · have hΦ : Tendsto (fun n => Φ (p n)) atTop (𝓝 (Φ q)) :=
      (Φ.continuous.tendsto q).comp hp
    have hL := hF.1 (fun n => Φ (p n)) (Φ q) hΦ
    set u : ℕ → ℝ≥0∞ := fun n => F n (Φ (p n))
    set L := liminf u atTop
    -- `s' L ≤ liminf (s_n u_n)` for every `s' < s₀`
    have hbound : ∀ s' < s₀, s' * L ≤ liminf (fun n => s n * u n) atTop := by
      intro s' hs'
      have hev : ∀ᶠ n in atTop, s' * u n ≤ s n * u n := by
        filter_upwards [hs.eventually (lt_mem_nhds hs')] with n hn
        exact mul_le_mul_left hn.le _
      calc s' * L = liminf (fun n => s' * u n) atTop :=
            (ENNReal.liminf_const_mul_of_ne_top (ne_top_of_lt hs')).symm
        _ ≤ _ := liminf_le_liminf hev
    have hne : (𝓝[<] s₀).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.mpr hs0⟩
    have hlim : Tendsto (fun s' => s' * L) (𝓝[<] s₀) (𝓝 (s₀ * L)) :=
      ENNReal.Tendsto.mul_const (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) (Or.inl hs0)
    have h1 : s₀ * L ≤ liminf (fun n => s n * u n) atTop :=
      le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun s' hs' => hbound s' hs')
    exact (mul_le_mul_right hL _).trans h1
  · obtain ⟨w, hw, hFw⟩ := hF.2 (Φ q)
    refine ⟨fun n => Φ.symm (w n), ?_, ?_⟩
    · have := (Φ.symm.continuous.tendsto (Φ q)).comp hw
      simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using this
    · simp only [Homeomorph.apply_symm_apply]
      exact ENNReal.Tendsto.mul hs (Or.inl hs0) hFw (Or.inr hstop)

/-- The affine homeomorphism `(x,y) ↦ (rx+z, ry+z)` of pairs. -/
def i12cPairHomeo {d : ℕ} (r : Scale) (z : Space d) : (Space d × Space d) ≃ₜ (Space d × Space d) :=
  (S11.affineHomeo r z).prodCongr (S11.affineHomeo r z)

theorem i12cPairHomeo_apply {d : ℕ} (r : Scale) (z : Space d) (q : Space d × Space d) :
    i12cPairHomeo r z q = (r.1 • q.1 + z, r.1 • q.2 + z) := rfl

/-! ## The affine transform of separating lsc metrics and of rules -/

/-- `(c · M)(r x + z, r y + z)`, a separating lsc metric. -/
def i12cAffineMetric {d : ℕ} (r : Scale) (z : Space d) (c : Scale)
    (M : LSCMetric (Space d)) : LSCMetric (Space d) :=
  ⟨fun q => ENNReal.ofReal c.1 * M (i12cPairHomeo r z q), by
    refine ⟨fun x => ?_, fun x y hxy => ?_, fun x y => ?_, fun x y w => ?_⟩
    · simp only [i12cPairHomeo_apply, M.2.1.1, mul_zero]
    · rcases mul_eq_zero.mp hxy with h | h
      · exact absurd h (ENNReal.ofReal_pos.mpr c.2).ne'
      · have h' := M.2.1.2.1 _ _ h
        exact (S11.affineHomeo r z).injective h'
    · simp only [i12cPairHomeo_apply]
      rw [M.2.1.2.2.1]
    · simp only [i12cPairHomeo_apply]
      rw [← mul_add]
      exact mul_le_mul_right (M.2.1.2.2.2 _ _ _) _,
   (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp_lowerSemicontinuous
      (M.2.2.comp (i12cPairHomeo r z).continuous) fun _ _ h => mul_le_mul_right h _⟩

theorem i12cAffineMetric_apply {d : ℕ} (r : Scale) (z : Space d) (c : Scale)
    (M : LSCMetric (Space d)) (x y : Space d) :
    i12cAffineMetric r z c M (x, y) = ENNReal.ofReal c.1 * M (r.1 • x + z, r.1 • y + z) := rfl

/-- The transformed rule `E_g(x,y) = c · D_{g(A⁻¹·)}(Ax, Ay)`, `A x = r x + z`.
With `z = 0` it is `c · E^[r]` of Proposition 13.33; with `r = 1` it is `c · E^{(z)}`. -/
def i12cAffineRule (p : Parameters) (D : Rule p) (r : Scale) (z : Space p.d) (c : Scale) :
    Rule p := fun g =>
  i12cAffineMetric r z c (D (HigherDimLQGMetric.affineComp r.1⁻¹ (-(r.1⁻¹ • z)) g))

/-- The affine transform on Lemma A.4's epigraph space. -/
def i12cEpiAffine {d : ℕ} (r : Scale) (z : Space d) (c : Scale)
    (f : Appendix.EpigraphFun (Space d × Space d)) : Appendix.EpigraphFun (Space d × Space d) :=
  ⟨fun q => ENNReal.ofReal c.1 * f (i12cPairHomeo r z q),
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp_lowerSemicontinuous
      (f.2.comp (i12cPairHomeo r z).continuous) fun _ _ h => mul_le_mul_right h _⟩

theorem i12c_continuous_epiAffine {d : ℕ} (r : Scale) (z : Space d) (c : Scale) :
    Continuous (i12cEpiAffine r z c) := by
  rw [continuous_iff_seqContinuous]
  intro F f hF
  rw [Appendix.EpigraphFun.tendsto_iff_epiConverges] at hF ⊢
  exact i12c_epiConverges_smul_comp (F := fun n => (F n : Space d × Space d → ℝ≥0∞)) hF
    (i12cPairHomeo r z) tendsto_const_nhds (ENNReal.ofReal_pos.mpr c.2).ne' ENNReal.ofReal_ne_top

/-- **`BorelRule` transport.** -/
theorem i12c_borelRule_affine (p : Parameters) {D : Rule p} (hD : BorelRule D) (r : Scale)
    (z : Space p.d) (c : Scale) : BorelRule (i12cAffineRule p D r z c) := by
  have h1 : (fun g => epi (i12cAffineRule p D r z c g)) =
      fun g => i12cEpiAffine r z c (epi (D (HigherDimLQGMetric.affineComp r.1⁻¹ (-(r.1⁻¹ • z)) g))) :=
    rfl
  unfold BorelRule
  rw [h1]
  exact (i12c_continuous_epiAffine r z c).measurable.comp
    (hD.comp (HigherDimLQGMetric.Measurable.affineComp measurable_id _ _))

/-! ## Spherical averages of coupled fields -/

/-- **Spherical averages pass to coupled limits along a subsequence.** If fields
with the pinned law converge almost surely on every test function to a field
with the pinned law, then for fixed `r > 0, z` a subsequence of their spherical
averages `h_r(z)` converges almost surely. Mollified sphere averages are test
pairings (`sphereAvgSeq_eq_apply_sphBump`); under the pinned law they converge
to `h_r(z)` (`sphereAvg_spec`), uniformly in the index because every field has
the same law; this gives convergence in probability. -/
theorem i12c_sphereAvg_subseq {d : ℕ} (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : ℕ → Ω → Distribution d)
    (G : Ω → Distribution d)
    (hF : ∀ n, Measurable (F n) ∧ P.map (F n) = HigherDimLQGMetric.normLGFLaw d)
    (hG : Measurable G ∧ P.map G = HigherDimLQGMetric.normLGFLaw d)
    (hconv : ∀ᵐ ω ∂P, ∀ ψ : Test d, Tendsto (fun n => F n ω ψ) atTop (𝓝 (G ω ψ)))
    (r : ℝ) (hr : 0 < r) (z : Space d) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P,
      Tendsto (fun n => HigherDimLQGMetric.sphereAvg (F (φ n) ω) r z) atTop
        (𝓝 (HigherDimLQGMetric.sphereAvg (G ω) r z)) := by
  have hspec := HigherDimLQGMetric.normLGFLaw_spec_holds d hd
  have : IsProbabilityMeasure (HigherDimLQGMetric.normLGFLaw d) := hspec.1
  set μ := HigherDimLQGMetric.normLGFLaw d
  set Y : Distribution d → ℝ := fun h => HigherDimLQGMetric.sphereAvg h r z
  set Ym : ℕ → Distribution d → ℝ := fun m h => HigherDimLQGMetric.sphereAvgSeq h r z m
  have hYm : ∀ m, Measurable (Ym m) := fun m =>
    HigherDimLQGMetric.measurable_sphereAvgSeq_left r z m
  have hY : Measurable Y := HigherDimLQGMetric.measurable_sphereAvg_left r z
  have hae : ∀ᵐ h ∂μ, Tendsto (fun m => Ym m h) atTop (𝓝 (Y h)) :=
    HigherDimLQGMetric.sphereAvg_spec d hd μ id hspec.2.1.1.isLGFPlusCont r hr z
  have hmeasμ : TendstoInMeasure μ Ym atTop Y :=
    tendstoInMeasure_of_tendsto_ae (fun m => (hYm m).aestronglyMeasurable) hae
  have hpair : ∀ m h, Ym m h = h (HigherDimLQGMetric.sphBump m z r) := fun m h =>
    HigherDimLQGMetric.sphereAvgSeq_eq_apply_sphBump h r z m
  -- the law of every field is `μ`
  have hlawF : ∀ n (S : Set (Distribution d)), MeasurableSet S → P (F n ⁻¹' S) = μ S := by
    intro n S hS
    rw [← (hF n).2, Measure.map_apply (hF n).1 hS]
  have hlawG : ∀ (S : Set (Distribution d)), MeasurableSet S → P (G ⁻¹' S) = μ S := by
    intro S hS
    rw [← hG.2, Measure.map_apply hG.1 hS]
  have hTIM : TendstoInMeasure P (fun n ω => Y (F n ω)) atTop (fun ω => Y (G ω)) := by
    intro δ hδ
    rw [ENNReal.tendsto_nhds_zero]
    intro η hη
    have h3 : (0 : ℝ≥0∞) < δ / 3 := ENNReal.div_pos hδ.ne' (by norm_num)
    have hη3 : (0 : ℝ≥0∞) < η / 3 := ENNReal.div_pos hη.ne' (by norm_num)
    obtain ⟨m, hm⟩ := ((hmeasμ (δ / 3) h3).eventually (gt_mem_nhds hη3)).exists
    -- the fixed pairing converges in probability
    have hpm : TendstoInMeasure P (fun n ω => Ym m (F n ω)) atTop (fun ω => Ym m (G ω)) := by
      refine tendstoInMeasure_of_tendsto_ae
        (fun n => ((hYm m).comp (hF n).1).aestronglyMeasurable) ?_
      filter_upwards [hconv] with ω hω
      simp only [hpair]
      exact hω _
    have hS : MeasurableSet {h : Distribution d | δ / 3 ≤ edist (Ym m h) (Y h)} :=
      measurableSet_le measurable_const ((hYm m).edist hY)
    filter_upwards [(hpm (δ / 3) h3).eventually (ge_mem_nhds hη3)] with n hn
    have hincl : {ω | δ ≤ edist (Y (F n ω)) (Y (G ω))} ⊆
        (F n ⁻¹' {h | δ / 3 ≤ edist (Ym m h) (Y h)} ∪
          {ω | δ / 3 ≤ edist (Ym m (F n ω)) (Ym m (G ω))}) ∪
          G ⁻¹' {h | δ / 3 ≤ edist (Ym m h) (Y h)} := by
      intro ω hω
      by_contra hcon
      simp only [mem_union, mem_preimage, mem_ofPred_eq, not_or, not_le] at hcon
      obtain ⟨⟨h1, h2⟩, h3'⟩ := hcon
      have htri : edist (Y (F n ω)) (Y (G ω)) ≤
          edist (Ym m (F n ω)) (Y (F n ω)) + edist (Ym m (F n ω)) (Ym m (G ω)) +
            edist (Ym m (G ω)) (Y (G ω)) := by
        calc edist (Y (F n ω)) (Y (G ω))
            ≤ edist (Y (F n ω)) (Ym m (F n ω)) + edist (Ym m (F n ω)) (Y (G ω)) :=
              edist_triangle _ _ _
          _ ≤ edist (Y (F n ω)) (Ym m (F n ω)) +
              (edist (Ym m (F n ω)) (Ym m (G ω)) + edist (Ym m (G ω)) (Y (G ω))) := by
              gcongr; exact edist_triangle _ _ _
          _ = _ := by rw [edist_comm (Y (F n ω)), add_assoc]
      have hlt : edist (Y (F n ω)) (Y (G ω)) < δ := by
        calc edist (Y (F n ω)) (Y (G ω)) ≤ _ := htri
          _ < δ / 3 + δ / 3 + δ / 3 := by
              gcongr
          _ = δ := ENNReal.add_thirds δ
      exact absurd hω (not_le.mpr hlt)
    calc P {ω | δ ≤ edist (Y (F n ω)) (Y (G ω))}
        ≤ P (F n ⁻¹' {h | δ / 3 ≤ edist (Ym m h) (Y h)}) +
            P {ω | δ / 3 ≤ edist (Ym m (F n ω)) (Ym m (G ω))} +
            P (G ⁻¹' {h | δ / 3 ≤ edist (Ym m h) (Y h)}) :=
          (measure_mono hincl).trans ((measure_union_le _ _).trans
            (add_le_add (measure_union_le _ _) le_rfl))
      _ ≤ η / 3 + η / 3 + η / 3 := by
          rw [hlawF n _ hS, hlawG _ hS]
          exact add_le_add (add_le_add hm.le hn) hm.le
      _ = η := ENNReal.add_thirds η
  exact hTIM.exists_seq_tendsto_ae

/-! ## The exact affine LFPP identity and the normalizer ratios -/

/-- The normalized affine image of a field, `h(r·+z) − h_r(z)`. -/
def i12cNormAffine {d : ℕ} (r : Scale) (z : Space d) (h : Distribution d) : Distribution d :=
  HigherDimLQGMetric.addConst (HigherDimLQGMetric.affineComp r.1 z h)
    (-HigherDimLQGMetric.sphereAvg h r.1 z)

theorem i12c_measurable_normAffine {d : ℕ} (r : Scale) (z : Space d) :
    Measurable (i12cNormAffine (d := d) r z) :=
  HigherDimLQGMetric.Measurable.addConst
    (HigherDimLQGMetric.Measurable.affineComp measurable_id r.1 z)
    ((HigherDimLQGMetric.measurable_sphereAvg_left r.1 z).neg)

theorem i12c_map_normAffine (p : Parameters) (r : Scale) (z : Space p.d) :
    (HigherDimLQGMetric.normLGFLaw p.d).map (i12cNormAffine r z) =
      HigherDimLQGMetric.normLGFLaw p.d := by
  have := (s19_isNormalizedLGF_id p).map_affineComp_sub_sphereAvg (s19_two_le_dim p) r.2 z
  rw [Measure.map_id] at this
  exact this

/-- Exact affine LFPP scaling of the normalized distance:
`a_ε⁻¹ D^ε_h(rx+z, ry+z) = (r a_{ε/r}/a_ε) e^{ξh_r(z)} · a_{ε/r}⁻¹ D^{ε/r}_{h(r·+z)−h_r(z)}(x,y)`. -/
theorem i12c_normalizedLFPP_affine (p : Parameters) (ε r : Scale) (z : Space p.d)
    (h : Distribution p.d) (q : Space p.d × Space p.d) :
    normalizedLFPP p ε h (i12cPairHomeo r z q) =
      ENNReal.ofReal (r.1 * a p (S11.divScale ε r) / a p ε *
          Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r.1 z)) *
        normalizedLFPP p (S11.divScale ε r) (i12cNormAffine r z h) q := by
  have ha := (i01_holds p).1
  have hδ := ha (S11.divScale ε r)
  have hε := ha ε
  have h1 := S11.lfppDistance_affine p.ξ.1 p.ρ ε r h z
    (HigherDimLQGMetric.sphereAvg h r.1 z) q.1 q.2
  rw [i12cPairHomeo_apply]
  unfold normalizedLFPP i12cNormAffine
  simp only
  rw [h1, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hε.le),
    ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg (mul_nonneg r.2.le hδ.le) hε.le)
      (Real.exp_pos _).le)]
  congr 2
  field_simp

/-- The prelimit normalizer ratios `r a_{ε/r}/a_ε` are bounded above and below by
positive constants, uniformly in `ε ≤ min(1, r)` (Theorem 11.1(1)). -/
theorem i12c_ratio_bounds (p : Parameters) (est : UniformEstimates p) (r : Scale) :
    ∃ L U : ℝ, 0 < L ∧ ∀ ε : Scale, ε.1 ≤ 1 → ε.1 ≤ r.1 →
      L ≤ r.1 * a p (S11.divScale ε r) / a p ε ∧ r.1 * a p (S11.divScale ε r) / a p ε ≤ U := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hbd⟩ := est.1 1 one_pos
  have ha := (i01_holds p).1
  have hr := r.2
  rcases le_total r.1 1 with hr1 | hr1
  · refine ⟨r.1 * (c₀ * r.1⁻¹ ^ (χ p - 1)), r.1 * (C₀ * r.1⁻¹ ^ (χ p + 1)), by positivity,
      fun ε hε1 hεr => ?_⟩
    have hε0 := ε.2
    have hyx : ε.1 ≤ ε.1 / r.1 := le_div_self hε0.le hr hr1
    have hx1 : ε.1 / r.1 ≤ 1 := (div_le_one hr).mpr hεr
    obtain ⟨h1, h2⟩ := S13.normalizer_ratio_bounds p hbd hε0 hyx hx1
    have hxy : ε.1 / r.1 / ε.1 = r.1⁻¹ := by field_simp
    rw [hxy] at h1 h2
    have hδ : a p (S11.divScale ε r) / a p ε =
        a p ⟨ε.1 / r.1, hε0.trans_le hyx⟩ / a p ⟨ε.1, hε0⟩ := rfl
    rw [mul_div_assoc, hδ]
    exact ⟨mul_le_mul_of_nonneg_left h1 hr.le, mul_le_mul_of_nonneg_left h2 hr.le⟩
  · have hU : 0 < c₀ * r.1 ^ (χ p - 1) := by positivity
    have hL : 0 < C₀ * r.1 ^ (χ p + 1) := by positivity
    refine ⟨r.1 * (C₀ * r.1 ^ (χ p + 1))⁻¹, r.1 * (c₀ * r.1 ^ (χ p - 1))⁻¹, by positivity,
      fun ε hε1 _ => ?_⟩
    have hε0 := ε.2
    have hy0 : 0 < ε.1 / r.1 := div_pos hε0 hr
    have hyx : ε.1 / r.1 ≤ ε.1 := div_le_self hε0.le hr1
    obtain ⟨h1, h2⟩ := S13.normalizer_ratio_bounds p hbd hy0 hyx hε1
    have hxy : ε.1 / (ε.1 / r.1) = r.1 := by field_simp
    rw [hxy] at h1 h2
    have hδ : a p (S11.divScale ε r) = a p ⟨ε.1 / r.1, hy0⟩ := rfl
    have haε : a p ε = a p ⟨ε.1, hy0.trans_le hyx⟩ := rfl
    have hpos1 := ha ⟨ε.1 / r.1, hy0⟩
    have hpos2 := ha ε
    rw [← haε] at h1 h2
    rw [mul_div_assoc, hδ]
    constructor
    · apply mul_le_mul_of_nonneg_left _ hr.le
      rw [le_div_iff₀ hpos2, inv_mul_eq_div, div_le_iff₀ hL]
      rw [div_le_iff₀ hpos1] at h2
      linarith
    · apply mul_le_mul_of_nonneg_left _ hr.le
      rw [div_le_iff₀ hpos2, inv_mul_eq_div, le_div_iff₀ hU]
      rw [le_div_iff₀ hpos1] at h1
      linarith

/-- Epigraph convergence of lower semicontinuous functions passes to subsequences
(Lemma A.4's sequential topology). -/
theorem i12c_epiConverges_subseq {α : Type*} [TopologicalSpace α] [LocallyCompactSpace α]
    [SecondCountableTopology α] {F : ℕ → α → ℝ≥0∞} {f : α → ℝ≥0∞}
    (hFl : ∀ n, LowerSemicontinuous (F n)) (hfl : LowerSemicontinuous f)
    (hF : EpiConverges F f) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    EpiConverges (fun n => F (ψ n)) f := by
  have h := (Appendix.EpigraphFun.tendsto_iff_epiConverges
    (F := fun n => (⟨F n, hFl n⟩ : Appendix.EpigraphFun α)) (f := ⟨f, hfl⟩)).mpr hF
  exact (Appendix.EpigraphFun.tendsto_iff_epiConverges).mp (h.comp hψ.tendsto_atTop)

theorem i12c_lsc_normalizedLFPP (p : Parameters) (ε : Scale) (h : Distribution p.d) :
    LowerSemicontinuous (normalizedLFPP p ε h) :=
  ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
    (continuous_lfppDistance p.ξ.1 p.ρ ε h)).lowerSemicontinuous

/-- `affineComp r⁻¹ (−r⁻¹z)` inverts `h ↦ h(r·+z) − c` up to the constant. -/
theorem i12c_affineComp_inv_normAffine {d : ℕ} (r : Scale) (z : Space d) (h : Distribution d) :
    HigherDimLQGMetric.affineComp r.1⁻¹ (-(r.1⁻¹ • z)) (i12cNormAffine r z h) =
      HigherDimLQGMetric.addConst h (-HigherDimLQGMetric.sphereAvg h r.1 z) := by
  unfold i12cNormAffine
  rw [HigherDimLQGMetric.affineComp_addConst (inv_pos.mpr r.2),
    HigherDimLQGMetric.affineComp_affineComp, mul_inv_cancel₀ r.2.ne', smul_neg, smul_smul,
    mul_inv_cancel₀ r.2.ne', one_smul, neg_add_cancel, HigherDimLQGMetric.affineComp_one_zero]

/-- **The coupling half of Proposition 13.11 for the affine map `x ↦ rx+z`.** For a
canonical `PreStrong` rule `D` there is a deterministic `b > 0` such that the
transformed rule `b⁻¹ · D_{g(A⁻¹·)}(A·, A·)` is again `Canonical`: an explicit
joint coupled LFPP limit is built on the same probability space, along a
subsequence, from the fields `h_n(r·+z) − (h_n)_r(z)` at cutoffs `ε_n/r`. -/
theorem i12c_canonical_affine_of_ratio (p : Parameters) (D : Rule p)
    (hD : Canonical p D) (hPre : PreStrong p D) (r : Scale) (z : Space p.d)
    (hratio : ∃ L U : ℝ, 0 < L ∧ ∀ ε : Scale, ε.1 ≤ 1 → ε.1 ≤ r.1 →
      L ≤ r.1 * a p (S11.divScale ε r) / a p ε ∧ r.1 * a p (S11.divScale ε r) / a p ε ≤ U) :
    ∃ b : Scale, Canonical p (i12cAffineRule p D r z ⟨b.1⁻¹, inv_pos.mpr b.2⟩) := by
  have hd : 2 ≤ p.d := s19_two_le_dim p
  obtain ⟨hBorel, ε, C, hC, hae⟩ := hD
  obtain ⟨hε, hP, hfields, hfield, hlaw, _hmetric, hconv⟩ := hC
  have := hP
  have hμ := s19_normLGFLaw_prob p
  -- spherical averages along a subsequence
  obtain ⟨φ₁, hφ₁, hX⟩ := i12c_sphereAvg_subseq hd C.P C.fields C.field hfields
    ⟨hfield, hlaw⟩ (hconv.mono fun ω h => h.1) r.1 r.2 z
  -- bounded normalizer ratios along a further subsequence
  obtain ⟨L, U, hL, hLU⟩ := hratio
  set x : ℕ → ℝ := fun n => r.1 * a p (S11.divScale (ε (φ₁ n)) r) / a p (ε (φ₁ n))
  have hεv : Tendsto (fun n => (ε (φ₁ n)).1) atTop (𝓝 0) :=
    (tendsto_comap_iff.mp hε).comp hφ₁.tendsto_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hεv.eventually (ge_mem_nhds (lt_min one_pos r.2)))
  have hxb : ∀ n, x (N + n) ∈ Icc L U := fun n =>
    hLU _ ((hN (N + n) (Nat.le_add_right N n)).trans (min_le_left _ _))
      ((hN (N + n) (Nat.le_add_right N n)).trans (min_le_right _ _))
  obtain ⟨b, hb, φ₂, hφ₂, hxlim⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc L U) hxb
  rw [isClosed_Icc.closure_eq] at hb
  have hb0 : 0 < b := hL.trans_le hb.1
  set ψ : ℕ → ℕ := fun n => φ₁ (N + φ₂ n)
  have hψ : StrictMono ψ := hφ₁.comp fun m n hmn => Nat.add_lt_add_left (hφ₂ hmn) N
  -- the new coupling
  set bS : Scale := ⟨b, hb0⟩
  set c : Scale := ⟨bS.1⁻¹, inv_pos.mpr bS.2⟩
  set E := i12cAffineRule p D r z c
  set T := i12cNormAffine (d := p.d) r z
  let C' : Coupling p := ⟨C.Ω, C.measurableSpace, C.P, fun n ω => T (C.fields (ψ n) ω),
    fun ω => T (C.field ω), fun ω => E (T (C.field ω))⟩
  have hBE : BorelRule E := i12c_borelRule_affine p hBorel r z c
  refine ⟨bS, hBE, fun n => S11.divScale (ε (ψ n)) r, C', ⟨?_, hP, fun n => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩,
    ae_of_all _ fun ω => rfl⟩
  · -- cutoffs
    apply tendsto_comap_iff.mpr
    have h1 : Tendsto (fun n => (ε (ψ n)).1) atTop (𝓝 0) :=
      (tendsto_comap_iff.mp hε).comp hψ.tendsto_atTop
    have h2 := h1.div_const r.1
    rw [zero_div] at h2
    exact h2
  · exact (i12c_measurable_normAffine r z).comp (hfields (ψ n)).1
  · change C.P.map (T ∘ C.fields (ψ n)) = _
    rw [← Measure.map_map (i12c_measurable_normAffine r z) (hfields (ψ n)).1, (hfields (ψ n)).2,
      i12c_map_normAffine]
  · exact (i12c_measurable_normAffine r z).comp hfield
  · change C.P.map (T ∘ C.field) = _
    rw [← Measure.map_map (i12c_measurable_normAffine r z) hfield, hlaw, i12c_map_normAffine]
  · exact hBE.comp ((i12c_measurable_normAffine r z).comp hfield)
  -- the almost sure clause
  have hfieldLGF : HigherDimLQGMetric.IsLGFPlusCont C.field C.P :=
    (HigherDimLQGMetric.l8_isNormalizedLGF_of_map_eq hfield (s19_isNormalizedLGF_id p)
      (by rw [hlaw, Measure.map_id])).1.isLGFPlusCont
  have hW := i12_constant_weyl p D hPre C.P C.field hfieldLGF
  have hξ := p.ξ.2
  filter_upwards [hconv, hX, hae, hW] with ω hcv hXω hDω hWω
  have hXψ : Tendsto (fun n => HigherDimLQGMetric.sphereAvg (C.fields (ψ n) ω) r.1 z) atTop
      (𝓝 (HigherDimLQGMetric.sphereAvg (C.field ω) r.1 z)) :=
    hXω.comp (tendsto_atTop_mono (fun n => Nat.le_add_left (φ₂ n) N) hφ₂.tendsto_atTop)
  refine ⟨fun ψ' => ?_, ?_⟩
  · -- test functions
    change Tendsto (fun n => T (C.fields (ψ n) ω) ψ') atTop (𝓝 (T (C.field ω) ψ'))
    simp only [T, i12cNormAffine, HigherDimLQGMetric.addConst_apply,
      HigherDimLQGMetric.affineComp_apply]
    exact ((((hcv.1 _).comp hψ.tendsto_atTop).const_mul _).add
      ((hXψ.neg).mul_const _))
  · -- metrics
    set X := HigherDimLQGMetric.sphereAvg (C.field ω) r.1 z
    set k : ℕ → ℝ := fun n => x (N + φ₂ n) *
      Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg (C.fields (ψ n) ω) r.1 z)
    have hk : Tendsto k atTop (𝓝 (b * Real.exp (p.ξ.1 * X))) :=
      hxlim.mul ((Real.continuous_exp.tendsto _).comp (hXψ.const_mul _))
    have hk0 : 0 < b * Real.exp (p.ξ.1 * X) := mul_pos hb0 (Real.exp_pos _)
    set s : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (k n)⁻¹
    set s₀ : ℝ≥0∞ := ENNReal.ofReal (b * Real.exp (p.ξ.1 * X))⁻¹
    have hs : Tendsto s atTop (𝓝 s₀) :=
      ENNReal.tendsto_ofReal (hk.inv₀ hk0.ne')
    have hs0 : s₀ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hk0)).ne'
    have hsub := i12c_epiConverges_subseq (fun n => i12c_lsc_normalizedLFPP p (ε n) (C.fields n ω))
      (C.metric ω).2.2 hcv.2 hψ
    have key := i12c_epiConverges_smul_comp hsub (i12cPairHomeo r z) hs hs0 ENNReal.ofReal_ne_top
    convert key using 1
    · funext n q
      have hkpos : 0 < k n := by
        have h1 := (hLU (ε (ψ n)) ((hN (N + φ₂ n) (Nat.le_add_right N _)).trans (min_le_left _ _))
          ((hN (N + φ₂ n) (Nat.le_add_right N _)).trans (min_le_right _ _))).1
        exact mul_pos (hL.trans_le h1) (Real.exp_pos _)
      change normalizedLFPP p (S11.divScale (ε (ψ n)) r) (T (C.fields (ψ n) ω)) q =
        s n * normalizedLFPP p (ε (ψ n)) (C.fields (ψ n) ω) (i12cPairHomeo r z q)
      rw [i12c_normalizedLFPP_affine p (ε (ψ n)) r z (C.fields (ψ n) ω) q, ← mul_assoc,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hkpos.le)]
      change _ = ENNReal.ofReal ((k n)⁻¹ * k n) * _
      rw [inv_mul_cancel₀ hkpos.ne', ENNReal.ofReal_one, one_mul]
    · funext q
      change E (T (C.field ω)) q = s₀ * C.metric ω (i12cPairHomeo r z q)
      change ENNReal.ofReal bS.1⁻¹ *
          D (HigherDimLQGMetric.affineComp r.1⁻¹ (-(r.1⁻¹ • z)) (T (C.field ω)))
            (i12cPairHomeo r z q) = _
      rw [i12c_affineComp_inv_normAffine]
      have hw := hWω (-X) (i12cPairHomeo r z q).1 (i12cPairHomeo r z q).2
      rw [Prod.mk.eta] at hw
      rw [hw, hDω, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hb0.le)]
      congr 2
      rw [mul_inv, mul_neg, Real.exp_neg]

/-! ## Deterministic transport of Definition 1.1 under the affine map -/

/-- Weighted distances transform under a similarity `e` (`edist (e a) (e b) = c · edist a b`)
with the pulled-back weight. -/
theorem i12c_weylDistOn_image {X Z : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Z]
    (e : X ≃ Z) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ∞)
    (he : ∀ a b, edist (e a) (e b) = c * edist a b) (w : Z → ℝ) (S : Set X) (x y : X) :
    HigherDimLQGMetric.weylDistOn w (e '' S) (e x) (e y) =
      c * HigherDimLQGMetric.weylDistOn (w ∘ e) S x y := by
  have hlip : LipschitzWith c.toNNReal e := fun a b => by rw [he, ENNReal.coe_toNNReal hct]
  have hsymm : ∀ a b, edist (e.symm a) (e.symm b) = c⁻¹ * edist a b := fun a b => by
    have h := he (e.symm a) (e.symm b)
    rw [e.apply_symm_apply, e.apply_symm_apply] at h
    rw [h, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul]
  have hlips : LipschitzWith c⁻¹.toNNReal e.symm := fun a b => by
    rw [hsymm, ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hc0)]
  have hwl : ∀ P : ℝ → X, HigherDimLQGMetric.weightedLength w (e ∘ P) 0 1 =
      c * HigherDimLQGMetric.weightedLength (w ∘ e) P 0 1 := by
    intro P
    unfold HigherDimLQGMetric.weightedLength
    rw [← HigherDimLQGMetric.partitionSup_const_mul]
    congr 1
    funext u v
    rw [LQGMetric.MetricGeometry.curveLength_comp_of_edist_eq he]
    unfold HigherDimLQGMetric.infAlong
    simp only [Function.comp_apply]
    ring
  unfold HigherDimLQGMetric.weylDistOn
  simp_rw [ENNReal.mul_iInf_of_ne hc0 hct]
  symm
  refine Function.Surjective.iInf_congr (fun P : ℝ → X => ⇑e ∘ P)
    (fun Q => ⟨⇑e.symm ∘ Q, by funext t; simp⟩) fun P => ?_
  refine iInf_congr_Prop ⟨fun h => ?_, fun h => hlip.continuous.comp_continuousOn h⟩ fun hc => ?_
  · have := hlips.continuous.comp_continuousOn h
    simpa [Function.comp_def] using this
  refine iInf_congr_Prop (by simp) fun _ => iInf_congr_Prop (by simp) fun _ => ?_
  refine iInf_congr_Prop ⟨fun h t ht => ?_, fun h t ht => ⟨P t, h ht, rfl⟩⟩ fun _ => hwl P
  obtain ⟨u, hu, hue⟩ := h ht
  rw [e.injective hue] at hu
  exact hu

theorem i12c_affineHomeo_symm_apply {d : ℕ} (r : Scale) (z u : Space d) :
    (S11.affineHomeo r z).symm u = r.1⁻¹ • u + -(r.1⁻¹ • z) := by
  apply (S11.affineHomeo r z).injective
  rw [Homeomorph.apply_symm_apply, S11.affineHomeo_apply, smul_add, smul_neg, smul_smul,
    smul_smul, mul_inv_cancel₀ r.2.ne', one_smul, one_smul]
  abel

/-- The similarity `A⁻¹` from the original metric space to the transformed one. -/
def i12cSimilarity {d : ℕ} (r : Scale) (z : Space d) (c : Scale) (M : LSCMetric (Space d)) :
    M.toExtMetric.Space ≃ (i12cAffineMetric r z c M).toExtMetric.Space :=
  (S11.affineHomeo r z).symm.toEquiv

theorem i12c_similarity_edist {d : ℕ} (r : Scale) (z : Space d) (c : Scale)
    (M : LSCMetric (Space d)) (a b : M.toExtMetric.Space) :
    edist (i12cSimilarity r z c M a) (i12cSimilarity r z c M b) =
      ENNReal.ofReal c.1 * edist a b := by
  have ha : S11.affineHomeo r z ((S11.affineHomeo r z).symm (M.toExtMetric.val a)) =
      M.toExtMetric.val a := Homeomorph.apply_symm_apply _ _
  have hb : S11.affineHomeo r z ((S11.affineHomeo r z).symm (M.toExtMetric.val b)) =
      M.toExtMetric.val b := Homeomorph.apply_symm_apply _ _
  change ENNReal.ofReal c.1 * M.1 (S11.affineHomeo r z ((S11.affineHomeo r z).symm
      (M.toExtMetric.val a)), S11.affineHomeo r z ((S11.affineHomeo r z).symm
      (M.toExtMetric.val b))) = ENNReal.ofReal c.1 * M.1 (M.toExtMetric.val a, M.toExtMetric.val b)
  rw [ha, hb]

theorem i12c_similarity_apply {d : ℕ} (r : Scale) (z : Space d) (c : Scale)
    (M : LSCMetric (Space d)) (x : Space d) :
    i12cSimilarity r z c M (S11.affineHomeo r z x) = x :=
  (S11.affineHomeo r z).symm_apply_apply x

theorem i12c_similarity_image {d : ℕ} (r : Scale) (z : Space d) (c : Scale)
    (M : LSCMetric (Space d)) (U : Set (Space d)) :
    i12cSimilarity r z c M '' (M.toExtMetric.pt '' (S11.affineHomeo r z '' U)) =
      (i12cAffineMetric r z c M).toExtMetric.pt '' U := by
  change (S11.affineHomeo r z).symm '' (id '' (S11.affineHomeo r z '' U)) = id '' U
  rw [Set.image_id, Set.image_id]
  exact (S11.affineHomeo r z).toEquiv.symm_image_image U

/-- **Internal distances** of the transformed metric. -/
theorem i12c_internal_affine {d : ℕ} (r : Scale) (z : Space d) (c : Scale)
    (M : LSCMetric (Space d)) (U : Set (Space d)) (x y : Space d) :
    LQGMetric.MetricGeometry.internalEDist ((i12cAffineMetric r z c M).toExtMetric.pt '' U)
        ((i12cAffineMetric r z c M).toExtMetric.pt x) ((i12cAffineMetric r z c M).toExtMetric.pt y) =
      ENNReal.ofReal c.1 * LQGMetric.MetricGeometry.internalEDist
        (M.toExtMetric.pt '' (S11.affineHomeo r z '' U))
        (M.toExtMetric.pt (S11.affineHomeo r z x)) (M.toExtMetric.pt (S11.affineHomeo r z y)) := by
  have key := LQGMetric.MetricGeometry.internalEDist_image_of_edist_eq (i12cSimilarity r z c M)
    (ENNReal.ofReal_pos.mpr c.2).ne' ENNReal.ofReal_ne_top (i12c_similarity_edist r z c M)
    (M.toExtMetric.pt '' (S11.affineHomeo r z '' U))
    (M.toExtMetric.pt (S11.affineHomeo r z x)) (M.toExtMetric.pt (S11.affineHomeo r z y))
  have hx : i12cSimilarity r z c M (M.toExtMetric.pt (S11.affineHomeo r z x)) =
      (i12cAffineMetric r z c M).toExtMetric.pt x := (S11.affineHomeo r z).symm_apply_apply x
  have hy : i12cSimilarity r z c M (M.toExtMetric.pt (S11.affineHomeo r z y)) =
      (i12cAffineMetric r z c M).toExtMetric.pt y := (S11.affineHomeo r z).symm_apply_apply y
  rw [i12c_similarity_image, hx, hy] at key
  exact key

/-- **The length property** is transported. -/
theorem i12c_isLength_affine {d : ℕ} (r : Scale) (z : Space d) (c : Scale)
    (M : LSCMetric (Space d)) (hM : M.toExtMetric.IsLength) :
    (i12cAffineMetric r z c M).toExtMetric.IsLength := by
  intro x y
  have h := i12c_internal_affine r z c M univ x y
  rw [Set.image_univ_of_surjective (S11.affineHomeo r z).surjective] at h
  have hu : ∀ D : ExtMetric (Space d), D.pt '' univ = univ := fun D => by
    ext w; exact ⟨fun _ => mem_univ w, fun _ => ⟨D.val w, mem_univ _, rfl⟩⟩
  rw [hu, hu] at h
  rw [h, hM]
  rfl

/-- **Weighted distances** of the transformed metric, with the pulled-back weight. -/
theorem i12c_weightedDistOn_affine {d : ℕ} (r : Scale) (z : Space d) (c : Scale)
    (M : LSCMetric (Space d)) (w : Space d → ℝ) (x y : Space d) :
    (i12cAffineMetric r z c M).toExtMetric.weightedDistOn w univ (x, y) =
      ENNReal.ofReal c.1 * M.toExtMetric.weightedDistOn (w ∘ (S11.affineHomeo r z).symm) univ
        (S11.affineHomeo r z x, S11.affineHomeo r z y) := by
  have key := i12c_weylDistOn_image (i12cSimilarity r z c M)
    (ENNReal.ofReal_pos.mpr c.2).ne' ENNReal.ofReal_ne_top (i12c_similarity_edist r z c M)
    (w ∘ (i12cAffineMetric r z c M).toExtMetric.val)
    (M.toExtMetric.pt '' (S11.affineHomeo r z '' univ))
    (M.toExtMetric.pt (S11.affineHomeo r z x)) (M.toExtMetric.pt (S11.affineHomeo r z y))
  have hx : i12cSimilarity r z c M (M.toExtMetric.pt (S11.affineHomeo r z x)) =
      (i12cAffineMetric r z c M).toExtMetric.pt x := (S11.affineHomeo r z).symm_apply_apply x
  have hy : i12cSimilarity r z c M (M.toExtMetric.pt (S11.affineHomeo r z y)) =
      (i12cAffineMetric r z c M).toExtMetric.pt y := (S11.affineHomeo r z).symm_apply_apply y
  rw [i12c_similarity_image, hx, hy] at key
  unfold ExtMetric.weightedDistOn
  rw [Set.image_univ_of_surjective (S11.affineHomeo r z).surjective] at key
  exact key

/-- Internal distances of the transformed rule. -/
theorem i12c_internal_affineRule (p : Parameters) (D : Rule p) (r : Scale) (z : Space p.d)
    (c : Scale) (g : Distribution p.d) (U : Set (Space p.d)) (x y : Space p.d) :
    Assembly.internal (i12cAffineRule p D r z c g) U x y =
      ENNReal.ofReal c.1 * Assembly.internal (D (HigherDimLQGMetric.affineComp r.1⁻¹
        (-(r.1⁻¹ • z)) g)) (S11.affineHomeo r z '' U) (S11.affineHomeo r z x)
          (S11.affineHomeo r z y) :=
  i12c_internal_affine r z c _ U x y

/-- Weighted distances of the transformed rule. -/
theorem i12c_weightedDistOn_affineRule (p : Parameters) (D : Rule p) (r : Scale)
    (z : Space p.d) (c : Scale) (g : Distribution p.d) (W : Space p.d → ℝ) (x y : Space p.d) :
    (i12cAffineRule p D r z c g).toExtMetric.weightedDistOn W univ (x, y) =
      ENNReal.ofReal c.1 * (D (HigherDimLQGMetric.affineComp r.1⁻¹ (-(r.1⁻¹ • z)) g)).toExtMetric.weightedDistOn
        (W ∘ (S11.affineHomeo r z).symm) univ (S11.affineHomeo r z x, S11.affineHomeo r z y) :=
  i12c_weightedDistOn_affine r z c _ W x y

/-- **`PreStrong` transport.** The affine transform of a rule satisfying
Definition 1.1(i),(ii),(iii),(v) satisfies them again: Borel measurability,
length, locality (through `restrictTo_affineComp`), the simultaneous Weyl rule
(through `affineComp_addFun`) and finiteness of set distances. -/
theorem i12c_preStrong_affine (p : Parameters) (D : Rule p) (hPre : PreStrong p D) (r : Scale)
    (z : Space p.d) (c : Scale) : PreStrong p (i12cAffineRule p D r z c) := by
  set A := S11.affineHomeo r z
  set w : Space p.d := -(r.1⁻¹ • z)
  have hr' : (0 : ℝ) < r.1⁻¹ := inv_pos.mpr r.2
  have hAsymm : ∀ u, A.symm u = HigherDimLQGMetric.affinePt r.1⁻¹ w u := fun u =>
    i12c_affineHomeo_symm_apply r z u
  -- the transformed field
  have hg' : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (g : Ω → Distribution p.d), HigherDimLQGMetric.IsLGFPlusCont g P →
      HigherDimLQGMetric.IsLGFPlusCont (fun ω => HigherDimLQGMetric.affineComp r.1⁻¹ w (g ω)) P :=
    fun P _ g hg => MinkowskiContent.Field.isLGFPlusCont_affineComp hg hr' w
  -- the open set `A U` as `preOpens`
  have hpre : ∀ U : TopologicalSpace.Opens (Space p.d),
      ((HigherDimLQGMetric.preOpens r.1⁻¹ w U : TopologicalSpace.Opens (Space p.d)) :
        Set (Space p.d)) = A '' U := by
    intro U
    ext u
    constructor
    · intro hu
      refine ⟨A.symm u, ?_, A.apply_symm_apply u⟩
      rw [hAsymm]
      exact hu
    · rintro ⟨x, hx, rfl⟩
      change HigherDimLQGMetric.affinePt r.1⁻¹ w (A x) ∈ U
      rw [← hAsymm, A.symm_apply_apply]
      exact hx
  refine ⟨i12c_borelRule_affine p hPre.borel r z c, ?_, ?_, ?_, ?_⟩
  · -- length
    intro Ω _ P _ g hg
    filter_upwards [hPre.length P _ (hg' P g hg)] with ω hω
    exact i12c_isLength_affine r z c _ hω
  · -- locality
    intro Ω _ P _ g hg U
    set V := HigherDimLQGMetric.preOpens r.1⁻¹ w U
    obtain ⟨F, hFm, hF⟩ := hPre.locality P _ (hg' P g hg) V
    have hmem : ∀ x : U, A x ∈ (V : Set (Space p.d)) := fun x => by
      rw [hpre]; exact mem_image_of_mem _ x.2
    refine ⟨fun T q => ENNReal.ofReal c.1 *
      F (HigherDimLQGMetric.distAffine hr'.ne' w T) (⟨A q.1, hmem q.1⟩, ⟨A q.2, hmem q.2⟩), ?_, ?_⟩
    · refine measurable_pi_iff.mpr fun q => measurable_const.mul ?_
      exact (measurable_pi_apply _).comp
        (hFm.comp (HigherDimLQGMetric.measurable_distAffine hr'.ne' w U))
    · filter_upwards [hF] with ω hω q
      have h1 := hω (⟨A q.1, hmem q.1⟩, ⟨A q.2, hmem q.2⟩)
      rw [HigherDimLQGMetric.restrictTo_affineComp hr'.ne' w U] at h1
      rw [i12c_internal_affineRule, ← hpre U]
      exact congrArg (fun t => ENNReal.ofReal c.1 * t) h1
  · -- simultaneous Weyl rule
    intro Ω _ P _ g hg
    filter_upwards [hPre.weyl P _ (hg' P g hg)] with ω hω f x y
    change ENNReal.ofReal c.1 * D (HigherDimLQGMetric.affineComp r.1⁻¹ w
        (HigherDimLQGMetric.addFun (g ω) f)) (A x, A y) = _
    rw [HigherDimLQGMetric.affineComp_addFun hr', hω, i12c_weightedDistOn_affineRule]
    congr 2
    funext u
    simp only [Function.comp_apply, ContinuousMap.comp_apply]
    rw [i12c_affineHomeo_symm_apply]
    rfl
  · -- finiteness of set distances
    intro Ω _ P _ g hg U hU K₁ K₂ hK₁ hK₂ hK₁c hK₂c hK₁n hK₂n hK₁U hK₂U hdisj
    set V := HigherDimLQGMetric.preOpens r.1⁻¹ w U
    have hVc : IsConnected (V : Set (Space p.d)) := by
      rw [hpre]; exact hU.image _ A.continuous.continuousOn
    have hfin := hPre.set_finite P _ (hg' P g hg) V hVc (A '' K₁) (A '' K₂)
      (hK₁.image A.continuous) (hK₂.image A.continuous)
      (hK₁c.image _ A.continuous.continuousOn) (hK₂c.image _ A.continuous.continuousOn)
      (hK₁n.image A.injective) (hK₂n.image A.injective)
      (by rw [hpre]; exact image_mono hK₁U) (by rw [hpre]; exact image_mono hK₂U)
      ((Set.disjoint_image_iff A.injective).mpr hdisj)
    filter_upwards [hfin] with ω hω
    unfold Assembly.internalSetDist at hω ⊢
    obtain ⟨u, hω⟩ := iInf_lt_iff.mp hω
    obtain ⟨⟨x, hx, rfl⟩, hω⟩ := iInf_lt_iff.mp hω
    obtain ⟨v, hω⟩ := iInf_lt_iff.mp hω
    obtain ⟨⟨y, hy, rfl⟩, hω⟩ := iInf_lt_iff.mp hω
    refine lt_of_le_of_lt (iInf₂_le x hx) (lt_of_le_of_lt (iInf₂_le y hy) ?_)
    rw [i12c_internal_affineRule, ← hpre U]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω

/-- The coupling half of Proposition 13.11 for `x ↦ rx+z`, with the normalizer
ratio bounds of Theorem 11.1(1). -/
theorem i12c_canonical_affine (p : Parameters) (est : UniformEstimates p) (D : Rule p)
    (hD : Canonical p D) (hPre : PreStrong p D) (r : Scale) (z : Space p.d) :
    ∃ b : Scale, Canonical p (i12cAffineRule p D r z ⟨b.1⁻¹, inv_pos.mpr b.2⟩) :=
  i12c_canonical_affine_of_ratio p D hD hPre r z (i12c_ratio_bounds p est r)

/-- At `r = 1` the normalizer ratio is exactly one. -/
theorem i12c_ratio_one (p : Parameters) :
    ∃ L U : ℝ, 0 < L ∧ ∀ ε : Scale, ε.1 ≤ 1 → ε.1 ≤ (⟨1, one_pos⟩ : Scale).1 →
      L ≤ (⟨1, one_pos⟩ : Scale).1 * a p (S11.divScale ε ⟨1, one_pos⟩) / a p ε ∧
        (⟨1, one_pos⟩ : Scale).1 * a p (S11.divScale ε ⟨1, one_pos⟩) / a p ε ≤ U := by
  refine ⟨1, 1, one_pos, fun ε _ _ => ?_⟩
  have hε : S11.divScale ε ⟨1, one_pos⟩ = ε := Subtype.ext (div_one ε.1)
  have ha := (i01_holds p).1 ε
  rw [hε, one_mul, div_self ha.ne']
  exact ⟨le_rfl, le_rfl⟩

/-- **`S19RescaledWeakClassInput`, proved** (Proposition 13.11 for rescalings,
in the assembly vocabulary): `E := b⁻¹ E^[r]` is canonical (an explicit coupled
LFPP limit) and `PreStrong` (deterministic transport), and `E^[r] = b E`. -/
theorem S19RescaledWeakClassInput_holds (p : Parameters) : S19RescaledWeakClassInput p := by
  intro est D hD hPre r
  obtain ⟨b, hcan⟩ := i12c_canonical_affine p est D hD hPre r 0
  refine ⟨b.1, i12cAffineRule p D r 0 ⟨b.1⁻¹, inv_pos.mpr b.2⟩, b.2, hcan,
    i12c_preStrong_affine p D hPre r 0 _, ?_⟩
  intro Ω _ P _ g _
  refine ae_of_all _ fun ω x y => ?_
  change D (HigherDimLQGMetric.affineComp r.1⁻¹ 0 (g ω)) (r.1 • x, r.1 • y) =
    ENNReal.ofReal b.1 * (ENNReal.ofReal b.1⁻¹ * D (HigherDimLQGMetric.affineComp r.1⁻¹
      (-(r.1⁻¹ • (0 : Space p.d))) (g ω)) (r.1 • x + 0, r.1 • y + 0))
  rw [smul_zero, neg_zero, add_zero, add_zero, ← mul_assoc,
    ← ENNReal.ofReal_mul b.2.le, mul_inv_cancel₀ b.2.ne', ENNReal.ofReal_one, one_mul]

/-- **`S19TranslatedWeakClassInput`, proved** (Proposition 13.11 for
recenterings): the same construction at `r = 1`, where the normalizer ratio is
exactly one, so no estimate of Theorem 11.1 is needed. -/
theorem S19TranslatedWeakClassInput_holds (p : Parameters) : S19TranslatedWeakClassInput p := by
  intro D hD hPre z
  obtain ⟨b, hcan⟩ := i12c_canonical_affine_of_ratio p D hD hPre ⟨1, one_pos⟩ z
    (i12c_ratio_one p)
  refine ⟨b.1, i12cAffineRule p D ⟨1, one_pos⟩ z ⟨b.1⁻¹, inv_pos.mpr b.2⟩, b.2, hcan,
    i12c_preStrong_affine p D hPre ⟨1, one_pos⟩ z _, ?_⟩
  intro Ω _ P _ g _
  refine ae_of_all _ fun ω x y => ?_
  change D (HigherDimLQGMetric.affineComp 1 (-z) (g ω)) (x + z, y + z) =
    ENNReal.ofReal b.1 * (ENNReal.ofReal b.1⁻¹ * D (HigherDimLQGMetric.affineComp (1 : ℝ)⁻¹
      (-((1 : ℝ)⁻¹ • z)) (g ω)) ((1 : ℝ) • x + z, (1 : ℝ) • y + z))
  rw [inv_one, one_smul, one_smul, one_smul, ← mul_assoc,
    ← ENNReal.ofReal_mul b.2.le, mul_inv_cancel₀ b.2.ne', ENNReal.ofReal_one, one_mul]

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i12c_epiConverges_smul_comp
#print axioms PositiveQMetric.Interfaces.i12c_borelRule_affine
#print axioms PositiveQMetric.Interfaces.i12c_sphereAvg_subseq
#print axioms PositiveQMetric.Interfaces.i12c_normalizedLFPP_affine
#print axioms PositiveQMetric.Interfaces.i12c_ratio_bounds
#print axioms PositiveQMetric.Interfaces.i12c_canonical_affine
#print axioms PositiveQMetric.Interfaces.i12c_weylDistOn_image
#print axioms PositiveQMetric.Interfaces.i12c_preStrong_affine
#print axioms PositiveQMetric.Interfaces.S19RescaledWeakClassInput_holds
#print axioms PositiveQMetric.Interfaces.S19TranslatedWeakClassInput_holds
