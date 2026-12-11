import PositiveQMetric.S21.ChainAnnular
import PositiveQMetric.S21.CanonicalActual
import HigherDimLQGMetric.Events.Locality

/-!
# SV-21.3: locality of the chain unit ratios (Gaussian field only)

The unit ratio of the chain, `log(u_k/u_{k+1}) = ξQ log 64 + ξ(h_{r_k}(c) − h_{r_{k+1}}(c))`,
is almost surely equal to a function of the field modulo constants on any open set
containing the two spheres: the difference of the mollified sphere averages is the
pairing with the mean-zero test function `sphBump_n(r_k) − sphBump_n(r_{k+1})`, supported
near the two spheres for large `n` (`measurable_pairing_fieldSigma0`), and both mollified
averages converge almost surely (`IsWholeSpaceLGF.ae_exists_tendsto_sphereAvgSeq`).

* `s21_sphereAvg_sub_local`: the difference of two sphere averages about one centre;
* `s21_unitRatio_local`: the unit-ratio clause of the annular chain, for the annulus
  `s21ChainNbhd c (ρR/128) k = ann c (r_k/128) (128 d r_k)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric
open HigherDimLFPP (Rd)

/-- **Sphere-average differences are local modulo constants** (a.s. version). -/
theorem s21_sphereAvg_sub_local {d : ℕ} (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P) (J : Opens (Rd d))
    (c : Rd d) {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂)
    (hS₁ : Metric.sphere c r₁ ⊆ J) (hS₂ : Metric.sphere c r₂ ⊆ J) :
    ∃ Y : Ω → ℝ, Measurable[fieldSigma0 h (J : Set (Rd d))] Y ∧
      Y =ᵐ[P] fun ω => sphereAvg (h ω) r₁ c - sphereAvg (h ω) r₂ c := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨N₁, hN₁⟩ := exists_tsupport_sphBump_subset (U := J) (r := r₁) (z := c)
    (by simpa only [abs_of_pos h₁] using hS₁)
  obtain ⟨N₂, hN₂⟩ := exists_tsupport_sphBump_subset (U := J) (r := r₂) (z := c)
    (by simpa only [abs_of_pos h₂] using hS₂)
  set N := max N₁ N₂ with hNdef
  have hmass : ∀ n : ℕ, ∫ x, sphBump (n + N) c r₁ x = ∫ x, sphBump (n + N) c r₂ x := by
    intro n; rw [integral_sphBump hd1, integral_sphBump hd1]
  let φ : ℕ → {ψ : TestRd0 d // tsupport (ψ.1 : Rd d → ℝ) ⊆ (J : Set (Rd d))} := fun n =>
    ⟨testSub0 (sphBump (n + N) c r₁) (sphBump (n + N) c r₂) (hmass n), by
      change tsupport (⇑(sphBump (n + N) c r₁ - sphBump (n + N) c r₂)) ⊆ J
      exact (tsupport_sub _ _).trans (union_subset (hN₁ _ (by omega)) (hN₂ _ (by omega)))⟩
  refine ⟨fun ω => limUnder atTop (fun n => h ω (φ n).1.1), ?_, ?_⟩
  · have hm : ∀ n : ℕ, StronglyMeasurable[fieldSigma0 h (J : Set (Rd d))]
        (fun ω => h ω (φ n).1.1) := fun n =>
      (measurable_pairing_fieldSigma0 h (J : Set (Rd d)) (φ n)).stronglyMeasurable
    exact (@StronglyMeasurable.limUnder ℕ Ω ℝ (fieldSigma0 h (J : Set (Rd d))) _ _ atTop _
      (fun n ω => h ω (φ n).1.1) _ _ hm).measurable
  · filter_upwards [hh.ae_exists_tendsto_sphereAvgSeq hd h₁ c,
      hh.ae_exists_tendsto_sphereAvgSeq hd h₂ c] with ω hc₁ hc₂
    have ha₁ := (tendsto_sphereAvgSeq_sphereAvg hc₁).comp (tendsto_add_atTop_nat N)
    have ha₂ := (tendsto_sphereAvgSeq_sphereAvg hc₂).comp (tendsto_add_atTop_nat N)
    have hval : ∀ n : ℕ, h ω (φ n).1.1 =
        sphereAvgSeq (h ω) r₁ c (n + N) - sphereAvgSeq (h ω) r₂ c (n + N) := by
      intro n
      simp only [φ, testSub0_val, map_sub, sphereAvgSeq_eq_apply_sphBump]
    have hlim : Tendsto (fun n => h ω (φ n).1.1) atTop
        (𝓝 (sphereAvg (h ω) r₁ c - sphereAvg (h ω) r₂ c)) := by
      simp_rw [hval]
      exact ha₁.sub ha₂
    exact hlim.limUnder_eq

/-- A sphere of radius `r` lies in the annulus `ann c a b` when `a < r < b`. -/
theorem s21_sphere_subset_ann {d : ℕ} (c : Rd d) {a b r : ℝ} (har : a < r) (hrb : r < b) :
    Metric.sphere c r ⊆ HigherDimLQGMetric.ann c a b := by
  intro x hx
  have hx' : ‖x - c‖ = r := by rw [← dist_eq_norm]; exact hx
  exact ⟨hx' ▸ har, hx' ▸ hrb⟩

/-- **The unit-ratio clause of the annular chain** (Gaussian field only): the chain unit
ratio at level `k` is a.s. equal to a function of the field modulo constants on
`s21ChainNbhd c (ρR/128) k`. -/
theorem s21_unitRatio_local (p : Parameters) {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (c : Space p.d) (k : ℕ) :
    ∃ X : Distribution p.d → ℝ,
      Measurable[restrictionSigma (id : Distribution p.d → Distribution p.d)
        (s21ChainNbhd c (ρ * R / 128) k)] X ∧
      X =ᵐ[normLGFLaw p.d]
        fun ω => Real.log (s21ChainRn (s21Unit p) ρ R c k ω) + Real.log 2 := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  set r₁ := ρ * R / 128 * 64⁻¹ ^ k with hr₁
  set r₂ := ρ * R / 128 * 64⁻¹ ^ (k + 1) with hr₂
  have h1 : 0 < r₁ := by positivity
  have h2 : 0 < r₂ := by positivity
  have h12 : r₂ = r₁ / 64 := by rw [hr₁, hr₂, pow_succ]; ring
  have hdpos : (2 : ℝ) ≤ p.d := by exact_mod_cast hd2
  let J : Opens (Rd p.d) := ⟨s21ChainNbhd c (ρ * R / 128) k, HigherDimLQGMetric.isOpen_ann _ _ _⟩
  have hS₁ : Metric.sphere c r₁ ⊆ J := s21_sphere_subset_ann c (by nlinarith) (by nlinarith)
  have hS₂ : Metric.sphere c r₂ ⊆ J := s21_sphere_subset_ann c
    (by rw [h12]; nlinarith) (by rw [h12]; nlinarith)
  obtain ⟨Y, hYm, hYeq⟩ := s21_sphereAvg_sub_local hd2 hnorm.1 J c h1 h2 hS₁ hS₂
  refine ⟨fun ω => p.ξ.1 * Q p * Real.log 64 + p.ξ.1 * Y ω + Real.log 2, ?_, ?_⟩
  · exact (measurable_const.add (measurable_const.mul hYm)).add measurable_const
  · filter_upwards [hYeq] with ω hω
    show p.ξ.1 * Q p * Real.log 64 + p.ξ.1 * Y ω + Real.log 2 = _
    rw [s21_log_chainRn p hρ hR c k ω, hω]
    rfl


/-- **SV-21.3's chain inputs: metric locality and retained cores only.** A Polish local
field of the normalized internal metric of the annular core region, measurable for the
field modulo constants on `s21ChainNbhd`, and retained cores with a uniform moment. (The
unit-ratio clause of `S21ChainAnnularLocality` is `s21_unitRatio_local`; the block
inequality is Lemma 2.3.) -/
def S21ChainAnnularMetricLocality (p : Parameters) (E : Rule p) (C ε δ₀ ρ : ℝ) (ℓ : ℕ)
    (pH : ℝ) (M' : ℝ≥0∞) (S : Type) [TopologicalSpace S] [MeasurableSpace S]
    (ev : S → Space p.d → Space p.d → ℝ≥0∞) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ c : Space p.d,
  ∃ (F : ℕ → Distribution p.d → S) (Yret : ℕ → Distribution p.d → ℝ≥0∞),
    (∀ k, Measurable[restrictionSigma (id : Distribution p.d → Distribution p.d)
      (s21ChainNbhd c (ρ * R / 128) k)] (F k)) ∧
    (∀ k, ∀ᵐ g ∂normLGFLaw p.d,
      ∀ x ∈ (HigherDimLFPP.DGZ.cbox c (64 * (ρ * R / 128 * 64⁻¹ ^ k)) \
          HigherDimLFPP.DGZ.obox c (ρ * R / 128 * 64⁻¹ ^ k)) ∩
          cappedConstraint (0 : Space p.d) R,
      ∀ y ∈ (HigherDimLFPP.DGZ.cbox c (64 * (ρ * R / 128 * 64⁻¹ ^ k)) \
          HigherDimLFPP.DGZ.obox c (ρ * R / 128 * 64⁻¹ ^ k)) ∩
          cappedConstraint (0 : Space p.d) R,
        ev (F k g) x y = ENNReal.ofReal (Real.exp (-p.ξ.1 *
          sphereAvg g (ρ * R / 128 * 64⁻¹ ^ k) c)) *
          S15.localRho (E g).toExtMetric ((HigherDimLFPP.DGZ.cbox c (64 * (ρ * R / 128 * 64⁻¹ ^ k)) \
          HigherDimLFPP.DGZ.obox c (ρ * R / 128 * 64⁻¹ ^ k)) ∩
            cappedConstraint (0 : Space p.d) R) x y) ∧
    (∀ k, ∀ᵐ g ∂normLGFLaw p.d, s21ChainCore (E g).toExtMetric
      (cappedConstraint (0 : Space p.d) R) c (ρ * R / 128) ε C
      (fun k => s21Unit p (ρ * R / 128 * 64⁻¹ ^ k) c g) k ≤ Yret k g) ∧
    (∀ k, ∫⁻ g, (Yret k g + ENNReal.ofReal δ₀) ^ (2 * (pH * (ℓ : ℝ) * 3 + 1))
      ∂normLGFLaw p.d ≤ M')

/-- The unit-ratio clause is automatic. -/
theorem s21_chainAnnularLocality_of_metric (p : Parameters) (E : Rule p) {C ε δ₀ ρ pH : ℝ}
    {ℓ : ℕ} {M' : ℝ≥0∞} (hρ : 0 < ρ) {S : Type} [TopologicalSpace S] [MeasurableSpace S]
    (ev : S → Space p.d → Space p.d → ℝ≥0∞)
    (h : S21ChainAnnularMetricLocality p E C ε δ₀ ρ ℓ pH M' S ev) :
    S21ChainAnnularLocality p E C ε δ₀ ρ ℓ pH M' S ev := by
  intro R hR c
  obtain ⟨F, Yret, hF, hloc, hdom, hmom⟩ := h R hR c
  exact ⟨F, Yret, hF, hloc, fun k => s21_unitRatio_local p hρ hR c k, hdom, hmom⟩

/-- **Theorem 1.2 for the actual metrics with SV-21.3's chain inputs reduced to metric
locality and retained cores** (`S21ChainAnnularMetricLocality`): the block inequality is
Lemma 2.3 and the unit-ratio locality is proved. -/
theorem s21_theorem12_actual_annularMetric (p : Parameters) (hQ : 0 < Q p)
    (exponent : ExponentStatement p)
    (annularExponent : AnnularExponentStatement p)
    (pointMoments : PointMomentsStatement p)
    (boundedComparison : BoundedComparisonStatement p)
    (quantitativeOutput : QuantitativeOutputStatement p)
    (connectors : ConnectorsStatement p)
    (construction : MetricConstructionStatement p)
    (determination : FieldDeterminationStatement p)
    (reconstruction : ReconstructionStatement p)
    (canonicalRigidity : CanonicalRigidityStatement p)
    (covariance : ExactCovarianceStatement p)
    (referenceLaw : ReferenceLawStatement p)
    (normalization : NormalizationStatement p)
    (geometry : GeometryStatement p)
    (hcomparison : ∀ Ecan Dcomp : Rule p, Canonical p Ecan →
      Strong p Ecan → Strong p Dcomp →
      S21UpperComparisonInput (normLGFLaw p.d)
        (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric))
    (hdens : ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan →
      ∀ᵐ g ∂normLGFLaw p.d, LocalIntrinsicRationalDensityInput (Ecan g).toExtMetric)
    (hparts : ∀ Ecan Dcomp : Rule p, Canonical p Ecan →
      Strong p Ecan → Strong p Dcomp → ∀ C : ℝ, 0 < C →
      (∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
        (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y)) →
      (∀ c : ℝ, 0 < c → c < C → 0 < normLGFLaw p.d
        {g | ∃ x y, ENNReal.ofReal c * (Dcomp g).toExtMetric (x, y) <
          (Ecan g).toExtMetric (x, y)}) →
      ∀ τ, 0 < normLGFLaw p.d
          (s21LocalTemplateEvent (le_trans (by norm_num) p.dimension)
            (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric) C τ) →
        ∃ (aH AH pStar κc δ₀ pH b Λ pu : ℝ) (ℓ ℓu : ℕ) (M' : ℝ≥0∞) (S : Type)
          (_ : TopologicalSpace S) (_ : PolishSpace S) (_ : MeasurableSpace S) (_ : BorelSpace S)
          (ev : S → Space p.d → Space p.d → ℝ≥0∞),
          0 < aH ∧ 2 * aH ≤ AH ∧ 0 < pStar ∧ 0 < κc ∧
          E24DenseLabelConcentrationInput (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) (s21Unit p) C aH AH pStar ∧
          -- locality of the annular cores, retained cores (block inequality: Lemma 2.3; unit ratios: proved)
          0 < δ₀ ∧ 0 < ℓ ∧ 1 < pH ∧ s21AnnularL p.d pH ≤ ℓ ∧ M' < ⊤ ∧ 0 ≤ b ∧
          1 + Real.exp (-b) * ((2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3 + 1) *
            (2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3) * (1 + s21RetainedMomentBound p pH ℓ M')).toReal ≤
              Real.exp (pH * (ℓ : ℝ)) ∧
          LowerSemicontinuous (fun q : S × (Space p.d × Space p.d) => ev q.1 q.2.1 q.2.2) ∧
          (∀ ρ : ℝ, 0 < ρ → S21ChainAnnularMetricLocality p Ecan C κc δ₀ ρ ℓ pH M' S ev) ∧
          -- the drift and terminal rates (small connector coefficient `κc`)
          1 + 2 * p.d * Real.log 64 ≤
            Real.log ((C - C / 2 + κc) / κc) * (1 / 160) - (s21GaussKappa p pH ℓ + 1) / 3 ∧
          1 + 2 * p.d * Real.log 64 + 1 ≤
            2 * Real.log ((C - C / 2 + κc) / κc) / p.ξ.1 - 2 * (Q p + 1) * Real.log 64 ∧
          -- `AH` dominates the unit ratio times the drift cap
          Λ * (1 + (Real.exp (b + Real.log ((C - C / 2 + κc) / κc)) - 1) / (C - C / 2 + κc)) ≤
            AH ∧
          -- decoupling of the unit-ratio failures across levels, `Λ` beyond the threshold
          0 < ℓu ∧ 0 < pu ∧ s21UnitLambda p ℓu pu ≤ Λ ∧ S21UnitWindowDecoupling p Λ ℓu pu ∧
          S21TransferCountData (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0)) :
    Theorem12Statement p :=
  s21_theorem12_actual_annular p hQ exponent annularExponent pointMoments
    boundedComparison quantitativeOutput connectors construction determination reconstruction
    canonicalRigidity covariance referenceLaw normalization geometry hcomparison hdens
    (fun Ecan Dcomp hcan hEs hDs C hC hcomp hopt τ hτ => by
      obtain ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', S, tS, pS, mS, bS, ev, haH, hAH2,
        hpStar, hκc, hlabel, hδ₀, hℓ, hpH, hLℓ, hM', hb, hcapb, hev, hin, hrate, hβ, hAH, hℓu,
        hpu, hΛ, hdec, htc⟩ := hparts Ecan Dcomp hcan hEs hDs C hC hcomp hopt τ hτ
      exact ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', S, tS, pS, mS, bS, ev, haH,
        hAH2, hpStar, hκc, hlabel, hδ₀, hℓ, hpH, hLℓ, hM', hb, hcapb, hev,
        fun ρ hρ => s21_chainAnnularLocality_of_metric p Ecan hρ ev (hin ρ hρ),
        hrate, hβ, hAH, hℓu, hpu, hΛ, hdec, htc⟩)


/-- **The constants of `s21_theorem12_actual_annularMetric` can be chosen in the paper's
order**: `pH = 2`, `ℓ = max 1 (s21AnnularL d 2)` (Lemma 2.3's colour separation), then the
connector coefficient, the tail-cap level and `A_H` as in `s21_constants_order`. -/
theorem s21_constants_order_annular (p : Parameters) {C : ℝ} (hC : 0 < C) :
    ∃ (pH : ℝ) (ℓ : ℕ), 1 < pH ∧ 0 < ℓ ∧ s21AnnularL p.d pH ≤ ℓ ∧
    ∃ κc : ℝ, 0 < κc ∧
      1 + 2 * p.d * Real.log 64 ≤
        Real.log ((C - C / 2 + κc) / κc) * (1 / 160) - (s21GaussKappa p pH ℓ + 1) / 3 ∧
      1 + 2 * p.d * Real.log 64 + 1 ≤
        2 * Real.log ((C - C / 2 + κc) / κc) / p.ξ.1 - 2 * (Q p + 1) * Real.log 64 ∧
      ∀ M : ℝ≥0∞, M < ⊤ → ∃ b : ℝ, 0 ≤ b ∧
        1 + Real.exp (-b) * ((2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3 + 1) *
          (2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3) * (1 + M)).toReal ≤ Real.exp (pH * (ℓ : ℝ)) ∧
        ∀ Λ : ℝ, ∃ AH₀ : ℝ, ∀ AH : ℝ, AH₀ ≤ AH →
          Λ * (1 + (Real.exp (b + Real.log ((C - C / 2 + κc) / κc)) - 1) / (C - C / 2 + κc)) ≤
            AH := by
  have hℓ : 0 < max 1 (s21AnnularL p.d 2) := lt_of_lt_of_le one_pos (le_max_left _ _)
  exact ⟨2, max 1 (s21AnnularL p.d 2), by norm_num, hℓ, le_max_right _ _,
    s21_constants_order p hC (by norm_num) hℓ⟩


/-- `s21_canonicalDensity_actual` with SV-21.3's chain inputs reduced to metric locality and
retained cores on the annular chain (`S21ChainAnnularMetricLocality`). -/
theorem s21_canonicalDensity_actual_annularMetric (p : Parameters) (hQ : 0 ≤ Q p) (Ecan : Rule p)
    (hEs : Strong p Ecan) {C AH κc δ₀ pH b Λ pu : ℝ} {ℓ ℓu : ℕ} {M' : ℝ≥0∞}
    {S : Type} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (ev : S → Space p.d → Space p.d → ℝ≥0∞)
    (hev : LowerSemicontinuous (fun q : S × (Space p.d × Space p.d) => ev q.1 q.2.1 q.2.2))
    (hC : 0 < C) (hκc : 0 < κc) (hδ₀ : 0 < δ₀) (hℓ : 0 < ℓ) (hpH : 1 < pH)
    (hL : s21AnnularL p.d pH ≤ ℓ) (hM' : M' < ⊤) (hb : 0 ≤ b)
    (hcapb : 1 + Real.exp (-b) * ((2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3 + 1) *
      (2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3) * (1 + s21RetainedMomentBound p pH ℓ M')).toReal ≤
        Real.exp (pH * (ℓ : ℝ)))
    (hin : ∀ ρ : ℝ, 0 < ρ → S21ChainAnnularMetricLocality p Ecan C κc δ₀ ρ ℓ pH M' S ev)
    (hrate : 1 + 2 * p.d * Real.log 64 ≤
      Real.log ((C - C / 2 + κc) / κc) * (1 / 160) - (s21GaussKappa p pH ℓ + 1) / 3)
    (hβ : 1 + 2 * p.d * Real.log 64 + 1 ≤
      2 * Real.log ((C - C / 2 + κc) / κc) / p.ξ.1 - 2 * (Q p + 1) * Real.log 64)
    (hAH : Λ * (1 + (Real.exp (b + Real.log ((C - C / 2 + κc) / κc)) - 1) / (C - C / 2 + κc)) ≤
      AH)
    (hℓu : 0 < ℓu) (hpu : 0 < pu) (hΛ : s21UnitLambda p ℓu pu ≤ Λ)
    (hdec : S21UnitWindowDecoupling p Λ ℓu pu) :
    S21CanonicalSlackDensity (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric) (s21Unit p)
      (fun R g => s21Unit p R 0 g) C (C / 2) κc 64 AH :=
  s21_canonicalDensity_actual_localField p hQ Ecan hEs ev hev hC hκc hδ₀ hℓ
    (by linarith) hM' hb hcapb
    (fun ρ hρ => s21_localFieldInputs_of_annular p Ecan hpH hℓ hL hρ ev
      (s21_chainAnnularLocality_of_metric p Ecan hρ ev (hin ρ hρ)))
    hrate hβ hAH hℓu hpu hΛ hdec

end PositiveQMetric

#print axioms PositiveQMetric.s21_sphereAvg_sub_local
#print axioms PositiveQMetric.s21_sphere_subset_ann
#print axioms PositiveQMetric.s21_unitRatio_local
#print axioms PositiveQMetric.s21_chainAnnularLocality_of_metric
#print axioms PositiveQMetric.s21_theorem12_actual_annularMetric
#print axioms PositiveQMetric.s21_constants_order_annular
#print axioms PositiveQMetric.s21_canonicalDensity_actual_annularMetric
