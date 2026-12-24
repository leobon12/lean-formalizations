import AlmostSureLFPP.ExqSup
import AlmostSureLFPP.ExqPath
import SupercriticalLQGUniqueness.B2.DG20Pt.HeatPhiAnyVersion
import NV1Evidence

/-!
# The exponent in the plane, part 7: the mollified field against the white-noise field

`coupled`: for `2^{-n}/2 ≤ s ε ≤ 2^{-n}` there is a coupling of the field with a field of the law of `φ_{0,n}` in which, on the unit square, the mollification of the rescaled field and `φ_{0,n}` differ by at most `C √n + C`, up to a small probability.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric
open HigherDimLQGMetric (normLGFLaw IsNormalizedLGF sphereAvg)
open LQGMetric (heatMollify)
open LQGMetric.DDDF (phiMN)
open LQGMetric.WhiteNoise (IsWhiteNoise WNSpace)
open LQGMetric.Blueprint (closedUnitSquare)
open SupercriticalLQGUniqueness
open scoped ENNReal

namespace AlmostSureLFPP.Exq

/-- A finite random variable is bounded up to a small probability. -/
theorem exists_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ A : ℝ, 0 ≤ A ∧ P {ω | A < |f ω|} ≤ ENNReal.ofReal ζ := by
  have hm : ∀ n : ℕ, NullMeasurableSet {ω | (n : ℝ) < |f ω|} P := fun n => (measurableSet_lt measurable_const (continuous_abs.measurable.comp hf)).nullMeasurableSet
  have ha : Antitone fun n : ℕ => {ω | (n : ℝ) < |f ω|} := fun m n hmn ω h => lt_of_le_of_lt (Nat.cast_le.2 hmn : (m : ℝ) ≤ n) (show (n : ℝ) < |f ω| from h)
  have h0 : ⋂ n : ℕ, {ω | (n : ℝ) < |f ω|} = ∅ := by
    ext ω
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨n, hn⟩ := exists_nat_ge |f ω|
    exact ⟨n, not_lt.2 hn⟩
  have h1 := tendsto_measure_iInter_atTop (μ := P) hm ha ⟨0, measure_ne_top _ _⟩
  rw [h0, measure_empty] at h1
  obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hζ))).exists
  exact ⟨n, n.cast_nonneg, hn.le⟩

theorem measurable_noise {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} {W : WNSpace → Ω → ℝ} (hW : IsWhiteNoise Q W) {φ : Ω → C(ℂ, ℝ)} {n : ℕ} (h : ∀ ω z, φ ω z = phiMN W Q 0 n z ω) : Measurable φ := by
  refine ContinuousMap.measurable_iff_eval.mpr fun z => ?_
  simp only [h]
  exact (LQGMetric.DDDF.isPhiVersion_phiMN hW n.zero_le).meas z

/-- The field in the plane with circle average zero. -/
def pin (h : Distribution 2) : LQGMetric.DistC := LQGMetric.addConst (toC h) (-LQGMetric.circleAvg (toC h) 1 0)

theorem measurable_circ : Measurable fun h : Distribution 2 => LQGMetric.circleAvg (toC h) 1 0 := (LQGMetric.measurable_circleAvg_left 1 0).comp measurable_toC

theorem isNormalized_pin : IsNormalizedWholePlaneGFF pin (normLGFLaw 2) := by
  have hh := isWholePlaneGFF_toC isNormalizedLGF_id.1
  refine isNormalizedWholePlaneGFF_iff_old.2 ⟨hh.addConst measurable_circ.neg, ?_⟩
  filter_upwards [LQGMetric.CircleAvg.ae_circleAvg_addConst_one_zero hh] with h hc
  have := hc (-LQGMetric.circleAvg (toC h) 1 0)
  exact this.trans (add_neg_cancel _)

/-- the centre of the unit square -/
def ctr : ℂ := ⟨1 / 2, 1 / 2⟩

theorem iso_aff (c : ℂ) (s : ℝ) (x : Space 2) : iso (aff c s x) = s • x + iso c := by
  rw [aff_eq, map_add, map_smul, iso.apply_symm_apply, add_comm]

theorem iso_mem_box {z : ℂ} (hz : z ∈ closedUnitSquare) : iso z ∈ HigherDimLFPP.Osc.box (0 : Space 2) 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  have e : iso z = !₂[z.re, z.im] := by
    ext i; exact congrFun (Complex.orthonormalBasisOneI_repr_apply z) i
  intro i
  rw [e]
  fin_cases i
  · simpa [abs_le] using ⟨by linarith, h2⟩
  · simpa [abs_le] using ⟨by linarith, h4⟩

theorem aff_mem_square {b s : ℝ} (hs : 0 < s) (hsb : s * (2 * b) ≤ 1 / 2) {x : Space 2} (hx : x ∈ HigherDimLFPP.DGZ.obox (0 : Space 2) (2 * b)) : aff ctr s x ∈ closedUnitSquare := by
  have e : iso.symm x = x 0 + x 1 * Complex.I := Complex.orthonormalBasisOneI_repr_symm_apply x
  have h0 := abs_lt.1 (hx 0)
  have h1 := abs_lt.1 (hx 1)
  simp only [PiLp.zero_apply, sub_zero] at h0 h1
  have k : ∀ t : ℝ, -(2 * b) < t ∧ t < 2 * b → 0 ≤ 1 / 2 + s * t ∧ 1 / 2 + s * t ≤ 1 := fun t ht => by constructor <;> nlinarith [ht.1, ht.2]
  have er : (aff ctr s x).re = 1 / 2 + s * x 0 := by simp [aff, e, ctr]
  have ei : (aff ctr s x).im = 1 / 2 + s * x 1 := by simp [aff, e, ctr]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [er]; exact (k _ h0).1
  · rw [er]; exact (k _ h0).2
  · rw [ei]; exact (k _ h1).1
  · rw [ei]; exact (k _ h1).2

theorem coupled (ϱ : Mollifier 2) {s : ℝ} (hs : 0 < s) {ζ : ℝ} (hζ : 0 < ζ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ ε : Scale, (2 : ℝ)⁻¹ ^ n / 2 ≤ s * ε.1 → s * ε.1 ≤ (2 : ℝ)⁻¹ ^ n →
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (Q : Measure Ω') (W : WNSpace → Ω' → ℝ) (φ : Ω' → C(ℂ, ℝ)) (R : Measure (Distribution 2 × C(ℂ, ℝ))),
      IsProbabilityMeasure Q ∧ IsWhiteNoise Q W ∧ (∀ ω z, φ ω z = phiMN W Q 0 n z ω) ∧ IsProbabilityMeasure R ∧ R.map Prod.fst = normLGFLaw 2 ∧ R.map Prod.snd = Q.map φ ∧
      R {p | ∃ x : Space 2, aff ctr s x ∈ closedUnitSquare ∧ C * √n + C < |mollify ϱ ε (resc s (iso ctr) p.1) x - p.2 (aff ctr s x)|} ≤ ENNReal.ofReal ζ := by
  have hζ4 : 0 < ζ / 4 := by positivity
  obtain ⟨C₁, hC₁, H₁⟩ := sup_tail ϱ
  obtain ⟨A₁, hA₁, hA₁'⟩ := exists_bound (P := normLGFLaw 2) (HigherDimLQGMetric.measurable_sphereAvg_left s (iso ctr)) hζ4
  obtain ⟨A₂, hA₂, hA₂'⟩ := exists_bound (P := normLGFLaw 2) measurable_circ hζ4
  have hX := fun ε : Ioi (0 : ℝ) => exists_heatVersion isNormalized_pin ε.1 ε.2
  choose X hXe hXs using hX
  obtain ⟨M, ε₀, hε₀, H₂⟩ := B2.DG20Pt.dg20_heat_version_phi_compact_sup_tight (normLGFLaw 2) pin isNormalized_pin X hXs closedUnitSquare LQGMetric.DFGPS.isCompact_closedUnitSquare subset_rfl (ζ / 4) hζ4
  have hh := isWholePlaneGFF_toC isNormalizedLGF_id.1
  refine ⟨C₁ + A₁ + A₂ + |M|, by positivity, ?_⟩
  have hsmall : ∀ᶠ n : ℕ in atTop, (2 : ℝ)⁻¹ ^ n < ε₀ := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually (gt_mem_nhds hε₀)
  filter_upwards [H₁ (ζ / 4) hζ4, hsmall, eventually_ge_atTop 1] with n hn1 hn2 hn3 ε h1 h2
  have hδ : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
  let δ : Ioi (0 : ℝ) := ⟨(2 : ℝ)⁻¹ ^ n, hδ⟩
  obtain ⟨Ω', m', Q, W, φ, R, hQ, hW, hφ, hR, hf, hsn, hB⟩ := H₂ δ hn2
  refine ⟨Ω', m', Q, W, φ, R, hQ, hW, fun ω z => by rw [hφ, phiMN, pow_zero], hR, hf, hsn, ?_⟩
  let ε' : Scale := ⟨s * ε.1, mul_pos hs ε.2⟩
  have hfst : ∀ B : Set (Distribution 2), R (Prod.fst ⁻¹' B) ≤ normLGFLaw 2 B := fun B => by
    conv_rhs => rw [← hf]
    exact Measure.le_map_apply measurable_fst.aemeasurable B
  -- the four bad events
  let B₁ : Set (Distribution 2) := {h | ∃ x ∈ HigherDimLFPP.Osc.box (0 : Space 2) 1, C₁ * √n < |mollify ϱ ε' h x - heatMollify ((2 : ℝ)⁻¹ ^ n) (toC h) (iso.symm x)|}
  let B₂ : Set (Distribution 2) := {h | A₁ < |sphereAvg h s (iso ctr)|}
  let B₃ : Set (Distribution 2) := {h | A₂ < |LQGMetric.circleAvg (toC h) 1 0|}
  let N : Set (Distribution 2) := {h | ¬ ∀ z : ℂ, X δ h z = heatMollify ((2 : ℝ)⁻¹ ^ n) (toC h) z - LQGMetric.circleAvg (toC h) 1 0}
  have hN : normLGFLaw 2 N = 0 := by
    change ∀ᵐ h ∂normLGFLaw 2, ∀ z : ℂ, X δ h z = heatMollify ((2 : ℝ)⁻¹ ^ n) (toC h) z - LQGMetric.circleAvg (toC h) 1 0
    filter_upwards [hXe δ, hh.ae_tendstoLocallyUniformly_heatMollify _ hδ.ne'] with h g1 g2 z
    have g3 := LQGMetric.DFGPS.heatMollify_addConst_of_tendsto hδ.ne' ((tendstoLocallyUniformlyOn_univ.2 g2.1).tendsto_at (mem_univ z)) (-LQGMetric.circleAvg (toC h) 1 0)
    rw [g1 z, sub_eq_add_neg]
    exact g3
  have hsub : {p : Distribution 2 × C(ℂ, ℝ) | ∃ x : Space 2, aff ctr s x ∈ closedUnitSquare ∧ (C₁ + A₁ + A₂ + |M|) * √n + (C₁ + A₁ + A₂ + |M|) < |mollify ϱ ε (resc s (iso ctr) p.1) x - p.2 (aff ctr s x)|} ⊆
      (Prod.fst ⁻¹' B₁ ∪ Prod.fst ⁻¹' B₂) ∪ (Prod.fst ⁻¹' B₃ ∪ {p | ∃ z ∈ closedUnitSquare, M < |X δ p.1 z - p.2 z|}) ∪ Prod.fst ⁻¹' N := by
    rintro ⟨h, f⟩ ⟨x, hx, hlt⟩
    by_contra hno
    simp only [mem_union, not_or, mem_preimage] at hno
    obtain ⟨⟨⟨n1, n2⟩, n3, n4⟩, n5⟩ := hno
    have a1 : |mollify ϱ ε' h (iso (aff ctr s x)) - heatMollify ((2 : ℝ)⁻¹ ^ n) (toC h) (aff ctr s x)| ≤ C₁ * √n := not_lt.1 fun hl => n1 ⟨_, iso_mem_box hx, by rwa [iso.symm_apply_apply]⟩
    have a2 : |sphereAvg h s (iso ctr)| ≤ A₁ := not_lt.1 n2
    have a3 : |LQGMetric.circleAvg (toC h) 1 0| ≤ A₂ := not_lt.1 n3
    have a4 : |X δ h (aff ctr s x) - f (aff ctr s x)| ≤ M := not_lt.1 fun hl => n4 ⟨_, hx, hl⟩
    have a5 := not_not.1 n5 (aff ctr s x)
    have a6 := mollify_resc ϱ ε' ⟨s, hs⟩ (iso ctr) x h
    have e : S11.divScale ε' ⟨s, hs⟩ = ε := Subtype.ext (by simp [S11.divScale, ε', hs.ne'])
    rw [e, ← iso_aff] at a6
    rw [a6] at a1
    rw [a5] at a4
    have hq : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hn3)
    have hM := le_abs_self M
    have hM0 := abs_nonneg M
    simp only at a1 hlt
    rw [abs_le] at a1 a2 a3 a4
    have hp : 0 ≤ (A₁ + A₂ + |M|) * √n := by positivity
    refine absurd hlt (not_lt.2 (abs_le.2 ⟨?_, ?_⟩)) <;> nlinarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]
  have t1 := (hfst B₁).trans (hn1 ε' h1 h2)
  have t2 := (hfst B₂).trans hA₁'
  have t3 := (hfst B₃).trans hA₂'
  have t5 : R (Prod.fst ⁻¹' N) ≤ 0 := (hfst N).trans hN.le
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add t1 t2)) ((measure_union_le _ _).trans (add_le_add t3 hB)))) t5).trans ?_
  rw [add_zero, ← ENNReal.ofReal_add hζ4.le hζ4.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end AlmostSureLFPP.Exq
