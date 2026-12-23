import NonposCharge.Defs.S15
import PositiveQMetric.Prelim.E21StationaryCouplingReal
import PositiveQMetric.S11.NoiseKeepingFine

/-!
# Lemma 15.6 (`lem:exp4`): sharp cutoff and mollification

`h_t - h * φ_ε = (H_t - H_{0,∞} * φ_ε) + (G - G * φ_ε)`. The first term is `stationary_sharp_coupling_real` with `u = 0`; the second is at most `2 sup |G|` over a fixed ball.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- The supremum of a random continuous function over a compact set is tight. -/
theorem exists_sup_bound_S15Shf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {G : Ω → C(Space d, ℝ)} (hG : Measurable G)
    {B : Set (Space d)} (hB : IsCompact B) {p : ℝ} (hp : 0 < p) :
    ∃ n : ℕ, P {ω | ∃ y ∈ B, (n : ℝ) < |G ω y|} ≤ ENNReal.ofReal p := by
  let A : ℕ → Set Ω := fun n => {ω | ∃ y ∈ B, (n : ℝ) < |G ω y|}
  have hA : ∀ n, MeasurableSet (A n) := fun n => by
    have ho : IsOpen {f : C(Space d, ℝ) | ∃ y ∈ B, (n : ℝ) < |f y|} := by
      have e : {f : C(Space d, ℝ) | ∃ y ∈ B, (n : ℝ) < |f y|} = ⋃ y ∈ B, {f | (n : ℝ) < |f y|} := by
        ext f; simp
      rw [e]
      exact isOpen_biUnion fun y _ => isOpen_lt continuous_const (continuous_eval_const y).abs
    exact hG ho.measurableSet
  have hanti : Antitone A := fun m n hmn ω ⟨y, hy, h⟩ => ⟨y, hy, (Nat.cast_le.2 hmn).trans_lt h⟩
  have hI : (⋂ n, A n) = ∅ := by
    ext ω
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨C, hC⟩ := (hB.image (G ω).continuous.abs).bddAbove
    obtain ⟨n, hn⟩ := exists_nat_gt C
    refine ⟨n, ?_⟩
    rintro ⟨y, hy, h⟩
    have := hC (mem_image_of_mem _ hy)
    linarith
  have ht := tendsto_measure_iInter_atTop (μ := P) (fun n => (hA n).nullMeasurableSet) hanti ⟨0, measure_ne_top P _⟩
  rw [hI, measure_empty] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hp))).exists
  exact ⟨n, hn.le⟩

/-- `|F * φ_ε| ≤ M` at `x` if `|F| ≤ M` on the ball of radius `R ≥ ε · (radius of the support of φ)` around `x`. -/
theorem abs_mollify_ofCont_le (φ : Mollifier d) (ε : Scale) (hε : ε.1 ≤ 1) {R : ℝ} (hR : 0 ≤ R) (hφ : ∀ z ∈ tsupport φ.1, ‖z‖ ≤ R) (F : C(Space d, ℝ)) {M : ℝ}
    (x : Space d) (hF : ∀ y, ‖x - y‖ ≤ R → |F y| ≤ M) : |mollify φ ε (ofCont F) x| ≤ M := by
  rw [S11.mollify_ofCont_apply]
  have hi : Integrable fun y => mollifierTest φ ε x y * M :=
    ((mollifierTest φ ε x).contDiff.continuous.integrable_of_hasCompactSupport (mollifierTest φ ε x).hasCompactSupport).mul_const M
  have h := norm_integral_le_of_norm_le hi (f := fun y => mollifierTest φ ε x y * F y) (Eventually.of_forall fun y => ?_)
  · rwa [integral_mul_const, integral_mollifierTest, one_mul, Real.norm_eq_abs] at h
  · change ‖mollifierTest φ ε x y * F y‖ ≤ mollifierTest φ ε x y * M
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mollifierTest_nonneg φ ε x y)]
    by_cases h0 : φ.1 (ε.1⁻¹ • (x - y)) = 0
    · rw [mollifierTest_apply, h0]; simp
    · refine mul_le_mul_of_nonneg_left (hF y ?_) (mollifierTest_nonneg φ ε x y)
      have h1 := hφ _ (subset_tsupport _ h0)
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos ε.2, inv_mul_le_iff₀ ε.2] at h1
      exact h1.trans (mul_le_of_le_one_left hR hε)

/-- **Lemma 15.6** (`lem:exp4`). -/
theorem cutoff_mollification [NeZero d] {K : NoiseKernel d} (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (φ : Mollifier d) {L : Set (Space d)} (hL : IsCompact L)
    {p : ℝ} (hp : 0 < p) : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0,
      P {ω | ∃ x ∈ L, C * √((t : ℝ) + 1) < |S.ht t ω x - mollify φ (dyadicScale t) (S.h ω) x|} ≤ ENNReal.ofReal p := by
  have := S.isProbabilityMeasure
  obtain ⟨C, hC, hX⟩ := stationary_sharp_coupling_real K φ S.whiteNoise S.fine L hL.isBounded (p / 2) (half_pos hp)
  obtain ⟨R, hR, hφ⟩ := φ.1.hasCompactSupport.isCompact.isBounded.exists_pos_norm_le
  obtain ⟨r, hr⟩ := hL.isBounded.exists_norm_le
  obtain ⟨n, hn⟩ := exists_sup_bound_S15Shf (P := P) (S.measurable_Gp .sphere) (isCompact_closedBall (0 : Space d) (r + R)) (half_pos hp)
  refine ⟨C + 2 * n, by positivity, fun t => ?_⟩
  have h1 := hX t (S.H 0 t) (S.isSharpVersion t) 0 zero_le_one
  rw [add_zero] at h1
  rw [← add_halves p, ENNReal.ofReal_add (half_pos hp).le (half_pos hp).le]
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add h1 hn))
  rintro ω ⟨x, hx, hlt⟩
  by_contra hcon
  rw [mem_union, not_or] at hcon
  obtain ⟨ha, hb⟩ := hcon
  simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at ha hb
  have hG : ∀ y, ‖x - y‖ ≤ R → |S.G ω y| ≤ n := fun y hy => hb y (by
    rw [mem_closedBall_zero_iff]
    have := norm_sub_le x (x - y)
    rw [sub_sub_cancel] at this
    linarith [hr x hx])
  have h2 := ha x hx
  have h3 := hG x (by simpa using hR.le)
  have h4 := abs_mollify_ofCont_le φ (dyadicScale t) (dyadicScale_le_one t) hR.le hφ (S.G ω) x hG
  have e : S.ht t ω x - mollify φ (dyadicScale t) (S.h ω) x =
      -(stationaryField φ t (S.Hfine ω) x - S.H 0 t x ω) + S.G ω x - mollify φ (dyadicScale t) (ofCont (S.G ω)) x := by
    change S.H 0 t x ω + S.G ω x - (mollify φ (dyadicScale t) (S.Hfine ω) x + mollify φ (dyadicScale t) (ofCont (S.G ω)) x) = _
    rw [stationaryField]
    ring
  have hs : 1 ≤ √((t : ℝ) + 1) := Real.one_le_sqrt.2 (by linarith [t.2])
  have h5 : (n : ℝ) ≤ n * √((t : ℝ) + 1) := le_mul_of_one_le_right n.cast_nonneg hs
  rw [e] at hlt
  rw [abs_le] at h2 h3 h4
  rcases lt_abs.1 hlt with h | h <;> nlinarith

end NonposCharge.Proofs
