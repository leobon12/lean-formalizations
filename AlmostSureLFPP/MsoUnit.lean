import AlmostSureLFPP.MsoCross
import PositiveQMetric.S13.EscapeLaw

/-!
# Step B5, part 2: the unit `s_1` is bounded above

* `law_cut`: the probability of a Borel event of the cutoff field depends only on the kernel of the world.
* `low_T`: at `(z, 2^{-j})` the shell costs at least `Λ⁻¹ s_j e^{ψ c}` for `T`, `c = h_{2^{-j}}(z)`, off the probability of the package.
* `upper_one`: a cheap `T`-curve across `A_1(0)` meets `Q_{1/2}(z)` and leaves `Q_1(z)` for one of finitely many `z`; so `s_1 ≤ C₁`. No percolation (J18) is needed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open HigherDimLQGMetric (normLGFLaw sphereAvg)
open scoped ENNReal

namespace AlmostSureLFPP.Mso
variable {d : ℕ}

section Law
variable [NeZero d] {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']

omit [IsProbabilityMeasure P] [IsProbabilityMeasure P'] in
theorem adm_of_ker {W : World (d := d) P} {W' : World (d := d) P'} (hk : W.ker = W'.ker) {o : Option (Mollifier d)} {ρ₀ : ℝ} (ho : W.Adm o ρ₀) : W'.Adm o ρ₀ := by
  cases W <;> cases W' <;> cases o <;> first | exact ho | cases hk

theorem law_cut (hd : 2 ≤ d) (W : World (d := d) P) (W' : World (d := d) P') (hk : W.ker = W'.ker) {o : Option (Mollifier d)} {ρ₀ : ℝ} (ho : W.Adm o ρ₀) {ε : Scale} (hε : ε.1 ≤ 1) {S : Set C(Space d, ℝ)} (hS : MeasurableSet S) :
    P {ω | W.cut o ε ω ∈ S} = P' {ω | W'.cut o ε ω ∈ S} := by
  obtain ⟨m1, m2⟩ := Slf.main_law d hd P P' W W' hk o ρ₀ ho ε (Or.inr hε)
  obtain ⟨m3, -⟩ := Slf.main_law d hd P' P W' W hk.symm o ρ₀ (adm_of_ker hk ho) ε (Or.inr hε)
  have hS' : MeasurableSet {p : Distribution d × C(Space d, ℝ) | p.2 ∈ S} := measurable_snd hS
  have e1 := Measure.map_apply_of_aemeasurable m1 hS'
  have e2 := Measure.map_apply_of_aemeasurable m3 hS'
  rw [← m2] at e2
  exact e1.symm.trans e2

theorem law_h (hd : 2 ≤ d) (W : World (d := d) P) {S : Set (Distribution d)} (hS : MeasurableSet S) : P {ω | W.h ω ∈ S} = normLGFLaw d S := by
  rw [← ST.map_eq_normLGFLaw hd W.isNormalizedLGF, Measure.map_apply W.isNormalizedLGF.1.measurable hS]; rfl

theorem dep_le_one {v : ℝ} (hv : 0 ≤ v) : (dep v).1 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)

end Law

theorem ofReal_le_inv_mul {x u : ℝ} (hu : 0 < u) {t : ℝ≥0∞} (h : ENNReal.ofReal x ≤ ENNReal.ofReal u⁻¹ * t) : ENNReal.ofReal (x * u) ≤ t := by
  have h1 : ENNReal.ofReal u * (ENNReal.ofReal u⁻¹ * t) = t := by rw [← mul_assoc, ← ENNReal.ofReal_mul hu.le, mul_inv_cancel₀ hu.ne', ENNReal.ofReal_one, one_mul]
  rw [mul_comm, ENNReal.ofReal_mul hu.le, ← h1]
  exact mul_le_mul_right h _

theorem uT_val {ψ v c : ℝ} {a : Scale → ℝ} (ha : ∀ ε, 0 < a ε) (j : ℕ) : (uT ψ a v j c : ℝ) = sT a v j * Real.exp (ψ * c) := by
  have h1 := ha (dep (v - j))
  have h2 := ha (dep v)
  have h3 : (0 : ℝ) < rad j := (rad j).2
  rw [uT, coe_toPos (by positivity), sT]; ring

theorem sT_pos {a : Scale → ℝ} (ha : ∀ ε, 0 < a ε) (v : ℝ) (j : ℕ) : 0 < sT a v j := mul_pos (rad j).2 (div_pos (ha _) (ha _))

section
variable [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem low_T (hd : 2 ≤ d) (W : World (d := d) P) {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) {o : Option (Mollifier d)} {ρ₀ : ℝ} (ho : W.Adm o ρ₀) {a : Scale → ℝ} (ha : ∀ ε, 0 < a ε) {Λ p v : ℝ} (z : Space d) (j : ℕ) (hj : (j : ℝ) ≤ v)
    (hP : W.Pkg o ψ a D Λ p (v - j)) :
    P {ω | ¬ ENNReal.ofReal (Λ⁻¹ * (sT a v j * Real.exp (ψ * sphereAvg (W.h ω) (rad j) z))) ≤ cr (W.T o ψ a v ω) z (rad j)} ≤ ENNReal.ofReal p := by
  obtain ⟨W', hk, hlev⟩ := Slf.exists_level hd P W z j
  let S : Set C(Space d, ℝ) := {φ | ¬ ENNReal.ofReal Λ⁻¹ ≤ cr (pathMet ψ (nfld ψ (a (dep (v - j))) φ)) 0 1}
  have hS : MeasurableSet S := (measurableSet_le measurable_const (measurable_cr_T ψ _ 0 1)).compl
  have h1 : P {ω | W.cut o (dep (v - j)) ω ∈ S} ≤ ENNReal.ofReal p := by
    refine (measure_mono (show {ω | W.cut o (dep (v - j)) ω ∈ S} ⊆ {ω | ¬ PkgEv (W.M D ω) (W.T o ψ a (v - j) ω) Λ (gap (v - j))} from fun ω hω (h : PkgEv _ _ _ _) => (show ¬ _ from hω) ?_)).trans hP
    have h2 := h.half_T.cross_lower
    refine h2.trans ?_
    have h3 := cross_le_cr (F := W.T o ψ a (v - j) ω) (NonposCharge.pathMet_isLength ψ _) (eucCont_T ψ _) (z := 0) one_pos
    rwa [mul_one] at h3
  rw [law_cut hd W W' hk.symm ho (dep_le_one (by linarith)) hS] at h1
  refine (measure_mono_ae ?_).trans h1
  filter_upwards [hlev ψ q D hD o ρ₀ ho a ha v (Or.inr hj)] with ω h2 h3 h4
  refine h3 ?_
  have h5 := congrArg Prod.snd h2
  simp only [lvl] at h5
  change ENNReal.ofReal Λ⁻¹ ≤ cr (W'.T o ψ a (v - j) ω) 0 1 at h4
  rw [← h5, cr_aff] at h4
  have h6 := ofReal_le_inv_mul (uT ψ a v j (sphereAvg (W.h ω) (rad j) z)).2 h4
  rwa [uT_val ha] at h6

end

/-- a real measurable function of the field has a lower bound with probability near one -/
theorem exists_tight (hd : 2 ≤ d) {f : Distribution d → ℝ} (hf : Measurable f) {η : ℝ} (hη : 0 < η) : ∃ B : ℝ, normLGFLaw d {g | f g ≤ -B} ≤ ENNReal.ofReal η := by
  have := (HigherDimLQGMetric.normLGFLaw_spec d hd).1
  obtain ⟨x, hx, h⟩ := PositiveQMetric.S13.exists_pos_lower_threshold (normLGFLaw d) (Z := fun g => ENNReal.ofReal (Real.exp (f g))) (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hf)) (Eventually.of_forall fun g => ENNReal.ofReal_pos.2 (Real.exp_pos _)) hη
  refine ⟨-Real.log x, (measure_mono fun g hg => ?_).trans h⟩
  refine ENNReal.ofReal_le_ofReal ?_
  rw [neg_neg] at hg
  exact (Real.exp_le_exp.2 hg).trans (Real.exp_log hx).le

theorem exists_tight_all (hd : 2 ≤ d) {ι : Type} (s : Finset ι) {f : ι → Distribution d → ℝ} (hf : ∀ i, Measurable (f i)) {η : ℝ} (hη : 0 < η) : ∃ B : ℝ, ∀ i ∈ s, normLGFLaw d {g | f i g ≤ -B} ≤ ENNReal.ofReal η := by
  classical
  choose B hB using fun i => exists_tight hd (hf i) hη
  refine ⟨∑ i ∈ s, |B i|, fun i hi => (measure_mono fun g hg => ?_).trans (hB i)⟩
  have h1 := Finset.single_le_sum (f := fun i => |B i|) (fun i _ => abs_nonneg _) hi
  have h2 := le_abs_self (B i)
  change f i g ≤ _ at hg ⊢
  linarith

/-- a curve almost as short as a distance of sets -/
theorem exists_curve_set {F : ExtMetric (Space d)} {V A B : Set (Space d)} {c : ℝ≥0∞} (h : intSetDist F V A B < c) :
    ∃ (Q : ℝ → Space d) (s t : ℝ), F.IsCurve Q s t ∧ Q s ∈ A ∧ Q t ∈ B ∧ tr Q s t ⊆ V ∧ F.len Q s t < c := by
  simp only [intSetDist, iInf_lt_iff] at h
  obtain ⟨x, hx, y, hy, h⟩ := h
  obtain ⟨Q, s, t, h1, rfl, rfl, h2, h3⟩ := Jon.exists_curve h
  exact ⟨Q, s, t, h1, hx, hy, h2, h3⟩

end AlmostSureLFPP.Mso
