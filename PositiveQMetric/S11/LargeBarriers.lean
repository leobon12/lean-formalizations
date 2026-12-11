import PositiveQMetric.S11.Inputs
import PositiveQMetric.S11.MenuErrors
import GaussianLQG.Probability.Gaussian
import Mathlib.Probability.Moments.Basic

/-!
# Large retained annular barriers

SV-11.4, Lemma 12.2, paper pp. 40–41, text lines 2201–2228.
The estimates concern the retained scalar crossing of B_(2^(j+1))\\B_(2^j),
before construction of the limiting metric. Gaussian and crossing errors are
combined by a union bound; no independence is required.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace PositiveQMetric

/-- Fatou transfers a strict lower-tail probability to an almost-sure scalar
limit, using openness of the strict sublevel set. It applies even when the
limit has mass exactly at the proposed threshold. -/
theorem s11_retained_lower_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f : ℕ → Ω → ℝ≥0∞) (g : Ω → ℝ≥0∞)
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hc : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω)))
    (t b : ℝ≥0∞) (hb : ∀ᶠ n in atTop, P {ω | f n ω < t} ≤ b) :
    P {ω | g ω < t} ≤ b := by
  let E : ℕ → Set Ω := fun n => {ω | f n ω < t}
  let F : Set Ω := {ω | g ω < t}
  have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_lt (hf n) measurable_const
  have hF : MeasurableSet F := measurableSet_lt hg measurable_const
  have hpoint : ∀ᵐ ω ∂P,
      F.indicator (fun _ => (1 : ℝ≥0∞)) ω ≤
        liminf (fun n => (E n).indicator (fun _ => (1 : ℝ≥0∞)) ω) atTop := by
    filter_upwards [hc] with ω hω
    by_cases h : g ω < t
    · have he : ∀ᶠ n in atTop, f n ω < t := hω.eventually (gt_mem_nhds h)
      have hh : ∀ᶠ n in atTop, (E n).indicator (fun _ => (1 : ℝ≥0∞)) ω = 1 := by
        filter_upwards [he] with n hn
        simp [E, hn]
      rw [show F.indicator (fun _ => (1 : ℝ≥0∞)) ω = 1 by simp [F, h]]
      exact le_liminf_of_le (by isBoundedDefault) (hh.mono fun _ hn => hn.ge)
    · simp [F, h]
  calc
    P {ω | g ω < t} = ∫⁻ ω, F.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
      rw [lintegral_indicator_const hF, one_mul]
    _ ≤ ∫⁻ ω, liminf (fun n => (E n).indicator (fun _ => (1 : ℝ≥0∞)) ω) atTop ∂P :=
      lintegral_mono_ae hpoint
    _ ≤ liminf (fun n => ∫⁻ ω, (E n).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P) atTop :=
      lintegral_liminf_le (fun n => measurable_const.indicator (hE n))
    _ ≤ b := by
      apply (liminf_le_limsup).trans
      apply limsup_le_of_le (by isBoundedDefault)
      exact hb.mono fun n hn => by
        simpa only [lintegral_indicator_const (hE n), one_mul] using hn

/-- A centered Gaussian with variance ≤vj+v0 has exponentially summable
lower tails at any fixed negative linear slope. This is a specialization of
the proved Gaussian MGF formula and Chernoff inequality. -/
theorem s11_gaussian_linear_lower_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (G : Ω → ℝ)
    (hG : HasGaussianLaw G P) (hmean : (∫ ω, G ω ∂P) = 0)
    {v v0 a : ℝ} (hv : 0 < v) (ha : 0 < a) (j : ℕ)
    (hvar : Var[G; P] ≤ v * j + v0) :
    P.real {ω | G ω ≤ -a * j} ≤
      Real.exp (v0 * (a / v) ^ 2 / 2) * Real.exp (-(a ^ 2 / (2 * v)) * j) := by
  have hLaw := GaussianLQG.hasLaw_of_hasGaussianLaw hG hmean
  have ht := measure_le_le_exp_mul_mgf (X := G) (μ := P) (-a * j)
    (t := -(a / v)) (neg_nonpos.mpr (div_nonneg ha.le hv.le))
    (GaussianLQG.integrable_exp_mul_of_hasLaw_gaussianReal hLaw _)
  rw [mgf_gaussianReal hLaw, zero_mul, zero_add, ← Real.exp_add] at ht
  have he : ((Var[G; P]).toNNReal : ℝ) = Var[G; P] :=
    Real.coe_toNNReal _ (variance_nonneg G P)
  rw [he] at ht
  calc
    _ ≤ Real.exp (-(-(a / v)) * (-a * j) + Var[G; P] * (-(a / v)) ^ 2 / 2) := ht
    _ ≤ Real.exp (v0 * (a / v) ^ 2 / 2 - (a ^ 2 / (2 * v)) * j) := by
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_right hvar (sq_nonneg (a / v))
      have heq : -(-(a / v)) * (-a * j) + (v * j + v0) * (-(a / v)) ^ 2 / 2 =
          v0 * (a / v) ^ 2 / 2 - (a ^ 2 / (2 * v)) * j := by
        field_simp
        ring
      rw [← heq]
      nlinarith
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; congr 2; ring

/-- Markov converts a unit inverse moment into a small-crossing tail. -/
theorem s11_inverse_crossing_lower_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ≥0∞) (hY : Measurable Y)
    {K t : ℝ≥0∞} (ht0 : t ≠ 0) (htt : t ≠ ∞)
    (hK : ∫⁻ ω, Y ω ^ (-1 : ℝ) ∂P ≤ K) :
    P {ω | Y ω < t} ≤ K * t := by
  have hsub : {ω | Y ω < t} ⊆ {ω | t⁻¹ ≤ (Y ω)⁻¹} :=
    fun ω hω => ENNReal.inv_le_inv.mpr (le_of_lt hω)
  calc
    _ ≤ P {ω | t⁻¹ ≤ (Y ω)⁻¹} := measure_mono hsub
    _ ≤ (∫⁻ ω, (Y ω)⁻¹ ∂P) / t⁻¹ :=
      meas_ge_le_lintegral_div hY.inv.aemeasurable (by simpa using htt) (by simpa using ht0)
    _ ≤ K / t⁻¹ := by gcongr; simpa only [ENNReal.rpow_neg_one] using hK
    _ = K * t := by simp [div_eq_mul_inv]

/-- Finite omission of initial scales does not affect first Borel–Cantelli.
This form also records exactly the eventual-in-n probability transfer used
for a retained large annulus. -/
theorem s11_ae_eventually_retained_lower {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → ℕ → Ω → ℝ≥0∞) (Z : ℕ → Ω → ℝ≥0∞)
    (hX : ∀ n j, Measurable (X n j)) (hZ : ∀ j, Measurable (Z j))
    (hc : ∀ j, ∀ᵐ ω ∂P, Tendsto (fun n => X n j ω) atTop (𝓝 (Z j ω)))
    (t b : ℕ → ℝ≥0∞) (hsum : (∑' j, b j) ≠ ∞)
    (hpre : ∀ᶠ j in atTop, ∀ᶠ n in atTop, P {ω | X n j ω < t j} ≤ b j) :
    ∀ᵐ ω ∂P, ∀ᶠ j in atTop, t j ≤ Z j ω := by
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hpre
  have hprob (j : ℕ) : P {ω | Z (j + J) ω < t (j + J)} ≤ b (j + J) :=
    s11_retained_lower_tail P (fun n => X n (j + J)) (Z (j + J))
      (fun n => hX n (j + J)) (hZ (j + J)) (hc (j + J)) _ _ (hJ _ (by omega))
  have htail : (∑' j : ℕ, b (j + J)) ≠ ∞ := ne_top_of_le_ne_top hsum
    (ENNReal.tsum_comp_le_tsum_of_injective (fun _ _ h => Nat.add_right_cancel h) b)
  have hp : (∑' j : ℕ, P {ω | Z (j + J) ω < t (j + J)}) ≠ ∞ :=
    ne_top_of_le_ne_top htail (ENNReal.tsum_le_tsum hprob)
  filter_upwards [ae_eventually_notMem hp] with ω hω
  obtain ⟨K, hK⟩ := eventually_atTop.mp hω
  exact eventually_atTop.mpr ⟨K + J, fun j hj => by
    have hh := hK (j - J) (by omega)
    simp only [not_lt] at hh
    simpa only [Nat.sub_add_cancel (by omega : J ≤ j)] using hh⟩

/-- The fixed positive normalizer constant is absorbed by the strict
exponent gap at large dyadic radii. -/
theorem s11_eventually_normalizer_gap {ell c : ℝ} (hell : 0 < ell) (hc : 0 < c) :
    ∀ᶠ j : ℕ in atTop,
      Real.exp (ell * j / 2) ≤ c * Real.exp (11 * ell * j / 16) := by
  have ht : Tendsto (fun j : ℕ => (3 * ell / 16) * (j : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (-Real.log c))] with j hj
  calc
    Real.exp (ell * j / 2) ≤ Real.exp (Real.log c + 11 * ell * j / 16) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = c * Real.exp (11 * ell * j / 16) := by rw [Real.exp_add, Real.exp_log hc]

/-- Each exponentially decaying error term is summable as an ENNReal bound. -/
theorem s11_exp_error_sum_finite {C : ℝ≥0∞} (hC : C ≠ ∞) {c : ℝ} (hc : 0 < c) :
    (∑' j : ℕ, C * ENNReal.ofReal (Real.exp (-c * j))) ≠ ∞ := by
  have hs : Summable (fun j : ℕ => Real.exp (-c * j)) := by
    have hg := summable_geometric_of_lt_one (Real.exp_nonneg (-c))
      (Real.exp_lt_one_iff.mpr (by linarith))
    convert hg using 1
    funext j
    rw [show -c * (j : ℝ) = (j : ℝ) * (-c) by ring, Real.exp_nat_mul]
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top hC hs.tsum_ofReal_lt_top.ne

/-- The two exceptional factors in the scaling representation are combined
by the union bound. The normalizer and both retained scales are deterministic;
no independence of the Gaussian and unit-scale crossing is used. -/
theorem s11_scaled_crossing_lower_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X Y : Ω → ℝ≥0∞) (G : Ω → ℝ)
    (A ξ ell c : ℝ) (hc : 0 < c) (j : ℕ)
    (hscale : IdentDistrib X (fun ω => ENNReal.ofReal (A * Real.exp (ξ * G ω)) * Y ω) P P)
    (hA : c * Real.exp (15 * ell * j / 16) ≤ A)
    (hgap : Real.exp (ell * j / 2) ≤ c * Real.exp (11 * ell * j / 16)) :
    P {ω | X ω < ENNReal.ofReal (Real.exp (ell * j / 2))} ≤
      P {ω | Real.exp (ξ * G ω) < Real.exp (-ell * j / 8)} +
      P {ω | Y ω < ENNReal.ofReal (Real.exp (-ell * j / 8))} := by
  have hm := hscale.measure_mem_eq
    (measurableSet_Iio (a := ENNReal.ofReal (Real.exp (ell * j / 2))))
  change P (X ⁻¹' Iio _) ≤ _
  rw [hm]
  apply (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  simp only [mem_preimage, mem_Iio] at hω
  by_contra hn
  have hGn : Real.exp (-ell * j / 8) ≤ Real.exp (ξ * G ω) := by
    by_contra h; exact hn (Or.inl (lt_of_not_ge h))
  have hYn : ENNReal.ofReal (Real.exp (-ell * j / 8)) ≤ Y ω := by
    by_contra h; exact hn (Or.inr (lt_of_not_ge h))
  have hprod : ENNReal.ofReal (Real.exp (ell * j / 2)) ≤
      ENNReal.ofReal (A * Real.exp (ξ * G ω)) * Y ω := by
    calc
      _ ≤ ENNReal.ofReal (c * Real.exp (11 * ell * j / 16)) := ENNReal.ofReal_le_ofReal hgap
      _ = ENNReal.ofReal (c * Real.exp (15 * ell * j / 16) *
          Real.exp (-ell * j / 8)) * ENNReal.ofReal (Real.exp (-ell * j / 8)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ ENNReal.ofReal (A * Real.exp (ξ * G ω)) * Y ω := by
        apply mul_le_mul' _ hYn
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul hA hGn (Real.exp_pos _).le
          ((mul_pos hc (Real.exp_pos _)).le.trans hA)
  exact hω.not_ge hprod

/-- SV-11.4 (Lemma 12.2): large retained scalar crossings eventually exceed
2^(j ξQ/2) and tend to infinity. The only named inputs are producing results
from §2 and Theorem 11.1; the large-annulus conclusion is proved here. -/
theorem s11_large_crossings_tendsto_top {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℕ → ℕ → Ω → ℝ≥0∞)
    (Z : ℕ → Ω → ℝ≥0∞) (A : ℕ → ℕ → ℝ) (G : ℕ → ℕ → Ω → ℝ)
    (ξ Q : ℝ) (hξ : 0 < ξ) (hQ : 0 < Q)
    (hX : ∀ n j, Measurable (X n j)) (hY : ∀ n j, Measurable (Y n j))
    (hZ : ∀ j, Measurable (Z j))
    (hconv : ∀ j, ∀ᵐ ω ∂P, Tendsto (fun n => X n j ω) atTop (𝓝 (Z j ω)))
    (hscale : S11ScaleLawInput P X Y A G ξ)
    (hgauss : S11SphericalAverageInput P G)
    (hnorm : S11NormalizerRatioInput A ξ Q)
    (hinv : S11InverseCrossingInput P Y) :
    ∀ᵐ ω ∂P, (∀ᶠ j : ℕ in atTop,
      ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * ξ * Q / 2)) ≤ Z j ω) ∧
      Tendsto (fun j => Z j ω) atTop (𝓝 ∞) := by
  let ell : ℝ := ξ * Q * Real.log 2
  let a : ℝ := Q * Real.log 2 / 8
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hell : 0 < ell := by dsimp [ell]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨c, hc, hA⟩ := hnorm (ξ * Q / 16) (by positivity)
  obtain ⟨V0, hV0, hG⟩ := hgauss
  obtain ⟨K, hK, hYm⟩ := hinv 1 zero_lt_one
  let CG : ℝ := Real.exp (V0 * (a / Real.log 2) ^ 2 / 2)
  let cG : ℝ := a ^ 2 / (2 * Real.log 2)
  have hcG : 0 < cG := by dsimp [cG]; positivity
  let t : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (Real.exp (ell * j / 2))
  let s : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (Real.exp (-ell * j / 8))
  let b : ℕ → ℝ≥0∞ := fun j =>
    ENNReal.ofReal CG * ENNReal.ofReal (Real.exp (-cG * j)) + K * s j
  have hsum : (∑' j : ℕ, b j) ≠ ∞ := by
    rw [show (fun j => b j) = (fun j : ℕ =>
      ENNReal.ofReal CG * ENNReal.ofReal (Real.exp (-cG * j)) +
        K * ENNReal.ofReal (Real.exp (-(ell / 8) * j))) by
          funext j; dsimp [b, s]; congr 3; ring]
    rw [ENNReal.tsum_add]
    exact ENNReal.add_ne_top.mpr
      ⟨s11_exp_error_sum_finite ENNReal.ofReal_ne_top hcG,
        s11_exp_error_sum_finite hK (by positivity : 0 < ell / 8)⟩
  have hprobG (n j : ℕ) :
      P {ω | Real.exp (ξ * G n j ω) < Real.exp (-ell * j / 8)} ≤
        ENNReal.ofReal CG * ENNReal.ofReal (Real.exp (-cG * j)) := by
    have hsub : {ω | Real.exp (ξ * G n j ω) < Real.exp (-ell * j / 8)} ⊆
        {ω | G n j ω ≤ -a * j} := by
      intro ω hω
      have hh := Real.exp_lt_exp.mp hω
      have he : ell / 8 = ξ * a := by dsimp [ell, a]; ring
      rw [show -ell * (j : ℝ) / 8 = -(ell / 8) * j by ring, he] at hh
      have h2 : ξ * G n j ω < ξ * (-a * j) := by linarith [hh]
      exact (lt_of_mul_lt_mul_left h2 hξ.le).le
    have hh := s11_gaussian_linear_lower_tail P (G n j) (hG n j).1 (hG n j).2.1
      hlog ha j (hG n j).2.2
    calc
      _ ≤ P {ω | G n j ω ≤ -a * j} := measure_mono hsub
      _ = ENNReal.ofReal (P.real {ω | G n j ω ≤ -a * j}) :=
        (ofReal_measureReal (μ := P) (s := {ω | G n j ω ≤ -a * j})).symm
      _ ≤ ENNReal.ofReal (CG * Real.exp (-cG * j)) := ENNReal.ofReal_le_ofReal hh
      _ = _ := ENNReal.ofReal_mul (by dsimp [CG]; positivity)
  have hpre : ∀ᶠ j in atTop, ∀ᶠ n in atTop, P {ω | X n j ω < t j} ≤ b j := by
    filter_upwards [s11_eventually_normalizer_gap hell hc] with j hj
    filter_upwards [hA j, hYm j] with n hn hmn
    have hnum : c * Real.exp (15 * ell * j / 16) ≤ A n j := by
      convert hn using 1
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 2
      dsimp [ell]
      ring
    have hpy : P {ω | Y n j ω < s j} ≤ K * s j :=
      s11_inverse_crossing_lower_tail P (Y n j) (hY n j)
        (by dsimp [s]; exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
        ENNReal.ofReal_ne_top hmn
    exact (s11_scaled_crossing_lower_tail P (X n j) (Y n j) (G n j)
      (A n j) ξ ell c hc j (hscale n j) hnum hj).trans
        (add_le_add (hprobG n j) hpy)
  have hevent := s11_ae_eventually_retained_lower P X Z hX hZ hconv t b hsum hpre
  have ht : Tendsto t atTop (𝓝 ∞) := by
    apply ENNReal.tendsto_ofReal_nhds_top.mpr
    apply Real.tendsto_exp_atTop.comp
    have hh : Tendsto (fun j : ℕ => (ell / 2) * (j : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
    simpa only [mul_div_assoc, div_mul_eq_mul_div] using hh
  filter_upwards [hevent] with ω hω
  have htop : Tendsto (fun j => Z j ω) atTop (𝓝 ∞) := by
    apply ENNReal.tendsto_nhds_top_iff_nnreal.mpr
    intro r
    filter_upwards [(ENNReal.tendsto_nhds_top_iff_nnreal.mp ht) r, hω] with j hj hj'
    exact hj.trans_le hj'
  refine ⟨?_, htop⟩
  convert hω using 1
  congr 1
  funext j
  dsimp [t, ell]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 2
  ring

end PositiveQMetric
#print axioms PositiveQMetric.s11_retained_lower_tail
#print axioms PositiveQMetric.s11_gaussian_linear_lower_tail

#print axioms PositiveQMetric.s11_inverse_crossing_lower_tail
#print axioms PositiveQMetric.s11_ae_eventually_retained_lower
#print axioms PositiveQMetric.s11_large_crossings_tendsto_top
