import PositiveQMetric.S21.WitnessTransport
import PositiveQMetric.S21.SuppressionAssembly

/-!
# SV-21.5's scale bridge and Lemma 13.44 for the actual unit

Lemma 13.44 (paper p. 96) asserts a probability lower bound for the capped
witness at *every* radius; SV-21.5's proof obtains it at the dyadic radii
`64^j` from the scale density of SV-18.5 and needs that the capped-witness
probability with the actual unit `s_r(0) = r^{ξQ} e^{ξ h_r(0)}` does not depend
on the radius (scale covariance of strong assignments and scale invariance of
the canonical law modulo constants). This file proves this for dyadic ratios,
which is all the proof uses:

* `s21_capped_dilate`, `s21_cappedWitness_similarity`: deterministic transport
  of the capped witness under `x ↦ r x` (time rescaled by the metric factor);
* `s21_cappedWitness_scale_le`: `P(W_ρ) ≤ P(W_{ρ/λ})` whenever the sphere
  average identity `(h(λ·))_{ρ/λ}(0) = h_ρ(0)` holds a.s.; this is verified for
  `λ = 2^k` and `λ = 2^{-k}` (`s21_sph_two_pow`, `s21_sph_two_pow_inv`);
* `s21_cappedWitness_scale_eq_64`: `P(W_1) = P(W_{64^j})` for every `j ∈ ℤ`;
* `s21_uniform_capped_witness_probability_unit`: SV-21.5's conclusion at the
  radius `1` from the density and `hbuf` with only these dyadic radii;
* `s21_uniform_capped_witness_actual`: Lemma 13.44 at radius `1` for strong
  `D, E` under the canonical law, from SV-18's label input and SV-21.3's
  good-time envelope only (`hbuf` and `hscale` are now proved).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open Assembly HigherDimLQGMetric

theorem s21_capped_dilate {d : ℕ} (r : Scale) (ρ : ℝ) :
    s21Dilation r 0 '' cappedConstraint (0 : Space d) (ρ / r.1) = cappedConstraint 0 ρ := by
  have hr0 : r.1 ≠ 0 := r.2.ne'
  have hri : 0 ≤ r.1⁻¹ := inv_nonneg.mpr r.2.le
  ext y
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    rw [sub_zero] at h1 h2
    change ρ / 4 ≤ cubicalRadius (0 + r.1 • x - 0) ∧ cubicalRadius (0 + r.1 • x - 0) ≤ 4 * ρ
    rw [zero_add, sub_zero, s21_cubicalRadius_smul r.2]
    constructor
    · calc ρ / 4 = r.1 * (ρ / r.1 / 4) := by field_simp
        _ ≤ r.1 * cubicalRadius x := mul_le_mul_of_nonneg_left h1 r.2.le
    · calc r.1 * cubicalRadius x ≤ r.1 * (4 * (ρ / r.1)) := mul_le_mul_of_nonneg_left h2 r.2.le
        _ = 4 * ρ := by field_simp
  · rintro ⟨h1, h2⟩
    rw [sub_zero] at h1 h2
    refine ⟨r.1⁻¹ • y, ?_, ?_⟩
    · change ρ / r.1 / 4 ≤ cubicalRadius (r.1⁻¹ • y - 0) ∧
        cubicalRadius (r.1⁻¹ • y - 0) ≤ 4 * (ρ / r.1)
      rw [sub_zero, s21_cubicalRadius_smul (inv_pos.mpr r.2)]
      constructor
      · calc ρ / r.1 / 4 = r.1⁻¹ * (ρ / 4) := by ring
          _ ≤ r.1⁻¹ * cubicalRadius y := mul_le_mul_of_nonneg_left h1 hri
      · calc r.1⁻¹ * cubicalRadius y ≤ r.1⁻¹ * (4 * ρ) := mul_le_mul_of_nonneg_left h2 hri
          _ = 4 * (ρ / r.1) := by ring
    · change 0 + r.1 • r.1⁻¹ • y = y
      rw [zero_add, smul_smul, mul_inv_cancel₀ hr0, one_smul]

/-- **Capped witnesses under dilations about `0`** (deterministic). -/
theorem s21_cappedWitness_similarity (p : Parameters) (A A' B B' : MetricValue p)
    (r : Scale) {σ : ℝ} (hσ : 0 < σ)
    (hA : ∀ x y, A (s21Dilation r 0 x, s21Dilation r 0 y) = ENNReal.ofReal σ * A' (x, y))
    (hB : ∀ x y, B (s21Dilation r 0 x, s21Dilation r 0 y) = ENNReal.ofReal σ * B' (x, y))
    {ρ c s AH : ℝ} (hW : CappedWitness A.toExtMetric B.toExtMetric 0 ρ c s AH) :
    CappedWitness A'.toExtMetric B'.toExtMetric 0 (ρ / r.1) c (s / σ) AH := by
  set e := s21Dilation r (0 : Space p.d) with he
  set K' := cappedConstraint (0 : Space p.d) (ρ / r.1) with hK'
  have hK : e '' K' = cappedConstraint 0 ρ := s21_capped_dilate r ρ
  unfold CappedWitness at hW
  rw [← hK] at hW
  obtain ⟨a, b, P, u, v, hab, hgeo, hunit, hcont, hlenb, hPa, hPb, hau, huv, hvb, hPu, hPv,
    hband, hratio⟩ := hW
  have hσ0 : ENNReal.ofReal σ ≠ 0 := (ENNReal.ofReal_pos.mpr hσ).ne'
  have hσt : ENNReal.ofReal σ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hσinv : ENNReal.ofReal σ⁻¹ * ENNReal.ofReal σ = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hσ.le), inv_mul_cancel₀ hσ.ne', ENNReal.ofReal_one]
  have hσdiv : ∀ x : ℝ, σ * (x / σ) = x := fun x => by field_simp
  have hint (F F' : MetricValue p)
      (hF : ∀ x y, F (e x, e y) = ENNReal.ofReal σ * F' (x, y)) (x y : Space p.d) :
      internalEDist (F.toExtMetric.pt '' (e '' K')) (F.toExtMetric.pt (e x)) (F.toExtMetric.pt (e y)) =
        ENNReal.ofReal σ * internalEDist (F'.toExtMetric.pt '' K') (F'.toExtMetric.pt x)
          (F'.toExtMetric.pt y) :=
    S14.internal_image_of_dist_eq F' F e hσ0 hσt hF K' x y
  have hmem (t : ℝ) : e.symm (P (σ * t) : Space p.d) ∈ K' := by
    obtain ⟨k, hk, hke⟩ := (P (σ * t)).2
    rw [← hke, e.symm_apply_apply]; exact hk
  let P' : ℝ → K' := fun t => ⟨e.symm (P (σ * t) : Space p.d), hmem t⟩
  have hP' (t : ℝ) : e (P' t : Space p.d) = (P (σ * t) : Space p.d) := e.apply_symm_apply _
  have hPd (x : ℝ) : e (P' (x / σ) : Space p.d) = (P x : Space p.d) := by rw [hP', hσdiv]
  have hmapsI : ∀ t ∈ Icc (a / σ) (b / σ), σ * t ∈ Icc a b := fun t ht =>
    ⟨by rw [← hσdiv a]; exact mul_le_mul_of_nonneg_left ht.1 hσ.le,
     by rw [← hσdiv b]; exact mul_le_mul_of_nonneg_left ht.2 hσ.le⟩
  let f : A.toExtMetric.Space → A'.toExtMetric.Space :=
    fun x => A'.toExtMetric.pt (e.symm (A.toExtMetric.val x))
  have hf : ∀ x y, edist (f x) (f y) = ENNReal.ofReal σ⁻¹ * edist x y := by
    intro x y
    have h := hA (e.symm (A.toExtMetric.val x)) (e.symm (A.toExtMetric.val y))
    simp only [Equiv.apply_symm_apply] at h
    change A' (e.symm (A.toExtMetric.val x), e.symm (A.toExtMetric.val y)) =
      ENNReal.ofReal σ⁻¹ * A (A.toExtMetric.val x, A.toExtMetric.val y)
    rw [h, ← mul_assoc, hσinv, one_mul]
  have hcomp : (A'.toExtMetric.pt ∘ fun t => (P' t : Space p.d)) =
      f ∘ ((A.toExtMetric.pt ∘ fun t => (P t : Space p.d)) ∘ fun t => σ * t) := by
    funext t; rfl
  have hlen (x y : ℝ) (hxy : x ≤ y) :
      curveLength (A'.toExtMetric.pt ∘ fun t => (P' t : Space p.d)) x y =
        ENNReal.ofReal σ⁻¹ *
          curveLength (A.toExtMetric.pt ∘ fun t => (P t : Space p.d)) (σ * x) (σ * y) := by
    rw [hcomp, curveLength_comp_of_edist_eq hf,
      curveLength_comp_of_continuousOn_monotoneOn _ hxy (by fun_prop)
        (fun x _ y _ hxy => mul_le_mul_of_nonneg_left hxy hσ.le)]
  have hlenA (x y : ℝ) (hxy : x ≤ y) :
      A'.toExtMetric.len (fun t => (P' t : Space p.d)) (x / σ) (y / σ) =
        ENNReal.ofReal σ⁻¹ * A.toExtMetric.len (fun t => (P t : Space p.d)) x y := by
    change curveLength _ _ _ = _
    rw [hlen _ _ (div_le_div_of_nonneg_right hxy hσ.le), hσdiv, hσdiv]; rfl
  have hunit' : HasUnitSpeedOn (A'.toExtMetric.pt ∘ fun t => (P' t : Space p.d))
      (Icc (a / σ) (b / σ)) := by
    apply hasUnitSpeedOn_Icc_iff'.mpr
    intro x y hx hxy hy
    rw [hlen x y hxy, hasUnitSpeedOn_Icc_iff'.mp hunit (σ * x) (σ * y)
      (hmapsI x ⟨hx, hxy.trans hy⟩).1 (mul_le_mul_of_nonneg_left hxy hσ.le)
      (hmapsI y ⟨hx.trans hxy, hy⟩).2, ← ENNReal.ofReal_mul (inv_nonneg.mpr hσ.le)]
    congr 1
    field_simp
  have hcontA : ContinuousOn (A'.toExtMetric.pt ∘ fun t => (P' t : Space p.d))
      (Icc (a / σ) (b / σ)) := by
    rw [hcomp]
    have hfL : LipschitzWith (Real.toNNReal σ⁻¹) f := fun x y => by
      rw [hf, ENNReal.ofReal]
    exact hfL.continuous.comp_continuousOn
      (hgeo.1.2.comp (by fun_prop) (fun t ht => hmapsI t ht))
  have hab' : a / σ ≤ b / σ := div_le_div_of_nonneg_right hab hσ.le
  have hintA (x y : ℝ) : A.toExtMetric.internal (e '' K') (P x, P y) =
      ENNReal.ofReal σ * A'.toExtMetric.internal K' (P' (x / σ), P' (y / σ)) := by
    change internalEDist _ (A.toExtMetric.pt (P x : Space p.d))
      (A.toExtMetric.pt (P y : Space p.d)) = ENNReal.ofReal σ * internalEDist _ _ _
    rw [← hPd x, ← hPd y]
    exact hint A A' hA _ _
  have hintB (x y : ℝ) : B.toExtMetric.internal (e '' K') (P x, P y) =
      ENNReal.ofReal σ * B'.toExtMetric.internal K' (P' (x / σ), P' (y / σ)) := by
    change internalEDist _ (B.toExtMetric.pt (P x : Space p.d))
      (B.toExtMetric.pt (P y : Space p.d)) = ENNReal.ofReal σ * internalEDist _ _ _
    rw [← hPd x, ← hPd y]
    exact hint B B' hB _ _
  have hgeo' : ConstrainedGeodesic A'.toExtMetric K' P' (a / σ) (b / σ) := by
    refine ⟨⟨hab', hcontA⟩, ?_⟩
    rw [hlenA a b hab, hgeo.2, hintA a b, ← mul_assoc, hσinv, one_mul]
  have hcrP' (x : ℝ) : cubicalRadius ((P' x : Space p.d) - 0) =
      r.1⁻¹ * cubicalRadius ((P (σ * x) : Space p.d) - 0) := by
    change cubicalRadius (r.1⁻¹ • ((P (σ * x) : Space p.d) - 0) - 0) = _
    simp only [sub_zero]
    rw [s21_cubicalRadius_smul (inv_pos.mpr r.2)]
  have hri : 0 ≤ r.1⁻¹ := inv_nonneg.mpr r.2.le
  refine ⟨a / σ, b / σ, P', u / σ, v / σ, hab', hgeo', hunit', ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · have hsymm : Continuous (e.symm : Space p.d → Space p.d) := by
      rw [he]; change Continuous fun y : Space p.d => r.1⁻¹ • (y - 0); fun_prop
    exact hsymm.comp_continuousOn (hcont.comp (by fun_prop) (fun t ht => hmapsI t ht))
  · rw [← sub_div, mul_div_assoc']
    exact div_le_div_of_nonneg_right hlenb hσ.le
  · rw [hcrP', hσdiv, hPa]; ring
  · rw [hcrP', hσdiv, hPb]; ring
  · exact div_le_div_of_nonneg_right hau hσ.le
  · exact div_lt_div_of_pos_right huv hσ
  · exact div_le_div_of_nonneg_right hvb hσ.le
  · rw [hcrP', hσdiv, hPu]; ring
  · rw [hcrP', hσdiv, hPv]; ring
  · intro t ht
    have hσt' : σ * t ∈ Icc u v :=
      ⟨by rw [← hσdiv u]; exact mul_le_mul_of_nonneg_left ht.1 hσ.le,
       by rw [← hσdiv v]; exact mul_le_mul_of_nonneg_left ht.2 hσ.le⟩
    obtain ⟨h1, h2⟩ := hband (σ * t) hσt'
    rw [hcrP']
    constructor
    · rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left h1 hri
    · calc r.1⁻¹ * cubicalRadius ((P (σ * t) : Space p.d) - 0) ≤ r.1⁻¹ * (2 * ρ) :=
            mul_le_mul_of_nonneg_left h2 hri
        _ = 2 * (ρ / r.1) := by ring
  · rw [hlenA u v huv.le]
    have hkey : ENNReal.ofReal c * A.toExtMetric.len (fun t => (P t : Space p.d)) u v =
        ENNReal.ofReal σ * (ENNReal.ofReal c *
          (ENNReal.ofReal σ⁻¹ * A.toExtMetric.len (fun t => (P t : Space p.d)) u v)) := by
      rw [mul_left_comm, ← mul_assoc (ENNReal.ofReal σ),
        mul_comm (ENNReal.ofReal σ) (ENNReal.ofReal σ⁻¹), hσinv, one_mul]
    rw [hintB u v, hkey] at hratio
    exact (ENNReal.mul_lt_mul_iff_right hσ0 hσt).mp hratio

/-- **Monotonicity of the capped-witness probability under a dilation.** -/
theorem s21_cappedWitness_scale_le (p : Parameters) (D E : Rule p) (hD : Strong p D)
    (hE : Strong p E) (lam : Scale) {ρ c AH : ℝ}
    (hsph : ∀ᵐ h ∂normLGFLaw p.d,
      (∃ a, Tendsto (sphereAvgSeq (affineComp lam.1 0 h) (ρ / lam.1) 0) atTop (𝓝 a)) ∧
        sphereAvg (affineComp lam.1 0 h) (ρ / lam.1) 0 = sphereAvg h ρ 0) :
    normLGFLaw p.d {h | CappedWitness (D h).toExtMetric (E h).toExtMetric 0 ρ c
        (s21Unit p ρ 0 h) AH} ≤
      normLGFLaw p.d {h | CappedWitness (D h).toExtMetric (E h).toExtMetric 0 (ρ / lam.1) c
        (s21Unit p (ρ / lam.1) 0 h) AH} := by
  have hd1 : 1 ≤ p.d := le_trans (by norm_num) p.dimension
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, hplus⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  set μ := normLGFLaw p.d
  set g : Distribution p.d → Distribution p.d := fun h =>
    addConst (affineComp lam.1 0 h) (-sphereAvg h lam.1 0) with hgdef
  have hsimD := S13.ae_strong_similarity p D hD.2.1 (Q p) μ id hnorm lam 0
    (hD.2.2 μ id hplus lam 0)
  have hsimE := S13.ae_strong_similarity p E hE.2.1 (Q p) μ id hnorm lam 0
    (hE.2.2 μ id hplus lam 0)
  have hg : Measurable g := (hnorm.1.measurable.affineComp lam.1 0).addConst
    ((measurable_sphereAvg_left lam.1 0).comp hnorm.1.measurable).neg
  have hmap : μ.map g = μ := by
    have := hnorm.map_affineComp_sub_sphereAvg hd2 lam.2 0
    simpa [Measure.map_id] using this
  set W₀ := {h : Distribution p.d | CappedWitness (D h).toExtMetric (E h).toExtMetric 0 ρ c
    (s21Unit p ρ 0 h) AH}
  set W₁ := {h : Distribution p.d | CappedWitness (D h).toExtMetric (E h).toExtMetric 0
    (ρ / lam.1) c (s21Unit p (ρ / lam.1) 0 h) AH}
  have hsub : ∀ᵐ h ∂μ, h ∈ W₀ → g h ∈ W₁ := by
    filter_upwards [hsimD, hsimE, hsph] with h hDh hEh hsh hW
    obtain ⟨⟨a, ha⟩, hsa⟩ := hsh
    set σ := lam.1 ^ (p.ξ.1 * Q p) * Real.exp (p.ξ.1 * sphereAvg h lam.1 0) with hσdef
    have hσ : 0 < σ := mul_pos (Real.rpow_pos_of_pos lam.2 _) (Real.exp_pos _)
    have hDh' : ∀ x y, D h (s21Dilation lam 0 x, s21Dilation lam 0 y) =
        ENNReal.ofReal σ * D (g h) (x, y) := fun x y => hDh x y
    have hEh' : ∀ x y, E h (s21Dilation lam 0 x, s21Dilation lam 0 y) =
        ENNReal.ofReal σ * E (g h) (x, y) := fun x y => hEh x y
    have hres := s21_cappedWitness_similarity p (D h) (D (g h)) (E h) (E (g h)) lam hσ
      hDh' hEh' hW
    have hunit : s21Unit p ρ 0 h / σ = s21Unit p (ρ / lam.1) 0 (g h) := by
      have h1 : sphereAvg (g h) (ρ / lam.1) 0 = sphereAvg h ρ 0 - sphereAvg h lam.1 0 := by
        rw [hgdef]
        simp only
        rw [sphereAvg_addConst_of_tendsto hd1 ha, hsa, sub_eq_add_neg]
      have hl : lam.1 ^ (p.ξ.1 * Q p) ≠ 0 := (Real.rpow_pos_of_pos lam.2 _).ne'
      simp only [s21Unit, h1, hσdef]
      rw [abs_div, abs_of_pos lam.2, Real.div_rpow (abs_nonneg ρ) lam.2.le, mul_sub,
        Real.exp_sub]
      field_simp
    rw [hunit] at hres
    exact hres
  have hle : μ W₀ ≤ μ (g ⁻¹' W₁) := by
    apply measure_mono_ae
    filter_upwards [hsub] with h hh hW
    exact hh hW
  exact hle.trans (s21_measure_le_of_preimage μ hg hmap W₁)

theorem s21_sph_two_pow (p : Parameters) (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᵐ h ∂normLGFLaw p.d,
      (∃ a, Tendsto (sphereAvgSeq (affineComp ((2 : ℝ) ^ k) 0 h) (ρ / (2 : ℝ) ^ k) 0)
        atTop (𝓝 a)) ∧
        sphereAvg (affineComp ((2 : ℝ) ^ k) 0 h) (ρ / (2 : ℝ) ^ k) 0 = sphereAvg h ρ 0 := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  filter_upwards [hnorm.1.ae_exists_tendsto_sphereAvgSeq hd2 hρ 0] with h hh
  obtain ⟨a, ha⟩ := hh
  have hr : (2 : ℝ) ^ k * (ρ / (2 : ℝ) ^ k) = ρ := by field_simp
  refine ⟨⟨a, ?_⟩, ?_⟩
  · apply (tendsto_add_atTop_iff_nat k).mp
    have : (fun n => sphereAvgSeq (affineComp ((2 : ℝ) ^ k) 0 h) (ρ / (2 : ℝ) ^ k) 0 (n + k)) =
        sphereAvgSeq h ρ 0 := by
      funext n; rw [sphereAvgSeq_affineComp_two_pow, hr, smul_zero, add_zero]
    rw [this]; exact ha
  · rw [sphereAvg_affineComp_two_pow, hr, smul_zero, add_zero]

theorem s21_sph_two_pow_inv (p : Parameters) (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᵐ h ∂normLGFLaw p.d,
      (∃ a, Tendsto (sphereAvgSeq (affineComp ((2 : ℝ) ^ k)⁻¹ 0 h) (ρ / ((2 : ℝ) ^ k)⁻¹) 0)
        atTop (𝓝 a)) ∧
        sphereAvg (affineComp ((2 : ℝ) ^ k)⁻¹ 0 h) (ρ / ((2 : ℝ) ^ k)⁻¹) 0 =
          sphereAvg h ρ 0 := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  filter_upwards [hnorm.1.ae_exists_tendsto_sphereAvgSeq hd2 hρ 0] with h hh
  obtain ⟨a, ha⟩ := hh
  have hr : ((2 : ℝ) ^ k)⁻¹ * (ρ / ((2 : ℝ) ^ k)⁻¹) = ρ := by field_simp
  refine ⟨⟨a, ?_⟩, ?_⟩
  · have : sphereAvgSeq (affineComp ((2 : ℝ) ^ k)⁻¹ 0 h) (ρ / ((2 : ℝ) ^ k)⁻¹) 0 =
        fun n => sphereAvgSeq h ρ 0 (n + k) := by
      funext n; rw [sphereAvgSeq_affineComp_two_pow_inv, hr, smul_zero, add_zero]
    rw [this]; exact (tendsto_add_atTop_iff_nat k).mpr ha
  · rw [sphereAvg_affineComp_two_pow_inv, hr, smul_zero, add_zero]

/-- The capped-witness event with the actual unit at radius `ρ`. -/
def s21CappedEvent (p : Parameters) (D E : Rule p) (ρ c AH : ℝ) : Set (Distribution p.d) :=
  {h | CappedWitness (D h).toExtMetric (E h).toExtMetric 0 ρ c (s21Unit p ρ 0 h) AH}

theorem s21_cappedEvent_le_two_pow (p : Parameters) (D E : Rule p) (hD : Strong p D)
    (hE : Strong p E) (k : ℕ) {ρ c AH : ℝ} (hρ : 0 < ρ) :
    normLGFLaw p.d (s21CappedEvent p D E ρ c AH) ≤
      normLGFLaw p.d (s21CappedEvent p D E (ρ / (2 : ℝ) ^ k) c AH) :=
  s21_cappedWitness_scale_le p D E hD hE ⟨(2 : ℝ) ^ k, by positivity⟩ (s21_sph_two_pow p k hρ)

theorem s21_cappedEvent_le_two_pow_inv (p : Parameters) (D E : Rule p) (hD : Strong p D)
    (hE : Strong p E) (k : ℕ) {ρ c AH : ℝ} (hρ : 0 < ρ) :
    normLGFLaw p.d (s21CappedEvent p D E ρ c AH) ≤
      normLGFLaw p.d (s21CappedEvent p D E (ρ / ((2 : ℝ) ^ k)⁻¹) c AH) :=
  s21_cappedWitness_scale_le p D E hD hE ⟨((2 : ℝ) ^ k)⁻¹, by positivity⟩
    (s21_sph_two_pow_inv p k hρ)

/-- **Scale invariance at the dyadic radii `64^j`.** -/
theorem s21_cappedWitness_scale_eq_64 (p : Parameters) (D E : Rule p) (hD : Strong p D)
    (hE : Strong p E) (c AH : ℝ) (j : ℤ) :
    normLGFLaw p.d (s21CappedEvent p D E 1 c AH) =
      normLGFLaw p.d (s21CappedEvent p D E ((64 : ℝ) ^ j) c AH) := by
  have h64 : ∀ n : ℕ, (64 : ℝ) ^ n = (2 : ℝ) ^ (6 * n) := fun n => by
    rw [pow_mul]; norm_num
  rcases Int.eq_nat_or_neg j with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, h64]
    have hm : (0 : ℝ) < (2 : ℝ) ^ (6 * n) := by positivity
    apply le_antisymm
    · have := s21_cappedEvent_le_two_pow_inv p D E hD hE (6 * n) (c := c) (AH := AH) one_pos
      rwa [one_div, inv_inv] at this
    · have := s21_cappedEvent_le_two_pow p D E hD hE (6 * n) (c := c) (AH := AH) hm
      rwa [div_self hm.ne'] at this
  · rw [zpow_neg, zpow_natCast, h64]
    have hm : (0 : ℝ) < ((2 : ℝ) ^ (6 * n))⁻¹ := by positivity
    apply le_antisymm
    · have := s21_cappedEvent_le_two_pow p D E hD hE (6 * n) (c := c) (AH := AH) one_pos
      rwa [one_div] at this
    · have := s21_cappedEvent_le_two_pow_inv p D E hD hE (6 * n) (c := c) (AH := AH) hm
      rwa [div_self hm.ne'] at this

/-- SV-21.5's conclusion at radius `1`, using scale invariance only at the
dyadic radii `64^j` (the proof of `s21_uniform_capped_witness_probability`). -/
theorem s21_uniform_capped_witness_probability_unit {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A B : Ω → ExtMetric (Space d)) (s : ℝ → Ω → ℝ)
    {C aH AH pStar : ℝ}
    (hdens : S21UniformCappedDensity P A B s C aH AH pStar)
    (hbuf : ∀ c : ℝ, C / 2 ≤ c → c < C → ∃ p aBuf ABuf ρBuf ρEnd R : ℝ,
      0 < p ∧ 0 < aBuf ∧ 0 < ABuf ∧ 0 < ρBuf ∧ 0 < ρEnd ∧ 0 < R ∧
      ENNReal.ofReal p ≤ S18BufferedProbability P A B s
        (C - (C - c) * aH / AH / 128) aBuf ABuf ρBuf ρEnd R)
    (hscale : ∀ (c : ℝ) (j : ℤ),
      P {ω | CappedWitness (A ω) (B ω) 0 1 c (s 1 ω) AH} =
        P {ω | CappedWitness (A ω) (B ω) 0 ((64 : ℝ) ^ j) c (s ((64 : ℝ) ^ j) ω) AH}) :
    ∀ c : ℝ, C / 2 ≤ c → c < C →
      ENNReal.ofReal pStar ≤ P {ω | CappedWitness (A ω) (B ω) 0 1 c (s 1 ω) AH} := by
  intro c hc1 hc2
  obtain ⟨p, aBuf, ABuf, ρBuf, ρEnd, R, hp, haBuf, hABuf, hρBuf, hρEnd, hR, hbufR⟩ :=
    hbuf c hc1 hc2
  obtain ⟨ε₀, hε₀, hd⟩ := hdens c hc1 hc2 p aBuf ABuf ρBuf ρEnd hp haBuf hABuf hρBuf hρEnd
  set ε := min (ε₀ / 2) ((64 : ℝ) ^ (-(0 + 1 : ℝ)) / 2) with hεdef
  have hεpos : 0 < ε := lt_min (by linarith) (by positivity)
  have hεε₀ : ε < ε₀ := (min_le_left _ _).trans_lt (by linarith)
  have hε64 : ε < (64 : ℝ) ^ (-(0 + 1 : ℝ)) :=
    (min_le_right _ _).trans_lt (by
      have : (0 : ℝ) < (64 : ℝ) ^ (-(0 + 1 : ℝ)) := by positivity
      linarith)
  have hε1 : ε < 1 / 64 := by
    have : (64 : ℝ) ^ (-(0 + 1 : ℝ)) = 1 / 64 := by
      rw [show (-(0 + 1 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]; norm_num
    rw [this] at hε64; exact hε64
  have hDens := hd R hR hbufR ε ⟨hεpos, hεε₀⟩
  have hpos : 0 < ({j ∈ HigherDimLQGMetric.scaleWin ε R |
      j ∈ S18CappedGoodLevels P A B s AH pStar c} : Set ℤ).ncard := by
    unfold S18ScaleDensity at hDens
    have hWlong := scaleWin_long (R := R) (N := 0) hεpos hε1 hR hε64
    have h : (0 : ℝ) < (({j ∈ HigherDimLQGMetric.scaleWin ε R |
        j ∈ S18CappedGoodLevels P A B s AH pStar c} : Set ℤ).ncard : ℝ) := by
      linarith
    exact_mod_cast h
  obtain ⟨j, -, hjG⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
  rw [hscale c j]
  exact hjG

/-- **Lemma 13.44 (SV-21.5) for strong assignments under the canonical law**,
at radius `1` with the actual unit `s_1(0)`: the buffered-witness bridge
(`s21_hbuf_of_discrepancy`, from SV-21.4) and the scale bridge
(`s21_cappedWitness_scale_eq_64`) are proved; the inputs are SV-18's local
label concentration and SV-21.3's good-time envelope. -/
theorem s21_uniform_capped_witness_actual (p : Parameters) (D E : Rule p) (hD : Strong p D)
    (hE : Strong p E) {C aH AH pStar : ℝ} (hC : 0 < C) (haH : 0 < aH) (hAH2 : 2 * aH ≤ AH)
    (hcomp : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (E g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (D g).toExtMetric (x, y))
    (hopt : ∀ c : ℝ, 0 < c → c < C → 0 < normLGFLaw p.d
      {g | ∃ x y, ENNReal.ofReal c * (D g).toExtMetric (x, y) < (E g).toExtMetric (x, y)})
    (hlabel : E24DenseLabelConcentrationInput (normLGFLaw p.d) (fun g => (D g).toExtMetric)
      (fun g => (E g).toExtMetric) (s21Unit p) C aH AH pStar)
    (hspanI : S21GoodTimeSpanEnvelope (normLGFLaw p.d) (fun g => (D g).toExtMetric)
      (fun g => (E g).toExtMetric) (s21Unit p) C AH) :
    ∀ c : ℝ, C / 2 ≤ c → c < C →
      ENNReal.ofReal pStar ≤ normLGFLaw p.d (s21CappedEvent p D E 1 c AH) := by
  have hdens := s21_uniform_capped_density_dense (normLGFLaw p.d) (fun g => (D g).toExtMetric)
    (fun g => (E g).toExtMetric) (s21Unit p) hC haH hAH2 (s21Unit_nonneg p) hcomp hlabel hspanI
  have hAH : aH ≤ AH := by linarith
  exact s21_uniform_capped_witness_probability_unit (normLGFLaw p.d)
    (fun g => (D g).toExtMetric) (fun g => (E g).toExtMetric) (fun R g => s21Unit p R 0 g)
    hdens (s21_hbuf_of_discrepancy p D E hD hE haH hAH hopt)
    (fun c j => s21_cappedWitness_scale_eq_64 p D E hD hE c AH j)

/-- The sphere-average identity for an arbitrary dilation ratio (ruling M17,
`IsWholeSpaceLGF.ae_sphereAvg_affineComp`). -/
theorem s21_sph_general (p : Parameters) (lam : Scale) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᵐ h ∂normLGFLaw p.d,
      (∃ a, Tendsto (sphereAvgSeq (affineComp lam.1 0 h) (ρ / lam.1) 0) atTop (𝓝 a)) ∧
        sphereAvg (affineComp lam.1 0 h) (ρ / lam.1) 0 = sphereAvg h ρ 0 := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  have hr : 0 < ρ / lam.1 := div_pos hρ lam.2
  filter_upwards [(hnorm.1.affineComp lam.2 0).ae_exists_tendsto_sphereAvgSeq hd2 hr 0,
    hnorm.1.ae_sphereAvg_affineComp hd2 lam.2 0 hr 0] with h hlim heq
  refine ⟨hlim, ?_⟩
  have heq' : sphereAvg (affineComp lam.1 0 h) (ρ / lam.1) 0 =
      sphereAvg h (lam.1 * (ρ / lam.1)) (lam.1 • (0 : Space p.d) + 0) := heq
  rw [heq', mul_div_cancel₀ ρ lam.2.ne', smul_zero, add_zero]

/-- **Scale invariance at every radius**: the capped-witness probability with the
actual unit does not depend on the radius. -/
theorem s21_cappedWitness_scale_eq (p : Parameters) (D E : Rule p) (hD : Strong p D)
    (hE : Strong p E) (c AH : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    normLGFLaw p.d (s21CappedEvent p D E 1 c AH) =
      normLGFLaw p.d (s21CappedEvent p D E ρ c AH) := by
  apply le_antisymm
  · have := s21_cappedWitness_scale_le p D E hD hE ⟨ρ⁻¹, inv_pos.mpr hρ⟩ (c := c) (AH := AH)
      (s21_sph_general p ⟨ρ⁻¹, inv_pos.mpr hρ⟩ one_pos)
    change normLGFLaw p.d (s21CappedEvent p D E 1 c AH) ≤
      normLGFLaw p.d (s21CappedEvent p D E (1 / ρ⁻¹) c AH) at this
    rwa [one_div, inv_inv] at this
  · have := s21_cappedWitness_scale_le p D E hD hE ⟨ρ, hρ⟩ (c := c) (AH := AH)
      (s21_sph_general p ⟨ρ, hρ⟩ hρ)
    change normLGFLaw p.d (s21CappedEvent p D E ρ c AH) ≤
      normLGFLaw p.d (s21CappedEvent p D E (ρ / ρ) c AH) at this
    rwa [div_self hρ.ne'] at this

/-- **Lemma 13.44 (SV-21.5) at every radius**, for the actual assignments and
unit, as stated in the paper. -/
theorem s21_uniform_capped_witness_actual_all (p : Parameters) (D E : Rule p)
    (hD : Strong p D) (hE : Strong p E) {C aH AH pStar : ℝ} (hC : 0 < C) (haH : 0 < aH)
    (hAH2 : 2 * aH ≤ AH)
    (hcomp : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (E g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (D g).toExtMetric (x, y))
    (hopt : ∀ c : ℝ, 0 < c → c < C → 0 < normLGFLaw p.d
      {g | ∃ x y, ENNReal.ofReal c * (D g).toExtMetric (x, y) < (E g).toExtMetric (x, y)})
    (hlabel : E24DenseLabelConcentrationInput (normLGFLaw p.d) (fun g => (D g).toExtMetric)
      (fun g => (E g).toExtMetric) (s21Unit p) C aH AH pStar)
    (hspanI : S21GoodTimeSpanEnvelope (normLGFLaw p.d) (fun g => (D g).toExtMetric)
      (fun g => (E g).toExtMetric) (s21Unit p) C AH) :
    ∀ c : ℝ, C / 2 ≤ c → c < C → ∀ r : ℝ, 0 < r →
      ENNReal.ofReal pStar ≤ normLGFLaw p.d (s21CappedEvent p D E r c AH) := by
  intro c hc1 hc2 r hr
  rw [← s21_cappedWitness_scale_eq p D E hD hE c AH hr]
  exact s21_uniform_capped_witness_actual p D E hD hE hC haH hAH2 hcomp hopt hlabel hspanI
    c hc1 hc2

end PositiveQMetric

#print axioms PositiveQMetric.s21_capped_dilate
#print axioms PositiveQMetric.s21_cappedWitness_similarity
#print axioms PositiveQMetric.s21_cappedWitness_scale_le
#print axioms PositiveQMetric.s21_sph_two_pow
#print axioms PositiveQMetric.s21_sph_two_pow_inv
#print axioms PositiveQMetric.s21_cappedWitness_scale_eq_64
#print axioms PositiveQMetric.s21_uniform_capped_witness_probability_unit
#print axioms PositiveQMetric.s21_uniform_capped_witness_actual
#print axioms PositiveQMetric.s21_sph_general
#print axioms PositiveQMetric.s21_cappedWitness_scale_eq
#print axioms PositiveQMetric.s21_uniform_capped_witness_actual_all
