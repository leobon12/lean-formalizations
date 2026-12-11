import PositiveQMetric.S21.TemplateTransport
import PositiveQMetric.S21.UniformWitness
import HigherDimLQGMetric.Sphere.Conv

/-!
# SV-21.5's centring bridge: buffered witnesses under similarities

Lemma 13.44's proof starts from the buffered witness of SV-21.4 and uses it in
the centred template `cappedConstraint 0 R` of SV-18.5 (`S18BufferedProbability`).
SV-21.4 (`s21_exists_buffered_witness`) produces it in the annulus about the far
centre `N e₁`. This file moves it to the centre `0`:

* `s21_bufferedWitness_similarity`: deterministic. If `A(z + r x, z + r y) = σ A'(x,y)`
  and the same for `B`, a buffered witness of `(A,B)` in `e '' K'` (unit `s`,
  margins `ρ_B, ρ_E`) gives one of `(A',B')` in `K'` with unit `s/σ` and margins
  `ρ_B/r, ρ_E/r` (time rescaled by `σ`, actual lengths and constrained internal
  distances divided by `σ`, Euclidean distances by `r`).
* `s21_measure_le_of_preimage`: outer-measure inequality `μ(g⁻¹ S) ≤ μ S` for a
  law-preserving measurable `g` and an arbitrary set `S` (no measurability of
  the witness event is needed).
* `s21_bufferedWitness_recentre`: for strong assignments under the canonical law,
  positive probability of a buffered witness about `z₀` with the actual unit
  `s_R(z₀)` gives positive probability of one about `0` with unit `s_R(0)`
  (translation covariance, `S13.ae_strong_similarity` at `r = 1`, and
  `(h(·+z₀) - h_1(z₀))_R(0) = h_R(z₀) - h_1(z₀)`).
* `s21_hbuf_of_optimal`: the hypothesis `hbuf` of
  `s21_uniform_capped_witness_probability`, derived from SV-21.4.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open Assembly HigherDimLQGMetric

theorem s21_dilation_dist {d : ℕ} (r : Scale) (z x y : Space d) :
    dist (s21Dilation r z x) (s21Dilation r z y) = r.1 * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, s21_dilation_sub, norm_smul, Real.norm_eq_abs, abs_of_pos r.2]

/-- **Buffered witnesses under similarities** (deterministic). -/
theorem s21_bufferedWitness_similarity (p : Parameters) (A A' B B' : MetricValue p)
    (r : Scale) (z : Space p.d) {σ : ℝ} (hσ : 0 < σ)
    (hA : ∀ x y, A (s21Dilation r z x, s21Dilation r z y) = ENNReal.ofReal σ * A' (x, y))
    (hB : ∀ x y, B (s21Dilation r z x, s21Dilation r z y) = ENNReal.ofReal σ * B' (x, y))
    (K' : Set (Space p.d)) {c s aBuf ABuf ρB ρE : ℝ}
    (hW : BufferedWitness A.toExtMetric B.toExtMetric (s21Dilation r z '' K') c s aBuf ABuf ρB ρE) :
    BufferedWitness A'.toExtMetric B'.toExtMetric K' c (s / σ) aBuf ABuf (ρB / r.1) (ρE / r.1) := by
  set e := s21Dilation r z with he
  have hσ0 : ENNReal.ofReal σ ≠ 0 := (ENNReal.ofReal_pos.mpr hσ).ne'
  have hσt : ENNReal.ofReal σ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hσinv : ENNReal.ofReal σ⁻¹ * ENNReal.ofReal σ = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hσ.le), inv_mul_cancel₀ hσ.ne', ENNReal.ofReal_one]
  have hint (F F' : MetricValue p)
      (hF : ∀ x y, F (e x, e y) = ENNReal.ofReal σ * F' (x, y)) (x y : Space p.d) :
      internalEDist (F.toExtMetric.pt '' (e '' K')) (F.toExtMetric.pt (e x)) (F.toExtMetric.pt (e y)) =
        ENNReal.ofReal σ * internalEDist (F'.toExtMetric.pt '' K') (F'.toExtMetric.pt x)
          (F'.toExtMetric.pt y) :=
    S14.internal_image_of_dist_eq F' F e hσ0 hσt hF K' x y
  obtain ⟨hρB, hρE, L, P, hpos, hlo, hhi, hgeo, hunit, hcont, hratio, hclear, hend⟩ := hW
  have hL : 0 < L := hpos.trans_le hlo
  -- the transformed path
  have hmem (t : ℝ) : e.symm (P (σ * t) : Space p.d) ∈ K' := by
    obtain ⟨k, hk, hke⟩ := (P (σ * t)).2
    rw [← hke, e.symm_apply_apply]; exact hk
  let P' : ℝ → K' := fun t => ⟨e.symm (P (σ * t) : Space p.d), hmem t⟩
  have hP' (t : ℝ) : e (P' t : Space p.d) = (P (σ * t) : Space p.d) := e.apply_symm_apply _
  set L' := L / σ with hL'
  have hσL' : σ * L' = L := by rw [hL']; field_simp
  have hmapsI : ∀ t ∈ Icc (0 : ℝ) L', σ * t ∈ Icc (0 : ℝ) L := fun t ht =>
    ⟨mul_nonneg hσ.le ht.1, hσL' ▸ mul_le_mul_of_nonneg_left ht.2 hσ.le⟩
  -- the metric map `A.Space → A'.Space`
  let f : A.toExtMetric.Space → A'.toExtMetric.Space := fun a => A'.toExtMetric.pt (e.symm (A.toExtMetric.val a))
  have hf : ∀ a b, edist (f a) (f b) = ENNReal.ofReal σ⁻¹ * edist a b := by
    intro a b
    have h := hA (e.symm (A.toExtMetric.val a)) (e.symm (A.toExtMetric.val b))
    simp only [Equiv.apply_symm_apply] at h
    change A' (e.symm (A.toExtMetric.val a), e.symm (A.toExtMetric.val b)) =
      ENNReal.ofReal σ⁻¹ * A (A.toExtMetric.val a, A.toExtMetric.val b)
    rw [h, ← mul_assoc, hσinv, one_mul]
  have hcomp : (A'.toExtMetric.pt ∘ fun t => (P' t : Space p.d)) =
      f ∘ ((A.toExtMetric.pt ∘ fun t => (P t : Space p.d)) ∘ fun t => σ * t) := by
    funext t; rfl
  have hlen (u v : ℝ) (huv : u ≤ v) :
      curveLength (A'.toExtMetric.pt ∘ fun t => (P' t : Space p.d)) u v =
        ENNReal.ofReal σ⁻¹ * curveLength (A.toExtMetric.pt ∘ fun t => (P t : Space p.d)) (σ * u) (σ * v) := by
    rw [hcomp, curveLength_comp_of_edist_eq hf,
      curveLength_comp_of_continuousOn_monotoneOn _ huv (by fun_prop)
        (fun x _ y _ hxy => mul_le_mul_of_nonneg_left hxy hσ.le)]
  have hunit' : HasUnitSpeedOn (A'.toExtMetric.pt ∘ fun t => (P' t : Space p.d)) (Icc 0 L') := by
    apply hasUnitSpeedOn_Icc_iff'.mpr
    intro u v hu huv hv
    rw [hlen u v huv, curveLength_of_hasUnitSpeedOn hunit (hmapsI u ⟨hu, huv.trans hv⟩)
      (hmapsI v ⟨hu.trans huv, hv⟩), ← ENNReal.ofReal_mul (inv_nonneg.mpr hσ.le)]
    congr 1
    field_simp
  have hcontA : ContinuousOn (A'.toExtMetric.pt ∘ fun t => (P' t : Space p.d)) (Icc 0 L') := by
    rw [hcomp]
    have hfL : LipschitzWith (Real.toNNReal σ⁻¹) f := fun a b => by
      rw [hf, ENNReal.ofReal]
    exact hfL.continuous.comp_continuousOn
      (hgeo.1.2.comp (by fun_prop) (fun t ht => hmapsI t ht))
  have hcurve : A'.toExtMetric.IsCurve (fun t => (P' t : Space p.d)) 0 L' :=
    ⟨div_nonneg hL.le hσ.le, hcontA⟩
  have hP'0 : e (P' 0 : Space p.d) = (P 0 : Space p.d) := by rw [hP', mul_zero]
  have hP'L : e (P' L' : Space p.d) = (P L : Space p.d) := by rw [hP', hσL']
  have hlenA' : A'.toExtMetric.len (fun t => (P' t : Space p.d)) 0 L' =
      ENNReal.ofReal σ⁻¹ * A.toExtMetric.len (fun t => (P t : Space p.d)) 0 L := by
    change curveLength _ 0 L' = _
    rw [hlen 0 L' (div_nonneg hL.le hσ.le), mul_zero, hσL']; rfl
  -- constrained distances
  have hAint : A.toExtMetric.internal (e '' K') (P 0, P L) =
      ENNReal.ofReal σ * A'.toExtMetric.internal K' (P' 0, P' L') := by
    change internalEDist _ (A.toExtMetric.pt (P 0 : Space p.d)) (A.toExtMetric.pt (P L : Space p.d)) =
      ENNReal.ofReal σ * internalEDist _ _ _
    rw [← hP'0, ← hP'L]
    exact hint A A' hA _ _
  have hBint : B.toExtMetric.internal (e '' K') (P 0, P L) =
      ENNReal.ofReal σ * B'.toExtMetric.internal K' (P' 0, P' L') := by
    change internalEDist _ (B.toExtMetric.pt (P 0 : Space p.d)) (B.toExtMetric.pt (P L : Space p.d)) =
      ENNReal.ofReal σ * internalEDist _ _ _
    rw [← hP'0, ← hP'L]
    exact hint B B' hB _ _
  have hgeo' : ConstrainedGeodesic A'.toExtMetric K' P' 0 L' := by
    refine ⟨hcurve, ?_⟩
    rw [hlenA', hgeo.2, hAint, ← mul_assoc, hσinv, one_mul]
  refine ⟨div_pos hρB r.2, div_pos hρE r.2, L', P', ?_, ?_, ?_, hgeo', hunit', ?_, ?_, ?_, ?_⟩
  · rw [mul_div_assoc']; exact div_pos hpos hσ
  · rw [hL', mul_div_assoc']; exact div_le_div_of_nonneg_right hlo hσ.le
  · rw [hL', mul_div_assoc']; exact div_le_div_of_nonneg_right hhi hσ.le
  · have hsymm : Continuous (e.symm : Space p.d → Space p.d) := by
      rw [he]; change Continuous fun y : Space p.d => r.1⁻¹ • (y - z); fun_prop
    exact hsymm.comp_continuousOn (hcont.comp (by fun_prop) (fun t ht => hmapsI t ht))
  · have h1 : ENNReal.ofReal c * ENNReal.ofReal L =
        ENNReal.ofReal σ * (ENNReal.ofReal c * ENNReal.ofReal L') := by
      rw [← mul_assoc, mul_comm (ENNReal.ofReal σ), mul_assoc, ← ENNReal.ofReal_mul hσ.le, hσL']
    rw [hBint, h1] at hratio
    exact (ENNReal.mul_lt_mul_iff_right hσ0 hσt).mp hratio
  · intro t ht y hy
    have hey : e y ∉ e '' K' := fun ⟨k, hk, hke⟩ => hy (e.injective hke ▸ hk)
    have h := hclear (σ * t) (hmapsI t ht) (e y) hey
    rw [← hP' t, s21_dilation_dist] at h
    rw [div_le_iff₀ r.2, mul_comm]; exact h
  · intro t ht
    have hσt' : σ * t ∈ Icc (L / 4) (3 * L / 4) := by
      constructor
      · rw [← hσL']; nlinarith [ht.1]
      · rw [← hσL']; nlinarith [ht.2]
    obtain ⟨h1, h2⟩ := hend (σ * t) hσt'
    rw [← hP' t, ← hP'0, s21_dilation_dist] at h1
    rw [← hP' t, ← hP'L, s21_dilation_dist] at h2
    exact ⟨by rw [div_le_iff₀ r.2, mul_comm]; exact h1, by rw [div_le_iff₀ r.2, mul_comm]; exact h2⟩

/-- Outer-measure monotonicity along a law-preserving map; `S` need not be
measurable. -/
theorem s21_measure_le_of_preimage {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {g : Ω → Ω} (hg : Measurable g) (hmap : μ.map g = μ) (S : Set Ω) :
    μ (g ⁻¹' S) ≤ μ S := by
  calc μ (g ⁻¹' S) ≤ μ (g ⁻¹' toMeasurable μ S) := measure_mono (preimage_mono (subset_toMeasurable μ S))
    _ = μ.map g (toMeasurable μ S) := (Measure.map_apply hg (measurableSet_toMeasurable μ S)).symm
    _ = μ S := by rw [hmap, measure_toMeasurable]

/-- The actual local unit `s_R(z) = R^{ξQ} exp(ξ h_R(z))` (written with `|R|`
so that it is nonnegative for every real `R`; only `R > 0` is ever used). -/
def s21Unit (p : Parameters) (R : ℝ) (z : Space p.d) (h : Distribution p.d) : ℝ :=
  |R| ^ (p.ξ.1 * Q p) * Real.exp (p.ξ.1 * sphereAvg h R z)

theorem s21Unit_nonneg (p : Parameters) (R : ℝ) (z : Space p.d) (h : Distribution p.d) :
    0 ≤ s21Unit p R z h :=
  mul_nonneg (Real.rpow_nonneg (abs_nonneg R) _) (Real.exp_pos _).le

theorem s21_capped_translate {d : ℕ} (z : Space d) (R : ℝ) :
    s21Dilation ⟨1, one_pos⟩ z '' cappedConstraint 0 R = cappedConstraint z R := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [s21Dilation, cappedConstraint] using hx
  · intro hy
    refine ⟨y - z, ?_, by simp [s21Dilation]⟩
    simpa [cappedConstraint] using hy

/-- **Re-centring a buffered witness** (translation covariance). -/
theorem s21_bufferedWitness_recentre (p : Parameters) (D E : Rule p) (hD : Strong p D)
    (hE : Strong p E) (z₀ : Space p.d) {R t aBuf ABuf ρB ρE : ℝ} (hR : 0 < R)
    (hpos : 0 < normLGFLaw p.d {h | BufferedWitness (D h).toExtMetric (E h).toExtMetric
      (cappedConstraint z₀ R) t (s21Unit p R z₀ h) aBuf ABuf ρB ρE}) :
    0 < normLGFLaw p.d {h | BufferedWitness (D h).toExtMetric (E h).toExtMetric
      (cappedConstraint 0 R) t (s21Unit p R 0 h) aBuf ABuf ρB ρE} := by
  have hd1 : 1 ≤ p.d := le_trans (by norm_num) p.dimension
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, hplus⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  set μ := normLGFLaw p.d
  set r₁ : Scale := ⟨1, one_pos⟩
  set g : Distribution p.d → Distribution p.d := fun h =>
    addConst (affineComp r₁.1 z₀ h) (-sphereAvg h r₁.1 z₀) with hgdef
  have hsimD := S13.ae_strong_similarity p D hD.2.1 (Q p) μ id hnorm r₁ z₀ (hD.2.2 μ id hplus r₁ z₀)
  have hsimE := S13.ae_strong_similarity p E hE.2.1 (Q p) μ id hnorm r₁ z₀ (hE.2.2 μ id hplus r₁ z₀)
  have hg : Measurable g := (hnorm.1.measurable.affineComp r₁.1 z₀).addConst
    ((measurable_sphereAvg_left r₁.1 z₀).comp hnorm.1.measurable).neg
  have hmap : μ.map g = μ := by
    have := hnorm.map_affineComp_sub_sphereAvg hd2 r₁.2 z₀
    simpa [Measure.map_id] using this
  have hlim := hnorm.1.ae_exists_tendsto_sphereAvgSeq hd2 hR z₀
  set W₀ := {h : Distribution p.d | BufferedWitness (D h).toExtMetric (E h).toExtMetric
      (cappedConstraint z₀ R) t (s21Unit p R z₀ h) aBuf ABuf ρB ρE}
  set W₁ := {h : Distribution p.d | BufferedWitness (D h).toExtMetric (E h).toExtMetric
      (cappedConstraint 0 R) t (s21Unit p R 0 h) aBuf ABuf ρB ρE}
  have hsub : ∀ᵐ h ∂μ, h ∈ W₀ → g h ∈ W₁ := by
    filter_upwards [hsimD, hsimE, hlim] with h hDh hEh hlh hW
    obtain ⟨a, ha⟩ := hlh
    set σ := r₁.1 ^ (p.ξ.1 * Q p) * Real.exp (p.ξ.1 * sphereAvg h r₁.1 z₀) with hσdef
    have hσ : 0 < σ := mul_pos (Real.rpow_pos_of_pos r₁.2 _) (Real.exp_pos _)
    have hW' : BufferedWitness (D h).toExtMetric (E h).toExtMetric
        (s21Dilation r₁ z₀ '' cappedConstraint 0 R) t (s21Unit p R z₀ h) aBuf ABuf ρB ρE := by
      rw [s21_capped_translate]; exact hW
    have hDh' : ∀ x y, D h (s21Dilation r₁ z₀ x, s21Dilation r₁ z₀ y) =
        ENNReal.ofReal σ * D (g h) (x, y) := fun x y => hDh x y
    have hEh' : ∀ x y, E h (s21Dilation r₁ z₀ x, s21Dilation r₁ z₀ y) =
        ENNReal.ofReal σ * E (g h) (x, y) := fun x y => hEh x y
    have hres := s21_bufferedWitness_similarity p (D h) (D (g h)) (E h) (E (g h)) r₁ z₀ hσ
      hDh' hEh' (cappedConstraint 0 R) hW'
    have hunit : s21Unit p R z₀ h / σ = s21Unit p R 0 (g h) := by
      have hseq : Tendsto (sphereAvgSeq (affineComp r₁.1 z₀ h) R 0) atTop (𝓝 a) := by
        have : sphereAvgSeq (affineComp 1 z₀ h) R 0 = sphereAvgSeq h R (0 + z₀) := by
          funext n; exact sphereAvgSeq_affineComp_one z₀ h R 0 n
        rw [show r₁.1 = 1 from rfl, this, zero_add]; exact ha
      have h1 : sphereAvg (g h) R 0 = sphereAvg h R z₀ - sphereAvg h r₁.1 z₀ := by
        rw [hgdef]
        simp only
        rw [sphereAvg_addConst_of_tendsto hd1 hseq, show r₁.1 = 1 from rfl,
          sphereAvg_affineComp_one, zero_add, sub_eq_add_neg]
      simp only [s21Unit, h1, hσdef, show r₁.1 = 1 from rfl, Real.one_rpow, one_mul]
      rw [mul_sub, Real.exp_sub]
      field_simp
    have hρ : ∀ x : ℝ, x / r₁.1 = x := fun x => by simp [r₁]
    rw [hunit, hρ, hρ] at hres
    exact hres
  have hle : μ W₀ ≤ μ (g ⁻¹' W₁) := by
    apply measure_mono_ae
    filter_upwards [hsub] with h hh hW
    exact hh hW
  exact hpos.trans_le (hle.trans (s21_measure_le_of_preimage μ hg hmap W₁))

/-- Changing the unit of a buffered witness within a bounded ratio. -/
theorem s21_bufferedWitness_unit_change {X : Type*} [MetricSpace X] {A B : ExtMetric X}
    {K : Set X} {c s s' aBuf ABuf ρB ρE m : ℝ} (hm : 0 < m) (haBuf : 0 < aBuf)
    (hABuf : 0 ≤ ABuf) (hs' : 0 < s') (h1 : s ≤ m * s') (h2 : s' ≤ m * s)
    (hW : BufferedWitness A B K c s aBuf ABuf ρB ρE) :
    BufferedWitness A B K c s' (aBuf / m) (ABuf * m) ρB ρE := by
  obtain ⟨hρB, hρE, L, P, -, hlo, hhi, rest⟩ := hW
  refine ⟨hρB, hρE, L, P, by positivity, ?_, ?_, rest⟩
  · calc aBuf / m * s' ≤ aBuf / m * (m * s) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = aBuf * s := by field_simp
      _ ≤ L := hlo
  · calc L ≤ ABuf * s := hhi
      _ ≤ ABuf * (m * s') := mul_le_mul_of_nonneg_left h1 hABuf
      _ = ABuf * m * s' := by ring

/-- There is no buffered witness in a degenerate (one-point) constraint. -/
theorem s21_not_bufferedWitness_capped_nonpos {d : ℕ} {A B : ExtMetric (Space d)}
    (z : Space d) {r c s aBuf ABuf ρB ρE : ℝ} (hr : r ≤ 0) :
    ¬ BufferedWitness A B (cappedConstraint z r) c s aBuf ABuf ρB ρE := by
  rintro ⟨-, hρE, L, P, hpos, hlo, -, -, -, -, -, -, hend⟩
  have hL : 0 < L := hpos.trans_le hlo
  have hpt : ∀ x ∈ cappedConstraint z r, x = z := by
    intro x hx
    have h0 : cubicalRadius (x - z) ≤ 0 := hx.2.trans (by linarith)
    ext i
    have hi := abs_nonpos_iff.mp ((s21_abs_apply_le_cubicalRadius (x - z) i).trans h0)
    simp at hi
    linarith
  obtain ⟨h1, -⟩ := hend (L / 2) ⟨by linarith, by linarith⟩
  rw [hpt _ (P (L / 2)).2, hpt _ (P 0).2, dist_self] at h1
  linarith

/-- Countable banding of a positive random unit (outer measure; `W` need not be
measurable). -/
theorem s21_exists_unit_band {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (W : Set Ω)
    (u : Ω → ℝ) (hu : ∀ ω, 0 < u ω) (hW : 0 < μ W) :
    ∃ m : ℕ, 0 < μ (W ∩ {ω | u ω ∈ Icc (1 / ((m : ℝ) + 1)) ((m : ℝ) + 1)}) := by
  by_contra hall
  push_neg at hall
  have h0 : ∀ m : ℕ, μ (W ∩ {ω | u ω ∈ Icc (1 / ((m : ℝ) + 1)) ((m : ℝ) + 1)}) = 0 :=
    fun m => le_antisymm (hall m) bot_le
  have hcov : W ⊆ ⋃ m : ℕ, W ∩ {ω | u ω ∈ Icc (1 / ((m : ℝ) + 1)) ((m : ℝ) + 1)} := by
    intro ω hω
    obtain ⟨m, hm⟩ := exists_nat_ge (max (u ω) (u ω)⁻¹)
    have hu' := hu ω
    have hm1 := le_of_max_le_left hm
    have hm2 := le_of_max_le_right hm
    refine mem_iUnion.mpr ⟨m, hω, ?_, by linarith⟩
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℝ) = u ω * (u ω)⁻¹ := (mul_inv_cancel₀ hu'.ne').symm
      _ ≤ u ω * ((m : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith) hu'.le
  have : μ W ≤ 0 := (measure_mono hcov).trans ((measure_iUnion_le _).trans (ENNReal.tsum_eq_zero.mpr h0).le)
  exact absurd hW (not_lt.mpr this)

/-- **The `hbuf` bridge of SV-21.5** (Lemma 13.44's input from SV-21.4): for
strong `D, E` under the canonical law and a constant `C` below which every
threshold has positive discrepancy probability, every `c ∈ [C/2, C)` has a
buffered witness at threshold `C - (C-c)aH/AH/128` of positive probability in a
centred template `cappedConstraint 0 R`, with the actual unit `s_R(0)`. -/
theorem s21_hbuf_of_discrepancy (p : Parameters) (D E : Rule p) (hD : Strong p D)
    (hE : Strong p E) {C aH AH : ℝ} (haH : 0 < aH) (hAH : aH ≤ AH)
    (hopt : ∀ c : ℝ, 0 < c → c < C → 0 < normLGFLaw p.d
      {g | ∃ x y, ENNReal.ofReal c * (D g).toExtMetric (x, y) < (E g).toExtMetric (x, y)}) :
    ∀ c : ℝ, C / 2 ≤ c → c < C → ∃ q aBuf ABuf ρBuf ρEnd R : ℝ,
      0 < q ∧ 0 < aBuf ∧ 0 < ABuf ∧ 0 < ρBuf ∧ 0 < ρEnd ∧ 0 < R ∧
      ENNReal.ofReal q ≤ S18BufferedProbability (normLGFLaw p.d) (fun g => (D g).toExtMetric)
        (fun g => (E g).toExtMetric) (fun R g => s21Unit p R 0 g)
        (C - (C - c) * aH / AH / 128) aBuf ABuf ρBuf ρEnd R := by
  intro c hc1 hc2
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  have hAHpos : 0 < AH := haH.trans_le hAH
  have hratio : aH / AH ≤ 1 := (div_le_one hAHpos).mpr hAH
  have hCc : 0 < C - c := by linarith
  have hδ : 0 < (C - c) * aH / AH / 128 :=
    div_pos (div_pos (mul_pos hCc haH) hAHpos) (by norm_num)
  have hδle : (C - c) * aH / AH / 128 ≤ C / 2 := by
    rw [mul_div_assoc]
    have h1 : (C - c) * (aH / AH) ≤ C - c := mul_le_of_le_one_right hCc.le hratio
    linarith
  set t := C - (C - c) * aH / AH / 128 with ht
  have htC : t < C := by rw [ht]; linarith
  have htpos : 0 < t := by rw [ht]; linarith
  obtain ⟨N, nE, nL, hWpos⟩ := s21_exists_buffered_witness p D E hD (normLGFLaw p.d) id hnorm
    (fun _ => (1 : ℝ)) (fun _ => one_pos) htpos (hopt t htpos htC)
  have hN : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · exfalso
      have hle := hWpos.trans_le (measure_mono (μ := normLGFLaw p.d)
        (t := (∅ : Set (Distribution p.d))) fun ω hω => by
          exact (s21_not_bufferedWitness_capped_nonpos _ (by simp [h0]) hω).elim)
      simp at hle
    · exact_mod_cast h0
  set z₀ : Space p.d := (N : ℝ) • EuclideanSpace.single
    (⟨0, le_trans (by norm_num) p.dimension⟩ : Fin p.d) (1 : ℝ)
  have hu : ∀ g, 0 < s21Unit p N z₀ g := fun g =>
    mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hN.ne') _) (Real.exp_pos _)
  obtain ⟨m, hm⟩ := s21_exists_unit_band (normLGFLaw p.d) _ (s21Unit p N z₀) hu hWpos
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hW' : 0 < normLGFLaw p.d {g | BufferedWitness (D g).toExtMetric (E g).toExtMetric
      (cappedConstraint z₀ N) t (s21Unit p N z₀ g) (1 / ((nL : ℝ) + 1) / ((m : ℝ) + 1))
      (((nL : ℝ) + 1) * ((m : ℝ) + 1)) 1 (1 / ((nE : ℝ) + 1))} := by
    refine hm.trans_le (measure_mono ?_)
    rintro g ⟨hW, hband⟩
    have hb1 : 1 ≤ ((m : ℝ) + 1) * s21Unit p N z₀ g := by
      have := hband.1
      rw [div_le_iff₀ hm1] at this
      linarith
    have hb2 : s21Unit p N z₀ g ≤ ((m : ℝ) + 1) * 1 := by linarith [hband.2]
    exact s21_bufferedWitness_unit_change hm1 (by positivity) (by positivity) (hu g) hb1 hb2 hW
  have hW0 := s21_bufferedWitness_recentre p D E hD hE z₀ hN hW'
  refine ⟨(normLGFLaw p.d {g | BufferedWitness (D g).toExtMetric (E g).toExtMetric
      (cappedConstraint 0 N) t (s21Unit p N 0 g) (1 / ((nL : ℝ) + 1) / ((m : ℝ) + 1))
      (((nL : ℝ) + 1) * ((m : ℝ) + 1)) 1 (1 / ((nE : ℝ) + 1))}).toReal,
    1 / ((nL : ℝ) + 1) / ((m : ℝ) + 1), ((nL : ℝ) + 1) * ((m : ℝ) + 1), 1 / (N : ℝ),
    1 / ((nE : ℝ) + 1) / N, N, ENNReal.toReal_pos hW0.ne' (measure_ne_top _ _),
    by positivity, by positivity, by positivity, by positivity, hN, ?_⟩
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
  unfold S18BufferedProbability
  have e1 : 1 / (N : ℝ) * N = 1 := by field_simp
  have e2 : 1 / ((nE : ℝ) + 1) / N * N = 1 / ((nE : ℝ) + 1) := by field_simp
  rw [e1, e2]

end PositiveQMetric

#print axioms PositiveQMetric.s21_bufferedWitness_similarity
#print axioms PositiveQMetric.s21_measure_le_of_preimage
#print axioms PositiveQMetric.s21_capped_translate
#print axioms PositiveQMetric.s21_bufferedWitness_recentre
#print axioms PositiveQMetric.s21_bufferedWitness_unit_change
#print axioms PositiveQMetric.s21_not_bufferedWitness_capped_nonpos
#print axioms PositiveQMetric.s21_exists_unit_band
#print axioms PositiveQMetric.s21_hbuf_of_discrepancy
