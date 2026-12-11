import PositiveQMetric.Interfaces.I08Inputs
import PositiveQMetric.S11.BoundaryDistances
import PositiveQMetric.S11.DyadicCubes
import LQGMetric.Meas.CR
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Separation of arbitrary coupled epigraph limits

SV-11.7, Proposition 12.3 ("a rational annulus separating two distinct points proves
strict positivity"), paper p. 42, text lines 2244–2249; Theorem 11.1(2) as retained in
I06's `UniformEstimates` (all inverse crossing moments).

The inverse crossing moment already prevents collapse. Fatou gives a positive upper limit
of each normalized crossing. Recovery endpoints then force every limiting distance
crossing the annulus to dominate that upper limit. A countable family of rational annuli
separates all distinct pairs. This proves the separation clause of SV-11.7 for every
raw coupled epigraph limit, with no enhanced extraction and no further input.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory TopologicalSpace
open LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric.Interfaces

open Assembly

/-- A uniform inverse first moment gives a positive upper limit almost surely.
The bound is needed only eventually; no independence or retained scalar
coordinate is required. -/
theorem i08_ae_pos_limsup_of_inverse_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ≥0∞)
    (hX : ∀ n, Measurable (X n)) {K : ℝ≥0∞} (hK : K < ∞)
    (hbound : ∀ᶠ n in atTop, (∫⁻ ω, (X n ω)⁻¹ ∂P) ≤ K) :
    ∀ᵐ ω ∂P, 0 < limsup (fun n => X n ω) atTop := by
  have hm (n : ℕ) : Measurable (fun ω => (X n ω)⁻¹) := (hX n).inv
  have hi : (∫⁻ ω, liminf (fun n => (X n ω)⁻¹) atTop ∂P) < ∞ :=
    (lintegral_liminf_le hm).trans_lt
      (((liminf_le_limsup).trans (limsup_le_of_le (h := hbound))).trans_lt hK)
  filter_upwards [ae_lt_top (Measurable.liminf hm) hi.ne] with ω hω
  rw [← ENNReal.inv_limsup] at hω
  exact pos_iff_ne_zero.mpr (ENNReal.inv_ne_top.mp hω.ne)

private theorem nested_frontier_le_edist {X : Type*} [PseudoEMetricSpace X]
    (hX : IsLengthSpace X) {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ⊆ V) {x y : X} (hx : x ∈ U) (hy : y ∉ V) :
    setEDist (frontier U) (frontier V) ≤ edist x y := by
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨P, hP⟩ := hX x y δ (by exact_mod_cast hδ)
  obtain ⟨s, hs⟩ := exists_mem_frontier_of_path hU P hx (fun h => hy (hUV h))
  obtain ⟨t, ht⟩ := exists_mem_frontier_of_path hV P (hUV hx) hy
  exact (setEDist_le_edist hs ht).trans ((edist_path_apply_le_length P s t).trans
    (by simpa only [ENNReal.ofReal_coe_nnreal] using hP))

/-- Every path from inside the inner cube to outside the outer cube crosses
the two boundary sets used by assembly's literal annular crossing. -/
theorem i08_crossing_le_lfppDistance (p : Parameters) (ε : Scale)
    (A : Annulus p.d) (h : Distribution p.d) {x y : Space p.d}
    (hx : x ∈ box A.inner.1 A.center) (hy : y ∉ box A.outer.1 A.center) :
    crossing p ε A h ≤ lfppDistance p.ξ.1 p.ρ ε h x y := by
  set D := lfppMetric p.ξ.1 p.ρ ε h with hD
  have hU : IsOpen (box A.inner.1 A.center) := HigherDimLFPP.DGZ.isOpen_obox _ _
  have hV : IsOpen (box A.outer.1 A.center) := HigherDimLFPP.DGZ.isOpen_obox _ _
  have hUV : box A.inner.1 A.center ⊆ box A.outer.1 A.center :=
    fun z hz i => (hz i).trans A.lt
  have hb := nested_frontier_le_edist (lfppMetric_isLength p.ξ.1 p.ρ ε h)
    (D.isOpen_image_pt hU) (D.isOpen_image_pt hV) (image_mono hUV)
    (show D.pt x ∈ D.pt '' box A.inner.1 A.center from ⟨x, hx, rfl⟩)
    (show D.pt y ∉ D.pt '' box A.outer.1 A.center from by
      rintro ⟨z, hz, he⟩
      exact hy ((D.pt_injective he) ▸ hz))
  rw [← D.image_pt_frontier, ← D.image_pt_frontier,
    contMetric_frontier_setEDist] at hb
  have hval (u v : Space p.d) :
      ENNReal.ofReal (D.1 (u, v)) = lfppDistance p.ξ.1 p.ρ ε h u v := by
    rw [← D.edist_pt, hD, lfppMetric_edist]
  simp only [hval] at hb
  unfold crossing
  rw [hD, lfppMetric_edist] at hb
  exact hb

/-- Borel measurability of the literal unrestricted boundary crossing. -/
theorem i08_measurable_crossing (p : Parameters) (ε : Scale) (A : Annulus p.d) :
    Measurable (crossing p ε A) := by
  let K := frontier (box A.inner.1 A.center) ×ˢ frontier (box A.outer.1 A.center)
  have heq (h : Distribution p.d) : crossing p ε A h =
      ⨅ z ∈ K, lfppDistance p.ξ.1 p.ρ ε h z.1 z.2 := by
    apply le_antisymm
    · refine le_iInf fun z => le_iInf fun hz => ?_
      exact iInf_le_of_le z.1 (iInf_le_of_le hz.1
        (iInf_le_of_le z.2 (iInf_le_of_le hz.2 le_rfl)))
    · refine le_iInf fun x => le_iInf fun hx => le_iInf fun y => le_iInf fun hy => ?_
      exact iInf_le_of_le (x, y) (iInf_le_of_le ⟨hx, hy⟩ le_rfl)
  change Measurable (fun h => crossing p ε A h)
  simp_rw [heq]
  exact LQGMetric.measurable_biInf_of_continuous
    (continuous_lfppDistance p.ξ.1 p.ρ ε)
    (fun z => measurable_lfppDistanceIn p.ξ.1 p.ρ ε isOpen_univ z.1 z.2) K

/-- Index set of the countable family of rational cubical annuli: a rational centre and
two rational radii `0 < r₁ < r₂`. -/
def I08RatAnnIndex (d : ℕ) : Type :=
  {t : (Fin d → ℚ) × ℚ × ℚ // 0 < t.2.1 ∧ t.2.1 < t.2.2}

instance (d : ℕ) : Countable (I08RatAnnIndex d) := by
  unfold I08RatAnnIndex; infer_instance

/-- The rational annulus with the given index. -/
def i08RatAnnulus {d : ℕ} (t : I08RatAnnIndex d) : Annulus d :=
  ⟨HigherDimLFPP.ratPt t.1.1, ⟨(t.1.2.1 : ℝ), by exact_mod_cast t.2.1⟩,
    ⟨(t.1.2.2 : ℝ), by exact_mod_cast t.2.1.trans t.2.2⟩,
    show ((t.1.2.1 : ℚ) : ℝ) < ((t.1.2.2 : ℚ) : ℝ) by exact_mod_cast t.2.2⟩

/-- Two distinct points are separated by a rational annulus: the first lies in its open inner
cube and a neighbourhood of the second lies outside its open outer cube. -/
theorem i08_exists_ratAnnulus {d : ℕ} {x y : Space d} (hxy : x ≠ y) :
    ∃ t : I08RatAnnIndex d, x ∈ box (i08RatAnnulus t).inner.1 (i08RatAnnulus t).center ∧
      ∀ᶠ w in 𝓝 y, w ∉ box (i08RatAnnulus t).outer.1 (i08RatAnnulus t).center := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra h
    push Not at h
    exact hxy (PiLp.ext h)
  set δ := |x i - y i| with hδdef
  have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hi)
  have hc : ∀ j, ∃ q : ℚ, x j - δ / 8 < q ∧ (q : ℝ) < x j + δ / 8 := fun j =>
    exists_rat_btwn (by linarith)
  choose c hc using hc
  obtain ⟨r₁, hr₁⟩ := exists_rat_btwn (show δ / 8 < δ / 4 by linarith)
  obtain ⟨r₂, hr₂⟩ := exists_rat_btwn (show δ / 2 < 3 * δ / 4 by linarith)
  have h0 : (0 : ℚ) < r₁ := by exact_mod_cast (show (0 : ℝ) < r₁ by linarith [hr₁.1])
  have h12 : r₁ < r₂ := by exact_mod_cast (show (r₁ : ℝ) < r₂ by linarith [hr₁.2, hr₂.1])
  have hcx (j : Fin d) : |x j - (c j : ℝ)| < δ / 8 := by
    rw [abs_lt]; constructor <;> linarith [(hc j).1, (hc j).2]
  have hratPt (j : Fin d) : (HigherDimLFPP.ratPt c) j = (c j : ℝ) := rfl
  refine ⟨⟨(c, r₁, r₂), h0, h12⟩, fun j => ?_, ?_⟩
  · change |x j - (HigherDimLFPP.ratPt c) j| < (r₁ : ℝ)
    rw [hratPt]; linarith [hcx j, hr₁.1]
  · have hopen : IsOpen {w : Space d | (r₂ : ℝ) < |w i - (c i : ℝ)|} :=
      isOpen_lt continuous_const
        (continuous_abs.comp ((PiLp.continuous_apply 2 _ i).sub continuous_const))
    have hy : y ∈ {w : Space d | (r₂ : ℝ) < |w i - (c i : ℝ)|} := by
      change (r₂ : ℝ) < |y i - (c i : ℝ)|
      have h1 : |x i - y i| ≤ |x i - (c i : ℝ)| + |y i - (c i : ℝ)| := by
        calc |x i - y i| = |(x i - (c i : ℝ)) - (y i - (c i : ℝ))| := by ring_nf
          _ ≤ |x i - (c i : ℝ)| + |y i - (c i : ℝ)| := abs_sub _ _
      linarith [hcx i, hr₂.2]
    filter_upwards [hopen.mem_nhds hy] with w hw hbox
    have := hbox i
    change |w i - (HigherDimLFPP.ratPt c) i| < (r₂ : ℝ) at this
    rw [hratPt] at this
    exact absurd hw (not_lt.mpr this.le)

/-- **SV-11.7, separation clause of Proposition 12.3**, for every raw coupled epigraph limit.
Uses only the inverse first crossing moment of I06's `UniformEstimates` (Theorem 11.1(2)) and the
positivity of the normalizer from I01: no connector, density or enhanced coordinate is needed. -/
theorem i08_separation (p : Parameters) (hnormal : NormalizerStatement p)
    (huniform : UniformEstimates p) (ε : ℕ → Scale) (C : I08RawCoupling p)
    (hC : I08IsRawCoupledLimit p ε C) :
    ∀ᵐ ω ∂C.P, ∀ x y : Space p.d, C.limit ω (x, y) = 0 → x = y := by
  obtain ⟨hε, -, hfields, -, -, -, hconv⟩ := hC
  let X : Annulus p.d → ℕ → C.Ω → ℝ≥0∞ := fun A n ω =>
    ENNReal.ofReal (a p (ε n))⁻¹ * crossing p (ε n) A (C.fields n ω)
  have hsmall : ∀ᶠ n in atTop, (ε n).1 ≤ 1 := by
    have h0 : Tendsto (fun n => (ε n).1) atTop (𝓝 0) := tendsto_comap_iff.mp hε
    exact (h0.eventually (gt_mem_nhds zero_lt_one)).mono fun n hn => hn.le
  have hpos (A : Annulus p.d) : ∀ᵐ ω ∂C.P, 0 < limsup (fun n => X A n ω) atTop := by
    obtain ⟨K, -, hbound⟩ := huniform.2.1 A 1 one_pos
    refine i08_ae_pos_limsup_of_inverse_moment C.P (X A)
      (fun n => measurable_const.mul ((i08_measurable_crossing p (ε n) A).comp (hfields n).1))
      (ENNReal.ofReal_lt_top (r := K)) ?_
    filter_upwards [hsmall] with n hn
    have ha : ENNReal.ofReal (a p (ε n)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (hnormal.1 (ε n))).ne'
    have hf : Measurable fun h : Distribution p.d =>
        ENNReal.ofReal (a p (ε n)) / crossing p (ε n) A h :=
      measurable_const.div (i08_measurable_crossing p (ε n) A)
    have hinv (ω : C.Ω) : (X A n ω)⁻¹ =
        ENNReal.ofReal (a p (ε n)) / crossing p (ε n) A (C.fields n ω) := by
      simp only [X]
      rw [ENNReal.ofReal_inv_of_pos (hnormal.1 (ε n)), ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top))
        (Or.inl (ENNReal.inv_ne_top.mpr ha)), inv_inv, div_eq_mul_inv]
    calc (∫⁻ ω, (X A n ω)⁻¹ ∂C.P)
        = ∫⁻ ω, ENNReal.ofReal (a p (ε n)) / crossing p (ε n) A (C.fields n ω) ∂C.P := by
          simp only [hinv]
      _ = ∫⁻ h, ENNReal.ofReal (a p (ε n)) / crossing p (ε n) A h
            ∂C.P.map (C.fields n) := (lintegral_map hf (hfields n).1).symm
      _ ≤ ENNReal.ofReal K := by
          rw [(hfields n).2]
          simpa only [ENNReal.rpow_one] using hbound (ε n) hn
  have hall : ∀ᵐ ω ∂C.P, ∀ t : I08RatAnnIndex p.d,
      0 < limsup (fun n => X (i08RatAnnulus t) n ω) atTop :=
    ae_all_iff.mpr fun t => hpos _
  filter_upwards [hall, hconv] with ω hω hc x y hxy0
  by_contra hne
  obtain ⟨t, hx, hy⟩ := i08_exists_ratAnnulus hne
  obtain ⟨z, hz, hrec⟩ := hc.2.2 (x, y)
  rw [hxy0] at hrec
  have hev : ∀ᶠ n in atTop, X (i08RatAnnulus t) n ω ≤
      normalizedLFPP p (ε n) (C.fields n ω) (z n) := by
    have h1 : ∀ᶠ n in atTop, (z n).1 ∈
        box (i08RatAnnulus t).inner.1 (i08RatAnnulus t).center :=
      hz.fst_nhds.eventually ((HigherDimLFPP.DGZ.isOpen_obox _ _).mem_nhds hx)
    have h2 : ∀ᶠ n in atTop, (z n).2 ∉
        box (i08RatAnnulus t).outer.1 (i08RatAnnulus t).center :=
      hz.snd_nhds.eventually hy
    filter_upwards [h1, h2] with n hn1 hn2
    simp only [X, normalizedLFPP]
    gcongr
    exact i08_crossing_le_lfppDistance p (ε n) _ _ hn1 hn2
  have hle : limsup (fun n => X (i08RatAnnulus t) n ω) atTop ≤ 0 :=
    (limsup_le_limsup hev).trans hrec.limsup_eq.le
  exact (hω t).ne' (le_antisymm hle bot_le)

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i08_ae_pos_limsup_of_inverse_moment
#print axioms PositiveQMetric.Interfaces.i08_separation
