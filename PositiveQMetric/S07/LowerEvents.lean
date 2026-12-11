import PositiveQMetric.S04.PathStops
import PositiveQMetric.S07.Inputs
import PositiveQMetric.S03.Decomposition
import HigherDimLQGMetric.DGZ.AcrossAroundTools
import HigherDimLQGMetric.DGZ.Sec41Prob
import LQGMetric.Prob.Quantile

/-!
# SV-07.2: literal fine-shell labels and finite-range cluster errors

Paper Lemma 7.1, (7.2), text lines 1512–1538 (PDF pp. 28–29).
The labels below are actual prelimit fine-field shell crossings. The
radius-three mesh graph is the one already constructed in SV-04.5.
The Peierls estimate is reused for star-neighbor paths after thickening
bad labels by three lattice units; this keeps repeated mesh visits harmless.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Relation Filter Topology
open HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (cbox latPt)
open HigherDimLQGMetric.DGZ
open scoped ENNReal NNReal

namespace PositiveQMetric
namespace S07

variable {d : ℕ} {Ω : Type}

/-- Literal shell crossing of a continuous finite-cutoff field. The source
shell infimum is identified with this real value in SV-04.1, with positivity
and finiteness proved there rather than inferred from a default infimum. -/
def shellCrossing (ξ R : ℝ) (f : Space d → ℝ) : ℝ :=
  acrossDist ξ f 0 (2*R) R

/-- A bad fine label is a strict failure of the low-quantile threshold.
The finite exterior modification declares every unvisited exterior site good. -/
def fineShellBad (ξ R : ℝ) (c : ℕ → ℝ) (F : ℕ → ℕ → Space d → Ω → ℝ)
    (padding : ℕ → ℕ) (s m : ℕ) (z : Zd d) : Set Ω :=
  {ω | z ∈ boxF 0 (padding m) ∧ acrossDist ξ (fun x => F s m x ω)
    (latPt (R * rscale m) z) (2 * (R * rscale m)) (R * rscale m) < rscale m * c s}

/-- Thickened labels are used only to control radius-three bad paths.
Original good labels retain their literal fine crossing definition. -/
def thickenBad (closed : Zd d → Set Ω) (z : Zd d) : Set Ω :=
  ⋃ y ∈ boxF z 3, closed y

lemma mem_thickenBad {closed : Zd d → Set Ω} {z : Zd d} {ω : Ω} :
    ω ∈ thickenBad closed z ↔ ∃ y, WithinInf 3 y z ∧ ω ∈ closed y := by
  simp [thickenBad, mem_boxF]

lemma self_mem_thickenBad {closed : Zd d → Set Ω} {z : Zd d} {ω : Ω}
    (hz : ω ∈ closed z) : ω ∈ thickenBad closed z :=
  mem_thickenBad.mpr ⟨z, withinInf_refl (by norm_num) z, hz⟩

lemma measurableSet_thickenBad [MeasurableSpace Ω] {closed : Zd d → Set Ω}
    (hm : ∀ z, MeasurableSet (closed z)) (z : Zd d) :
    MeasurableSet (thickenBad closed z) :=
  Finset.measurableSet_biUnion _ fun y _ => hm y

/-- Radius-three adjacent vertices can be connected by star steps inside
three lattice units of the first endpoint. -/
lemma star_path_of_within_three {x y : Zd d} (hxy : WithinInf 3 x y) :
    ReflTransGen (StepIn {z | WithinInf 3 z x} SAdj) x y := by
  let p : ℕ → Zd d := fun n i => x i + max (-(n : ℤ)) (min (n : ℤ) (y i - x i))
  have hp0 : p 0 = x := by ext i; simp [p]
  have hp3 : p 3 = y := by
    ext i
    have h := (abs_le.mp (hxy i))
    dsimp [p]
    omega
  have hp : ∀ n ≤ 3, WithinInf 3 (p n) x := by
    intro n hn i
    have hn' : (n : ℤ) ≤ 3 := by exact_mod_cast hn
    dsimp [p]
    rw [abs_le]
    omega
  have hstep : ∀ n < 3, ReflTransGen (StepIn {z | WithinInf 3 z x} SAdj)
      (p n) (p (n+1)) := by
    intro n hn
    by_cases he : p n = p (n+1)
    · exact he ▸ ReflTransGen.refl
    · exact ReflTransGen.single ⟨hp n (by omega), hp (n+1) (by omega), he, fun i => by
        dsimp [p]
        have hnon : (0 : ℤ) ≤ n := by positivity
        rw [abs_le]
        omega⟩
  have hpath : ∀ n ≤ 3, ReflTransGen (StepIn {z | WithinInf 3 z x} SAdj) (p 0) (p n) := by
    intro n hn
    induction n with
    | zero => exact ReflTransGen.refl
    | succ n ih => exact (ih (by omega)).trans (hstep n (by omega))
  simpa only [hp0, hp3] using hpath 3 le_rfl

/-- Every bad radius-three graph walk is a star path of thickened bad sites. -/
lemma thickened_path_of_bad_reachable {closed : Zd d → Set Ω} {ω : Ω}
    {x y : Zd d} (h : (S04.badMeshGraph (fun z => ω ∈ closed z)).Reachable x y) :
    ReflTransGen (StepIn {z | ω ∈ thickenBad closed z} SAdj) x y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ReflTransGen.refl
  | @cons x y z h p ih =>
    have hpath := star_path_of_within_three h.2.2.2
    have hpath' := reflTransGen_stepIn_mono
      (T := {z | ω ∈ thickenBad closed z})
      (fun w hw => mem_thickenBad.mpr ⟨x, hw.symm, h.1⟩) hpath
    exact hpath'.trans ih

/-- Failure of every Peierls event at an original bad starting site gives
a finite, explicitly bounded component in the actual radius-three graph. -/
lemma badComponentsSmall_of_no_peierls {closed : Zd d → Set Ω} {ω : Ω}
    {N D : ℕ} (hsupp : ∀ z, ω ∈ closed z → z ∈ boxF 0 N)
    (hno : ∀ z ∈ boxF 0 N, ω ∉ peierlsEvent (thickenBad closed) z D) :
    S04.BadComponentsSmall (fun z => ω ∈ closed z) ((2*D+1)^d) := by
  classical
  intro z hz
  let C := (boxF z D).filter fun w =>
    (S04.badMeshGraph (fun z => ω ∈ closed z)).Reachable z w
  refine ⟨C, (Finset.card_filter_le _ _).trans_eq (card_boxF z D), fun w => ?_⟩
  simp only [C, Finset.mem_filter, mem_boxF, and_iff_right_iff_imp]
  intro hw
  by_contra hfar
  apply hno z (hsupp z hz)
  exact mem_peierlsEvent_of_reflTransGen (fun _ h => h)
    (self_mem_thickenBad hz) (thickened_path_of_bad_reachable hw) hfar

/-- The radius-three component estimate uses the standard proved Peierls
bound with a fixed enlargement of the label locality radius. No independence
between vertices within a component is asserted. -/
theorem measure_badComponentsSmall_compl_le [MeasurableSpace Ω]
    (P : Measure Ω) {closed : Zd d → Set Ω} {r N D : ℕ} {ε θ : ℝ≥0∞}
    (hsupp : ∀ z ω, ω ∈ closed z → z ∈ boxF 0 N)
    (hε : ∀ z, P (thickenBad closed z) ≤ ε)
    (hind : ProductBound P (thickenBad closed) r)
    (hθ1 : θ ≤ 1) (hεθ : ε ≤ θ^((r+1)^d))
    (hθ : (3 : ℝ≥0∞)^d * θ ≤ 2⁻¹) :
    P {ω | ¬ S04.BadComponentsSmall (fun z => ω ∈ closed z) ((2*D+1)^d)} ≤
      (2*(N : ℝ≥0∞)+1)^d * 2⁻¹^D := by
  have hsub : {ω | ¬ S04.BadComponentsSmall (fun z => ω ∈ closed z) ((2*D+1)^d)} ⊆
      ⋃ z ∈ boxF 0 N, peierlsEvent (thickenBad closed) z D := by
    intro ω hω
    by_contra h
    simp only [mem_iUnion, not_exists] at h
    apply hω
    exact badComponentsSmall_of_no_peierls (fun z hz => hsupp z ω hz) h
  calc
    _ ≤ P (⋃ z ∈ boxF 0 N, peierlsEvent (thickenBad closed) z D) := measure_mono hsub
    _ ≤ ∑ z ∈ boxF 0 N, P (peierlsEvent (thickenBad closed) z D) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _z ∈ boxF (0 : Zd d) N, (2 : ℝ≥0∞)⁻¹^D :=
      Finset.sum_le_sum fun z _ => measure_peierlsEvent_le hε hind hθ1 hεθ hθ z D
    _ = (2*(N : ℝ≥0∞)+1)^d * 2⁻¹^D := by
      rw [Finset.sum_const, nsmul_eq_mul, card_boxF_ennreal]

/-- The strict lower tail at a lower quantile is at most its level, also
when the law has atoms. -/
lemma measure_lt_lowerQuantile_le [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z)
    {p : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1) :
    P {ω | Z ω < LQGMetric.lowerQuantile (P.map Z) p} ≤ p := by
  change P (Z ⁻¹' Iio _) ≤ p
  rw [← Measure.map_apply hZ measurableSet_Iio, LQGMetric.measure_Iio_eq_one_sub]
  exact (tsub_le_tsub_left (LQGMetric.le_measure_Ici_lowerQuantile
    (μ := P.map Z) hp0 hp1) 1).trans (by simp [hp1.le])

lemma measurableSet_fineShellBad [MeasurableSpace Ω]
    (ξ R : ℝ) (c : ℕ → ℝ) (F : ℕ → ℕ → Space d → Ω → ℝ)
    (padding : ℕ → ℕ) (s m : ℕ)
    (hFc : ∀ ω, Continuous fun x => F s m x ω)
    (hFm : ∀ x, Measurable (F s m x)) (z : Zd d) :
    MeasurableSet (fineShellBad ξ R c F padding s m z) := by
  by_cases hz : z ∈ boxF 0 (padding m)
  · simpa only [fineShellBad, hz, true_and] using measurableSet_lt
      (measurable_acrossDist hFc hFm ξ _ _ _) measurable_const
  · simp only [fineShellBad, hz, false_and, ofPred_false, MeasurableSet.empty]

lemma fineShellBad_exterior (ξ R : ℝ) (c : ℕ → ℝ)
    (F : ℕ → ℕ → Space d → Ω → ℝ) (padding : ℕ → ℕ) (s m : ℕ)
    {z : Zd d} (hz : z ∉ boxF 0 (padding m)) :
    fineShellBad ξ R c F padding s m z = ∅ := by
  ext ω
  simp only [fineShellBad, mem_ofPred_eq, hz, false_and, mem_empty_iff_false]

/-- Good labels have precisely the fine crossing lower bound, with no
measure-zero or atomlessness qualification. -/
lemma fineShell_lower_of_good (ξ R : ℝ) (c : ℕ → ℝ)
    (F : ℕ → ℕ → Space d → Ω → ℝ) (padding : ℕ → ℕ) (s m : ℕ)
    {z : Zd d} (hz : z ∈ boxF 0 (padding m)) {ω : Ω}
    (hgood : ω ∉ fineShellBad ξ R c F padding s m z) :
    rscale m * c s ≤ acrossDist ξ (fun x => F s m x ω)
      (latPt (R*rscale m) z) (2*(R*rscale m)) (R*rscale m) := by
  exact le_of_not_gt fun h => hgood ⟨hz, h⟩

/-- Literal finite-range percolation is measurable even when the component
condition is phrased with the radius-three graph and finiteness witnesses. -/
theorem measurableSet_badComponentsSmall [MeasurableSpace Ω]
    {closed : Zd d → Set Ω} {N L : ℕ}
    (hm : ∀ z, MeasurableSet (closed z))
    (hsupp : ∀ z, z ∉ boxF 0 N → closed z = ∅) :
    MeasurableSet {ω | S04.BadComponentsSmall (fun z => ω ∈ closed z) L} := by
  convert measurableSet_setOf_config closed (boxF 0 N) hsupp hm
    (fun O => S04.BadComponentsSmall (fun z => z ∉ O) L) using 1
  ext ω
  simp

/-- The literal (2.10) fine field at the ordered cutoffs `m,s+m`. -/
abbrev convolutionFine (F : CutoffPair → Ω → C(Space d, ℝ))
    (s m : ℕ) (x : Space d) (ω : Ω) : ℝ :=
  F (natCutoffs m (s+m) (Nat.le_add_left m s)) ω x

/-- Fine-shell marginal probabilities follow from the entire-process
scaling law (2.10), with strict lower tails allowing atoms. -/
theorem measure_fineShellBad_le [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {ρ : Mollifier d}
    {H X : ℝ≥0 → Ω → C(Space d, ℝ)}
    {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F)
    (ξ : ℝ) {R : ℝ} (hR : 0 < R) {p : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1)
    (hXm : ∀ n : ℕ, ∀ x, Measurable (fun ω => X n ω x))
    (padding : ℕ → ℕ) (s m : ℕ) (z : Zd d) :
    P (fineShellBad ξ R (fun n => LQGMetric.lowerQuantile
      (P.map (fun ω => shellCrossing ξ R (X n ω))) p)
      (convolutionFine F) padding s m z) ≤ p := by
  let a := latPt (R*rscale m) z
  have hscale := fine_convolution_scaling h210 (Nat.le_add_left m s) a
  have hident := hscale.comp (measurable_acrossDist_continuousMap ξ 0 (2*R) R)
  have hmap := hident.measure_mem_eq (s := Iio (LQGMetric.lowerQuantile
    (P.map (fun ω => shellCrossing ξ R (X s ω))) p)) measurableSet_Iio
  have heq : P {ω | acrossDist ξ (convolutionFine F s m · ω) a
      (2*(R*rscale m)) (R*rscale m) < rscale m *
        LQGMetric.lowerQuantile (P.map (fun ω => shellCrossing ξ R (X s ω))) p} =
      P {ω | shellCrossing ξ R (X s ω) < LQGMetric.lowerQuantile
        (P.map (fun ω => shellCrossing ξ R (X s ω))) p} := by
    convert hmap using 2
    · ext ω
      simp only [mem_ofPred_eq, mem_preimage, mem_Iio, Function.comp_apply]
      have hs := acrossDist_smul_add a ξ (convolutionFine F s m · ω)
        (rscale_pos m) 0 (2*R) R
      simp only [smul_zero, add_zero] at hs
      rw [show 2*(R*rscale m) = rscale m*(2*R) by ring,
        show R*rscale m = rscale m*R by ring, hs]
      simp only [mem_ofPred_eq, mem_preimage, mem_Iio, fieldPullback]
      exact mul_lt_mul_iff_right₀ (rscale_pos m)
    · ext ω
      simp only [mem_preimage, mem_Iio, mem_ofPred_eq, Function.comp_apply, shellCrossing, Nat.add_sub_cancel_right]
  exact (measure_mono (fun ω hω => hω.2)).trans (heq.trans_le
    (measure_lt_lowerQuantile_le P
      (measurable_acrossDist (fun ω => (X s ω).continuous) (hXm s) ξ 0 (2*R) R) hp0 hp1))

/-- Product bound from actual white-noise restriction sigma-algebras.
This applies to infinite-scale convolution fine fields as well as sharp bands;
no covariance-zero replacement for restriction independence is used. -/
theorem productBound_of_noiseLocal [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    {r R A : ℝ} (hr : 0 < r) (hR : 0 < R) (hA : 0 ≤ A)
    (closed : Zd d → Set Ω)
    (hloc : ∀ z, MeasurableSet[HigherDimLQGMetric.wnsSigma P W
      (cbox (latPt (R*r) z) (A*r)) r] (closed z)) :
    ProductBound P closed (⌈2*A/R⌉₊ : ℤ) := by
  intro S hS
  let regions : S → Set (Space d) := fun z => cbox (latPt (R*r) z) (A*r)
  have hdisj : Pairwise fun x y : S => Disjoint (regions x) (regions y) := by
    intro x y hxy
    apply disjoint_left.mpr
    intro q hqx hqy
    have hnot := hS x x.2 y y.2 (fun he => hxy (Subtype.ext he))
    simp only [WithinInf, not_forall, not_le] at hnot
    obtain ⟨i, hi⟩ := hnot
    have hi' : (⌈2*A/R⌉₊ : ℝ) < |((x : Zd d) i : ℝ) - ((y : Zd d) i : ℝ)| := by
      exact_mod_cast hi
    have hceil : 2*A/R ≤ (⌈2*A/R⌉₊ : ℝ) := Nat.le_ceil _
    have hc := (div_le_iff₀ hR).mp hceil
    have hx := hqx i
    have hy := hqy i
    have htri := abs_sub_le (latPt (R*r) x i) (q i) (latPt (R*r) y i)
    have hx' : |latPt (R*r) x i - q i| ≤ A*r := by
      simpa only [abs_sub_comm] using hx
    have htri' := htri.trans (add_le_add hx' hy)
    have he : |latPt (R*r) x i - latPt (R*r) y i| =
        R*r*|((x : Zd d) i : ℝ)-((y : Zd d) i : ℝ)| := by
      simp only [HigherDimLFPP.DGZ.latPt_apply, ← mul_sub, abs_mul, abs_of_pos (mul_pos hR hr)]
    rw [he] at htri'
    have hmul := mul_lt_mul_of_pos_left (hc.trans_lt
      (mul_lt_mul_of_pos_right hi' hR)) hr
    nlinarith
  have hind := HigherDimLQGMetric.iIndep_wnsSigma hW hdisj r
  have heq := hind.meas_iInter (s := fun z : S => closed z) fun z => hloc z
  have hset : (⋂ z ∈ S, closed z) = ⋂ z : S, closed z := by
    ext ω
    simp only [mem_iInter, Subtype.forall]
  rw [hset, heq, Finset.prod_coe_sort S fun z => P (closed z)]

/-- The Peierls marginal after radius-three thickening loses only the
fixed `7^d` factor. -/
lemma measure_thickenBad_le [MeasurableSpace Ω] (P : Measure Ω)
    {closed : Zd d → Set Ω} {p : ℝ≥0∞} (hbad : ∀ z, P (closed z) ≤ p) (z : Zd d) :
    P (thickenBad closed z) ≤ (7 : ℝ≥0∞)^d*p := by
  calc
    _ ≤ ∑ y ∈ boxF z 3, P (closed y) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _y ∈ boxF (z : Zd d) 3, p := Finset.sum_le_sum fun y _ => hbad y
    _ = (7 : ℝ≥0∞)^d*p := by
      rw [Finset.sum_const, nsmul_eq_mul, card_boxF_ennreal]
      norm_num

/-- Compact support controls the entire fine field restriction needed for
a thickened crossing label. The noise radius is fixed in mesh units and
is independent of both cutoffs. -/
theorem thickenFineShellBad_noiseLocal [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ}
    {F : CutoffPair → Ω → C(Space d, ℝ)} {RK Rρ : ℝ}
    (hRestrict : FineRestrictionInput P W F RK Rρ)
    (ξ : ℝ) {R : ℝ} (hR : 0 < R) (c : ℕ → ℝ) (padding : ℕ → ℕ)
    (s m : ℕ) (z : Zd d) :
    MeasurableSet[HigherDimLQGMetric.wnsSigma P W
      (cbox (latPt (R*rscale m) z) ((5*R+RK+Rρ)*rscale m)) (rscale m)]
        (thickenBad (fineShellBad ξ R c (convolutionFine F) padding s m) z) := by
  let p := natCutoffs m (s+m) (Nat.le_add_left m s)
  let a := latPt (R*rscale m) z
  let M := HigherDimLQGMetric.wnsSigma P W
    (cbox a ((5*R+RK+Rρ)*rscale m)) (rscale m)
  apply Finset.measurableSet_biUnion
  intro y hy
  by_cases hybox : y ∈ boxF 0 (padding m)
  · have hwithin : WithinInf 3 y z := by simpa only [mem_boxF, Nat.cast_ofNat] using hy
    have hcoords : ∀ x ∈ cbox (latPt (R*rscale m) y) (2*(R*rscale m)),
        x ∈ cbox a (5*R*rscale m) := by
      intro x hx i
      have hcenter : |latPt (R*rscale m) y i - latPt (R*rscale m) z i| ≤
          3*(R*rscale m) := by
        have hc : |(y i : ℝ)-(z i : ℝ)| ≤ 3 := by exact_mod_cast hwithin i
        simp only [HigherDimLFPP.DGZ.latPt_apply, ← mul_sub,
          abs_mul, abs_of_pos (mul_pos hR (rscale_pos m))]
        nlinarith [mul_le_mul_of_nonneg_left hc (mul_pos hR (rscale_pos m)).le]
      have ht := abs_sub_le (x i) (latPt (R*rscale m) y i) (latPt (R*rscale m) z i)
      have hx' := hx i
      change |x i - latPt (R*rscale m) z i| ≤ _
      linarith
    have hpoint : ∀ x : cbox (latPt (R*rscale m) y) (2*(R*rscale m)),
        Measurable[M] (fun ω => F p ω x) := by
      intro x
      have hh := hRestrict p a (5*R*rscale m) (mul_nonneg (by positivity) (rscale_pos m).le) x (hcoords x x.2)
      have he : 5*R*rscale m+(RK+Rρ)*(dyadicScale (p.1.1)).1 =
          (5*R+RK+Rρ)*rscale m := by
        dsimp [p, natCutoffs]
        rw [dyadicScale_nat]
        ring
      rw [he] at hh
      have hs : (dyadicScale (p.1.1)).1 = rscale m := by
        change (dyadicScale (m : ℝ≥0)).1 = rscale m
        exact dyadicScale_nat m
      rw [hs] at hh
      exact hh
    have hmap : Measurable[M] (fun ω (x : cbox (latPt (R*rscale m) y)
        (2*(R*rscale m))) => F p ω x) := measurable_pi_iff.mpr hpoint
    have hdist := measurable_acrossDist_comap (H := fun x ω => F p ω x)
      (fun ω => (F p ω).continuous) ξ (latPt (R*rscale m) y)
      (by have := mul_pos hR (rscale_pos m); positivity : 0 ≤ 2*(R*rscale m))
      (by have := mul_pos hR (rscale_pos m); linarith : R*rscale m < 2*(R*rscale m))
    have hdist' : Measurable[M] (fun ω => acrossDist ξ (F p ω)
      (latPt (R*rscale m) y) (2*(R*rscale m)) (R*rscale m)) :=
        hdist.mono hmap.comap_le le_rfl
    simpa only [fineShellBad, hybox, true_and, convolutionFine, p] using
      measurableSet_lt hdist' measurable_const
  · rw [fineShellBad_exterior ξ R c (convolutionFine F) padding s m hybox]
    exact MeasurableSet.empty

/-- The infinite fine convolution uses the true white-noise sigma-algebra
product bound with one fixed range in mesh units. -/
theorem fineShellBad_productBound [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    {F : CutoffPair → Ω → C(Space d, ℝ)} {RK Rρ : ℝ}
    (hRestrict : FineRestrictionInput P W F RK Rρ)
    (ξ : ℝ) {R : ℝ} (hR : 0 < R) (hA : 0 ≤ 5*R+RK+Rρ)
    (c : ℕ → ℝ) (padding : ℕ → ℕ) (s m : ℕ) :
    ProductBound P (thickenBad (fineShellBad ξ R c (convolutionFine F) padding s m))
      (⌈2*(5*R+RK+Rρ)/R⌉₊ : ℤ) :=
  productBound_of_noiseLocal hW (rscale_pos m) hR hA _
    (thickenFineShellBad_noiseLocal hRestrict ξ hR c padding s m)

/-- The fixed polynomial cardinality bound in SV-07.2. -/
def largeGapClusterSize (d m : ℕ) : ℕ := 3^d*(m+1)^(2*d)

lemma cluster_count_le_largeGapClusterSize (m : ℕ) :
    (2*(m+1)^2+1)^d ≤ largeGapClusterSize d m := by
  have hm : 1 ≤ (m+1)^2 := Nat.one_le_pow 2 (m+1) (by omega)
  have h : 2*(m+1)^2+1 ≤ 3*(m+1)^2 := by omega
  calc
    _ ≤ (3*(m+1)^2)^d := Nat.pow_le_pow_left h d
    _ = _ := by rw [mul_pow, ← pow_mul]; rfl

lemma badComponentsSmall_mono {bad : Zd d → Prop} {L M : ℕ}
    (h : S04.BadComponentsSmall bad L) (hLM : L ≤ M) : S04.BadComponentsSmall bad M := by
  intro z hz
  obtain ⟨C, hC, hmem⟩ := h z hz
  exact ⟨C, hC.trans hLM, hmem⟩

/-- SV-07.2's fine-label event, with the explicit Peierls error and fixed
polynomial size. The probability bound is uniform in the remaining cutoff.
Its only probabilistic inputs are the producing §2 field decomposition and
restriction statements, and the chosen sufficiently low quantile level. -/
theorem fineShell_good_event [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) {ρ : Mollifier d}
    {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F) {RK Rρ : ℝ}
    (hRestrict : FineRestrictionInput P W F RK Rρ)
    (ξ : ℝ) {R : ℝ} (hR : 0 < R) (hA : 0 ≤ 5*R+RK+Rρ)
    {p θ : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1)
    (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p ≤ θ^((⌈2*(5*R+RK+Rρ)/R⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hXm : ∀ n : ℕ, ∀ x, Measurable (fun ω => X n ω x))
    (hFm : ∀ p : CutoffPair, ∀ x, Measurable (fun ω => F p ω x))
    (s m : ℕ) :
    ∃ E : Set Ω, MeasurableSet E ∧
      P Eᶜ ≤ (2*((4*2^m : ℕ) : ℝ≥0∞)+1)^d * 2⁻¹^((m+1)^2) ∧
      ∀ ω ∈ E, S04.BadComponentsSmall
        (fun z => ω ∈ fineShellBad ξ R (fun n => LQGMetric.lowerQuantile
          (P.map (fun ω => shellCrossing ξ R (X n ω))) p)
          (convolutionFine F) (fun m => 4*2^m) s m z) (largeGapClusterSize d m) := by
  let c : ℕ → ℝ := fun n => LQGMetric.lowerQuantile
    (P.map (fun ω => shellCrossing ξ R (X n ω))) p
  let closed := fineShellBad ξ R c (convolutionFine F) (fun m => 4*2^m) s m
  let E := {ω | S04.BadComponentsSmall (fun z => ω ∈ closed z) ((2*(m+1)^2+1)^d)}
  have hm : ∀ z, MeasurableSet (closed z) :=
    measurableSet_fineShellBad ξ R c (convolutionFine F) _ s m
      (fun ω => (F (natCutoffs m (s+m) (Nat.le_add_left m s)) ω).continuous)
      (hFm _) 
  have hmem : ∀ z, P (closed z) ≤ p :=
    measure_fineShellBad_le P h210 ξ hR hp0 hp1 hXm _ s m
  have hevent : MeasurableSet E := measurableSet_badComponentsSmall hm
    (fun z hz => fineShellBad_exterior ξ R c (convolutionFine F) _ s m hz)
  have htail := measure_badComponentsSmall_compl_le P
    (N := 4*2^m) (D := (m+1)^2)
    (fun z ω hz => hz.1) (measure_thickenBad_le P hmem)
    (fineShellBad_productBound hW hRestrict ξ hR hA c _ s m) hθ1 hpSmall hθ
  exact ⟨E, hevent, htail, fun ω hω =>
    badComponentsSmall_mono hω (cluster_count_le_largeGapClusterSize m)⟩

/-- A convenient vanishing upper bound for the exact Peierls error in
SV-07.2; the stronger displayed quadratic-depth error is retained above. -/
theorem eventually_peierls_largeGap_le :
    ∀ᶠ m : ℕ in atTop,
      (2*((4*2^m : ℕ) : ℝ≥0∞)+1)^d * 2⁻¹^((m+1)^2) ≤
        ENNReal.ofReal (Real.exp (-(m : ℝ))) := by
  obtain ⟨M, hM⟩ := exists_peierls_tail d 2 0
  filter_upwards [eventually_ge_atTop M] with m hm
  have h := hM m ((m+1)^2) hm (by nlinarith)
  norm_num [pow_add, Nat.mul_comm] at h ⊢
  exact h

/-- Positive unit-mass mollification cannot exceed a pointwise local
oscillation bound on the support of its actual mollifier. -/
lemma mollified_ofCont_deviation_le (ρ : Mollifier d) (ε : Scale)
    (f : C(Space d, ℝ)) (x : Space d) {b : ℝ}
    (h : ∀ y, mollifierTest ρ ε x y ≠ 0 → |f y-f x| ≤ b) :
    |mollifiedField ρ ε (HigherDimLQGMetric.ofCont f) x - f x| ≤ b := by
  let k := mollifierTest ρ ε x
  have hk : Integrable k := k.contDiff.continuous.integrable_of_hasCompactSupport k.hasCompactSupport
  have hkf : Integrable (fun y => k y*f y) :=
    (k.contDiff.continuous.mul f.continuous).integrable_of_hasCompactSupport k.hasCompactSupport.mul_right
  have hdiff : Integrable (fun y => k y*(f y-f x)) := by
    simp_rw [mul_sub]
    exact hkf.sub (hk.mul_const (f x))
  have he : mollifiedField ρ ε (HigherDimLQGMetric.ofCont f) x - f x =
      ∫ y, k y*(f y-f x) := by
    change HigherDimLQGMetric.ofCont f k - f x = _
    rw [HigherDimLQGMetric.ofCont_apply]
    simp_rw [mul_sub]
    rw [integral_sub hkf (hk.mul_const (f x)), integral_mul_const]
    change _ = _ - (∫ y, mollifierTest ρ ε x y)*f x
    rw [integral_mollifierTest, one_mul]
  rw [he]
  calc
    _ ≤ ∫ y, |k y*(f y-f x)| := abs_integral_le_integral_abs
    _ ≤ ∫ y, k y*b := integral_mono hdiff.norm (hk.mul_const b) (fun y => by
      rw [abs_mul, abs_of_nonneg (mollifierTest_nonneg ρ ε x y)]
      by_cases hy : k y = 0
      · change mollifierTest ρ ε x y = 0 at hy
        simp [k, hy]
      · exact mul_le_mul_of_nonneg_left (h y hy) (mollifierTest_nonneg ρ ε x y))
    _ = b := by rw [integral_mul_const, show (∫ y, k y) = 1 from integral_mollifierTest ρ ε x, one_mul]

/-- A nonzero mollifier test only uses the actual physical support radius. -/
lemma norm_sub_lt_of_mollifierTest_ne_zero (ρ : Mollifier d) (ε : Scale)
    {Rρ : ℝ} (hSupport : ∀ z, Rρ ≤ ‖z‖ → ρ.1 z = 0)
    {x y : Space d} (hne : mollifierTest ρ ε x y ≠ 0) : ‖x-y‖ < Rρ*ε.1 := by
  have hρ : ρ.1 (ε.1⁻¹ • (x-y)) ≠ 0 := by
    intro hz
    apply hne
    simp only [mollifierTest_apply, hz, mul_zero]
  have hnorm : ‖ε.1⁻¹ • (x-y)‖ < Rρ := lt_of_not_ge (fun h => hρ (hSupport _ h))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ε.2), ← div_eq_inv_mul] at hnorm
  exact (div_lt_iff₀ ε.2).mp hnorm

/-- SV-07.2's actual outcome predicate. Fine labels are the literal
strict crossing failures above; coarse discrepancy retains the exact
convolution residual and no distance comparison is built into this event. -/
structure ShellLabelsAndCoarseBounds (ξ R : ℝ) (c : ℕ → ℝ)
    (H X : ℝ≥0 → Ω → C(Space d, ℝ)) (F : CutoffPair → Ω → C(Space d, ℝ))
    (s m : ℕ) (t : ℝ) (ω : Ω) : Prop where
  components : S04.BadComponentsSmall
    (fun z => ω ∈ fineShellBad ξ R c (convolutionFine F) (fun m => 4*2^m) s m z)
    (largeGapClusterSize d m)
  oscillation : ∀ x ∈ cbox (0 : Space d) (2*R), ∀ y ∈ cbox 0 (2*R),
    ‖x-y‖ ≤ 8*Real.sqrt d*(largeGapClusterSize d m+1)*(R*rscale m) →
      |H m ω x-H m ω y| ≤ t*m
  discrepancy : ∀ x ∈ cbox (0 : Space d) (2*R),
    |(H m ω x+convolutionFine F s m x ω)-X ((s+m : ℕ) : ℝ≥0) ω x| ≤ t*m

private lemma rscale_le_one (m : ℕ) : rscale m ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)

private lemma polynomial_osc_radius_le {R Rρ : ℝ} (hR : 0 < R) (hRρ : 0 ≤ Rρ) (m : ℕ) :
    8*Real.sqrt d*(largeGapClusterSize d m+1)*(R*rscale m) ≤
      (8*Real.sqrt d*R*((3 : ℝ)^d+1)+Rρ+1) *
        (1+(m : ℝ))^((2*d : ℕ) : ℝ)*rscale m := by
  have hp : 1 ≤ (1+(m : ℝ))^(2*d) := one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) m; linarith)
  have hL : (largeGapClusterSize d m : ℝ)+1 ≤
      ((3 : ℝ)^d+1)*(1+(m : ℝ))^(2*d) := by
    simp only [largeGapClusterSize, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    simp only [Nat.cast_ofNat, add_comm (m : ℝ) 1]
    nlinarith
  rw [Real.rpow_natCast]
  calc
    _ = (8*Real.sqrt d*R)*((largeGapClusterSize d m : ℝ)+1)*rscale m := by ring
    _ ≤ (8*Real.sqrt d*R)*(((3 : ℝ)^d+1)*(1+(m : ℝ))^(2*d))*rscale m := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by positivity)) (rscale_pos m).le
    _ ≤ _ := by
      have hx : 0 ≤ 8*Real.sqrt d*R := by positivity
      have ht : 0 ≤ (1+(m : ℝ))^(2*d)*rscale m := mul_nonneg (by positivity) (rscale_pos m).le
      nlinarith [mul_nonneg (show 0 ≤ Rρ+1 by linarith) ht]

private lemma coarse_error_le_exponential {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    {m : ℕ} (hm : 1 ≤ m) :
    C*Real.exp (-c*(m : ℝ)^2/Real.log (m+2)) ≤ C*Real.exp (-(c/2)*(m : ℝ)) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlpos : 0 < Real.log (m+2 : ℝ) := Real.log_pos (by linarith)
  have hl : Real.log (m+2 : ℝ) ≤ 2*m :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hfrac : (m : ℝ)/2 ≤ (m : ℝ)^2/Real.log (m+2) := by
    rw [le_div_iff₀ hlpos]
    nlinarith
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.exp_le_exp.mpr
  rw [show -c*(m : ℝ)^2/Real.log (m+2) = -c*((m : ℝ)^2/Real.log (m+2)) by ring]
  nlinarith [mul_le_mul_of_nonneg_left hfrac hc.le]

private lemma exponential_nat_tendsto_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m : ℕ => Real.exp (-c*(m : ℝ))) atTop (nhds 0) := by
  simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc)

/-- SV-07.2 in the convolution model, with all three literal good-outcome
clauses. The error and depth are chosen before the remaining cutoff `s`.
The inherited §2.6 input is the polynomial-radius field estimate, not a
hypothesis about good shell events or metric comparisons. -/
theorem largeGap_good_event [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) {ρ : Mollifier d}
    {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F) {RK Rρ : ℝ}
    (hRestrict : FineRestrictionInput P W F RK Rρ) (hRK : 0 ≤ RK) (hRρ : 0 < Rρ)
    (hSupport : ∀ z, Rρ ≤ ‖z‖ → ρ.1 z = 0)
    (hOscInput : E21PolynomialOscillationInput P (fun n x ω => H n ω x))
    (ξ : ℝ) {R : ℝ} (hR : 0 < R)
    {p θ : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p ≤ θ^((⌈2*(5*R+RK+Rρ)/R⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hXm : ∀ n : ℕ, ∀ x, Measurable (fun ω => X n ω x))
    (hFm : ∀ p : CutoffPair, ∀ x, Measurable (fun ω => F p ω x))
    {t : ℝ} (ht : 0 < t) :
    ∃ (err : ℕ → ℝ) (m0 : ℕ), Tendsto err atTop (nhds 0) ∧
      ∀ s m : ℕ, m0 ≤ m → ∃ E : Set Ω, MeasurableSet E ∧ P.real Eᶜ ≤ err m ∧
        ∀ ω ∈ E, ShellLabelsAndCoarseBounds ξ R
          (fun n => LQGMetric.lowerQuantile (P.map (fun ω => shellCrossing ξ R (X n ω))) p)
          H X F s m t ω := by
  let A : ℝ := 8*Real.sqrt d*R*((3 : ℝ)^d+1)+Rρ+1
  let b : ℝ := (2*d : ℕ)
  obtain ⟨C, c, hC, hc, mO, hO⟩ := hOscInput (2*R+Rρ) A b
    (by positivity) (by dsimp [A]; positivity) (by positivity) t ht
  obtain ⟨mP, hmP⟩ := (eventually_atTop.mp (eventually_peierls_largeGap_le (d := d)))
  let err : ℕ → ℝ := fun m => Real.exp (-(m : ℝ))+C*Real.exp (-(c/2)*(m : ℝ))
  have herr : Tendsto err atTop (nhds 0) := by
    convert (exponential_nat_tendsto_zero (c := 1) (by norm_num)).add
      ((exponential_nat_tendsto_zero (c := c/2) (by positivity)).const_mul C) using 1 <;> simp [err]
  refine ⟨err, max 1 (max mO mP), herr, fun s m hm => ?_⟩
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
  have hmO : mO ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hmP' : mP ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  obtain ⟨G, hG, hGprob, hGgood⟩ := fineShell_good_event hW h210 hRestrict ξ hR
    (by positivity) hp0 hp1 hθ1 hpSmall hθ hXm hFm s m
  let O : Set Ω := {ω | ∃ x ∈ cbox (0 : Space d) (2*R+Rρ),
    ∃ y ∈ cbox 0 (2*R+Rρ), ‖x-y‖ ≤ A*(1+(m : ℝ))^b*rscale m ∧
      t*m < |H m ω x-H m ω y|}
  have hOm : MeasurableSet O := (hO m hmO).1
  have hOprob : P O ≤ ENNReal.ofReal (C*Real.exp (-(c/2)*(m : ℝ))) :=
    (hO m hmO).2.trans (ENNReal.ofReal_le_ofReal (coarse_error_le_exponential hC.le hc hm1))
  have hsplit := fine_convolution_split h210 (Nat.le_add_left m s)
  obtain ⟨B, hBsub, hBm, hBzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hsplit)
  let E := G ∩ Oᶜ ∩ Bᶜ
  have hEprob : P Eᶜ ≤ ENNReal.ofReal (err m) := by
    calc
      _ ≤ P Gᶜ+P O+P B := by
        apply (measure_mono (show Eᶜ ⊆ Gᶜ ∪ O ∪ B by
          intro ω
          simp only [E, mem_compl_iff, mem_inter_iff, mem_union]
          tauto)).trans
        exact (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ ≤ ENNReal.ofReal (Real.exp (-(m : ℝ)))+
          ENNReal.ofReal (C*Real.exp (-(c/2)*(m : ℝ)))+0 :=
        add_le_add (add_le_add (hGprob.trans (hmP m hmP')) hOprob) hBzero.le
      _ = _ := by
        rw [add_zero, ← ENNReal.ofReal_add (Real.exp_pos _).le
          (mul_nonneg hC.le (Real.exp_pos _).le)]
  refine ⟨E, (hG.inter hOm.compl).inter hBm.compl,
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hEprob |>.trans_eq
      (ENNReal.toReal_ofReal (by dsimp [err]; positivity)), fun ω hω => ?_⟩
  have hno : ω ∉ O := hω.1.2
  have hregular : ∀ x, X ((s+m : ℕ) : ℝ≥0) ω x = coarseConvolution ρ (fun u => H u ω) m ((s+m : ℕ) : ℝ≥0) x+
      convolutionFine F s m x ω := by
    by_contra h
    apply hω.2
    apply hBsub
    simpa only [mem_ofPred_eq, convolutionFine] using h
  have hbound : ∀ x ∈ cbox (0 : Space d) (2*R+Rρ), ∀ y ∈ cbox 0 (2*R+Rρ),
      ‖x-y‖ ≤ A*(1+(m : ℝ))^b*rscale m → |H m ω x-H m ω y| ≤ t*m := by
    intro x hx y hy hxy
    exact le_of_not_gt (fun hg => hno ⟨x, hx, y, hy, hxy, hg⟩)
  refine ⟨hGgood ω hω.1.1, ?_, ?_⟩
  · intro x hx y hy hxy
    exact hbound x (fun i => (hx i).trans (by linarith)) y
      (fun i => (hy i).trans (by linarith))
      (hxy.trans (polynomial_osc_radius_le hR hRρ.le m))
  · intro x hx
    have hmoll := mollified_ofCont_deviation_le ρ (dyadicScale ((s+m : ℕ) : ℝ≥0)) (H m ω) x
      (b := t*m) (fun y hy => ?_)
    · rw [hregular]
      simpa only [coarseConvolution, sub_add_sub_cancel, add_sub_add_right_eq_sub, abs_sub_comm]
        using hmoll
    · have hdist := norm_sub_lt_of_mollifierTest_ne_zero ρ (dyadicScale ((s+m : ℕ) : ℝ≥0)) hSupport hy
      have hscale : (dyadicScale ((s+m : ℕ) : ℝ≥0)).1 ≤ rscale m := by
        rw [dyadicScale_nat]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left m s)
      have hdist' : ‖x-y‖ ≤ Rρ*rscale m := hdist.le.trans
        (mul_le_mul_of_nonneg_left hscale hRρ.le)
      have hx' : x ∈ cbox (0 : Space d) (2*R+Rρ) := fun i => (hx i).trans (by linarith)
      have hy' : y ∈ cbox (0 : Space d) (2*R+Rρ) := by
        intro i
        have hi := HigherDimLFPP.DGZ.abs_apply_le_norm (x-y) i
        rw [PiLp.sub_apply] at hi
        have ht := abs_sub_le (y i) (x i) 0
        have hxi := hx i
        simp only [PiLp.zero_apply, sub_zero] at hxi ht ⊢
        have hr1 := rscale_le_one m
        have hi' : |y i-x i| ≤ Rρ := by
          rw [abs_sub_comm]
          exact hi.trans (hdist'.trans (mul_le_of_le_one_right hRρ.le hr1))
        linarith
      rw [abs_sub_comm]
      apply hbound x hx' y hy'
      have hp : 1 ≤ (1+(m : ℝ))^b := by
        dsimp [b]
        rw [Real.rpow_natCast]
        exact one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) m; linarith)
      have hRA : Rρ ≤ A := by
        dsimp [A]
        have : 0 ≤ 8*Real.sqrt d*R*((3 : ℝ)^d+1) := by positivity
        linarith
      exact hdist'.trans (mul_le_mul_of_nonneg_right
        (hRA.trans (le_mul_of_one_le_right (by dsimp [A]; positivity) hp)) (rscale_pos m).le)

/-- The actual sharp fine band after deleting the first `m` scales. -/
def sharpFine (H : ℕ → Space d → Ω → ℝ) (s m : ℕ) (x : Space d) (ω : Ω) : ℝ :=
  H (s+m) x ω-H m x ω

/-- Literal good-outcome clauses for the sharp model. Its coarse discrepancy
is identically zero by the actual band split, so it is not an input. -/
structure SharpShellLabelsAndCoarseBounds (ξ R : ℝ) (c : ℕ → ℝ)
    (H : ℕ → Space d → Ω → ℝ) (s m : ℕ) (t : ℝ) (ω : Ω) : Prop where
  components : S04.BadComponentsSmall
    (fun z => ω ∈ fineShellBad ξ R c (sharpFine H) (fun m => 4*2^m) s m z)
    (largeGapClusterSize d m)
  oscillation : ∀ x ∈ cbox (0 : Space d) (2*R), ∀ y ∈ cbox 0 (2*R),
    ‖x-y‖ ≤ 8*Real.sqrt d*(largeGapClusterSize d m+1)*(R*rscale m) →
      |H m x ω-H m y ω| ≤ t*m

lemma sharpFine_isBandVersion [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (K : NoiseKernel d)
    {H : ℕ → Space d → Ω → ℝ} (hH : IsDyadicRealization K.1 P W H) (s m : ℕ) :
    IsBandVersion P W K.1 ((2 : ℝ)⁻¹^(s+m)) ((2 : ℝ)⁻¹^m) (sharpFine H s m) :=
  isBandVersion_sub_of_realization K.2 hH (Nat.le_add_left m s)

/-- The sharp fine-label marginal is obtained from the actual band scaling
law, preserving the wide source shell `(R,2R)`. -/
theorem measure_sharpFineShellBad_le [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (K : NoiseKernel d)
    {H : ℕ → Space d → Ω → ℝ} (hH : IsDyadicRealization K.1 P W H)
    (ξ R : ℝ) {p : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1) (s m : ℕ) (z : Zd d) :
    P (fineShellBad ξ R (fun n => LQGMetric.lowerQuantile
      (P.map (fun ω => shellCrossing ξ R (H n · ω))) p)
      (sharpFine H) (fun m => 4*2^m) s m z) ≤ p := by
  have hF := sharpFine_isBandVersion K hH s m
  have hscale := map_acrossDist_sim_eq hF
    (isBandVersion_scaled hH (Nat.le_add_left m s)) hH.whiteNoise hH.whiteNoise K.2
    (latPt (R*rscale m) z) (rscale_pos m) (by positivity) ξ 0 (2*R) R
  simp only [smul_zero, add_zero, Nat.add_sub_cancel_right] at hscale
  have hm := measurable_acrossDist hF.continuous hF.measurable ξ
    (latPt (R*rscale m) z) (rscale m*(2*R)) (rscale m*R)
  have hm' := (measurable_acrossDist (hH.band s).continuous (hH.band s).measurable ξ
    0 (2*R) R).const_mul (rscale m)
  let c := LQGMetric.lowerQuantile (P.map (fun ω => shellCrossing ξ R (H s · ω))) p
  have ht := measure_gt_eq_of_map_eq hm hm' hscale (rscale m*c)
  have he : P {ω | acrossDist ξ (sharpFine H s m · ω) (latPt (R*rscale m) z)
      (2*(R*rscale m)) (R*rscale m) < rscale m*c} =
      P {ω | shellCrossing ξ R (H s · ω) < c} := by
    convert ht using 2
    · ext ω
      simp only [mem_ofPred_eq]
      rw [mul_comm R, mul_left_comm 2]
    · ext ω
      change _ ↔ rscale m*shellCrossing ξ R (H s · ω) < rscale m*c
      exact (mul_lt_mul_iff_right₀ (rscale_pos m)).symm
  exact (measure_mono (fun ω hω => hω.2)).trans (he.trans_le
    (measure_lt_lowerQuantile_le P
      (measurable_acrossDist (hH.band s).continuous (hH.band s).measurable ξ 0 (2*R) R) hp0 hp1))

/-- Fine sharp labels are measurable for the actual band restriction to
radius `5R 2^-m`; compact support then yields a fixed product range. -/
theorem sharpFineShellBad_productBound [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (K : NoiseKernel d)
    {H : ℕ → Space d → Ω → ℝ} (hH : IsDyadicRealization K.1 P W H)
    {RK : ℝ} (hRK : ∀ x, RK ≤ ‖x‖ → K.1 x = 0)
    (ξ : ℝ) {R : ℝ} (hR : 1 ≤ R) (c : ℕ → ℝ) (s m : ℕ) :
    ProductBound P (thickenBad (fineShellBad ξ R c (sharpFine H) (fun m => 4*2^m) s m))
      (⌈2*(5+RK)⌉₊ : ℤ) := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hF := sharpFine_isBandVersion K hH s m
  have hFc : ∀ ω, Continuous (sharpFine H s m · ω) := hF.continuous
  apply productBound_of_local K.2 hH.whiteNoise hRK (by positivity) hF
    (mul_pos hRpos (rscale_pos m)) (le_mul_of_one_le_left (rscale_pos m).le hR)
  intro z
  let M := MeasurableSpace.comap (fun ω (x : cbox (latPt (R*rscale m) z)
    (5*(R*rscale m))) => sharpFine H s m x ω) MeasurableSpace.pi
  apply Finset.measurableSet_biUnion
  intro y hy
  by_cases hybox : y ∈ boxF 0 (4*2^m)
  · have hwithin : WithinInf 3 y z := by simpa only [mem_boxF, Nat.cast_ofNat] using hy
    have hsub : cbox (latPt (R*rscale m) y) (2*(R*rscale m)) ⊆
        cbox (latPt (R*rscale m) z) (5*(R*rscale m)) := by
      intro x hx i
      have hc : |(y i : ℝ)-(z i : ℝ)| ≤ 3 := by exact_mod_cast hwithin i
      have hcenter : |latPt (R*rscale m) y i-latPt (R*rscale m) z i| ≤ 3*(R*rscale m) := by
        simp only [HigherDimLFPP.DGZ.latPt_apply, ← mul_sub, abs_mul,
          abs_of_pos (mul_pos hRpos (rscale_pos m))]
        nlinarith [mul_le_mul_of_nonneg_left hc (mul_pos hRpos (rscale_pos m)).le]
      exact (abs_sub_le _ (latPt (R*rscale m) y i) _).trans (by
        have := hx i
        linarith)
    have hmap : Measurable[M] (fun ω (x : cbox (latPt (R*rscale m) y)
        (2*(R*rscale m))) => sharpFine H s m x ω) := measurable_pi_iff.mpr fun x =>
      (measurable_pi_apply (⟨x, hsub x.2⟩ : cbox (latPt (R*rscale m) z)
        (5*(R*rscale m)))).comp (comap_measurable
          (fun ω (x : cbox (latPt (R*rscale m) z) (5*(R*rscale m))) => sharpFine H s m x ω))
    have hdist := measurable_acrossDist_comap hFc ξ (latPt (R*rscale m) y)
      (by have := mul_pos hRpos (rscale_pos m); positivity) (by have := mul_pos hRpos (rscale_pos m); linarith : R*rscale m < 2*(R*rscale m))
    have hdist' : Measurable[M] (fun ω => acrossDist ξ (sharpFine H s m · ω)
      (latPt (R*rscale m) y) (2*(R*rscale m)) (R*rscale m)) :=
        hdist.mono hmap.comap_le le_rfl
    change MeasurableSet[M] {ω | y ∈ boxF 0 (4*2^m) ∧
      acrossDist ξ (sharpFine H s m · ω) (latPt (R*rscale m) y)
        (2*(R*rscale m)) (R*rscale m) < rscale m*c s}
    simp only [hybox, true_and]
    exact measurableSet_lt hdist' measurable_const
  · change MeasurableSet[M] {ω | y ∈ boxF 0 (4*2^m) ∧ _}
    simp only [hybox, false_and, ofPred_false, MeasurableSet.empty]

/-- The sharp model's actual fine-label event, using only sharp-band
scaling/locality and the already proved Peierls theorem. -/
theorem sharpFineShell_good_event [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (K : NoiseKernel d)
    {H : ℕ → Space d → Ω → ℝ} (hH : IsDyadicRealization K.1 P W H)
    {RK : ℝ} (hRK : ∀ x, RK ≤ ‖x‖ → K.1 x = 0)
    (ξ : ℝ) {R : ℝ} (hR : 1 ≤ R)
    {p θ : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p ≤ θ^((⌈2*(5+RK)⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹) (s m : ℕ) :
    ∃ E : Set Ω, MeasurableSet E ∧
      P Eᶜ ≤ (2*((4*2^m : ℕ) : ℝ≥0∞)+1)^d * 2⁻¹^((m+1)^2) ∧
      ∀ ω ∈ E, S04.BadComponentsSmall
        (fun z => ω ∈ fineShellBad ξ R (fun n => LQGMetric.lowerQuantile
          (P.map (fun ω => shellCrossing ξ R (H n · ω))) p)
          (sharpFine H) (fun m => 4*2^m) s m z) (largeGapClusterSize d m) := by
  let c : ℕ → ℝ := fun n => LQGMetric.lowerQuantile
    (P.map (fun ω => shellCrossing ξ R (H n · ω))) p
  let closed := fineShellBad ξ R c (sharpFine H) (fun m => 4*2^m) s m
  let E := {ω | S04.BadComponentsSmall (fun z => ω ∈ closed z) ((2*(m+1)^2+1)^d)}
  have hF := sharpFine_isBandVersion K hH s m
  have hm : ∀ z, MeasurableSet (closed z) :=
    measurableSet_fineShellBad ξ R c (sharpFine H) _ s m hF.continuous hF.measurable
  have hmem : ∀ z, P (closed z) ≤ p := measure_sharpFineShellBad_le K hH ξ R hp0 hp1 s m
  have hevent : MeasurableSet E := measurableSet_badComponentsSmall hm
    (fun z hz => fineShellBad_exterior ξ R c (sharpFine H) _ s m hz)
  have htail := measure_badComponentsSmall_compl_le P (N := 4*2^m) (D := (m+1)^2)
    (fun z ω hz => hz.1) (measure_thickenBad_le P hmem)
    (sharpFineShellBad_productBound K hH hRK ξ hR c s m) hθ1 hpSmall hθ
  exact ⟨E, hevent, htail, fun ω hω =>
    badComponentsSmall_mono hω (cluster_count_le_largeGapClusterSize m)⟩

/-- SV-07.2 in the sharp model, using the actual deleted-scale sharp band.
The coarse field is exactly `H_m`, so its discrepancy from `H_m` is zero. -/
theorem sharp_largeGap_good_event [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (K : NoiseKernel d)
    {H : ℕ → Space d → Ω → ℝ} (hH : IsDyadicRealization K.1 P W H)
    {RK : ℝ} (hRK : ∀ x, RK ≤ ‖x‖ → K.1 x = 0)
    (hOscInput : E21PolynomialOscillationInput P H)
    (ξ : ℝ) {R : ℝ} (hR : 1 ≤ R)
    {p θ : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p ≤ θ^((⌈2*(5+RK)⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹) {t : ℝ} (ht : 0 < t) :
    ∃ (err : ℕ → ℝ) (m0 : ℕ), Tendsto err atTop (nhds 0) ∧
      ∀ s m : ℕ, m0 ≤ m → ∃ E : Set Ω, MeasurableSet E ∧ P.real Eᶜ ≤ err m ∧
        ∀ ω ∈ E, SharpShellLabelsAndCoarseBounds ξ R
          (fun n => LQGMetric.lowerQuantile (P.map (fun ω => shellCrossing ξ R (H n · ω))) p)
          H s m t ω := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  let A : ℝ := 8*Real.sqrt d*R*((3 : ℝ)^d+1)+1
  let b : ℝ := (2*d : ℕ)
  obtain ⟨C, c, hC, hc, mO, hO⟩ := hOscInput (2*R) A b
    (by positivity) (by dsimp [A]; positivity) (by positivity) t ht
  obtain ⟨mP, hmP⟩ := eventually_atTop.mp (eventually_peierls_largeGap_le (d := d))
  let err : ℕ → ℝ := fun m => Real.exp (-(m : ℝ))+C*Real.exp (-(c/2)*(m : ℝ))
  have herr : Tendsto err atTop (nhds 0) := by
    convert (exponential_nat_tendsto_zero (c := 1) (by norm_num)).add
      ((exponential_nat_tendsto_zero (c := c/2) (by positivity)).const_mul C) using 1 <;> simp [err]
  refine ⟨err, max 1 (max mO mP), herr, fun s m hm => ?_⟩
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
  have hmO : mO ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hmP' : mP ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  obtain ⟨G, hG, hGprob, hGgood⟩ := sharpFineShell_good_event K hH hRK ξ hR
    hp0 hp1 hθ1 hpSmall hθ s m
  let O : Set Ω := {ω | ∃ x ∈ cbox (0 : Space d) (2*R), ∃ y ∈ cbox 0 (2*R),
    ‖x-y‖ ≤ A*(1+(m : ℝ))^b*rscale m ∧ t*m < |H m x ω-H m y ω|}
  have hOm : MeasurableSet O := (hO m hmO).1
  have hOprob : P O ≤ ENNReal.ofReal (C*Real.exp (-(c/2)*(m : ℝ))) :=
    (hO m hmO).2.trans (ENNReal.ofReal_le_ofReal (coarse_error_le_exponential hC.le hc hm1))
  let E := G ∩ Oᶜ
  have hEprob : P Eᶜ ≤ ENNReal.ofReal (err m) := by
    calc
      _ ≤ P Gᶜ+P O := (measure_mono (show Eᶜ ⊆ Gᶜ ∪ O by
        intro ω; simp only [E, mem_compl_iff, mem_inter_iff, mem_union]; tauto)).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (Real.exp (-(m : ℝ)))+
          ENNReal.ofReal (C*Real.exp (-(c/2)*(m : ℝ))) :=
        add_le_add (hGprob.trans (hmP m hmP')) hOprob
      _ = _ := by rw [← ENNReal.ofReal_add (Real.exp_pos _).le
        (mul_nonneg hC.le (Real.exp_pos _).le)]
  refine ⟨E, hG.inter hOm.compl,
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hEprob |>.trans_eq
      (ENNReal.toReal_ofReal (by dsimp [err]; positivity)), fun ω hω => ?_⟩
  refine ⟨hGgood ω hω.1, fun x hx y hy hxy => ?_⟩
  apply le_of_not_gt
  intro hg
  apply hω.2
  refine ⟨x, hx, y, hy, ?_, hg⟩
  exact hxy.trans (by simpa only [add_zero] using polynomial_osc_radius_le hRpos (Rρ := 0) le_rfl m)

end S07
end PositiveQMetric

#print axioms PositiveQMetric.S07.measure_badComponentsSmall_compl_le

#print axioms PositiveQMetric.S07.largeGap_good_event

#print axioms PositiveQMetric.S07.fineShell_good_event

#print axioms PositiveQMetric.S07.fineShellBad_productBound

#print axioms PositiveQMetric.S07.sharp_largeGap_good_event
#print axioms PositiveQMetric.S07.sharpFineShell_good_event
#print axioms PositiveQMetric.S07.sharpFineShellBad_productBound
