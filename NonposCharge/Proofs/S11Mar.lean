import NonposCharge.Proofs.S11MarA
import NonposCharge.Proofs.S11ProfErgodic
import NonposCharge.Proofs.S09CertLow
import NonposCharge.Checks.S02
import NonposCharge.Checks.S10

/-!
# Lemma 11.4 (`lem:marks`): marks are everywhere

`marks_everywhere` is the statement of the text.

By (S3) a mark in the cube of side `2 · 2^{-j}` about a dyadic point has under `P_ω` the probability `markProb A (θ^j ω)` (`law_mark`). In place of a sequence of cubes with different scales and the Borel-Cantelli lemma,
the proof takes `m` cubes of one scale `j` in `U`: by (S4) there is no mark in them with probability at most `(1 - ε)^m`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

theorem affE_image_obox (r : PosReal) (z : Space d) : affE r z '' obox 0 1 = obox z r := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    have h := hx i
    rw [PiLp.zero_apply, sub_zero] at h
    rw [affE_coord, add_sub_cancel_left, abs_mul, abs_of_pos r.2]
    exact mul_lt_of_lt_one_right r.2 h
  · intro hy
    refine ⟨(affE r z).symm y, fun i => ?_, (affE r z).apply_symm_apply y⟩
    have h : (affE r z).symm y i = (r : ℝ)⁻¹ * (y i - z i) := rfl
    rw [PiLp.zero_apply, sub_zero, h, abs_mul, abs_of_pos (inv_pos.2 r.2), inv_mul_lt_iff₀ r.2, mul_one]
    exact hy i

/-- For almost every outcome `HasMark` is the Borel event `markSet`, for all open sets. -/
theorem ae_hasMark_iff [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {O : Type*} {A : ScaleData d O} (hA : IsScaleFamily K ξ A) (ω : O) :
    ∀ᵐ p ∂A.law ω, ∀ U : Set (Space d), IsOpen U → (HasMark p.2.1 p.2.2 U ↔ p.2 ∈ markSet U) := by
  filter_upwards [hA.regular ω] with p hp U hU
  exact hasMark_iff hp.1 hp.2 hU

/-- `p_ω`, the probability of a mark in `C°_1`. -/
def markProb {O : Type*} (A : ScaleData d O) (ω : O) : ℝ≥0∞ := A.law ω {p | p.2 ∈ markSet (obox 0 1)}

section Family

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {O : Type*} {A : ScaleData d O}

theorem continuous_weight {ω : O} (V : A.Field K ω) (ξ : ℝ) (j : ℕ) (p : Triple d) :
    Continuous fun x => Real.exp (-ξ * V.1.H 0 j x p) :=
  Real.continuous_exp.comp (continuous_const.mul (V.1.continuous_H (Nat.cast_nonneg j) p))

/-- (S3) for marks. -/
theorem law_mark (hA : IsScaleFamily K ξ A) (ω : O) {j : ℕ} (hk : A.kE j ω = A.kD j ω) {z : Space d} (hz : IsDyadic z) :
    A.law ω {p | p.2 ∈ markSet (obox z ((2 : ℝ) ^ (-(j : ℝ))))} = markProb A (A.shift^[j] ω) := by
  obtain ⟨V⟩ := hA.nonempty_field ω
  have := hA.isProbabilityMeasure ω
  have h3 := (hA.scaling ω V j z hz).2
  set X : Triple d → LowNoise d × ExtMetric (Space d) × ExtMetric (Space d) := fun p =>
    (zoomNoise z j p.1, zoomMet ξ (A.kD j ω) (fun x => V.1.H 0 j x p) z j p.2.1,
      zoomMet ξ (A.kE j ω) (fun x => V.1.H 0 j x p) z j p.2.2) with hX
  change (A.law ω).map X = (A.law (A.shift^[j] ω)).map fun p => (lowNoise p.1, p.2) at h3
  have hXm : AEMeasurable X (A.law ω) := by
    by_contra hn
    rw [Measure.map_of_not_aemeasurable_of_ne_zero hn (IsProbabilityMeasure.ne_zero _)] at h3
    exact map_lowNoise_ne_dirac (hA.noise _) _ h3.symm
  have hM : MeasurableSet {t : LowNoise d × ExtMetric (Space d) × ExtMetric (Space d) | t.2 ∈ markSet (obox 0 1)} :=
    measurable_snd (measurableSet_markSet _)
  have h4 : A.law ω {p | (X p).2 ∈ markSet (obox 0 1)} = markProb A (A.shift^[j] ω) := by
    have h5 := congrArg (fun μ => μ {t | t.2 ∈ markSet (obox 0 1)}) h3
    simp only [Measure.map_apply_of_aemeasurable hXm hM, Measure.map_apply measurable_lowNoise hM] at h5
    exact h5
  rw [← h4]
  refine measure_congr ?_
  filter_upwards [hA.regular ω] with p hp
  refine propext ?_
  have hw := continuous_weight V ξ j p
  have hpos : ∀ x, 0 < Real.exp (-ξ * V.1.H 0 j x p) := fun _ => Real.exp_pos _
  change p.2 ∈ markSet _ ↔ (X p).2 ∈ markSet _
  have h1 := hasMark_iff (affMet_isLocallyRegular (weylMet_isLocallyRegular hp.1 hw hpos) (twoPow (j : ℝ) * (A.kD j ω)⁻¹) (twoPow (-(j : ℝ))) z)
    (affMet_isLocallyRegular (weylMet_isLocallyRegular hp.2 hw hpos) (twoPow (j : ℝ) * (A.kD j ω)⁻¹) (twoPow (-(j : ℝ))) z)
    (HigherDimLFPP.DGZ.isOpen_obox (0 : Space d) 1)
  rw [hasMark_affMet_iff, affE_image_obox, hasMark_weylMet_iff hp.1 hp.2 hw hpos,
    hasMark_iff hp.1 hp.2 (HigherDimLFPP.DGZ.isOpen_obox _ _)] at h1
  simp only [hX, zoomMet, hk]
  exact h1

/-- (S4) for marks: `m` cubes of side `2 · 2^{-j}` whose noise boxes are disjoint. -/
theorem prob_noMark_le (hA : IsScaleFamily K ξ A) (ω : O) {j : ℕ} (hk : A.kE j ω = A.kD j ω) {ε : ℝ≥0∞}
    (hε : ε ≤ markProb A (A.shift^[j] ω)) {R : ℝ} (hR : IsKernelRadius K R) {m : ℕ} {z : Fin m → Space d} (hz : ∀ i, IsDyadic (z i))
    (hsep : Pairwise fun i i' => Disjoint (noiseBox (obox (z i) ((2 : ℝ) ^ (-(j : ℝ)))) (R * (2 : ℝ) ^ (-(j : ℝ))) 0 ((2 : ℝ) ^ (-(j : ℝ))))
      (noiseBox (obox (z i') ((2 : ℝ) ^ (-(j : ℝ)))) (R * (2 : ℝ) ^ (-(j : ℝ))) 0 ((2 : ℝ) ^ (-(j : ℝ))))) :
    A.law ω {p | ∀ i, p.2 ∉ markSet (obox (z i) ((2 : ℝ) ^ (-(j : ℝ))))} ≤ (1 - ε) ^ m := by
  obtain ⟨V⟩ := hA.nonempty_field ω
  have := hA.isProbabilityMeasure ω
  set r : ℝ := (2 : ℝ) ^ (-(j : ℝ))
  set f : Triple d → ExtMetric (Space d) := fun p => weylMet p.2.1 fun x => Real.exp (-ξ * V.1.H 0 j x p) with hf
  set g : Triple d → ExtMetric (Space d) := fun p => weylMet p.2.2 fun x => Real.exp (-ξ * V.1.H 0 j x p) with hg
  have hae : ∀ i, (fun p => p ∈ {p : Triple d | (f p, g p) ∈ markSet (obox (z i) r)}ᶜ) =ᵐ[A.law ω]
      fun p => p ∈ {p : Triple d | p.2 ∈ markSet (obox (z i) r)}ᶜ := fun i => by
    filter_upwards [hA.regular ω] with p hp
    have hw := continuous_weight V ξ j p
    have hpos : ∀ x, 0 < Real.exp (-ξ * V.1.H 0 j x p) := fun _ => Real.exp_pos _
    have hU := HigherDimLFPP.DGZ.isOpen_obox (z i) r
    refine propext (not_congr ?_)
    exact (hasMark_iff (weylMet_isLocallyRegular hp.1 hw hpos) (weylMet_isLocallyRegular hp.2 hw hpos) hU).symm.trans
      ((hasMark_weylMet_iff hp.1 hp.2 hw hpos _).trans (hasMark_iff hp.1 hp.2 hU))
  have hind := (hA.local_indep ω V R hR m (fun i => obox (z i) r) (fun _ => j)
    (fun i => ⟨HigherDimLFPP.DGZ.isOpen_obox _ _, (HigherDimLQGMetric.DGZ.isCompact_cbox (z i) r).isBounded.subset (HigherDimLFPP.DGZ.obox_subset_cbox _ _)⟩)
    hsep).precomp (Option.some_injective (Fin m))
  have hprod := hind.meas_iInter (s := fun i => {p : Triple d | (f p, g p) ∈ markSet (obox (z i) r)}ᶜ) fun i => by
    refine MeasurableSet.compl ?_
    refine @measurableSet_mark d _ (_) f g (obox (z i) r) (fun F hF => ?_) fun F hF => ?_
    · refine (comap_measurable _).mono ?_ le_rfl
      exact le_sup_of_le_right (le_iSup₂_of_le F hF le_sup_left)
    · refine (comap_measurable _).mono ?_ le_rfl
      exact le_sup_of_le_right (le_iSup₂_of_le F hF le_sup_right)
  have hle : A.law ω {p | ∀ i, p.2 ∉ markSet (obox (z i) r)} =
      A.law ω (⋂ i, {p : Triple d | (f p, g p) ∈ markSet (obox (z i) r)}ᶜ) := by
    refine measure_congr ?_
    filter_upwards [ae_all_iff.2 hae] with p hp
    refine propext ?_
    rw [mem_iInter]
    exact forall_congr' fun i => (hp i).symm.to_iff
  rw [hle, hprod]
  refine (Finset.prod_le_prod (g := fun _ => 1 - ε) fun i _ => ?_).trans (by simp)
  have hm : MeasurableSet {p : Triple d | p.2 ∈ markSet (obox (z i) r)} := measurable_snd (measurableSet_markSet _)
  rw [measure_congr (hae i), prob_compl_eq_one_sub hm, law_mark hA ω hk (hz i)]
  exact tsub_le_tsub_left hε 1

/-- `m` dyadic points close to `x` with separated cubes. -/
theorem exists_centers {R : ℝ} {U : Set (Space d)} (hU : IsOpen U) {x : Space d} (hx : x ∈ U) (m : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∃ z : Fin m → Space d, (∀ i, IsDyadic (z i)) ∧ (∀ i, obox (z i) ((2 : ℝ) ^ (-(j : ℝ))) ⊆ U) ∧
      Pairwise fun i i' => Disjoint (noiseBox (obox (z i) ((2 : ℝ) ^ (-(j : ℝ)))) (R * (2 : ℝ) ^ (-(j : ℝ))) 0 ((2 : ℝ) ^ (-(j : ℝ))))
        (noiseBox (obox (z i') ((2 : ℝ) ^ (-(j : ℝ)))) (R * (2 : ℝ) ^ (-(j : ℝ))) 0 ((2 : ℝ) ^ (-(j : ℝ)))) := by
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨ϱ, hϱ, hbox⟩ := exists_obox_sub (d := d) hη
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * (1 + R))
  have hlim : Tendsto (fun j : ℕ => (2 : ℝ) ^ (-(j : ℝ)) * (2 + N * m)) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_const (2 + (N : ℝ) * m)
    rw [zero_mul] at h
    refine h.congr fun j => ?_
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  filter_upwards [hlim.eventually (gt_mem_nhds hϱ)] with j hj
  set r : ℝ := (2 : ℝ) ^ (-(j : ℝ)) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  let n : Fin m → Zd d := fun i k => ⌊r⁻¹ * x k⌋ + N * (i : ℕ)
  have hcoord : ∀ i k, latPt r (n i) k = r * (⌊r⁻¹ * x k⌋ + N * (i : ℕ)) := fun i k => by
    rw [HigherDimLFPP.DGZ.latPt_apply]; push_cast [n]; rfl
  refine ⟨fun i => latPt r (n i), fun i => ⟨j, n i, rfl⟩, fun i y hy => hball (hbox x y fun k => ?_), fun i i' hii => ?_⟩
  · have h1 := hy k
    rw [hcoord] at h1
    have h2 := Int.floor_le (r⁻¹ * x k)
    have h3 := Int.lt_floor_add_one (r⁻¹ * x k)
    have h4 : r * (r⁻¹ * x k) = x k := mul_inv_cancel_left₀ hr0.ne' _
    have h5 : ((i : ℕ) : ℝ) ≤ m := by exact_mod_cast i.2.le
    have h6 : (N : ℝ) * (i : ℕ) ≤ N * m := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg N)
    have h7 : (0 : ℝ) ≤ N * (i : ℕ) := by positivity
    have h8 := mul_le_mul_of_nonneg_left h2 hr0.le
    have h9 := mul_lt_mul_of_pos_left h3 hr0
    have h10 := mul_le_mul_of_nonneg_left h6 hr0.le
    have h11 := mul_nonneg hr0.le h7
    have h12 : 0 ≤ r * (N * m) := h11.trans h10
    rw [abs_lt] at h1 ⊢
    constructor <;> nlinarith [h1.1, h1.2]
  · refine disjoint_left.2 ?_
    rintro ⟨u, y⟩ ⟨-, hy⟩ ⟨-, hy'⟩
    obtain ⟨a, ha, v, hv, hav⟩ := hy
    obtain ⟨a', ha', v', hv', hav'⟩ := hy'
    have h0 : a 0 + v 0 = a' 0 + v' 0 := by
      have h := congrArg (fun t : Space d => t 0) (hav.trans hav'.symm)
      simpa using h
    have h1 := ha 0
    have h2 := ha' 0
    rw [hcoord] at h1 h2
    have h3 := (PiLp.norm_apply_le v 0).trans (mem_closedBall_zero_iff.1 hv)
    have h4 := (PiLp.norm_apply_le v' 0).trans (mem_closedBall_zero_iff.1 hv')
    rw [Real.norm_eq_abs, abs_le] at h3 h4
    rw [abs_lt] at h1 h2
    have h5 : r * (2 * (1 + R)) ≤ r * N := mul_le_mul_of_nonneg_left hN hr0.le
    have hrN : 0 ≤ r * N := by positivity
    rcases lt_or_gt_of_ne (fun h => hii (Fin.ext h) : (i : ℕ) ≠ i') with h | h
    · have h6 : ((i : ℕ) : ℝ) + 1 ≤ (i' : ℕ) := by exact_mod_cast h
      have h7 := mul_le_mul_of_nonneg_left h6 hrN
      nlinarith
    · have h6 : ((i' : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
      have h7 := mul_le_mul_of_nonneg_left h6 hrN
      nlinarith

/-- If `p_{θ^j ω} ≥ ε > 0` for infinitely many `j`, then a given open set contains a mark almost surely. -/
theorem ae_mark (hA : IsScaleFamily K ξ A) (ω : O) (hk : ∀ j, A.kE j ω = A.kD j ω) {ε : ℝ≥0∞} (hε : 0 < ε)
    (hfreq : ∃ᶠ j : ℕ in atTop, ε ≤ markProb A (A.shift^[j] ω)) {U : Set (Space d)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∀ᵐ p ∂A.law ω, HasMark p.2.1 p.2.2 U := by
  obtain ⟨R, hR⟩ := exists_isKernelRadius K
  obtain ⟨x, hx⟩ := hne
  have hbound : ∀ m : ℕ, A.law ω {p | ¬ HasMark p.2.1 p.2.2 U} ≤ (1 - ε) ^ m := fun m => by
    obtain ⟨j, hj, z, hz, hzU, hsep⟩ := (hfreq.and_eventually (exists_centers (R := R) hU hx m)).exists
    refine (measure_mono_ae ?_).trans (prob_noMark_le hA ω (hk j) hj hR hz hsep)
    filter_upwards [ae_hasMark_iff hA ω] with p hp hno i hi
    exact hno (HasMark_mono (hzU i) ((hp _ (HigherDimLFPP.DGZ.isOpen_obox _ _)).2 hi))
  have hlim := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hε.ne')
  exact le_antisymm (ge_of_tendsto' hlim hbound) zero_le

theorem markProb_pos (hA : IsScaleFamily K ξ A) (ω : O) (hk : ∀ j, A.kE j ω = A.kD j ω) (hle : ∀ᵐ p ∂A.law ω, LeMul 1 p)
    (hne : 0 < A.law ω {p | p.2.1 ≠ p.2.2}) : 0 < markProb A ω := by
  by_contra! h0
  refine hne.ne' ?_
  have hz : ∀ z : Zd d, ∀ᵐ p ∂A.law ω, p.2 ∉ markSet (obox (latPt 1 z) 1) := fun z => by
    have h := law_mark hA ω (hk 0) (z := latPt 1 z) ⟨0, z, by simp⟩
    rw [show ((2 : ℝ) ^ (-((0 : ℕ) : ℝ))) = 1 by simp] at h
    exact measure_eq_zero_iff_ae_notMem.1 (h.trans (le_antisymm h0 zero_le))
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [ae_all_iff.2 hz, hA.regular ω, hle] with p hp hreg hle hneq
  obtain ⟨z, hm⟩ := exists_mark_cube hreg.2 (hasMark_univ hreg.2 (fun x y => by simpa using hle x y) hneq)
  exact hp z ((hasMark_iff hreg.1 hreg.2 (HigherDimLFPP.DGZ.isOpen_obox _ _)).1 hm)

end Family

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {O : Type*} [MeasurableSpace O] {A : ScaleData d O} {Pi : Measure O}

set_option linter.unusedVariables false in
/-- **Lemma 11.4** (`lem:marks`), marks are everywhere, under the assumption (11.1). The assumptions `3 ≤ d`, `0 < ξ` and `charge K ξ ≤ 0` are not used. -/
theorem marks_everywhere (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (hS : IsScaleSystem K ξ A Pi) (hN : IsNormalized A Pi)
    (hne : IsUnequal A Pi) :
    ∀ᵐ ω ∂Pi, ∀ᵐ p ∂A.law ω, ∀ U : Set (Space d), IsOpen U → U.Nonempty → HasMark p.2.1 p.2.2 U := by
  have := hS.probability
  have hA := hS.toIsScaleFamily
  have hm : Measurable (markProb A) :=
    (Measure.measurable_coe (measurable_snd (measurableSet_markSet (obox (0 : Space d) 1)))).comp hS.measurable_law
  have hrec : ∀ᵐ ω ∂Pi, ∀ n : ℕ, ((n : ℝ≥0∞) + 1)⁻¹ ≤ markProb A ω → ∃ᶠ j : ℕ in atTop, ((n : ℝ≥0∞) + 1)⁻¹ ≤ markProb A (A.shift^[j] ω) :=
    ae_all_iff.2 fun n => (two_ergodic_facts Pi hS.invariant (measurableSet_le measurable_const hm)).2
  filter_upwards [hN, hne, hrec] with ω hω hneω hrecω
  have hpos := markProb_pos hA ω hω.1 hω.2.1 hneω
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hpos.ne'
  have hn' : ((n : ℝ≥0∞) + 1)⁻¹ ≤ markProb A ω := (ENNReal.inv_le_inv.2 le_self_add).trans hn.le
  have hall : ∀ᵐ p ∂A.law ω, ∀ U ∈ countableBasis (Space d), HasMark p.2.1 p.2.2 U :=
    (ae_ball_iff (countable_countableBasis _)).2 fun U hU =>
      ae_mark hA ω hω.1 (ENNReal.inv_pos.2 (by finiteness)) (hrecω n hn') (isOpen_of_mem_countableBasis hU) (nonempty_of_mem_countableBasis hU)
  filter_upwards [hall] with p hp U hU hUne
  obtain ⟨x, hx⟩ := hUne
  obtain ⟨W, hW, -, hWU⟩ := (isBasis_countableBasis (Space d)).exists_subset_of_mem_open hx hU
  exact HasMark_mono hWU (hp W hW)

end NonposCharge.Proofs
