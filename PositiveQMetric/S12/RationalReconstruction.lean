import PositiveQMetric.S12.IntrinsicLowerSemicontinuity
import PositiveQMetric.S12.EnvelopeRegularization

/-!
# Rational reconstruction of actual intrinsic distances

SV-12.4, Proposition 12.11 and display (12.6), paper pp. 45–46,
text lines 2410–2446. All infima take values in `ENNReal`, including
empty infima and singular endpoints. The diagonal uses rational diagonal
approximations and needs no nonsingularity assumption.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped ENNReal

namespace PositiveQMetric

/-- The countable rational endpoint index inside a specified open domain. -/
abbrev RationalIn {d : ℕ} (U : Set (Space d)) :=
  {p : Fin d → ℚ // HigherDimLFPP.ratPt p ∈ U}

/-- The relative rational lower envelope with the dyadic radii of (12.6). -/
def rationalEnvelope {d : ℕ} (U : Set (Space d)) (f : U × U → ℝ≥0∞)
    (z : U × U) : ℝ≥0∞ :=
  ⨆ m : ℕ, ⨅ p : RationalIn U, ⨅ q : RationalIn U,
    ⨅ (_ : dist (z.1 : Space d) (HigherDimLFPP.ratPt p) < (2⁻¹ : ℝ) ^ m),
    ⨅ (_ : dist (z.2 : Space d) (HigherDimLFPP.ratPt q) < (2⁻¹ : ℝ) ^ m),
      f (⟨HigherDimLFPP.ratPt p, p.2⟩, ⟨HigherDimLFPP.ratPt q, q.2⟩)

/-- A lower-semicontinuous function lies below the lower envelope of its
restriction to any index family, whether or not that family is dense. -/
theorem lowerSemicontinuous_le_arrayLowerEnvelope
    {I X : Type*} [MetricSpace X] (q : I → X) {f : X → ℝ≥0∞}
    (hf : LowerSemicontinuous f) (z : X) :
    f z ≤ S12.arrayLowerEnvelope q (f ∘ q) z := by
  apply le_of_forall_lt_imp_le_of_dense
  intro b hb
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hf z b hb)
  apply le_iSup₂_of_le r hr
  apply le_iInf₂
  intro i hi
  exact (hball (by simpa only [mem_ball, dist_comm] using hi)).le

/-- The generic lower envelope already implemented for the Borel step has
exactly the coordinatewise dyadic formula in (12.6). -/
theorem rationalEnvelope_eq_arrayLowerEnvelope {d : ℕ} (U : Set (Space d))
    (f : U × U → ℝ≥0∞) (z : U × U) :
    rationalEnvelope U f z = S12.arrayLowerEnvelope
      (fun pq : RationalIn U × RationalIn U =>
        ((⟨HigherDimLFPP.ratPt pq.1, pq.1.2⟩,
         ⟨HigherDimLFPP.ratPt pq.2, pq.2.2⟩) : U × U))
      (fun pq => f (⟨HigherDimLFPP.ratPt pq.1, pq.1.2⟩,
        ⟨HigherDimLFPP.ratPt pq.2, pq.2.2⟩)) z := by
  rw [S12.arrayLowerEnvelope_eq_dyadic]
  simp only [rationalEnvelope, iInf_prod, Prod.dist_eq, Subtype.dist_eq, max_lt_iff,
    iInf_and]

/-- Local intrinsic rational density supplies the reverse envelope bound,
including singular diagonal points. -/
theorem rationalEnvelope_intrinsic_le {d : ℕ} (D : ExtMetric (Space d))
    (hdensity : LocalIntrinsicRationalDensityInput D)
    {U : Set (Space d)} (hU : IsOpen U) (z : U × U) :
    rationalEnvelope U (D.internal U) z ≤ D.internal U z := by
  apply iSup_le
  intro m
  let r : ℝ := (2⁻¹ : ℝ) ^ m
  have hr : 0 < r := pow_pos (by norm_num) m
  by_cases hxy : z.1 = z.2
  · obtain ⟨p, hpU, hpx⟩ := HigherDimLFPP.denseRange_ratPt.exists_mem_open
      (hU.inter isOpen_ball) ⟨z.1, z.1.2, mem_ball_self hr⟩
    have hxp : dist (z.1 : Space d) (HigherDimLFPP.ratPt p) < r := by
      simpa only [mem_ball, dist_comm] using hpx
    have hyp : dist (z.2 : Space d) (HigherDimLFPP.ratPt p) < r := hxy ▸ hxp
    exact (iInf_le_of_le (⟨p, hpU⟩ : RationalIn U) <|
      iInf_le_of_le (⟨p, hpU⟩ : RationalIn U) <|
      iInf_le_of_le hxp <| iInf_le_of_le hyp <|
      (D.internal_self U ⟨HigherDimLFPP.ratPt p, hpU⟩).le).trans bot_le
  by_cases hfin : D.internal U z = ⊤
  · exact hfin ▸ le_top
  have hfin' : D.internal U z < ⊤ := lt_top_iff_ne_top.mpr hfin
  have hne : (z.1 : Space d) ≠ z.2 := fun he => hxy (Subtype.ext he)
  have hx : D.Nonsingular z.1 := ⟨z.2, Ne.symm hne,
    (D.le_internal U z).trans_lt hfin'⟩
  have hy : D.Nonsingular z.2 := ⟨z.1, hne, by
    rw [ExtMetric.FiniteDist, D.comm]
    exact (D.le_internal U z).trans_lt hfin'⟩
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  let η : ℝ := (ε : ℝ) / 2
  have hη : 0 < η := div_pos (by exact_mod_cast hε) (by norm_num)
  obtain ⟨p, hp, hxp⟩ := hdensity (U ∩ ball (z.1 : Space d) r)
    (hU.inter isOpen_ball) z.1 ⟨z.1.2, mem_ball_self hr⟩ hx η hη
  obtain ⟨q, hq, hyq⟩ := hdensity (U ∩ ball (z.2 : Space d) r)
    (hU.inter isOpen_ball) z.2 ⟨z.2.2, mem_ball_self hr⟩ hy η hη
  have hpdist : dist (z.1 : Space d) (HigherDimLFPP.ratPt p) < r := by
    simpa only [mem_ball, dist_comm] using hp.2
  have hqdist : dist (z.2 : Space d) (HigherDimLFPP.ratPt q) < r := by
    simpa only [mem_ball, dist_comm] using hq.2
  have hpx : D.internal U (⟨HigherDimLFPP.ratPt p, hp.1⟩, z.1) ≤ ENNReal.ofReal η := by
    rw [D.internal_comm]
    exact (D.internal_anti inter_subset_left _ _).trans hxp.le
  have hyq' : D.internal U (z.2, ⟨HigherDimLFPP.ratPt q, hq.1⟩) ≤ ENNReal.ofReal η :=
    (D.internal_anti inter_subset_left _ _).trans hyq.le
  apply (iInf_le_of_le (⟨p, hp.1⟩ : RationalIn U) <|
    iInf_le_of_le (⟨q, hq.1⟩ : RationalIn U) <|
    iInf_le_of_le hpdist <| iInf_le_of_le hqdist le_rfl).trans
  calc
    D.internal U (⟨HigherDimLFPP.ratPt p, hp.1⟩,
        ⟨HigherDimLFPP.ratPt q, hq.1⟩) ≤
        D.internal U (⟨HigherDimLFPP.ratPt p, hp.1⟩, z.1) +
          (D.internal U (z.1, z.2) +
            D.internal U (z.2, ⟨HigherDimLFPP.ratPt q, hq.1⟩)) :=
      (D.internal_triangle U _ z.1 _).trans
        (add_le_add le_rfl (D.internal_triangle U z.1 z.2 _))
    _ ≤ ENNReal.ofReal η + (D.internal U z + ENNReal.ofReal η) :=
      add_le_add hpx (add_le_add le_rfl hyq')
    _ = D.internal U z + ε := by
      rw [add_left_comm, ← ENNReal.ofReal_add hη.le hη.le]
      have he : η + η = (ε : ℝ) := by dsimp [η]; ring
      rw [he, ENNReal.ofReal_coe_nnreal]

/-- Deterministic reconstruction helper for any metric whose actual
intrinsic distance is relatively lower semicontinuous and has local
intrinsic rational density. -/
theorem intrinsic_eq_rationalEnvelope_of_lowerSemicontinuous {d : ℕ}
    (D : ExtMetric (Space d)) (hdensity : LocalIntrinsicRationalDensityInput D)
    {U : Set (Space d)} (hU : IsOpen U) (hLSC : LowerSemicontinuous (D.internal U))
    (z : U × U) : D.internal U z = rationalEnvelope U (D.internal U) z := by
  apply le_antisymm
  · rw [rationalEnvelope_eq_arrayLowerEnvelope]
    exact lowerSemicontinuous_le_arrayLowerEnvelope _ hLSC z
  · exact rationalEnvelope_intrinsic_le D hdensity hU z

/-- SV-12.4, (12.6): every actual intrinsic coordinate is reconstructed from
the countable rational endpoint array, on the same event for every open `U`. -/
theorem intrinsic_eq_rationalEnvelope {d : ℕ} (D : LSCMetric (Space d))
    (hbounded : MetricBallsBoundedInput D.toExtMetric)
    (hgerm : BoundedPathGermAccessInput D.toExtMetric)
    (hdensity : LocalIntrinsicRationalDensityInput D.toExtMetric)
    {U : Set (Space d)} (hU : IsOpen U) (z : U × U) :
    D.toExtMetric.internal U z = rationalEnvelope U (D.toExtMetric.internal U) z :=
  intrinsic_eq_rationalEnvelope_of_lowerSemicontinuous D.toExtMetric hdensity hU
    (lowerSemicontinuous_intrinsic D hbounded hgerm hU) z

end PositiveQMetric

#print axioms PositiveQMetric.intrinsic_eq_rationalEnvelope_of_lowerSemicontinuous
#print axioms PositiveQMetric.intrinsic_eq_rationalEnvelope
