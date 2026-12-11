import PositiveQMetric.S13.Cubical
import PositiveQMetric.Assembly.Vocab
import HigherDimLQGMetric.DGZ.NondegShellConn
import HigherDimLQGMetric.Field.LGFPlusCont
import HigherDimLQGMetric.LGF.Invariance
import Mathlib.Probability.IdentDistrib

/-!
# Strong crossing nondegeneracy and scale law

Blueprint SV-13.6, paper Lemma 13.1, text lines 2793–2796. The source
continuum-finiteness axiom is used only on the two boundary continua; no
prescribed boundary point is asserted to have finite distance. Covariance
parameters precede almost-sure quantifiers, and no independence from the
spherical average is asserted.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric
open HigherDimLQGMetric.DGZ (lsph)

namespace PositiveQMetric.S13

local instance {α : Type*} [TopologicalSpace α] [LocallyCompactSpace α]
    [SecondCountableTopology α] : MeasurableSpace (Appendix.EpigraphFun α) := borel _

local instance {α : Type*} [TopologicalSpace α] [LocallyCompactSpace α]
    [SecondCountableTopology α] : BorelSpace (Appendix.EpigraphFun α) := ⟨rfl⟩

theorem lsph_isConnected {d : ℕ} (hd : 2 ≤ d) (z : Space d) {r : ℝ} (hr : 0 ≤ r) :
    IsConnected (lsph z r) := by
  have himg : (fun x : Space d => z + x) '' lsph 0 r = lsph z r := by
    simpa using HigherDimLQGMetric.DGZ.image_lsph_smul_add z 0 one_pos r
  rw [← himg]
  exact (HigherDimLQGMetric.DGZ.nd_isConnected_lsph hd hr).image _ (by fun_prop)

theorem lsph_nontrivial {d : ℕ} (hd : 0 < d) (z : Space d) {r : ℝ} (hr : 0 < r) :
    (lsph z r).Nontrivial := by
  let e := HigherDimLFPP.e₁ d
  refine ⟨z + r • e, HigherDimLQGMetric.DGZ.add_smul_e₁_mem_lsph hd z hr.le,
    z - r • e, ?_, ?_⟩
  · refine ⟨fun i => ?_, fun h => ?_⟩
    · have hp := (HigherDimLQGMetric.DGZ.add_smul_e₁_mem_lsph hd z hr.le).1 i
      simpa only [PiLp.sub_apply, PiLp.add_apply, sub_sub_cancel_left, neg_sub,
        add_sub_cancel_left, abs_neg] using hp
    · have h0 := h ⟨0, hd⟩
      have he0 : e ⟨0, hd⟩ = 1 := by simp [e, HigherDimLFPP.e₁]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, he0, mul_one,
        sub_sub_cancel_left, abs_neg, abs_of_pos hr] at h0
      exact lt_irrefl r h0
  · intro h
    have he0 : e ⟨0, hd⟩ = 1 := by simp [e, HigherDimLFPP.e₁]
    have h0 := congrArg (fun x : Space d => x ⟨0, hd⟩) h
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, he0, mul_one] at h0
    linarith

/-- The Borel shell observable on the actual assignment carrier. -/
theorem measurable_cross_rule (p : Assembly.Parameters) (D : Assembly.Rule p)
    (hD : Assembly.BorelRule D) (z : Space p.d) (a b : ℝ) :
    Measurable (fun h => cross (D h).toExtMetric z a b) := by
  have hK (r : ℝ) : IsCompact (lsph z r) :=
    (HigherDimLQGMetric.DGZ.isCompact_cbox z r).of_isClosed_subset
      (HigherDimLQGMetric.DGZ.isClosed_lsph z r) sdiff_subset
  change Measurable (fun h => (⨅ (x ∈ lsph z a) (y ∈ lsph z b),
    (Assembly.epi (D h)) (x, y)))
  exact (lowerSemicontinuous_compact_boundary_inf (hK a) (hK b)).measurable.comp hD

/-- SV-13.6: separation and continuum finiteness give a positive finite
crossing at each fixed shell, without topology assumptions on metric curves. -/
theorem ae_cross_pos_finite (p : Assembly.Parameters) (D : Assembly.Rule p)
    (hD : Assembly.PreStrong p D) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → Distribution p.d)
    (hg : HigherDimLQGMetric.IsLGFPlusCont g P)
    (z : Space p.d) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᵐ ω ∂P, 0 < cross (D (g ω)).toExtMetric z a b ∧
      cross (D (g ω)).toExtMetric z a b < ⊤ := by
  have hd : 2 ≤ p.d := by have := p.dimension; omega
  have hK (r : ℝ) : IsCompact (lsph z r) :=
    (HigherDimLQGMetric.DGZ.isCompact_cbox z r).of_isClosed_subset
      (HigherDimLQGMetric.DGZ.isClosed_lsph z r) sdiff_subset
  have hdis : Disjoint (lsph z a) (lsph z b) := disjoint_left.mpr
    (fun x hx hy => hy.2 (HigherDimLQGMetric.DGZ.cbox_subset_obox hab hx.1))
  have hfinite := hD.set_finite P g hg ⟨univ, isOpen_univ⟩ isConnected_univ
    (lsph z a) (lsph z b) (hK a) (hK b)
    (lsph_isConnected hd z ha.le) (lsph_isConnected hd z (ha.trans hab).le)
    (lsph_nontrivial (by omega) z ha) (lsph_nontrivial (by omega) z (ha.trans hab))
    (subset_univ _) (subset_univ _) hdis
  filter_upwards [hfinite] with ω hω
  refine ⟨cross_pos (D (g ω)) z hab, lt_of_le_of_lt ?_ hω⟩
  unfold Assembly.internalSetDist
  refine le_iInf fun x => le_iInf fun hx => le_iInf fun y => le_iInf fun hy => ?_
  exact (iInf_le_of_le x (iInf_le_of_le hx (iInf_le_of_le y (iInf_le _ hy)))).trans
    (LQGMetric.MetricGeometry.edist_le_internalEDist _ _ _)

/-- Taking boundary infima commutes with a positive finite similarity factor. -/
theorem cross_smul_add {d : ℕ} (D E : ExtMetric (Space d)) (z : Space d)
    {r : ℝ} (hr : 0 < r) (a b : ℝ) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hcTop : c ≠ ⊤)
    (h : ∀ x y, D (z + r • x, z + r • y) = c * E (x, y)) :
    cross D z (r * a) (r * b) = c * cross E 0 a b := by
  have himg (t : ℝ) : (fun x : Space d => z + r • x) '' lsph 0 t = lsph z (r * t) := by
    simpa using HigherDimLQGMetric.DGZ.image_lsph_smul_add z 0 hr t
  unfold cross
  rw [← himg a, ← himg b]
  simp only [iInf_image]
  simp_rw [h]
  simp only [ENNReal.mul_iInf_of_ne hc0 hcTop]

/-- Constant Weyl scaling on the same event for every real constant. -/
theorem ae_constantWeyl (p : Assembly.Parameters) (D : Assembly.Rule p)
    (hD : Assembly.PreStrong p D) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → Distribution p.d)
    (hg : HigherDimLQGMetric.IsLGFPlusCont g P) :
    ∀ᵐ ω ∂P, ∀ (c : ℝ) (x y : Space p.d), D (addConst (g ω) c) (x, y) =
      ENNReal.ofReal (Real.exp (p.ξ.1 * c)) * D (g ω) (x, y) := by
  filter_upwards [hD.length P g hg, hD.weyl P g hg] with ω hL hw
  intro c x y
  have h := hw (ContinuousMap.const (Space p.d) c) x y
  change D (addConst (g ω) c) (x, y) =
    (D (g ω)).toExtMetric.weightedDistOn (fun _ => Real.exp (p.ξ.1 * c)) univ (x, y) at h
  rw [(D (g ω)).toExtMetric.weightedDistOn_const univ (Real.exp_pos _)
    ⟨x, mem_univ x⟩ ⟨y, mem_univ y⟩, ExtMetric.internal_univ _ hL] at h
  exact h

/-- The source covariance clause at arbitrary Q, combined with Weyl scaling.
The covariance premise here is precisely Definition 1.1(iv) at the fixed r,z;
the other four clauses are the existing shared `PreStrong` predicate. -/
theorem ae_strong_similarity (p : Assembly.Parameters) (D : Assembly.Rule p)
    (hD : Assembly.PreStrong p D) (Q : ℝ) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution p.d)
    (hh : HigherDimLQGMetric.IsNormalizedLGF h P) (r : Scale) (z : Space p.d)
    (hcov : ∀ᵐ ω ∂P, ∀ x y : Space p.d,
      D (h ω) (r.1 • x + z, r.1 • y + z) =
        D (addConst (affineComp r.1 z (h ω)) (Q * Real.log r.1)) (x, y)) :
    ∀ᵐ ω ∂P, ∀ x y : Space p.d,
      D (h ω) (z + r.1 • x, z + r.1 • y) =
        ENNReal.ofReal (r.1 ^ (p.ξ.1 * Q) * Real.exp (p.ξ.1 * sphereAvg (h ω) r.1 z)) *
          D (addConst (affineComp r.1 z (h ω)) (-sphereAvg (h ω) r.1 z)) (x, y) := by
  let g : Ω → Distribution p.d := fun ω =>
    addConst (affineComp r.1 z (h ω)) (-sphereAvg (h ω) r.1 z)
  have hg : HigherDimLQGMetric.IsLGFPlusCont g P :=
    ((hh.1.affineComp r.2 z).addConst
      ((measurable_sphereAvg_left r.1 z).comp hh.1.measurable).neg).isLGFPlusCont
  filter_upwards [hcov, ae_constantWeyl p D hD P g hg] with ω hcovω hw
  intro x y
  rw [add_comm z, add_comm z, hcovω]
  have heq : addConst (g ω) (sphereAvg (h ω) r.1 z + Q * Real.log r.1) =
      addConst (affineComp r.1 z (h ω)) (Q * Real.log r.1) := by
    dsimp [g]
    rw [addConst_addConst]
    congr 1
    ring
  rw [← heq, hw]
  congr 2
  rw [Real.rpow_def_of_pos r.2, ← Real.exp_add]
  congr 1
  ring

/-- SV-13.6: the normalized ambient shell cost has exactly the unit-template
law. The normalization may depend on the quotient. -/
theorem normalized_cross_identDistrib (p : Assembly.Parameters) (D : Assembly.Rule p)
    (hD : Assembly.PreStrong p D) (Q : ℝ) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution p.d)
    (hh : HigherDimLQGMetric.IsNormalizedLGF h P) (r : Scale) (z : Space p.d) (a b : ℝ)
    (hcov : ∀ᵐ ω ∂P, ∀ x y : Space p.d,
      D (h ω) (r.1 • x + z, r.1 • y + z) =
        D (addConst (affineComp r.1 z (h ω)) (Q * Real.log r.1)) (x, y)) :
    IdentDistrib
      (fun ω => cross (D (h ω)).toExtMetric z (r.1 * a) (r.1 * b) /
        ENNReal.ofReal (r.1 ^ (p.ξ.1 * Q) * Real.exp (p.ξ.1 * sphereAvg (h ω) r.1 z)))
      (fun ω => cross (D (h ω)).toExtMetric 0 a b) P P := by
  let g : Ω → Distribution p.d := fun ω =>
    addConst (affineComp r.1 z (h ω)) (-sphereAvg (h ω) r.1 z)
  have hg : Measurable g := (hh.1.measurable.affineComp r.1 z).addConst
    ((measurable_sphereAvg_left r.1 z).comp hh.1.measurable).neg
  have hlaw : IdentDistrib g h P P := ⟨hg.aemeasurable, hh.1.measurable.aemeasurable,
    hh.map_affineComp_sub_sphereAvg (by have := p.dimension; omega) r.2 z⟩
  have hxlaw := hlaw.comp (measurable_cross_rule p D hD.borel 0 a b)
  have heq : (fun ω => cross (D (g ω)).toExtMetric 0 a b) =ᵐ[P]
      (fun ω => cross (D (h ω)).toExtMetric z (r.1 * a) (r.1 * b) /
        ENNReal.ofReal (r.1 ^ (p.ξ.1 * Q) * Real.exp (p.ξ.1 * sphereAvg (h ω) r.1 z))) := by
    filter_upwards [ae_strong_similarity p D hD Q P h hh r z hcov] with ω hω
    have hc : 0 < r.1 ^ (p.ξ.1 * Q) * Real.exp (p.ξ.1 * sphereAvg (h ω) r.1 z) :=
      mul_pos (Real.rpow_pos_of_pos r.2 _) (Real.exp_pos _)
    have hc0 := (ENNReal.ofReal_pos.mpr hc).ne'
    rw [cross_smul_add (D (h ω)).toExtMetric (D (g ω)).toExtMetric z r.2 a b
      hc0 ENNReal.ofReal_ne_top hω]
    rw [mul_comm, div_eq_mul_inv, mul_assoc, ENNReal.mul_inv_cancel hc0 ENNReal.ofReal_ne_top,
      mul_one]
  exact (IdentDistrib.of_ae_eq hxlaw.aemeasurable_fst heq).symm.trans hxlaw

end PositiveQMetric.S13

#print axioms PositiveQMetric.S13.ae_cross_pos_finite
#print axioms PositiveQMetric.S13.measurable_cross_rule
#print axioms PositiveQMetric.S13.cross_smul_add
#print axioms PositiveQMetric.S13.ae_constantWeyl
#print axioms PositiveQMetric.S13.ae_strong_similarity
#print axioms PositiveQMetric.S13.normalized_cross_identDistrib
