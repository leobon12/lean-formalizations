import PositiveQMetric.Metric.Internal
import PositiveQMetric.Field.WhiteNoise
import HigherDimLQGMetric.DGZ.Functionals
import PositiveQMetric.S11.B_23

/-!
# Literal successful-annulus tests and predecessor density inputs

SV-15.10–SV-15.13 and SV-15.17, paper Lemmas 12.9, 13.12–13.13 and
(13.12), text lines 2372–2407 and 3372–3479. Success means actual
connectors for every pair of finite crossing arms. The constraint parameter
is the whole space for ordinary shells and the closed exterior for clipped
shells. No span, access, or contact-distance conclusion occurs in this test.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

/-- The retained all-arm success property of Lemma 12.9 (SV-11.20).
The crossing curves are oriented from the closed inner hole to the complement
of the open outer region. A reversed incoming arm is therefore an admissible
test. Connector endpoints are actual points of the tested curves. -/
def AllArmAnnulus {X : Type*} [TopologicalSpace X] (D : ExtMetric X)
    (hole outer buffer constraint : Set X) (C : ℝ) : Prop :=
  ∀ (P Q : ℝ → X) (a b c d : ℝ),
    D.IsCurve P a b → D.IsCurve Q c d →
    ContinuousOn P (Icc a b) → ContinuousOn Q (Icc c d) →
    D.len P a b < ∞ → D.len Q c d < ∞ →
    MapsTo P (Icc a b) constraint → MapsTo Q (Icc c d) constraint →
    P a ∈ hole → P b ∉ outer → Q c ∈ hole → Q d ∉ outer →
      ∃ u ∈ Icc a b, ∃ v ∈ Icc c d,
        ∃ (γ : ℝ → X) (e f : ℝ),
          D.IsCurve γ e f ∧ MapsTo γ (Icc e f) (buffer ∩ constraint) ∧
          γ e = P u ∧ γ f = Q v ∧
          D.len γ e f ≤ ENNReal.ofReal C * (D.len P a b + D.len Q c d)

/-- Physical center transfer uses only coordinate triangle inequalities.
The strict spare radius is why a successful grid annulus surrounds every
point in its buffered finest-grid cell. -/
theorem cbox_subset_obox_of_center_buffer {d : ℕ} (x z : Space d)
    {r δ R : ℝ} (hcenter : ∀ i, |x i - z i| ≤ δ) (hbuffer : r + δ < R) :
    HigherDimLFPP.DGZ.cbox x r ⊆ HigherDimLFPP.DGZ.obox z R := by
  intro y hy i
  exact (abs_sub_le (y i) (x i) (z i)).trans_lt
    ((add_le_add (hy i) (hcenter i)).trans_lt hbuffer)

/-- The closed outer boundary of a grid-centered annulus lies inside the
open outer region of the physical template, with explicit center clearance. -/
theorem grid_outer_subset_of_center_buffer {d : ℕ} (x z : Space d)
    {r δ R : ℝ} (hcenter : ∀ i, |x i - z i| ≤ δ) (hbuffer : r + δ < R) :
    HigherDimLFPP.DGZ.cbox z r ⊆ HigherDimLFPP.DGZ.obox x R := by
  apply cbox_subset_obox_of_center_buffer z x
  · intro i
    simpa only [abs_sub_comm] using hcenter i
  · exact hbuffer

/-- A small adapter of the existing SV-11.20 all-arm result, using
`S11.B_IsArm` and `S11.B_extract_arm` verbatim. Rational annuli stay at their
original grid centers. The set containments explicitly transfer their inner
hole, outer boundary and working buffer to the tested spatial template. -/
theorem allArmAnnulus_of_rational_connector {d : ℕ} (D : ExtMetric (Space d))
    (I O : RationalCube d) (work hole outer buffer constraint : Set (Space d))
    (C : ℝ≥0) (hIO : closure I.openSet ⊆ O.openSet)
    (hhole : hole ⊆ I.openSet) (houter : O.closedSet ⊆ outer)
    (hwork : work ⊆ buffer ∩ constraint)
    (hConn : S11.B_ActualConnectorInput D (fun _ : Unit => I) (fun _ : Unit => O)
      (fun _ : Unit => work) (fun _ : Unit => True) C) :
    AllArmAnnulus D hole outer buffer constraint C := by
  intro P Q a b c e hP hQ hPe hQe hPfin hQfin _hPconstraint _hQconstraint
    hPa hPb hQc hQd
  obtain ⟨s, t, has, hst, htb, hParm⟩ := S11.B_extract_arm D hP hPe hPfin I O hIO
    ⟨le_rfl, hP.1⟩ ⟨hP.1, le_rfl⟩ (hhole hPa)
    (fun h => hPb (houter (O.closure_subset_closedSet (subset_closure h))))
  obtain ⟨v, w, hcv, hvw, hwd, hQarm⟩ := S11.B_extract_arm D hQ hQe hQfin I O hIO
    ⟨le_rfl, hQ.1⟩ ⟨hQ.1, le_rfl⟩ (hhole hQc)
    (fun h => hQd (houter (O.closure_subset_closedSet (subset_closure h))))
  obtain ⟨u, hu, z, hz, γ, hγwork, hγlen⟩ := hConn () trivial P Q s t v w hParm hQarm
  let Γ : ℝ → Space d := D.val ∘ γ.extend
  have hΓ : D.IsCurve Γ 0 1 := ⟨zero_le_one, γ.continuous_extend.continuousOn⟩
  have hΓwork : MapsTo Γ (Icc 0 1) (buffer ∩ constraint) := by
    intro τ hτ
    dsimp [Γ]
    rw [γ.extend_apply hτ]
    exact hwork (hγwork ⟨τ, hτ⟩)
  refine ⟨u, ⟨has.trans hu.1, hu.2.trans htb⟩, z,
    ⟨hcv.trans hz.1, hz.2.trans hwd⟩, Γ, 0, 1, hΓ, hΓwork,
    congrArg D.val γ.extend_zero, congrArg D.val γ.extend_one, ?_⟩
  change LQGMetric.MetricGeometry.pathLength γ ≤ _
  rw [ENNReal.ofReal_coe_nnreal]
  exact hγlen.trans (mul_le_mul' le_rfl (add_le_add
    (eVariationOn.mono _ (Icc_subset_Icc has htb))
    (eVariationOn.mono _ (Icc_subset_Icc hcv hwd))))

#print axioms allArmAnnulus_of_rational_connector

end PositiveQMetric.S15
