import PositiveQMetric.S11.PathRecovery
import PositiveQMetric.S12.Inputs

/-!
# I10: the deterministic rational-link recovery input is proved

`PositiveQMetric.RationalLinkRecoveryInput` (S12/Inputs.lean, the deterministic
form of SV-11.18–SV-11.19 / Lemma 12.8 used on the original space by
`originalSpaceWeightedBuffered_of_epigraph`) follows from PR-SV-11's proved
`S11.finite_path_recovery`. The only hypothesis of that theorem which is not
literally among the hypotheses of the input is finiteness of every prelimit
distance. It follows from Euclidean continuity of `(Dn n).pt`: the
finite-distance class of a point is clopen in the extended metric topology, so
its preimage is a nonempty clopen subset of the connected space `ℝ^d`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal

namespace PositiveQMetric.Interfaces

/-- An extended metric which is continuous from the Euclidean topology has
only finite distances on the connected space `ℝ^d`. -/
theorem finite_of_continuous_pt {d : ℕ} (D : ExtMetric (Space d))
    (hpt : Continuous D.pt) (x y : Space d) : D (x, y) < ∞ := by
  let S : Set (Space d) := {z | D (x, z) < ∞}
  have hopen : IsOpen S := by
    have hS : S = D.pt ⁻¹' Metric.eball (D.pt x) ∞ := Set.ext fun z => by
      change D (x, z) < ∞ ↔ edist (D.pt z) (D.pt x) < ∞
      rw [edist_comm]; rfl
    rw [hS]
    exact Metric.isOpen_eball.preimage hpt
  have hclosed : IsClosed S := by
    rw [← isOpen_compl_iff]
    have hO : IsOpen {w : D.Space | edist (D.pt x) w = ∞} := by
      refine isOpen_iff_forall_mem_open.mpr fun w hw => ⟨Metric.eball w 1, ?_,
        Metric.isOpen_eball, Metric.mem_eball_self one_pos⟩
      intro v hv
      change edist (D.pt x) v = ∞
      by_contra hne
      have hvw : edist v w < 1 := Metric.mem_eball.mp hv
      have hlt : edist (D.pt x) w < ∞ :=
        (edist_triangle (D.pt x) v w).trans_lt (ENNReal.add_lt_top.mpr
          ⟨lt_top_iff_ne_top.mpr hne, hvw.trans ENNReal.one_lt_top⟩)
      exact (ne_of_lt hlt) hw
    have hS : Sᶜ = D.pt ⁻¹' {w : D.Space | edist (D.pt x) w = ∞} := Set.ext fun z => by
      change ¬ D (x, z) < ∞ ↔ D (x, z) = ∞
      exact not_lt_top_iff
    rw [hS]
    exact hO.preimage hpt
  have huniv : S = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨x, by simp [S]⟩
  have hy : y ∈ S := huniv ▸ mem_univ y
  exact hy

/-- **`RationalLinkRecoveryInput` holds** (SV-11.18–SV-11.19, Lemma 12.8), for
every dimension. This discharges the named S12 input through PR-SV-11's
`S11.finite_path_recovery`; the local intrinsic density in Euclidean balls
gives that theorem's global density hypothesis. -/
theorem rationalLinkRecoveryInput_holds (d : ℕ) : RationalLinkRecoveryInput d := by
  intro Dn D hval hpt hlen hepi hrat _hDlen hballs hdens P a b hP hfin O hO hPO
  have hbounded : ∀ x : Space d, Bornology.IsBounded {y : Space d | D (y, x) ≤ 1} := by
    intro x
    have hset : {y : Space d | D (y, x) ≤ 1} = {y | D.toExtMetric (x, y) ≤ 1} :=
      Set.ext fun y => by
        change D.toExtMetric (y, x) ≤ 1 ↔ D.toExtMetric (x, y) ≤ 1
        rw [D.toExtMetric.comm y x]
    rw [hset]
    exact hballs x 1 ENNReal.one_lt_top
  have hdens' : ∀ x : Space d, D.toExtMetric.Nonsingular x → ∀ r : ℝ, 0 < r →
      ∀ θ : ℝ≥0∞, 0 < θ → ∃ q : Fin d → ℚ,
        dist (HigherDimLFPP.ratPt q) x < r ∧ D (x, HigherDimLFPP.ratPt q) < θ := by
    intro x hx r hr θ hθ
    obtain ⟨η, hη, hηθ⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η ≤ θ := by
      by_cases htop : θ = ∞
      · exact ⟨1, one_pos, htop ▸ le_top⟩
      · exact ⟨θ.toReal, ENNReal.toReal_pos hθ.ne' htop, (ENNReal.ofReal_toReal htop).le⟩
    obtain ⟨q, hq, hqη⟩ := hdens (Metric.ball x r) Metric.isOpen_ball x
      (Metric.mem_ball_self hr) hx η hη
    refine ⟨q, Metric.mem_ball.mp hq, ?_⟩
    exact ((D.toExtMetric.le_internal (Metric.ball x r)
      (⟨x, Metric.mem_ball_self hr⟩, ⟨HigherDimLFPP.ratPt q, hq⟩)).trans_lt hqη).trans_le hηθ
  obtain ⟨Pn, hall, hunif, hlenconv, ha, hb⟩ :=
    S11.finite_path_recovery D Dn hepi hlen
      (fun n x y => finite_of_continuous_pt (Dn n) (hpt n) x y) hval hpt hbounded hdens'
      (fun p q => (hrat p q).2) P a b hP hfin O hO hPO
  exact ⟨Pn, fun n => ⟨(hall n).1, (hall n).2.2⟩, hunif, hlenconv, ha, hb⟩

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.finite_of_continuous_pt
#print axioms PositiveQMetric.Interfaces.rationalLinkRecoveryInput_holds
