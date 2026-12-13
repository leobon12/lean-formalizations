import LocalMeasureNonexistence.Frozen.HatHLaw
import LocalMeasureNonexistence.RepIndep.Smear
import HigherDimLQGMetric.Frozen.IsWholeSpaceLGF
import HigherDimLQGMetric.WNSplit.LawUnique
import HigherDimLQGMetric.Field.Measurable
import LBMHigherDim.Field.SphPath
import Mathlib.Probability.Independence.Basic

/-!
# Representative independence of the reference field (packet RI)

Implementation of the frozen root `LocalMeasureNonexistence.repIndep` (`Frozen/RepIndep.lean`; graph root
`LM:s1-rep-indep`, LM l. 30–33). Consumers import THIS module (`repIndep_main`), never the provider
`Frozen/Provider/RepIndep.lean` (quarantine until the seal).

Route (LM-A A0′; the note has no argument, SOURCE_GAP of the graph; mechanisms l. 206–207, 242–250):
* (a) `LM:s1-rep-indep#pinned-law`: for every whole-space LGF `H′` (any, possibly random and dependent, additive constant),
  the pinned field `G′ = H′ − H′_1(0)` has law `normLGFLaw d` (`map_pinned_eq_normLGFLaw`; library `wns_normalize` +
  `IsNormalizedLGF.map_eq_normLGFLaw`). Contract GCR C7: pinning by the unit-sphere average instead of a `C_c^∞` density.
* (b) `LM:s1-rep-indep#absorb-constant` (packet RI-SMEAR, `smear_ac`): with `A′ = H′_1(0)` and `C ⊥ (G′, A′)`,
  `Law(G′, A′ + C) ∼ Law(G′) ⊗ N(0,1)`.
* (c) `LM:s1-rep-indep#pushforward`: `H′ + C = G′ + (A′ + C)`, so pushing (b) forward along the measurable
  `(g, b) ↦ g + b` gives `Law(H′ + C) ∼ addConst_#(normLGFLaw d ⊗ N(0,1)) = hatHLaw d hd` (`repIndep_main`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal
open HigherDimLQGMetric

namespace LocalMeasureNonexistence.RepIndep

variable {d : ℕ}

/-- RI (`LM:s1-rep-indep#pinned-law`, LM l. 30–33 bridge (a); mechanism l. 206–207 "H modulo constants is exactly the
field (1)"; contract GCR C7: sphere pinning): the sphere-pinned field `H − H_1(0)` of every whole-space LGF `H` has law
`normLGFLaw d`, and the pinning constant `H_1(0)` is measurable. -/
theorem map_pinned_eq_normLGFLaw (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (H : Ω → DistRd d) (hH : IsWholeSpaceLGF H P) :
    Measurable (fun ω => sphereAvg (H ω) 1 0) ∧
      P.map (fun ω => addConst (H ω) (-sphereAvg (H ω) 1 0)) = normLGFLaw d := by
  exact ⟨(measurable_sphereAvg_left 1 0).comp hH.measurable, (hH.wns_normalize hd).1.map_eq_normLGFLaw hd⟩

/-- The pinning map `h ↦ (h − h_1(0), h_1(0))` is measurable. -/
theorem measurable_pinPair :
    Measurable fun h : DistRd d => (addConst h (-sphereAvg h 1 0), sphereAvg h 1 0) :=
  (measurable_addConst.comp (measurable_id.prodMk (measurable_sphereAvg_left 1 0).neg)).prodMk
    (measurable_sphereAvg_left 1 0)

/-- RI (`LM:s1-rep-indep#pushforward` and the root `LM:s1-rep-indep`, LM l. 30–33 bridge (c); mechanism l. 249–250
"push this equivalence forward"): the implementation theorem of the frozen `repIndep`. For every whole-space LGF `H` and
every standard normal `C` independent of `H`, `Law(H + C)` and `hatHLaw d hd` are mutually absolutely continuous on
`𝒟'(ℝ^d)`. -/
theorem repIndep_main (d : ℕ) (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : Ω → DistRd d) (C : Ω → ℝ) (hH : IsWholeSpaceLGF H P) (hC : Measurable C)
    (hClaw : P.map C = gaussianReal 0 1) (hind : IndepFun H C P) :
    P.map (fun ω => addConst (H ω) (C ω)) ≪ hatHLaw d hd ∧
      hatHLaw d hd ≪ P.map (fun ω => addConst (H ω) (C ω)) := by
  obtain ⟨-, hGlaw⟩ := map_pinned_eq_normLGFLaw hd P H hH
  have hpm : Measurable fun ω => (addConst (H ω) (-sphereAvg (H ω) 1 0), sphereAvg (H ω) 1 0) :=
    measurable_pinPair.comp hH.measurable
  -- `ρ = Law(G′, A′)` with `G′ = H − H_1(0)` and `A′ = H_1(0)`
  set ρ : Measure (DistRd d × ℝ) :=
    P.map fun ω => (addConst (H ω) (-sphereAvg (H ω) 1 0), sphereAvg (H ω) 1 0) with hρ
  have : IsProbabilityMeasure ρ := by rw [hρ]; infer_instance
  -- `C` is independent of `(G′, A′)`, a measurable function of `H`
  have hind' : IndepFun (fun ω => (addConst (H ω) (-sphereAvg (H ω) 1 0), sphereAvg (H ω) 1 0)) C P :=
    hind.comp measurable_pinPair measurable_id
  have hjoint : P.map (fun ω => ((addConst (H ω) (-sphereAvg (H ω) 1 0), sphereAvg (H ω) 1 0), C ω)) =
      ρ.prod (gaussianReal 0 1) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hpm.aemeasurable hC.aemeasurable).1 hind', hClaw]
  have hfst : ρ.map Prod.fst = normLGFLaw d := by
    rw [hρ, Measure.map_map measurable_fst hpm]
    exact hGlaw
  have hsum : Measurable fun q : (DistRd d × ℝ) × ℝ => (q.1.1, q.1.2 + q.2) := by fun_prop
  -- `H + C = G′ + (A′ + C)`
  have hlaw : P.map (fun ω => addConst (H ω) (C ω)) =
      ((ρ.prod (gaussianReal 0 1)).map fun q => (q.1.1, q.1.2 + q.2)).map fun p => addConst p.1 p.2 := by
    rw [← hjoint, Measure.map_map hsum (hpm.prodMk hC),
      Measure.map_map measurable_addConst (hsum.comp (hpm.prodMk hC))]
    congr 1
    funext ω
    simp only [Function.comp, addConst_addConst, neg_add_cancel_left]
  have hhat : hatHLaw d hd = ((ρ.map Prod.fst).prod (gaussianReal 0 1)).map fun p => addConst p.1 p.2 := by
    rw [hfst]
    rfl
  obtain ⟨h1, h2⟩ := smear_ac ρ
  rw [hlaw, hhat]
  exact ⟨h1.map measurable_addConst, h2.map measurable_addConst⟩

end LocalMeasureNonexistence.RepIndep
