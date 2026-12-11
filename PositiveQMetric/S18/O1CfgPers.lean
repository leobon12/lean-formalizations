import PositiveQMetric.S18.O1CfgPersCert
import PositiveQMetric.S18.O1CfgPersData
import PositiveQMetric.S18.O1Pers2B

/-!
# O1-Geo, round 8, step 5: the persistable construction at a unit configuration (`o1persCoreB_holds`)

O1-Pers's corrected construction input `O1PersCoreInputB` (`S18/O1Pers2B.lean:92`; ruling Q74, AUD-N F4) is PROVED:
every configuration in `O1CfgRegB … c* C N` with the retained-annulus inputs (`O1CfgAnnRet`) has a persistable unit
certificate (`o1persGoodP … c* C o1persInsCW Λ κ`) whose comparison constants are exactly `(c*, C)`.

**The pipeline** (O1-Geo's §10.4 route; all pieces landed or in this round's files):
1. the configuration's marks → S16's mark supply (`o1fw_supply`); its port data → the port menu
   (`o1ports_menu_of_charts`); the frame bundle with S16's protected star (`o1cfg_frameT_of_reg`), as in `o1cfg_base`;
2. the chart family: at every threshold pair `(δ₀, T)`, exposed point charts of the frame (step 1,
   `o1cp_exists_charts`, `S18/O1CfgPersChart.lean`) for the RETAINED success set `bit (code a) = true` and the
   retained connector constant `C0`, turned into O1-Geo's charts (`O1CPCharts.toCharts`) — so the holes are fixed
   before the profile;
3. step 2 with this family (`o1cfgPers_dataX`, the landed `o1asm3T_dataX` re-run with the comparison constants
   exposed, `S18/O1CfgPersData.lean`): template, profile, `V`, enlarged buffers, `Dat.cstar = c*`, `Dat.C = C`;
4. steps 3–4 (`o1cfgPers_cert`, `S18/O1CfgPersCert.lean`): finite rational anchors, routes in open sets with room,
   lower tests with room `κ`, slack `2κ`, margin `κ`, the template clauses;
5. the unit certificate of the constant rules at `(0, 1)` is the configuration's certificate (`O1CfgCertWith`,
   definitionally), and `o1persGoodP_of_cfgGoodP` assembles the membership.

## Main results

* **`o1persCoreB_holds : O1PersCoreInputB p`** — no hypothesis;
* `o1cfgPers_holds : O1CfgPersCoreInput p` — the round-7 input, from it (`o1persCoreInputB_weaken`);
* `o1pers2B_core_holds` — N4.2 (`O1N47CoreAt`) on O1-Pers's B data, unconditionally;
* `o1cfg_core_holds` — N4.2 (`O1N47CoreAt`) for round 7's `o1cfg_core` data, unconditionally.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

/-- **N4.2's construction with the certificate constants (`O1PersCoreInputB`), PROVED.** For every record `K₀`, ratio
`c₁`, constants `c*, C, N` and retained annulus family `(inner, outer, work, code, C0)`, every configuration in
`O1CfgRegB p K₀ c₁ c* C N` with the retained-annulus inputs has, at some `Λ, κ > 0`, a persistable unit certificate
(`o1persGoodP`) with comparison constants `(c*, C)`. -/
theorem o1persCoreB_holds (p : Parameters) : O1PersCoreInputB p := by
  intro K₀ c₁ cstar C N A inner outer work code C0 y hy hann
  classical
  have hd : 0 < p.d := lt_of_lt_of_le (by norm_num) p.dimension
  have hcs : 0 < cstar := hy.asm.comp.lower_pos
  have ha'0 : 0 < K₀.a' := K₀.h_thr.1
  have hrI0 : 0 < K₀.rI := K₀.h_thr.2.2.2.1
  have hval : Continuous y.B.toExtMetric.val := hy.asm.Bval
  have hG : S11.B_GeodesicInput y.B.toExtMetric := hy.frame.2.2.2.1
  have hrd : S16LocalRationalDensityInput y.B.toExtMetric := hy.frame.2.2.1
  -- the marks, the port menu and the frame bundle (as in `o1cfg_base`)
  obtain ⟨Mreg, a, L, c₀, hc₀, ha, hL, hM, hMM, hW⟩ := hy.marks
  obtain ⟨Sup⟩ := o1fw_supply y.A y.B.toExtMetric hy.asm.Bval Mreg a L c₀ hc₀ ha hL hM hMM
    fun i => (hW i).some
  obtain ⟨m, ann, good, C0', δ, hmN, hC0, hδ, hres, Hch⟩ := hy.ports
  obtain ⟨M, hMn⟩ := o1ports_menu_of_charts hC0 hδ hres Hch
  set κ0 : ℝ := min (K₀.rI * 1 / 2) (cstar * K₀.a' * 1 / 32) with hκdef
  have hκ0 : 0 < κ0 := lt_min (by positivity) (by positivity)
  obtain ⟨Bdl⟩ := o1cfg_frameT_of_reg p.dimension y.A hy.frame one_pos M (hMn.trans hmN) Sup hκ0
  -- the chart family: exposed point charts with the retained success set, fixed before the profile
  let chX : ∀ δ₀ Tch : ℝ, 0 < δ₀ → 0 ≤ Tch →
      O1CPCharts Bdl.Fr inner outer work (fun a => y.bit (code a) = true) C0 δ₀ Tch :=
    fun δ₀ Tch hδ₀ _ => Classical.choice (o1cp_exists_charts hd y.B.toExtMetric hval hG inner outer work _ C0
      hann.io hann.band hann.dens Bdl.Fr Bdl.hTc hδ₀)
  let chs : ∀ δ₀ Tch : ℝ, 0 < δ₀ → 0 ≤ Tch → O1GeoCharts Bdl.Fr δ₀ Tch :=
    fun δ₀ Tch hδ₀ hT => (chX δ₀ Tch hδ₀ hT).toCharts hval hann.conn hann.band hann.io hT
  -- step 2 on this family, with the comparison constants exposed
  obtain ⟨Out, hOcs, hOC⟩ := o1cfgPers_dataX K₀ (fun _ => y.A) (fun _ => y.B) (fun _ => 1) 0 1 0 one_pos
    one_pos hy.asm M hκ0 (min_le_left _ _) (min_le_right _ _) Bdl chs
  -- steps 3–4
  obtain ⟨cert, eX, κ, hκ, hcw, hsl, hmar, hpc, hcsE, hCE⟩ :=
    o1cfgPers_cert (p := p) (D := fun _ => y.A) (E := fun _ => y.B) (r := 1) (w := 0)
      (θ := o1asm3Xθ p (fun _ => 1) c₁ Out.τ 0 1) (h := 0) (Fr := Bdl.Fr)
      (chX Out.δ₀ Out.Tch Out.hδ₀ Out.hTch) hval hann.conn hann.band hann.io Out.hTch Out.Dat
      hrd Bdl.hWo Out.hU Out.hW Out.hGo Out.hstrict Out.hZρ Out.V Out.hVc.isClosed
      (by rw [Out.hNet]; exact Out.hVint) (fun i => by rw [Out.hleafIndex i]; exact Out.hbufLX i)
      (by rw [Out.hgenIndex]; exact Out.hbufGX) p.ξ.1
  -- step 5: the configuration's persistable certificate
  refine ⟨Out.Λ, κ, Out.hbnd.2.1, hκ, ?_⟩
  exact o1persGoodP_of_cfgGoodP K₀ p.ξ.1 c₁ inner outer work code C0 cstar C Out.Λ κ y Out.τ cert eX Out.hbnd
    hcw hsl hmar hy.asm.Aval hpc (by rw [hcsE, hOcs]; exact hcs) (by rw [hcsE, hOcs]) (by rw [hCE, hOC])

/-- **Round 7's persistable input `O1CfgPersCoreInput`, PROVED** (`o1persCoreInputB_weaken`). -/
theorem o1cfgPers_holds (p : Parameters) : O1CfgPersCoreInput p :=
  o1persCoreInputB_weaken (o1persCoreB_holds p)

/-- **N4.2 on O1-Pers's B data (`O1N47CoreAt`), unconditionally.** -/
theorem o1pers2B_core_holds (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (E0 : Finset (Space p.d))
    (a C₀ H ARev b₂ c₁ : ℝ) {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀) (m : ℕ → RationalCube p.d)
    (C0 : ℝ≥0) (cs Cs : ℝ) (N : ℕ) (η' : ℝ) :
    O1N47CoreAt (o1pers2BData p D E c E0 a C₀ H ARev b₂ c₁ G m C0 cs Cs N η') :=
  o1pers2B_core p D E c E0 a C₀ H ARev b₂ c₁ G m C0 cs Cs N η' (o1persCoreB_holds p)

/-- **N4.2 for round 7's data (`o1cfg_core`), unconditionally.** -/
theorem o1cfg_core_holds {p : Parameters} (D E : Rule p) (c : ℝ → ℝ)
    (ann : ℕ → Space p.d × ℝ) (E0 : Finset (Space p.d)) (a C₀ H ARev b₂ c₁ : ℝ) {K₀ : T18C7Consts}
    (G : O1SlackGeom p.d K₀) (EvLim Reg RegAS : ℤ → ℝ → Set (O1Cfg p.d)) (η' cstar C : ℝ) (N : ℕ)
    {A : Type} (inner outer : A → RationalCube p.d) (work : A → Set (Space p.d)) (code : A → ℕ)
    (C0 : ℝ≥0)
    (hReg : ∀ σ β, Reg σ β ⊆ {y | O1CfgRegB p K₀ c₁ cstar C N y ∧ O1CfgAnnRet inner outer work code C0 y}) :
    O1N47CoreAt (o1n47DataCfg p D E c ann E0 a C₀ H ARev b₂ c₁ G EvLim Reg RegAS
      (fun Λ κ => o1cfgGoodP K₀ p.ξ.1 c₁ inner outer work code C0 Λ κ) η') :=
  o1cfg_core (o1cfgPers_holds p) D E c ann E0 a C₀ H ARev b₂ c₁ G EvLim Reg RegAS η' cstar C N inner outer
    work code C0 hReg

end PositiveQMetric

#print axioms PositiveQMetric.o1persCoreB_holds
#print axioms PositiveQMetric.o1cfgPers_holds
#print axioms PositiveQMetric.o1pers2B_core_holds
#print axioms PositiveQMetric.o1cfg_core_holds
