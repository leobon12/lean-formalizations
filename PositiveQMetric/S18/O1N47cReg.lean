import PositiveQMetric.S18.O1N47b
import PositiveQMetric.S18.O1Pers3Hard

/-!
# O1-PersP: the corrected N4.5(a) facts for the uniformity assembly (`O1N47cRegFacts`)

AUD-P (ruling Q76) found two problems with the restated assembly's limit regularity (`O1N47bFacts`). Its
`hard_closed : O1N47bHardClosed` is vacuous at `SK = ∅`. Its connector clause does not pass to the limit on the
approximants' own cube menu `T.m`: connectors pass only on the RELAXED menu of O1-Pers (`o1pers3In`, `o1pers3Out`,
`o1pers3Work`: inner radius `7ρ/8`, outer `9ρ/4`, working set `ρ/4 < |·−x| < 4ρ`, with margin `ρ/16`;
`o1pers3_conn_limit`). The port data does not pass at all, because its success clause is constrained.

This file states the corrected facts as ONE structure, `O1N47cRegFacts`. It is what the assembly needs to place the
limit configuration in its regularity set `o1n47cRegLim`, which is `o1persReg ∩ o1pers3RegC`: O1-Geo's `O1CfgRegB` at
the original pair's constants, with the retained annuli on the relaxed menu. The structure has three fields:
* `hard`: the original pair's approximant bound for the approximant set `T.SK`. This is `hS`, unchanged in form
  (`O1N47bHardAt`).
* `closed`: infinitely many regular approximants in `T.SK` give the limit the retained-annulus data on the RELAXED
  menu (`O1CfgAnnRet` for `o1pers3In/Out/Work T.m`).
* `ports`: Lemma 13.23's port data at the limit, PROBABILISTICALLY and uniformly over canonical pairs. Every pair
  `(θ·D′, E′)` of canonical PreStrong rules, with any `θ > 0`, misses the port set `o1n47cPortSet` with
  `i11Law`-probability at most `ηp`. The port set is "bounded balls, frame, comparability at the original
  constants `(c*, C)` ⇒ `O1CfgPorts` with `≤ T.N` arcs". The limit of N4.4's coupling is such a pair
  (`o1lim_coupling_at`), so `o1n47c_ports_limit` gives the limit the port data with probability `≥ 1 − ηp`.

Deterministic helpers: the port set reads only the two metrics (`o1n47c_portSet_bit`), the consumption lemma for the
coupling (`o1n47c_ports_limit`), and the placement in the regularity set (`o1n47c_regLim_of`).
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

variable {p : Parameters} {K₀ : T18C7Consts}

/-- **The limit's port set**: a configuration with bounded balls, rational density and frame inputs
(`o1pers2Lim0`), comparable at the original pair's constants `(c*, C)`, has Lemma 13.23's port data at unit scale
with at most `N` arcs (`O1CfgPorts`, tolerance `c*·a'/16`). -/
def o1n47cPortSet (p : Parameters) (K₀ : T18C7Consts) (c₁ cstar C : ℝ) (N : ℕ) : Set (O1Cfg p.d) :=
  {y | y ∈ (o1pers2Lim0 : Set (O1Cfg p.d)) → MetricComparable y.A.toExtMetric y.B.toExtMetric cstar C →
    O1CfgPorts p K₀ c₁ cstar N y}

/-- **The limit's regularity set** for the corrected facts: `o1persReg` and O1-Geo's `O1CfgRegB` at the original
pair's constants, with the retained annuli on the relaxed menu (`o1pers3RegC`). -/
abbrev o1n47cRegLim (K₀ : T18C7Consts) (c₁ cstar C : ℝ) (T : O1N47bData p K₀) : Set (O1Cfg p.d) :=
  o1persReg ∩ o1pers3RegC p K₀ c₁ cstar C T.N T.m T.C0

/-- **The corrected N4.5(a) facts** (AUD-P, ruling Q76): the original pair's approximant bound `hS`; the passage of
the retained annuli to the limit on the RELAXED menu; the port data at the canonical limit pair, probabilistically,
with the menu bound `T.N` uniform over canonical pairs and scalings `θ`. -/
structure O1N47cRegFacts (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev pRev b₂ cstar C : ℝ)
    (T : O1N47bData p K₀) (ηp : ℝ) : Prop where
  ηc_nn : 0 ≤ T.ηc
  ηp_nn : 0 ≤ ηp
  /-- `hS`: the unit configurations of the original pair miss `T.SK` with probability `≤ T.ηc` at every
  `σ ≥ σR`, capped level and centre. -/
  hard : O1N47bHardAt p D E c ARev pRev b₂ T
  /-- The retained annuli pass to the limit on the relaxed menu. -/
  closed : ∀ (y : ℕ → O1Cfg p.d) (yinf : O1Cfg p.d), O1CfgConv y yinf →
    (∀ k, y k ∈ o1n47bRegAS T cstar C) → yinf ∈ (o1pers2Lim0 : Set (O1Cfg p.d)) →
    (∃ᶠ k in atTop, y k ∈ T.SK) →
    O1CfgAnnRet (o1pers3In T.m) (o1pers3Out T.m) (o1pers3Work T.m) (fun i => i) T.C0 yinf
  /-- Lemma 13.23's port data at a canonical limit pair, uniformly over canonical pairs and `θ`. -/
  ports : ∀ {D' E' : Rule p}, Canonical p D' → PreStrong p D' → Canonical p E' → PreStrong p E' →
    ∀ θ : ℝ, 0 < θ →
      i11Law p {g | (⟨o1limSmul θ (D' g), E' g, fun _ => false⟩ : O1Cfg p.d) ∉
        o1n47cPortSet p K₀ c₁ cstar C T.N} ≤ ENNReal.ofReal ηp

/-- The port set reads only the two metrics. -/
theorem o1n47c_portSet_bit (c₁ cstar C : ℝ) (N : ℕ) (y : O1Cfg p.d) (b : ℕ → Bool) :
    (⟨y.A, y.B, b⟩ : O1Cfg p.d) ∈ o1n47cPortSet p K₀ c₁ cstar C N ↔ y ∈ o1n47cPortSet p K₀ c₁ cstar C N :=
  Iff.rfl

/-- **Consumption of `ports` along N4.4's coupling**: if almost surely `Y = (θ·D′(g), E′(g), ·)` with `g` of law
`i11Law`, then `Y` misses the port set with probability `≤ ηp`. -/
theorem o1n47c_ports_limit {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) {D' E' : Rule p} (g : Ω → Distribution p.d)
    (hg : Measurable g) (hgl : P.map g = i11Law p) (Y : Ω → O1Cfg p.d) (θ : ℝ) (c₁ cstar C : ℝ) (N : ℕ)
    (ηp : ℝ)
    (hY : ∀ᵐ ω ∂P, (Y ω).A = o1limSmul θ (D' (g ω)) ∧ (Y ω).B = E' (g ω))
    (hb : i11Law p {h | (⟨o1limSmul θ (D' h), E' h, fun _ => false⟩ : O1Cfg p.d) ∉
        o1n47cPortSet p K₀ c₁ cstar C N} ≤ ENNReal.ofReal ηp) :
    P {ω | Y ω ∉ o1n47cPortSet p K₀ c₁ cstar C N} ≤ ENNReal.ofReal ηp := by
  set bad : Set (Distribution p.d) := {h | (⟨o1limSmul θ (D' h), E' h, fun _ => false⟩ : O1Cfg p.d) ∉
    o1n47cPortSet p K₀ c₁ cstar C N} with hbad
  obtain ⟨V, hV, hVp⟩ := hY.exists_mem
  have hsub : {ω | Y ω ∉ o1n47cPortSet p K₀ c₁ cstar C N} ⊆ g ⁻¹' bad ∪ Vᶜ := by
    intro ω hω
    by_cases hωV : ω ∈ V
    · left
      obtain ⟨hA, hB⟩ := hVp ω hωV
      have e : (⟨o1limSmul θ (D' (g ω)), E' (g ω), fun _ => false⟩ : O1Cfg p.d) = ⟨(Y ω).A, (Y ω).B, fun _ => false⟩ := by
        rw [hA, hB]
      show (⟨o1limSmul θ (D' (g ω)), E' (g ω), fun _ => false⟩ : O1Cfg p.d) ∉ o1n47cPortSet p K₀ c₁ cstar C N
      rw [e, o1n47c_portSet_bit]
      exact hω
    · exact Or.inr hωV
  have hVnull : P Vᶜ = 0 := mem_ae_iff.1 hV
  calc P {ω | Y ω ∉ o1n47cPortSet p K₀ c₁ cstar C N} ≤ P (g ⁻¹' bad ∪ Vᶜ) := measure_mono hsub
    _ ≤ P (g ⁻¹' bad) + P Vᶜ := measure_union_le _ _
    _ = P (g ⁻¹' bad) := by rw [hVnull, add_zero]
    _ ≤ P.map g bad := Measure.le_map_apply hg.aemeasurable bad
    _ = i11Law p bad := by rw [hgl]
    _ ≤ ENNReal.ofReal ηp := hb

/-- **Placement in the regularity set**: a limit in `o1pers2Lim0` with comparability at `(c*, C)`, `T.N` global marks,
the port set and the relaxed retained annuli lies in `o1n47cRegLim`. -/
theorem o1n47c_regLim_of (c₁ cstar C : ℝ) (T : O1N47bData p K₀) {y : O1Cfg p.d}
    (hL0 : y ∈ (o1pers2Lim0 : Set (O1Cfg p.d)))
    (hcomp : MetricComparable y.A.toExtMetric y.B.toExtMetric cstar C) (hmk : O1CfgMarks p c₁ T.N y)
    (hP : y ∈ o1n47cPortSet p K₀ c₁ cstar C T.N)
    (hret : O1CfgAnnRet (o1pers3In T.m) (o1pers3Out T.m) (o1pers3Work T.m) (fun i => i) T.C0 y) :
    y ∈ o1n47cRegLim K₀ c₁ cstar C T := by
  obtain ⟨⟨hbA, hbB, hdB⟩, hframe⟩ := id hL0
  exact ⟨⟨hbA, hbB, hdB⟩, ⟨⟨hcomp, t18wl_continuous_val_of_mbb _ hbA, t18wl_continuous_val_of_mbb _ hbB⟩, hframe,
    hmk, hP hL0 hcomp⟩, hret⟩

end PositiveQMetric

#print axioms PositiveQMetric.o1n47c_portSet_bit
#print axioms PositiveQMetric.o1n47c_ports_limit
#print axioms PositiveQMetric.o1n47c_regLim_of
