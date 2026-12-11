import PositiveQMetric.S18.O1LimCfg

/-!
# O1-Coding, part 1: the topology of configurations and a Lindelöf lemma

Lemma 13.26 at the limit (paper 4157) asks for a COUNTABLE family of codes such that every regular limit with a
persistable certificate is certified by one of them. The rounding route (O1-Comp) is not needed: the certificates
persist along convergent sequences of regular limits (`S18/O1CodingPers.lean`), and the configurations carry a
second-countable topology in which convergence is `O1CfgConv`. A Lindelöf argument then picks countably many
certificates.

* `o1codingΦ` — the coordinates of a configuration: the two epigraphs (Lemma A.4's compact metrizable space), the
  values of `A` and `B` at all rational pairs, and the bits. The target is second countable.
* `o1coding_conv` — convergence of the coordinates is `O1CfgConv`.
* `o1coding_lindelof` — **countable selection**: if each point `x₀` of a set `S` has a "witness relation"
  `W x₀` that holds eventually along every sequence of `S` whose coordinates converge to those of `x₀`, then
  countably many points of `S` witness all of `S`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- The coordinate space of configurations. -/
abbrev O1CodingZ (d : ℕ) : Type :=
  Appendix.EpigraphFun (Space d × Space d) × Appendix.EpigraphFun (Space d × Space d) ×
    ((Fin d → ℚ) × (Fin d → ℚ) → ℝ≥0∞) × ((Fin d → ℚ) × (Fin d → ℚ) → ℝ≥0∞) × (ℕ → Bool)

/-- **The coordinates of a configuration**: the epigraphs of `A` and `B`, their values at rational pairs, the
bits. -/
def o1codingΦ (y : O1Cfg d) : O1CodingZ d :=
  (o1cfgEpi y.A, o1cfgEpi y.B, fun qq => y.A (HigherDimLFPP.ratPt qq.1, HigherDimLFPP.ratPt qq.2),
    fun qq => y.B (HigherDimLFPP.ratPt qq.1, HigherDimLFPP.ratPt qq.2), y.bit)

/-- The coordinate space is second countable. -/
example : SecondCountableTopology (O1CodingZ d) := inferInstance

/-- **Convergence of the coordinates is `O1CfgConv`.** -/
theorem o1coding_conv {y : ℕ → O1Cfg d} {y₀ : O1Cfg d}
    (h : Tendsto (fun k => o1codingΦ (y k)) atTop (𝓝 (o1codingΦ y₀))) : O1CfgConv y y₀ := by
  have h1 := (continuous_fst.tendsto _).comp h
  have h2 := ((continuous_fst.comp continuous_snd).tendsto _).comp h
  have h3 := ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).comp h
  have h4 := ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).tendsto _).comp h
  have h5 := ((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).tendsto _).comp h
  refine ⟨h1, h2, fun q q' => ((continuous_apply (q, q')).tendsto _).comp h3,
    fun q q' => ((continuous_apply (q, q')).tendsto _).comp h4, fun i => ?_⟩
  have hb : Tendsto (fun k => (y k).bit i) atTop (𝓝 (y₀.bit i)) := ((continuous_apply i).tendsto _).comp h5
  rw [nhds_discrete, tendsto_pure] at hb
  exact hb

/-- **Countable selection (Lindelöf).** Let `Φ : X → Z` with `Z` second countable, `S ⊆ X`, and `W x₀ x` a relation
such that for every `x₀ ∈ S`, every sequence of `S` whose `Φ`-images converge to `Φ x₀` eventually satisfies
`W x₀`. Then there is a countable `Tc ⊆ S` with: every `x ∈ S` satisfies `W x₀ x` for some `x₀ ∈ Tc`. -/
theorem o1coding_lindelof {X Z : Type*} [TopologicalSpace Z] [SecondCountableTopology Z] (Φ : X → Z)
    (S : Set X) (W : X → X → Prop)
    (hW : ∀ x₀ ∈ S, ∀ x : ℕ → X, (∀ k, x k ∈ S) → Tendsto (fun k => Φ (x k)) atTop (𝓝 (Φ x₀)) →
      ∀ᶠ k in atTop, W x₀ (x k)) :
    ∃ Tc : Set X, Tc.Countable ∧ Tc ⊆ S ∧ ∀ x ∈ S, ∃ x₀ ∈ Tc, W x₀ x := by
  classical
  -- a neighbourhood of each point of `S` on which its witness works
  have hU : ∀ x₀ : S, ∃ U : Set Z, IsOpen U ∧ Φ x₀ ∈ U ∧ ∀ x ∈ S, Φ x ∈ U → W x₀ x := by
    intro x₀
    by_contra hno
    have hno' : ∀ U : Set Z, IsOpen U → Φ x₀ ∈ U → ∃ x ∈ S, Φ x ∈ U ∧ ¬ W x₀ x := by
      intro U hUo hxU
      by_contra hc
      exact hno ⟨U, hUo, hxU, fun x hx hxU' => by
        by_contra hw
        exact hc ⟨x, hx, hxU', hw⟩⟩
    obtain ⟨u, hu⟩ := (𝓝 (Φ x₀)).exists_antitone_basis
    have hseq : ∀ k, ∃ x, x ∈ S ∧ Φ x ∈ u k ∧ ¬ W x₀ x := fun k => by
      obtain ⟨V, hVu, hVo, hxV⟩ := mem_nhds_iff.mp (hu.mem k)
      obtain ⟨x, hxS, hxV', hxW⟩ := hno' V hVo hxV
      exact ⟨x, hxS, hVu hxV', hxW⟩
    choose x hxS hxu hxW using hseq
    obtain ⟨k, hk⟩ := (hW x₀ x₀.2 x hxS (hu.tendsto hxu)).exists
    exact hxW k hk
  choose U hUo hxU hUW using hU
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable U hUo
  refine ⟨Subtype.val '' T, hTc.image _, fun _ ⟨x, _, hx⟩ => hx ▸ x.2, fun x hx => ?_⟩
  have hmem : Φ x ∈ ⋃ i ∈ T, U i := by
    rw [hTU]
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxU _⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hmem
  exact ⟨i, ⟨i, hi, rfl⟩, hUW i x hx hxi⟩

end PositiveQMetric

#print axioms PositiveQMetric.o1coding_conv
#print axioms PositiveQMetric.o1coding_lindelof
