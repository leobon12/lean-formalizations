import PositiveQMetric.S20.B2_Inputs
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# SV-20.8: the detour quantile (Lemma 13.39), quantile and scaling steps

Paper p. 90, text lines 4764–4776; blueprint SV-20.8, second paragraph:
"Divide the failure allowance among span/modulus quantiles and finite mark amplification, with a
strict remaining margin. On their intersection the supremum is finite by SV-20.7. Its truncated
sublevel events increase to that intersection, so continuity from below supplies a deterministic
finite `K` losing only the remaining margin. Instantiate the fiber with the quotient code of each
geodesic; uniformity is automatic from the supremum. Use the strong scaling rule at the end."

* `s20_08_detour_quantile`: on an event `G` of probability `> 1 - ε` carrying a finite random
  bound `F` for the replacement costs of all relevant geodesics, some deterministic `K` keeps
  probability `> 1 - ε` (continuity from below; outer measure, no measurability needed).
* `s20_08_local_detours`: with the certified-cost input at the normalized location and the
  strong scaling rule (exact covariance), the local detour property `S20LocalDetours` with cost
  `K s_r(z)` holds at every center and scale with probability `> 1 - ε` — the marginal input of
  `S20AnnularBlockInput` (SV-20.9).

Named inputs (from other steps):
* `S20CertifiedDetourBoundInput` — SV-20.3 (event clause: the relevant geodesics have quotient
  codes in the compact obstacle class with deterministic constants), SV-20.4–.5 (catalog and
  strict marks with high probability) and SV-20.6–.7 (protected replacement for every obstacle;
  finite certified-cost supremum on the compact window fiber). The SV-20.3 event clause and the
  SV-20.7 code adapter are open in `planning/reports/PR-SV-20.md`.
* `S20DetourScalingInput` — Definition 1.1 (coordinate covariance, Weyl scaling) with Lemma 2.1
  (translation invariance of the normalized law): the law of the normalized pair at `(z, r)` is
  the law at `(0, 1)`, and the scale unit becomes `s_r(z)`.

Not formalized here: the completed-local measurability of the event (A.7–A.8 on the Borel
metric/obstacle relation, SV-20.3's Borel window-fiber graph). It is not needed for the
quantile (outer measure) and enters SV-20.9 only through the annular block inequality.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped ENNReal
open HigherDimLFPP.DGZ (obox)

namespace PositiveQMetric

variable {d : ℕ}

/-- **SV-20.8, quantile step.** A finite random bound on an event of probability `> p`
becomes a deterministic bound on an event of probability `> p`. -/
theorem s20_08_detour_quantile {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Set Ω} {Q : ℝ → Ω → Prop} (hQmono : ∀ ω K K', K ≤ K' → Q K ω → Q K' ω)
    (F : Ω → ℝ) (hF : ∀ ω ∈ G, Q (F ω) ω) {p : ℝ≥0∞} (hG : p < P G) :
    ∃ K : ℕ, p < P {ω | Q K ω} := by
  set S : ℕ → Set Ω := fun K => G ∩ {ω | F ω ≤ K}
  have hdir : Directed (· ⊆ ·) S := by
    intro i j
    have hi : (i : ℝ) ≤ (max i j : ℕ) := by exact_mod_cast le_max_left i j
    have hj : (j : ℝ) ≤ (max i j : ℕ) := by exact_mod_cast le_max_right i j
    refine ⟨max i j, fun ω hω => ⟨hω.1, ?_⟩, fun ω hω => ⟨hω.1, ?_⟩⟩
    · exact (show F ω ≤ i from hω.2).trans hi
    · exact (show F ω ≤ j from hω.2).trans hj
  have hU : G = ⋃ K, S K := by
    ext ω
    constructor
    · intro hω
      obtain ⟨K, hK⟩ := exists_nat_ge (F ω)
      exact mem_iUnion.mpr ⟨K, hω, hK⟩
    · intro hω
      obtain ⟨K, hK⟩ := mem_iUnion.mp hω
      exact hK.1
  rw [hU, hdir.measure_iUnion] at hG
  obtain ⟨K, hK⟩ := lt_iSup_iff.mp hG
  refine ⟨K, hK.trans_le (measure_mono fun ω hω => ?_)⟩
  exact hQmono ω _ _ hω.2 (hF ω hω.1)

/-- Cost monotonicity of the local detour property. -/
theorem S20LocalDetours.mono {E D : ExtMetric (Space d)} {c₀ K K' s : ℝ} {w : Space d} {r : ℝ}
    (hs : 0 ≤ s) (hKK : K ≤ K') (h : S20LocalDetours E D c₀ K s w r) :
    S20LocalDetours E D c₀ K' s w r := by
  intro J c e hJ t ht hJt hJc hJe
  obtain ⟨R, sm, sp, u, v, a, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hlen, h13⟩ :=
    h J c e hJ t ht hJt hJc hJe
  exact ⟨R, sm, sp, u, v, a, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    hlen.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hKK hs)), h13⟩

/-- **SV-20.8 (Lemma 13.39).** For each `ε ∈ (0,1)` there is a deterministic `K` such that at
every center `z` and scale `r` the local marked-detour property with cost `K s_r(z)` has
probability `> 1 - ε`. -/
theorem s20_08_local_detours {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E D : Ω → ExtMetric (Space d)} {c₀ : ℝ} {sc : Ω → ℝ → Space d → ℝ}
    (hcert : S20CertifiedDetourBoundInput P E D c₀) (hscale : S20DetourScalingInput P E D c₀ sc)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (z : Space d) (r : ℝ), 0 < r →
      ENNReal.ofReal (1 - ε) < P {ω | S20LocalDetours (E ω) (D ω) c₀ K (sc ω r z) z r} := by
  obtain ⟨G, F, hG, hF⟩ := hcert ε hε
  obtain ⟨K, hK⟩ := s20_08_detour_quantile (Q := fun K ω => S20LocalDetours (E ω) (D ω) c₀ K 1 0 1)
    (fun ω K K' hKK h => h.mono zero_le_one hKK) F hF hG
  refine ⟨K, Nat.cast_nonneg K, fun z r hr => ?_⟩
  rw [hscale K z r hr]
  exact hK

#print axioms s20_08_detour_quantile
#print axioms s20_08_local_detours

end PositiveQMetric
