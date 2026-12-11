import PositiveQMetric.S18.O1LimPinned
import PositiveQMetric.Interfaces.I12CloseTransport

/-!
# O1-Lim, part 4: configurations and their convergence (QAUDIT-9 §N, N4.1's carrier, N4.4's `O1CfgConv`)

* `O1Cfg d` — §N's unit configuration, verbatim: two separating lsc metrics `A, B` and the success bits `bit` of an
  enumerated annulus menu. (N4.1's placement `o1cfgAt` is not defined here; it should produce this structure.)
* `O1CfgConv y yinf` — §N's convergence: epigraph convergence of `A` and `B`, convergence at all rational pairs, and
  every bit eventually equal.
* `o1limSmul θ M` — the metric `θ · M` for `θ > 0` (`M` itself otherwise), used for `θ • D∞` in N4.4.
* `o1lim_cfgConv_of_codes` — `O1CfgConv` from convergence of the codes `o1limCode` and eventual equality of bits.
* `o1lim_tendsto_code_smul` — codes of `θ_k · M_k` converge to the code of `θ · M` when `θ_k → θ > 0` and the codes of
  `M_k` converge (Lemma A.4's scalar continuity, `Interfaces.i12c_epiConverges_smul_comp`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces

/-- **A unit configuration** (QAUDIT-9 §N, N4.1): the two unit-normalized metrics and the success bits of an
enumerated rational annulus menu. -/
structure O1Cfg (d : ℕ) where
  A : LSCMetric (Space d)
  B : LSCMetric (Space d)
  bit : ℕ → Bool

/-- The A.4 code of a separating lsc metric on `Space d` (`Assembly.epi` without the parameters). -/
def o1cfgEpi {d : ℕ} (M : LSCMetric (Space d)) : Appendix.EpigraphFun (Space d × Space d) := ⟨M.1, M.2.2⟩

/-- **Convergence of configurations** (QAUDIT-9 §N, N4.4): epigraph convergence of `A` and `B`, convergence at all
rational pairs, and every bit eventually equal. -/
def O1CfgConv {d : ℕ} (y : ℕ → O1Cfg d) (yinf : O1Cfg d) : Prop :=
  Tendsto (fun k => o1cfgEpi (y k).A) atTop (𝓝 (o1cfgEpi yinf.A)) ∧
  Tendsto (fun k => o1cfgEpi (y k).B) atTop (𝓝 (o1cfgEpi yinf.B)) ∧
  (∀ q q' : Fin d → ℚ, Tendsto (fun k => (y k).A (HigherDimLFPP.ratPt q, HigherDimLFPP.ratPt q')) atTop
    (𝓝 (yinf.A (HigherDimLFPP.ratPt q, HigherDimLFPP.ratPt q')))) ∧
  (∀ q q' : Fin d → ℚ, Tendsto (fun k => (y k).B (HigherDimLFPP.ratPt q, HigherDimLFPP.ratPt q')) atTop
    (𝓝 (yinf.B (HigherDimLFPP.ratPt q, HigherDimLFPP.ratPt q')))) ∧
  ∀ i : ℕ, ∀ᶠ k in atTop, (y k).bit i = yinf.bit i

/-- `θ · M` as a separating lsc metric when `θ > 0` (and `M` otherwise). -/
def o1limSmul {d : ℕ} (θ : ℝ) (M : LSCMetric (Space d)) : LSCMetric (Space d) :=
  if hθ : 0 < θ then
    ⟨fun q => ENNReal.ofReal θ * M q, by
      refine ⟨fun x => ?_, fun x y hxy => ?_, fun x y => ?_, fun x y w => ?_⟩
      · simp only [M.2.1.1, mul_zero]
      · rcases mul_eq_zero.mp hxy with h | h
        · exact absurd h (ENNReal.ofReal_pos.mpr hθ).ne'
        · exact M.2.1.2.1 _ _ h
      · simp only [M.2.1.2.2.1 x y]
      · rw [← mul_add]
        exact mul_le_mul_right (M.2.1.2.2.2 _ _ _) _,
     (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp_lowerSemicontinuous
        M.2.2 fun _ _ h => mul_le_mul_right h _⟩
  else M

theorem o1limSmul_apply {d : ℕ} {θ : ℝ} (hθ : 0 < θ) (M : LSCMetric (Space d)) (q : Space d × Space d) :
    o1limSmul θ M q = ENNReal.ofReal θ * M q := by
  simp only [o1limSmul, hθ, ↓reduceDIte]

/-- Codes of `θ_k · M_k` converge to the code of `θ · M` when `θ_k → θ > 0` and the codes of `M_k` converge. -/
theorem o1lim_tendsto_code_smul {p : Parameters} {θk : ℕ → ℝ} {θ : ℝ} (hθ : 0 < θ)
    (hθk : ∀ k, 0 < θk k) (hlim : Tendsto θk atTop (𝓝 θ)) {M : ℕ → MetricValue p} {M' : MetricValue p}
    (h : Tendsto (fun k => o1limCode (M k)) atTop (𝓝 (o1limCode M'))) :
    Tendsto (fun k => o1limCode (o1limSmul (θk k) (M k))) atTop (𝓝 (o1limCode (o1limSmul θ M'))) := by
  rw [o1lim_tendsto_code_iff] at h ⊢
  have hs : Tendsto (fun k => ENNReal.ofReal (θk k)) atTop (𝓝 (ENNReal.ofReal θ)) :=
    ENNReal.tendsto_ofReal hlim
  have hs0 : ENNReal.ofReal θ ≠ 0 := (ENNReal.ofReal_pos.mpr hθ).ne'
  refine ⟨?_, fun q q' => ?_⟩
  · have h1 := h.1
    rw [Appendix.EpigraphFun.tendsto_iff_epiConverges] at h1 ⊢
    have key := i12c_epiConverges_smul_comp (F := fun k => (epi (M k) : Space p.d × Space p.d → ℝ≥0∞))
      (f := (epi M' : Space p.d × Space p.d → ℝ≥0∞)) h1 (Homeomorph.refl _) hs hs0 ENNReal.ofReal_ne_top
    have e1 : ∀ k, (epi (o1limSmul (θk k) (M k)) : Space p.d × Space p.d → ℝ≥0∞) =
        fun q => ENNReal.ofReal (θk k) * (epi (M k) : Space p.d × Space p.d → ℝ≥0∞) q := fun k =>
      funext fun q => o1limSmul_apply (hθk k) (M k) q
    have e2 : (epi (o1limSmul θ M') : Space p.d × Space p.d → ℝ≥0∞) =
        fun q => ENNReal.ofReal θ * (epi M' : Space p.d × Space p.d → ℝ≥0∞) q :=
      funext fun q => o1limSmul_apply hθ M' q
    change Assembly.EpiConverges (fun k => (epi (o1limSmul (θk k) (M k)) : Space p.d × Space p.d → ℝ≥0∞))
      (epi (o1limSmul θ M') : Space p.d × Space p.d → ℝ≥0∞)
    rw [e2]
    simp only [e1]
    exact key
  · simp only [o1limSmul_apply (hθk _), o1limSmul_apply hθ]
    exact ENNReal.Tendsto.mul hs (Or.inl hs0) (h.2 q q') (Or.inr ENNReal.ofReal_ne_top)

/-- `O1CfgConv` from convergence of the codes of both metrics and eventual equality of every bit. -/
theorem o1lim_cfgConv_of_codes {p : Parameters} {y : ℕ → O1Cfg p.d} {yinf : O1Cfg p.d}
    (hA : Tendsto (fun k => o1limCode (p := p) (y k).A) atTop (𝓝 (o1limCode (p := p) yinf.A)))
    (hB : Tendsto (fun k => o1limCode (p := p) (y k).B) atTop (𝓝 (o1limCode (p := p) yinf.B)))
    (hbit : ∀ i : ℕ, ∀ᶠ k in atTop, (y k).bit i = yinf.bit i) : O1CfgConv y yinf := by
  rw [o1lim_tendsto_code_iff] at hA hB
  exact ⟨hA.1, hB.1, hA.2, hB.2, hbit⟩

end PositiveQMetric

#print axioms PositiveQMetric.o1limSmul_apply
#print axioms PositiveQMetric.o1lim_tendsto_code_smul
#print axioms PositiveQMetric.o1lim_cfgConv_of_codes
