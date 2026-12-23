import NonposCharge.Defs.S04
import NonposCharge.Proofs.S02Path
import PositiveQMetric.S09.Surgery

/-!
# Lemma 4.8 (`lem:Alaw`): `A_t` does not depend on the noise

The law of `H_t` on `C(ℝ^d)` is the same for all setups with the same kernel (`IsSharpVersion.map_comp_eq_of_measurable`), the
insertions are deterministic and the same (`Setup.bandCov_eq_integral`), and the inserted distance is a measurable function of
`H_t ∈ C(ℝ^d)` (`polygonal_paths_suffice`). Two lemmas quoted in the text, `band_field_smooth` and `band_covariance`, are not needed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLFPP (e₁)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Lemma 4.8** (`lem:Alaw`): `A_t` depends only on `d`, `ξ`, `K` and `t`, not on the white noise or on the probability space. -/
theorem Setup_A_eq (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (S : Setup K P) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    (S' : Setup K P') (t : ℝ≥0) : S.A ξ t = S'.A ξ t := by
  set y : Space d := ellZero d • e₁ d with hy
  set U : Set (Space d) := cbox 0 (rZero d) with hUdef
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hR : 0 < rZero d := by unfold rZero; positivity
  have h0U : (0 : Space d) ∈ U := by
    intro i; simpa using hR.le
  have h8 : |ellZero d| ≤ rZero d := by
    unfold ellZero rZero; rw [abs_of_nonneg (by positivity)]; nlinarith
  have hyU : y ∈ U := by
    intro i
    simp only [hy, e₁, PiLp.smul_apply, PiLp.zero_apply, sub_zero, smul_eq_mul]
    split_ifs
    · simpa using h8
    · simpa using hR.le
  have hop : IsOpen (obox (0 : Space d) (rZero d)) := HigherDimLFPP.DGZ.isOpen_obox _ _
  have hU : IsOpen U ∨ (IsClosed U ∧ Convex ℝ U ∧ (interior U).Nonempty) := by
    refine Or.inr ⟨HigherDimLFPP.DGZ.isClosed_cbox _ _, PositiveQMetric.convex_cbox' _ _, 0, interior_maximal (fun z hz i => (hz i).le) hop ?_⟩
    intro i; simpa using hR
  let m : Space d → ℝ := fun z => betaPar d ξ * S.bandCov 0 t z 0 + betaPar d ξ * S.bandCov 0 t z y
  have ht : (0 : ℝ) ≤ (t : ℝ) := t.coe_nonneg
  have hcov : ∀ z x, S.bandCov 0 t z x = S'.bandCov 0 t z x := fun z x => by
    rw [S.bandCov_eq_integral ht, S'.bandCov_eq_integral ht]
  have hc : ∀ x : Space d, Continuous fun z => S.bandCov 0 t z x := fun x => by
    have : (fun z => S.bandCov 0 t z x) = fun z => inner ℝ (bandKer K 0 t z) (bandKer K 0 t x) :=
      funext fun z => S.bandCov_eq_inner ht z x
    rw [this]
    exact (HigherDimLFPP.Upper.continuous_bandVec K.2 (Real.rpow_pos_of_pos (by norm_num) _) _).inner continuous_const
  have hm : Continuous m := (continuous_const.mul (hc _)).add (continuous_const.mul (hc _))
  let G : (Space d → ℝ) → ℝ≥0∞ := fun f => weightedDistanceIn ξ (fun z => f z - m z) U 0 y
  have hsing : ∀ f : Space d → ℝ, weightedSetDistanceIn ξ f U {0} {y} = weightedDistanceIn ξ f U 0 y := fun f => by
    unfold weightedSetDistanceIn
    refine le_antisymm (iInf_le_of_le (⟨0, rfl⟩, ⟨y, rfl⟩) le_rfl) (le_iInf ?_)
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    simp only [mem_singleton_iff] at ha hb
    subst ha; exact (congrArg (weightedDistanceIn ξ f U 0) hb).ge
  have hG : Measurable fun f : C(Space d, ℝ) => G f := by
    obtain ⟨_, _, _, _, h⟩ := (polygonal_paths_suffice hd hξ hU).2.2 {0} {y} (by simpa using h0U) (by simpa using hyU)
    have h1 := (h (fun (f : C(Space d, ℝ)) z => f z - m z) (fun f => (f.continuous.sub hm).continuousOn)
      (fun z _ => ((ContinuousMap.measurable_iff_eval.1 measurable_id z).sub_const _))).1
    simp only [hsing] at h1
    exact h1
  have hlaw := (S.isSharpVersion t).map_comp_eq_of_measurable (S'.isSharpVersion t) S.whiteNoise S'.whiteNoise (G := G) hG
  have hme := (S.isSharpVersion t).measurable_comp hG
  have hme' := (S'.isSharpVersion t).measurable_comp hG
  have e1 : ∀ ω, weightedDistanceIn ξ (fun z => S.inserted ξ t 0 y z ω) U 0 y = G (fun z => S.H 0 t z ω) := fun ω => by
    simp only [G, m, Setup.inserted, sub_sub]
  have e2 : ∀ ω, weightedDistanceIn ξ (fun z => S'.inserted ξ t 0 y z ω) U 0 y = G (fun z => S'.H 0 t z ω) := fun ω => by
    simp only [G, m, Setup.inserted, sub_sub, hcov]
  have hp : Measurable fun x : ℝ≥0∞ => x ^ pPar ξ := measurable_id.pow_const _
  show momNorm P (pPar ξ) (fun ω => weightedDistanceIn ξ (fun z => S.inserted ξ t 0 y z ω) U 0 y) =
    momNorm P' (pPar ξ) (fun ω => weightedDistanceIn ξ (fun z => S'.inserted ξ t 0 y z ω) U 0 y)
  simp only [e1, e2, momNorm]
  rw [← lintegral_map hp hme, ← lintegral_map hp hme']
  congr 2

end NonposCharge.Proofs
