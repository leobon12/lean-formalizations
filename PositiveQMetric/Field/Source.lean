import PositiveQMetric.Field.Geometry
import PositiveQMetric.Field.FineLocal
import PositiveQMetric.Field.FineSphere
import PositiveQMetric.Field.CoarseSmooth
import PositiveQMetric.Field.StationaryRealization
import PositiveQMetric.Field.Exponent
import PositiveQMetric.Field.Internal
import PositiveQMetric.Field.AnnularCount
import PositiveQMetric.Field.Spectral

/-! # Complete vocabulary and joint field construction for the opening of §2

Import this module for the source-domain field, compact-mollifier LFPP, internal normalizer,
finite upper exponent, and all opening scale/annular estimates. The existence theorem below
combines the already proved joint construction with an everywhere smooth coarse version;
its conclusions are proved, rather than installed as assumptions on an input structure.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
namespace PositiveQMetric
open HigherDimLQGMetric

/-- The actual construction (2.1)–(2.3), on every probability space carrying the given white
noise and every admissible source kernel. The coarse field is smooth for every sample, the
fine field is a genuine random distribution, and the source pinning has the canonical law. -/
theorem exists_smooth_source_field (d : Dimension)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d.1 → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d.1) :
    ∃ (F : Ω → Distribution d.1) (g : Ω → C(Space d.1, ℝ)),
      IsFineVersion P W K ⟨1, zero_lt_one⟩ F ∧ Measurable g ∧
      IsCoarseVersion P W K (fun x ω => g ω x) ∧
      (∀ ω, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g ω)) ∧
      IsPrePinnedVersion P W K (fineCoarseSum F g) ∧
      IsNormalizedLGF (spherePinnedField F g) P ∧
      P.map (spherePinnedField F g) = wholeSpaceLaw d := by
  obtain ⟨F, g₀, hF, _, hg₀, hp₀, _⟩ := exists_source_field (by have := d.2; omega) hW K
  obtain ⟨G, hG, hGs⟩ := exists_smooth_coarseVersion hW K
  let g : Ω → C(Space d.1, ℝ) := fun ω => ⟨fun x => G x ω, hG.continuous ω⟩
  have hgm : Measurable g := ContinuousMap.measurable_iff_eval.2 hG.measurable
  have he : g =ᵐ[P] g₀ := by
    filter_upwards [hg₀.ae_eq_forall hG] with ω hω
    exact ContinuousMap.ext fun x => (hω x).symm
  have hp : IsPrePinnedVersion P W K (fineCoarseSum F g) := by
    refine ⟨hF.measurable.add (Measurable.ofCont hgm), fun φ => ?_⟩
    filter_upwards [he, hp₀.ae_pairing φ] with ω hω hφ
    simpa only [fineCoarseSum, hω] using hφ
  have hs := hp.isWholeSpaceLGF hW
  have hn : IsNormalizedLGF (spherePinnedField F g) P :=
    hs.isNormalizedLGF_normalize (by have := d.2; omega)
      (hs.ae_exists_tendsto_sphereAvgSeq (by have := d.2; omega) zero_lt_one 0)
  exact ⟨F, g, hF, hgm, hG, hGs, hp, hn, spherePinnedField_law d hW hp⟩

end PositiveQMetric
