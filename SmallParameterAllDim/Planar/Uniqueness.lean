import SmallParameterAllDim.Planar.Reverse
import LQGMetric.Assembly.MainFinal
import HigherDimLQGMetric.Metric.WeylBasic
import HigherDimLQGMetric.Field.LGFPlusCont
import HigherDimLQGMetric.Frozen.NormLGFLawSpec
import HigherDimLQGMetric.Frozen.DistExp

/-!
# Planar uniqueness for the every-dimension metric predicate (packet PR-RT2, item 1)

For `0 < γ < 2`, `ξ = ξ_γ = LQGMetric.xiGamma γ` and `Q = 2/γ + γ/2`, any two assignments `E, E'` with
`IsStrongExpMetric 2 ξ Q` differ by a deterministic constant (`planar_strongUniqueness`, the exact shape of
HigherDimLQGMetric's `strongUniqueness` for `d ≥ 3`), and every such `E` is a deterministic multiple of the transported
Gwynne–Miller metric (`planar_eq_smul_transport`, `planar_eq_smul_gm`).

Route: `untransport` (file `Reverse`) turns `E, E'` into strong γ-LQG metrics on `ℂ`
(`isStrongLQGMetric_untransport`); Gwynne–Miller uniqueness (`LQGMetric.theorem12_proved`, uniqueness clause of
`theorem12Shape`) gives `D_h = C D'_h` for every GFF plus a continuous function `h`; for `g` an LGF plus a continuous
function on `ℝ²`, `h = T⁻¹ g` is one (`isGFFPlusCont_ofR2`), and `untransport E (T⁻¹ g) = M⁻¹ (E g)`. The version with
all continuous `f` inside the almost sure event then follows from Weyl scaling (`weylScale_smul`).

The `distExp` forms (`*_distExp`) take the planar exponent identity `distExp 2 ξ_γ = 2/γ + γ/2` as the named hypothesis
`DistExpTwoStmt` (packet PR-DX2 proves it as `SmallParameterAllDim.distExp_two_xiGamma`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace SmallParameterAllDim.Planar

open HigherDimLFPP (Rd cToR2)
open HigherDimLQGMetric
open ConformalDimension.Planar

/-- The planar exponent identity of packet PR-DX2 (`SmallParameterAllDim.distExp_two_xiGamma`), as a named
statement. -/
def DistExpTwoStmt : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 2 → distExp 2 (LQGMetric.xiGamma γ) = 2 / γ + γ / 2

/-- The transported Gwynne–Miller metric is strong at `(ξ_γ, 2/γ + γ/2)` (ConformalDimension's
`isStrongExpMetric_transport`, with `((2 : ℕ) : ℝ) = 2`). -/
theorem isStrongExpMetric_transport' {γ : ℝ} {D : LQGMetric.DistC → LQGMetric.ContMetric}
    (hD : LQGMetric.IsStrongLQGMetric γ D) :
    IsStrongExpMetric 2 (LQGMetric.xiGamma γ) (2 / γ + γ / 2) (transport D) := by
  have h := isStrongExpMetric_transport hD
  rwa [Nat.cast_ofNat] at h

/-- Uniqueness at the level of `h` (no added function). -/
theorem planar_uniqueness_base {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Q : ℝ} (hQ : Q = 2 / γ + γ / 2)
    {E E' : DistRd 2 → ContMetric 2} (hE : IsStrongExpMetric 2 (LQGMetric.xiGamma γ) Q E)
    (hE' : IsStrongExpMetric 2 (LQGMetric.xiGamma γ) Q E') :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd 2), IsLGFPlusCont h P →
        ∀ᵐ ω ∂P, ∀ u v : Rd 2, (E' (h ω)).1 (u, v) = C * (E (h ω)).1 (u, v) := by
  obtain ⟨C, hC, hrel⟩ := (LQGMetric.theorem12_proved γ hγ0 hγ2).2 (untransport E') (untransport E)
    (isStrongLQGMetric_untransport hQ hE') (isStrongLQGMetric_untransport hQ hE)
  refine ⟨C, hC, fun P _ h hh => ?_⟩
  filter_upwards [hrel P (fun ω => ofR2 (h ω)) (isGFFPlusCont_ofR2 hh)] with ω hω u v
  have key := hω (cToR2.symm u) (cToR2.symm v)
  simpa only [untransport_apply, toR2_ofR2, LinearIsometryEquiv.apply_symm_apply] using key

/-- If a.s. `E'_h = C E_h`, then a.s. `E'_{h+f} = C E_{h+f}` simultaneously for all continuous `f` (Weyl scaling). -/
theorem ae_forall_addFun_of_ae {ξ Q : ℝ} {E E' : DistRd 2 → ContMetric 2}
    (hE : IsStrongExpMetric 2 ξ Q E) (hE' : IsStrongExpMetric 2 ξ Q E') {C : ℝ} (hC : 0 < C)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd 2)
    (hh : IsLGFPlusCont h P) (hrel : ∀ᵐ ω ∂P, ∀ u v : Rd 2, (E' (h ω)).1 (u, v) = C * (E (h ω)).1 (u, v)) :
    ∀ᵐ ω ∂P, ∀ f : C(Rd 2, ℝ), ∀ u v : Rd 2,
      (E' (addFun (h ω) f)).1 (u, v) = C * (E (addFun (h ω) f)).1 (u, v) := by
  filter_upwards [hrel, hE.weyl P h hh, hE'.weyl P h hh] with ω h0 hw hw' f u v
  have hmet : E' (h ω) = (E (h ω)).smul C hC := Subtype.ext (ContinuousMap.ext fun p => h0 p.1 p.2)
  have key := hw' f u v
  rw [hmet, weylScale_smul, hw f u v, ← ENNReal.ofReal_mul hC.le] at key
  exact ((ENNReal.ofReal_eq_ofReal_iff (ContMetric.nonneg _ _ _)
    (mul_nonneg hC.le (ContMetric.nonneg _ _ _))).1 key.symm)

/-- **Planar uniqueness (two assignments).** For `0 < γ < 2` and `Q = 2/γ + γ/2`, any two assignments with
`IsStrongExpMetric 2 ξ_γ Q` differ by a deterministic constant `C > 0`: for every LGF plus a continuous function `h` on
`ℝ²` (on any probability space), a.s., for every continuous `f` and all `u, v`, `E'_{h+f}(u, v) = C E_{h+f}(u, v)`.
This is the shape of `HigherDimLQGMetric.strongUniqueness` (`d ≥ 3`) at `d = 2`. -/
theorem planar_strongUniqueness {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Q : ℝ} (hQ : Q = 2 / γ + γ / 2)
    (E E' : DistRd 2 → ContMetric 2) (hE : IsStrongExpMetric 2 (LQGMetric.xiGamma γ) Q E)
    (hE' : IsStrongExpMetric 2 (LQGMetric.xiGamma γ) Q E') :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd 2), IsLGFPlusCont h P →
        ∀ᵐ ω ∂P, ∀ f : C(Rd 2, ℝ), ∀ u v : Rd 2,
          (E' (addFun (h ω) f)).1 (u, v) = C * (E (addFun (h ω) f)).1 (u, v) := by
  obtain ⟨C, hC, hrel⟩ := planar_uniqueness_base hγ0 hγ2 hQ hE hE'
  exact ⟨C, hC, fun P _ h hh => ae_forall_addFun_of_ae hE hE' hC P h hh (hrel P h hh)⟩

/-- **Planar uniqueness against a Gwynne–Miller metric.** For `0 < γ < 2`, every strong γ-LQG metric `D₀` of
Gwynne–Miller and every `E` with `IsStrongExpMetric 2 ξ_γ (2/γ + γ/2) E`: there is a deterministic `c > 0` with, for
every LGF plus a continuous function `h` on `ℝ²`, a.s., for all continuous `f` and all `u, v`,
`E_{h+f}(u, v) = c · (transport D₀)_{h+f}(u, v)`. -/
theorem planar_eq_smul_transport {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Q : ℝ} (hQ : Q = 2 / γ + γ / 2)
    {D₀ : LQGMetric.DistC → LQGMetric.ContMetric} (hD₀ : LQGMetric.IsStrongLQGMetric γ D₀)
    {E : DistRd 2 → ContMetric 2} (hE : IsStrongExpMetric 2 (LQGMetric.xiGamma γ) Q E) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd 2), IsLGFPlusCont h P →
        ∀ᵐ ω ∂P, ∀ f : C(Rd 2, ℝ), ∀ u v : Rd 2,
          (E (addFun (h ω) f)).1 (u, v) = c * (transport D₀ (addFun (h ω) f)).1 (u, v) := by
  have h0 : IsStrongExpMetric 2 (LQGMetric.xiGamma γ) Q (transport D₀) := by
    rw [hQ]; exact isStrongExpMetric_transport' hD₀
  exact planar_strongUniqueness hγ0 hγ2 hQ (transport D₀) E h0 hE

/-- **Planar uniqueness against the Gwynne–Miller metric (the LFPP limit).** For `0 < γ < 2` there is a strong γ-LQG
metric `D₀` (Gwynne–Miller Theorem 1.2: the limit in probability of rescaled LFPP for every GFF plus a bounded continuous
function) such that every `E` with `IsStrongExpMetric 2 ξ_γ (2/γ + γ/2) E` is `c · transport D₀` for a deterministic
`c > 0`, a.s. for every LGF plus a continuous function on `ℝ²`, simultaneously for all added continuous functions. -/
theorem planar_eq_smul_gm {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) :
    ∃ D₀ : LQGMetric.DistC → LQGMetric.ContMetric, LQGMetric.IsStrongLQGMetric γ D₀ ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → LQGMetric.DistC),
        LQGMetric.IsGFFPlusBddCont h P →
        LQGMetric.TendstoInProbLU P
          (fun ε ω => (LQGMetric.aEps (LQGMetric.xiGamma γ) ε)⁻¹ •
            LQGMetric.lfppDist (LQGMetric.xiGamma γ) ε (h ω))
          (𝓝[>] 0) (fun ω => (D₀ (h ω)).1)) ∧
      ∀ E : DistRd 2 → ContMetric 2, IsStrongExpMetric 2 (LQGMetric.xiGamma γ) (2 / γ + γ / 2) E →
        ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (h : Ω → DistRd 2), IsLGFPlusCont h P →
            ∀ᵐ ω ∂P, ∀ f : C(Rd 2, ℝ), ∀ u v : Rd 2,
              (E (addFun (h ω) f)).1 (u, v) = c * (transport D₀ (addFun (h ω) f)).1 (u, v) := by
  obtain ⟨D₀, hD₀, hconv⟩ := (LQGMetric.theorem12_proved γ hγ0 hγ2).1
  exact ⟨D₀, hD₀, hconv, fun E hE => planar_eq_smul_transport hγ0 hγ2 rfl hD₀ hE⟩

/-- **Planar uniqueness under the pinned field's law.** Same as `planar_strongUniqueness`, almost surely under
`normLGFLaw 2` (the law of the whole-plane LGF normalized by `h_1(0) = 0`). -/
theorem planar_strongUniqueness_normLGFLaw {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Q : ℝ}
    (hQ : Q = 2 / γ + γ / 2) (E E' : DistRd 2 → ContMetric 2)
    (hE : IsStrongExpMetric 2 (LQGMetric.xiGamma γ) Q E) (hE' : IsStrongExpMetric 2 (LQGMetric.xiGamma γ) Q E') :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ g ∂(normLGFLaw 2), ∀ f : C(Rd 2, ℝ), ∀ u v : Rd 2,
      (E' (addFun g f)).1 (u, v) = C * (E (addFun g f)).1 (u, v) := by
  obtain ⟨C, hC, hrel⟩ := planar_strongUniqueness hγ0 hγ2 hQ E E' hE hE'
  have hspec := normLGFLaw_spec 2 le_rfl
  have : IsProbabilityMeasure (normLGFLaw 2) := hspec.1
  exact ⟨C, hC, hrel (normLGFLaw 2) id hspec.2.1.1.isLGFPlusCont⟩

/-! ### The `distExp` forms (the statement surface `IsStrongExpMetric 2 ξ (distExp 2 ξ)`) -/

/-- `planar_strongUniqueness` at `Q = distExp 2 ξ_γ`, given the planar exponent identity. -/
theorem planar_strongUniqueness_distExp (hDX : DistExpTwoStmt) {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2)
    (E E' : DistRd 2 → ContMetric 2)
    (hE : IsStrongExpMetric 2 (LQGMetric.xiGamma γ) (distExp 2 (LQGMetric.xiGamma γ)) E)
    (hE' : IsStrongExpMetric 2 (LQGMetric.xiGamma γ) (distExp 2 (LQGMetric.xiGamma γ)) E') :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd 2), IsLGFPlusCont h P →
        ∀ᵐ ω ∂P, ∀ f : C(Rd 2, ℝ), ∀ u v : Rd 2,
          (E' (addFun (h ω) f)).1 (u, v) = C * (E (addFun (h ω) f)).1 (u, v) :=
  planar_strongUniqueness hγ0 hγ2 (hDX γ hγ0 hγ2) E E' hE hE'

/-- `planar_eq_smul_transport` at `Q = distExp 2 ξ_γ`, given the planar exponent identity. -/
theorem planar_eq_smul_transport_distExp (hDX : DistExpTwoStmt) {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2)
    {D₀ : LQGMetric.DistC → LQGMetric.ContMetric} (hD₀ : LQGMetric.IsStrongLQGMetric γ D₀)
    {E : DistRd 2 → ContMetric 2}
    (hE : IsStrongExpMetric 2 (LQGMetric.xiGamma γ) (distExp 2 (LQGMetric.xiGamma γ)) E) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd 2), IsLGFPlusCont h P →
        ∀ᵐ ω ∂P, ∀ f : C(Rd 2, ℝ), ∀ u v : Rd 2,
          (E (addFun (h ω) f)).1 (u, v) = c * (transport D₀ (addFun (h ω) f)).1 (u, v) :=
  planar_eq_smul_transport hγ0 hγ2 (hDX γ hγ0 hγ2) hD₀ hE

end SmallParameterAllDim.Planar
