import ConformalDimension.Planar.GFF
import ConformalDimension.Planar.Metric
import HigherDimLQGMetric.Frozen.IsStrongExpMetric
import LQGMetric.Statement.LQGMetric

/-!
# Gwynne–Miller's planar metric is a strong exponential metric on `ℝ²` (packet PD4, item (b); blueprint D §3.4 item 7)

For an assignment `D : 𝒟'(ℂ) → ContMetric(ℂ)`, `transport D := M ∘ D ∘ T⁻¹ : 𝒟'(ℝ²) → ContMetric(ℝ²)`
(`M = toR2Metric`, `T⁻¹ = ofR2`). **Item (b)** (`isStrongExpMetric_transport`): if `D` is a strong γ-LQG metric
(`LQGMetric.IsStrongLQGMetric γ D`), then `transport D` satisfies `IsStrongExpMetric 2 ξ_γ (2/γ + γ/2)`
(`ξ_γ = LQGMetric.xiGamma γ`). No restriction on `γ` is needed: the axioms correspond formula by formula.

Axiom by axiom, for `g` an LGF plus a continuous function on `ℝ²` and `h := T⁻¹ ∘ g` (a GFF plus a continuous function,
`isGFFPlusCont_ofR2`):
* measurability: composition of measurable maps;
* (I) length: `(ℂ, D_h)` and `(ℝ², M D_h)` are isometric (`isLength_toR2Metric`);
* (II) locality at `U`: GM's locality at `e⁻¹ U` gives `F`; take `F' k x y := F (T⁻¹_U k) (e⁻¹x) (e⁻¹y)`, using
  `(M D)(x, y; U) = D(e⁻¹x, e⁻¹y; e⁻¹U)` and `(T⁻¹ g)|_{e⁻¹U} = T⁻¹_U (g|_U)`;
* (III) Weyl scaling at `f`: GM's at `f ∘ e`, with `(e^{ξ f}·M D)(x,y) = (e^{ξ f∘e}·D)(e⁻¹x, e⁻¹y)` and
  `T⁻¹ (g + f) = T⁻¹ g + f ∘ e`;
* (IV) coordinate change at `(r, z)`: GM's at `(r, e⁻¹ z)`, with `e⁻¹(r u + z) = r e⁻¹u + e⁻¹z`,
  `T⁻¹(g(r·+z) + c) = (T⁻¹g)(r·+e⁻¹z) + c` and `Q γ = 2/γ + γ/2`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ConformalDimension.Planar

open HigherDimLFPP (Rd cToR2)

/-- **The transported assignment** `D' = M ∘ D ∘ T⁻¹ : 𝒟'(ℝ²) → ContMetric(ℝ²)`. -/
def transport (D : LQGMetric.DistC → LQGMetric.ContMetric) :
    HigherDimLQGMetric.DistRd 2 → HigherDimLQGMetric.ContMetric 2 :=
  fun g => toR2Metric (D (ofR2 g))

theorem transport_apply (D : LQGMetric.DistC → LQGMetric.ContMetric) (g : HigherDimLQGMetric.DistRd 2) :
    transport D g = toR2Metric (D (ofR2 g)) := rfl

/-- `D'_{T h} = M (D_h)`. -/
theorem transport_toR2 (D : LQGMetric.DistC → LQGMetric.ContMetric) (h : LQGMetric.DistC) :
    transport D (toR2 h) = toR2Metric (D h) := by
  rw [transport_apply, ofR2_toR2]

/-- The cell `e⁻¹(r u + z) = r e⁻¹(u) + e⁻¹(z)` in `ℂ`. -/
theorem cToR2_symm_smul_add (r : ℝ) (u z : Rd 2) :
    cToR2.symm (r • u + z) = (r : ℂ) * cToR2.symm u + cToR2.symm z := by
  rw [map_add, LinearIsometryEquiv.map_smul, Complex.real_smul]

/-- `((2 : ℕ) : ℝ)/γ + γ/2 = Q γ`. -/
theorem natCast_two_div_add_half (γ : ℝ) : ((2 : ℕ) : ℝ) / γ + γ / 2 = LQGMetric.Q γ := by
  rw [LQGMetric.Q, Nat.cast_ofNat]

/-- **Item (b).** Every strong γ-LQG metric of Gwynne–Miller, transported to `ℝ²`, is a strong exponential metric at
`(ξ_γ, 2/γ + γ/2)` in the sense of HigherDimLQGMetric. -/
theorem isStrongExpMetric_transport {γ : ℝ} {D : LQGMetric.DistC → LQGMetric.ContMetric}
    (hD : LQGMetric.IsStrongLQGMetric γ D) :
    HigherDimLQGMetric.IsStrongExpMetric 2 (LQGMetric.xiGamma γ) (((2 : ℕ) : ℝ) / γ + γ / 2) (transport D) where
  measurable := measurable_toR2Metric.comp (hD.measurable.comp measurable_ofR2)
  length := by
    intro Ω _ P _ g hg
    filter_upwards [hD.length P (fun ω => ofR2 (g ω)) (isGFFPlusCont_ofR2 hg)] with ω hω
    exact isLength_toR2Metric hω
  locality := by
    intro Ω _ P _ g hg U
    obtain ⟨F, hF, hae⟩ := hD.locality P (fun ω => ofR2 (g ω)) (isGFFPlusCont_ofR2 hg) (opensC U)
    refine ⟨fun k x y => F (ofR2On U k) (cToR2.symm x) (cToR2.symm y), ?_, ?_⟩
    · exact measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y =>
        ((measurable_pi_apply _).comp ((measurable_pi_apply _).comp hF)).comp (measurable_ofR2On U)
    · filter_upwards [hae] with ω hω
      intro z hz w hw
      have hz' : cToR2.symm z ∈ opensC U := by
        rw [mem_opensC, LinearIsometryEquiv.apply_symm_apply]; exact hz
      have hw' : cToR2.symm w ∈ opensC U := by
        rw [mem_opensC, LinearIsometryEquiv.apply_symm_apply]; exact hw
      have key := hω (cToR2.symm z) hz' (cToR2.symm w) hw'
      rw [restrictTo_ofR2] at key
      rw [transport_apply, internal_toR2Metric]
      exact key
  weyl := by
    intro Ω _ P _ g hg
    filter_upwards [hD.weyl P (fun ω => ofR2 (g ω)) (isGFFPlusCont_ofR2 hg)] with ω hω
    intro f z w
    rw [transport_apply, weylScale_toR2Metric, hω (f.comp eCM), transport_apply, toR2Metric_apply,
      ofR2_addFun]
  coord := by
    intro Ω _ P _ g hg r hr z
    filter_upwards [hD.coord P (fun ω => ofR2 (g ω)) (isGFFPlusCont_ofR2 hg) r hr (cToR2.symm z)] with ω hω
    intro u v
    rw [transport_apply, transport_apply, toR2Metric_apply, toR2Metric_apply, ofR2_addConst,
      ofR2_affineComp hr.ne', natCast_two_div_add_half, ← hω, cToR2_symm_smul_add, cToR2_symm_smul_add]

end ConformalDimension.Planar
