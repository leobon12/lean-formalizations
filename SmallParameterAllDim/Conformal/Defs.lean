import HigherDimLQGMetric.Frozen.AddFun
import HigherDimLQGMetric.Frozen.ContMetricInternal
import HigherDimLQGMetric.Frozen.IsWholeSpaceLGF
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The vocabulary of the Möbius conformal input in `d ≥ 3` (packet C0 of `blueprint/C.md`)

G (`source/transverse-geodesics-every-dimension-2026-10-26.pdf`) uses, in its lower bounds (§9, Props 9.1–9.2, pp. 26–31),
the coordinate identity (1.3) (G p. 3):
for a Möbius map `ϕ : V → U`, smooth near the domains, `ψ = ϕ⁻¹`, `|Dψ(x)v| = σ_ψ(x)|v|`,
`D_h(x, y; V) = D_{h∘ψ + Q log σ_ψ}(ϕ x, ϕ y; U)`, internal metrics, one null event per fixed map.
G cites [C, Theorem 1.1, p. 2] (the 8-page note); the website version [C]
(`source/inputs/refC-website-higher-dimensional-conformal-covariance.pdf`, ruling D4) has it as Theorem 1.3 (p. 4,
(1.15)), with the transformed field `h^ϕ = h∘ϕ⁻¹ + (Q/d) log J_{ϕ⁻¹}` of (1.7) (p. 2), the distributional composition
`(h∘ϕ⁻¹, ρ) = (h, (ρ∘ϕ) J_ϕ)` (p. 2), and the distance identity (3.2) of Lemma 3.1 (p. 8),
`|ψx − ψy| = |x − y| (J_ψ(x) J_ψ(y))^{1/(2d)}`.

SV-C (`blueprint/C.md` §L, `planning/reports/SV-C.md` §3) found that G needs only the whole-space, Möbius-only, coupled
special case. This file fixes its vocabulary, modelled on the planar interface of SmallGammaGeodesics
(`SmallGammaGeodesics.CC.IsConfNbhd`, `IsConfPull`, `IsConfCoupling`, `confMetric`, `ConfCov`,
`SmallGammaGeodesics/Core/Interfaces.lean:34–80`), with `ℂ` replaced by `Rd d`, holomorphic injective maps by maps with
the Möbius distance identity, `|ϕ'|²` by `σ^d = J_ϕ` and `log |ϕ'|` by `log σ`:

* `IsMobNbhd ϕ σ W V` — `ϕ` is smooth on the open set `W ⊇ closure V` (`V` open, bounded) and satisfies the Möbius distance
  identity `‖ϕ x − ϕ y‖² = σ x σ y ‖x − y‖²` on `W` with a smooth positive scale `σ` (so `|Dϕ(x)v| = σ(x)|v|`);
* `IsMobPull ϕ σ W g τg` — `τg = 1_W σ^d (g∘ϕ)`, the test function with `⟨h∘ϕ⁻¹, g⟩ = ⟨h, τg⟩`;
* `IsMobCoupling Q ϕ σ W V h h̄ f` — `(h∘ψ + Q log σ_ψ)|_{ϕ(V)} = (h̄ + f)|_{ϕ(V)}`, tested;
* `mobMetric D ϕ V h̄ f z w := D_{h̄+f}(ϕ z, ϕ w; ϕ(V))` — the transported internal metric;
* `MobCovRd d ξ Q D` — the coupled whole-space Möbius covariance of `D` (the identity (1.3) for every map of the class).

Non-vacuity: `isMobNbhd_inversion` (the inversion `x ↦ x/‖x‖²` on every bounded open `V` with `0 ∉ closure V`) and
`isMobNbhd_bend` (every map `x ↦ O₂ (S_a (O₁ x))`, `S_a x = (x + ‖x‖² a)/(1 + 2⟪a, x⟫ + ‖a‖²‖x‖²)`, `O₁, O₂` linear
isometries — this contains G's bends `ϕ_u = O_θ ∘ S_{a_θ}` (G p. 27) and their inverses `ψ_u = S_{−a_θ} ∘ O_θ⁻¹`;
`bendS_neg_bendS` proves `S_{−a} ∘ S_a = id` off the pole).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace SmallParameterAllDim.Mob

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

/-! ## 1. The class of maps -/

/-- **The Möbius class on a neighbourhood** (G p. 3 before (1.3); [C] Lemma 3.1 (3.2), p. 8).
`W` is open, `V` is open and bounded with `closure V ⊆ W`; `ϕ` and the scale `σ` are smooth on `W`, `σ > 0` on `W`, and
the **Möbius distance identity** `‖ϕ x − ϕ y‖² = σ x · σ y · ‖x − y‖²` holds for all `x, y ∈ W`.
Then `|Dϕ(x)v| = σ(x)|v|` and `J_ϕ = σ^d` on `W` (packet C1), `ϕ` is injective on `W`, and `σ` is determined on `W` by `ϕ`
(`σ x² = lim_{y → x} ‖ϕ x − ϕ y‖² / ‖x − y‖²`); the values of `σ` off `W` are never used. Möbius maps whose poles lie
outside `W` are in the class (by (3.2)); the class is what [C]'s proof uses, so no group-word definition of "Möbius" is
needed (SV-C, `blueprint/C.md` §L). -/
structure IsMobNbhd {d : ℕ} (ϕ : Rd d → Rd d) (σ : Rd d → ℝ) (W V : Set (Rd d)) : Prop where
  isOpen_W : IsOpen W
  isOpen_V : IsOpen V
  isBounded_V : Bornology.IsBounded V
  closure_subset : closure V ⊆ W
  contDiffOn_map : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ϕ W
  contDiffOn_scale : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) σ W
  scale_pos : ∀ x ∈ W, 0 < σ x
  dist_sq : ∀ x ∈ W, ∀ y ∈ W, ‖ϕ x - ϕ y‖ ^ 2 = σ x * σ y * ‖x - y‖ ^ 2

/-! ## 2. Pullbacks, couplings, the transported metric -/

/-- **The Möbius pullback of a test function** ([C] p. 2 after (1.7): `(h∘ϕ⁻¹, ρ) = (h, (ρ∘ϕ) J_ϕ)`, with `J_ϕ = σ^d`):
`τg = 1_W · σ^d · (g∘ϕ)`. For `tsupport g ⊆ ϕ '' V` this is a test function supported in `V` (packet C2,
`exists_mobPull`), and `⟨h∘ϕ⁻¹, g⟩ = ⟨h, τg⟩`. -/
def IsMobPull {d : ℕ} (ϕ : Rd d → Rd d) (σ : Rd d → ℝ) (W : Set (Rd d)) (g τg : TestRd d) : Prop :=
  ∀ x, τg x = W.indicator (fun y => σ y ^ d * g (ϕ y)) x

/-- **The Möbius coupling** (G (1.3), p. 3; [C] (1.7), p. 2, with `(Q/d) log J_ψ = Q log σ_ψ`):
`(h∘ψ + Q log σ_ψ)|_{ϕ(V)} = (h̄ + f)|_{ϕ(V)}` with `ψ = ϕ⁻¹`, tested against every `g ∈ 𝓓(ℝ^d)` supported in `ϕ(V)`
after the substitution `y = ϕ x`: `⟨h∘ψ, g⟩ = ⟨h, τg⟩` and, since `σ_ψ(ϕ x) = 1/σ(x)`,
`∫ log σ_ψ(y) g(y) dy = −∫ log σ(x) τg(x) dx`. -/
def IsMobCoupling {d : ℕ} (Q : ℝ) (ϕ : Rd d → Rd d) (σ : Rd d → ℝ) (W V : Set (Rd d)) (h hbar : DistRd d)
    (f : C(Rd d, ℝ)) : Prop :=
  ∀ g τg : TestRd d, tsupport (g : Rd d → ℝ) ⊆ ϕ '' V → IsMobPull ϕ σ W g τg →
    h τg - Q * ∫ x, Real.log (σ x) * τg x = hbar g + ∫ y, f y * g y

/-- **The transported metric** (right side of G (1.3)): `D^ϕ(z, w) := D_{h̄+f}(ϕ z, ϕ w; ϕ(V))`, the internal metric of
`D_{h̄+f}` on the image domain `ϕ(V)`, read in the coordinates of `V`. -/
def mobMetric {d : ℕ} (D : DistRd d → ContMetric d) (ϕ : Rd d → Rd d) (V : Set (Rd d)) (hbar : DistRd d)
    (f : C(Rd d, ℝ)) (z w : Rd d) : ℝ≥0∞ :=
  (D (addFun hbar f)).internal (ϕ '' V) (ϕ z) (ϕ w)

/-! ## 3. The covariance statement -/

/-- **Whole-space Möbius covariance, coupled form** (G (1.3), p. 3, as used in §9, pp. 26–31; the whole-space Möbius case
of [C] Theorem 1.3 (1.15), p. 4). For every map of the class `IsMobNbhd ϕ σ W V` and every coupling, on one probability
space, of two whole-space LGFs `h`, `h̄` and a measurable continuous `f` with `(h∘ψ + Q log σ_ψ)|_{ϕ(V)} = (h̄ + f)|_{ϕ(V)}`
a.s., almost surely (one null set per map and coupling) for all `z, w ∈ V`:
`D_h(z, w; V) = D_{h̄+f}(ϕ z, ϕ w; ϕ(V))` (both directions, internal metrics).
`ξ` is a label only (the identity does not involve it); it records the Weyl exponent of the assignment, so the target
reads `MobCovRd d ξ (distExp d ξ) D` (packet C15). Planar model: `SmallGammaGeodesics.CC.ConfCov`. -/
def MobCovRd (d : ℕ) (_ξ Q : ℝ) (D : DistRd d → ContMetric d) : Prop :=
  ∀ (ϕ : Rd d → Rd d) (σ : Rd d → ℝ) (W V : Set (Rd d)), IsMobNbhd ϕ σ W V →
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h hbar : Ω → DistRd d) (f : Ω → C(Rd d, ℝ)),
    IsWholeSpaceLGF h P → IsWholeSpaceLGF hbar P → Measurable f →
    (∀ᵐ ω ∂P, IsMobCoupling Q ϕ σ W V (h ω) (hbar ω) (f ω)) →
    ∀ᵐ ω ∂P, ∀ z ∈ V, ∀ w ∈ V,
      (D (h ω)).internal V z w = mobMetric D ϕ V (hbar ω) (f ω) z w

/-! ## 4. Non-vacuity: the inversion -/

/-- the inversion `x ↦ x / ‖x‖²` in the unit sphere -/
def inv0 {d : ℕ} (x : Rd d) : Rd d := (‖x‖ ^ 2)⁻¹ • x

/-- its scale `σ(x) = 1/‖x‖²` -/
def inv0Scale {d : ℕ} (x : Rd d) : ℝ := (‖x‖ ^ 2)⁻¹

theorem inv0_dist_sq {d : ℕ} {x y : Rd d} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖inv0 x - inv0 y‖ ^ 2 = inv0Scale x * inv0Scale y * ‖x - y‖ ^ 2 := by
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  simp only [inv0, inv0Scale, norm_sub_sq_real, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, abs_inv, abs_pow, abs_norm, mul_pow]
  field_simp
  ring

theorem contDiffOn_inv0Scale {d : ℕ} : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (inv0Scale (d := d)) {0}ᶜ := by
  intro x hx
  have hx' : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
  exact ((contDiff_norm_sq ℝ).contDiffAt.inv hx').contDiffWithinAt

theorem contDiffOn_inv0 {d : ℕ} : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (inv0 (d := d)) {0}ᶜ :=
  contDiffOn_inv0Scale.smul contDiffOn_id

/-- **Non-vacuity of `IsMobNbhd`**: the inversion `x ↦ x/‖x‖²` (scale `1/‖x‖²`) is in the class on `W = ℝ^d ∖ {0}`, for
every bounded open `V` whose closure avoids `0`. -/
theorem isMobNbhd_inversion {d : ℕ} {V : Set (Rd d)} (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (h0 : (0 : Rd d) ∉ closure V) : IsMobNbhd inv0 inv0Scale ({0}ᶜ : Set (Rd d)) V where
  isOpen_W := isOpen_compl_singleton
  isOpen_V := hV
  isBounded_V := hVb
  closure_subset := fun x hx (h : x = 0) => h0 (h ▸ hx)
  contDiffOn_map := contDiffOn_inv0
  contDiffOn_scale := contDiffOn_inv0Scale
  scale_pos := fun _ hx => inv_pos.mpr (pow_pos (norm_pos_iff.mpr hx) 2)
  dist_sq := fun _ hx _ hy => inv0_dist_sq hx hy

/-! ## 5. Non-vacuity: G's bends `x ↦ O₂ (S_a (O₁ x))` -/

/-- the denominator `1 + 2⟪a, x⟫ + ‖a‖²‖x‖²` of `S_a` (G p. 27); it vanishes only at the pole `−a/‖a‖²` -/
def bendDen {d : ℕ} (a x : Rd d) : ℝ := 1 + 2 * ⟪a, x⟫ + ‖a‖ ^ 2 * ‖x‖ ^ 2

/-- `S_a x = (x + ‖x‖² a)/(1 + 2⟪a, x⟫ + ‖a‖²‖x‖²) = ι(ι x + a)`, `ι` the inversion (G p. 27, the non-rotation factor
of `ϕ_u`); `S_a` fixes `0`, has scale `1/bendDen a x`, and `S_{−a}` is its inverse away from the poles -/
def bendS {d : ℕ} (a x : Rd d) : Rd d := (bendDen a x)⁻¹ • (x + ‖x‖ ^ 2 • a)

theorem bendS_dist_sq {d : ℕ} (a : Rd d) {x y : Rd d} (hx : bendDen a x ≠ 0) (hy : bendDen a y ≠ 0) :
    ‖bendS a x - bendS a y‖ ^ 2 = (bendDen a x)⁻¹ * (bendDen a y)⁻¹ * ‖x - y‖ ^ 2 := by
  unfold bendS
  unfold bendDen at hx hy ⊢
  simp only [norm_sub_sq_real, norm_smul, norm_add_sq_real, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, Real.norm_eq_abs, abs_inv, mul_pow,
    sq_abs, abs_pow, abs_norm, inv_pow]
  rw [real_inner_comm x a, real_inner_comm y a, real_inner_comm a x, real_inner_comm a y]
  field_simp
  ring

theorem contDiff_bendDen {d : ℕ} (a : Rd d) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bendDen a) :=
  (contDiff_const.add (contDiff_const.mul (contDiff_const.inner ℝ contDiff_id))).add
    (contDiff_const.mul (contDiff_norm_sq ℝ))

/-- **Non-vacuity of `IsMobNbhd` for G's bends** (G p. 27): for every `a` and linear isometries `O₁, O₂`, the map
`x ↦ O₂ (S_a (O₁ x))` with scale `1/bendDen a (O₁ x)` is in the class on `W = {x | 0 < bendDen a (O₁ x)}` (the
complement of the pole `O₁⁻¹(−a/‖a‖²)`), for every bounded open `V` with `closure V ⊆ W`. With `O₁ = id`, `O₂ = O_θ`,
`a = a_θ` this is `ϕ_u`; with `O₁ = O_θ⁻¹`, `O₂ = id`, `a = −a_θ` it is `ψ_u = ϕ_u⁻¹`. -/
theorem isMobNbhd_bend {d : ℕ} (a : Rd d) (O₁ O₂ : Rd d ≃ₗᵢ[ℝ] Rd d) {V : Set (Rd d)} (hV : IsOpen V)
    (hVb : Bornology.IsBounded V) (hVW : closure V ⊆ {x | 0 < bendDen a (O₁ x)}) :
    IsMobNbhd (fun x => O₂ (bendS a (O₁ x))) (fun x => (bendDen a (O₁ x))⁻¹) {x | 0 < bendDen a (O₁ x)} V where
  isOpen_W := isOpen_lt continuous_const ((contDiff_bendDen a).continuous.comp O₁.continuous)
  isOpen_V := hV
  isBounded_V := hVb
  closure_subset := hVW
  contDiffOn_map := by
    intro x hx
    have hden : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => bendDen a (O₁ y)) x :=
      ((contDiff_bendDen a).comp O₁.toContinuousLinearEquiv.contDiff).contDiffAt
    have hnum : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => O₁ y + ‖O₁ y‖ ^ 2 • a) x :=
      (O₁.toContinuousLinearEquiv.contDiff.add
        ((contDiff_norm_sq ℝ).comp O₁.toContinuousLinearEquiv.contDiff |>.smul contDiff_const)).contDiffAt
    exact (O₂.toContinuousLinearEquiv.contDiff.contDiffAt.comp x
      ((hden.inv (ne_of_gt hx)).smul hnum)).contDiffWithinAt
  contDiffOn_scale := by
    intro x hx
    exact (((contDiff_bendDen a).comp O₁.toContinuousLinearEquiv.contDiff).contDiffAt.inv
      (ne_of_gt hx)).contDiffWithinAt
  scale_pos := fun x hx => inv_pos.mpr hx
  dist_sq := by
    intro x hx y hy
    have h := bendS_dist_sq a (ne_of_gt (show 0 < bendDen a (O₁ x) from hx))
      (ne_of_gt (show 0 < bendDen a (O₁ y) from hy))
    rw [← map_sub, LinearIsometryEquiv.norm_map, h, ← map_sub, LinearIsometryEquiv.norm_map]

/-- `‖S_a x‖² = ‖x‖²/bendDen a x` (the distance identity at `y = 0`, `S_a 0 = 0`) -/
theorem norm_bendS_sq {d : ℕ} (a x : Rd d) (hx : bendDen a x ≠ 0) :
    ‖bendS a x‖ ^ 2 = (bendDen a x)⁻¹ * ‖x‖ ^ 2 := by
  have h := bendS_dist_sq a hx (y := 0) (by simp [bendDen])
  simpa [bendS, bendDen] using h

/-- `bendDen (−a) (S_a x) = 1/bendDen a x`: `S_a` maps the regular set of `S_a` into that of `S_{−a}` -/
theorem bendDen_neg_bendS {d : ℕ} (a x : Rd d) (hx : bendDen a x ≠ 0) :
    bendDen (-a) (bendS a x) = (bendDen a x)⁻¹ := by
  have hn := norm_bendS_sq a x hx
  rw [bendDen, hn, norm_neg, inner_neg_left]
  have hi : ⟪a, bendS a x⟫ = (bendDen a x)⁻¹ * (⟪a, x⟫ + ‖x‖ ^ 2 * ‖a‖ ^ 2) := by
    simp only [bendS, real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq]
  rw [hi]
  unfold bendDen at hx ⊢
  field_simp
  ring

/-- `S_{−a}` inverts `S_a` off the pole (`S_a = ι ∘ τ_a ∘ ι`); hence G's `ψ_u = ϕ_u⁻¹` is `S_{−a_θ} ∘ O_θ⁻¹`, which
`isMobNbhd_bend` also covers -/
theorem bendS_neg_bendS {d : ℕ} (a x : Rd d) (hx : bendDen a x ≠ 0) :
    bendS (-a) (bendS a x) = x := by
  have hD := bendDen_neg_bendS a x hx
  have hn := norm_bendS_sq a x hx
  rw [bendS, hD, inv_inv, hn]
  conv_lhs => rw [bendS]
  simp only [smul_add, smul_neg, smul_smul, mul_inv_cancel_left₀ hx, mul_inv_cancel₀ hx, one_smul]
  abel
end SmallParameterAllDim.Mob
