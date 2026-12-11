import PositiveQMetric.S11.LFPPModel
import PositiveQMetric.S11.DyadicDensity

/-!
# Inputs of §§12.1–12.4 owned by other parts of the paper, for the actual LFPP

SV-11.1 imports Theorem 11.1, Proposition 11.2 and Proposition 8.2 "in the required
geometries"; paper §12 opening, text lines 2154–2186. These are the only hypotheses of the
realization wiring `s11_lfpp_construction` (LFPPConstruction.lean). Each is stated for the actual
normalized LFPP `normalizedLFPP p ε h = a_ε⁻¹ D_h^ε` under the pinned field law `μ_h`
(`fieldLaw p`), with the pinned median normalizer `Assembly.a` (XR-1 F01: producers must supply
pinned-median units).

Lemma 2.1 is NOT an input any more: the crossing scaling law and the sphere-average variance are
proved from F-0 (`cubeCrossing_affine`, `wholeSpace_scaling`, `wholeSpace_largeSphere_variance`).
Lemma 2.9 is NOT an input: it is applied through E-24's proved
`e24_annular_density_from_fine_blocks`; Proposition 11.2 must supply its label hypotheses.

| input | source result | producer |
|---|---|---|
| `S11NormalizerRatioLFPP` | Theorem 11.1(1) | SV-10.10 |
| `S11InverseCrossingLFPP` | Theorem 11.1(2) | SV-10.9–SV-10.13 |
| `S11PointMomentLFPP` | (12.1) = Theorem 11.1(3), (11.2) | SV-10.12 |
| `S11Prop112` | Proposition 11.2 (success events, menus, Lemma 2.9 label hypotheses) | SV-10.14–SV-10.16 |
| `S11Prop82` | Proposition 8.2 / Theorem 11.1(4) (all-outcomes core network) | SV-08.4–SV-08.13 |
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S11

open Assembly

/-- The scale `2^j`. -/
def twoPowScale (j : ℕ) : Scale := ⟨(2 : ℝ) ^ j, by positivity⟩

/-- Theorem 11.1(1) (producer SV-10.10): `r a_(ε/r)/a_ε ≥ c_η r^(ξQ − η)` at `r = 2^j`, for all
sufficiently fine cutoffs. -/
def S11NormalizerRatioLFPP (p : Parameters) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, ∀ᶠ ε in smallScales,
    c * (2 : ℝ) ^ ((j : ℝ) * (p.ξ.1 * Q p - η)) ≤
      (2 : ℝ) ^ j * a p (divScale ε (twoPowScale j)) / a p ε

/-- Theorem 11.1(2) (producer SV-10.9–SV-10.13), in the geometries of SV-11.1: every inverse
moment of every fixed nested rational cube crossing, uniformly in sufficiently fine cutoffs. -/
def S11InverseCrossingLFPP (p : Parameters) : Prop :=
  ∀ V W : RationalCube p.d, closure V.openSet ⊆ W.openSet → ∀ q : ℝ, 0 < q →
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ᶠ ε in smallScales,
      ∫⁻ h, boundaryVal p ε V W h ^ (-q) ∂fieldLaw p ≤ K

/-- (12.1) = Theorem 11.1(3) / (11.2) (producer SV-10.12): small-point moments of the normalized
global distance on every bounded region (the global distance is below every internal one). -/
def S11PointMomentLFPP (p : Parameters) : Prop :=
  ∀ R : ℝ, ∃ q β C δ₀ ε₀ : ℝ, 0 < q ∧ 0 < β ∧ 0 ≤ C ∧ 0 < δ₀ ∧ 0 < ε₀ ∧
    ∀ x y : Space p.d, ‖x‖ ≤ R → ‖y‖ ≤ R → 0 < dist x y → dist x y ≤ δ₀ →
      ∀ ε : Scale, ε.1 < dist x y → ε.1 ≤ ε₀ →
        ∫⁻ h, normalizedLFPP p ε h (x, y) ^ q ∂fieldLaw p ≤ ENNReal.ofReal (C * dist x y ^ β)

/-- Proposition 11.2 (producer SV-10.14–SV-10.16) as imported in SV-11.1, for the cutoff sequence
`ε`: a fixed annular template (narrow band `a0 < b0` inside wide band `a1 < b1`), deterministic
finite rational menus, measurable success bits for every Lemma 2.9 parameter `(θ, M)`, the
all-arm attachment/connector implication of a successful bit for the actual prelimit metric,
and Lemma 2.9's own hypotheses for these bits (fine-block locality, small fine failure, coarse
transfer) on a white-noise realization of the field. -/
structure S11Prop112 (p : Parameters) (ε : ℕ → Scale) where
  a1 : {r : ℚ // 0 < r}
  a0 : {r : ℚ // 0 < r}
  b0 : {r : ℚ // 0 < r}
  b1 : {r : ℚ // 0 < r}
  lt10 : a1.1 < a0.1
  lt00 : a0.1 < b0.1
  lt01 : b0.1 < b1.1
  Θ : Type
  bit : Θ → ℝ → ℕ → (Fin p.d → ℚ) → ℕ → Distribution p.d → Bool
  measurable_bit : ∀ θ M n z m, Measurable (bit θ M n z m)
  menu : (Fin p.d → ℚ) → ℕ → Finset (Fin p.d → ℚ)
  menuSize : ℕ
  menu_card : ∀ z m, (menu z m).card ≤ menuSize
  menuRadius : ℝ
  menu_close : ∀ z m, ∀ v ∈ menu z m,
    dist (HigherDimLFPP.ratPt v) (HigherDimLFPP.ratPt z) ≤ menuRadius * (1 / 2 : ℝ) ^ m
  C0 : Θ → ℝ → ℝ≥0
  events : ∀ θ M n z m (h : Distribution p.d), bit θ M n z m h = true →
    S11PrelimitAttachmentEvent (contExtMetric (prelimitMetric p (ε n) h))
        (s11AnnularInner a0 (s11DyadicAnnulus z m)) (s11AnnularOuter b0 (s11DyadicAnnulus z m))
        (B_band (s11AnnularInner a1 (s11DyadicAnnulus z m))
          (s11AnnularOuter b1 (s11DyadicAnnulus z m))) (menu z m) (C0 θ M) ∧
      S11PrelimitConnectorEvent (contExtMetric (prelimitMetric p (ε n) h))
        (s11AnnularInner a0 (s11DyadicAnnulus z m)) (s11AnnularOuter b0 (s11DyadicAnnulus z m))
        (B_band (s11AnnularInner a1 (s11DyadicAnnulus z m))
          (s11AnnularOuter b1 (s11DyadicAnnulus z m))) (C0 θ M)
  ΩW : Type
  mΩW : MeasurableSpace ΩW
  PW : Measure ΩW
  probW : IsProbabilityMeasure PW
  W : HigherDimLFPP.WN p.d → ΩW → ℝ
  whiteNoise : HigherDimLFPP.IsWhiteNoise PW W
  kernel : NoiseKernel p.d
  γ : Scale
  R : ℝ
  la : ℝ
  lb : ℝ
  δ : ℝ
  hR : 0 ≤ R
  hla : 0 < la
  hlab : la < lb
  hδ : 0 ≤ δ
  hδsmall : δ < la / 8
  U : Set (HigherDimLFPP.Rd p.d)
  hU : ∀ u ∈ U, la < ‖WithLp.ofLp u‖ ∧ ‖WithLp.ofLp u‖ < lb
  labels : E24LabelSystem (Θ := Θ) PW W kernel γ R U δ
  scale : ℕ → Scale
  hscale : ∀ m, (scale m).1 = (1 / 2 : ℝ) ^ m
  cut : ℕ → ∀ m, labels.Cutoff (scale m)
  field : ΩW → Distribution p.d
  measurable_field : Measurable field
  field_law : PW.map field = fieldLaw p
  full_eq : ∀ θ M n z m, labels.full θ M (scale m) (cut n m) (HigherDimLFPP.ratPt z) =
    field ⁻¹' {h | bit θ M n z m h = true}

attribute [instance] S11Prop112.mΩW S11Prop112.probW

/-- The pathwise body of `B_PrelimitCoreNetworkInput` at one prelimit metric. -/
def S11CoreNetworkAt {d : ℕ} (E : ExtMetric (Space d)) (inner outer : RationalCube d)
    (K : Set (Space d)) (α M : ℝ≥0∞) : Prop :=
  ∀ (k : ℕ) (P : Fin k → ℝ → Space d) (a b : Fin k → ℝ),
    (∀ i, B_IsArm E inner outer (P i) (a i) (b i)) →
    ∃ (v : ℕ) (loc : Fin v → Space d) (net : FinitePathNetwork E K loc)
      (contact : Fin k → Fin v) (τ : Fin k → ℝ),
      (∀ i, contact i ∈ net.vertices ∧ τ i ∈ Icc (a i) (b i) ∧ loc (contact i) = P i (τ i)) ∧
      net.total ≤ α * ∑ i, E.len (P i) (a i) (b i) + M

/-- Proposition 8.2 / Theorem 11.1(4) (producer SV-08.4–SV-08.13) for the cutoff sequence `ε`:
countably many fixed core annuli, deterministic convergent relative factors `α_n`, measurable
masses `M_n` of the field with a uniform positive moment, and the all-outcomes prelimit network
estimate for every field sample at all sufficiently fine cutoffs. -/
structure S11Prop82 (p : Parameters) (ε : ℕ → Scale) where
  Core : Type
  countable : Countable Core
  I : Core → RationalCube p.d
  O : Core → RationalCube p.d
  Ipre : Core → RationalCube p.d
  Opre : Core → RationalCube p.d
  hIbuffer : ∀ c, closure (I c).openSet ⊆ (Ipre c).openSet
  hObuffer : ∀ c, closure (Opre c).openSet ⊆ (O c).openSet
  hIOpre : ∀ c, closure (Ipre c).openSet ⊆ (Opre c).openSet
  K : Core → Set (Space p.d)
  compact : ∀ c, IsCompact (K c)
  α : Core → ℕ → ℝ≥0∞
  αlim : Core → ℝ≥0∞
  tendsto_α : ∀ c, Tendsto (α c) atTop (𝓝 (αlim c))
  αlim_lt : ∀ c, αlim c < ∞
  mass : Core → ℕ → Distribution p.d → ℝ≥0∞
  measurable_mass : ∀ c n, Measurable (mass c n)
  mass_moment : ∀ c, ∃ q : ℝ, 0 < q ∧ ∃ Km : ℝ≥0∞, Km ≠ ∞ ∧
    ∀ n, ∫⁻ h, mass c n h ^ q ∂fieldLaw p ≤ Km
  network : ∀ c, ∀ᶠ n in atTop, ∀ h : Distribution p.d,
    S11CoreNetworkAt (contExtMetric (prelimitMetric p (ε n) h)) (Ipre c) (Opre c) (K c) (α c n)
      (mass c n h)

attribute [instance] S11Prop82.countable

end PositiveQMetric.S11
