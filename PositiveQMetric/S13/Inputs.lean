import PositiveQMetric.Assembly.Vocab

/-!
# The covariance clause at an arbitrary Q

Blueprint SV-13.6–SV-13.17, paper Definition 1.1(iv), text lines 129–132.
The shared four-clause predicate is `Assembly.PreStrong`. Its existing
covariance predicate specializes Q to Q(ξ); this file records the identical
clause with Q left arbitrary for Lemmas 13.1–13.2. It introduces no extra
axiom or geometric assumption.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace PositiveQMetric.S13

/-- SV-01.6–SV-01.9, (2.1)–(2.3): the actual fine distribution at cutoff r
and the whole smooth correction (including the pinning scalar) add to h.
The fine distribution's white-noise characterization is supplied separately
by F-0 `IsFineVersion`; this premise contains no metric estimate. -/
def FineDecompositionInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (h : Ω → Distribution d) (F : Scale → Ω → Distribution d)
    (G : Scale → Ω → C(Space d, ℝ)) : Prop :=
  ∀ r : Scale, Measurable (G r) ∧ ∀ᵐ ω ∂P,
    h ω = HigherDimLQGMetric.addFun (F r ω) (G r ω)

/-- The literal fifth strong clause, with arbitrary Q and fixed r,z outside
the almost-sure quantifier. All LGF-plus-dependent-continuous inputs are included. -/
def StrongCovarianceAt (p : Assembly.Parameters) (Q : ℝ) (D : Assembly.Rule p) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → Distribution p.d), HigherDimLQGMetric.IsLGFPlusCont g P →
      ∀ (r : Scale) (z : Space p.d), ∀ᵐ ω ∂P, ∀ x y,
        D (g ω) (r.1 • x + z, r.1 • y + z) =
          D (HigherDimLQGMetric.addConst (HigherDimLQGMetric.affineComp r.1 z (g ω))
            (Q * Real.log r.1)) (x, y)

/-- Exact specialization to the already shared source-Q covariance clause. -/
theorem strongCovarianceAt_sourceQ (p : Assembly.Parameters) (D : Assembly.Rule p) :
    StrongCovarianceAt p (Assembly.Q p) D ↔ Assembly.ExactCovariance p D := Iff.rfl

/-- SV-01.8–SV-01.11 and SV-02.1–SV-02.6 (paper Lemmas 2.1, 2.4, 2.5; packets
F-0/E-21), as used in SV-13.14, text lines 2839–2844: "The coarse field has
variance `O(m + 1)` and expected supremum `O(m + 1)`. Gaussian concentration
therefore gives [...]". For every closed cube `cbox 0 R`, the compact infimum
of the whole smooth correction at depth `m` (cutoff `2^{-m}`, including the
pinning scalar) has the Gaussian lower tail
`P[inf G_m < -C₀(m+1) - u] ≤ 2 exp(-u²/(C₂(m+1)))`, uniformly in `m` and
`u ≥ 0`. No independence between `G_m` and the fine field is asserted. -/
def SmoothCorrectionGaussianInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (G : Scale → Ω → C(Space d, ℝ)) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ C₀ C₂ : ℝ, 0 < C₀ ∧ 0 < C₂ ∧ ∀ m : ℕ, ∀ u : ℝ, 0 ≤ u →
    P {ω | sInf ((G ⟨(2 : ℝ) ^ (-(m : ℝ)), Real.rpow_pos_of_pos two_pos _⟩ ω) ''
        HigherDimLFPP.DGZ.cbox 0 R) < -C₀ * ((m : ℝ) + 1) - u} ≤
      ENNReal.ofReal (2 * Real.exp (-u ^ 2 / (C₂ * ((m : ℝ) + 1))))

/-- SV-01.8–SV-01.11 (paper Lemma 2.1, compact Gaussian correction tails;
packets F-0/E-21), as used in SV-13.15, text lines 2844–2845: "Removing the
scale-one smooth coarse field and applying Hölder's inequality". For every
closed cube, the compact supremum of the scale-one smooth correction (pinning
scalar included) is a.e. measurable and has finite exponential moments of
every positive order. -/
def SmoothCorrectionMomentInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (G : Scale → Ω → C(Space d, ℝ)) : Prop :=
  ∀ R : ℝ, 0 < R →
    AEMeasurable (fun ω => sSup ((G ⟨1, one_pos⟩ ω) '' HigherDimLFPP.DGZ.cbox 0 R)) P ∧
    ∀ t : ℝ, 0 < t → (∫⁻ ω, ENNReal.ofReal (Real.exp
      (t * sSup ((G ⟨1, one_pos⟩ ω) '' HigherDimLFPP.DGZ.cbox 0 R))) ∂P) < ⊤

end PositiveQMetric.S13
