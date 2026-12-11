import PositiveQMetric.Interfaces.I11Inputs
import PositiveQMetric.S18.ForwardAssembly
import PositiveQMetric.S14.ProfileDichotomy

/-!
# I11: canonical rigidity from the landed section results

Assembly row I11, the canonical part of Proposition 13.31 (text lines 4388–4512).
For a canonical `PreStrong` pair `(D,E)`, the proof composes these landed results:
1. SV-14.19, `S14.canonical_metric_bilipschitz` (Corollary 13.9). It uses SV-14.18
   in both orders and the deterministic pair `(0,e₁)` of Corollary 12.12.
2. Non-degeneracy of `D` at that pair: finite there, positive by separation.
3. The forward SV-18 assembly `s18_forward_scalar_unique`. It covers SV-18.2,
   SV-18.5, SV-18.6 and SV-18.13 here, and the backward prover's SV-18.24–25.
4. SV-18.23 from its predecessors, `s18_fixed_threshold_suppression_of_predecessors`.
Definition 1.1(iii) (`PreStrong.weyl`) supplies the simultaneous Weyl input of
step 3. The final squeeze is in `ℝ≥0∞` and includes infinite distances.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.Interfaces

open Assembly

theorem i11_two_le_dim (p : Parameters) : 2 ≤ p.d := by
  have := p.dimension; omega

instance i11Law_isProbabilityMeasure (p : Parameters) : IsProbabilityMeasure (i11Law p) :=
  (HigherDimLQGMetric.normLGFLaw_spec_holds p.d (i11_two_le_dim p)).1

theorem i11_isNormalizedLGF_id (p : Parameters) :
    HigherDimLQGMetric.IsNormalizedLGF (id : Distribution p.d → Distribution p.d) (i11Law p) :=
  (HigherDimLQGMetric.normLGFLaw_spec_holds p.d (i11_two_le_dim p)).2.1

/-- Corollary 12.12 at `U = univ` gives global finiteness of each fixed pair,
because the global distance is at most the internal one. -/
theorem i11_ae_lt_top_of_pointFiniteness {p : Parameters} {D : Rule p}
    (hfin : I11PointFinitenessInput p D) (x y : Space p.d) :
    ∀ᵐ h ∂i11Law p, i11Metric D h (x, y) < ∞ := by
  filter_upwards [hfin univ isOpen_univ isConnected_univ x (mem_univ _) y (mem_univ _)]
    with h hh
  have hle : i11Metric D h (x, y) ≤ internal (D h) univ x y :=
    LQGMetric.MetricGeometry.edist_le_internalEDist ((D h).toExtMetric.pt '' univ)
      ((D h).toExtMetric.pt x) ((D h).toExtMetric.pt y)
  exact lt_of_le_of_lt hle hh

/-- Non-degeneracy needed by SV-18.13. A deterministic pair of distinct points
is at finite distance a.s., and its distance is positive by separation. -/
theorem i11_nondeg {p : Parameters} {D : Rule p} {x y : Space p.d} (hxy : x ≠ y)
    (hfin : ∀ᵐ h ∂i11Law p, i11Metric D h (x, y) < ∞) :
    ¬ ∀ᵐ h ∂i11Law p, ∀ x' y', i11Metric D h (x', y') = 0 ∨ i11Metric D h (x', y') = ∞ := by
  intro hbad
  obtain ⟨h, hh, hlt⟩ := (hbad.and hfin).exists
  rcases hh x y with h0 | htop
  · exact hxy (((i11Metric D h).eq_zero_iff x y).mp h0)
  · exact hlt.ne htop

/-- Definition 1.1(iii) for a `PreStrong` rule under the pinned law, in the
simultaneous form SV-18.25 consumes. -/
theorem i11_weyl {p : Parameters} {D : Rule p} (hD : PreStrong p D) :
    S18SimultaneousWeylInput (i11Law p) p.ξ.1 (i11Metric D)
      (fun h f => i11Metric D (HigherDimLQGMetric.addFun h f)) := by
  filter_upwards [hD.weyl (i11Law p) id (i11_isNormalizedLGF_id p).1.isLGFPlusCont]
    with h hh f q
  exact hh f q.1 q.2

/-- SV-14.19 (Corollary 13.9) for the pair. It gives one deterministic
two-sided comparison `C⁻¹ D ≤ E ≤ C D`, and non-degeneracy of `D`. -/
theorem i11_comparison {p : Parameters} {D E : Rule p} {cD cE : ℝ → ℝ}
    (hcD : ∀ r, 0 < r → 0 < cD r) (hcE : ∀ r, 0 < r → 0 < cE r)
    (hDE : I11ProfileDenseInput p D E cD cE) (hED : I11ProfileDenseInput p E D cE cD)
    (hfinD : I11PointFinitenessInput p D) (hfinE : I11PointFinitenessInput p E) :
    ∃ C : ℝ, 0 < C ∧ LowerConst (i11Law p) (i11Metric D) (i11Metric E) C⁻¹ ∧
      UpperConst (i11Law p) (i11Metric D) (i11Metric E) C ∧
      ¬ ∀ᵐ h ∂i11Law p, ∀ x y, i11Metric D h (x, y) = 0 ∨ i11Metric D h (x, y) = ∞ := by
  have hxy : (0 : Space p.d) ≠ HigherDimLFPP.e₁ p.d :=
    (HigherDimLFPP.e₁_ne_zero (by have := p.dimension; omega)).symm
  have hfD := i11_ae_lt_top_of_pointFiniteness hfinD 0 (HigherDimLFPP.e₁ p.d)
  have hfE := i11_ae_lt_top_of_pointFiniteness hfinE 0 (HigherDimLFPP.e₁ p.d)
  obtain ⟨C, hC1, hcomp⟩ := S14.canonical_metric_bilipschitz (i11Law p)
    (i11Metric D) (i11Metric E) cD cE hcD hcE hDE hED hxy hfD hfE
  have hCpos : 0 < C := lt_of_lt_of_le one_pos hC1
  exact ⟨C, hCpos, ⟨inv_nonneg.mpr hCpos.le, hcomp.mono fun _ hh x y => (hh x y).1⟩,
    ⟨hCpos.le, hcomp.mono fun _ hh x y => (hh x y).2⟩, i11_nondeg hxy hfD⟩

/-- Proposition 13.31, canonical part, for one canonical `PreStrong` pair. Its
inputs are `I11PairInputs`. Both conclusions hold on one event: the scalar
identity on all base pairs, and its extension to every continuous Weyl
perturbation. -/
theorem i11_pair_scalar (p : Parameters) {D E : Rule p} (hD : PreStrong p D)
    (hE : PreStrong p E) (hin : I11PairInputs p D E) :
    ∃ a : ℝ, 0 < a ∧ ∀ᵐ h ∂i11Law p,
      (∀ x y, E h (x, y) = ENNReal.ofReal a * D h (x, y)) ∧
      ∀ (f : C(Space p.d, ℝ)) (x y : Space p.d),
        E (HigherDimLQGMetric.addFun h f) (x, y) =
          ENNReal.ofReal a * D (HigherDimLQGMetric.addFun h f) (x, y) := by
  obtain ⟨c, cD, cE, aUp, AUp, pUp, aRev, ARev, pRev, hc0, hcpos, hcD, hcE,
    haUp, haAUp, hpUp, haRev, haARev, hpRev, hdenseDE, hdenseED, hfinD, hfinE,
    hgeoD, hgeoE, htransDE, htransED, hlabelUp, hspanUp, hlabelRev, hspanRev,
    hcrossRev, hoccRev, hpred⟩ := hin
  obtain ⟨C₀, hC₀, hlow, hup, hnd⟩ := i11_comparison hcD hcE hdenseDE hdenseED hfinD hfinE
  have hs0 : ∀ r z h, 0 ≤ i11RawUnit p c r z h := fun r z h =>
    mul_nonneg (hc0 r) (Real.exp_pos _).le
  have hspos : ∀ R z h, 0 < R → 0 < i11RawUnit p c R z h := fun R z h hR =>
    mul_pos (hcpos R hR) (Real.exp_pos _)
  have hsupp : ∀ b₂ : ℝ, (i11Upper p D E)⁻¹ < b₂ →
      ((i11Upper p E D)⁻¹)⁻¹ / 2 ≤ b₂ → b₂ < ((i11Upper p E D)⁻¹)⁻¹ →
      S18FixedThresholdSuppressionInput (i11Law p) (i11Metric D) (i11Metric E)
        (fun R h => i11RawUnit p c R 0 h) (i11Upper p D E) AUp pUp ARev pRev b₂ := by
    intro b₂ h1 h2 h3
    rw [inv_inv] at h2 h3
    obtain ⟨ι, β, L, hP⟩ := hpred b₂ h1 h2 h3
    exact s18_fixed_threshold_suppression_of_predecessors (i11_two_le_dim p) (i11Law p) id
      (i11_isNormalizedLGF_id p) ι β L (i11Metric D) (i11Metric E) _ hpUp hP
  exact s18_forward_scalar_unique (i11Law p) (i11Metric D) (i11Metric E) (i11RawUnit p c)
    _ _ p.ξ.1 hs0 hspos (inv_pos.mpr hC₀) hlow hup hnd hgeoD hgeoE htransDE htransED
    haUp haAUp hpUp haRev haARev hpRev hlabelUp hspanUp hlabelRev hspanRev
    hcrossRev hoccRev hsupp (i11_weyl hD) (i11_weyl hE)

/-- Assembly row I11, conditional on the named section inputs `I11SectionInputs`.
The interface statement is unchanged. The implication uses no hypothesis on
the parameters beyond `3 ≤ d`, which `Parameters` carries. -/
theorem i11_holds (p : Parameters) (hSections : I11SectionInputs p) :
    CanonicalRigidityStatement p := by
  intro D E hD hDpre hE hEpre
  obtain ⟨a, ha, hae⟩ := i11_pair_scalar p hDpre hEpre (hSections D E hD hDpre hE hEpre)
  exact ⟨a, ha, hae.mono fun _ hh => hh.1⟩

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i11_comparison
#print axioms PositiveQMetric.Interfaces.i11_pair_scalar
#print axioms PositiveQMetric.Interfaces.i11_holds
