import LocalMeasureNonexistence.Cone.Prop41
import LocalMeasureNonexistence.Adm.Phi
import LocalMeasureNonexistence.Infra.Affine

/-!
# CENTRE: infinite punctured-ball mass at every centre `z` (packet P-LM-CENTRE)

LM: `source/higher-dimensional-local-measure-nonexistence.pdf` (`.txt` l. 371–373: "The conclusion also holds with
`c = C`, since the normal law is absolutely continuous with respect to Lebesgue measure. By locality, it is a
probability-one property of the assignment to the restriction of `Φ_{ω,C}` to any fixed punctured ball."; l. 383–387:
"Translation covariance applied on `ℝ^d ∖ {z}` transfers the preceding conclusion to `G_z`. This proves (17). No axiom has
been applied to `G_z` on a domain containing its singularity."). Plan `planning/PACKETS-LM.md`, card CENTRE (Route R′
form); the headline `ae_psi_punc_infinite` is copied byte-for-byte from the normative probe
`planning/drafts/PLAN-LM/Probe.lean` (l. 377–387).

Graph nodes closed here (see the docstrings):
* `LM:prop4.1#c-equals-C` — `ae_prod_gaussian_punc_infinite` (carrier change `ν ⇝ P ⊗ N(0,1)`, then locality from `D*`
  to the punctured ball `B(0,r)∖{0}`).
* `LM:prop4.1` — the headline `ae_psi_punc_infinite`, in the form of contract GCR C5 ((17′): infinite mass of the
  translated field `Ψ_z = Φ_{·,C}(· − z)` on `B(z,r)∖{z}`; GCR-LM-1 amendment AM-GCRLM1-18).

Route. (i) PROP41 `prop41` gives (15) `ν`-a.e.; `P ⊗ N(0,1) ≪ P ⊗ dc = ν` (Mathlib `AbsolutelyContinuous.prod`,
`gaussianReal_absolutelyContinuous`), so (15) holds `P ⊗ N(0,1)`-a.s. (ii) Locality (2) for the admissible field
`Φ_{·,C}` on `D*` (ADM-PHI `isAdmissible_Phi`) and the subdomain `B(0,r)∖{0}`, with `A = B(0,r)∖{0}` (whose image in
`D*` is `puncSet r`). (iii) Covariance (3) for the admissible field `Φ_{·,C}|_{B(0,r)∖{0}}` (ADM
`isAdmissible_restrictOn`) with `f(x) = x − z` (`r = 1`, so the drift `Q log 1` vanishes) maps `B(z,r)∖{z}` onto
`B(0,r)∖{0}`; the field side is `Ψ_z|_{B(z,r)∖{z}}` (DIST `restrictOn_distAffine_restrictTo`, HDLM `affineComp_add`,
`affineComp_addConst`, and the translation identity `affineComp_one_neg_logIns`). Locality and covariance are applied
only on domains avoiding the singularity. The headline's `hm`, `hZ`, `hZlaw`, `hcoc`, `hpos` are used only through `prop41`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd)

namespace LocalMeasureNonexistence.Cone

variable {d : ℕ}

/-! ### The punctured balls and the translation `x ↦ x − z` -/

/-- `B(0,r)∖{0} ⊆ D*` (`LM:s4-domains`). -/
theorem puncBall_zero_le_dstar (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) : (puncBall hd 0 r hr).1 ≤ (dstar hd).1 :=
  fun _ hx => hx.2

/-- The inclusion `B(0,r)∖{0} ↪ D*` maps the whole punctured ball onto `puncSet r = {x ∈ D* : |x| < r}`. -/
theorem image_puncBall_zero (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) :
    (fun x : (puncBall hd 0 r hr).1 => (⟨x.1, puncBall_zero_le_dstar hd hr x.2⟩ : (dstar hd).1)) '' univ =
      puncSet hd r := by
  ext y
  simp only [image_univ, mem_range, puncSet, mem_ofPred_eq]
  constructor
  · rintro ⟨x, rfl⟩
    have hx : x.1 ∈ Metric.ball (0 : Rd d) r \ {0} := x.2
    simpa [Metric.mem_ball, dist_zero_right] using hx.1
  · intro hy
    have hy0 : (y : Rd d) ∈ ({0}ᶜ : Set (Rd d)) := y.2
    refine ⟨⟨y.1, ?_⟩, rfl⟩
    show (y : Rd d) ∈ Metric.ball (0 : Rd d) r \ {0}
    exact ⟨by simpa [Metric.mem_ball, dist_zero_right] using hy, hy0⟩

/-- `f(x) = 1·x + (−z)` maps `B(z,r)∖{z}` into `B(0,r)∖{0}` (LM l. 383–386: covariance on punctured domains). -/
theorem translate_mem_puncBall (hd : 2 ≤ d) (z : Rd d) {r : ℝ} (hr : 0 < r) :
    ∀ x ∈ (puncBall hd z r hr).1, (1 : ℝ) • x + -z ∈ (puncBall hd 0 r hr).1 := by
  intro x hx
  have hx' : x ∈ Metric.ball z r \ {z} := hx
  show (1 : ℝ) • x + -z ∈ Metric.ball (0 : Rd d) r \ {0}
  rw [one_smul, ← sub_eq_add_neg]
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
    exact hx'.1
  · intro h0
    exact hx'.2 (sub_eq_zero.1 h0)

/-- `x ↦ x − z` maps `B(z,r)∖{z}` onto `B(0,r)∖{0}`. -/
theorem image_translate_puncBall (hd : 2 ≤ d) (z : Rd d) {r : ℝ} (hr : 0 < r) :
    (fun x : (puncBall hd z r hr).1 =>
      (⟨(1 : ℝ) • x.1 + -z, translate_mem_puncBall hd z hr x.1 x.2⟩ : (puncBall hd 0 r hr).1)) '' univ = univ := by
  refine eq_univ_of_forall fun y => ?_
  have hy : (y : Rd d) ∈ Metric.ball (0 : Rd d) r \ {0} := y.2
  have hmem : (y : Rd d) + z ∈ (puncBall hd z r hr).1 := by
    show (y : Rd d) + z ∈ Metric.ball z r \ {z}
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
      simpa [Metric.mem_ball, dist_zero_right] using hy.1
    · intro h
      exact hy.2 (by simpa using h)
  refine ⟨⟨(y : Rd d) + z, hmem⟩, mem_univ _, ?_⟩
  apply Subtype.ext
  simp

/-! ### The translated field `Ψ_z` -/

/-- Translation of the logarithmic insertion: `log(1/|x − z|)` is `log(1/|·|)` composed with `x ↦ x − z`, as
distributions (pointwise identity; `1 ≤ d` for local integrability). -/
theorem affineComp_one_neg_logIns (hd : 2 ≤ d) (Q : ℝ) (z : Rd d) :
    affineComp 1 (-z) (GMCTilings.distOfFun (GMCTilings.logIns Q (0 : Rd d))) =
      GMCTilings.distOfFun (GMCTilings.logIns Q z) := by
  have h0 := GMCTilings.locallyIntegrable_logIns (by omega : 1 ≤ d) Q (0 : Rd d)
  have hz := GMCTilings.locallyIntegrable_logIns (by omega : 1 ≤ d) Q z
  ext φ
  rw [affineComp_apply, GMCTilings.distOfFun_apply h0, integral_testAffinePull_mul φ one_pos (-z),
    GMCTilings.distOfFun_apply hz, one_pow, inv_one, one_mul, one_mul]
  congr 1
  funext x
  simp [GMCTilings.logIns, sub_eq_add_neg]

/-- The whole-space field side of covariance (3) for `Φ`'s field `H_ω + c + Q log(1/|·|)` and `f(x) = x − z` (`r = 1`,
drift `Q log 1 = 0`) is the translated field `psiField Q z H (ω, c) = H_ω(· − z) + c + Q log(1/|· − z|)`. -/
theorem addConst_affineComp_one_neg_eq_psiField (hd : 2 ≤ d) (Q : ℝ) {Ω : Type*} (H : Ω → DistRd d) (z : Rd d)
    (p : Ω × ℝ) :
    addConst (affineComp 1 (-z) (addConst (H p.1) p.2 + GMCTilings.distOfFun (GMCTilings.logIns Q 0)))
        (Q * Real.log 1) = psiField Q z H p := by
  rw [affineComp_add, affineComp_addConst one_pos, affineComp_one_neg_logIns hd, Real.log_one, mul_zero, psiField]
  ext φ
  simp only [addConst_apply, add_apply]
  ring

/-! ### `LM:prop4.1#c-equals-C` and the headline -/

/-- **Carrier change `c ⇝ C`, then locality to a fixed punctured ball** (`LM:prop4.1#c-equals-C`, contract
`lm.prop4.1#c-equals-C` (v2 of GCR-LM-1: premise on `ĥ`); LM l. 371–373): (15) holds `(P ⊗ N(0,1))`-a.s. (`c = C`,
since `N(0,1) ≪ Leb`), and for each fixed `r > 0`, almost surely
`m^{B(0,r)∖{0}}_{Φ_{·,C}|B(0,r)∖{0}}(B(0,r)∖{0}) = ∞` (locality (2) for `Φ_{·,C}`, admissible on `D*`). -/
theorem ae_prod_gaussian_punc_infinite (hd : 2 ≤ d) (Q : ℝ) (m : Assignment d) (hm : ∀ U, Measurable (m U))
    (hloc : IsLocal hd m) (hcov : IsCovariant hd Q m) {E : Type} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] (Z : E → ℝ) (hZ : Measurable Z) (hZlaw : μ.map Z = gaussianReal 0 1)
    (H : (ℤ → E) → DistRd d) (hH : IsWholeSpaceLGF H (Measure.infinitePi fun _ : ℤ => μ))
    (hcoc : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℤ => μ),
      affineComp (Real.exp (-1)) 0 (H ω) = addConst (H (shiftZ ω)) (Z (ω 0)))
    (hpos : ¬ ∀ᵐ p ∂(hatP d), m (univD d) (restrictTo (univD d).1 (hatField p)) = 0) :
    (∀ᵐ p ∂((Measure.infinitePi fun _ : ℤ => μ).prod (gaussianReal 0 1)),
        ∀ r : ℝ, 0 < r → m (dstar hd) (Phi hd Q H p) (puncSet hd r) = ∞) ∧
      ∀ (r : ℝ) (hr : 0 < r), ∀ᵐ p ∂((Measure.infinitePi fun _ : ℤ => μ).prod (gaussianReal 0 1)),
        m (puncBall hd 0 r hr) (restrictOn (puncBall_zero_le_dstar hd hr) (Phi hd Q H p)) univ = ∞ := by
  set P : Measure (ℤ → E) := Measure.infinitePi fun _ : ℤ => μ with hP
  have hac : P.prod (gaussianReal 0 1) ≪ scaleNu μ :=
    (Measure.AbsolutelyContinuous.refl _).prod (gaussianReal_absolutelyContinuous 0 one_ne_zero)
  have h15 : ∀ᵐ p ∂(P.prod (gaussianReal 0 1)),
      ∀ r : ℝ, 0 < r → m (dstar hd) (Phi hd Q H p) (puncSet hd r) = ∞ :=
    hac.ae_le (prop41 hd Q m hm hloc hcov μ Z hZ hZlaw H hH hcoc hpos)
  refine ⟨h15, fun r hr => ?_⟩
  have hadm := Adm.isAdmissible_Phi hd Q P H hH
  filter_upwards [h15, hloc (dstar hd) (P.prod (gaussianReal 0 1)) (Phi hd Q H) hadm (puncBall hd 0 r hr)
    (puncBall_zero_le_dstar hd hr)] with p hp hl
  have h1 := hl univ MeasurableSet.univ
  rw [image_puncBall_zero hd hr, hp r hr] at h1
  exact h1.symm

/-- **CENTRE headline, (17′)** (`LM:prop4.1`, contract `lm.prop4.1` in the form of GCR C5 (AM-GCRLM1-18); LM
l. 371–373, 383–387): with `c = C ∼ N(0,1)`, locality to the punctured ball and translation covariance to the centre `z`:
the translated field `Ψ_z = H(· − z) + C + Q log(1/|· − z|)` has infinite mass on `B(z,r)∖{z}`, almost surely. -/
theorem ae_psi_punc_infinite (hd : 2 ≤ d) (Q : ℝ) (m : Assignment d) (hm : ∀ U, Measurable (m U))
    (hloc : IsLocal hd m) (hcov : IsCovariant hd Q m) {E : Type} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] (Z : E → ℝ) (hZ : Measurable Z) (hZlaw : μ.map Z = gaussianReal 0 1)
    (H : (ℤ → E) → DistRd d) (hH : IsWholeSpaceLGF H (Measure.infinitePi fun _ : ℤ => μ))
    (hcoc : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℤ => μ),
      affineComp (Real.exp (-1)) 0 (H ω) = addConst (H (shiftZ ω)) (Z (ω 0)))
    (hpos : ¬ ∀ᵐ p ∂(hatP d), m (univD d) (restrictTo (univD d).1 (hatField p)) = 0)
    (z : Rd d) (r : ℝ) (hr : 0 < r) :
    ∀ᵐ p ∂((Measure.infinitePi fun _ : ℤ => μ).prod (gaussianReal 0 1)),
      m (puncBall hd z r hr) (restrictTo (puncBall hd z r hr).1 (psiField Q z H p)) univ = ∞ := by
  set P : Measure (ℤ → E) := Measure.infinitePi fun _ : ℤ => μ with hP
  have hVU := puncBall_zero_le_dstar hd hr
  have hadmV : IsAdmissible hd (puncBall hd 0 r hr).1 (P.prod (gaussianReal 0 1))
      (fun p => restrictOn hVU (Phi hd Q H p)) :=
    Adm.isAdmissible_restrictOn hd hVU (Adm.isAdmissible_Phi hd Q P H hH)
  have hc := hcov (puncBall hd 0 r hr) (P.prod (gaussianReal 0 1)) _ hadmV (puncBall hd z r hr) (-z) 1 one_pos
    (translate_mem_puncBall hd z hr)
  filter_upwards [hc, (ae_prod_gaussian_punc_infinite hd Q m hm hloc hcov μ Z hZ hZlaw H hH hcoc hpos).2 r hr]
    with p hp hinf
  have h1 := hp univ MeasurableSet.univ
  rw [image_translate_puncBall hd z hr, hinf] at h1
  have hfield : restrictOn (V := (puncBall hd z r hr).1) (U := preOpens 1 (-z) (puncBall hd 0 r hr).1)
        (translate_mem_puncBall hd z hr) (distAffine one_pos.ne' (-z) (restrictOn hVU (Phi hd Q H p))) +
        Distribution.ofFun (puncBall hd z r hr).1 (fun _ => Q * Real.log 1) volume ⊤ =
      restrictTo (puncBall hd z r hr).1 (psiField Q z H p) := by
    rw [Phi, restrictOn_restrictTo, Infra.restrictOn_distAffine_restrictTo one_pos,
      addConst_affineComp_one_neg_eq_psiField hd]
  rw [← hfield]
  exact h1

end LocalMeasureNonexistence.Cone
