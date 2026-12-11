import PositiveQMetric.S06.Inputs
import PositiveQMetric.S06.FunctionalMeasurability
import PositiveQMetric.Lit.LSIWhiteNoiseTail
import PositiveQMetric.Lit.LSIWhiteNoiseLaw
import PositiveQMetric.Lit.LSIConditional

/-!
# Gaussian concentration of `log F` (Lemma 6.1 with Lemma 2.4)

SV-06.11, last two sentences ("Both conditional and unconditional Gaussian concentration follow
using Lemma 2.4"); Lemma 6.1, paper pp. 26–27, text lines 1374–1378 and 1423–1437.

The Cameron–Martin bound of `S06/LogFShift.lean` is a bound along shift orbits
`v ↦ log F(H + ⟨g,v⟩, X + ⟨q,v⟩)` of arbitrary continuous base fields. Lemma 2.4 (landed as
`PositiveQMetric.Lit.whiteNoise_concentration`, LIT-LSI) is stated for functionals of the
white-noise coordinates `(W(vₖ))ₖ` of an orthonormal family, with a Lipschitz bound on finite
coordinate sections. The two are connected by a realization `R` of the fields as a function of
these coordinates which is covariant under finite Cameron–Martin shifts
(`S06CoordinateCovariant`):

* `s06_logF_sectional_lipschitz` (proved, no input): for **every** covariant realization the
  finite-section Lipschitz constant of `log(F/Cₙ)` has square at most `D(k+1+λ²)`, with `D`
  chosen before `m,n,k`, the target datum, the base fields and `λ`. With a coarse family `v`
  (inside a subspace `S`) and the projected terminal kernel this is the coarse bound; the
  constant is the same, independent of any fixed fine realization.
* `s06_logF_concentration`: the sharp tail (2.11) for the actual `log(F/Cₙ)` on the original
  probability space, from Lemma 2.4, whenever the fields are a.s. equal to such a realization of
  the white-noise coordinates. The existence of the realization is the §2 input
  `S02CoordinateRealizationInput` (`S06/Inputs.lean`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set
open GaussianLQG GaussianLQG.GaussLp
open scoped NNReal RealInnerProductSpace

namespace PositiveQMetric

theorem s06_coordShift_sub {d : ℕ} (v : ℕ → WhiteNoiseIndex d) (j : ℕ) (x x' : Fin j → ℝ) :
    s06_coordShift v j x - s06_coordShift v j x' = s06_coordShift v j (x - x') := by
  simp only [s06_coordShift, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

/-- For an orthonormal family the coordinate shift is an isometry of Euclidean space. -/
theorem s06_norm_coordShift {d : ℕ} {v : ℕ → WhiteNoiseIndex d} (hv : Orthonormal ℝ v)
    (j : ℕ) (x : EuclideanSpace ℝ (Fin j)) :
    ‖s06_coordShift v j x.ofLp‖ = ‖x‖ := by
  have hvj : Orthonormal ℝ (fun i : Fin j => v i) := hv.comp _ Fin.val_injective
  have h1 : ‖s06_coordShift v j x.ofLp‖ ^ 2 = ∑ i, x.ofLp i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    unfold s06_coordShift
    rw [hvj.inner_sum]
    simp [sq]
  have h2 : ‖x‖ ^ 2 = ∑ i, x.ofLp i ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [Real.norm_eq_abs, sq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h1.trans h2.symm)

theorem s06_lipschitz_coordShift {d : ℕ} {v : ℕ → WhiteNoiseIndex d} (hv : Orthonormal ℝ v)
    (j : ℕ) : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin j) => s06_coordShift v j x.ofLp) := by
  apply LipschitzWith.of_dist_le_mul
  intro x x'
  rw [dist_eq_norm, dist_eq_norm, s06_coordShift_sub, NNReal.coe_one, one_mul]
  have := s06_norm_coordShift hv j (x - x')
  simp only [WithLp.ofLp_sub] at this
  exact this.le

/-- The normalized logarithm `log(F/Cₙ)` of the source functional at a pair of fields. -/
def s06_logRatioF {d : ℕ} (T : NetworkGeometry d) (ξ α : ℝ) (m n : ℕ) (C : Scale)
    (lam : NetworkPenaltyParameter) (HX : (ℕ → C(Space d, ℝ)) × C(Space d, ℝ)) : ℝ :=
  Real.log (s06_fieldF T ξ α HX.1 HX.2 m n C lam / C.val)

/-- **SV-06.11, sectional Cameron–Martin bound.** One constant `D`, chosen before all cutoffs,
target data, base fields and `λ`: for every shift-covariant coordinate realization, `log(F/Cₙ)`
is `√(D(k+1+λ²))`-Lipschitz on almost every finite coordinate section, where `k` controls the
terminal point kernel (`k = n` for the full field, `k = K` for a coarse family with the projected
kernel). -/
theorem s06_logF_sectional_lipschitz {d : ℕ} (K : NoiseKernel d)
    {CW cI : ℝ} (hCW : 0 ≤ CW) (hcI : 0 < cI) (ξ : ℝ) {V : ℝ} (hV : 0 < V) :
    ∃ D : ℝ, 0 < D ∧ ∀ (m n k : ℕ) (T : NetworkGeometry d),
      m ≤ n →
      (∀ i, ∀ x ∈ T.target i, ‖x - T.center i‖ ≤ CW * (2 : ℝ) ^ (-(m : ℝ))) →
      (∀ i, cI * (2 : ℝ) ^ (-(m : ℝ)) ≤ T.right i - T.left i) →
      ∀ (α : ℝ) (q : C(Space d, WhiteNoiseIndex d)),
      (∀ x ∈ T.ambient, ‖q x‖ ^ 2 ≤ V * ((k : ℝ) + 1)) →
      ∀ (C : Scale) (lam : NetworkPenaltyParameter) (v : ℕ → WhiteNoiseIndex d),
      Orthonormal ℝ v →
      ∀ R : Coord → (ℕ → C(Space d, ℝ)) × C(Space d, ℝ), S06CoordinateCovariant K q v R →
      ∀ j : ℕ, ∀ᵐ y ∂stdP,
        LipschitzWith (Real.toNNReal (Real.sqrt (D * ((k : ℝ) + 1 + lam.val ^ 2))))
          (fun x : EuclideanSpace ℝ (Fin j) =>
            s06_logRatioF T ξ α m n C lam (R (joinN j x.ofLp y))) := by
  obtain ⟨D, hD, horbit⟩ := s06_exists_logF_orbit_lipschitz K hCW hcI ξ hV
  refine ⟨D, hD, ?_⟩
  intro m n k T hmn htarget hlen α q hq C lam v hv R hR j
  filter_upwards [hR j] with y hy
  set H := (R (joinN j 0 y)).1
  set X := (R (joinN j 0 y)).2
  have h := horbit m n k T hmn htarget hlen α X H q hq C lam
  have hcomp := h.comp (s06_lipschitz_coordShift hv j)
  rw [mul_one] at hcomp
  apply LipschitzWith.of_dist_le_mul
  intro x x'
  have hF (z : EuclideanSpace ℝ (Fin j)) : s06_logRatioF T ξ α m n C lam (R (joinN j z.ofLp y)) =
      Real.log (networkF T (s06_fieldDensity ξ (s06_shiftTerminalField X q
          (s06_coordShift v j z.ofLp)))
        (fun i => s06_fieldBarrier (s06_shiftContinuousField K H (s06_coordShift v j z.ofLp))
          m n (T.center i) α) C lam) - Real.log C.val := by
    unfold s06_logRatioF s06_fieldF
    rw [hy z.ofLp, Real.log_div (networkF_pos T _ _ C lam).ne' C.property.ne']
  rw [hF x, hF x', dist_sub_right]
  exact hcomp.dist_le_mul x x'

/-- **SV-06.11 with Lemma 2.4 (unconditional concentration).** If the fields are a.s. a
shift-covariant realization of the white-noise coordinates of an orthonormal family, the
literal `log(F/Cₙ)` satisfies (2.11) with `L² = D(k+1+λ²)`; `D` is chosen before every cutoff,
target datum and `λ`. -/
theorem s06_logF_concentration {d : ℕ} (K : NoiseKernel d)
    {CW cI : ℝ} (hCW : 0 ≤ CW) (hcI : 0 < cI) (ξ : ℝ) {V : ℝ} (hV : 0 < V) :
    ∃ D : ℝ, 0 < D ∧ ∀ (m n k : ℕ) (T : NetworkGeometry d),
      m ≤ n →
      (∀ i, ∀ x ∈ T.target i, ‖x - T.center i‖ ≤ CW * (2 : ℝ) ^ (-(m : ℝ))) →
      (∀ i, cI * (2 : ℝ) ^ (-(m : ℝ)) ≤ T.right i - T.left i) →
      ∀ (α : ℝ) (q : C(Space d, WhiteNoiseIndex d)),
      (∀ x ∈ T.ambient, ‖q x‖ ^ 2 ≤ V * ((k : ℝ) + 1)) →
      ∀ (C : Scale) (lam : NetworkPenaltyParameter)
        {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {W : WhiteNoiseIndex d → Ω → ℝ}, IsWhiteNoise P W →
      ∀ (v : ℕ → WhiteNoiseIndex d), Orthonormal ℝ v →
      ∀ R : Coord → (ℕ → C(Space d, ℝ)) × C(Space d, ℝ), Measurable R →
        S06CoordinateCovariant K q v R →
      ∀ (H : ℕ → Ω → C(Space d, ℝ)) (X : Ω → C(Space d, ℝ)),
        (∀ᵐ ω ∂P, ((fun k => H k ω), X ω) = R (fun i => W (v i) ω)) →
        Integrable (fun ω => s06_logRatioF T ξ α m n C lam ((fun k => H k ω), X ω)) P →
      ∀ u : ℝ, 0 ≤ u →
        P.real {ω | u < |s06_logRatioF T ξ α m n C lam ((fun k => H k ω), X ω) -
          ∫ ω', s06_logRatioF T ξ α m n C lam ((fun k => H k ω'), X ω') ∂P|} ≤
          2 * Real.exp (-u ^ 2 / (2 * (D * ((k : ℝ) + 1 + lam.val ^ 2)))) := by
  obtain ⟨D, hD, hsec⟩ := s06_logF_sectional_lipschitz K hCW hcI ξ hV
  refine ⟨D, hD, ?_⟩
  intro m n k T hmn htarget hlen α q hq C lam Ω _ P W hW v hv R hRm hR H X hHX hint u hu
  have hlaw := PositiveQMetric.Lit.whiteNoise_orthonormal_hasLaw hW hv
  set coords : Ω → Coord := fun ω i => W (v i) ω with hcoords
  set G : Coord → ℝ := fun y => s06_logRatioF T ξ α m n C lam (R y) with hG
  -- measurability of the coordinate functional
  have hGm : Measurable G := by
    have hX : Measurable (fun y => (R y).2) := measurable_snd.comp hRm
    have hH (k : ℕ) : Measurable (fun y => (R y).1 k) :=
      (measurable_pi_apply k).comp (measurable_fst.comp hRm)
    have := measurable_s06_fieldF T hX hH ξ α m n C ⟨lam.val, lam.property⟩
    exact Real.measurable_log.comp (this.div_const _)
  -- the actual variable equals the coordinate functional almost surely
  have hae : (fun ω => s06_logRatioF T ξ α m n C lam ((fun k => H k ω), X ω)) =ᵐ[P]
      (G ∘ coords) := by
    filter_upwards [hHX] with ω hω
    simp only [Function.comp_apply, hG, hcoords, hω]
  -- integrability transfers to the canonical Gaussian space
  have hGi : Integrable G stdP := by
    have h1 : Integrable (G ∘ coords) P := hint.congr hae
    rw [← hlaw.map_eq]
    exact (integrable_map_measure hGm.aestronglyMeasurable hlaw.aemeasurable).mpr h1
  -- the sectional Lipschitz bound and Lemma 2.4
  set L : ℝ≥0 := Real.toNNReal (Real.sqrt (D * ((k : ℝ) + 1 + lam.val ^ 2))) with hL
  have hLsec : ∀ j : ℕ, ∀ᵐ y ∂stdP, LipschitzWith L
      (fun x : EuclideanSpace ℝ (Fin j) => G (joinN j x.ofLp y)) :=
    hsec m n k T hmn htarget hlen α q hq C lam v hv R hR
  have htail := PositiveQMetric.Lit.whiteNoise_concentration hW hv hGm hGi hLsec hu
  have hL2 : (L : ℝ) ^ 2 = D * ((k : ℝ) + 1 + lam.val ^ 2) := by
    rw [hL, Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  rw [hL2] at htail
  have hint_eq : ∫ ω', s06_logRatioF T ξ α m n C lam ((fun k => H k ω'), X ω') ∂P =
      ∫ ω', G (fun i => W (v i) ω') ∂P := integral_congr_ae hae
  rw [hint_eq]
  refine le_of_eq_of_le (measureReal_congr ?_) htail
  filter_upwards [hae] with ω hω
  change (u < |_ - _|) = (u < |_ - _|)
  rw [hω]
  rfl

/-- **SV-06.11, coarse noise with fixed fine noise.** For a fixed fine sample `f`, let the
fields be a shift-covariant realization of the *coarse* white-noise coordinates (an orthonormal
family `v` of coarse vectors; `q` the projected terminal kernel, so `‖q x‖² ≤ V(K+1)`). Then for
almost every fine sample the finite-section Lipschitz constant has square at most `D(K+1+λ²)`,
with the same `D` as in the full bound, independent of the fine realization. -/
theorem s06_logF_coarse_sectional_lipschitz {d : ℕ} (K : NoiseKernel d)
    {CW cI : ℝ} (hCW : 0 ≤ CW) (hcI : 0 < cI) (ξ : ℝ) {V : ℝ} (hV : 0 < V) :
    ∃ D : ℝ, 0 < D ∧ ∀ (m n k : ℕ) (T : NetworkGeometry d),
      m ≤ n →
      (∀ i, ∀ x ∈ T.target i, ‖x - T.center i‖ ≤ CW * (2 : ℝ) ^ (-(m : ℝ))) →
      (∀ i, cI * (2 : ℝ) ^ (-(m : ℝ)) ≤ T.right i - T.left i) →
      ∀ (α : ℝ) (q : C(Space d, WhiteNoiseIndex d)),
      (∀ x ∈ T.ambient, ‖q x‖ ^ 2 ≤ V * ((k : ℝ) + 1)) →
      ∀ (C : Scale) (lam : NetworkPenaltyParameter) (v : ℕ → WhiteNoiseIndex d),
      Orthonormal ℝ v →
      ∀ {S : Type*} [MeasurableSpace S] (ν : Measure S)
        (R : S × Coord → (ℕ → C(Space d, ℝ)) × C(Space d, ℝ)),
        (∀ᵐ f ∂ν, S06CoordinateCovariant K q v (fun y => R (f, y))) →
      ∀ᵐ f ∂ν, ∀ j : ℕ, ∀ᵐ y ∂stdP,
        LipschitzWith (Real.toNNReal (Real.sqrt (D * ((k : ℝ) + 1 + lam.val ^ 2))))
          (fun x : EuclideanSpace ℝ (Fin j) =>
            s06_logRatioF T ξ α m n C lam (R (f, joinN j x.ofLp y))) := by
  obtain ⟨D, hD, hsec⟩ := s06_logF_sectional_lipschitz K hCW hcI ξ hV
  refine ⟨D, hD, ?_⟩
  intro m n k T hmn htarget hlen α q hq C lam v hv S _ ν R hR
  filter_upwards [hR] with f hf
  exact hsec m n k T hmn htarget hlen α q hq C lam v hv (fun y => R (f, y)) hf

/-- **SV-06.11 with the conditional Lemma 2.4.** Conditional on the fine data `f` (the
canonical independent product `ν ⊗ stdP` of fine data and coarse coordinates), `log(F/Cₙ)`
satisfies (2.11) with `L² = D(K+1+λ²)` for `ν`-almost every `f`, centered at the coarse
conditional mean; `D` does not depend on the fine realization. -/
theorem s06_logF_conditional_concentration {d : ℕ} (K : NoiseKernel d)
    {CW cI : ℝ} (hCW : 0 ≤ CW) (hcI : 0 < cI) (ξ : ℝ) {V : ℝ} (hV : 0 < V) :
    ∃ D : ℝ, 0 < D ∧ ∀ (m n k : ℕ) (T : NetworkGeometry d),
      m ≤ n →
      (∀ i, ∀ x ∈ T.target i, ‖x - T.center i‖ ≤ CW * (2 : ℝ) ^ (-(m : ℝ))) →
      (∀ i, cI * (2 : ℝ) ^ (-(m : ℝ)) ≤ T.right i - T.left i) →
      ∀ (α : ℝ) (q : C(Space d, WhiteNoiseIndex d)),
      (∀ x ∈ T.ambient, ‖q x‖ ^ 2 ≤ V * ((k : ℝ) + 1)) →
      ∀ (C : Scale) (lam : NetworkPenaltyParameter) (v : ℕ → WhiteNoiseIndex d),
      Orthonormal ℝ v →
      ∀ {S : Type*} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
        (R : S × Coord → (ℕ → C(Space d, ℝ)) × C(Space d, ℝ)), Measurable R →
        (∀ᵐ f ∂ν, S06CoordinateCovariant K q v (fun y => R (f, y))) →
        Integrable (fun p => s06_logRatioF T ξ α m n C lam (R p)) (ν.prod stdP) →
      ∀ᵐ f ∂ν, ∀ u : ℝ, 0 ≤ u →
        (((ProbabilityTheory.Kernel.id : ProbabilityTheory.Kernel S S) ×ₖ
            ProbabilityTheory.Kernel.const S stdP) f).real
          {p | u < |s06_logRatioF T ξ α m n C lam (R p) -
            ∫ y, s06_logRatioF T ξ α m n C lam (R (p.1, y)) ∂stdP|} ≤
          2 * Real.exp (-u ^ 2 / (2 * (D * ((k : ℝ) + 1 + lam.val ^ 2)))) := by
  obtain ⟨D, hD, hsec⟩ := s06_logF_coarse_sectional_lipschitz K hCW hcI ξ hV
  refine ⟨D, hD, ?_⟩
  intro m n k T hmn htarget hlen α q hq C lam v hv S _ ν _ R hRm hR hint
  have hGm : Measurable (fun p => s06_logRatioF T ξ α m n C lam (R p)) := by
    have hX : Measurable (fun p => (R p).2) := measurable_snd.comp hRm
    have hH (k : ℕ) : Measurable (fun p => (R p).1 k) :=
      (measurable_pi_apply k).comp (measurable_fst.comp hRm)
    have := measurable_s06_fieldF T hX hH ξ α m n C ⟨lam.val, lam.property⟩
    exact Real.measurable_log.comp (this.div_const _)
  have hL := hsec m n k T hmn htarget hlen α q hq C lam v hv ν R hR
  have h := PositiveQMetric.Lit.conditionalGaussian_concentration hGm hint hL
  have hL2 : ((Real.toNNReal (Real.sqrt (D * ((k : ℝ) + 1 + lam.val ^ 2))) : ℝ)) ^ 2 =
      D * ((k : ℝ) + 1 + lam.val ^ 2) := by
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  filter_upwards [h] with f hf u hu
  have := hf u hu
  rwa [hL2] at this

end PositiveQMetric

#print axioms PositiveQMetric.s06_norm_coordShift
#print axioms PositiveQMetric.s06_logF_sectional_lipschitz
#print axioms PositiveQMetric.s06_logF_concentration
#print axioms PositiveQMetric.s06_logF_coarse_sectional_lipschitz
#print axioms PositiveQMetric.s06_logF_conditional_concentration
