import ConformalDimension.Rooting.RootLocality
import ConformalDimension.Rooting.SingularWeylIdent
import ConformalDimension.Inputs.Proper

/-!
# The metric at a chaos-sampled root (ruling C10; packet PC4b, item 3)

Let `D` be a strong exponential metric at `(ξ, Q)`, `ξ > 0`, `0 < γ`, `γ² < 2d`, and `h` a normalized LGF on any
probability space. For Lebesgue-a.e. root `x`, almost surely, for EVERY continuous `g`,
`D(h + γK̄(x,·) + g) = e^{ξ(γK̄(x,·) + g)}·D(h)`,
the singular Weyl scaling (`singWeylScale`, weight `∞` at `x`) of the UNROOTED metric by the weight singular at `x`
(`ae_ae_rooted_eq_singWeylScale`; `g = 0`: `ae_ae_rooted_eq_singWeylScale_zero`).

Proof. Transfer (PC4a's `ae_rooted_null`, here in the predicate form `ae_ae_rooted_of_ae`) of the fixed null sets of
(I) length, (III) Weyl (simultaneous in `f`) and (II) locality for the countable family of rational balls, with the
locality versions chosen once for the field and all its cut-off rooted perturbations (`exists_locality_cut`). On a
rational ball `U ∌ x`, `R_x|_U = (h + ψ)|_U` for a continuous cut-off `ψ` (`restrictTo_add_insF_eq`), so
`D(R_x + g)(·,·;U) = D(h + ψ + g)(·,·;U)` with `D(h + ψ + g) = e^{ξ(ψ+g)}·D(h)`: the local Weyl model holds and
`IsLocalWeylModel.ofReal_eq_singWeylScale` identifies the two metrics (`D(R_x + g)` is a length metric by Weyl at the
rooted field; `ξ(γK̄(x,·) + g)` is bounded below near `x`).

Also transferred: properties (I), (III) at the rooted field (`ae_ae_rooted_length_weyl`), and properness and
geodesics (`ae_ae_rooted_proper_geodesic`, from `strong_proper_geodesic`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ConformalDimension.Rooting

open HigherDimLQGMetric GMCTilings.Normalizer LQGMetric.MetricGeometry
open HigherDimLFPP (Rd)

variable {d : ℕ}

section Transfer

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

/-- A property holding `normLGFLaw`-a.s. holds a.s. for every normalized LGF. -/
theorem ae_of_ae_normLGFLaw (hd : 2 ≤ d) (hh : IsNormalizedLGF h P) {p : DistRd d → Prop}
    (hp : ∀ᵐ g ∂(normLGFLaw d), p g) : ∀ᵐ ω ∂P, p (h ω) :=
  ae_of_ae_map hh.1.measurable.aemeasurable (by rwa [hh.map_eq_normLGFLaw hd])

/-- **Transfer of an almost sure property to the rooted field** at Lebesgue-a.e. root (PC4a's transfer lemma applied to
a measurable null set containing the exceptional set; no measurability of the property is needed). -/
theorem ae_ae_rooted_of_ae (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ ^ 2 < 2 * d)
    (hh : IsNormalizedLGF h P) {p : DistRd d → Prop} (hp : ∀ᵐ g ∂(normLGFLaw d), p g) :
    ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ᵐ ω ∂P, p (h ω + insF γ x) := by
  set N := toMeasurable (normLGFLaw d) {g | ¬ p g} with hNdef
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have h0 : P (h ⁻¹' N) = 0 := by
    rw [← Measure.map_apply hh.1.measurable hN, hh.map_eq_normLGFLaw hd, hNdef, measure_toMeasurable]
    exact ae_iff.1 hp
  filter_upwards [ae_rooted_null_of_subcritical hd hγ hγ2 hh hN h0] with x hx
  rw [ae_iff]
  refine measure_mono_null (fun ω hω => ?_) hx
  show h ω + insF γ x ∈ N
  exact subset_toMeasurable _ _ hω

end Transfer

section Main

variable {γ ξ Q : ℝ} {D : DistRd d → ContMetric d}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

/-- **Properties (I) and (III) at the rooted field**: for a.e. root `x`, a.s. `D(h + γK̄(x,·))` is a length metric and
`D(h + γK̄(x,·) + f) = e^{ξ f}·D(h + γK̄(x,·))` for every continuous `f`. -/
theorem ae_ae_rooted_length_weyl (hd : 2 ≤ d) (hγ : 0 < γ) (hγ2 : γ ^ 2 < 2 * d)
    (hD : IsStrongExpMetric d ξ Q D) (hh : IsNormalizedLGF h P) :
    ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ᵐ ω ∂P, (D (h ω + insF γ x)).IsLength ∧
      ∀ (f : C(Rd d, ℝ)) (z w : Rd d), weylScale ξ f (D (h ω + insF γ x)) z w =
        ENNReal.ofReal ((D (addFun (h ω + insF γ x) f)).1 (z, w)) := by
  have : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec d hd).1
  have hid := isLGFPlusCont_normLGFLaw hd
  refine ae_ae_rooted_of_ae (p := fun g => (D g).IsLength ∧ ∀ (f : C(Rd d, ℝ)) (z w : Rd d),
    weylScale ξ f (D g) z w = ENNReal.ofReal ((D (addFun g f)).1 (z, w))) hd hγ hγ2 hh ?_
  filter_upwards [hD.length _ id hid, hD.weyl _ id hid] with g h1 h2
  exact ⟨h1, h2⟩

/-- **Properness and geodesics at the rooted field** (`√(2d) < Q`): for a.e. root `x`, a.s. `D(h + γK̄(x,·))` is proper
and any two points are joined by a geodesic. -/
theorem ae_ae_rooted_proper_geodesic (hd : 2 ≤ d) (hγ : 0 < γ) (hγ2 : γ ^ 2 < 2 * d) (hξ : 0 < ξ)
    (hQ : Real.sqrt (2 * d) < Q) (hD : IsStrongExpMetric d ξ Q D) (hh : IsNormalizedLGF h P) :
    ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ᵐ ω ∂P, ProperSpace (D (h ω + insF γ x)).Space ∧
      ∀ y z : Rd d, ∃ (c : ℝ → Rd d) (T : ℝ), c 0 = y ∧ c T = z ∧
        IsGeodesicCurve ((D (h ω + insF γ x)).pt ∘ c) 0 T := by
  have : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec d hd).1
  exact ae_ae_rooted_of_ae hd hγ hγ2 hh
    (strong_proper_geodesic hd hξ hQ hD (normLGFLaw d) id (normLGFLaw_spec d hd).2.1.1)

/-- **The local Weyl model at the rooted field.** For Lebesgue-a.e. root `x`, almost surely: the unrooted metric
satisfies (III), and for every continuous `g`, `D(h + γK̄(x,·) + g)` is a length metric which, away from `x`, is locally
the Weyl scaling of `D(h)` by `e^{ξ(γK̄(x,·) + g)}` (`IsLocalWeylModel`). -/
theorem ae_ae_rooted_isLocalWeylModel (hd : 2 ≤ d) (hγ : 0 < γ) (hγ2 : γ ^ 2 < 2 * d)
    (hD : IsStrongExpMetric d ξ Q D) (hh : IsNormalizedLGF h P) :
    ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ᵐ ω ∂P,
      (∀ (f : C(Rd d, ℝ)) (z w : Rd d), weylScale ξ f (D (h ω)) z w =
        ENNReal.ofReal ((D (addFun (h ω) f)).1 (z, w))) ∧
      ∀ g : C(Rd d, ℝ), (D (addFun (h ω + insF γ x) g)).IsLength ∧
        IsLocalWeylModel ξ (fun y => insFun d γ x y + g y) x (D (h ω))
          (D (addFun (h ω + insF γ x) g)) := by
  have : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec d hd).1
  have hid := isLGFPlusCont_normLGFLaw hd
  have hloc := fun i j n k : ℕ => exists_locality_cut hd hD (ratBall d i j) γ n k
  choose F _ hF0 hF1 using hloc
  -- (a) the rooted field: length, Weyl, locality with the chosen versions
  have hA : ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ᵐ ω ∂P,
      (∀ (f : C(Rd d, ℝ)) (z w : Rd d), weylScale ξ f (D (h ω + insF γ x)) z w =
        ENNReal.ofReal ((D (addFun (h ω + insF γ x) f)).1 (z, w))) ∧
      ∀ i j n k : ℕ, ∀ z ∈ ratBall d i j, ∀ w ∈ ratBall d i j,
        (D (h ω + insF γ x)).internal (ratBall d i j) z w =
          F i j n k (restrictTo (ratBall d i j) (h ω + insF γ x)) z w := by
    refine ae_ae_rooted_of_ae (p := fun g => (∀ (f : C(Rd d, ℝ)) (z w : Rd d),
      weylScale ξ f (D g) z w = ENNReal.ofReal ((D (addFun g f)).1 (z, w))) ∧
      ∀ i j n k : ℕ, ∀ z ∈ ratBall d i j, ∀ w ∈ ratBall d i j,
        (D g).internal (ratBall d i j) z w = F i j n k (restrictTo (ratBall d i j) g) z w)
      hd hγ hγ2 hh ?_
    filter_upwards [hD.weyl _ id hid, ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
      ae_all_iff.2 fun n => ae_all_iff.2 fun k => hF0 i j n k] with g h2 h3
    exact ⟨h2, h3⟩
  -- (b) the unrooted field: Weyl
  have hB : ∀ᵐ ω ∂P, ∀ (f : C(Rd d, ℝ)) (z w : Rd d), weylScale ξ f (D (h ω)) z w =
      ENNReal.ofReal ((D (addFun (h ω) f)).1 (z, w)) :=
    ae_of_ae_normLGFLaw hd hh (hD.weyl _ id hid)
  -- (c) the cut-off perturbed fields: locality with the same versions
  have hC' : ∀ i j n k : ℕ, ∀ᵐ x ∂(volume : Measure (Rd d)), x ∈ Metric.ball (0 : Rd d) (k + 1) →
      ∀ᵐ ω ∂P, ∀ z ∈ ratBall d i j, ∀ w ∈ ratBall d i j,
        (D (addFun (h ω) (cutInsCM hd γ n x))).internal (ratBall d i j) z w =
          F i j n k (restrictTo (ratBall d i j) (addFun (h ω) (cutInsCM hd γ n x))) z w := by
    intro i j n k
    have h1 := hF1 i j n k
    rw [ae_restrict_iff' measurableSet_ball] at h1
    filter_upwards [h1] with x hx hxb
    exact ae_of_ae_normLGFLaw hd hh (hx hxb)
  have hC : ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ᵐ ω ∂P, ∀ i j n k : ℕ,
      x ∈ Metric.ball (0 : Rd d) (k + 1) → ∀ z ∈ ratBall d i j, ∀ w ∈ ratBall d i j,
        (D (addFun (h ω) (cutInsCM hd γ n x))).internal (ratBall d i j) z w =
          F i j n k (restrictTo (ratBall d i j) (addFun (h ω) (cutInsCM hd γ n x))) z w := by
    filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_all_iff.2 fun n =>
      ae_all_iff.2 fun k => hC' i j n k] with x hx
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_all_iff.2 fun n => ae_all_iff.2 fun k => ?_
    by_cases hxb : x ∈ Metric.ball (0 : Rd d) (k + 1)
    · filter_upwards [hx i j n k hxb] with ω hω _ using hω
    · exact Eventually.of_forall fun ω hxb' => absurd hxb' hxb
  filter_upwards [hA, hC] with x hAx hCx
  filter_upwards [hAx, hCx, hB] with ω hAω hLoc' hWh
  obtain ⟨hWR, hLocR⟩ := hAω
  refine ⟨hWh, fun g => ?_⟩
  set R := h ω + insF γ x with hR
  have hD₁W : ∀ a b, ENNReal.ofReal ((D (addFun R g)).1 (a, b)) = weylScale ξ g (D R) a b :=
    fun a b => (hWR g a b).symm
  refine ⟨isLength_of_eq_weylScale _ hD₁W, fun y hy => ?_⟩
  obtain ⟨i, j, n, hyU, hU⟩ := exists_ratBall hy
  have hxk : x ∈ Metric.ball (0 : Rd d) (⌈‖x‖⌉₊ + 1) := by
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
  have hψ₀U : ∀ u ∈ ratBall d i j, cutInsCM hd γ n x u = insFun d γ x u := fun u hu =>
    cutIns_eq_insFun (hU u hu)
  have hxU : x ∉ (ratBall d i j : Set (Rd d)) := fun hx => by
    have h1 := hU x hx
    rw [sub_self, norm_zero] at h1
    exact absurd h1 (not_le.2 (by positivity))
  have hψ₀W : ∀ a b, ENNReal.ofReal ((D (addFun (h ω) (cutInsCM hd γ n x))).1 (a, b)) =
      weylScale ξ (cutInsCM hd γ n x) (D (h ω)) a b := fun a b => (hWh _ a b).symm
  have hE' : ∀ a b, ENNReal.ofReal ((D (addFun (h ω) (cutInsCM hd γ n x + g))).1 (a, b)) =
      weylScale ξ g (D (addFun (h ω) (cutInsCM hd γ n x))) a b := fun a b => by
    rw [weylScale_of_eq_weylScale hψ₀W g a b, add_comm g]
    exact (hWh _ a b).symm
  have hRU : ∀ a ∈ (ratBall d i j : Set (Rd d)), ∀ b ∈ (ratBall d i j : Set (Rd d)),
      (D R).internal (ratBall d i j) a b =
        (D (addFun (h ω) (cutInsCM hd γ n x))).internal (ratBall d i j) a b := fun a ha b hb => by
    rw [hLocR i j n ⌈‖x‖⌉₊ a ha b hb, hR, restrictTo_add_insF_eq hd (ratBall d i j) (h ω) γ x hψ₀U,
      ← hLoc' i j n ⌈‖x‖⌉₊ hxk a ha b hb]
  refine ⟨ratBall d i j, cutInsCM hd γ n x + g, D (addFun (h ω) (cutInsCM hd γ n x + g)),
    (ratBall d i j).isOpen, hyU, hxU, fun u hu => ?_, fun a b => (hWh _ a b).symm,
    fun a _ b _ => ?_⟩
  · simp only [ContinuousMap.add_apply, hψ₀U u hu]
  · rw [← weylScaleOn_eq_internal _ hD₁W (ratBall d i j).isOpen, weylScaleOn_eq_of_internal_eq hRU,
      weylScaleOn_eq_internal _ hE' (ratBall d i j).isOpen]

/-- **Root identification (ruling C10).** For Lebesgue-a.e. root `x`, almost surely, for every continuous `g`, the
metric of the rooted field plus `g` is the singular Weyl scaling of the unrooted metric:
`D(h + γK̄(x,·) + g) = e^{ξ(γK̄(x,·) + g)}·D(h)`. -/
theorem ae_ae_rooted_eq_singWeylScale (hd : 2 ≤ d) (hγ : 0 < γ) (hγ2 : γ ^ 2 < 2 * d) (hξ : 0 < ξ)
    (hD : IsStrongExpMetric d ξ Q D) (hh : IsNormalizedLGF h P) :
    ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ᵐ ω ∂P, ∀ (g : C(Rd d, ℝ)) (z w : Rd d),
      ENNReal.ofReal ((D (addFun (h ω + insF γ x) g)).1 (z, w)) =
        singWeylScale ξ (fun y => insFun d γ x y + g y) x (D (h ω)) z w := by
  filter_upwards [ae_ae_rooted_isLocalWeylModel hd hγ hγ2 hD hh] with x hx
  filter_upwards [hx] with ω hω g z w
  exact (hω.2 g).2.ofReal_eq_singWeylScale (hω.2 g).1
    (exists_lower_insFun_add hd hγ.le hξ.le x g) z w

/-- The case `g = 0`: for a.e. root `x`, a.s. `D(h + γK̄(x,·)) = e^{ξγK̄(x,·)}·D(h)`. In particular the singular Weyl
scaling of the unrooted metric by the weight singular at `x` is (realized by) a continuous length metric inducing the
Euclidean topology. -/
theorem ae_ae_rooted_eq_singWeylScale_zero (hd : 2 ≤ d) (hγ : 0 < γ) (hγ2 : γ ^ 2 < 2 * d)
    (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D) (hh : IsNormalizedLGF h P) :
    ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ᵐ ω ∂P, ∀ z w : Rd d,
      ENNReal.ofReal ((D (h ω + insF γ x)).1 (z, w)) =
        singWeylScale ξ (insFun d γ x) x (D (h ω)) z w := by
  filter_upwards [ae_ae_rooted_eq_singWeylScale hd hγ hγ2 hξ hD hh] with x hx
  filter_upwards [hx] with ω hω z w
  have := hω 0 z w
  simpa only [addFun_zero, ContinuousMap.zero_apply, add_zero] using this

end Main

end ConformalDimension.Rooting
