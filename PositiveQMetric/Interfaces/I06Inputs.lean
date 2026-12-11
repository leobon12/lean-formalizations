import PositiveQMetric.Assembly.Interfaces

/-!
# Outstanding quantitative inputs for I06

These are conditional section-result obligations, not proved analytic exports.
The source uses the stationary high point quantile `b_t`; assembly uses the
lower median `a_ε` of the sphere-pinned field. Each contract below explicitly
requires the pinned-convolution consequence. Its producer must supply both
the indicated section result and the stationary-to-pinned adapter of audit
finding **XR-F01** (`planning/audits/XR-1.md`): the correction
`h*ρ_ε = X_t + g*ρ_ε − c` has Gaussian tails on fixed compacts (SV-01.11,
SV-02.9); probability splitting gives `0 < k ≤ a_ε/b_t ≤ K`; Hölder transfers
positive moments at a smaller order and inverse moments at every order.
Ruling Q14 assigns XR-F01 to the PR-SV-10 continuation. No equality of these
different normalizers is assumed. The `O(√(t+1))` log comparison of Lemma 2.7
(E-22) is not enough for any of these contracts (XR-F01).

All cutoffs in the last three contracts are real. A bound with a finite
`ENNReal` constant retains the source's finite-moment meaning.

**Discharged** (IF-06 continuation): the XR-F01 adapter is proved in
`I06CloseTransfer.lean` (`i06_inputs_of_stationary`: all four contracts from the
stationary §10 output `I06StationaryOutput`), and `I06Close.lean` assembles that
output for the actual field from §10 (`i06_holds_closed`, carrying
`I06Section10Input`). The contracts are kept as the interface between the two.
-/

set_option autoImplicit false
noncomputable section
open Set TopologicalSpace MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.Interfaces

open Assembly

/-- Producing step **SV-10.8**, "integer normalizer equivalence and ratio
bounds": "For every prescribed `η' > 0` there are
`c_{η'}, C_{η'} > 0` such that, for integers `0 ≤ s ≤ t`,
`c_{η'} 2^((χ-η')(t-s)) ≤ b_s/b_t ≤ C_{η'} 2^((χ+η')(t-s))`."

Required pinned-convolution form: the normalizer here is literally
`a p (dyadicScale n)`. Producer: PR-SV-10 (continuation), SV-10.8, followed by
the XR-F01 bounded comparison `k ≤ a_(2^-t)/b_t ≤ K`, through which the ratio
bounds pass with deterministic constants. The `O(√t)` log comparison of
Lemma 2.7 alone does not supply this uniform-ratio contract. -/
def I06IntegerNormalizerRatiosInput (p : Parameters) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ s t : ℕ, s ≤ t →
      c * (2 : ℝ) ^ ((χ p - η) * ((t : ℝ) - s)) ≤
          a p (dyadicScale s) / a p (dyadicScale t) ∧
      a p (dyadicScale s) / a p (dyadicScale t) ≤
          C * (2 : ℝ) ^ ((χ p + η) * ((t : ℝ) - s))

/-- Producing step **SV-10.10**, "fractional bridge and all-real (11.1)":
"There are `k_frac, K_frac > 0` with
`k_frac b_n ≤ b_{n+θ} ≤ K_frac b_n` for all `n ∈ ℕ, θ ∈ [0,1]`."

This contract requests only that fractional bridge, not the all-real ratio
conclusion, which is already proved by
`PositiveQMetric.s10_real_ratios_of_fractional_bridge`.
Required pinned-convolution form: both normalizers are the actual `a`.
Producer: PR-SV-10 (continuation), SV-10.9–10.10, followed by the XR-F01
bounded comparison at real cutoffs. Constants are uniform in the integer
cutoff and the fractional part. This is the fractional-bridge route that
XR-F09 designates; no uniform-in-θ record argument is assumed. -/
def I06FractionalNormalizerBridgeInput (p : Parameters) : Prop :=
  ∃ k K : ℝ, 0 < k ∧ 0 < K ∧
    ∀ (n : ℕ) (θ : ℝ≥0), θ ≤ 1 →
      k * a p (dyadicScale n) ≤ a p (dyadicScale (n + θ)) ∧
      a p (dyadicScale (n + θ)) ≤ K * a p (dyadicScale n)

/-- Producing step **SV-10.11**, "uniform inverse crossing tail and
moments": "For each `q' > 0`, there is `K_{A,q'} < ∞` with
`E[(b_t/D_t(across A))^{q'}] ≤ K_{A,q'}` for every `t ≥ 0`."

This is its finite extended-moment conclusion, specialized to a fixed
cubical annulus, in the required pinned-convolution form. The numerator is
the actual pinned median and `crossing` is assembly's unrestricted crossing.
Producer: PR-SV-10 (continuation), SV-10.11, then the XR-F01 adapter (inverse
moments transfer at every order by Hölder) on a bounded shell, with the
first/last-hit shell adapter of SV-04.1–04.3. The transfer must use a local
crossing subpath; a field bound on all space is not assumed. The sharper
tail estimate is not an input needed by I06. -/
def I06InverseCrossingMomentsInput (p : Parameters) : Prop :=
  ∀ (A : Annulus p.d) (q : ℝ), 0 < q →
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ t : ℝ≥0,
      (∫⁻ h, (ENNReal.ofReal (a p (dyadicScale t)) /
          crossing p (dyadicScale t) A h) ^ q
        ∂HigherDimLQGMetric.normLGFLaw p.d) ≤ K

/-- Producing step **SV-10.12**, "uniform deterministic endpoint bounds
and (11.2)": "There is a small `p > 0` ... for which every compact family
of buffered deterministic point geometries has uniformly bounded normalized
`2p` moments for all real `t ≥ 0`." Also, on each compact `K ⊂ U`,
"`E[(D_t(x,y;U)/b_t)^p] ≤ C ‖x-y‖^β`."

Required pinned-convolution form, retaining one common moment order and
one positive power. The geometry-independent power comes from
**SV-07.14–07.15**, where `β = min(p,κ) > 0` with `κ = p(ξQ−δ₀) − p²ξ²/2`
(paper, Lemma 7.5); only the constant and the local radius depend on the
compact subset/domain (the SV-10.12 sketch places `β` after the compact-set
binders, but its proof does not change it). Producers: PR-SV-07,
SV-07.7/07.14/07.15, and PR-SV-10 (continuation), SV-10.12, then the XR-F01
adapter. Cauchy–Schwarz halves the order: the source's bounded `2p` moments
and order-`p` Hölder bound give pinned `2q` and `q` bounds with `q = p/2` and
power `β/2`. This decrease of
moment order/power is made before the witnesses are selected.
`PositiveQMetric.Interfaces.i06_pinned_point_moment_transfer` is the checked
pointwise-domination/Hölder step of that adapter.

Singleton families give the first conjunct; finite buffered covers give
the second. Endpoints are deterministic, and no supremum over endpoints
is placed inside the expectation. -/
def I06EndpointMomentsInput (p : Parameters) : Prop :=
  ∃ q β : ℝ, 0 < q ∧ 0 < β ∧
    (∀ U : Opens (Space p.d), IsConnected (U : Set (Space p.d)) →
      ∀ (x y : Space p.d), x ∈ U → y ∈ U →
        ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ t : ℝ≥0,
          (∫⁻ h, (ENNReal.ofReal (a p (dyadicScale t))⁻¹ *
              lfppDistanceIn p.ξ.1 p.ρ (dyadicScale t) h U x y) ^ (2 * q)
            ∂HigherDimLQGMetric.normLGFLaw p.d) ≤ K) ∧
    ∀ U : Opens (Space p.d), IsConnected (U : Set (Space p.d)) →
      ∀ K : Set (Space p.d), IsCompact K → K ⊆ U →
        ∃ C r : ℝ, 0 < C ∧ 0 < r ∧
          ∀ t : ℝ≥0, ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ r →
            (∫⁻ h, (ENNReal.ofReal (a p (dyadicScale t))⁻¹ *
                lfppDistanceIn p.ξ.1 p.ρ (dyadicScale t) h U x y) ^ q
              ∂HigherDimLQGMetric.normLGFLaw p.d) ≤
                ENNReal.ofReal (C * ‖x - y‖ ^ β)

end PositiveQMetric.Interfaces
