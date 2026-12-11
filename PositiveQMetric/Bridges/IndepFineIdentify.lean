import PositiveQMetric.S11.NoiseKeepingHstage

/-!
# INDEP-1: SV-12.13 identification of the coarse-deleted fine metric on the noise-keeping coupling

Proposition 12.17, paper pp. 49–50: "Weighted buffered reconstruction identifies the actual limiting
fine-field coordinates as those of `e^{−ξ g_s} · D` on smaller buffers." PR-SV-11's `ae_code` gives
the limiting intrinsic code of the **full** metric as a function of the limiting noise (through the
coarse correction) and the buffer's own fine coordinates. The fine labels of Lemma 2.9 use the
**coarse-deleted** metric `e^{−ξ G_s} · D`. Its intrinsic distances need no noise at all: they are
limits of the buffer's own fine coordinates at the dense indices approximating `0`.

* `fineWeighted_tendsto_lim` (deterministic, on a §§12.1–12.4 realization): for `G_k → G'`
  locally uniformly and `U` bounded by `N`,
  `D.weightedDistOn (e^{−ξ G'}) U (p, q) = lim_m ⨅_V liminf_k a_k⁻¹ D^{ε_k}_{h_k + (𝒢_{j_m} − G_k)}(p, q; V)`
  with `j_m = coarseIdx 0 N m`. The proof uses `weightedDistOn_eq_liminf_fine` (PR-SV-11), the
  weight composition `ExtMetric.weighted_comp` and `internal_weighted`, and
  `tendsto_weightedDistOn_of_small`.
* `SrcCoupling.ae_fineArray` (on the noise-keeping coupling of the source model): almost surely,
  for every scale `s`, rational polycube `U` bounded by `N` and rational pair in `U`, the
  `e^{−ξ G_s}`-weighted intrinsic distance of the Borel limit metric in `U` is
  `lim_m ⨅_V fineLim (s, coarseIdx 0 N m, V, p, q)`. This is a measurable function of the
  limiting fine coordinates at scale `s` with polycubes `V ⋐ U` only (`measurable_fineArrayLim`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal
open HigherDimLQGMetric (addFun ofCont)

namespace PositiveQMetric.Bridges

open Assembly S11

/-- **Coarse-deleted weighted distance from fine coordinates, on a realization.** -/
theorem fineWeighted_tendsto_lim {d : ℕ} (ρr : S11Realization d) (hd : 0 < d)
    (ξ : ℝ) (ρ : Mollifier d) (ε : ℕ → Scale) (hε : Tendsto (fun k => (ε k).1) atTop (𝓝 0))
    (c : ℕ → Scale) (h : ℕ → Distribution d)
    (hDn : ∀ k, ρr.Dext k = normalizedApproximation ξ ρ (ε k) (c k) (h k))
    (G : ℕ → C(Space d, ℝ)) (G' : C(Space d, ℝ))
    (hG : ∀ K : Set (Space d), IsCompact K →
      TendstoUniformlyOn (fun k => (G k : Space d → ℝ)) G' atTop K)
    {U : Set (Space d)} (hU : IsOpen U) {N : ℕ} (hUN : ∀ x ∈ U, ‖x‖ < N) (p q : Fin d → ℚ)
    (hp : HigherDimLFPP.ratPt p ∈ U) (hq : HigherDimLFPP.ratPt q ∈ U) :
    Tendsto (fun m : ℕ => ⨅ V : BufferPolycube U (HigherDimLFPP.ratPt p) (HigherDimLFPP.ratPt q),
        liminf (fun k => ENNReal.ofReal (c k).1⁻¹ * lfppDistanceIn ξ ρ (ε k)
          (addFun (h k) (coarseDense d (coarseIdx (0 : C(Space d, ℝ)) N m) - G k))
          V.1.openSet (HigherDimLFPP.ratPt p) (HigherDimLFPP.ratPt q)) atTop) atTop
      (𝓝 ((ρr.limit hd).weightedDistOn (fun z => Real.exp (-ξ * G' z)) U
        (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q))) := by
  set D := ρr.limit hd with hDdef
  have hval : Continuous D.val := sv12_continuous_val (ρr.metric hd) (ρr.metricBallsBoundedInput hd)
  set g : ℕ → C(Space d, ℝ) := fun m => coarseDense d (coarseIdx (0 : C(Space d, ℝ)) N m) with hgdef
  -- the m-th term is a weighted distance of the limit
  have heq : ∀ m : ℕ, (⨅ V : BufferPolycube U (HigherDimLFPP.ratPt p) (HigherDimLFPP.ratPt q),
      liminf (fun k => ENNReal.ofReal (c k).1⁻¹ * lfppDistanceIn ξ ρ (ε k)
        (addFun (h k) (g m - G k)) V.1.openSet (HigherDimLFPP.ratPt p)
          (HigherDimLFPP.ratPt q)) atTop) =
      D.weightedDistOn (fun z => Real.exp (ξ * (g m - G') z)) U
        (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q) := by
    intro m
    refine (weightedDistOn_eq_liminf_fine ρr hd ξ ρ ε hε c h hDn
      (fun k => g m - G k) (g m - G') (fun K hK => ?_) hU p q hp hq).symm
    have := (hG K hK)
    rw [Metric.tendstoUniformlyOn_iff] at this ⊢
    intro η hη
    filter_upwards [this η hη] with k hk x hx
    have := hk x hx
    simp only [ContinuousMap.sub_apply]
    rw [Real.dist_eq] at this ⊢
    rw [show g m x - G' x - (g m x - G k x) = G k x - G' x by ring, abs_sub_comm]
    exact this
  -- the base weight and its weighted metric
  set w : Space d → ℝ := fun z => Real.exp (-ξ * G' z) with hwdef
  have hwc : Continuous w := Real.continuous_exp.comp (continuous_const.mul G'.continuous)
  have hw : Continuous (w ∘ D.val) := hwc.comp hval
  have hwpos : ∀ z, 0 < w z := fun z => Real.exp_pos _
  set W := D.weighted w hw hwpos with hWdef
  have hcomp : ∀ m : ℕ, D.weightedDistOn (fun z => Real.exp (ξ * (g m - G') z)) U
      (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q) =
      W.weightedDistOn (fun z => Real.exp (ξ * g m z)) U
        (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q) := by
    intro m
    set v : Space d → ℝ := fun z => Real.exp (ξ * g m z) with hvdef
    have hvc : Continuous v := Real.continuous_exp.comp (continuous_const.mul (g m).continuous)
    have hv : Continuous (v ∘ D.val) := hvc.comp hval
    have hvpos : ∀ z, 0 < v z := fun z => Real.exp_pos _
    have e1 := W.internal_weighted v (hv.comp (D.continuous_from_weighted w hw hwpos)) hvpos U
      ⟨HigherDimLFPP.ratPt p, hp⟩ ⟨HigherDimLFPP.ratPt q, hq⟩
    have e2 := D.internal_weighted (fun z => v z * w z) (hv.mul hw)
      (fun z => mul_pos (hvpos z) (hwpos z)) U ⟨HigherDimLFPP.ratPt p, hp⟩ ⟨HigherDimLFPP.ratPt q, hq⟩
    have e3 := D.weighted_comp w v hw hv hwpos hvpos
    rw [e3] at e1
    rw [← e1, e2]
    apply D.weightedDistOn_congr_weight U
    intro z _
    simp only [hvdef, hwdef, ContinuousMap.sub_apply]
    rw [← Real.exp_add]
    ring_nf
  -- small perturbations of the weight
  have hsmall : ∀ (m : ℕ), ∀ z ∈ U, |g m z| ≤ 1 / ((m : ℝ) + 1) := by
    intro m z hz
    have h1 := abs_sub_le_coarseDist (0 : C(Space d, ℝ)) (g m) (hUN z hz)
    have h2 := coarseIdx_spec (0 : C(Space d, ℝ)) N m
    simp only [ContinuousMap.zero_apply, zero_sub, abs_neg] at h1
    exact h1.trans h2.le
  have hlim := tendsto_weightedDistOn_of_small W ξ U
    (⟨HigherDimLFPP.ratPt p, hp⟩ : U) (⟨HigherDimLFPP.ratPt q, hq⟩ : U)
    (fun m z => g m z) hsmall
  have hint : W.internal U (⟨HigherDimLFPP.ratPt p, hp⟩, ⟨HigherDimLFPP.ratPt q, hq⟩) =
      D.weightedDistOn w U (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q) :=
    D.internal_weighted w hw hwpos U _ _
  rw [hint] at hlim
  refine hlim.congr fun m => ?_
  rw [heq m, hcomp m]

/-! ### On the noise-keeping coupling -/

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε}

/-- The fine-coordinate array at scale `s`, dense index `j`, polycube `V`, rational pair. -/
def fineArrayAt (Y : FIdx p.d → ℝ≥0∞) (s : ℕ) (U : Set (Space p.d)) (N : ℕ)
    (pq : (Fin p.d → ℚ) × (Fin p.d → ℚ)) (m : ℕ) : ℝ≥0∞ :=
  ⨅ V : BufferPolycube U (HigherDimLFPP.ratPt pq.1) (HigherDimLFPP.ratPt pq.2),
    Y (s, coarseIdx (0 : C(Space p.d, ℝ)) N m, V.1, pq.1, pq.2)

/-- The limit along `m` (as a `liminf`, measurable in the coordinates). -/
def fineArrayLim (Y : FIdx p.d → ℝ≥0∞) (s : ℕ) (U : Set (Space p.d)) (N : ℕ)
    (pq : (Fin p.d → ℚ) × (Fin p.d → ℚ)) : ℝ≥0∞ :=
  liminf (fun m => fineArrayAt Y s U N pq m) atTop

theorem measurable_fineArrayLim (s : ℕ) (U : Set (Space p.d)) (N : ℕ)
    (pq : (Fin p.d → ℚ) × (Fin p.d → ℚ)) :
    Measurable (fun Y : FIdx p.d → ℝ≥0∞ => fineArrayLim Y s U N pq) := by
  unfold fineArrayLim fineArrayAt
  exact Measurable.liminf fun m => Measurable.iInf fun V => measurable_pi_apply _

namespace SrcCoupling

variable (C : SrcCoupling p ε I2 I8)

/-- **SV-12.13 for the coarse-deleted fine metric on the coupling.** Almost surely, for every
scale, bounded rational polycube and rational pair in it, the `e^{−ξ G_s}`-weighted intrinsic
distance of the Borel limit metric is the limit of the buffer's own limiting fine coordinates at
the dense indices approximating `0`. -/
theorem ae_fineArray (hε : Tendsto ε atTop smallScales) (k₀ : ℕ)
    (hgood : ∀ᵐ x ∂C.P, C.toPairing.base.Good k₀ x) :
    ∀ᵐ x ∂C.P, ∀ (s : ℕ) (U : RationalPolycube p.d) (N : ℕ), (∀ y ∈ U.openSet, ‖y‖ < N) →
      ∀ (pq : (Fin p.d → ℚ) × (Fin p.d → ℚ)), HigherDimLFPP.ratPt pq.1 ∈ U.openSet →
        HigherDimLFPP.ratPt pq.2 ∈ U.openSet →
        Tendsto (fun m => fineArrayAt (C.fineLim x) s U.openSet N pq m) atTop
          (𝓝 ((C.toPairing.base.lfppBorelMetric x).toExtMetric.weightedDistOn
            (fun z => Real.exp (-p.ξ.1 * C.Glim s x z)) U.openSet
            (HigherDimLFPP.ratPt pq.1, HigherDimLFPP.ratPt pq.2))) := by
  have hd : 0 < p.d := parameters_dim_pos p
  have hεφ : Tendsto (fun k => (ε (C.φ k)).1) atTop (𝓝 0) :=
    tendsto_comap_iff.mp (C.toPairing.base.tendsto_cutoff hε)
  filter_upwards [hgood, C.ae_fine, C.ae_tendsto_G, C.ae_tendsto_noise_fine] with
    x hx hfine hG hconv s U N hUN pq hp hq
  let ρr := C.toPairing.base.realizationAt k₀ x hx
  rw [C.toPairing.base.lfppBorelMetric_eq hx hd]
  have hlim := fineWeighted_tendsto_lim ρr hd p.ξ.1 p.ρ (fun k => ε (C.φ k)) hεφ
    (fun k => ⟨a p (ε (C.φ k)), a_pos p _⟩) (fun k => C.toPairing.base.hk k x)
    (fun k => C.toPairing.base.realizationAt_Dext_eq k₀ x hx k)
    (fun k => C.Gk s k x) (C.Glim s x) (hG s) U.isOpen hUN pq.1 pq.2 hp hq
  refine hlim.congr fun m => ?_
  unfold fineArrayAt
  refine iInf_congr fun V => ?_
  have hc := (continuous_apply (s, coarseIdx (0 : C(Space p.d, ℝ)) N m, V.1, pq.1, pq.2) |>.tendsto _).comp hconv.2
  refine Tendsto.liminf_eq (hc.congr fun k => ?_)
  change C.finek k x (s, coarseIdx (0 : C(Space p.d, ℝ)) N m, V.1, pq.1, pq.2) = _
  rw [hfine k]
  rfl

end SrcCoupling

end PositiveQMetric.Bridges

#print axioms PositiveQMetric.Bridges.fineWeighted_tendsto_lim
#print axioms PositiveQMetric.Bridges.measurable_fineArrayLim
#print axioms PositiveQMetric.Bridges.SrcCoupling.ae_fineArray
