import SmallParameterAllDim.Conformal.Pullback
import HigherDimLQGMetric.Field.Affine
import HigherDimLQGMetric.Metric.Internal
import LQGMetric.Metric.InternalOps
import HigherDimLQGMetric.Metric.WeylAxioms
import HigherDimLQGMetric.Sec10.Cor102Field
import HigherDimLQGMetric.Field.SphereAvgBasic
import HigherDimLQGMetric.Metric.WeylCompose
import HigherDimLQGMetric.Select.Internal
import HigherDimLQGMetric.Field.Version
import SmallParameterAllDim.Conformal.Sigma0

/-!
# The coupling algebra of the Möbius conformal input (packet C5 of `blueprint/C.md`)

Port to `ℝ^d` of SmallGammaGeodesics' planar coupling algebra (`SmallGammaGeodesics/CC/Coupling.lean`,
`PullbackZoom.lean`, `Zoom26.lean`, `ConfMetric.lean`, `LocalityConf.lean`) for the vocabulary of
`SmallParameterAllDim/Conformal/Defs.lean` (`IsMobNbhd`, `IsMobPull`, `IsMobCoupling`, `mobMetric`).
Sources: [C] = `source/inputs/refC-website-higher-dimensional-conformal-covariance.pdf`, (1.7) p. 2, (3.10)–(3.13)
pp. 10, §5 p. 15; G (1.3) p. 3.

## 1. Couplings
* `IsMobCoupling.addConst`: `(h + c, h̄ + c, f)` is again a coupling (`∫ τg = ∫ g`).
* `IsMobCoupling.reverse` ([C] §5, (5.3)): for an explicit left inverse `ψ` of `ϕ` on `W` (AUD-C0 m1) and any
  continuous `f'` with `f' = −f∘ϕ` on `V`, `(h̄, h, f')` is a coupling for `ψ` with scale `σ_ψ = (σ∘ψ)⁻¹` on
  `(ϕ '' W, ϕ '' V)`; `revCont` is an explicit continuous choice of `f'` depending continuously (hence measurably) on
  `f` (`exists_reverse_coupling_measurable`).
* `IsMobCoupling.zoom` ([C] (3.10)–(3.13)): for `z`, `r > 0`, `c`, the zoomed data
  `(ϕ_{z,r}, σ(z + r·), r⁻¹(W − z), r⁻¹(V − z), h(r· + z) + c, h̄(r· + ϕ z), f(ϕ z + r·) + c)` is again a coupling
  (`mobZoom` and `IsMobNbhd.zoom` are PR-C1's, `SmallParameterAllDim/Conformal/Deriv.lean`); `measurable_zoomCont`.
  Only `r > 0` (HigherDimLQGMetric's `affineComp` and Axiom IV are normalized for `r > 0`); the scale of the zoom is
  `σ(z + r·)` with no factor of `r`, because the Möbius distance identity is invariant under the zoom.

## 2. The transported metric `D^ϕ(z, w) = D_{h̄+f}(ϕ z, ϕ w; ϕ(V))` (`mobMetric`)
* deterministic (§4): pseudometric, `mobMetric_anti`, `continuousOn_mobMetric`, `mobMetric_lt_top` (connected
  components), `curveLengthWith_mobMetric`, **locality on subdomains** `internalWith_mobMetric` (for open `A ⊆ V` the
  internal metric of `D^ϕ` on `A` is `D^ϕ` of the subdomain, `mobMetric D ϕ A`) and `mobMetric_eq_of_lt_iInf_frontier`
  (distances below the distance to `∂A` are realized inside `A`);
* zoom identities (§5, [C] (3.10)–(3.11), (3.13)): `internal_zoomAff_eq`, `ae_dist_zoom`, `ae_internal_zoom`,
  `ae_mobMetric_zoom` (every additive constant at once) and the bundle `mobZoom_bundle` with `c = −h_r(z)`;
* almost surely (§6): length, continuity, finiteness, Weyl scaling (`ae_mobMetric_eq_weylScaleOn`, `…_congr`,
  `…_add_const`, `…_addConst`, `…_mem_Icc`), a measurable version (`ae_mobMetric_eq_chainInf`,
  `aemeasurable_mobMetric`);
* **locality with respect to `h`** (§7): `exists_mobMetric_eq_restrict` — for open `A ⊆ V`, a.s. `D^ϕ(·,·;A)` is a
  measurable function of `h|_A`; coordinate form `exists_mobMetric_eq_coord`, universal forms for countably many
  couplings (`exists_universal_mobMetric_eq_restrict`, via PR-C7's `universalLocalityRd`), and the forms modulo a
  random additive constant (`exists_mobMetric_eq_restrict_addConst`, `exists_internal_eq_restrict_addConst`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Function
open scoped ENNReal

namespace SmallParameterAllDim.Mob

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ} {Q : ℝ} {ϕ ψ : Rd d → Rd d} {σ : Rd d → ℝ} {W V : Set (Rd d)} {h hbar : DistRd d}
  {f : C(Rd d, ℝ)}

/-! ## 1. Constants -/

/-- **Constants** ([C] §5 "no additive constant"; SGG T5): adding the same constant to both fields keeps a coupling,
since `∫ τg = ∫ g` (`IsMobPull.integral_eq`, PR-C2). -/
theorem IsMobCoupling.addConst (hϕ : IsMobNbhd ϕ σ W V) (hc : IsMobCoupling Q ϕ σ W V h hbar f) (c : ℝ) :
    IsMobCoupling Q ϕ σ W V (HigherDimLQGMetric.addConst h c) (HigherDimLQGMetric.addConst hbar c) f := by
  intro g τg hg hτ
  rw [addConst_apply, addConst_apply, hτ.integral_eq hϕ (hg.trans hϕ.image_subset)]
  have := hc g τg hg hτ
  linarith

/-! ## 2. Reversal -/

/-- **Reversal of a coupling** ([C] §5, (5.3); SGG T4). If `(h, h̄, f)` is a coupling for `(ϕ, σ, W, V)`, `ψ` is a left
inverse of `ϕ` on `W` and `f' = −f∘ϕ` on `V`, then `(h̄, h, f')` is a coupling for the inverse `ψ`, with scale
`σ_ψ = (σ∘ψ)⁻¹`, on `(ϕ '' W, ϕ '' V)` (`IsMobNbhd.inverse`, PR-C1). -/
theorem IsMobCoupling.reverse (hϕ : IsMobNbhd ϕ σ W V) (hψ : ∀ x ∈ W, ψ (ϕ x) = x)
    (hc : IsMobCoupling Q ϕ σ W V h hbar f) {f' : C(Rd d, ℝ)} (hf' : ∀ x ∈ V, f' x = -f (ϕ x)) :
    IsMobCoupling Q ψ (fun y => (σ (ψ y))⁻¹) (ϕ '' W) (ϕ '' V) hbar h f' := by
  intro g τg hg hτ
  have hinv := hϕ.inverse hψ
  have hφψ : ∀ y ∈ ϕ '' W, ϕ (ψ y) = y := fun _ hy => apply_leftInv hψ hy
  have hgV : tsupport (g : Rd d → ℝ) ⊆ V := by rwa [hϕ.image_leftInverse hψ] at hg
  have hψW : ψ '' (ϕ '' W) = W := by
    rw [image_image]
    conv_rhs => rw [← image_id W]
    exact image_congr fun x hx => hψ x hx
  have hgW : tsupport (g : Rd d → ℝ) ⊆ ψ '' (ϕ '' W) := by
    rw [hψW]; exact hgV.trans hϕ.subset
  -- the `ψ`-pullback `τg` is supported in `ϕ '' V`, and its `ϕ`-pullback is `g`
  have hτsupp : tsupport (τg : Rd d → ℝ) ⊆ ϕ '' V := hτ.tsupport_subset_V hinv hg
  have hpull : IsMobPull ϕ σ W τg g :=
    hτ.of_inv hϕ hψ fun x hx => image_eq_zero_of_notMem_tsupport fun hx' => hx (hϕ.subset (hgV hx'))
  have key := hc τg g hτsupp hpull
  -- the change of variables for `ψ` (left inverse `ϕ` on `ϕ '' W`)
  have h2 := hτ.integral_log_mul hinv hφψ hgW
  have h3 := hτ.integral_mul' hinv hφψ hgW f
  have h4 : ∫ y, f y * τg y = ∫ y, τg y * f y := by
    congr 1; funext y; ring
  have h5 : ∫ y, f' y * g y = -∫ y, g y * f (ϕ y) := by
    rw [← integral_neg]
    congr 1
    funext y
    by_cases hy : y ∈ V
    · rw [hf' y hy]; ring
    · rw [image_eq_zero_of_notMem_tsupport fun h => hy (hgV h)]; ring
  have h6 : ∫ y, Real.log (σ (ψ (ϕ y)))⁻¹ * g y = -∫ y, Real.log (σ y) * g y := by
    rw [← integral_neg]
    congr 1
    funext y
    by_cases hy : y ∈ V
    · rw [hψ y (hϕ.subset hy), Real.log_inv]; ring
    · rw [image_eq_zero_of_notMem_tsupport fun h => hy (hgV h)]; ring
  have h7 : ∫ y, Real.log (σ y) * g y = ∫ y, g y * Real.log (σ y) := by
    congr 1; funext y; ring
  rw [h2, h6, h5]
  rw [h4, h3] at key
  have h8 : ∫ x, Real.log (σ x) * g x = ∫ x, Real.log (σ x) * g x := rfl
  linarith [h7, h8]

/-- a continuous cutoff with compact support in `W`, equal to `1` on `closure V` -/
theorem IsMobNbhd.exists_cutoff (hϕ : IsMobNbhd ϕ σ W V) :
    ∃ β : C(Rd d, ℝ), HasCompactSupport β ∧ tsupport β ⊆ W ∧ ∀ z ∈ closure V, β z = 1 := by
  have hK : IsCompact (closure V) := hϕ.isBounded_V.isCompact_closure
  obtain ⟨L, hL, hVL, hLW⟩ := exists_compact_between hK hϕ.isOpen_W hϕ.closure_subset
  obtain ⟨β, hβ1, hβ0, hβc, -⟩ := exists_continuous_one_zero_of_isCompact hK
    isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.mpr hVL)
  refine ⟨β, hβc, ?_, fun z hz => hβ1 hz⟩
  have hsupp : support β ⊆ L := fun x hx => by
    by_contra hxL
    exact hx (hβ0 fun hxi => hxL (interior_subset hxi))
  exact (closure_minimal hsupp hL.isClosed).trans hLW

/-- `(f, x) ↦ −β x · f (ϕ x)` is jointly continuous when `tsupport β ⊆ W`, `W` is open and `ϕ` is continuous on `W`. -/
theorem continuous_revFun_uncurry (hW : IsOpen W) (hϕc : ContinuousOn ϕ W) {β : C(Rd d, ℝ)}
    (hβ : tsupport β ⊆ W) :
    Continuous fun p : C(Rd d, ℝ) × Rd d => -(β p.2 * p.1 (ϕ p.2)) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p.2 ∈ W
  · have hϕa : ContinuousAt (fun q : C(Rd d, ℝ) × Rd d => ϕ q.2) p :=
      (hϕc.continuousAt (hW.mem_nhds hp)).comp continuous_snd.continuousAt
    have hev : ContinuousAt (fun q : C(Rd d, ℝ) × Rd d => q.1 (ϕ q.2)) p :=
      continuous_eval.continuousAt.comp (continuous_fst.continuousAt.prodMk hϕa)
    exact ((β.continuous.comp continuous_snd).continuousAt.mul hev).neg
  · have hp' : p.2 ∉ tsupport β := fun h => hp (hβ h)
    have hzero : ∀ᶠ q in 𝓝 p, -(β q.2 * q.1 (ϕ q.2)) = 0 := by
      have : ∀ᶠ q in 𝓝 p, q.2 ∉ tsupport β :=
        continuous_snd.continuousAt ((isClosed_tsupport β).isOpen_compl.mem_nhds hp')
      filter_upwards [this] with q hq
      rw [image_eq_zero_of_notMem_tsupport hq, zero_mul, neg_zero]
    have hp0 : -(β p.2 * p.1 (ϕ p.2)) = 0 := by
      rw [image_eq_zero_of_notMem_tsupport hp', zero_mul, neg_zero]
    rw [ContinuousAt, hp0]
    exact tendsto_const_nhds.congr' (hzero.mono fun q hq => hq.symm)

/-- **The reversed continuous function** `f' = −β · (f∘ϕ)`, for a cutoff `β` with `tsupport β ⊆ W`. -/
def revCont (hW : IsOpen W) (hϕc : ContinuousOn ϕ W) (β : C(Rd d, ℝ)) (hβ : tsupport β ⊆ W)
    (f : C(Rd d, ℝ)) : C(Rd d, ℝ) :=
  ⟨fun x => -(β x * f (ϕ x)), (continuous_revFun_uncurry hW hϕc hβ).comp (continuous_const.prodMk continuous_id)⟩

theorem revCont_apply (hW : IsOpen W) (hϕc : ContinuousOn ϕ W) (β : C(Rd d, ℝ)) (hβ : tsupport β ⊆ W)
    (f : C(Rd d, ℝ)) (x : Rd d) : revCont hW hϕc β hβ f x = -(β x * f (ϕ x)) :=
  rfl

/-- `f ↦ revCont … f` is continuous for the compact-open topology, hence measurable. -/
theorem continuous_revCont (hW : IsOpen W) (hϕc : ContinuousOn ϕ W) (β : C(Rd d, ℝ)) (hβ : tsupport β ⊆ W) :
    Continuous (revCont hW hϕc β hβ) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_revFun_uncurry hW hϕc hβ)

theorem measurable_revCont (hW : IsOpen W) (hϕc : ContinuousOn ϕ W) (β : C(Rd d, ℝ)) (hβ : tsupport β ⊆ W) :
    Measurable (revCont hW hϕc β hβ) :=
  (continuous_revCont hW hϕc β hβ).measurable

theorem revCont_eq_on (hW : IsOpen W) (hϕc : ContinuousOn ϕ W) {β : C(Rd d, ℝ)} (hβ : tsupport β ⊆ W)
    {S : Set (Rd d)} (hβ1 : ∀ z ∈ S, β z = 1) (f : C(Rd d, ℝ)) :
    ∀ z ∈ S, revCont hW hϕc β hβ f z = -f (ϕ z) := fun z hz => by
  rw [revCont_apply, hβ1 z hz, one_mul]

/-- **Reversal, packet form**: a reversed coupling exists, with `W' = ϕ '' W` and `f' = −β·(f∘ϕ)`. -/
theorem exists_reverse_coupling (hϕ : IsMobNbhd ϕ σ W V) (hψ : ∀ x ∈ W, ψ (ϕ x) = x)
    (hc : IsMobCoupling Q ϕ σ W V h hbar f) :
    ∃ f' : C(Rd d, ℝ), (∀ z ∈ V, f' z = -f (ϕ z)) ∧
      IsMobNbhd ψ (fun y => (σ (ψ y))⁻¹) (ϕ '' W) (ϕ '' V) ∧
      IsMobCoupling Q ψ (fun y => (σ (ψ y))⁻¹) (ϕ '' W) (ϕ '' V) hbar h f' := by
  obtain ⟨β, -, hβW, hβ1⟩ := hϕ.exists_cutoff
  have hf' := revCont_eq_on hϕ.isOpen_W hϕ.contDiffOn_map.continuousOn hβW
    (fun z hz => hβ1 z (subset_closure hz)) f
  exact ⟨_, hf', hϕ.inverse hψ, hc.reverse hϕ hψ hf'⟩

/-- **Reversal, random form**: one measurable `F : C(ℝ^d, ℝ) → C(ℝ^d, ℝ)` (depending only on `(ϕ, W, V)`) gives, for
every left inverse and every coupling, the reversed coupling with `f' = F f`. -/
theorem exists_reverse_coupling_measurable (hϕ : IsMobNbhd ϕ σ W V) :
    ∃ F : C(Rd d, ℝ) → C(Rd d, ℝ), Measurable F ∧ (∀ f : C(Rd d, ℝ), ∀ z ∈ V, F f z = -f (ϕ z)) ∧
      ∀ (ψ : Rd d → Rd d), (∀ z ∈ W, ψ (ϕ z) = z) → ∀ (h hbar : DistRd d) (f : C(Rd d, ℝ)),
        IsMobCoupling Q ϕ σ W V h hbar f →
          IsMobCoupling Q ψ (fun y => (σ (ψ y))⁻¹) (ϕ '' W) (ϕ '' V) hbar h (F f) := by
  obtain ⟨β, -, hβW, hβ1⟩ := hϕ.exists_cutoff
  have hF := revCont_eq_on hϕ.isOpen_W hϕ.contDiffOn_map.continuousOn hβW
    (fun z hz => hβ1 z (subset_closure hz))
  exact ⟨_, measurable_revCont _ _ β hβW, hF, fun ψ hψ h hbar f hc => hc.reverse hϕ hψ (hF f)⟩

/-! ## 3. Zoom -/

/-- **The zoomed set** `r⁻¹(S − z) = {u | z + r u ∈ S}` (the sets of `IsMobNbhd.zoom`, PR-C1). -/
def zoomSet (z : Rd d) (r : ℝ) (S : Set (Rd d)) : Set (Rd d) := (fun u => z + r • u) ⁻¹' S

theorem mem_zoomSet {z u : Rd d} {r : ℝ} {S : Set (Rd d)} : u ∈ zoomSet z r S ↔ z + r • u ∈ S := Iff.rfl

theorem zoomSet_mono {z : Rd d} {r : ℝ} {S T : Set (Rd d)} (h : S ⊆ T) : zoomSet z r S ⊆ zoomSet z r T :=
  preimage_mono h

theorem isOpen_zoomSet {z : Rd d} {r : ℝ} {S : Set (Rd d)} (hS : IsOpen S) : IsOpen (zoomSet z r S) :=
  hS.preimage (continuous_const.add (continuous_const_smul r))

/-- `z + r (r⁻¹ (x − z)) = x` -/
theorem zoomAff_inv {r : ℝ} (hr : r ≠ 0) (z x : Rd d) : z + r • (r⁻¹ • (x - z)) = x := by
  rw [smul_smul, mul_inv_cancel₀ hr, one_smul, add_sub_cancel]

/-- `r⁻¹ ((z + r u) − z) = u` -/
theorem inv_zoomAff {r : ℝ} (hr : r ≠ 0) (z u : Rd d) : r⁻¹ • (z + r • u - z) = u := by
  rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr, one_smul]

theorem mem_zoomSet_inv {r : ℝ} (hr : r ≠ 0) {z x : Rd d} {S : Set (Rd d)} :
    r⁻¹ • (x - z) ∈ zoomSet z r S ↔ x ∈ S := by
  rw [mem_zoomSet, zoomAff_inv hr]

/-- the zoomed map unfolds to `ϕ(z) + r ϕ_{z,r}(u) = ϕ(z + r u)` -/
theorem zoomAff_mobZoom {r : ℝ} (hr : r ≠ 0) (z u : Rd d) : ϕ z + r • mobZoom ϕ z r u = ϕ (z + r • u) := by
  rw [mobZoom, smul_smul, mul_inv_cancel₀ hr, one_smul, add_sub_cancel]

theorem mobZoom_inv {r : ℝ} (hr : r ≠ 0) (z x : Rd d) : mobZoom ϕ z r (r⁻¹ • (x - z)) = r⁻¹ • (ϕ x - ϕ z) := by
  rw [mobZoom, zoomAff_inv hr]

/-- `ϕ_{z,r}(r⁻¹(S − z)) = r⁻¹(ϕ(S) − ϕ(z))` -/
theorem image_mobZoom_zoomSet {r : ℝ} (hr : r ≠ 0) (z : Rd d) (S : Set (Rd d)) :
    mobZoom ϕ z r '' zoomSet z r S = zoomSet (ϕ z) r (ϕ '' S) := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_zoomSet, zoomAff_mobZoom hr]
    exact mem_image_of_mem ϕ hu
  · rintro ⟨x, hx, hxy⟩
    refine ⟨r⁻¹ • (x - z), (mem_zoomSet_inv hr).2 hx, ?_⟩
    rw [mobZoom_inv hr, hxy, inv_zoomAff hr]

/-- **The zoomed neighbourhood**, in the `zoomSet` notation (`IsMobNbhd.zoom`, PR-C1). -/
theorem IsMobNbhd.zoomSet (hϕ : IsMobNbhd ϕ σ W V) (z : Rd d) {r : ℝ} (hr : r ≠ 0) :
    IsMobNbhd (mobZoom ϕ z r) (fun u => σ (z + r • u)) (zoomSet z r W) (zoomSet z r V) :=
  hϕ.zoom z hr

/-- the zoomed continuous function `y ↦ f (a + r y) + c` -/
def zoomCont (f : C(Rd d, ℝ)) (a : Rd d) (r c : ℝ) : C(Rd d, ℝ) :=
  ⟨fun y => f (a + r • y) + c, by fun_prop⟩

theorem zoomCont_apply (f : C(Rd d, ℝ)) (a : Rd d) (r c : ℝ) (y : Rd d) :
    zoomCont f a r c y = f (a + r • y) + c :=
  rfl

/-- `(f, c) ↦ f(a + r·) + c` is continuous `C(ℝ^d, ℝ) × ℝ → C(ℝ^d, ℝ)`. -/
theorem continuous_zoomCont (a : Rd d) (r : ℝ) :
    Continuous fun p : C(Rd d, ℝ) × ℝ => zoomCont p.1 a r p.2 := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  show Continuous fun q : (C(Rd d, ℝ) × ℝ) × Rd d => q.1.1 (a + r • q.2) + q.1.2
  exact (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
    (by fun_prop))).add (continuous_snd.comp continuous_fst)

/-- For a measurable random `f` and a measurable random constant `c` (e.g. `c = −h_r(z)`), the zoomed
`f(a + r·) + c` is measurable. -/
theorem measurable_zoomCont {Ω : Type*} [MeasurableSpace Ω] {f : Ω → C(Rd d, ℝ)} {c : Ω → ℝ}
    (hf : Measurable f) (hc : Measurable c) (a : Rd d) (r : ℝ) :
    Measurable fun ω => zoomCont (f ω) a r (c ω) :=
  (continuous_zoomCont a r).measurable.comp (hf.prodMk hc)

/-- **Zoom conjugation of the pullback**: if `τg` is the pullback of `g` by the zoom `ϕ_{z,r}` (scale `σ(z + r·)`, on
`r⁻¹(W − z)`), then `τg((· − z)/r)` is the `ϕ`-pullback of `g((· − ϕ z)/r)`. -/
theorem IsMobPull.zoom {r : ℝ} (hr : r ≠ 0) (z : Rd d) {g τg : TestRd d}
    (hτ : IsMobPull (mobZoom ϕ z r) (fun u => σ (z + r • u)) (zoomSet z r W) g τg) :
    IsMobPull ϕ σ W (testAffinePull r (ϕ z) g) (testAffinePull r z τg) := by
  intro x
  rw [testAffinePull_apply hr, hτ]
  by_cases hx : x ∈ W
  · rw [indicator_of_mem ((mem_zoomSet_inv hr).2 hx), indicator_of_mem hx]
    simp only [zoomAff_inv hr, mobZoom_inv hr, testAffinePull_apply hr]
  · rw [indicator_of_notMem (fun h => hx ((mem_zoomSet_inv hr).1 h)), indicator_of_notMem hx]

theorem tsupport_testAffinePull_subset_zoom {r : ℝ} (hr : r ≠ 0) (z : Rd d) {S : Set (Rd d)} {g : TestRd d}
    (hg : tsupport (g : Rd d → ℝ) ⊆ mobZoom ϕ z r '' zoomSet z r S) :
    tsupport (testAffinePull r (ϕ z) g : Rd d → ℝ) ⊆ ϕ '' S := by
  rw [tsupport_testAffinePull hr]
  rintro _ ⟨u, hu, rfl⟩
  have hu' := hg hu
  rw [image_mobZoom_zoomSet hr, mem_zoomSet] at hu'
  rw [affinePt_apply, add_comm]
  exact hu'

/-- **Zoom of a coupling** ([C] (3.10)–(3.13), p. 10; SGG T6, with the codomain translated by `ϕ(z)`). For `z ∈ ℝ^d`,
`r > 0` and `c ∈ ℝ`: with `ϕ_{z,r}(u) = r⁻¹(ϕ(z + r u) − ϕ(z))` (scale `σ(z + r·)`) on `r⁻¹(W − z) ⊇ r⁻¹(V − z)`,
`h̃ = h(r· + z) + c`, `h̄̃ = h̄(r· + ϕ(z))` and `f̃ = f(ϕ(z) + r·) + c`, the triple `(h̃, h̄̃, f̃)` is a coupling for the
zoomed map. (`affineComp r a x` is HigherDimLQGMetric's `x(r· + a)`, `⟨x(r·+a), φ⟩ = r^{-d}⟨x, φ((·−a)/r)⟩`.) -/
theorem IsMobCoupling.zoom (hϕ : IsMobNbhd ϕ σ W V) (hc : IsMobCoupling Q ϕ σ W V h hbar f)
    (z : Rd d) {r : ℝ} (hr : 0 < r) (c : ℝ) :
    IsMobCoupling Q (mobZoom ϕ z r) (fun u => σ (z + r • u)) (zoomSet z r W) (zoomSet z r V)
      (HigherDimLQGMetric.addConst (affineComp r z h) c) (affineComp r (ϕ z) hbar)
      (zoomCont f (ϕ z) r c) := by
  intro g τg hg hτ
  have hr0 : r ≠ 0 := hr.ne'
  have hZ := hϕ.zoomSet z hr0
  set G : TestRd d := testAffinePull r (ϕ z) g with hG
  set T : TestRd d := testAffinePull r z τg with hT
  have hGs : tsupport (G : Rd d → ℝ) ⊆ ϕ '' V := tsupport_testAffinePull_subset_zoom hr0 z hg
  have hTG : IsMobPull ϕ σ W G T := hτ.zoom hr0 z
  have key := hc G T hGs hTG
  -- (i) the scale term, after `x = r u + z`
  have hA : ∫ x, Real.log (σ x) * T x = r ^ d * ∫ u, Real.log (σ (z + r • u)) * τg u := by
    have h1 := integral_testAffinePull_mul τg hr z (fun x => Real.log (σ x))
    simp_rw [mul_comm (Real.log _)]
    rw [hT, h1]
    congr 2
    funext u
    rw [add_comm]
  -- (ii) the continuous-function term, after `y = r v + ϕ(z)`
  have hB : ∫ y, f y * G y = r ^ d * ∫ v, f (ϕ z + r • v) * g v := by
    have h1 := integral_testAffinePull_mul g hr (ϕ z) (fun y => f y)
    simp_rw [mul_comm (f _)]
    rw [hG, h1]
    congr 2
    funext v
    rw [add_comm]
  -- (iii) `∫ τ̃ = ∫ g̃`
  have hI := hτ.integral_eq hZ (hg.trans (image_mono (zoomSet_mono hϕ.subset)))
  -- (iv) split the right-hand side
  have hgi : Integrable (fun y => g y) :=
    g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  have hfgi : Integrable (fun v => f (ϕ z + r • v) * g v) :=
    (by fun_prop : Continuous fun v => f (ϕ z + r • v) * g v).integrable_of_hasCompactSupport
      g.hasCompactSupport.mul_left
  have hsplit : ∫ y, zoomCont f (ϕ z) r c y * g y = (∫ v, f (ϕ z + r • v) * g v) + c * ∫ y, g y := by
    simp_rw [zoomCont_apply, add_mul]
    rw [integral_add hfgi (hgi.const_mul c), integral_const_mul]
  rw [addConst_apply, affineComp_apply, affineComp_apply, hI, hsplit]
  have hTv : h T = hbar G + r ^ d * (∫ v, f (ϕ z + r • v) * g v) +
      Q * (r ^ d * ∫ u, Real.log (σ (z + r • u)) * τg u) := by
    rw [← hA, ← hB]
    linarith
  rw [hTv]
  have hrd : r ^ d ≠ 0 := pow_ne_zero d hr0
  field_simp
  ring

/-! ## 4. The transported metric `D^ϕ = mobMetric` (deterministic; SGG `ConfMetric.lean`) -/

section MobMetric

variable {D : DistRd d → ContMetric d} {A : Set (Rd d)}

/-- An open subset of `V` gives again a neighbourhood of the class. -/
theorem IsMobNbhd.mono (hϕ : IsMobNbhd ϕ σ W V) (hA : IsOpen A) (hAV : A ⊆ V) : IsMobNbhd ϕ σ W A where
  isOpen_W := hϕ.isOpen_W
  isOpen_V := hA
  isBounded_V := hϕ.isBounded_V.subset hAV
  closure_subset := (closure_mono hAV).trans hϕ.closure_subset
  contDiffOn_map := hϕ.contDiffOn_map
  contDiffOn_scale := hϕ.contDiffOn_scale
  scale_pos := hϕ.scale_pos
  dist_sq := hϕ.dist_sq

theorem IsMobNbhd.continuousOn (hϕ : IsMobNbhd ϕ σ W V) : ContinuousOn ϕ W :=
  hϕ.contDiffOn_map.continuousOn

theorem IsMobNbhd.isOpen_image_V (hϕ : IsMobNbhd ϕ σ W V) : IsOpen (ϕ '' V) :=
  hϕ.isOpen_image hϕ.isOpen_V hϕ.subset

theorem mobMetric_def (D : DistRd d → ContMetric d) (ϕ : Rd d → Rd d) (V : Set (Rd d)) (hbar : DistRd d)
    (f : C(Rd d, ℝ)) (z w : Rd d) :
    mobMetric D ϕ V hbar f z w = (D (addFun hbar f)).internal (ϕ '' V) (ϕ z) (ϕ w) := rfl

theorem mobMetric_comm (z w : Rd d) : mobMetric D ϕ V hbar f z w = mobMetric D ϕ V hbar f w z :=
  (D (addFun hbar f)).internal_comm _ _ _

theorem mobMetric_self {z : Rd d} (hz : z ∈ V) : mobMetric D ϕ V hbar f z z = 0 :=
  (D (addFun hbar f)).internal_self (mem_image_of_mem ϕ hz)

theorem mobMetric_triangle (x y z : Rd d) :
    mobMetric D ϕ V hbar f x z ≤ mobMetric D ϕ V hbar f x y + mobMetric D ϕ V hbar f y z :=
  (D (addFun hbar f)).internal_triangle _ _ _ _

/-- A smaller domain gives a larger transported metric. -/
theorem mobMetric_anti (hAV : A ⊆ V) (z w : Rd d) : mobMetric D ϕ V hbar f z w ≤ mobMetric D ϕ A hbar f z w :=
  (D (addFun hbar f)).internal_anti (image_mono hAV) _ _

/-- **Continuity**: if `D_{h̄+f}` is a length metric, `D^ϕ` is continuous on `V × V`. -/
theorem continuousOn_mobMetric (hϕ : IsMobNbhd ϕ σ W V) (hlen : (D (addFun hbar f)).IsLength) :
    ContinuousOn (fun p : Rd d × Rd d => mobMetric D ϕ V hbar f p.1 p.2) (V ×ˢ V) := by
  have hc := (D (addFun hbar f)).continuousOn_internal hlen hϕ.isOpen_image_V
  have hϕc : ContinuousOn ϕ V := hϕ.continuousOn.mono hϕ.subset
  have hmaps : MapsTo (Prod.map ϕ ϕ) (V ×ˢ V) ((ϕ '' V) ×ˢ (ϕ '' V)) := fun p hp =>
    ⟨mem_image_of_mem ϕ hp.1, mem_image_of_mem ϕ hp.2⟩
  exact hc.comp (hϕc.prodMap hϕc) hmaps

/-- A `[0,∞]`-valued pseudometric on an open `V ⊆ ℝ^d`, continuous on `V × V`, is finite on each connected component
of `V`. -/
theorem lt_top_of_mem_connectedComponentIn {δ : Rd d → Rd d → ℝ≥0∞} {V : Set (Rd d)} (hV : IsOpen V)
    (hδ : ContinuousOn (fun p : Rd d × Rd d => δ p.1 p.2) (V ×ˢ V)) (hself : ∀ z ∈ V, δ z z = 0)
    (hsymm : ∀ z w, δ z w = δ w z) (htri : ∀ x y z, δ x z ≤ δ x y + δ y z) {z w : Rd d}
    (hz : z ∈ V) (hw : w ∈ connectedComponentIn V z) : δ z w < ⊤ := by
  have hloc : ∀ x ∈ V, ∀ᶠ y in 𝓝 x, y ∈ V ∧ δ x y < 1 := by
    intro x hx
    have hc : ContinuousAt (fun p : Rd d × Rd d => δ p.1 p.2) (x, x) :=
      (hδ (x, x) ⟨hx, hx⟩).continuousAt (prod_mem_nhds (hV.mem_nhds hx) (hV.mem_nhds hx))
    have h1 : ∀ᶠ p in 𝓝 (x, x), δ p.1 p.2 < 1 :=
      hc.eventually (gt_mem_nhds (show δ x x < 1 by rw [hself x hx]; exact zero_lt_one))
    have h2 : Tendsto (fun y : Rd d => (x, y)) (𝓝 x) (𝓝 (x, x)) :=
      (continuous_const.prodMk continuous_id).tendsto x
    exact Filter.Eventually.and (hV.mem_nhds hx) (h2.eventually h1)
  set S : Set (Rd d) := {x | x ∈ V ∧ δ z x < ⊤}
  set T : Set (Rd d) := {x | x ∈ V ∧ δ z x = ⊤}
  have hS : IsOpen S := isOpen_iff_mem_nhds.2 fun x hx => (hloc x hx.1).mono fun y hy =>
    ⟨hy.1, lt_of_le_of_lt (htri z x y) (ENNReal.add_lt_top.2 ⟨hx.2, hy.2.trans ENNReal.one_lt_top⟩)⟩
  have hT : IsOpen T := isOpen_iff_mem_nhds.2 fun x hx => (hloc x hx.1).mono fun y hy => by
    refine ⟨hy.1, ?_⟩
    by_contra hne
    have h3 : δ z x ≤ δ z y + δ y x := htri z y x
    rw [hx.2, hsymm y x] at h3
    exact absurd h3 (not_le.2 (ENNReal.add_lt_top.2
      ⟨lt_top_iff_ne_top.2 hne, hy.2.trans ENNReal.one_lt_top⟩))
  have hdisj : Disjoint S T := by
    rw [Set.disjoint_left]
    intro x hxS hxT
    exact (ne_of_lt hxS.2) hxT.2
  have hcover : connectedComponentIn V z ⊆ S ∪ T := by
    intro x hx
    have hxV : x ∈ V := connectedComponentIn_subset V z hx
    by_cases hfin : δ z x = ⊤
    · exact Or.inr ⟨hxV, hfin⟩
    · exact Or.inl ⟨hxV, lt_top_iff_ne_top.2 hfin⟩
  have hne : (connectedComponentIn V z ∩ S).Nonempty :=
    ⟨z, mem_connectedComponentIn hz, hz, by rw [hself z hz]; exact ENNReal.zero_lt_top⟩
  exact (isPreconnected_connectedComponentIn.subset_left_of_subset_union hS hT hdisj hcover hne hw).2

/-- **Finiteness**: if `D_{h̄+f}` is a length metric, `D^ϕ` is finite on each connected component of `V`. -/
theorem mobMetric_lt_top (hϕ : IsMobNbhd ϕ σ W V) (hlen : (D (addFun hbar f)).IsLength) {z w : Rd d}
    (hz : z ∈ V) (hw : w ∈ connectedComponentIn V z) : mobMetric D ϕ V hbar f z w < ⊤ :=
  lt_top_of_mem_connectedComponentIn hϕ.isOpen_V (continuousOn_mobMetric hϕ hlen)
    (fun _ hx => mobMetric_self hx) mobMetric_comm mobMetric_triangle hz hw

/-- **Lengths**: the `D^ϕ`-length (`curveLengthWith`) of a curve in `V` is the `D_{h̄+f}`-length of its image. -/
theorem curveLengthWith_mobMetric (hϕ : IsMobNbhd ϕ σ W V) {P : ℝ → Rd d} {a b : ℝ}
    (hP : ContinuousOn P (Icc a b)) (hPV : MapsTo P (Icc a b) V) :
    curveLengthWith (mobMetric D ϕ V hbar f) P a b = (D (addFun hbar f)).len (ϕ ∘ P) a b := by
  have hϕP : ContinuousOn (ϕ ∘ P) (Icc a b) := (hϕ.continuousOn.mono hϕ.subset).comp hP hPV
  exact (D (addFun hbar f)).curveLengthWith_internal hϕP fun t ht => mem_image_of_mem ϕ (hPV ht)

/-- `D^ϕ(·,·;A)` between the endpoints of a curve in `A ⊆ V` is at most its `D^ϕ`-length. -/
theorem mobMetric_le_curveLengthWith (hϕ : IsMobNbhd ϕ σ W V) (hAV : A ⊆ V) {P : ℝ → Rd d} {a b : ℝ}
    (hab : a ≤ b) (hP : ContinuousOn P (Icc a b)) (hPA : MapsTo P (Icc a b) A) :
    mobMetric D ϕ A hbar f (P a) (P b) ≤ curveLengthWith (mobMetric D ϕ V hbar f) P a b := by
  rw [curveLengthWith_mobMetric hϕ hP (hPA.mono_right hAV)]
  exact (D (addFun hbar f)).internal_le_len hab ((hϕ.continuousOn.mono hϕ.subset).comp hP
    (hPA.mono_right hAV)) fun t ht => mem_image_of_mem ϕ (hPA ht)

/-- **Internal of internal** (locality of `D^ϕ` on subdomains; SGG `funInternal_confMetric`): for `A ⊆ V`, the internal
metric induced by `D^ϕ` on `A` is the transported metric of the subdomain, `D_{h̄+f}(ϕ ·, ϕ ·; ϕ(A))`, at all points
of `W`. Curves in `A` and in `ϕ(A)` correspond under `ϕ` and a left inverse, with the same lengths. -/
theorem internalWith_mobMetric (hϕ : IsMobNbhd ϕ σ W V) (hAV : A ⊆ V) {z w : Rd d} (hz : z ∈ W)
    (hw : w ∈ W) : internalWith (mobMetric D ϕ V hbar f) A z w = mobMetric D ϕ A hbar f z w := by
  set D' := D (addFun hbar f)
  set ψ : Rd d → Rd d := Function.invFunOn ϕ W
  have hψ : ∀ x ∈ W, ψ (ϕ x) = x := fun x hx => hϕ.injOn.leftInvOn_invFunOn hx
  have hψc : ContinuousOn ψ (ϕ '' W) := hϕ.continuousOn_leftInverse hψ
  have hAW : A ⊆ W := hAV.trans hϕ.subset
  refine le_antisymm ?_ ?_
  · rw [mobMetric_def, ContMetric.internal_eq_iInf_len]
    refine le_iInf fun Q => le_iInf fun hQc => le_iInf fun hQ0 => le_iInf fun hQ1 => le_iInf fun hQA => ?_
    have hQW : MapsTo Q (Icc 0 1) (ϕ '' W) := hQA.mono_right (image_mono hAW)
    have hPA : MapsTo (ψ ∘ Q) (Icc 0 1) A := fun t ht => by
      obtain ⟨a, ha, hae⟩ := hQA ht
      show ψ (Q t) ∈ A
      rw [← hae, hψ a (hAW ha)]
      exact ha
    have hPc : ContinuousOn (ψ ∘ Q) (Icc 0 1) := hψc.comp hQc hQW
    have hlen : curveLengthWith (mobMetric D ϕ V hbar f) (ψ ∘ Q) 0 1 = D'.len Q 0 1 := by
      rw [curveLengthWith_mobMetric hϕ hPc (hPA.mono_right hAV)]
      exact D'.len_congr fun t ht => apply_leftInv hψ (hQW ht)
    refine (internalWith_le hPc ?_ ?_ hPA).trans_eq hlen
    · show ψ (Q 0) = z
      rw [hQ0, hψ z hz]
    · show ψ (Q 1) = w
      rw [hQ1, hψ w hw]
  · unfold internalWith
    refine le_iInf fun P => le_iInf fun hc => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun hPA => ?_
    have h := mobMetric_le_curveLengthWith (D := D) (hbar := hbar) (f := f) hϕ hAV zero_le_one hc hPA
    rwa [h0, h1] at h

/-- **`D^ϕ` is a length metric on `V`**: `D^ϕ(z, w)` is the infimum of the `D^ϕ`-lengths of curves in `V`. -/
theorem mobMetric_eq_internalWith (hϕ : IsMobNbhd ϕ σ W V) {z w : Rd d} (hz : z ∈ W) (hw : w ∈ W) :
    mobMetric D ϕ V hbar f z w = internalWith (mobMetric D ϕ V hbar f) V z w :=
  (internalWith_mobMetric hϕ subset_rfl hz hw).symm

/-- **Distances below the distance to `∂A` are realized inside `A`** (locality of `D^ϕ` on subdomains; SGG
`confMetric_eq_of_lt_iInf_frontier`): for `u ∈ A ⊆ V` (`A` open) and `v ∈ V` with `D^ϕ(u, v) < D^ϕ(u, ∂A ∩ V)`, the
point `v` lies in `A` and `D^ϕ(u, v; A) = D^ϕ(u, v)`. -/
theorem mobMetric_eq_of_lt_iInf_frontier (hϕ : IsMobNbhd ϕ σ W V) (hA : IsOpen A) (hAV : A ⊆ V)
    {u v : Rd d} (hu : u ∈ A) (hv : v ∈ V)
    (hlt : mobMetric D ϕ V hbar f u v < ⨅ y ∈ frontier A ∩ V, mobMetric D ϕ V hbar f u y) :
    v ∈ A ∧ mobMetric D ϕ A hbar f u v = mobMetric D ϕ V hbar f u v := by
  set δ := mobMetric D ϕ V hbar f
  set bd := ⨅ y ∈ frontier A ∩ V, δ u y
  have huV : u ∈ V := hAV hu
  -- a curve in `V` from `u` of `δ`-length `< bd` stays in `A`
  have hstay : ∀ (P : ℝ → Rd d), ContinuousOn P (Icc 0 1) → P 0 = u → MapsTo P (Icc 0 1) V →
      curveLengthWith δ P 0 1 < bd → MapsTo P (Icc 0 1) A := by
    intro P hc h0 hPV hlen t ht
    by_contra hnot
    obtain ⟨s, hs, hsA, hbefore⟩ := LQGMetric.MetricGeometry.exists_first_hit hc hA.isClosed_compl ⟨t, ht, hnot⟩
    have hs0 : 0 < s := by
      rcases hs.1.eq_or_lt with h | h
      · exfalso
        rw [← h, h0] at hsA
        exact hsA hu
      · exact h
    have hsV : P s ∈ V := hPV hs
    have hNe : (𝓝[Ico 0 s] s).NeBot := right_nhdsWithin_Ico_neBot hs0
    have hcs : ContinuousWithinAt P (Ico 0 s) s :=
      (hc s hs).mono fun r hr => ⟨hr.1, hr.2.le.trans hs.2⟩
    have hfr : P s ∈ frontier A := by
      refine ⟨mem_closure_of_tendsto hcs.tendsto
        (eventually_nhdsWithin_of_forall fun r hr => not_not.1 (hbefore r hr)), ?_⟩
      rw [hA.interior_eq]
      exact hsA
    have h1 : δ u (P s) ≤ curveLengthWith δ P 0 s := by
      have h := mobMetric_le_curveLengthWith (D := D) (hbar := hbar) (f := f) hϕ subset_rfl hs.1
        (hc.mono (Icc_subset_Icc le_rfl hs.2)) (hPV.mono_left (Icc_subset_Icc le_rfl hs.2))
      rwa [h0] at h
    have h2 : curveLengthWith δ P 0 s ≤ curveLengthWith δ P 0 1 := by
      rw [curveLengthWith_mobMetric hϕ (hc.mono (Icc_subset_Icc le_rfl hs.2))
          (hPV.mono_left (Icc_subset_Icc le_rfl hs.2)), curveLengthWith_mobMetric hϕ hc hPV]
      exact (D (addFun hbar f)).len_mono _ le_rfl hs.2
    have h3 : bd ≤ δ u (P s) := iInf₂_le _ ⟨hfr, hsV⟩
    exact absurd (h3.trans (h1.trans h2)) (not_le.2 hlen)
  have hdV : δ u v = internalWith δ V u v := mobMetric_eq_internalWith hϕ (hϕ.subset huV) (hϕ.subset hv)
  have key : ∀ c, δ u v < c → v ∈ A ∧ mobMetric D ϕ A hbar f u v ≤ c := by
    intro c hc
    have hlt' : internalWith δ V u v < min c bd := by
      rw [← hdV]
      exact lt_min hc hlt
    unfold internalWith at hlt'
    simp only [iInf_lt_iff] at hlt'
    obtain ⟨P, hPc, hP0, hP1, hPV, hPlen⟩ := hlt'
    have hPA := hstay P hPc hP0 hPV (hPlen.trans_le (min_le_right _ _))
    have hvA : v ∈ A := hP1 ▸ hPA ⟨zero_le_one, le_rfl⟩
    refine ⟨hvA, ?_⟩
    rw [← internalWith_mobMetric hϕ hAV (hϕ.subset huV) (hϕ.subset hv)]
    exact (internalWith_le hPc hP0 hP1 hPA).trans (hPlen.trans_le (min_le_left _ _)).le
  obtain ⟨hvA, -⟩ := key bd hlt
  exact ⟨hvA, le_antisymm (le_of_forall_gt_imp_ge_of_dense fun c hc => (key c hc).2)
    (mobMetric_anti hAV u v)⟩

end MobMetric

/-! ## 5. The zoom identities ([C] (3.10)–(3.11); SGG `Zoom26.lean`, GM Lemma 2.6 with erratum ER2) -/

section ZoomIdentities

/-- the affine bijection `w ↦ a + r w` of `ℝ^d`, `r ≠ 0` -/
def zoomAffEquiv {r : ℝ} (hr : r ≠ 0) (a : Rd d) : Rd d ≃ Rd d where
  toFun w := a + r • w
  invFun x := r⁻¹ • (x - a)
  left_inv w := inv_zoomAff hr a w
  right_inv x := zoomAff_inv hr a x

/-- `w ↦ a + r w` maps `r⁻¹(A − a)` onto `A`. -/
theorem image_zoomAff_zoomSet {r : ℝ} (hr : r ≠ 0) (a : Rd d) (A : Set (Rd d)) :
    (fun w : Rd d => a + r • w) '' zoomSet a r A = A :=
  image_preimage_eq A (zoomAffEquiv hr a).surjective

/-- **Internal metrics under an affine similarity** (deterministic): if `w ↦ a + r w` multiplies `X`-distances by
`k > 0` into `Y`-distances, it multiplies internal metrics by `k`, for every set `A`
(`LQGMetric.MetricGeometry.internalEDist_image_of_edist_eq`). -/
theorem internal_zoomAff_eq {X Y : ContMetric d} {r : ℝ} (hr : r ≠ 0) (a : Rd d) {k : ℝ} (hk : 0 < k)
    (hXY : ∀ x y : Rd d, Y.1 (a + r • x, a + r • y) = k * X.1 (x, y)) (A : Set (Rd d)) (u v : Rd d) :
    Y.internal ((fun w : Rd d => a + r • w) '' A) (a + r • u) (a + r • v) = ENNReal.ofReal k * X.internal A u v := by
  let e : X.Space ≃ Y.Space := zoomAffEquiv hr a
  have he : ∀ x y : X.Space, edist (e x) (e y) = ENNReal.ofReal k * edist x y := fun x y => by
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul hk.le]
    congr 1
    exact hXY x y
  have hk0 : ENNReal.ofReal k ≠ 0 := (ENNReal.ofReal_pos.2 hk).ne'
  have h := LQGMetric.MetricGeometry.internalEDist_image_of_edist_eq e hk0 ENNReal.ofReal_ne_top he (X.pt '' A) u v
  unfold ContMetric.internal
  have hs : Y.pt '' ((fun w : Rd d => a + r • w) '' A) = e '' (X.pt '' A) := by
    rw [image_image, image_image]
    rfl
  rw [hs]
  exact h

/-- `(X + f) + c = X + (f + c)` -/
theorem addConst_addFun_eq (X : DistRd d) (f : C(Rd d, ℝ)) (c : ℝ) :
    HigherDimLQGMetric.addConst (addFun X f) c = addFun X (f + ContinuousMap.const (Rd d) c) := by
  rw [← addFun_const, addFun_addFun]

/-- `f(a + r·) + c = f ∘ (r · + a) + c` as continuous functions -/
theorem zoomCont_eq_comp_add (f : C(Rd d, ℝ)) (a : Rd d) (r c : ℝ) :
    zoomCont f a r c = f.comp (affinePt r a) + ContinuousMap.const (Rd d) c := by
  ext y
  simp only [zoomCont_apply, ContinuousMap.add_apply, ContinuousMap.comp_apply, affinePt_apply,
    ContinuousMap.const_apply, add_comm a]

/-- **The zoomed coupled field**: `h̄(r· + a) + (f(a + r·) + c) = (h̄ + f)(r· + a) + c`. -/
theorem addFun_affineComp_zoomCont {r : ℝ} (hr : 0 < r) (a : Rd d) (hbar : DistRd d) (f : C(Rd d, ℝ)) (c : ℝ) :
    addFun (affineComp r a hbar) (zoomCont f a r c) =
      HigherDimLQGMetric.addConst (affineComp r a (addFun hbar f)) c := by
  rw [affineComp_addFun hr, addConst_addFun_eq, zoomCont_eq_comp_add]

variable {ξ : ℝ} {D : DistRd d → ContMetric d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- **The zoom identity for the metric** (Axiom IV + Weyl scaling by constants): for an LGF plus a continuous function
`X`, a.s., for every constant `c` and all `u, v`,
`D_{X(r· + a) + c}(u, v) = e^{ξ(c − Q log r)} D_X(a + r u, a + r v)`. -/
theorem ae_dist_zoom (hD : IsStrongExpMetric d ξ Q D) {X : Ω → DistRd d} (hX : IsLGFPlusCont X P)
    {r : ℝ} (hr : 0 < r) (a : Rd d) :
    ∀ᵐ ω ∂P, ∀ (c : ℝ) (u v : Rd d),
      (D (HigherDimLQGMetric.addConst (affineComp r a (X ω)) c)).1 (u, v) =
        Real.exp (ξ * (c - Q * Real.log r)) * (D (X ω)).1 (a + r • u, a + r • v) := by
  filter_upwards [hD.coord P X hX r hr a,
    hD.ae_apply_addFun_const (s8c_lgfPlusCont_affine hX hr a)] with ω h1 h2 c u v
  have e1 : (D (X ω)).1 (a + r • u, a + r • v) =
      Real.exp (ξ * (Q * Real.log r)) * (D (affineComp r a (X ω))).1 (u, v) := by
    rw [add_comm a, add_comm a, h1 u v, ← addFun_const, h2]
  rw [← addFun_const, h2 c u v, e1, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- **The zoom identity for internal metrics**: a.s., for every constant `c`, every set `A` and all `u, v`,
`D_{X(r· + a) + c}(u, v; r⁻¹(A − a)) = e^{ξ(c − Q log r)} D_X(a + r u, a + r v; A)`. -/
theorem ae_internal_zoom (hD : IsStrongExpMetric d ξ Q D) {X : Ω → DistRd d} (hX : IsLGFPlusCont X P)
    {r : ℝ} (hr : 0 < r) (a : Rd d) :
    ∀ᵐ ω ∂P, ∀ (c : ℝ) (A : Set (Rd d)) (u v : Rd d),
      (D (HigherDimLQGMetric.addConst (affineComp r a (X ω)) c)).internal (zoomSet a r A) u v =
        ENNReal.ofReal (Real.exp (ξ * (c - Q * Real.log r))) * (D (X ω)).internal A (a + r • u) (a + r • v) := by
  filter_upwards [ae_dist_zoom hD hX hr a] with ω hω c A u v
  set k : ℝ := Real.exp (ξ * (c - Q * Real.log r))
  have hk0 : 0 < k := Real.exp_pos _
  have hXY : ∀ x y : Rd d, (D (X ω)).1 (a + r • x, a + r • y) =
      k⁻¹ * (D (HigherDimLQGMetric.addConst (affineComp r a (X ω)) c)).1 (x, y) := fun x y => by
    rw [hω c x y, ← mul_assoc, inv_mul_cancel₀ hk0.ne', one_mul]
  have h := internal_zoomAff_eq (X := D (HigherDimLQGMetric.addConst (affineComp r a (X ω)) c)) (Y := D (X ω))
    hr.ne' a (inv_pos.2 hk0) hXY (zoomSet a r A) u v
  rw [image_zoomAff_zoomSet hr.ne' a A] at h
  rw [h, ← mul_assoc, ← ENNReal.ofReal_mul hk0.le, mul_inv_cancel₀ hk0.ne', ENNReal.ofReal_one, one_mul]

/-- **The zoom identity for the transported metric**: for an LGF plus continuous `h̄` and a measurable random
continuous `f`, a.s., for every constant `c`, every map `ϕ`, every `V` and all `u, v`:
`D^{ϕ_{z,r}}(u, v) = e^{ξ(c − Q log r)} D^ϕ(z + r u, z + r v)`, where `D^{ϕ_{z,r}}` is the transported metric of the
zoomed data `(ϕ_{z,r}, r⁻¹(V − z), h̄(r· + ϕ(z)), f(ϕ(z) + r·) + c)`. -/
theorem ae_mobMetric_zoom (hD : IsStrongExpMetric d ξ Q D) {hbar : Ω → DistRd d} {f : Ω → C(Rd d, ℝ)}
    (hhb : IsLGFPlusCont hbar P) (hf : Measurable f) (ϕ : Rd d → Rd d) (z : Rd d) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂P, ∀ (c : ℝ) (V : Set (Rd d)) (u v : Rd d),
      mobMetric D (mobZoom ϕ z r) (zoomSet z r V) (affineComp r (ϕ z) (hbar ω)) (zoomCont (f ω) (ϕ z) r c) u v =
        ENNReal.ofReal (Real.exp (ξ * (c - Q * Real.log r))) *
          mobMetric D ϕ V (hbar ω) (f ω) (z + r • u) (z + r • v) := by
  filter_upwards [ae_internal_zoom hD (hhb.addFun hf) hr (ϕ z)] with ω hω c V u v
  rw [mobMetric_def, mobMetric_def, addFun_affineComp_zoomCont hr, image_mobZoom_zoomSet hr.ne',
    hω c (ϕ '' V) _ _, zoomAff_mobZoom hr.ne', zoomAff_mobZoom hr.ne']

/-- `e^{ξ(−a − Q log r)} = r^{−ξQ} e^{−ξ a}` for `r > 0` -/
theorem exp_zoom_factor (a : ℝ) {r : ℝ} (hr : 0 < r) :
    Real.exp (ξ * (-a - Q * Real.log r)) = r ^ (-(ξ * Q)) * Real.exp (-(ξ * a)) := by
  rw [Real.rpow_def_of_pos hr, ← Real.exp_add]
  congr 1
  ring

/-- **[C] (3.10)–(3.11) and (3.13), bundled** (SGG `lemma26`, GM Lemma 2.6 with ER2): let `(h, h̄, f)` be a coupling a.s.
for `IsMobNbhd ϕ σ W V` (`h`, `h̄` whole-space LGFs, `f` measurable), `z ∈ ℝ^d`, `r > 0`, and put
`h^{z,r} = h(r· + z) − h_r(z)` (`h_r(z)` the sphere average), `h̄̃ = h̄(r· + ϕ(z))`, `f̃ = f(ϕ(z) + r·) − h_r(z)`. Then
1. the zoom `(ϕ_{z,r}, σ(z + r·), r⁻¹(W − z), r⁻¹(V − z))` is in the class;
2. `h^{z,r}` and `h̄̃` are whole-space LGFs and `f̃` is measurable;
3. a.s. `(h^{z,r}, h̄̃, f̃)` is a coupling for the zoom;
4. a.s. for all `u, v`: `D^{ϕ_{z,r}}(u, v) = r^{−ξQ} e^{−ξ h_r(z)} D^ϕ(z + r u, z + r v)`;
5. a.s. for every set `A` and all `u, v`: `D_{h^{z,r}}(u, v; r⁻¹(A − z)) = r^{−ξQ} e^{−ξ h_r(z)} D_h(z + r u, z + r v; A)`.
(With `s_r(z) = r^{ξQ} e^{ξ h_r(z)}` of [C] (3.10), items 4–5 are `s_r(z)⁻¹ D(z + r·, z + r·) = D_{h^{z,r}}`.) -/
theorem mobZoom_bundle (hD : IsStrongExpMetric d ξ Q D) (hϕ : IsMobNbhd ϕ σ W V)
    {h hbar : Ω → DistRd d} {f : Ω → C(Rd d, ℝ)} (hh : IsWholeSpaceLGF h P) (hhb : IsWholeSpaceLGF hbar P)
    (hf : Measurable f) (hc : ∀ᵐ ω ∂P, IsMobCoupling Q ϕ σ W V (h ω) (hbar ω) (f ω)) (z : Rd d) {r : ℝ}
    (hr : 0 < r) :
    IsMobNbhd (mobZoom ϕ z r) (fun u => σ (z + r • u)) (zoomSet z r W) (zoomSet z r V) ∧
    IsWholeSpaceLGF (fun ω => HigherDimLQGMetric.addConst (affineComp r z (h ω)) (-sphereAvg (h ω) r z)) P ∧
    IsWholeSpaceLGF (fun ω => affineComp r (ϕ z) (hbar ω)) P ∧
    Measurable (fun ω => zoomCont (f ω) (ϕ z) r (-sphereAvg (h ω) r z)) ∧
    (∀ᵐ ω ∂P, IsMobCoupling Q (mobZoom ϕ z r) (fun u => σ (z + r • u)) (zoomSet z r W) (zoomSet z r V)
      (HigherDimLQGMetric.addConst (affineComp r z (h ω)) (-sphereAvg (h ω) r z)) (affineComp r (ϕ z) (hbar ω))
      (zoomCont (f ω) (ϕ z) r (-sphereAvg (h ω) r z))) ∧
    (∀ᵐ ω ∂P, ∀ u v : Rd d,
      mobMetric D (mobZoom ϕ z r) (zoomSet z r V) (affineComp r (ϕ z) (hbar ω))
          (zoomCont (f ω) (ϕ z) r (-sphereAvg (h ω) r z)) u v =
        ENNReal.ofReal (r ^ (-(ξ * Q)) * Real.exp (-(ξ * sphereAvg (h ω) r z))) *
          mobMetric D ϕ V (hbar ω) (f ω) (z + r • u) (z + r • v)) ∧
    (∀ᵐ ω ∂P, ∀ (A : Set (Rd d)) (u v : Rd d),
      (D (HigherDimLQGMetric.addConst (affineComp r z (h ω)) (-sphereAvg (h ω) r z))).internal (zoomSet z r A) u v =
        ENNReal.ofReal (r ^ (-(ξ * Q)) * Real.exp (-(ξ * sphereAvg (h ω) r z))) *
          (D (h ω)).internal A (z + r • u) (z + r • v)) := by
  have hcm : Measurable fun ω => -sphereAvg (h ω) r z :=
    ((measurable_sphereAvg_left r z).comp hh.measurable).neg
  refine ⟨hϕ.zoomSet z hr.ne', (hh.affineComp hr z).addConst hcm, hhb.affineComp hr (ϕ z),
    measurable_zoomCont hf hcm (ϕ z) r, ?_, ?_, ?_⟩
  · filter_upwards [hc] with ω hω
    exact hω.zoom hϕ z hr _
  · filter_upwards [ae_mobMetric_zoom hD hhb.isLGFPlusCont hf ϕ z hr] with ω hω u v
    rw [hω, exp_zoom_factor _ hr]
  · filter_upwards [ae_internal_zoom hD hh.isLGFPlusCont hr z] with ω hω A u v
    rw [hω, exp_zoom_factor _ hr]

end ZoomIdentities

/-! ## 6. Almost-sure structure of `D^ϕ` and Weyl scaling (SGG `ConfMetric.lean` §§6–9) -/

section AS

variable {ξ : ℝ} {D : DistRd d → ContMetric d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {hbar : Ω → DistRd d} {f : Ω → C(Rd d, ℝ)}

/-- `(h + c) + g = h + (g + c)`. -/
theorem addFun_addConst_eq_addFun (h : DistRd d) (c : ℝ) (g : C(Rd d, ℝ)) :
    addFun (HigherDimLQGMetric.addConst h c) g = addFun h (g + ContinuousMap.const (Rd d) c) := by
  rw [← addFun_const, addFun_addFun, add_comm]

/-- Axiom I for `h̄ + f`: a.s. `D_{h̄+f}` is a length metric. -/
theorem ae_isLength_addFun (hD : IsStrongExpMetric d ξ Q D) (hhb : IsLGFPlusCont hbar P) (hf : Measurable f) :
    ∀ᵐ ω ∂P, (D (addFun (hbar ω) (f ω))).IsLength :=
  hD.length P _ (hhb.addFun hf)

/-- **Continuity, a.s.**: a.s., for every neighbourhood of the class, `D^ϕ` is continuous on `V × V`. -/
theorem ae_continuousOn_mobMetric (hD : IsStrongExpMetric d ξ Q D) (hhb : IsLGFPlusCont hbar P)
    (hf : Measurable f) :
    ∀ᵐ ω ∂P, ∀ (ϕ : Rd d → Rd d) (σ : Rd d → ℝ) (W V : Set (Rd d)), IsMobNbhd ϕ σ W V →
      ContinuousOn (fun p : Rd d × Rd d => mobMetric D ϕ V (hbar ω) (f ω) p.1 p.2) (V ×ˢ V) :=
  (ae_isLength_addFun hD hhb hf).mono fun _ hω _ _ _ _ hϕ => continuousOn_mobMetric hϕ hω

/-- **Finiteness, a.s.**: a.s., for every neighbourhood of the class, `D^ϕ` is finite on each connected component of
`V`. -/
theorem ae_mobMetric_lt_top (hD : IsStrongExpMetric d ξ Q D) (hhb : IsLGFPlusCont hbar P) (hf : Measurable f) :
    ∀ᵐ ω ∂P, ∀ (ϕ : Rd d → Rd d) (σ : Rd d → ℝ) (W V : Set (Rd d)), IsMobNbhd ϕ σ W V → ∀ z ∈ V,
      ∀ w ∈ connectedComponentIn V z, mobMetric D ϕ V (hbar ω) (f ω) z w < ⊤ :=
  (ae_isLength_addFun hD hhb hf).mono fun _ hω _ _ _ _ hϕ _ hz _ hw => mobMetric_lt_top hϕ hω hz hw

/-- **Weyl**: a.s., for every neighbourhood of the class and every continuous `g`,
`D^ϕ = weylScaleOn ξ g (D h̄) (ϕ '' V)` at `(ϕ ·, ϕ ·)`. -/
theorem ae_mobMetric_eq_weylScaleOn (hD : IsStrongExpMetric d ξ Q D) (hhb : IsLGFPlusCont hbar P) :
    ∀ᵐ ω ∂P, ∀ (ϕ : Rd d → Rd d) (σ : Rd d → ℝ) (W V : Set (Rd d)), IsMobNbhd ϕ σ W V →
      ∀ (g : C(Rd d, ℝ)) (z w : Rd d),
        mobMetric D ϕ V (hbar ω) g z w = weylScaleOn ξ g (D (hbar ω)) (ϕ '' V) (ϕ z) (ϕ w) :=
  (hD.ae_internal_eq_weylScaleOn hhb).mono fun _ hω ϕ _ _ _ hϕ g z w =>
    hω g _ hϕ.isOpen_image_V (ϕ z) (ϕ w)

/-- **Weyl locality**: a.s., if `g₁ = g₂` on `ϕ '' V`, the transported metrics agree. -/
theorem ae_mobMetric_congr (hD : IsStrongExpMetric d ξ Q D) (hhb : IsLGFPlusCont hbar P) :
    ∀ᵐ ω ∂P, ∀ (ϕ : Rd d → Rd d) (σ : Rd d → ℝ) (W V : Set (Rd d)), IsMobNbhd ϕ σ W V →
      ∀ g₁ g₂ : C(Rd d, ℝ), (∀ x ∈ ϕ '' V, g₁ x = g₂ x) → ∀ z w : Rd d,
        mobMetric D ϕ V (hbar ω) g₁ z w = mobMetric D ϕ V (hbar ω) g₂ z w :=
  (ae_mobMetric_eq_weylScaleOn hD hhb).mono fun _ hω ϕ σ W V hϕ g₁ g₂ hg z w => by
    rw [hω ϕ σ W V hϕ g₁ z w, hω ϕ σ W V hϕ g₂ z w]
    exact weylScaleOn_congr fun x hx => by rw [hg x hx]

/-- **Constants in `f`**: a.s., `D^ϕ` for `g + c` is `e^{ξ c}` times `D^ϕ` for `g`. -/
theorem ae_mobMetric_add_const (hD : IsStrongExpMetric d ξ Q D) (hhb : IsLGFPlusCont hbar P) :
    ∀ᵐ ω ∂P, ∀ (ϕ : Rd d → Rd d) (σ : Rd d → ℝ) (W V : Set (Rd d)), IsMobNbhd ϕ σ W V →
      ∀ (g : C(Rd d, ℝ)) (c : ℝ) (z w : Rd d),
        mobMetric D ϕ V (hbar ω) (g + ContinuousMap.const (Rd d) c) z w =
          ENNReal.ofReal (Real.exp (ξ * c)) * mobMetric D ϕ V (hbar ω) g z w :=
  (ae_mobMetric_eq_weylScaleOn hD hhb).mono fun _ hω ϕ σ W V hϕ g c z w => by
    rw [hω ϕ σ W V hϕ _ z w, hω ϕ σ W V hϕ g z w]
    exact weylScaleOn_add_const _ g c _ _ _ _

/-- **Constants in `h̄`**: a.s., replacing `h̄` by `h̄ + c` multiplies `D^ϕ` by `e^{ξ c}`, for every constant `c` at
once (hence also for a random one). -/
theorem ae_mobMetric_addConst (hD : IsStrongExpMetric d ξ Q D) (hhb : IsLGFPlusCont hbar P) :
    ∀ᵐ ω ∂P, ∀ (ϕ : Rd d → Rd d) (σ : Rd d → ℝ) (W V : Set (Rd d)), IsMobNbhd ϕ σ W V →
      ∀ (g : C(Rd d, ℝ)) (c : ℝ) (z w : Rd d),
        mobMetric D ϕ V (HigherDimLQGMetric.addConst (hbar ω) c) g z w =
          ENNReal.ofReal (Real.exp (ξ * c)) * mobMetric D ϕ V (hbar ω) g z w :=
  (ae_mobMetric_add_const hD hhb).mono fun ω hω ϕ σ W V hϕ g c z w => by
    rw [← hω ϕ σ W V hϕ g c z w]
    simp only [mobMetric, addFun_addConst_eq_addFun]

/-- **Two-sided Weyl bounds**: a.s., if `a ≤ ξ g ≤ b` on `ϕ '' V`, then
`e^a D_{h̄}(ϕ·,ϕ·;ϕ(V)) ≤ D^ϕ ≤ e^b D_{h̄}(ϕ·,ϕ·;ϕ(V))`. -/
theorem ae_mobMetric_mem_Icc (hD : IsStrongExpMetric d ξ Q D) (hhb : IsLGFPlusCont hbar P) :
    ∀ᵐ ω ∂P, ∀ (ϕ : Rd d → Rd d) (σ : Rd d → ℝ) (W V : Set (Rd d)), IsMobNbhd ϕ σ W V →
      ∀ (g : C(Rd d, ℝ)) (a b : ℝ), (∀ x ∈ ϕ '' V, a ≤ ξ * g x) → (∀ x ∈ ϕ '' V, ξ * g x ≤ b) →
        ∀ z w : Rd d,
          ENNReal.ofReal (Real.exp a) * (D (hbar ω)).internal (ϕ '' V) (ϕ z) (ϕ w) ≤
              mobMetric D ϕ V (hbar ω) g z w ∧
            mobMetric D ϕ V (hbar ω) g z w ≤
              ENNReal.ofReal (Real.exp b) * (D (hbar ω)).internal (ϕ '' V) (ϕ z) (ϕ w) :=
  (ae_mobMetric_eq_weylScaleOn hD hhb).mono fun _ hω ϕ σ W V hϕ g a b ha hb z w => by
    rw [hω ϕ σ W V hϕ g z w]
    exact ⟨le_weylScaleOn_of_le ha, weylScaleOn_le_of_le hb⟩

omit [IsProbabilityMeasure P] in
/-- The chain formula `ContMetric.chainInf` gives a measurable version of `D^ϕ`. -/
theorem measurable_chainInf_addFun (hD : IsStrongExpMetric d ξ Q D) (hhb : Measurable hbar) (hf : Measurable f)
    (ϕ : Rd d → Rd d) (V : Set (Rd d)) (z w : Rd d) :
    Measurable fun ω => (D (addFun (hbar ω) (f ω))).chainInf (ϕ '' V) (ϕ z) (ϕ w) :=
  (ContMetric.measurable_chainInf (ϕ '' V)).comp
    ((hD.measurable.comp (hhb.addFun hf)).prodMk
      (measurable_const : Measurable fun _ : Ω => ((ϕ z, ϕ w) : Rd d × Rd d)))

/-- a.s., for every neighbourhood of the class, `D^ϕ` equals its measurable version. -/
theorem ae_mobMetric_eq_chainInf (hD : IsStrongExpMetric d ξ Q D) (hhb : IsLGFPlusCont hbar P)
    (hf : Measurable f) :
    ∀ᵐ ω ∂P, ∀ (ϕ : Rd d → Rd d) (σ : Rd d → ℝ) (W V : Set (Rd d)), IsMobNbhd ϕ σ W V → ∀ z w : Rd d,
      mobMetric D ϕ V (hbar ω) (f ω) z w = (D (addFun (hbar ω) (f ω))).chainInf (ϕ '' V) (ϕ z) (ϕ w) :=
  (ae_isLength_addFun hD hhb hf).mono fun _ hω _ _ _ _ hϕ _ _ =>
    ContMetric.internal_eq_chainInf _ hω hϕ.isOpen_image_V _ _

/-- `ω ↦ D^ϕ(z, w)` is a.e.-measurable. -/
theorem aemeasurable_mobMetric (hD : IsStrongExpMetric d ξ Q D) (hϕ : IsMobNbhd ϕ σ W V)
    (hhb : IsLGFPlusCont hbar P) (hf : Measurable f) (z w : Rd d) :
    AEMeasurable (fun ω => mobMetric D ϕ V (hbar ω) (f ω) z w) P :=
  (measurable_chainInf_addFun hD hhb.measurable hf ϕ V z w).aemeasurable.congr
    ((ae_mobMetric_eq_chainInf hD hhb hf).mono fun _ hω => (hω ϕ σ W V hϕ z w).symm)

end AS

/-! ## 7. Locality of `D^ϕ` with respect to `h` (SGG `LocalityConf.lean`) -/

section Locality

/-- A test function on `ℝ^d` supported in the open set `U`, as an element of `𝓓(U)`. -/
def testOnOfSuppRd (U : TopologicalSpace.Opens (Rd d)) (φ : TestRd d) (hφ : tsupport (φ : Rd d → ℝ) ⊆ U) :
    TestOn U where
  toFun := φ
  contDiff' := φ.contDiff
  hasCompactSupport' := φ.hasCompactSupport
  tsupport_subset' := hφ

theorem restrictTo_testOnOfSuppRd (U : TopologicalSpace.Opens (Rd d)) (x : DistRd d) (φ : TestRd d)
    (hφ : tsupport (φ : Rd d → ℝ) ⊆ U) : restrictTo U x (testOnOfSuppRd U φ hφ) = x φ := by
  change x (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := U) (Ω₂ := ⊤) _) = x φ
  congr 1
  ext y
  rw [coe_monoCLM_topRd]
  rfl

/-- The coordinate test function `e_c = comb O c` of `pairJ O`, as a test function on `ℝ^d`. -/
def combRd (O : TopologicalSpace.Opens (Rd d)) (c : CoordJ) : TestRd d :=
  TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := O) (Ω₂ := ⊤) (comb O c)

theorem tsupport_combRd_subset (O : TopologicalSpace.Opens (Rd d)) (c : CoordJ) :
    tsupport (combRd O c : Rd d → ℝ) ⊆ O := by
  rw [combRd, coe_monoCLM_topRd]
  exact (comb O c).tsupport_subset

/-- The `pairJ` coordinates of a restriction are pairings with the `combRd` test functions. -/
theorem pairJ_restrictTo_apply (O : TopologicalSpace.Opens (Rd d)) (x : DistRd d) (c : CoordJ) :
    pairJ O (restrictTo O x) c = x (combRd O c) := rfl

/-- The **transported coordinates** `c ↦ x(τ e_c) − Q ∫ log σ · τ e_c` (`τ = mobPullTest`, PR-C2): the `pairJ O`
coordinates of `(x∘ψ + Q log σ_ψ)|_O`, for an open `O ⊆ ϕ(W)`. -/
def mobCoord (hϕ : IsMobNbhd ϕ σ W V) (Q : ℝ) (O : TopologicalSpace.Opens (Rd d)) (hO : (O : Set (Rd d)) ⊆ ϕ '' W)
    (x : DistRd d) : CoordJ → ℝ := fun c =>
  x (mobPullTest hϕ (combRd O c) ((tsupport_combRd_subset O c).trans hO)) -
    Q * ∫ y, Real.log (σ y) * mobPullTest hϕ (combRd O c) ((tsupport_combRd_subset O c).trans hO) y

theorem measurable_mobCoord (hϕ : IsMobNbhd ϕ σ W V) (Q : ℝ) (O : TopologicalSpace.Opens (Rd d))
    (hO : (O : Set (Rd d)) ⊆ ϕ '' W) : Measurable (mobCoord hϕ Q O hO) :=
  measurable_pi_iff.2 fun _ => (measurable_distOn_apply _).sub_const _

/-- On the coupling event, the transported coordinates are the `pairJ` coordinates of `(h̄ + f)|_O`, for any open
`O ⊆ ϕ(V)`. -/
theorem IsMobCoupling.mobCoord_eq (hϕ : IsMobNbhd ϕ σ W V) {O : TopologicalSpace.Opens (Rd d)}
    (hOV : (O : Set (Rd d)) ⊆ ϕ '' V) (hc : IsMobCoupling Q ϕ σ W V h hbar f) :
    mobCoord hϕ Q O (hOV.trans hϕ.image_subset) h = pairJ O (restrictTo O (addFun hbar f)) := by
  funext c
  have hg : tsupport (combRd O c : Rd d → ℝ) ⊆ ϕ '' V := (tsupport_combRd_subset O c).trans hOV
  have key := hc (combRd O c) _ hg (isMobPull_mobPullTest hϕ (combRd O c) (hg.trans hϕ.image_subset))
  rw [pairJ_restrictTo_apply, addFun_apply]
  show _ - _ = _
  rw [key]
  congr 2
  funext y
  ring

/-- The transported coordinates only depend on `h|_A`: they are a measurable function of the restriction to an open
`A ⊆ V` with `ϕ '' A = O`. -/
theorem exists_mobCoord_eq_restrict (hϕ : IsMobNbhd ϕ σ W V) (A : TopologicalSpace.Opens (Rd d))
    (hAV : (A : Set (Rd d)) ⊆ V) (O : TopologicalSpace.Opens (Rd d)) (hO : (O : Set (Rd d)) = ϕ '' A)
    (hOW : (O : Set (Rd d)) ⊆ ϕ '' W) :
    ∃ R : DistOn A → CoordJ → ℝ, Measurable R ∧ ∀ x : DistRd d, R (restrictTo A x) = mobCoord hϕ Q O hOW x := by
  have hϕA : IsMobNbhd ϕ σ W A := hϕ.mono A.isOpen hAV
  have hsupp : ∀ c, tsupport (mobPullTest hϕ (combRd O c) ((tsupport_combRd_subset O c).trans hOW) : Rd d → ℝ) ⊆
      A := fun c => by
    have hg : tsupport (combRd O c : Rd d → ℝ) ⊆ ϕ '' A := hO ▸ tsupport_combRd_subset O c
    exact IsMobPull.tsupport_subset_V hϕA hg (isMobPull_mobPullTest hϕ _ _)
  refine ⟨fun x c => x (testOnOfSuppRd A _ (hsupp c)) -
    Q * ∫ y, Real.log (σ y) * mobPullTest hϕ (combRd O c) ((tsupport_combRd_subset O c).trans hOW) y, ?_,
    fun x => ?_⟩
  · exact measurable_pi_iff.2 fun c => (measurable_distOn_apply _).sub_const _
  · funext c
    show restrictTo A x (testOnOfSuppRd A _ (hsupp c)) - _ = _
    rw [restrictTo_testOnOfSuppRd]
    rfl

variable {D : DistRd d → ContMetric d} {A : Set (Rd d)}

/-- **Locality of `D^ϕ`, deterministic core**: if `F` is a locality functional of `h̄ + f` on `O = ϕ(A)` (pathwise) and
`(h, h̄, f)` is a coupling, then `D^ϕ(z, w; A) = F(pairJInv O (mobCoord h))(ϕ z, ϕ w)` for `z, w ∈ A`. -/
theorem mobMetric_eq_of_locality (hϕ : IsMobNbhd ϕ σ W V) (hAV : A ⊆ V) {O : TopologicalSpace.Opens (Rd d)}
    (hO : (O : Set (Rd d)) = ϕ '' A) (hc : IsMobCoupling Q ϕ σ W V h hbar f)
    {F : DistOn O → Rd d → Rd d → ℝ≥0∞}
    (hF : ∀ y ∈ O, ∀ y' ∈ O, (D (addFun hbar f)).internal O y y' = F (restrictTo O (addFun hbar f)) y y')
    {z w : Rd d} (hz : z ∈ A) (hw : w ∈ A) :
    mobMetric D ϕ A hbar f z w =
      F (pairJInv O (mobCoord hϕ Q O ((hO ▸ image_mono hAV : (O : Set (Rd d)) ⊆ ϕ '' V).trans
        hϕ.image_subset) h)) (ϕ z) (ϕ w) := by
  have hOV : (O : Set (Rd d)) ⊆ ϕ '' V := hO ▸ image_mono hAV
  rw [hc.mobCoord_eq hϕ hOV, pairJInv_pairJ, mobMetric_def, ← hO]
  have hzO : ϕ z ∈ (O : Set (Rd d)) := hO ▸ mem_image_of_mem ϕ hz
  have hwO : ϕ w ∈ (O : Set (Rd d)) := hO ▸ mem_image_of_mem ϕ hw
  exact hF _ hzO _ hwO

/-- The measurable functional `a ↦ F(pairJInv O a)(ϕ ·, ϕ ·)`. -/
theorem measurable_locFunRd {O : TopologicalSpace.Opens (Rd d)} {F : DistOn O → Rd d → Rd d → ℝ≥0∞}
    (hF : Measurable F) (ϕ : Rd d → Rd d) :
    Measurable fun (a : CoordJ → ℝ) (z w : Rd d) => F (pairJInv O a) (ϕ z) (ϕ w) :=
  measurable_pi_iff.2 fun z => measurable_pi_iff.2 fun w =>
    (measurable_pi_apply (ϕ w)).comp ((measurable_pi_apply (ϕ z)).comp (hF.comp (measurable_pairJInv O)))

section AS

variable {ξ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {h hbar : Ω → DistRd d} {f : Ω → C(Rd d, ℝ)}

/-- **Locality of `D^ϕ`, coordinate form**: for `A ⊆ V` and `O = ϕ(A)` open, a.s. `D^ϕ(·,·;A)` is a measurable
function of the countably many transported pairings of `h`. -/
theorem exists_mobMetric_eq_coord (hD : IsStrongExpMetric d ξ Q D) (hϕ : IsMobNbhd ϕ σ W V) (hAV : A ⊆ V)
    (O : TopologicalSpace.Opens (Rd d)) (hO : (O : Set (Rd d)) = ϕ '' A) (hOW : (O : Set (Rd d)) ⊆ ϕ '' W)
    (hhb : IsLGFPlusCont hbar P) (hf : Measurable f) (hc : ∀ᵐ ω ∂P, IsMobCoupling Q ϕ σ W V (h ω) (hbar ω) (f ω)) :
    ∃ Ψ : (CoordJ → ℝ) → Rd d → Rd d → ℝ≥0∞, Measurable Ψ ∧
      ∀ᵐ ω ∂P, ∀ z ∈ A, ∀ w ∈ A, mobMetric D ϕ A (hbar ω) (f ω) z w = Ψ (mobCoord hϕ Q O hOW (h ω)) z w := by
  obtain ⟨F, hFm, hF⟩ := hD.locality P _ (hhb.addFun hf) O
  refine ⟨fun a z w => F (pairJInv O a) (ϕ z) (ϕ w), measurable_locFunRd hFm ϕ, ?_⟩
  filter_upwards [hc, hF] with ω hcω hFω z hz w hw
  exact mobMetric_eq_of_locality hϕ hAV hO hcω hFω hz hw

/-- **Locality of `D^ϕ`** ([C] Hypothesis 1.2 (ii) for the transported metric): for `A ⊆ V` open, a.s.
`D^ϕ(·,·;A)` is a measurable function of `h|_A` on `A × A`. -/
theorem exists_mobMetric_eq_restrict (hD : IsStrongExpMetric d ξ Q D) (hϕ : IsMobNbhd ϕ σ W V)
    (A : TopologicalSpace.Opens (Rd d)) (hAV : (A : Set (Rd d)) ⊆ V) (hhb : IsLGFPlusCont hbar P)
    (hf : Measurable f) (hc : ∀ᵐ ω ∂P, IsMobCoupling Q ϕ σ W V (h ω) (hbar ω) (f ω)) :
    ∃ G : DistOn A → Rd d → Rd d → ℝ≥0∞, Measurable G ∧
      ∀ᵐ ω ∂P, ∀ z ∈ A, ∀ w ∈ A, mobMetric D ϕ A (hbar ω) (f ω) z w = G (restrictTo A (h ω)) z w := by
  let O : TopologicalSpace.Opens (Rd d) := ⟨ϕ '' A, (hϕ.mono A.isOpen hAV).isOpen_image_V⟩
  have hOW : (O : Set (Rd d)) ⊆ ϕ '' W := image_mono (hAV.trans hϕ.subset)
  obtain ⟨Ψ, hΨ, hΨae⟩ := exists_mobMetric_eq_coord hD hϕ hAV O rfl hOW hhb hf hc
  obtain ⟨R, hR, hRe⟩ := exists_mobCoord_eq_restrict (Q := Q) hϕ A hAV O rfl hOW
  refine ⟨Ψ ∘ R, hΨ.comp hR, ?_⟩
  filter_upwards [hΨae] with ω hω z hz w hw
  rw [hω z hz w hw, Function.comp_apply, hRe]

/-- **Locality, internal-metric form**: a.s. the internal metric induced by `D^ϕ` on `A`,
`internalWith (mobMetric D ϕ V h̄ f) A`, is a measurable function of `h|_A` on `A × A`. -/
theorem exists_internalWith_mobMetric_eq_restrict (hD : IsStrongExpMetric d ξ Q D) (hϕ : IsMobNbhd ϕ σ W V)
    (A : TopologicalSpace.Opens (Rd d)) (hAV : (A : Set (Rd d)) ⊆ V) (hhb : IsLGFPlusCont hbar P)
    (hf : Measurable f) (hc : ∀ᵐ ω ∂P, IsMobCoupling Q ϕ σ W V (h ω) (hbar ω) (f ω)) :
    ∃ G : DistOn A → Rd d → Rd d → ℝ≥0∞, Measurable G ∧
      ∀ᵐ ω ∂P, ∀ z ∈ A, ∀ w ∈ A,
        internalWith (mobMetric D ϕ V (hbar ω) (f ω)) A z w = G (restrictTo A (h ω)) z w := by
  obtain ⟨G, hG, hGae⟩ := exists_mobMetric_eq_restrict hD hϕ A hAV hhb hf hc
  refine ⟨G, hG, ?_⟩
  filter_upwards [hGae] with ω hω z hz w hw
  rw [internalWith_mobMetric hϕ hAV (hϕ.subset (hAV hz)) (hϕ.subset (hAV hw))]
  exact hω z hz w hw

/-- **Locality, universal coordinate form**: one measurable `Ψ` for countably many couplings (same map, possibly
different probability spaces), by universal locality (`universalLocalityRd`, PR-C7). -/
theorem exists_universal_mobMetric_eq_coord (hD : IsStrongExpMetric d ξ Q D) (hϕ : IsMobNbhd ϕ σ W V)
    (hAV : A ⊆ V) (O : TopologicalSpace.Opens (Rd d)) (hO : (O : Set (Rd d)) = ϕ '' A)
    (hOW : (O : Set (Rd d)) ⊆ ϕ '' W) {ι : Type} [Countable ι] {Ωi : ι → Type}
    [∀ i, MeasurableSpace (Ωi i)] (Pi : ∀ i, Measure (Ωi i)) [∀ i, IsProbabilityMeasure (Pi i)]
    (hi hbari : ∀ i, Ωi i → DistRd d) (fi : ∀ i, Ωi i → C(Rd d, ℝ))
    (hhb : ∀ i, IsLGFPlusCont (hbari i) (Pi i)) (hf : ∀ i, Measurable (fi i))
    (hc : ∀ i, ∀ᵐ ω ∂(Pi i), IsMobCoupling Q ϕ σ W V (hi i ω) (hbari i ω) (fi i ω)) :
    ∃ Ψ : (CoordJ → ℝ) → Rd d → Rd d → ℝ≥0∞, Measurable Ψ ∧
      ∀ i, ∀ᵐ ω ∂(Pi i), ∀ z ∈ A, ∀ w ∈ A,
        mobMetric D ϕ A (hbari i ω) (fi i ω) z w = Ψ (mobCoord hϕ Q O hOW (hi i ω)) z w := by
  obtain ⟨F, hFm, hF⟩ := universalLocalityRd hD O ι Ωi Pi (fun i ω => addFun (hbari i ω) (fi i ω))
    fun i => (hhb i).addFun (hf i)
  refine ⟨fun a z w => F (pairJInv O a) (ϕ z) (ϕ w), measurable_locFunRd hFm ϕ, fun i => ?_⟩
  filter_upwards [hc i, hF i] with ω hcω hFω z hz w hw
  exact mobMetric_eq_of_locality hϕ hAV hO hcω hFω hz hw

/-- **Locality, universal restriction form**: one measurable `G` on `𝒟'(A)` for countably many couplings. -/
theorem exists_universal_mobMetric_eq_restrict (hD : IsStrongExpMetric d ξ Q D) (hϕ : IsMobNbhd ϕ σ W V)
    (A : TopologicalSpace.Opens (Rd d)) (hAV : (A : Set (Rd d)) ⊆ V) {ι : Type} [Countable ι] {Ωi : ι → Type}
    [∀ i, MeasurableSpace (Ωi i)] (Pi : ∀ i, Measure (Ωi i)) [∀ i, IsProbabilityMeasure (Pi i)]
    (hi hbari : ∀ i, Ωi i → DistRd d) (fi : ∀ i, Ωi i → C(Rd d, ℝ))
    (hhb : ∀ i, IsLGFPlusCont (hbari i) (Pi i)) (hf : ∀ i, Measurable (fi i))
    (hc : ∀ i, ∀ᵐ ω ∂(Pi i), IsMobCoupling Q ϕ σ W V (hi i ω) (hbari i ω) (fi i ω)) :
    ∃ G : DistOn A → Rd d → Rd d → ℝ≥0∞, Measurable G ∧
      ∀ i, ∀ᵐ ω ∂(Pi i), ∀ z ∈ A, ∀ w ∈ A,
        mobMetric D ϕ A (hbari i ω) (fi i ω) z w = G (restrictTo A (hi i ω)) z w := by
  let O : TopologicalSpace.Opens (Rd d) := ⟨ϕ '' A, (hϕ.mono A.isOpen hAV).isOpen_image_V⟩
  have hOW : (O : Set (Rd d)) ⊆ ϕ '' W := image_mono (hAV.trans hϕ.subset)
  obtain ⟨Ψ, hΨ, hΨae⟩ := exists_universal_mobMetric_eq_coord hD hϕ hAV O rfl hOW Pi hi hbari fi hhb hf hc
  obtain ⟨R, hR, hRe⟩ := exists_mobCoord_eq_restrict (Q := Q) hϕ A hAV O rfl hOW
  refine ⟨Ψ ∘ R, hΨ.comp hR, fun i => ?_⟩
  filter_upwards [hΨae i] with ω hω z hz w hw
  rw [hω z hz w hw, Function.comp_apply, hRe]

omit [IsProbabilityMeasure P] in
/-- **Modulo constants**: adding the same (random) constant to `h` and `h̄` keeps a coupling (pathwise
`IsMobCoupling.addConst`). -/
theorem ae_isMobCoupling_addConst (hϕ : IsMobNbhd ϕ σ W V)
    (hc : ∀ᵐ ω ∂P, IsMobCoupling Q ϕ σ W V (h ω) (hbar ω) (f ω)) (c : Ω → ℝ) :
    ∀ᵐ ω ∂P, IsMobCoupling Q ϕ σ W V (HigherDimLQGMetric.addConst (h ω) (c ω))
      (HigherDimLQGMetric.addConst (hbar ω) (c ω)) (f ω) :=
  hc.mono fun _ hω => hω.addConst hϕ _

/-- **Modulo constants**: a.s., adding a (random) constant `c` to `h̄` multiplies `D^ϕ` by `e^{ξ c}`, for every
neighbourhood of the class and every continuous function. -/
theorem ae_mobMetric_addConst_random (hD : IsStrongExpMetric d ξ Q D) (hhb : IsLGFPlusCont hbar P) (c : Ω → ℝ) :
    ∀ᵐ ω ∂P, ∀ (ϕ : Rd d → Rd d) (σ : Rd d → ℝ) (W V : Set (Rd d)), IsMobNbhd ϕ σ W V →
      ∀ (g : C(Rd d, ℝ)) (z w : Rd d),
        mobMetric D ϕ V (HigherDimLQGMetric.addConst (hbar ω) (c ω)) g z w =
          ENNReal.ofReal (Real.exp (ξ * c ω)) * mobMetric D ϕ V (hbar ω) g z w :=
  (ae_mobMetric_addConst hD hhb).mono fun ω hω ϕ σ W V hϕ g z w => hω ϕ σ W V hϕ g (c ω) z w

/-- **Locality modulo constants**: for a measurable random constant `c` (e.g. `c = −h_r(z)`), a.s.
`e^{ξ c} D^ϕ(·,·;A)` is a measurable function of `(h + c)|_A`. -/
theorem exists_mobMetric_eq_restrict_addConst (hD : IsStrongExpMetric d ξ Q D) (hϕ : IsMobNbhd ϕ σ W V)
    (A : TopologicalSpace.Opens (Rd d)) (hAV : (A : Set (Rd d)) ⊆ V) (hhb : IsLGFPlusCont hbar P)
    (hf : Measurable f) (hc : ∀ᵐ ω ∂P, IsMobCoupling Q ϕ σ W V (h ω) (hbar ω) (f ω)) {c : Ω → ℝ}
    (hcm : Measurable c) :
    ∃ G : DistOn A → Rd d → Rd d → ℝ≥0∞, Measurable G ∧
      ∀ᵐ ω ∂P, ∀ z ∈ A, ∀ w ∈ A,
        ENNReal.ofReal (Real.exp (ξ * c ω)) * mobMetric D ϕ A (hbar ω) (f ω) z w =
          G (restrictTo A (HigherDimLQGMetric.addConst (h ω) (c ω))) z w := by
  obtain ⟨G, hG, hGae⟩ := exists_mobMetric_eq_restrict hD hϕ A hAV (hhb.addConst hcm) hf
    (ae_isMobCoupling_addConst hϕ hc c)
  refine ⟨G, hG, ?_⟩
  filter_upwards [hGae, ae_mobMetric_addConst_random hD hhb c] with ω h1 h2 z hz w hw
  rw [← h2 ϕ σ W A (hϕ.mono A.isOpen hAV) (f ω) z w]
  exact h1 z hz w hw

/-- The companion for `D_h` (Axioms II and III): a.s. `e^{ξ c} D_h(·,·;A)` is a measurable function of
`(h + c)|_A`. -/
theorem exists_internal_eq_restrict_addConst (hD : IsStrongExpMetric d ξ Q D)
    (A : TopologicalSpace.Opens (Rd d)) (hh : IsLGFPlusCont h P) {c : Ω → ℝ} (hcm : Measurable c) :
    ∃ G : DistOn A → Rd d → Rd d → ℝ≥0∞, Measurable G ∧
      ∀ᵐ ω ∂P, ∀ z ∈ A, ∀ w ∈ A,
        ENNReal.ofReal (Real.exp (ξ * c ω)) * (D (h ω)).internal A z w =
          G (restrictTo A (HigherDimLQGMetric.addConst (h ω) (c ω))) z w := by
  obtain ⟨G, hG, hGae⟩ := hD.locality P _ (hh.addConst hcm) A
  refine ⟨G, hG, ?_⟩
  filter_upwards [hGae, hD.ae_internal_eq_weylScaleOn hh] with ω h1 h2 z hz w hw
  rw [← h1 z hz w hw, ← addFun_const, h2 _ A A.isOpen z w]
  exact (weylScaleOn_of_eq_const fun _ _ => rfl).symm

end AS

end Locality

end SmallParameterAllDim.Mob
