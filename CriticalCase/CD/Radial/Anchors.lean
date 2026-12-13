import CriticalCase.CD.Radial.CritLaw
import ConformalDimension.Radial.AnchorsMain
import ConformalDimension.Marks.Residual

/-!
# R8a: Lemma 4.2 (adaptive radial anchors) under `P_* = critLaw` (packet P-CD-R8a)

Source: CD = `source/conformal-dimension-2026-11-23.txt`, Lemma 4.2 (l. 537–576) and the residual-mark paragraph
(l. 577–586); blueprint CD-R §R8 ("Lemma B7.1 holds verbatim at `a = 0` under `critLaw`"); subcritical template
ConformalDimension `Radial/AnchorsMarkov`, `AnchorsXi`, `AnchorsMain` (blueprint B §B7).

* **Strong Markov property under `P_*`** (`lintegral_mul_realShift_fwdFilt_crit`): at a finite stopping time `S` of the
  forward filtration `𝔊_t = σ(𝔉₀, w|_{[0,t]})` (`fwdFilt d`), the forward increments after `S` are a standard Brownian
  motion independent of `𝔊_S`. Route: `critLaw` is by definition a glued product, so
  `P_* = (W ⊗ P_* ∘ pastMap⁻¹) ∘ glue⁻¹` (`map_glue_critLaw`), and the fibrewise argument of the subcritical
  `lintegral_mul_realShift_fwdFilt` applies verbatim with the drift `a = 0`.
* **Lemma B7.1 / Corollary B7.2 at `a = 0`** (`anchors_exp_moment_crit`, headline `anchors_exceedance_crit`).
* **Square-exponential moments** (the paper's (4.4)): `anchors_sq_exp_moment_crit`
  (`E_* exp(c Σ_n Ξ_{S_n}²) ≤ K^N`), from the per-anchor form of the pathwise decomposition (`xiE_le_decomp_anchor`),
  weighted Cauchy–Schwarz, and `E exp(θ Ξ_0(V)²) < ∞` for small `θ` (`lintegral_exp_sq_xiE_lt_top`).
* The graph nodes `cd.lem.4.2`, `#square-exponential-moments`, `#time-supremum`, `#spacing-replacement` (contracts
  `@crit-1`) are stated and proved below for the smooth radial component `R_t(x) = P(w(t+·) − w(t))(x)` of (4.3)
  (ConformalDimension `Marks.radial_eq_integral`: `R_t(x) = ∫_0^∞ ∂_r[k(e^{−r}x)](w(t+r) − w(t)) dr` for `‖x‖ ≥ 2`)
  on the annulus `A_ρ = {2 ≤ ‖x‖ ≤ ρ}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace CriticalCase.CD.Radial

open ConformalDimension ConformalDimension.Radial LBMHigherDim LBMHigherDim.DMS HigherDimLQGMetric

variable {d : ℕ}

/-! ### The forward path under `critLaw` -/

/-- Zero drift: `driftBMLaw 0 0` is the Wiener law. -/
theorem driftBMLaw_zero_eq_realWienerLaw : driftBMLaw 0 0 = BouRabeeGwynne.realWienerLaw := by
  have e : driftPath 0 0 = id := by
    funext w; ext t; simp [driftPath]
  rw [driftBMLaw, e, Measure.map_id]

/-- `V ↦ V − V(0)` pushes the Wiener law to `driftBMLaw 0 0`. -/
theorem map_recentre_zero_realWienerLaw :
    BouRabeeGwynne.realWienerLaw.map (recentre 0) = driftBMLaw 0 0 := by
  have h0 : ∀ᵐ V ∂BouRabeeGwynne.realWienerLaw, V 0 = 0 := by
    have := ae_driftBMLaw_zero 0
    rwa [driftBMLaw_zero_eq_realWienerLaw] at this
  have e : recentre 0 =ᵐ[BouRabeeGwynne.realWienerLaw] id := by
    filter_upwards [h0] with V hV
    ext r; simp [recentre, hV]
  rw [Measure.map_congr e, Measure.map_id, driftBMLaw_zero_eq_realWienerLaw]

/-- The past data of the environment glued from a past path and `(g, ϑ)` (the forward path is irrelevant). -/
def pastOf (p : C(ℝ≥0, ℝ) × (DistRd d × UnitAddCircle)) : envSpace d :=
  pastMap (glueEnv (((0 : C(ℝ≥0, ℝ)), p.1), p.2))

theorem measurable_pastOf : Measurable (pastOf (d := d)) :=
  measurable_pastMap.comp (measurable_glueEnv.comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))

theorem fwdPath_glueEnv (p : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) × (DistRd d × UnitAddCircle)) :
    fwdPath (glueEnv p).1 = recentre 0 p.1.1 := by
  ext r
  show LBMHigherDim.Copy.twoSidedPath p.1 (r : ℝ) = 0 + p.1.1 r - p.1.1 0
  rw [twoSidedPath_of_nonneg _ (NNReal.coe_nonneg r), Real.toNNReal_coe]; ring

theorem pastMap_glueEnv (p : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) × (DistRd d × UnitAddCircle)) :
    pastMap (glueEnv p) = pastOf (p.1.2, p.2) := by
  refine Prod.ext ?_ rfl
  ext t
  show LBMHigherDim.Copy.twoSidedPath p.1 (min t 0) =
    LBMHigherDim.Copy.twoSidedPath ((0 : C(ℝ≥0, ℝ)), p.1.2) (min t 0)
  rw [twoSidedPath_of_nonpos _ (min_le_right t 0), twoSidedPath_of_nonpos _ (min_le_right t 0)]

variable {ξ : ℝ} {μG : Measure (DistRd d)}

/-- **The forward path is independent of the past data under `P_*`** and is a standard Brownian motion:
`(w⁺, pastMap)_* P_* = driftBMLaw 0 0 ⊗ pastMap_* P_*` (twin of `map_fwd_past_palmLaw`, Lemma B2.3(a), at `a = 0`;
here by construction of `critLaw`). -/
theorem map_fwd_past_critLaw (hξ : 0 < ξ) [IsProbabilityMeasure μG] :
    (critLaw d ξ μG).map (fun ω => (fwdPath ω.1, pastMap ω)) =
      (driftBMLaw 0 0).prod ((critLaw d ξ μG).map pastMap) := by
  have := isProbabilityMeasure_critPastLaw hξ
  have hrec : Measurable (recentre 0) := measurable_recentre_uncurry.comp (measurable_const.prodMk measurable_id)
  have hΨ : Measurable fun ω : envSpace d => (fwdPath ω.1, pastMap ω) :=
    (measurable_fwdPath.comp measurable_fst).prodMk measurable_pastMap
  have hA := measurePreserving_prodAssoc BouRabeeGwynne.realWienerLaw (critPastLaw ξ) (μG.prod circleLaw)
  have e1 : (fun ω : envSpace d => (fwdPath ω.1, pastMap ω)) ∘ glueEnv =
      Prod.map (recentre 0) (pastOf (d := d)) ∘ MeasurableEquiv.prodAssoc := by
    funext p
    simp only [Function.comp_apply, Prod.map_apply, MeasurableEquiv.prodAssoc, MeasurableEquiv.coe_mk,
      Equiv.prodAssoc_apply]
    rw [fwdPath_glueEnv, pastMap_glueEnv]
  have e2 : (pastMap (d := d)) ∘ glueEnv = (pastOf (d := d)) ∘ Prod.snd ∘ MeasurableEquiv.prodAssoc := by
    funext p
    simp only [Function.comp_apply, MeasurableEquiv.prodAssoc, MeasurableEquiv.coe_mk, Equiv.prodAssoc_apply]
    rw [pastMap_glueEnv]
  have hpast : (critLaw d ξ μG).map pastMap = ((critPastLaw ξ).prod (μG.prod circleLaw)).map pastOf := by
    rw [critLaw, Measure.map_map measurable_pastMap measurable_glueEnv, e2,
      ← Measure.map_map measurable_pastOf (measurable_snd.comp hA.measurable),
      ← Measure.map_map measurable_snd hA.measurable, hA.map_eq, Measure.map_snd_prod, measure_univ, one_smul]
  rw [hpast, critLaw, Measure.map_map hΨ measurable_glueEnv, e1,
    ← Measure.map_map (hrec.prodMap measurable_pastOf) hA.measurable, hA.map_eq,
    ← Measure.map_prod_map _ _ hrec measurable_pastOf, map_recentre_zero_realWienerLaw]

/-- **Gluing form** (twin of `map_glue_palmLaw` at `a = 0`): `P_* = (driftBMLaw 0 0 ⊗ P_* ∘ pastMap⁻¹) ∘ glue⁻¹`. -/
theorem map_glue_critLaw (hξ : 0 < ξ) [IsProbabilityMeasure μG] :
    ((driftBMLaw 0 0).prod ((critLaw d ξ μG).map pastMap)).map glue = critLaw d ξ μG := by
  have hΞ : Measurable fun ω : envSpace d => (fwdPath ω.1, pastMap ω) :=
    (measurable_fwdPath.comp measurable_fst).prodMk measurable_pastMap
  rw [← map_fwd_past_critLaw hξ, Measure.map_map measurable_glue hΞ]
  have e : (glue ∘ fun ω : envSpace d => (fwdPath ω.1, pastMap ω)) = id := funext glue_fwd_past
  rw [e, Measure.map_id]

/-- **Strong Markov property under `P_*`** (twin of `lintegral_mul_realShift_fwdFilt` at `a = 0`): at a finite
stopping time `S` of the forward filtration, `E_*[X · F(w⁺(S + ·) − w⁺(S))] = E_*[X] E[F(V)]` for `𝔊_S`-measurable
`X ≥ 0`, `V` a standard Brownian motion. -/
theorem lintegral_mul_realShift_fwdFilt_crit (hξ : 0 < ξ) [IsProbabilityMeasure μG] {S : envSpace d → ℝ≥0∞}
    (hS : IsStoppingTime (fwdFilt d) S) (hfin : ∀ᵐ ω ∂(critLaw d ξ μG), S ω ≠ ⊤) {X : envSpace d → ℝ≥0∞}
    (hX : Measurable[hS.measurableSpace] X) {F : C(ℝ≥0, ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, X ω * F (realShift (S ω).toNNReal (fwdPath ω.1)) ∂(critLaw d ξ μG) =
      (∫⁻ ω, X ω ∂(critLaw d ξ μG)) * ∫⁻ V, F V ∂(driftBMLaw 0 0) := by
  have := isProbabilityMeasure_critLaw hξ μG
  set ν := (critLaw d ξ μG).map pastMap
  have hXm : Measurable X := hX.mono hS.measurableSpace_le le_rfl
  have hSm : Measurable S := hS.measurable'
  have hint : Measurable fun ω : envSpace d => X ω * F (realShift (S ω).toNNReal (fwdPath ω.1)) :=
    hXm.mul (hF.comp (measurable_realShift_uncurry.comp
      ((ENNReal.measurable_toNNReal.comp hSm).prodMk (measurable_fwdPath.comp measurable_fst))))
  have hσ : ∀ η : envSpace d, IsStoppingTime realFilt fun V => S (glue (V, η)) := fun η t =>
    measurableSet_glue_fwdFilt (hS t) η
  have hh : ∀ η : envSpace d, Measurable[(hσ η).measurableSpace] fun V => X (glue (V, η)) := fun η B hB =>
    ⟨measurable_glue_iSup η (hX hB).1, fun t => measurableSet_glue_fwdFilt ((hX hB).2 t) η⟩
  have hfinν : ∀ᵐ η ∂ν, ∀ᵐ V ∂(driftBMLaw 0 0), S (glue (V, η)) ≠ ⊤ := by
    have h1 : ∀ᵐ p ∂((driftBMLaw 0 0).prod ν), S (glue p) ≠ ⊤ := by
      have := hfin
      rw [← map_glue_critLaw (μG := μG) hξ] at this
      exact ae_of_ae_map measurable_glue.aemeasurable this
    have h2 := Measure.ae_ae_of_ae_prod h1
    exact (Measure.ae_ae_comm (p := fun V η => S (glue (V, η)) ≠ ⊤)
      ((measurableSet_singleton ⊤).compl.preimage (hSm.comp measurable_glue))).1 h2
  have hfib : ∀ᵐ η ∂ν, ∫⁻ V, X (glue (V, η)) * F (realShift (S (glue (V, η))).toNNReal V)
      ∂(driftBMLaw 0 0) = (∫⁻ V, X (glue (V, η)) ∂(driftBMLaw 0 0)) * ∫⁻ V, F V ∂(driftBMLaw 0 0) :=
    hfinν.mono fun η hη => lintegral_mul_realShift_stopping_driftBMLaw 0 (hσ η) hη (hh η) hF
  have hglue_int : Measurable fun p : C(ℝ≥0, ℝ) × envSpace d =>
      X (glue p) * F (realShift (S (glue p)).toNNReal (fwdPath (glue p).1)) := hint.comp measurable_glue
  have e1 : ∀ p : C(ℝ≥0, ℝ) × envSpace d,
      X (glue p) * F (realShift (S (glue p)).toNNReal (fwdPath (glue p).1)) =
        X (glue p) * F (realShift (S (glue p)).toNNReal p.1) := fun p => by
    rw [fwdPath_glue, realShift_recentre]
  calc ∫⁻ ω, X ω * F (realShift (S ω).toNNReal (fwdPath ω.1)) ∂(critLaw d ξ μG)
      = ∫⁻ p, X (glue p) * F (realShift (S (glue p)).toNNReal p.1) ∂((driftBMLaw 0 0).prod ν) := by
        conv_lhs => rw [← map_glue_critLaw (μG := μG) hξ]
        rw [lintegral_map hint measurable_glue]
        exact lintegral_congr fun p => e1 p
    _ = ∫⁻ η, ∫⁻ V, X (glue (V, η)) * F (realShift (S (glue (V, η))).toNNReal V) ∂(driftBMLaw 0 0) ∂ν := by
        rw [lintegral_prod_symm _ (by
          have := hglue_int
          simp_rw [e1] at this
          exact this.aemeasurable)]
    _ = ∫⁻ η, (∫⁻ V, X (glue (V, η)) ∂(driftBMLaw 0 0)) * ∫⁻ V, F V ∂(driftBMLaw 0 0) ∂ν :=
        lintegral_congr_ae hfib
    _ = (∫⁻ η, ∫⁻ V, X (glue (V, η)) ∂(driftBMLaw 0 0) ∂ν) * ∫⁻ V, F V ∂(driftBMLaw 0 0) :=
        lintegral_mul_const _ ((hXm.comp measurable_glue).lintegral_prod_left')
    _ = (∫⁻ ω, X ω ∂(critLaw d ξ μG)) * ∫⁻ V, F V ∂(driftBMLaw 0 0) := by
        congr 1
        conv_rhs => rw [← map_glue_critLaw (μG := μG) hξ]
        rw [lintegral_map hXm measurable_glue,
          lintegral_prod_symm (fun p => X (glue p)) (hXm.comp measurable_glue).aemeasurable]

/-! ### `Ξ` is finite on the good set at `a = 0` -/

/-- On `goodSet d 0` (`w(0) = 0`, `w` sublinear), `Ξ_t < ∞` for every `t` (twin of `xiE_lt_top` at `a = 0`). -/
theorem xiE_lt_top_of_mem_goodSet_zero {ω : envSpace d} (hω : ω ∈ goodSet d 0) (t : ℝ) : xiE ω.1 t < ∞ := by
  obtain ⟨C, hC⟩ := hω.2 1 one_pos
  set C₀ := max C 0
  have hb : ∀ v : ℝ, |ω.1 v| ≤ |v| + C₀ := fun v => by
    have := hC v
    simp only [driftAdd_apply, neg_zero, zero_mul, add_zero, one_mul] at this
    linarith [le_max_left C 0]
  set A := 2 * (|t| + 1 + C₀)
  have hosc : ∀ l : ℕ, oscR ω.1 (t + l) (t + l + 1) ≤ A + 2 * l := fun l => by
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have hC₀ : 0 ≤ C₀ := le_max_right C 0
    refine oscR_le (by positivity) fun s hs s' hs' => ?_
    have hs1 : |s| ≤ |t| + l + 1 := abs_le.2 ⟨by linarith [neg_abs_le t, hs.1], by linarith [le_abs_self t, hs.2]⟩
    have hs1' : |s'| ≤ |t| + l + 1 :=
      abs_le.2 ⟨by linarith [neg_abs_le t, hs'.1], by linarith [le_abs_self t, hs'.2]⟩
    calc |ω.1 s - ω.1 s'| ≤ |ω.1 s| + |ω.1 s'| := abs_sub _ _
      _ ≤ (|s| + C₀) + (|s'| + C₀) := add_le_add (hb s) (hb s')
      _ ≤ A + 2 * l := by simp only [A]; linarith
  have hsum : Summable fun l : ℕ => Real.exp (-(l : ℝ)) * (A + 2 * l) := by
    have h1 : Summable fun l : ℕ => Real.exp (-(l : ℝ)) := by
      simpa using Real.summable_exp_nat_mul_iff.2 (by norm_num : (-1 : ℝ) < 0)
    have h2 : Summable fun l : ℕ => (l : ℝ) ^ 1 * Real.exp (-1 * l) := Real.summable_pow_mul_exp_neg_nat_mul 1 one_pos
    refine ((h1.mul_left A).add (h2.mul_left 2)).congr fun l => ?_
    simp only [pow_one, neg_mul, one_mul]; ring
  have hA0 : 0 ≤ A := by have := le_max_right C 0; positivity
  calc xiE ω.1 t ≤ ∑' l : ℕ, ENNReal.ofReal (Real.exp (-(l : ℝ)) * (A + 2 * l)) :=
        ENNReal.tsum_le_tsum fun l => ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (hosc l) (Real.exp_pos _).le)
    _ = ENNReal.ofReal (∑' l : ℕ, Real.exp (-(l : ℝ)) * (A + 2 * l)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun l => mul_nonneg (Real.exp_pos _).le (by positivity)) hsum).symm
    _ < ∞ := ENNReal.ofReal_lt_top

theorem goodSet_zero_of_mem_critGood {ω : envSpace d} (hω : ω ∈ critGood d ξ) : ω ∈ goodSet d 0 := hω.1.1

theorem ae_goodSet_zero_critLaw (hξ : 0 < ξ) [IsProbabilityMeasure μG] :
    ∀ᵐ ω ∂(critLaw d ξ μG), ω ∈ goodSet d 0 :=
  (ae_critGood_critLaw hξ).2.mono fun _ hω => goodSet_zero_of_mem_critGood hω

/-! ### Lemma B7.1 and Corollary B7.2 at `a = 0` -/

/-- **Lemma B7.1 under `P_*`** (twin of `anchors_exp_moment` at `a = 0`): for every `β ≥ 0` there is `K_β ≥ 0` such
that for every `N` and all finite stopping times `S_0, …, S_{N−1}` of the forward filtration with
`S_{n+1} − S_n ≥ 1`: `E_* exp(β Σ_{n<N} Ξ_{S_n}) ≤ K_β^N`. -/
theorem anchors_exp_moment_crit (hξ : 0 < ξ) [IsProbabilityMeasure μG] {β : ℝ} (hβ : 0 ≤ β) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N : ℕ) (S : ℕ → envSpace d → ℝ≥0∞), (∀ n, IsStoppingTime (fwdFilt d) (S n)) →
      (∀ n, ∀ᵐ ω ∂(critLaw d ξ μG), S n ω ≠ ⊤) → (∀ n, n + 1 < N → ∀ ω, S n ω + 1 ≤ S (n + 1) ω) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (β * ∑ n ∈ Finset.range N, radialXi ω.1 (S n ω).toReal))
          ∂(critLaw d ξ μG) ≤ ENNReal.ofReal (K ^ N) := by
  obtain ⟨Cd, hCdE⟩ : ∃ Cd : ℝ, decompC = ENNReal.ofReal Cd :=
    ⟨decompC.toReal, (ENNReal.ofReal_toReal decompC_lt_top.ne).symm⟩
  have hCd : 0 ≤ Cd := by
    by_contra h
    push Not at h
    have : decompC = 0 := by rw [hCdE, ENNReal.ofReal_of_nonpos h.le]
    have hpos : decompC ≠ 0 := by
      unfold decompC
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
      · exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
      · exact ENNReal.inv_ne_zero.2 (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
      · exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
      · exact ENNReal.inv_ne_zero.2 (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
    exact hpos this
  obtain ⟨K₀, hK₀def⟩ : ∃ K₀ : ℝ≥0∞,
      K₀ = ∫⁻ V, ENNReal.ofReal (Real.exp (β * Cd * (xiE (extF V) 0).toReal)) ∂(driftBMLaw 0 0) := ⟨_, rfl⟩
  have hK₀ : K₀ < ∞ := by rw [hK₀def]; exact lintegral_exp_xiE_lt_top le_rfl (β * Cd)
  refine ⟨K₀.toReal, ENNReal.toReal_nonneg, fun N S hS hfin hsep => ?_⟩
  have := isProbabilityMeasure_critLaw hξ μG
  obtain ⟨v, hv⟩ : ∃ v : ℕ → envSpace d → C(ℝ, ℝ), ∀ m ω, v m ω =
      if m + 1 < N then extF (stopAt (S (m + 1) ω).toNNReal (fwdPath ω.1)) else extF (fwdPath ω.1) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℕ → envSpace d → ℝ≥0∞, ∀ m ω, Y m ω =
      ENNReal.ofReal (Real.exp (β * Cd * (xiE (v m ω) (S m ω).toReal).toReal)) := ⟨_, fun _ _ => rfl⟩
  have hs0 : ∀ m ω, 0 ≤ (S m ω).toReal := fun m ω => ENNReal.toReal_nonneg
  have hsep' : ∀ ω, (∀ n, S n ω ≠ ⊤) → ∀ m, m + 1 < N → (S m ω).toReal + 1 ≤ (S (m + 1) ω).toReal :=
    fun ω hω m h => by
      have h1 := ENNReal.toReal_mono (hω (m + 1)) (hsep m h ω)
      rwa [ENNReal.toReal_add (hω m) ENNReal.one_ne_top, ENNReal.toReal_one] at h1
  have hvle : ∀ ω, ∀ m, xiE (v m ω) (S m ω).toReal ≤ xiE (extF (fwdPath ω.1)) (S m ω).toReal := fun ω m => by
    rw [hv]
    split_ifs
    · exact xiE_extF_stopAt_le _ _ (hs0 m ω)
    · exact le_rfl
  have hfinXi : ∀ ω ∈ goodSet d 0, ∀ t, 0 ≤ t → xiE (extF (fwdPath ω.1)) t < ∞ := fun ω hω t ht => by
    rw [xiE_extF_fwdPath _ ht]; exact xiE_lt_top_of_mem_goodSet_zero hω t
  -- Step 1: the pathwise bound
  have hpt : ∀ᵐ ω ∂(critLaw d ξ μG),
      ENNReal.ofReal (Real.exp (β * ∑ n ∈ Finset.range N, radialXi ω.1 (S n ω).toReal)) ≤
        ∏ m ∈ Finset.range N, Y m ω := by
    filter_upwards [ae_goodSet_zero_critLaw (μG := μG) hξ, ae_all_iff.2 hfin] with ω hω hfinω
    have hdec := sum_xiE_le_decomp (s := fun n => (S n ω).toReal) (hsep' ω hfinω) (extF (fwdPath ω.1))
      (fun m => v m ω) (fun m _ x hx1 hx2 => by
        rw [hv]
        split_ifs with h
        · have hx0 : 0 ≤ x := (hs0 m ω).trans hx1
          rw [extF_apply, extF_apply, stopAt_apply, min_eq_left]
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hx0, ENNReal.coe_toNNReal_eq_toReal]
          exact hx2 h
        · rfl)
    have hfin1 : ∀ n, xiE (extF (fwdPath ω.1)) (S n ω).toReal ≠ ⊤ := fun n => (hfinXi ω hω _ (hs0 n ω)).ne
    have hfin2 : ∀ m, xiE (v m ω) (S m ω).toReal ≠ ⊤ := fun m =>
      ne_top_of_le_ne_top (hfin1 m) (hvle ω m)
    have hsum : ∑ n ∈ Finset.range N, radialXi ω.1 (S n ω).toReal ≤
        Cd * ∑ m ∈ Finset.range N, (xiE (v m ω) (S m ω).toReal).toReal := by
      have e1 : ∑ n ∈ Finset.range N, radialXi ω.1 (S n ω).toReal =
          (∑ n ∈ Finset.range N, xiE (extF (fwdPath ω.1)) (S n ω).toReal).toReal := by
        rw [ENNReal.toReal_sum fun n _ => hfin1 n]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [radialXi_eq_toReal, xiE_extF_fwdPath _ (hs0 n ω)]
      have e2 : Cd * ∑ m ∈ Finset.range N, (xiE (v m ω) (S m ω).toReal).toReal =
          (decompC * ∑ m ∈ Finset.range N, xiE (v m ω) (S m ω).toReal).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun m _ => hfin2 m, hCdE, ENNReal.toReal_ofReal hCd]
      rw [e1, e2]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top decompC_lt_top.ne
        (ENNReal.sum_ne_top.2 fun m _ => hfin2 m)) hdec
    calc ENNReal.ofReal (Real.exp (β * ∑ n ∈ Finset.range N, radialXi ω.1 (S n ω).toReal))
        ≤ ENNReal.ofReal (Real.exp (β * (Cd * ∑ m ∈ Finset.range N, (xiE (v m ω) (S m ω).toReal).toReal))) :=
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hsum hβ))
      _ = ∏ m ∈ Finset.range N, Y m ω := by
          rw [← mul_assoc, Finset.mul_sum, Real.exp_sum,
            ENNReal.ofReal_prod_of_nonneg fun m _ => (Real.exp_pos _).le]
          exact Finset.prod_congr rfl fun m _ => (hYdef m ω).symm
  -- Step 2: the iteration
  have hmono : ∀ m m', m ≤ m' → m' < N → S m ≤ S m' := fun m m' hmm' hm' ω => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmm'
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have h1 := ih (by omega) (by omega)
      have h2 := hsep (m + k) (by omega) ω
      exact h1.trans ((le_self_add).trans h2)
  have hY : ∀ m, m + 1 < N → Measurable[(hS (m + 1)).measurableSpace] (Y m) := fun m hm => by
    have h1 : Measurable[(hS (m + 1)).measurableSpace] (S m) :=
      (hS m).measurable.mono ((hS m).measurableSpace_mono (hS (m + 1)) (hmono m (m + 1) (by omega) hm)) le_rfl
    have h2 := measurable_stopAt_stopping (hS (m + 1))
    have e : Y m = fun ω => ENNReal.ofReal (Real.exp (β * Cd *
        (xiE (extF (stopAt (S (m + 1) ω).toNNReal (fwdPath ω.1))) (S m ω).toReal).toReal)) := by
      funext ω; rw [hYdef, hv]; simp only [hm, ↓reduceIte]
    rw [e]
    have h3 : Measurable[(hS (m + 1)).measurableSpace] fun ω : envSpace d =>
        ((S m ω, stopAt (S (m + 1) ω).toNNReal (fwdPath ω.1)) : ℝ≥0∞ × C(ℝ≥0, ℝ)) := h1.prodMk h2
    have h4 := Measurable.comp (g := fun q : ℝ≥0∞ × C(ℝ≥0, ℝ) => xiE (extF q.2) q.1.toReal)
      (f := fun ω : envSpace d => ((S m ω, stopAt (S (m + 1) ω).toNNReal (fwdPath ω.1)) : ℝ≥0∞ × C(ℝ≥0, ℝ)))
      measurable_xiE_extF_uncurry h3
    have h5 : Measurable fun x : ℝ≥0∞ => ENNReal.ofReal (Real.exp (β * Cd * x.toReal)) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul ENNReal.measurable_toReal))
    exact Measurable.comp (g := fun x : ℝ≥0∞ => ENNReal.ofReal (Real.exp (β * Cd * x.toReal))) h5 h4
  have hK : ∀ m < N, ∀ X : envSpace d → ℝ≥0∞, Measurable[(hS m).measurableSpace] X →
      ∫⁻ ω, X ω * Y m ω ∂(critLaw d ξ μG) ≤ ENNReal.ofReal K₀.toReal * ∫⁻ ω, X ω ∂(critLaw d ξ μG) := by
    intro m _ X hX
    have hF : Measurable fun V' : C(ℝ≥0, ℝ) => ENNReal.ofReal (Real.exp (β * Cd * (xiE (extF V') 0).toReal)) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
        (ENNReal.measurable_toReal.comp (measurable_xiE_uncurry.comp
          (f := fun V' : C(ℝ≥0, ℝ) => ((extF V', (0 : ℝ)) : C(ℝ, ℝ) × ℝ))
          (measurable_extF.prodMk measurable_const)))))
    have hSM := lintegral_mul_realShift_fwdFilt_crit (μG := μG) hξ (hS m) (hfin m) hX hF
    have hle : ∀ᵐ ω ∂(critLaw d ξ μG), X ω * Y m ω ≤ X ω * ENNReal.ofReal (Real.exp (β * Cd *
        (xiE (extF (realShift (S m ω).toNNReal (fwdPath ω.1))) 0).toReal)) := by
      filter_upwards [ae_goodSet_zero_critLaw (μG := μG) hξ] with ω hω
      rw [hYdef]
      refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hβ hCd))))
      rw [xiE_extF_realShift, ENNReal.coe_toNNReal_eq_toReal]
      exact ENNReal.toReal_mono (hfinXi ω hω _ (hs0 m ω)).ne (hvle ω m)
    refine (lintegral_mono_ae hle).trans (le_of_eq ?_)
    rw [hSM, ← hK₀def, ENNReal.ofReal_toReal hK₀.ne, mul_comm]
  have hiter := lintegral_prod_le_pow_of_chain (P := critLaw d ξ μG) N (fun m => (hS m).measurableSpace)
    (fun m m' hmm' hm' => (hS m).measurableSpace_mono (hS m') (hmono m m' hmm' hm')) Y hY hK
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (β * ∑ n ∈ Finset.range N, radialXi ω.1 (S n ω).toReal))
        ∂(critLaw d ξ μG) ≤ ∫⁻ ω, ∏ m ∈ Finset.range N, Y m ω ∂(critLaw d ξ μG) := lintegral_mono_ae hpt
    _ ≤ ENNReal.ofReal K₀.toReal ^ N := hiter
    _ = ENNReal.ofReal (K₀.toReal ^ N) := (ENNReal.ofReal_pow ENNReal.toReal_nonneg N).symm

/-- **Headline of R8a — Corollary B7.2 under `P_*`** (CD Lemma 4.2, linear form; twin of `anchors_exceedance` at
`a = 0`): with `K_β` of Lemma B7.1, for finite separated stopping times of the forward filtration and reals `x_n`:
`P_*(Ξ_{S_n} > x_n for all n < N) ≤ K_β^N e^{−β Σ_{n<N} x_n}`. The dilation invariance `hG` of the residual law is
not needed (the forward path is a Brownian motion independent of the past data by construction of `critLaw`). -/
theorem anchors_exceedance_crit (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) {β : ℝ}
    (hβ : 0 ≤ β) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N : ℕ) (S : ℕ → envSpace d → ℝ≥0∞), (∀ n, IsStoppingTime (fwdFilt d) (S n)) →
      (∀ n, ∀ᵐ ω ∂(critLaw d ξ μG), S n ω ≠ ⊤) → (∀ n, n + 1 < N → ∀ ω, S n ω + 1 ≤ S (n + 1) ω) →
      ∀ x : ℕ → ℝ, critLaw d ξ μG {ω | ∀ n < N, x n < radialXi ω.1 (S n ω).toReal} ≤
        ENNReal.ofReal (K ^ N * Real.exp (-(β * ∑ n ∈ Finset.range N, x n))) := by
  have _ := hG
  obtain ⟨K, hK0, hK⟩ := anchors_exp_moment_crit (μG := μG) hξ hβ
  refine ⟨K, hK0, fun N S hS hfin hsep x => ?_⟩
  set E := {ω : envSpace d | ∀ n < N, x n < radialXi ω.1 (S n ω).toReal}
  have hSm : ∀ n, Measurable (S n) := fun n => (hS n).measurable'
  have hXi : ∀ n, Measurable fun ω : envSpace d => radialXi ω.1 (S n ω).toReal := fun n =>
    measurable_radialXi_uncurry.comp (f := fun ω : envSpace d => ((ω.1, (S n ω).toReal) : C(ℝ, ℝ) × ℝ))
      (measurable_fst.prodMk (ENNReal.measurable_toReal.comp (hSm n)))
  have hE : MeasurableSet E := by
    have : E = ⋂ n ∈ Finset.range N, {ω | x n < radialXi ω.1 (S n ω).toReal} := by
      ext ω; simp [E]
    rw [this]
    exact Finset.measurableSet_biInter _ fun n _ => measurableSet_lt measurable_const (hXi n)
  set c := Real.exp (-(β * ∑ n ∈ Finset.range N, x n))
  have hpt : ∀ ω, E.indicator 1 ω ≤
      ENNReal.ofReal c * ENNReal.ofReal (Real.exp (β * ∑ n ∈ Finset.range N, radialXi ω.1 (S n ω).toReal)) := by
    intro ω
    by_cases hω : ω ∈ E
    · rw [indicator_of_mem hω, Pi.one_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
        ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
      have : ∑ n ∈ Finset.range N, x n ≤ ∑ n ∈ Finset.range N, radialXi ω.1 (S n ω).toReal :=
        Finset.sum_le_sum fun n hn => (hω n (Finset.mem_range.1 hn)).le
      nlinarith
    · rw [indicator_of_notMem hω]; exact bot_le
  calc critLaw d ξ μG E = ∫⁻ ω, E.indicator 1 ω ∂(critLaw d ξ μG) := (lintegral_indicator_one hE).symm
    _ ≤ ∫⁻ ω, ENNReal.ofReal c * ENNReal.ofReal (Real.exp (β * ∑ n ∈ Finset.range N,
          radialXi ω.1 (S n ω).toReal)) ∂(critLaw d ξ μG) := lintegral_mono hpt
    _ = ENNReal.ofReal c * ∫⁻ ω, ENNReal.ofReal (Real.exp (β * ∑ n ∈ Finset.range N,
          radialXi ω.1 (S n ω).toReal)) ∂(critLaw d ξ μG) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal (K ^ N) := mul_le_mul' le_rfl (hK N S hS hfin hsep)
    _ = ENNReal.ofReal (K ^ N * c) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

/-! ### Square-exponential moments at the anchors (the paper's (4.4)) -/

theorem one_sub_exp_neg_one_pos : 0 < 1 - Real.exp (-1) := by
  have := Real.exp_lt_one_iff.2 (by norm_num : (-1 : ℝ) < 0); linarith

theorem geom_exp_neg_one_le (K : ℕ) : ∑ k ∈ Finset.range K, Real.exp (-1) ^ k ≤ (1 - Real.exp (-1))⁻¹ := by
  rw [Finset.range_eq_Ico]
  refine (geom_sum_Ico_le_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by norm_num))).trans (le_of_eq ?_)
  rw [pow_zero, one_div]

/-- `Σ_{n ≤ m < N} e^{−(s_m − s_n)} ≤ (1 − e^{−1})^{−1}` under the separation. -/
theorem sum_Ico_exp_neg_sub_le {s : ℕ → ℝ} {N : ℕ} (hsep : ∀ m, m + 1 < N → s m + 1 ≤ s (m + 1)) (n : ℕ) :
    ∑ m ∈ Finset.Ico n N, Real.exp (-(s m - s n)) ≤ (1 - Real.exp (-1))⁻¹ := by
  have h1 : ∀ m ∈ Finset.Ico n N, Real.exp (-(s m - s n)) ≤ Real.exp (-1) ^ (m - n) := by
    intro m hm
    obtain ⟨hnm, hmN⟩ := Finset.mem_Ico.1 hm
    have := le_of_sep hsep hnm hmN
    rw [← Real.exp_nat_mul, Nat.cast_sub hnm]
    exact Real.exp_le_exp.2 (by linarith)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  exact geom_exp_neg_one_le _

/-- `Σ_{n ≤ m} e^{−(s_m − s_n)} ≤ (1 − e^{−1})^{−1}` under the separation (real form of `sum_exp_neg_sub_le`). -/
theorem sum_range_exp_neg_sub_le_real {s : ℕ → ℝ} {N : ℕ} (hsep : ∀ m, m + 1 < N → s m + 1 ≤ s (m + 1)) {m : ℕ}
    (hm : m < N) : ∑ n ∈ Finset.range (m + 1), Real.exp (-(s m - s n)) ≤ (1 - Real.exp (-1))⁻¹ := by
  have h1 : ∀ n ∈ Finset.range (m + 1), Real.exp (-(s m - s n)) ≤ Real.exp (-1) ^ (m - n) := by
    intro n hn
    have hnm : n ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
    have := le_of_sep hsep hnm hm
    rw [← Real.exp_nat_mul, Nat.cast_sub hnm]
    exact Real.exp_le_exp.2 (by linarith)
  refine (Finset.sum_le_sum h1).trans ?_
  calc ∑ n ∈ Finset.range (m + 1), Real.exp (-1) ^ (m - n) = ∑ k ∈ Finset.range (m + 1), Real.exp (-1) ^ k := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun k hk => ?_
        congr 1
        have := Finset.mem_range.1 hk
        omega
    _ ≤ _ := geom_exp_neg_one_le _

/-- **Per-anchor form of the pathwise decomposition** (the inner step of `sum_xiE_le_decomp`):
`Ξ_{s_n}(w) ≤ Σ_{n ≤ m < N} e (1 − e^{−1})^{−1} (1 + e) e^{−(s_m − s_n)} Ξ_{s_m}(v_m)`. -/
theorem xiE_le_decomp_anchor {s : ℕ → ℝ} {N : ℕ} (hsep : ∀ m, m + 1 < N → s m + 1 ≤ s (m + 1))
    (w : C(ℝ, ℝ)) (v : ℕ → C(ℝ, ℝ))
    (hv : ∀ m < N, ∀ x, s m ≤ x → (m + 1 < N → x ≤ s (m + 1)) → v m x = w x) {n : ℕ} (hnN' : n < N) :
    xiE w (s n) ≤ ∑ m ∈ Finset.Ico n N,
      ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (Real.exp (-(s m - s n))) *
        (1 - ENNReal.ofReal (Real.exp (-1)))⁻¹ * (ENNReal.ofReal (1 + Real.exp 1) * xiE (v m) (s m)) := by
  set r := ENNReal.ofReal (Real.exp (-1))
  have hs : ∀ m, m + 1 < N → s m ≤ s (m + 1) := fun m h => by have := hsep m h; linarith
  set G : ℕ → ℕ → ℝ≥0∞ := fun m j =>
    ENNReal.ofReal (oscR (v m) (s m + j) (s m + j + 1) + oscR (v m) (s m + j + 1) (s m + j + 2))
  have hwin : ∀ l : ℕ, ENNReal.ofReal (Real.exp (-(l : ℝ)) * oscR w (s n + l) (s n + l + 1)) ≤
      ∑ m ∈ Finset.Ico n N, ∑' j : ℕ, if (j : ℝ) + (s m - s n) - 1 < l then
        ENNReal.ofReal (Real.exp (-(l : ℝ))) * G m j else 0 := by
    intro l
    set c := clampSeq s N (s n + l)
    have hc : Monotone c := monotone_clampSeq hs _
    have hcn : c n = s n + l := by
      simp only [c, clampSeq, hnN', ↓reduceIte]
      rw [max_eq_right (by have : (0 : ℝ) ≤ l := Nat.cast_nonneg l; linarith), min_eq_left (by linarith)]
    have hcN : c N = s n + l + 1 := by simp only [c, clampSeq, lt_irrefl, ↓reduceIte]
    have hchain := oscR_le_sum_chain w hc n (N - n)
    rw [Nat.add_sub_cancel' hnN'.le, hcn, hcN] at hchain
    calc ENNReal.ofReal (Real.exp (-(l : ℝ)) * oscR w (s n + l) (s n + l + 1))
        ≤ ENNReal.ofReal (Real.exp (-(l : ℝ)) * ∑ m ∈ Finset.Ico n N, oscR w (c m) (c (m + 1))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hchain (Real.exp_pos _).le)
      _ = ∑ m ∈ Finset.Ico n N, ENNReal.ofReal (Real.exp (-(l : ℝ)) * oscR w (c m) (c (m + 1))) := by
          rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun m _ =>
            mul_nonneg (Real.exp_pos _).le (oscR_nonneg _ _ _)]
      _ ≤ _ := Finset.sum_le_sum fun m hm => by
          have hm' := Finset.mem_Ico.1 hm
          exact ofReal_exp_mul_oscR_piece_le hsep w (v m) hm'.1 hm'.2 l (hv m hm'.2)
  calc xiE w (s n) = ∑' l : ℕ, ENNReal.ofReal (Real.exp (-(l : ℝ)) * oscR w (s n + l) (s n + l + 1)) := rfl
    _ ≤ ∑' l : ℕ, ∑ m ∈ Finset.Ico n N, ∑' j : ℕ, (if (j : ℝ) + (s m - s n) - 1 < l then
          ENNReal.ofReal (Real.exp (-(l : ℝ))) * G m j else 0) := ENNReal.tsum_le_tsum hwin
    _ = ∑ m ∈ Finset.Ico n N, ∑' l : ℕ, ∑' j : ℕ, (if (j : ℝ) + (s m - s n) - 1 < l then
          ENNReal.ofReal (Real.exp (-(l : ℝ))) * G m j else 0) :=
        Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    _ ≤ ∑ m ∈ Finset.Ico n N, ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (Real.exp (-(s m - s n))) *
          (1 - r)⁻¹ * (ENNReal.ofReal (1 + Real.exp 1) * xiE (v m) (s m)) := by
        refine Finset.sum_le_sum fun m _ => (tsum_tsum_ite_le _ _).trans ?_
        exact mul_le_mul' le_rfl (tsum_exp_mul_oscR_pair_le (v m) (s m))

/-- The constant of the per-anchor bound, `K_an = e (1 + e) (1 − e^{−1})^{−1}`. -/
def anchorC : ℝ := Real.exp 1 * (1 + Real.exp 1) * (1 - Real.exp (-1))⁻¹

theorem anchorC_pos : 0 < anchorC := by
  unfold anchorC; have := one_sub_exp_neg_one_pos; positivity

theorem inv_one_sub_ofReal_exp :
    (1 - ENNReal.ofReal (Real.exp (-1)))⁻¹ = ENNReal.ofReal (1 - Real.exp (-1))⁻¹ := by
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le,
    ENNReal.ofReal_inv_of_pos one_sub_exp_neg_one_pos]

/-- Real form of the per-anchor bound (all `Ξ_{s_m}(v_m)` finite). -/
theorem toReal_xiE_le_decomp_anchor {s : ℕ → ℝ} {N : ℕ} (hsep : ∀ m, m + 1 < N → s m + 1 ≤ s (m + 1))
    (w : C(ℝ, ℝ)) (v : ℕ → C(ℝ, ℝ))
    (hv : ∀ m < N, ∀ x, s m ≤ x → (m + 1 < N → x ≤ s (m + 1)) → v m x = w x)
    (hfin : ∀ m < N, xiE (v m) (s m) ≠ ⊤) {n : ℕ} (hnN : n < N) :
    (xiE w (s n)).toReal ≤
      ∑ m ∈ Finset.Ico n N, anchorC * Real.exp (-(s m - s n)) * (xiE (v m) (s m)).toReal := by
  have h := xiE_le_decomp_anchor hsep w v hv hnN
  have hterm : ∀ m ∈ Finset.Ico n N, ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (Real.exp (-(s m - s n))) *
      (1 - ENNReal.ofReal (Real.exp (-1)))⁻¹ * (ENNReal.ofReal (1 + Real.exp 1) * xiE (v m) (s m)) ≠ ⊤ :=
    fun m hm => ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top) inv_one_sub_exp_neg_one_lt_top.ne)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin m (Finset.mem_Ico.1 hm).2))
  refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hterm) h).trans (le_of_eq ?_)
  rw [ENNReal.toReal_sum hterm]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [ENNReal.toReal_mul]
  rw [ENNReal.toReal_ofReal (Real.exp_pos 1).le, ENNReal.toReal_ofReal (Real.exp_pos _).le, inv_one_sub_ofReal_exp,
    ENNReal.toReal_ofReal (inv_nonneg.2 one_sub_exp_neg_one_pos.le),
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 + Real.exp 1)]
  unfold anchorC
  ring

/-- `C_sq = K_an² (1 − e^{−1})^{−2}`. -/
def decompSqC : ℝ := anchorC ^ 2 * (1 - Real.exp (-1))⁻¹ ^ 2

theorem decompSqC_pos : 0 < decompSqC := by
  unfold decompSqC; have := anchorC_pos; have := one_sub_exp_neg_one_pos; positivity

/-- **Squared pathwise decomposition**: `Σ_{n<N} Ξ_{s_n}(w)² ≤ C_sq Σ_{m<N} Ξ_{s_m}(v_m)²` (per-anchor bound, weighted
Cauchy–Schwarz with the weights `e^{−(s_m − s_n)}`, and the separation twice). -/
theorem sum_sq_toReal_xiE_le {s : ℕ → ℝ} {N : ℕ} (hsep : ∀ m, m + 1 < N → s m + 1 ≤ s (m + 1))
    (w : C(ℝ, ℝ)) (v : ℕ → C(ℝ, ℝ))
    (hv : ∀ m < N, ∀ x, s m ≤ x → (m + 1 < N → x ≤ s (m + 1)) → v m x = w x)
    (hfin : ∀ m < N, xiE (v m) (s m) ≠ ⊤) :
    ∑ n ∈ Finset.range N, (xiE w (s n)).toReal ^ 2 ≤
      decompSqC * ∑ m ∈ Finset.range N, (xiE (v m) (s m)).toReal ^ 2 := by
  have hq0 : 0 ≤ (1 - Real.exp (-1))⁻¹ := inv_nonneg.2 one_sub_exp_neg_one_pos.le
  have hn : ∀ n ∈ Finset.range N, (xiE w (s n)).toReal ^ 2 ≤
      (1 - Real.exp (-1))⁻¹ * anchorC ^ 2 *
        ∑ m ∈ Finset.Ico n N, Real.exp (-(s m - s n)) * (xiE (v m) (s m)).toReal ^ 2 := by
    intro n hn
    have hnN := Finset.mem_range.1 hn
    have h1 := toReal_xiE_le_decomp_anchor hsep w v hv hfin hnN
    have h2 : (∑ m ∈ Finset.Ico n N, anchorC * Real.exp (-(s m - s n)) * (xiE (v m) (s m)).toReal) ^ 2 ≤
        (∑ m ∈ Finset.Ico n N, Real.exp (-(s m - s n))) *
          ∑ m ∈ Finset.Ico n N, anchorC ^ 2 * Real.exp (-(s m - s n)) * (xiE (v m) (s m)).toReal ^ 2 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun m _ => (Real.exp_pos _).le)
        (fun m _ => by positivity) (fun m _ => le_of_eq (by ring))
    have h3 := sum_Ico_exp_neg_sub_le hsep (N := N) n
    calc (xiE w (s n)).toReal ^ 2
        ≤ (∑ m ∈ Finset.Ico n N, anchorC * Real.exp (-(s m - s n)) * (xiE (v m) (s m)).toReal) ^ 2 :=
          pow_le_pow_left₀ ENNReal.toReal_nonneg h1 2
      _ ≤ _ := h2
      _ ≤ (1 - Real.exp (-1))⁻¹ *
            ∑ m ∈ Finset.Ico n N, anchorC ^ 2 * Real.exp (-(s m - s n)) * (xiE (v m) (s m)).toReal ^ 2 :=
          mul_le_mul_of_nonneg_right h3 (Finset.sum_nonneg fun m _ => by positivity)
      _ = (1 - Real.exp (-1))⁻¹ * anchorC ^ 2 *
            ∑ m ∈ Finset.Ico n N, Real.exp (-(s m - s n)) * (xiE (v m) (s m)).toReal ^ 2 := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ => by ring
  calc ∑ n ∈ Finset.range N, (xiE w (s n)).toReal ^ 2
      ≤ ∑ n ∈ Finset.range N, (1 - Real.exp (-1))⁻¹ * anchorC ^ 2 *
          ∑ m ∈ Finset.Ico n N, Real.exp (-(s m - s n)) * (xiE (v m) (s m)).toReal ^ 2 := Finset.sum_le_sum hn
    _ = (1 - Real.exp (-1))⁻¹ * anchorC ^ 2 * ∑ m ∈ Finset.range N,
          ∑ n ∈ Finset.range (m + 1), Real.exp (-(s m - s n)) * (xiE (v m) (s m)).toReal ^ 2 := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.range_eq_Ico, Finset.sum_Ico_Ico_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.range_eq_Ico]
    _ = (1 - Real.exp (-1))⁻¹ * anchorC ^ 2 * ∑ m ∈ Finset.range N,
          (xiE (v m) (s m)).toReal ^ 2 * ∑ n ∈ Finset.range (m + 1), Real.exp (-(s m - s n)) := by
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by ring
    _ ≤ (1 - Real.exp (-1))⁻¹ * anchorC ^ 2 * ∑ m ∈ Finset.range N,
          (xiE (v m) (s m)).toReal ^ 2 * (1 - Real.exp (-1))⁻¹ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (sum_range_exp_neg_sub_le_real hsep (Finset.mem_range.1 hm))
          (sq_nonneg _)
    _ = decompSqC * ∑ m ∈ Finset.range N, (xiE (v m) (s m)).toReal ^ 2 := by
        unfold decompSqC
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring

/-- **`E exp(θ Ξ_0(V)²) < ∞`** for `0 ≤ θ ≤ (1 − e^{−1})²/64`, `V ∼ driftBMLaw a 0` (`a ≥ 0`): Jensen over the
weights `(1 − e^{−1}) e^{−l}` (Cauchy–Schwarz), stationarity of the unit windows, and the square-exponential moments
of the unit-window oscillation (`lintegral_exp_sq_winOsc_lt_top`). -/
theorem lintegral_exp_sq_xiE_lt_top {a : ℝ} (ha : 0 ≤ a) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : θ ≤ (1 - Real.exp (-1)) ^ 2 / 64) :
    ∫⁻ V, ENNReal.ofReal (Real.exp (θ * (xiE (extF V) 0).toReal ^ 2)) ∂(driftBMLaw a 0) < ∞ := by
  set q : ℝ := 1 - Real.exp (-1)
  have hq : 0 < q := one_sub_exp_neg_one_pos
  set θ' : ℝ := θ / q ^ 2
  have hθ'0 : 0 ≤ θ' := by positivity
  have hθ' : θ' ≤ 1 / 64 := by
    rw [div_le_iff₀ (by positivity)]
    calc θ ≤ q ^ 2 / 64 := hθ
      _ = 1 / 64 * q ^ 2 := by ring
  set p : ℕ → ℝ := fun l => q * Real.exp (-(l : ℝ))
  have hp : ∀ l, 0 ≤ p l := fun l => mul_nonneg hq.le (Real.exp_pos _).le
  have hP : ∀ L, ∑ l ∈ Finset.range L, p l ≤ 1 := fun L => by
    have hgeo : ∑ l ∈ Finset.range L, Real.exp (-(l : ℝ)) = ∑ l ∈ Finset.range L, Real.exp (-1) ^ l :=
      Finset.sum_congr rfl fun l _ => by rw [← Real.exp_nat_mul]; ring_nf
    calc ∑ l ∈ Finset.range L, p l = q * ∑ l ∈ Finset.range L, Real.exp (-1) ^ l := by
          rw [← hgeo, Finset.mul_sum]
      _ ≤ q * q⁻¹ := mul_le_mul_of_nonneg_left (geom_exp_neg_one_le L) hq.le
      _ = 1 := mul_inv_cancel₀ hq.ne'
  have hpt : ∀ V : C(ℝ≥0, ℝ), ENNReal.ofReal (Real.exp (θ * (xiE (extF V) 0).toReal ^ 2)) ≤
      1 + ∑' l : ℕ, ENNReal.ofReal (p l) * ENNReal.ofReal (Real.exp (θ' * winOsc V l ^ 2)) := by
    intro V
    set R := 1 + ∑' l : ℕ, ENNReal.ofReal (p l) * ENNReal.ofReal (Real.exp (θ' * winOsc V l ^ 2))
    have hterm : ∀ l : ℕ, oscR (extF V) (0 + l) (0 + l + 1) = winOsc V l := fun l => by
      rw [winOsc, zero_add]
    rcases eq_or_ne (xiE (extF V) 0) ∞ with htop | hfin
    · rw [htop, ENNReal.toReal_top]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero,
        ENNReal.ofReal_one]
      exact le_add_of_nonneg_right bot_le
    have hsumm : Summable fun l : ℕ => Real.exp (-(l : ℝ)) * winOsc V l := by
      have h := ENNReal.summable_toReal (f := fun l : ℕ =>
        ENNReal.ofReal (Real.exp (-(l : ℝ)) * oscR (extF V) (0 + l) (0 + l + 1))) hfin
      refine h.congr fun l => ?_
      rw [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (oscR_nonneg _ _ _)), hterm]
    have hx : (xiE (extF V) 0).toReal = ∑' l : ℕ, Real.exp (-(l : ℝ)) * winOsc V l := by
      rw [← radialXi_eq_toReal, radialXi]
      exact tsum_congr fun l => by rw [hterm]
    rw [hx]
    have hlim : Tendsto (fun L => ENNReal.ofReal (Real.exp (θ * (∑ l ∈ Finset.range L,
        Real.exp (-(l : ℝ)) * winOsc V l) ^ 2))) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (θ * (∑' l : ℕ, Real.exp (-(l : ℝ)) * winOsc V l) ^ 2)))) := by
      refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
      exact (Real.continuous_exp.tendsto _).comp ((hsumm.hasSum.tendsto_sum_nat.pow 2).const_mul θ)
    refine le_of_tendsto' hlim fun L => ?_
    have hcs : θ * (∑ l ∈ Finset.range L, Real.exp (-(l : ℝ)) * winOsc V l) ^ 2 ≤
        ∑ l ∈ Finset.range L, p l * (θ' * winOsc V l ^ 2) := by
      have e1 : ∑ l ∈ Finset.range L, Real.exp (-(l : ℝ)) * winOsc V l =
          q⁻¹ * ∑ l ∈ Finset.range L, p l * winOsc V l := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [p]
        field_simp
      have h2 : (∑ l ∈ Finset.range L, p l * winOsc V l) ^ 2 ≤
          (∑ l ∈ Finset.range L, p l) * ∑ l ∈ Finset.range L, p l * winOsc V l ^ 2 :=
        Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun l _ => hp l)
          (fun l _ => mul_nonneg (hp l) (sq_nonneg _)) (fun l _ => le_of_eq (by ring))
      have h3 : (∑ l ∈ Finset.range L, p l) * ∑ l ∈ Finset.range L, p l * winOsc V l ^ 2 ≤
          ∑ l ∈ Finset.range L, p l * winOsc V l ^ 2 :=
        mul_le_of_le_one_left (Finset.sum_nonneg fun l _ => mul_nonneg (hp l) (sq_nonneg _)) (hP L)
      rw [e1, mul_pow]
      calc θ * (q⁻¹ ^ 2 * (∑ l ∈ Finset.range L, p l * winOsc V l) ^ 2)
          = θ' * (∑ l ∈ Finset.range L, p l * winOsc V l) ^ 2 := by
            simp only [θ']; field_simp
        _ ≤ θ' * ∑ l ∈ Finset.range L, p l * winOsc V l ^ 2 :=
            mul_le_mul_of_nonneg_left (h2.trans h3) hθ'0
        _ = ∑ l ∈ Finset.range L, p l * (θ' * winOsc V l ^ 2) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun l _ => by ring
    calc ENNReal.ofReal (Real.exp (θ * (∑ l ∈ Finset.range L, Real.exp (-(l : ℝ)) * winOsc V l) ^ 2))
        ≤ ENNReal.ofReal (Real.exp (∑ l ∈ Finset.range L, p l * (θ' * winOsc V l ^ 2))) :=
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hcs)
      _ ≤ ENNReal.ofReal (1 + ∑ l ∈ Finset.range L, p l * Real.exp (θ' * winOsc V l ^ 2)) :=
          ENNReal.ofReal_le_ofReal (exp_sum_le_one_add L hp (hP L))
      _ = 1 + ∑ l ∈ Finset.range L, ENNReal.ofReal (p l) * ENNReal.ofReal (Real.exp (θ' * winOsc V l ^ 2)) := by
          rw [ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun l _ =>
              mul_nonneg (hp l) (Real.exp_pos _).le), ENNReal.ofReal_one,
            ENNReal.ofReal_sum_of_nonneg fun l _ => mul_nonneg (hp l) (Real.exp_pos _).le]
          congr 1
          exact Finset.sum_congr rfl fun l _ => ENNReal.ofReal_mul (hp l)
      _ ≤ R := add_le_add le_rfl (ENNReal.sum_le_tsum _)
  refine (lintegral_mono hpt).trans_lt ?_
  have hm0 : ∀ x : ℝ, Measurable fun V : C(ℝ≥0, ℝ) => ENNReal.ofReal (Real.exp (θ' * winOsc V x ^ 2)) := fun x =>
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul ((measurable_winOsc x).pow_const 2)))
  have hm : ∀ l : ℕ, Measurable fun V : C(ℝ≥0, ℝ) => ENNReal.ofReal (p l) *
      ENNReal.ofReal (Real.exp (θ' * winOsc V l ^ 2)) := fun l => measurable_const.mul (hm0 l)
  have hstat : ∀ l : ℕ, ∫⁻ V, ENNReal.ofReal (Real.exp (θ' * winOsc V l ^ 2)) ∂(driftBMLaw a 0) =
      ∫⁻ V, ENNReal.ofReal (Real.exp (θ' * winOsc V 0 ^ 2)) ∂(driftBMLaw a 0) := fun l => by
    have h := lintegral_comp_realShift_driftBMLaw a (l : ℝ≥0)
      (F := fun V => ENNReal.ofReal (Real.exp (θ' * winOsc V 0 ^ 2))) (hm0 0)
    rw [← h]
    refine lintegral_congr fun V => ?_
    rw [winOsc_realShift _ V le_rfl, add_zero, NNReal.coe_natCast]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
    lintegral_tsum fun l => (hm l).aemeasurable]
  have hterm : ∀ l : ℕ, ∫⁻ V, ENNReal.ofReal (p l) * ENNReal.ofReal (Real.exp (θ' * winOsc V l ^ 2))
      ∂(driftBMLaw a 0) =
      ENNReal.ofReal (p l) * ∫⁻ V, ENNReal.ofReal (Real.exp (θ' * winOsc V 0 ^ 2)) ∂(driftBMLaw a 0) := fun l => by
    rw [lintegral_const_mul _ (hm0 l), hstat l]
  rw [tsum_congr hterm, ENNReal.tsum_mul_right]
  refine ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top ?_
    (lintegral_exp_sq_winOsc_lt_top ha hθ'0 hθ')⟩
  calc ∑' l : ℕ, ENNReal.ofReal (p l) ≤ ∑' l : ℕ, ENNReal.ofReal (Real.exp (-1)) ^ l := by
        refine ENNReal.tsum_le_tsum fun l => ?_
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
        refine ENNReal.ofReal_le_ofReal ?_
        have : q ≤ 1 := by simp only [q]; linarith [Real.exp_pos (-1)]
        calc p l = q * Real.exp (-(l : ℝ)) := rfl
          _ ≤ 1 * Real.exp (-(l : ℝ)) := mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
          _ = Real.exp (l * -1) := by ring_nf
    _ = (1 - ENNReal.ofReal (Real.exp (-1)))⁻¹ := ENNReal.tsum_geometric _
    _ < ∞ := inv_one_sub_exp_neg_one_lt_top

/-- **Square-exponential moments at separated anchors under `P_*`** (the Ξ-form of the paper's (4.4)): there are
`c > 0` and `K ≥ 0` such that for every `N` and all finite stopping times `S_0, …, S_{N−1}` of the forward filtration
with `S_{n+1} − S_n ≥ 1`: `E_* exp(c Σ_{n<N} Ξ_{S_n}²) ≤ K^N`. -/
theorem anchors_sq_exp_moment_crit (hξ : 0 < ξ) [IsProbabilityMeasure μG] :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ (N : ℕ) (S : ℕ → envSpace d → ℝ≥0∞),
      (∀ n, IsStoppingTime (fwdFilt d) (S n)) →
      (∀ n, ∀ᵐ ω ∂(critLaw d ξ μG), S n ω ≠ ⊤) → (∀ n, n + 1 < N → ∀ ω, S n ω + 1 ≤ S (n + 1) ω) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (c * ∑ n ∈ Finset.range N, radialXi ω.1 (S n ω).toReal ^ 2))
          ∂(critLaw d ξ μG) ≤ ENNReal.ofReal (K ^ N) := by
  set θ₀ : ℝ := (1 - Real.exp (-1)) ^ 2 / 64
  have hθ₀ : 0 < θ₀ := by have := one_sub_exp_neg_one_pos; positivity
  have hD := decompSqC_pos
  obtain ⟨K₀, hK₀def⟩ : ∃ K₀ : ℝ≥0∞,
      K₀ = ∫⁻ V, ENNReal.ofReal (Real.exp (θ₀ * (xiE (extF V) 0).toReal ^ 2)) ∂(driftBMLaw 0 0) := ⟨_, rfl⟩
  have hK₀ : K₀ < ∞ := by rw [hK₀def]; exact lintegral_exp_sq_xiE_lt_top le_rfl hθ₀.le le_rfl
  refine ⟨θ₀ / decompSqC, div_pos hθ₀ hD, K₀.toReal, ENNReal.toReal_nonneg, fun N S hS hfin hsep => ?_⟩
  have := isProbabilityMeasure_critLaw hξ μG
  obtain ⟨v, hv⟩ : ∃ v : ℕ → envSpace d → C(ℝ, ℝ), ∀ m ω, v m ω =
      if m + 1 < N then extF (stopAt (S (m + 1) ω).toNNReal (fwdPath ω.1)) else extF (fwdPath ω.1) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℕ → envSpace d → ℝ≥0∞, ∀ m ω, Y m ω =
      ENNReal.ofReal (Real.exp (θ₀ * (xiE (v m ω) (S m ω).toReal).toReal ^ 2)) := ⟨_, fun _ _ => rfl⟩
  have hs0 : ∀ m ω, 0 ≤ (S m ω).toReal := fun m ω => ENNReal.toReal_nonneg
  have hsep' : ∀ ω, (∀ n, S n ω ≠ ⊤) → ∀ m, m + 1 < N → (S m ω).toReal + 1 ≤ (S (m + 1) ω).toReal :=
    fun ω hω m h => by
      have h1 := ENNReal.toReal_mono (hω (m + 1)) (hsep m h ω)
      rwa [ENNReal.toReal_add (hω m) ENNReal.one_ne_top, ENNReal.toReal_one] at h1
  have hvle : ∀ ω, ∀ m, xiE (v m ω) (S m ω).toReal ≤ xiE (extF (fwdPath ω.1)) (S m ω).toReal := fun ω m => by
    rw [hv]
    split_ifs
    · exact xiE_extF_stopAt_le _ _ (hs0 m ω)
    · exact le_rfl
  have hfinXi : ∀ ω ∈ goodSet d 0, ∀ t, 0 ≤ t → xiE (extF (fwdPath ω.1)) t < ∞ := fun ω hω t ht => by
    rw [xiE_extF_fwdPath _ ht]; exact xiE_lt_top_of_mem_goodSet_zero hω t
  -- Step 1: the pathwise bound
  have hpt : ∀ᵐ ω ∂(critLaw d ξ μG),
      ENNReal.ofReal (Real.exp (θ₀ / decompSqC * ∑ n ∈ Finset.range N, radialXi ω.1 (S n ω).toReal ^ 2)) ≤
        ∏ m ∈ Finset.range N, Y m ω := by
    filter_upwards [ae_goodSet_zero_critLaw (μG := μG) hξ, ae_all_iff.2 hfin] with ω hω hfinω
    have hfin1 : ∀ n, xiE (extF (fwdPath ω.1)) (S n ω).toReal ≠ ⊤ := fun n => (hfinXi ω hω _ (hs0 n ω)).ne
    have hfin2 : ∀ m, xiE (v m ω) (S m ω).toReal ≠ ⊤ := fun m =>
      ne_top_of_le_ne_top (hfin1 m) (hvle ω m)
    have hdec := sum_sq_toReal_xiE_le (s := fun n => (S n ω).toReal) (hsep' ω hfinω) (extF (fwdPath ω.1))
      (fun m => v m ω) (fun m _ x hx1 hx2 => by
        rw [hv]
        split_ifs with h
        · have hx0 : 0 ≤ x := (hs0 m ω).trans hx1
          rw [extF_apply, extF_apply, stopAt_apply, min_eq_left]
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hx0, ENNReal.coe_toNNReal_eq_toReal]
          exact hx2 h
        · rfl) (fun m _ => hfin2 m)
    have hsum : θ₀ / decompSqC * ∑ n ∈ Finset.range N, radialXi ω.1 (S n ω).toReal ^ 2 ≤
        θ₀ * ∑ m ∈ Finset.range N, (xiE (v m ω) (S m ω).toReal).toReal ^ 2 := by
      have e1 : ∑ n ∈ Finset.range N, radialXi ω.1 (S n ω).toReal ^ 2 =
          ∑ n ∈ Finset.range N, (xiE (extF (fwdPath ω.1)) (S n ω).toReal).toReal ^ 2 :=
        Finset.sum_congr rfl fun n _ => by rw [radialXi_eq_toReal, xiE_extF_fwdPath _ (hs0 n ω)]
      rw [e1]
      calc θ₀ / decompSqC * ∑ n ∈ Finset.range N, (xiE (extF (fwdPath ω.1)) (S n ω).toReal).toReal ^ 2
          ≤ θ₀ / decompSqC * (decompSqC * ∑ m ∈ Finset.range N, (xiE (v m ω) (S m ω).toReal).toReal ^ 2) :=
            mul_le_mul_of_nonneg_left hdec (div_pos hθ₀ hD).le
        _ = θ₀ * ∑ m ∈ Finset.range N, (xiE (v m ω) (S m ω).toReal).toReal ^ 2 := by
            field_simp
    calc ENNReal.ofReal (Real.exp (θ₀ / decompSqC * ∑ n ∈ Finset.range N, radialXi ω.1 (S n ω).toReal ^ 2))
        ≤ ENNReal.ofReal (Real.exp (θ₀ * ∑ m ∈ Finset.range N, (xiE (v m ω) (S m ω).toReal).toReal ^ 2)) :=
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hsum)
      _ = ∏ m ∈ Finset.range N, Y m ω := by
          rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun m _ => (Real.exp_pos _).le]
          exact Finset.prod_congr rfl fun m _ => (hYdef m ω).symm
  -- Step 2: the iteration
  have hmono : ∀ m m', m ≤ m' → m' < N → S m ≤ S m' := fun m m' hmm' hm' ω => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmm'
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have h1 := ih (by omega) (by omega)
      have h2 := hsep (m + k) (by omega) ω
      exact h1.trans ((le_self_add).trans h2)
  have hg : Measurable fun x : ℝ≥0∞ => ENNReal.ofReal (Real.exp (θ₀ * x.toReal ^ 2)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (ENNReal.measurable_toReal.pow_const 2)))
  have hY : ∀ m, m + 1 < N → Measurable[(hS (m + 1)).measurableSpace] (Y m) := fun m hm => by
    have h1 : Measurable[(hS (m + 1)).measurableSpace] (S m) :=
      (hS m).measurable.mono ((hS m).measurableSpace_mono (hS (m + 1)) (hmono m (m + 1) (by omega) hm)) le_rfl
    have h2 := measurable_stopAt_stopping (hS (m + 1))
    have e : Y m = fun ω => ENNReal.ofReal (Real.exp (θ₀ *
        (xiE (extF (stopAt (S (m + 1) ω).toNNReal (fwdPath ω.1))) (S m ω).toReal).toReal ^ 2)) := by
      funext ω; rw [hYdef, hv]; simp only [hm, ↓reduceIte]
    rw [e]
    have h3 : Measurable[(hS (m + 1)).measurableSpace] fun ω : envSpace d =>
        ((S m ω, stopAt (S (m + 1) ω).toNNReal (fwdPath ω.1)) : ℝ≥0∞ × C(ℝ≥0, ℝ)) := h1.prodMk h2
    have h4 := Measurable.comp (g := fun q : ℝ≥0∞ × C(ℝ≥0, ℝ) => xiE (extF q.2) q.1.toReal)
      (f := fun ω : envSpace d => ((S m ω, stopAt (S (m + 1) ω).toNNReal (fwdPath ω.1)) : ℝ≥0∞ × C(ℝ≥0, ℝ)))
      measurable_xiE_extF_uncurry h3
    exact Measurable.comp (g := fun x : ℝ≥0∞ => ENNReal.ofReal (Real.exp (θ₀ * x.toReal ^ 2))) hg h4
  have hK : ∀ m < N, ∀ X : envSpace d → ℝ≥0∞, Measurable[(hS m).measurableSpace] X →
      ∫⁻ ω, X ω * Y m ω ∂(critLaw d ξ μG) ≤ ENNReal.ofReal K₀.toReal * ∫⁻ ω, X ω ∂(critLaw d ξ μG) := by
    intro m _ X hX
    have hF : Measurable fun V' : C(ℝ≥0, ℝ) => ENNReal.ofReal (Real.exp (θ₀ * (xiE (extF V') 0).toReal ^ 2)) :=
      hg.comp (measurable_xiE_uncurry.comp (f := fun V' : C(ℝ≥0, ℝ) => ((extF V', (0 : ℝ)) : C(ℝ, ℝ) × ℝ))
        (measurable_extF.prodMk measurable_const))
    have hSM := lintegral_mul_realShift_fwdFilt_crit (μG := μG) hξ (hS m) (hfin m) hX hF
    have hle : ∀ᵐ ω ∂(critLaw d ξ μG), X ω * Y m ω ≤ X ω * ENNReal.ofReal (Real.exp (θ₀ *
        (xiE (extF (realShift (S m ω).toNNReal (fwdPath ω.1))) 0).toReal ^ 2)) := by
      filter_upwards [ae_goodSet_zero_critLaw (μG := μG) hξ] with ω hω
      rw [hYdef]
      refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg ?_ 2) hθ₀.le)))
      rw [xiE_extF_realShift, ENNReal.coe_toNNReal_eq_toReal]
      exact ENNReal.toReal_mono (hfinXi ω hω _ (hs0 m ω)).ne (hvle ω m)
    refine (lintegral_mono_ae hle).trans (le_of_eq ?_)
    rw [hSM, ← hK₀def, ENNReal.ofReal_toReal hK₀.ne, mul_comm]
  have hiter := lintegral_prod_le_pow_of_chain (P := critLaw d ξ μG) N (fun m => (hS m).measurableSpace)
    (fun m m' hmm' hm' => (hS m).measurableSpace_mono (hS m') (hmono m m' hmm' hm')) Y hY hK
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (θ₀ / decompSqC * ∑ n ∈ Finset.range N, radialXi ω.1 (S n ω).toReal ^ 2))
        ∂(critLaw d ξ μG) ≤ ∫⁻ ω, ∏ m ∈ Finset.range N, Y m ω ∂(critLaw d ξ μG) := lintegral_mono_ae hpt
    _ ≤ ENNReal.ofReal K₀.toReal ^ N := hiter
    _ = ENNReal.ofReal (K₀.toReal ^ N) := (ENNReal.ofReal_pow ENNReal.toReal_nonneg N).symm

/-- **Transfer to functionals dominated by `Ξ`**: if `|F(ω, t)| ≤ κ Ξ_t(ω)` for all `t ≥ 0`, `P_*`-a.s., then
`E_* exp(c Σ_{n<N} F(ω, S_n)²) ≤ C^N` for separated finite forward stopping times. -/
theorem sq_exp_moment_of_le_radialXi (hξ : 0 < ξ) [IsProbabilityMeasure μG] (F : envSpace d → ℝ → ℝ) {κ : ℝ}
    (hF : ∀ᵐ ω ∂(critLaw d ξ μG), ∀ t, 0 ≤ t → |F ω t| ≤ κ * radialXi ω.1 t) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (S : ℕ → envSpace d → ℝ≥0∞),
      (∀ n, IsStoppingTime (fwdFilt d) (S n)) →
      (∀ n, ∀ᵐ ω ∂(critLaw d ξ μG), S n ω ≠ ⊤) → (∀ n, n + 1 < N → ∀ ω, S n ω + 1 ≤ S (n + 1) ω) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (c * ∑ n ∈ Finset.range N, F ω (S n ω).toReal ^ 2))
          ∂(critLaw d ξ μG) ≤ ENNReal.ofReal (C ^ N) := by
  obtain ⟨c₀, hc₀, K, hK0, hK⟩ := anchors_sq_exp_moment_crit (μG := μG) hξ
  have hκ1 : 0 < κ ^ 2 + 1 := by positivity
  refine ⟨c₀ / (κ ^ 2 + 1), div_pos hc₀ hκ1, K, hK0, fun N S hS hfin hsep => ?_⟩
  refine (lintegral_mono_ae ?_).trans (hK N S hS hfin hsep)
  filter_upwards [hF] with ω hω
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  have hXi := radialXi_nonneg ω.1 (S n ω).toReal
  have h1 : F ω (S n ω).toReal ^ 2 ≤ κ ^ 2 * radialXi ω.1 (S n ω).toReal ^ 2 := by
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hω _ ENNReal.toReal_nonneg) 2
  have h2 : c₀ / (κ ^ 2 + 1) * κ ^ 2 ≤ c₀ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hκ1]; nlinarith
  calc c₀ / (κ ^ 2 + 1) * F ω (S n ω).toReal ^ 2
      ≤ c₀ / (κ ^ 2 + 1) * (κ ^ 2 * radialXi ω.1 (S n ω).toReal ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (div_pos hc₀ hκ1).le
    _ = (c₀ / (κ ^ 2 + 1) * κ ^ 2) * radialXi ω.1 (S n ω).toReal ^ 2 := by ring
    _ ≤ c₀ * radialXi ω.1 (S n ω).toReal ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)

/-! ### The smooth radial component (4.3) on an annulus -/

open HigherDimLFPP (Rd)

/-- The annulus `A_ρ = {2 ≤ ‖x‖ ≤ ρ}`, outside the support of the kernel (`k(e^{−r}x) = 0` for `r ≤ 0`,
`Marks.kk_exp_neg_smul_eq_zero`). -/
def radialAnnulus (d : ℕ) (ρ : ℝ) : Set (Rd d) := {x | 2 ≤ ‖x‖ ∧ ‖x‖ ≤ ρ}

/-- **The smooth radial component (4.3)** of the normalized field at physical time `t`:
`R_t(x) = P(w(t + ·) − w(t))(x)`; for `‖x‖ ≥ 2` this is `∫_0^∞ ∂_r[k(e^{−r}x)] (w(t+r) − w(t)) dr`
(`Marks.radial_eq_integral`), the integrated-by-parts form of `∫_0^∞ [1 − k(e^{−v}x)] dW_{t+v}`, and
`R_t(x) = P(w)(e^t x) − w(t)` (`Marks.radial_eq_shift`). -/
def radialComp (w : C(ℝ, ℝ)) (t : ℝ) (x : Rd d) : ℝ := Field.projP (fun r => w (t + r) - w t) x

/-- `‖R_t‖_{A_ρ} = sup_{x ∈ A_ρ} |R_t(x)|`. -/
def radialNorm (d : ℕ) (ρ : ℝ) (w : C(ℝ, ℝ)) (t : ℝ) : ℝ := sSup ((fun x : Rd d => |radialComp w t x|) '' radialAnnulus d ρ)

/-- `sup_{0 ≤ v ≤ 1} ‖R_{t+v}‖_{A_ρ}`. -/
def radialCellSup (d : ℕ) (ρ : ℝ) (w : C(ℝ, ℝ)) (t : ℝ) : ℝ :=
  sSup ((fun p : ℝ × Rd d => |radialComp w (t + p.1) p.2|) '' (Icc 0 1 ×ˢ radialAnnulus d ρ))

/-- `C_ρ = C_k ρ² (1 − e^{−1})^{−1}` (B6.1(b) on `A_ρ`). -/
def radConst (d : ℕ) (ρ : ℝ) : ℝ := Marks.kdotC d * ρ ^ 2 * (1 - Real.exp (-1))⁻¹

theorem radConst_nonneg (ρ : ℝ) : 0 ≤ radConst d ρ := by
  unfold radConst; have := Marks.kdotC_nonneg (d := d); have := one_sub_exp_neg_one_pos; positivity

theorem xiE_ne_top_of_linGrowth {w : C(ℝ, ℝ)} (hw : Field.LinGrowth w) (t : ℝ) : xiE w t ≠ ⊤ := by
  rw [← Marks.markXi_eq_xiE]; exact (Marks.markXi_lt_top hw t).ne

/-- **B6.1(b) on the annulus**: `|R_t(x)| ≤ C_ρ Ξ_t` for `x ∈ A_ρ`. -/
theorem abs_radialComp_le {w : C(ℝ, ℝ)} (hw : Field.LinGrowth w) (t : ℝ) {ρ : ℝ} {x : Rd d}
    (hx : x ∈ radialAnnulus d ρ) : |radialComp w t x| ≤ radConst d ρ * radialXi w t := by
  have h := Marks.ofReal_abs_radial_le_markXi hw t hx.1
  have hfin := xiE_ne_top_of_linGrowth hw t
  rw [Marks.markXi_eq_xiE, ← ENNReal.ofReal_toReal hfin, ← radialXi_eq_toReal,
    ← ENNReal.ofReal_mul (by have := Marks.kdotC_nonneg (d := d); have := one_sub_exp_neg_one_pos; positivity)] at h
  have hXi := radialXi_nonneg w t
  have hq := inv_nonneg.2 one_sub_exp_neg_one_pos.le
  have hx2 : ‖x‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx.2 2
  have h' := (ENNReal.ofReal_le_ofReal_iff (by
    have := Marks.kdotC_nonneg (d := d); positivity)).1 h
  refine h'.trans ?_
  unfold radConst
  have hk := Marks.kdotC_nonneg (d := d)
  gcongr

theorem radialNorm_nonneg (ρ : ℝ) (w : C(ℝ, ℝ)) (t : ℝ) : 0 ≤ radialNorm d ρ w t :=
  Real.sSup_nonneg fun _ ⟨_, _, hy⟩ => hy ▸ abs_nonneg _

theorem radialCellSup_nonneg (ρ : ℝ) (w : C(ℝ, ℝ)) (t : ℝ) : 0 ≤ radialCellSup d ρ w t :=
  Real.sSup_nonneg fun _ ⟨_, _, hy⟩ => hy ▸ abs_nonneg _

theorem bddAbove_radialNorm {w : C(ℝ, ℝ)} (hw : Field.LinGrowth w) (ρ t : ℝ) :
    BddAbove ((fun x : Rd d => |radialComp w t x|) '' radialAnnulus d ρ) :=
  ⟨radConst d ρ * radialXi w t, fun _ ⟨_, hx, hy⟩ => hy ▸ abs_radialComp_le hw t hx⟩

theorem radialNorm_le {w : C(ℝ, ℝ)} (hw : Field.LinGrowth w) (ρ t : ℝ) :
    radialNorm d ρ w t ≤ radConst d ρ * radialXi w t :=
  Real.sSup_le (fun _ ⟨_, hx, hy⟩ => hy ▸ abs_radialComp_le hw t hx)
    (mul_nonneg (radConst_nonneg ρ) (radialXi_nonneg w t))

theorem radialXi_le_of_mem_Icc {w : C(ℝ, ℝ)} (hw : Field.LinGrowth w) {t s : ℝ} (hs : s ∈ Icc t (t + 1)) :
    radialXi w s ≤ (1 + Real.exp 1) * radialXi w t := by
  have h := Marks.xiE_le_of_mem_Icc w hs
  rw [radialXi_eq_toReal, radialXi_eq_toReal]
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (xiE_ne_top_of_linGrowth hw t)) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h'

theorem abs_radialComp_cell_le {w : C(ℝ, ℝ)} (hw : Field.LinGrowth w) (t : ℝ) {ρ : ℝ} {p : ℝ × Rd d}
    (hp : p ∈ Icc 0 1 ×ˢ radialAnnulus d ρ) :
    |radialComp w (t + p.1) p.2| ≤ radConst d ρ * (1 + Real.exp 1) * radialXi w t := by
  refine (abs_radialComp_le hw (t + p.1) hp.2).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (radialXi_le_of_mem_Icc hw ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)
    (radConst_nonneg ρ)

theorem bddAbove_radialCellSup {w : C(ℝ, ℝ)} (hw : Field.LinGrowth w) (ρ t : ℝ) :
    BddAbove ((fun p : ℝ × Rd d => |radialComp w (t + p.1) p.2|) '' (Icc 0 1 ×ˢ radialAnnulus d ρ)) :=
  ⟨radConst d ρ * (1 + Real.exp 1) * radialXi w t, fun _ ⟨_, hp, hy⟩ => hy ▸ abs_radialComp_cell_le hw t hp⟩

theorem radialCellSup_le {w : C(ℝ, ℝ)} (hw : Field.LinGrowth w) (ρ t : ℝ) :
    radialCellSup d ρ w t ≤ radConst d ρ * (1 + Real.exp 1) * radialXi w t :=
  Real.sSup_le (fun _ ⟨_, hp, hy⟩ => hy ▸ abs_radialComp_cell_le hw t hp)
    (mul_nonneg (mul_nonneg (radConst_nonneg ρ) (by positivity)) (radialXi_nonneg w t))

theorem oscR_le_radialXi {w : C(ℝ, ℝ)} (hw : Field.LinGrowth w) (t : ℝ) : oscR w t (t + 1) ≤ radialXi w t := by
  have h := Marks.ofReal_oscR_le_xiE w t
  rw [radialXi_eq_toReal]
  have h' := ENNReal.toReal_mono (xiE_ne_top_of_linGrowth hw t) h
  rwa [ENNReal.toReal_ofReal (oscR_nonneg _ _ _)] at h'

/-- **B6.1(c)**: `R_{t+v}(x) = R_t(e^v x) − (w(t+v) − w(t))` (`x ≠ 0`). -/
theorem radialComp_add {w : C(ℝ, ℝ)} (hw : Field.LinGrowth w) (t v : ℝ) {x : Rd d} (hx : x ≠ 0) :
    radialComp w (t + v) x = radialComp w t (Real.exp v • x) - (w (t + v) - w t) :=
  Marks.radial_shift_add hw t v hx

/-- **The time supremum on a unit cell** (CD l. 567–569): `sup_{0≤v≤1} ‖R_{t+v}‖_{A_ρ} ≤ ‖R_t‖_{A_{eρ}} +
osc_{[t,t+1]} w`, with `A_{eρ} ⊇ ⋃_{0≤v≤1} e^v A_ρ`. -/
theorem radialCellSup_le_radialNorm_add_oscR {w : C(ℝ, ℝ)} (hw : Field.LinGrowth w) (ρ t : ℝ) :
    radialCellSup d ρ w t ≤ radialNorm d (Real.exp 1 * ρ) w t + oscR w t (t + 1) := by
  refine Real.sSup_le (fun y ⟨p, hp, hy⟩ => ?_) (add_nonneg (radialNorm_nonneg _ _ _) (oscR_nonneg _ _ _))
  rw [← hy]
  show |radialComp w (t + p.1) p.2| ≤ _
  obtain ⟨⟨hv0, hv1⟩, hx2, hxρ⟩ := hp
  have hx0 : p.2 ≠ 0 := by
    intro h; rw [h, norm_zero] at hx2; norm_num at hx2
  have hmem : Real.exp p.1 • p.2 ∈ radialAnnulus d (Real.exp 1 * ρ) := by
    have hn : ‖Real.exp p.1 • p.2‖ = Real.exp p.1 * ‖p.2‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have he1 : 1 ≤ Real.exp p.1 := Real.one_le_exp hv0
    have he2 : Real.exp p.1 ≤ Real.exp 1 := Real.exp_le_exp.2 hv1
    refine ⟨?_, ?_⟩ <;> rw [hn]
    · nlinarith [norm_nonneg p.2]
    · have := norm_nonneg p.2
      calc Real.exp p.1 * ‖p.2‖ ≤ Real.exp 1 * ‖p.2‖ := mul_le_mul_of_nonneg_right he2 this
        _ ≤ Real.exp 1 * ρ := mul_le_mul_of_nonneg_left hxρ (Real.exp_pos _).le
  rw [radialComp_add hw t p.1 hx0]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · exact le_csSup (bddAbove_radialNorm hw _ t) ⟨_, hmem, rfl⟩
  · exact abs_sub_le_oscR w ⟨by linarith, by linarith⟩ ⟨le_rfl, by linarith⟩

theorem ae_linGrowth_critLaw (hξ : 0 < ξ) [IsProbabilityMeasure μG] :
    ∀ᵐ ω ∂(critLaw d ξ μG), Field.LinGrowth ω.1 :=
  (ae_goodSet_zero_critLaw hξ).mono fun _ hω => Field.linGrowth_fst_of_mem_goodSet hω

/-! ### The graph nodes of Lemma 4.2 (contracts `@crit-1`) -/

/-- **Node `cd.lem.4.2#square-exponential-moments`** (contract `cd.lem.4.2#square-exponential-moments@crit-1`;
CD l. 544–567). Under `P_*` (CRIT, `a = 0`), for every annulus `A_ρ = {2 ≤ ‖x‖ ≤ ρ}` outside the kernel support the
radial component `R_t` of (4.3) is a.s. bounded on `A_ρ` for every `t`, and there are `c > 0`, `C_1` such that for every
`N` and all finite stopping times `S_0 < … < S_{N−1}` of the forward radial filtration with spacing `≥ 1`:
`E_* exp(c Σ_{i<N} ‖R_{S_i}‖_{A_ρ}²) ≤ C_1^N`. Route (CD-R R8 / B6.1(b) + B7): `‖R_t‖_{A_ρ} ≤ C_ρ Ξ_t` pathwise and
`anchors_sq_exp_moment_crit`; the Fourier–Sobolev expansion and the exponential martingale inequality are not needed. -/
theorem lem42_sqExpMoments_crit (hξ : 0 < ξ) [IsProbabilityMeasure μG] (ρ : ℝ) :
    (∀ᵐ ω ∂(critLaw d ξ μG), ∀ t : ℝ, BddAbove ((fun x : Rd d => |radialComp ω.1 t x|) '' radialAnnulus d ρ)) ∧
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (S : ℕ → envSpace d → ℝ≥0∞),
      (∀ n, IsStoppingTime (fwdFilt d) (S n)) →
      (∀ n, ∀ᵐ ω ∂(critLaw d ξ μG), S n ω ≠ ⊤) → (∀ n, n + 1 < N → ∀ ω, S n ω + 1 ≤ S (n + 1) ω) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (c * ∑ n ∈ Finset.range N, radialNorm d ρ ω.1 (S n ω).toReal ^ 2))
          ∂(critLaw d ξ μG) ≤ ENNReal.ofReal (C ^ N) := by
  refine ⟨(ae_linGrowth_critLaw hξ).mono fun ω hω t => bddAbove_radialNorm hω ρ t, ?_⟩
  refine sq_exp_moment_of_le_radialXi hξ (fun ω t => radialNorm d ρ ω.1 t) (κ := radConst d ρ) ?_
  filter_upwards [ae_linGrowth_critLaw (μG := μG) hξ] with ω hω t _
  rw [abs_of_nonneg (radialNorm_nonneg _ _ _)]
  exact radialNorm_le hω ρ t

/-- **Node `cd.lem.4.2#time-supremum`** (contract `cd.lem.4.2#time-supremum@crit-1`; CD l. 567–571). Under `P_*`,
a.s.: the identity `R_{t+v}(x) = R_t(e^v x) − (W_{t+v} − W_t)` holds for all real `t, v` and `x ≠ 0` (so in particular at
every stopping time), and `sup_{0≤v≤1} ‖R_{t+v}‖_{A_ρ} ≤ ‖R_t‖_{A'} + osc_{[t,t+1]} W` with the enlarged annulus
`A' = A_{eρ} ⊇ ⋃_{0≤v≤1} e^v A_ρ`; and there are `c > 0`, `C` with
`E_* exp(c Σ_{i<N} (osc_{[S_i,S_i+1]} W)²) ≤ C^N` for finite forward stopping times with spacing `≥ 1`. -/
theorem lem42_timeSupremum_crit (hξ : 0 < ξ) [IsProbabilityMeasure μG] :
    (∀ᵐ ω ∂(critLaw d ξ μG), ∀ (t v : ℝ) (x : Rd d), x ≠ 0 →
        radialComp ω.1 (t + v) x = radialComp ω.1 t (Real.exp v • x) - (ω.1 (t + v) - ω.1 t)) ∧
    (∀ᵐ ω ∂(critLaw d ξ μG), ∀ ρ t : ℝ,
        radialCellSup d ρ ω.1 t ≤ radialNorm d (Real.exp 1 * ρ) ω.1 t + oscR ω.1 t (t + 1)) ∧
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (S : ℕ → envSpace d → ℝ≥0∞),
      (∀ n, IsStoppingTime (fwdFilt d) (S n)) →
      (∀ n, ∀ᵐ ω ∂(critLaw d ξ μG), S n ω ≠ ⊤) → (∀ n, n + 1 < N → ∀ ω, S n ω + 1 ≤ S (n + 1) ω) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (c * ∑ n ∈ Finset.range N,
          oscR ω.1 (S n ω).toReal ((S n ω).toReal + 1) ^ 2)) ∂(critLaw d ξ μG) ≤ ENNReal.ofReal (C ^ N) := by
  refine ⟨(ae_linGrowth_critLaw hξ).mono fun ω hω t v x hx => radialComp_add hω t v hx,
    (ae_linGrowth_critLaw hξ).mono fun ω hω ρ t => radialCellSup_le_radialNorm_add_oscR hω ρ t, ?_⟩
  refine sq_exp_moment_of_le_radialXi hξ (fun ω t => oscR ω.1 t (t + 1)) (κ := 1) ?_
  filter_upwards [ae_linGrowth_critLaw (μG := μG) hξ] with ω hω t _
  rw [abs_of_nonneg (oscR_nonneg _ _ _), one_mul]
  exact oscR_le_radialXi hω t

/-- **Node `cd.lem.4.2` — Lemma 4.2 (adaptive radial estimates), (4.4)** (contract `cd.lem.4.2@crit-1`;
CD l. 537–571). Under `P_*` (CRIT, `a = 0`), for every annulus `A_ρ = {2 ≤ ‖x‖ ≤ ρ}` outside the kernel support:
`sup_{0≤v≤1, x ∈ A_ρ} |R_{t+v}(x)|` is a.s. finite for every `t`, and there are `c > 0`, `C` (depending only on `ρ`, the
kernel and `ξ`; not on `N` or the stopping times; spacing threshold `1`) such that for every `N` and all finite
stopping times `S_0, …, S_{N−1}` of the forward radial filtration with `S_{i+1} − S_i ≥ 1`:
`E_* exp(c Σ_{i<N} (sup_{0≤v≤1} ‖R_{S_i+v}‖_{A_ρ})²) ≤ C^N`, and the same with the Brownian oscillation
`osc_{[S_i, S_i+1]} W` added inside the `i`-th square. -/
theorem lem42_crit (hξ : 0 < ξ) [IsProbabilityMeasure μG] (ρ : ℝ) :
    (∀ᵐ ω ∂(critLaw d ξ μG), ∀ t : ℝ,
        BddAbove ((fun p : ℝ × Rd d => |radialComp ω.1 (t + p.1) p.2|) '' (Icc 0 1 ×ˢ radialAnnulus d ρ))) ∧
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (S : ℕ → envSpace d → ℝ≥0∞),
      (∀ n, IsStoppingTime (fwdFilt d) (S n)) →
      (∀ n, ∀ᵐ ω ∂(critLaw d ξ μG), S n ω ≠ ⊤) → (∀ n, n + 1 < N → ∀ ω, S n ω + 1 ≤ S (n + 1) ω) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (c * ∑ n ∈ Finset.range N, radialCellSup d ρ ω.1 (S n ω).toReal ^ 2))
          ∂(critLaw d ξ μG) ≤ ENNReal.ofReal (C ^ N) ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp (c * ∑ n ∈ Finset.range N, (radialCellSup d ρ ω.1 (S n ω).toReal +
          oscR ω.1 (S n ω).toReal ((S n ω).toReal + 1)) ^ 2)) ∂(critLaw d ξ μG) ≤ ENNReal.ofReal (C ^ N) := by
  refine ⟨(ae_linGrowth_critLaw hξ).mono fun ω hω t => bddAbove_radialCellSup hω ρ t, ?_⟩
  obtain ⟨c, hc, C, hC, h⟩ := sq_exp_moment_of_le_radialXi (μG := μG) hξ
    (fun ω t => radialCellSup d ρ ω.1 t + oscR ω.1 t (t + 1)) (κ := radConst d ρ * (1 + Real.exp 1) + 1) (by
      filter_upwards [ae_linGrowth_critLaw (μG := μG) hξ] with ω hω t _
      rw [abs_of_nonneg (add_nonneg (radialCellSup_nonneg _ _ _) (oscR_nonneg _ _ _)), add_mul, one_mul]
      exact add_le_add (radialCellSup_le hω ρ t) (oscR_le_radialXi hω t))
  refine ⟨c, hc, C, hC, fun N S hS hfin hsep => ⟨(lintegral_mono fun ω => ?_).trans (h N S hS hfin hsep),
    h N S hS hfin hsep⟩⟩
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun n _ => ?_) hc.le))
  exact pow_le_pow_left₀ (radialCellSup_nonneg _ _ _)
    (le_add_of_nonneg_right (oscR_nonneg _ _ _)) 2

/-! ### Spacing replacement (CD l. 573–576) -/

/-- `τ + D` is a stopping time (`ℝ≥0`-indexed filtration). -/
theorem isStoppingTime_add_const {Ω : Type*} {m : MeasurableSpace Ω} {f : Filtration ℝ≥0 m}
    {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime f τ) (D : ℝ≥0) :
    IsStoppingTime f fun ω => (τ ω + (D : ℝ≥0∞) : ℝ≥0∞) := by
  intro j
  by_cases hD : D ≤ j
  · have e : {ω | τ ω + (D : ℝ≥0∞) ≤ (j : ℝ≥0∞)} = {ω | τ ω ≤ ((j - D : ℝ≥0) : ℝ≥0∞)} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [ENNReal.coe_sub, ENNReal.le_sub_iff_add_le_right ENNReal.coe_ne_top (by exact_mod_cast hD)]
    show MeasurableSet[f j] {ω | τ ω + (D : ℝ≥0∞) ≤ (j : ℝ≥0∞)}
    rw [e]
    exact f.mono tsub_le_self _ (hτ (j - D))
  · have e : {ω | τ ω + (D : ℝ≥0∞) ≤ (j : ℝ≥0∞)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      exact hD (by exact_mod_cast le_of_add_le_right h)
    show MeasurableSet[f j] {ω | τ ω + (D : ℝ≥0∞) ≤ (j : ℝ≥0∞)}
    rw [e]
    exact @MeasurableSet.empty _ (f j)

/-- **The recursive replacement** `S'_0 = S_0`, `S'_{i+1} = max(S_{i+1}, S'_i + D)` (CD l. 573–574). -/
def spacedTimes {Ω : Type*} (S : ℕ → Ω → ℝ≥0∞) (D : ℝ≥0) : ℕ → Ω → ℝ≥0∞
  | 0 => S 0
  | i + 1 => fun ω => max (S (i + 1) ω) (spacedTimes S D i ω + (D : ℝ≥0∞))

/-- **Node `cd.lem.4.2#spacing-replacement`** (contract `cd.lem.4.2#spacing-replacement@crit-1`; CD l. 573–576).
For candidate stopping times `S_i` of a filtration indexed by `ℝ≥0` (in particular the forward radial filtration
`fwdFilt d`) and `D ≥ 0`, the recursively replaced times `S'_i` are stopping times, always separated
(`S'_i + D ≤ S'_{i+1}`), dominate the candidates, are finite where the candidates up to `i` are, and agree with the
candidates (`S'_i = S_i` for every `i < N`) on the spacing event `{S_i + D ≤ S_{i+1} for every i + 1 < N}`; no
conditioning on a future spacing event is involved. -/
theorem lem42_spacingReplacement {Ω : Type*} {m : MeasurableSpace Ω} {f : Filtration ℝ≥0 m}
    {S : ℕ → Ω → ℝ≥0∞} (hS : ∀ n, IsStoppingTime f (S n)) (D : ℝ≥0) :
    (∀ n, IsStoppingTime f (spacedTimes S D n)) ∧
    (∀ n ω, spacedTimes S D n ω + (D : ℝ≥0∞) ≤ spacedTimes S D (n + 1) ω) ∧
    (∀ n ω, S n ω ≤ spacedTimes S D n ω) ∧
    (∀ n ω, (∀ k ≤ n, S k ω ≠ ⊤) → spacedTimes S D n ω ≠ ⊤) ∧
    (∀ (N : ℕ) ω, (∀ n, n + 1 < N → S n ω + (D : ℝ≥0∞) ≤ S (n + 1) ω) →
      ∀ n < N, spacedTimes S D n ω = S n ω) := by
  refine ⟨fun n => ?_, fun n ω => le_max_right _ _, fun n ω => ?_, fun n ω => ?_, fun N ω hsp n hn => ?_⟩
  · induction n with
    | zero => exact hS 0
    | succ n ih => exact (hS (n + 1)).max (isStoppingTime_add_const ih D)
  · cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_left _ _
  · induction n with
    | zero => exact fun h => h 0 le_rfl
    | succ n ih =>
      intro h
      exact max_ne_top (h (n + 1) le_rfl) (ENNReal.add_ne_top.2 ⟨ih fun k hk => h k (by omega),
        ENNReal.coe_ne_top⟩)
  · induction n with
    | zero => rfl
    | succ n ih =>
      show max (S (n + 1) ω) (spacedTimes S D n ω + (D : ℝ≥0∞)) = S (n + 1) ω
      rw [ih (by omega)]
      exact max_eq_left (hsp n hn)

end CriticalCase.CD.Radial
