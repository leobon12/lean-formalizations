import LBMHigherDim.Cone.Freeze
import LBMHigherDim.Sphere.Future
import GMCTilings.Forgetting.Tail
import Mathlib

/-!
# Corollary L4.17(c) and the past-measurable `S♭` (blueprint L4, Proposition L4.15(e), Corollary L4.17; packet LBM-CONE (1))

* `sFlat d ω u v = ∫_0^∞ q_d(w) (ω(v − w) − ω(u − w)) dw` (`S♭`, Proposition L4.15(e)): Borel in `ω` (`measurable_sFlat`), a function of
  the past `pastAt t ω` for `u, v ≤ t` (`sFlat_pastAt`), equal to `S_d(ω)_v − S_d(ω)_u` on paths of polynomial growth
  (`sFlat_eq_sub`); a.s. `S_v − S_u = S♭(W)_{u,v}` for all `u, v` (`ae_sphPath_sub_eq_sFlat`, even `d ≥ 4`).
* `augFlow d i₀ y₀ 𝐲 w` (`Ψ(y₀, 𝐲, w)` of Corollary L4.17): `r ↦ (y₀ + ∫_0^r (e^{vA}𝐲)_{i₀} dv + ∫_0^r Ξ♭(w)_{v,i₀} dv,
  e^{rA}𝐲 + Ξ♭(w)_r)`; jointly measurable (`measurable_augFlow`); a.s. `(S_{s+r} − S_s, 𝐒_{s+r})_{r ≥ 0} = Ψ(0, Ξ♭(W)_s, θ_s W)`
  for all `s` (`ae_augFlow`, Corollary L4.17(a)).
* **`condExp_augFlow`** (Corollary L4.17(c)): for `𝓗 ⊇ σ(pastAt s W)` with `θ_s W ⊥ 𝓗`, `Y` `𝓗`-measurable and `F` bounded Borel,
  `E[F((Y + S_{s+r} − S_s, 𝐒_{s+r})_{r ≥ 0}) | 𝓗] = ∫ F(Ψ(Y, Ξ♭(W)_s, w)) 𝕎_s(dw)` a.s., `𝕎_s` the law of `θ_s W`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open GMCTilings.Forgetting (futAt muF)

variable {d : ℕ}

/-! ### `S♭` -/

/-- **`S♭(ω)_{u,v}`** (Proposition L4.15(e)): the past-measurable increment of the moving average (Bochner integral). -/
noncomputable def sFlat (d : ℕ) (ω : C(ℝ, ℝ)) (u v : ℝ) : ℝ :=
  ∫ w in Ioi (0 : ℝ), Copy.qd d w * (ω (v - w) - ω (u - w))

/-- `S♭(ω)_{u,v}` depends only on the past `pastAt t ω`, `u, v ≤ t`. -/
theorem sFlat_pastAt (d : ℕ) (ω : C(ℝ, ℝ)) {t u v : ℝ} (hu : u ≤ t) (hv : v ≤ t) :
    sFlat d (pastAt t ω) u v = sFlat d ω u v := by
  unfold sFlat
  refine setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
  have hw0 : (0 : ℝ) < w := hw
  simp only [pastAt, ContinuousMap.coe_mk, min_eq_left (by linarith : v - w ≤ t), min_eq_left (by linarith : u - w ≤ t)]
  ring

theorem measurable_sFlat (d : ℕ) (u v : ℝ) : Measurable fun ω : C(ℝ, ℝ) => sFlat d ω u v := by
  have hq : Measurable (Copy.qd d) := by unfold Copy.qd; fun_prop
  have hm : Measurable fun p : C(ℝ, ℝ) × ℝ => Copy.qd d p.2 * (p.1 (v - p.2) - p.1 (u - p.2)) := by
    refine (hq.comp measurable_snd).mul (Measurable.sub ?_ ?_)
    · exact (continuous_eval.comp (continuous_fst.prodMk (continuous_const.sub continuous_snd))).measurable
    · exact (continuous_eval.comp (continuous_fst.prodMk (continuous_const.sub continuous_snd))).measurable
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

/-- `S♭(ω)_{u,v} = S_d(ω)_v − S_d(ω)_u` for paths of polynomial growth. -/
theorem sFlat_eq_sub (hd : 3 ≤ d) {ω : C(ℝ, ℝ)} (h : GMCTilings.PolyGrowth ω) (u v : ℝ) :
    sFlat d ω u v = Copy.Sd d ω v - Copy.Sd d ω u := by
  unfold sFlat Copy.Sd
  have i1 : IntegrableOn (fun w => Copy.qd d w * (ω (v - w) - ω (-w))) (Ioi 0) :=
    GMCTilings.integrableOn_Sd hd ω.continuous h v
  have i2 : IntegrableOn (fun w => Copy.qd d w * (ω (u - w) - ω (-w))) (Ioi 0) :=
    GMCTilings.integrableOn_Sd hd ω.continuous h u
  rw [← integral_sub i1 i2]
  refine setIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Corollary L4.17(a)**, increments: a.s. `S_v − S_u = S♭(W)_{u,v}` for all `u, v` (even `d ≥ 4`). -/
theorem ae_sphPath_sub_eq_sFlat (hd : Even d) (hd4 : 4 ≤ d) {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P) (x : Rd d) :
    ∃ W : Ω → C(ℝ, ℝ), GMCTilings.IsBMPath W P ∧ (∀ᵐ ω ∂P, W ω = drivingPath d (sphPath (h ω) x)) ∧
      ∀ᵐ ω ∂P, ∀ u v : ℝ, sphPath (h ω) x v - sphPath (h ω) x u = sFlat d (W ω) u v := by
  obtain ⟨W, hW, hgood⟩ := exists_drivingBM_sphPath hd hd4 hh x
  refine ⟨W, hW, hgood.mono fun ω hω => ?_, hgood.mono fun ω hω u v => ?_⟩
  · rw [hω.1]; exact (drivingPath_maPath hd hd4 hω.2.2 hω.2.1).symm
  · rw [hω.1, coe_maPath hd4 hω.2.2, sFlat_eq_sub (by omega) hω.2.2]

/-! ### The augmented flow `Ψ` -/

/-- **`Ψ(y₀, 𝐲, w)`** (Corollary L4.17): the pathwise solution of the augmented equation (3.10) from `(y₀, 𝐲)` driven by `w`. -/
noncomputable def augFlow (d : ℕ) (i₀ : Fin (cD d)) (y₀ : ℝ) (y : Fin (cD d) → ℝ) (w : C(ℝ, ℝ)) (r : ℝ≥0) :
    ℝ × (Fin (cD d) → ℝ) :=
  (y₀ + (∫ v in (0 : ℝ)..r, (NormedSpace.exp (v • matA d) *ᵥ y) i₀) + ∫ v in (0 : ℝ)..r, xiFlat d w v i₀,
    NormedSpace.exp ((r : ℝ) • matA d) *ᵥ y + xiFlat d w r)

/-- Measurability of a parametric interval integral. -/
lemma measurable_intervalIntegral_param {X : Type*} [MeasurableSpace X] {g : X × ℝ → ℝ} (hg : Measurable g) (r : ℝ) :
    Measurable fun x => ∫ v in (0 : ℝ)..r, g (x, v) := by
  unfold intervalIntegral
  exact (hg.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 r))).measurable.sub
    (hg.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc r 0))).measurable

theorem measurable_augFlow (hd : Even d) (hd4 : 4 ≤ d) (i₀ : Fin (cD d)) :
    Measurable fun p : (ℝ × (Fin (cD d) → ℝ)) × C(ℝ, ℝ) => augFlow d i₀ p.1.1 p.1.2 p.2 := by
  have hxi := (measurable_xiFlat' d).1
  have hlin : ∀ M : Matrix (Fin (cD d)) (Fin (cD d)) ℝ, Continuous fun y : Fin (cD d) → ℝ => M *ᵥ y := fun M => by
    fun_prop
  have hψ : Measurable fun q : (Fin (cD d) → ℝ) × ℝ => (NormedSpace.exp (q.2 • matA d) *ᵥ q.1) i₀ := by
    have := measurable_uncurry_of_continuous_of_measurable (u := fun (v : ℝ) (y : Fin (cD d) → ℝ) =>
      (NormedSpace.exp (v • matA d) *ᵥ y) i₀)
      (fun y => (continuous_apply i₀).comp (continuous_exp_smul_matA_mulVec hd hd4 y))
      (fun v => ((continuous_apply i₀).comp (hlin _)).measurable)
    exact this.comp (measurable_snd.prodMk measurable_fst)
  have hξ : Measurable fun q : C(ℝ, ℝ) × ℝ => xiFlat d q.1 q.2 i₀ :=
    (measurable_pi_apply i₀).comp (hxi.comp (measurable_snd.prodMk measurable_fst))
  refine measurable_pi_iff.2 fun r => Measurable.prodMk ?_ ?_
  · refine ((measurable_fst.comp measurable_fst).add ?_).add ?_
    · exact (measurable_intervalIntegral_param hψ r).comp (measurable_snd.comp measurable_fst)
    · exact (measurable_intervalIntegral_param hξ r).comp measurable_snd
  · exact ((hlin _).measurable.comp (measurable_snd.comp measurable_fst)).add
      (hxi.comp (measurable_const.prodMk measurable_snd))

/-- **Corollary L4.17(a)** with the height: a.s., for all `s` and `r ≥ 0`, `(S_{s+r} − S_s, 𝐒_{s+r}) = Ψ(0, Ξ♭(W)_s, θ_s W)_r`. -/
theorem ae_augFlow (hd : Even d) (hd4 : 4 ≤ d) {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P) (x : Rd d)
    (i₀ : Fin (cD d)) (hi₀ : (i₀ : ℕ) = 0) :
    ∃ W : Ω → C(ℝ, ℝ), GMCTilings.IsBMPath W P ∧ (∀ᵐ ω ∂P, W ω = drivingPath d (sphPath (h ω) x)) ∧
      ∀ᵐ ω ∂P, ∀ (s : ℝ) (r : ℝ≥0), (sphPath (h ω) x (s + r) - sphPath (h ω) x s, derivVec d (sphPath (h ω) x) (s + r)) =
        augFlow d i₀ 0 (xiFlat d (W ω) s) (futAt s (W ω)) r := by
  obtain ⟨W, hW, hgood⟩ := exists_drivingBM_sphPath hd hd4 hh x
  have hWd : ∀ᵐ ω ∂P, W ω = drivingPath d (sphPath (h ω) x) := hgood.mono fun ω hω => by
    rw [hω.1]; exact (drivingPath_maPath hd hd4 hω.2.2 hω.2.1).symm
  refine ⟨W, hW, hWd, ?_⟩
  filter_upwards [hgood, hWd, ae_derivVec_flow hd hd4 hh x] with ω hω hdr hflow s r
  obtain ⟨-, h2, h3⟩ := hflow
  rw [← hdr] at h2
  have hc1 := (cD_spec hd hd4).2
  have hcd : ContDiff ℝ (cD d) (sphPath (h ω) x) := by
    rw [hω.1, coe_maPath hd4 hω.2.2]; exact contDiff_Sd hd hd4 (W ω).continuous hω.2.2
  have hcont : Continuous (deriv (sphPath (h ω) x)) :=
    hcd.continuous_deriv (by exact_mod_cast (show 1 ≤ cD d from hc1))
  have e0 : ∀ u, derivVec d (sphPath (h ω) x) u i₀ = deriv (sphPath (h ω) x) u := fun u => by
    simp [derivVec, hi₀, iteratedDeriv_one]
  have hψc : Continuous fun v : ℝ => (NormedSpace.exp (v • matA d) *ᵥ xiFlat d (W ω) s) i₀ :=
    (continuous_apply i₀).comp (continuous_exp_smul_matA_mulVec hd hd4 _)
  have hr : (0 : ℝ) ≤ r := r.2
  refine Prod.ext ?_ ?_
  · have h3' : sphPath (h ω) x (s + r) - sphPath (h ω) x s = ∫ u in s..(s + r), deriv (sphPath (h ω) x) u := by
      rw [h3 s r]; congr 1; funext u; simp [derivVec, iteratedDeriv_one]
    have hξ : ∫ v in (0 : ℝ)..r, xiFlat d (futAt s (W ω)) v i₀ =
        ∫ v in (0 : ℝ)..r, (deriv (sphPath (h ω) x) (s + v) - (NormedSpace.exp (v • matA d) *ᵥ xiFlat d (W ω) s) i₀) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [uIcc_of_le hr] at hv
      have := congrFun (h2 s v hv.1) i₀
      simp only [Pi.add_apply] at this
      rw [e0] at this
      linarith
    show sphPath (h ω) x (s + r) - sphPath (h ω) x s =
      0 + (∫ v in (0 : ℝ)..r, (NormedSpace.exp (v • matA d) *ᵥ xiFlat d (W ω) s) i₀) +
        ∫ v in (0 : ℝ)..r, xiFlat d (futAt s (W ω)) v i₀
    have hi1 : IntervalIntegrable (fun v => deriv (sphPath (h ω) x) (s + v)) volume 0 r :=
      (hcont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun v : ℝ => (NormedSpace.exp (v • matA d) *ᵥ xiFlat d (W ω) s) i₀) volume 0 r :=
      hψc.intervalIntegrable _ _
    rw [h3', hξ, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_comp_add_left (deriv (sphPath (h ω) x)) s, add_zero]
    ring
  · exact h2 s r hr

end LBMHigherDim

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open GMCTilings.Forgetting (futAt muF)

/-- **Corollary L4.17(c)** (conditional law with a height `Y`; even `d ≥ 4`): for every `s`, every `σ`-field `𝓗 ⊇ σ(pastAt s W)`
with `θ_s W ⊥ 𝓗`, every `𝓗`-measurable `Y` and every bounded Borel `F` on paths `ℝ≥0 → ℝ × ℝ^𝔠`,
`E[F((Y + S_{s+r} − S_s, 𝐒_{s+r})_{r≥0}) | 𝓗] = ∫ F(Ψ(Y, Ξ♭(W)_s, w)) 𝕎_s(dw)` a.s., with `𝕎_s = Law(θ_s W)` (`muF s`). -/
theorem condExp_augFlow {d : ℕ} (hd : Even d) (hd4 : 4 ≤ d) {Ω₁ : Type*} {mΩ : MeasurableSpace Ω₁} {P : Measure Ω₁}
    [IsProbabilityMeasure P] {h : Ω₁ → DistRd d} (hh : IsWholeSpaceLGF h P) (x : Rd d) (i₀ : Fin (cD d))
    (hi₀ : (i₀ : ℕ) = 0) :
    ∃ W : Ω₁ → C(ℝ, ℝ), GMCTilings.IsBMPath W P ∧ (∀ᵐ ω ∂P, W ω = drivingPath d (sphPath (h ω) x)) ∧
      ∀ (s : ℝ) (m : MeasurableSpace Ω₁), m ≤ mΩ →
        MeasurableSpace.comap (fun ω => pastAt s (W ω)) inferInstance ≤ m →
        Indep m (MeasurableSpace.comap (fun ω => futAt s (W ω)) inferInstance) P →
        ∀ (Y : Ω₁ → ℝ), Measurable[m] Y → ∀ (F : (ℝ≥0 → ℝ × (Fin (cD d) → ℝ)) → ℝ), Measurable F →
          ∀ C : ℝ, (∀ z, |F z| ≤ C) →
            P[fun ω => F fun r : ℝ≥0 => (Y ω + (sphPath (h ω) x (s + r) - sphPath (h ω) x s),
                derivVec d (sphPath (h ω) x) (s + r)) | m] =ᵐ[P]
              fun ω => ∫ w, F (augFlow d i₀ (Y ω) (xiFlat d (W ω) s) w) ∂(muF s) := by
  obtain ⟨W, hW, hWd, hflow⟩ := ae_augFlow hd hd4 hh x i₀ hi₀
  have hVall : ∀ s : ℝ, Measurable fun ω => futAt s (W ω) := fun s =>
    (GMCTilings.Forgetting.measurable_futAt s).comp hW.measurable
  have hlawall : ∀ s : ℝ, P.map (fun ω => futAt s (W ω)) = muF s := by
    intro s
    have hWlaw : P.map W = GMCTilings.twoSidedWienerLaw := by
      rw [hW.map_eq GMCTilings.isBMPath_id, Measure.map_id]
    rw [muF, ← hWlaw, Measure.map_map (GMCTilings.Forgetting.measurable_futAt s) hW.measurable]
    rfl
  have hxim : ∀ s : ℝ, Measurable fun q : C(ℝ, ℝ) => xiFlat d q s := fun s =>
    (measurable_xiFlat' d).1.comp (measurable_const.prodMk measurable_id)
  have hf : ∀ F : (ℝ≥0 → ℝ × (Fin (cD d) → ℝ)) → ℝ, Measurable F →
      Measurable fun p : (ℝ × (Fin (cD d) → ℝ)) × C(ℝ, ℝ) => F (augFlow d i₀ p.1.1 p.1.2 p.2) := fun F hF =>
    hF.comp (measurable_augFlow hd hd4 i₀)
  refine ⟨W, hW, hWd, fun s m hm hpast hind Y hY F hF C hC => ?_⟩
  have hpastm : Measurable[m] fun ω => pastAt s (W ω) := measurable_iff_comap_le.2 hpast
  have hUm : Measurable[m] fun ω => (Y ω, xiFlat d (W ω) s) := by
    refine hY.prodMk ?_
    have e : (fun ω => xiFlat d (W ω) s) = fun ω => xiFlat d (pastAt s (W ω)) s :=
      funext fun ω => (xiFlat_pastAt d (W ω) le_rfl).symm
    rw [e]; exact (hxim s).comp hpastm
  have key := condExp_freeze hm hUm (hVall s) hind (hf F hF) (C := C) (fun z => hC _)
  have hcongr : (fun ω => F fun r : ℝ≥0 => (Y ω + (sphPath (h ω) x (s + r) - sphPath (h ω) x s),
      derivVec d (sphPath (h ω) x) (s + r))) =ᵐ[P]
      fun ω => F (augFlow d i₀ (Y ω) (xiFlat d (W ω) s) (futAt s (W ω))) := by
    filter_upwards [hflow] with ω hω
    congr 1
    funext r
    have := hω s r
    simp only [augFlow, Prod.mk.injEq] at this ⊢
    refine ⟨?_, this.2⟩
    rw [this.1]
    ring
  refine (condExp_congr_ae hcongr).trans ?_
  rw [← hlawall s]
  exact key

end LBMHigherDim
