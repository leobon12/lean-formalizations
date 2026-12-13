import CriticalCase.Chaos.Defs
import CriticalCase.Chaos.Vague
import CriticalCase.Prob.BesselLaw
import MinkowskiContent.Coarse.Lemma31
import MinkowskiContent.Filtration.Brownian
import ConformalDimension.Field.StochFubini
import ConformalDimension.Chaos.BandKernel
import HigherDimLFPP.Field.FiniteRange

/-!
# The critical rooting identity (7.5) (packet CH-ROOT, plan `planning/PACKETS-CD.md`)

Source: CD l. 1141–1156 ((7.5): "At a cutoff they are Gaussian change of measure, and … its positive harmonic transform by
`L + γ_c t − H_t(x)` before hitting zero. Passage to the chaos limits gives the stated identities. The orthogonal Gaussian
residual is unchanged"), CD l. 1202–1207; blueprint `blueprint/CHAOS.md` §4.14 (interface corrected, PACKETS-CD §5.4 item 5).
Graph node `ext.chaos.rooting-ZL` (contract `ext.chaos.rooting-ZL@crit-1`).

Definitions (verbatim from `planning/drafts/PLAN-CD/ProbeC.lean` l. 205–213):
* `bandKer s w = ∂_s G_s(w)` (`= k(e^s w)` for `s > 0`, `0` for `s < 0`: `bandKer_of_pos`, `bandKer_of_neg`);
* `radialProj x y b s = bandKer s (y − x) b_s − ∫_0^s b_u ∂_u bandKer u (y − x) du`, the pathwise integration-by-parts form
  of `∫_0^s k(e^u (y − x)) db_u`, i.e. the conditional expectation of `H_s(y)` given the radial path `b = H_·(x)`;
* `rootBand γ x F ξ = F + γ G_·(· − x) + radialProj x · (ξ − F_·(x))`: the field rooted at `x` with radial path `ξ`.

Route (blueprint §4.14, with the limit step replaced by a Fatou argument; see the report `planning/reports/P-CD-CH-ROOT.md`):
1. *Radial projection as a white-noise vector* (`vPerp`, `inner_vPerp_bandT`, `ae_perpE_eq`): for `s > 0`, the residual
   `H_s(y) − radialProj x y H_·(x) s` is `W(v)` a.s. with `v ⟂ bandT u x` for all `u` (stochastic Fubini
   `ConformalDimension.Field.wn_ae_integral_mul_eq`, integration by parts `inner_vPerp_bandT`), hence independent of the
   radial path (`HigherDimLFPP.IsWhiteNoise.indepFun_of_ae_eq`), whose law is Wiener's (`MinkowskiContent.Filtration.map_incrPath`);
   together: `lintegral_mul_eq_wiener`.
2. *Cutoff identity* (`lintegral_barDens_mul_eq`, with the mark `U`: `lintegral_barDens_mul_indicator_eq`): the Gaussian
   tilt (`MinkowskiContent.Coarse.lintegral_mul_tilt_bandField`) turns `barDens_t(x)` into `(L − B_t) 1{B < L on [0, t]}`
   (`aliveWt_shift`), and `IsQL` at time `t` gives the factor `L` and `Q_L`.
3. *Limit* (`lintegral_le_of_fatou`, `lintegral_eq_of_fatou`, `bind_withDensity_eq`): Fatou's lemma along `t = n` gives
   `≤` for every cylinder event; the mean identity `E Z = L · Leb` (from CH-NU and `IsBarrierLimit.unique`) and the
   complement events force equality; Riesz uniqueness identifies the measures on `ℝ^d`.
4. *Monotone class* (`lintegral_rooting_of_mean`): `Z` is replaced by an a.s. equal s-finite kernel (`zTil`), and the two
   sides become measures on `ℝ^d × (ℝ × ℝ^d → ℝ) × 𝒰` that agree on the π-system of rectangles `A × C × D`
   (`generateFrom_rect`).

Delivered: `lintegral_rooting_crit_of` (the CH-ROOT headline under the CH-NU headline `hNU` and `hd : 2 ≤ d`, plan rule
D-6) and the unconditional-in-the-mean form `Rooting.lintegral_rooting_of_mean`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.Chaos

variable {d : ℕ}

/-! ## Definitions (ProbeC.lean l. 205–213) -/

/-- `∂_s bandG s w` (the slab kernel `k(e^s w)`); matched with CDL's kernel by `bandKer_of_pos` (`kk`, `inner_bandT`). -/
def bandKer (s : ℝ) (w : Rd d) : ℝ := deriv (fun v => ConformalDimension.Chaos.bandG v w) s

/-- Pathwise integration-by-parts form of `∫_0^s k(e^u (y − x)) db_u`. -/
def radialProj (x y : Rd d) (b : ℝ → ℝ) (s : ℝ) : ℝ :=
  bandKer s (y - x) * b s - ∫ u in (0 : ℝ)..s, b u * deriv (fun v => bandKer v (y - x)) u

/-- The rooted band field at `x` with radial path `ξ` (scales `s ≥ 0`): `F + γ G_s(· − x) + P^x[ξ − F_·(x)]`. -/
def rootBand (γ : ℝ) (x : Rd d) (F : ℝ → Rd d → ℝ) (ξ : ℝ → ℝ) : ℝ → Rd d → ℝ :=
  fun s y => F s y + γ * ConformalDimension.Chaos.bandG s (y - x) + radialProj x y (fun u => ξ u - F u x) s

namespace Rooting

open ConformalDimension.Field (kk)
open ConformalDimension.Chaos (bandG bandT bandField)

/-! ## The kernel `κ(s, w) = k(e^s w)` and its derivative -/

/-- `κ(s, w) = k(e^s w)`. -/
def kap (s : ℝ) (w : Rd d) : ℝ := kk d (Real.exp s • w)

/-- `∂_s κ(s, w) = Dk(e^s w)(e^s w)`. -/
def kapD (s : ℝ) (w : Rd d) : ℝ := (fderiv ℝ (kk d) (Real.exp s • w)) (Real.exp s • w)

theorem hasDerivAt_kap (s : ℝ) (w : Rd d) : HasDerivAt (fun v => kap v w) (kapD s w) s := by
  have h2 : HasDerivAt (fun v : ℝ => Real.exp v • w) (Real.exp s • w) s :=
    (Real.hasDerivAt_exp s).smul_const w
  exact (ConformalDimension.Field.differentiable_kk (Real.exp s • w)).hasFDerivAt.comp_hasDerivAt s h2

theorem continuous_kap : Continuous fun p : ℝ × Rd d => kap p.1 p.2 :=
  ConformalDimension.Field.continuous_kk.comp ((Real.continuous_exp.comp continuous_fst).smul continuous_snd)

theorem continuous_kapD : Continuous fun p : ℝ × Rd d => kapD p.1 p.2 := by
  have hc : Continuous (fderiv ℝ (kk d)) :=
    ConformalDimension.Field.contDiff_kk.continuous_fderiv (by simp)
  have hz : Continuous fun p : ℝ × Rd d => Real.exp p.1 • p.2 :=
    (Real.continuous_exp.comp continuous_fst).smul continuous_snd
  exact (hc.comp hz).clm_apply hz

theorem continuous_kap_left (w : Rd d) : Continuous fun s => kap s w :=
  ConformalDimension.Field.continuous_kk.comp (Real.continuous_exp.smul continuous_const)

theorem continuous_kapD_left (w : Rd d) : Continuous fun s => kapD s w := by
  have hc : Continuous (fderiv ℝ (kk d)) :=
    ConformalDimension.Field.contDiff_kk.continuous_fderiv (by simp)
  have hz : Continuous fun s : ℝ => Real.exp s • w := Real.continuous_exp.smul continuous_const
  exact (hc.comp hz).clm_apply hz

/-- `G_v(w) = ∫_0^v κ(u, w) du` for `v ≥ 0`. -/
theorem bandG_eq_integral_kap {v : ℝ} (hv : 0 ≤ v) (w : Rd d) : bandG v w = ∫ u in (0 : ℝ)..v, kap u w :=
  ConformalDimension.Chaos.bandG_eq_integral_exp hv w

theorem hasDerivAt_bandG_of_pos {s : ℝ} (hs : 0 < s) (w : Rd d) :
    HasDerivAt (fun v => bandG v w) (kap s w) s := by
  have h1 : HasDerivAt (fun v => ∫ u in (0 : ℝ)..v, kap u w) (kap s w) s :=
    ((continuous_kap_left w).integral_hasStrictDerivAt 0 s).hasDerivAt
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hs] with v hv
  exact bandG_eq_integral_kap hv.le w

theorem bandG_eventually_zero_of_neg {s : ℝ} (hs : s < 0) (w : Rd d) :
    (fun v => bandG v w) =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
  filter_upwards [gt_mem_nhds hs] with v hv
  exact ConformalDimension.Chaos.bandG_of_nonpos hv.le w

theorem bandKer_of_pos {s : ℝ} (hs : 0 < s) (w : Rd d) : bandKer s w = kap s w :=
  (hasDerivAt_bandG_of_pos hs w).deriv

theorem bandKer_of_neg {s : ℝ} (hs : s < 0) (w : Rd d) : bandKer s w = 0 := by
  rw [bandKer, (bandG_eventually_zero_of_neg hs w).deriv_eq, deriv_const]

theorem deriv_bandKer_of_pos {u : ℝ} (hu : 0 < u) (w : Rd d) :
    deriv (fun v => bandKer v w) u = kapD u w := by
  have h : (fun v => bandKer v w) =ᶠ[𝓝 u] fun v => kap v w := by
    filter_upwards [lt_mem_nhds hu] with v hv
    exact bandKer_of_pos hv w
  rw [h.deriv_eq]
  exact (hasDerivAt_kap u w).deriv

theorem deriv_bandKer_of_neg {u : ℝ} (hu : u < 0) (w : Rd d) :
    deriv (fun v => bandKer v w) u = 0 := by
  have h : (fun v => bandKer v w) =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
    filter_upwards [gt_mem_nhds hu] with v hv
    exact bandKer_of_neg hv w
  rw [h.deriv_eq, deriv_const]

/-- Measurability of `(w, v) ↦ bandKer v w` (Mathlib `measurable_deriv_with_param`). -/
theorem measurable_bandKer_uncurry : Measurable fun p : Rd d × ℝ => bandKer p.2 p.1 :=
  measurable_deriv_with_param (f := fun (w : Rd d) (v : ℝ) => bandG v w)
    (ConformalDimension.Chaos.continuous_bandG.comp continuous_swap)

/-! ## The radial projection, explicitly -/

theorem radialProj_of_neg (x y : Rd d) (c : ℝ → ℝ) {s : ℝ} (hs : s < 0) : radialProj x y c s = 0 := by
  rw [radialProj, bandKer_of_neg hs, zero_mul, zero_sub, neg_eq_zero]
  have h : ∫ u in (0 : ℝ)..s, c u * deriv (fun v => bandKer v (y - x)) u = ∫ u in (0 : ℝ)..s, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with u hu0 hu
    rw [uIoc_of_ge hs.le] at hu
    rw [deriv_bandKer_of_neg (lt_of_le_of_ne hu.2 hu0), mul_zero]
  rw [h, intervalIntegral.integral_zero]

theorem radialProj_zero (x y : Rd d) (c : ℝ → ℝ) : radialProj x y c 0 = bandKer 0 (y - x) * c 0 := by
  rw [radialProj, intervalIntegral.integral_same, sub_zero]

theorem radialProj_of_pos (x y : Rd d) (c : ℝ → ℝ) {s : ℝ} (hs : 0 < s) :
    radialProj x y c s = kap s (y - x) * c s - ∫ u in (0 : ℝ)..s, c u * kapD u (y - x) := by
  rw [radialProj, bandKer_of_pos hs]
  congr 1
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu => ?_)
  rw [uIoc_of_le hs.le] at hu
  rw [deriv_bandKer_of_pos hu.1]

/-- Linearity of the radial projection in the path (continuous paths). -/
theorem radialProj_sub (x y : Rd d) {c₁ c₂ : ℝ → ℝ} (h₁ : Continuous c₁) (h₂ : Continuous c₂) (s : ℝ) :
    radialProj x y (fun u => c₁ u - c₂ u) s = radialProj x y c₁ s - radialProj x y c₂ s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [radialProj_of_neg x y _ hs, radialProj_of_neg x y _ hs, radialProj_of_neg x y _ hs, sub_zero]
  · rw [radialProj_zero, radialProj_zero, radialProj_zero]; ring
  · rw [radialProj_of_pos x y _ hs, radialProj_of_pos x y _ hs, radialProj_of_pos x y _ hs]
    have hk := continuous_kapD_left (y - x)
    have e : (∫ u in (0 : ℝ)..s, (c₁ u - c₂ u) * kapD u (y - x)) =
        (∫ u in (0 : ℝ)..s, c₁ u * kapD u (y - x)) - ∫ u in (0 : ℝ)..s, c₂ u * kapD u (y - x) := by
      rw [← intervalIntegral.integral_sub (f := fun u => c₁ u * kapD u (y - x))
        (g := fun u => c₂ u * kapD u (y - x)) ((h₁.mul hk).intervalIntegrable _ _)
        ((h₂.mul hk).intervalIntegrable _ _)]
      congr 1; funext u; ring
    rw [e]; ring

/-- The radial projection at scale `s ≥ 0` only sees the path on `[0, s]`. -/
theorem radialProj_congr (x y : Rd d) {c₁ c₂ : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ u ∈ Icc (0 : ℝ) s, c₁ u = c₂ u) : radialProj x y c₁ s = radialProj x y c₂ s := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [radialProj_zero, radialProj_zero, h 0 ⟨le_rfl, le_rfl⟩]
  · rw [radialProj_of_pos x y _ hs, radialProj_of_pos x y _ hs, h s ⟨hs.le, le_rfl⟩]
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hs.le] at hu
    simp only [h u hu]

/-! ## The integration-by-parts identity behind orthogonality -/

/-- For `0 < s`, `0 < u`: `G_{s∧u}(w) − κ(s, w) (s ∧ u) + ∫_0^s ∂_rκ(r, w) (r ∧ u) dr = 0`. -/
theorem bandG_min_sub_add_integral (w : Rd d) {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    bandG (min s u) w - kap s w * min s u + ∫ r in (0 : ℝ)..s, kapD r w * min r u = 0 := by
  set m := min s u with hm
  have hm0 : 0 < m := lt_min hs hu
  have hms : m ≤ s := min_le_left s u
  have hk := continuous_kapD_left w
  have hκ := continuous_kap_left w
  have hcont : Continuous fun r => kapD r w * min r u := hk.mul (continuous_id.min continuous_const)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := m) (hcont.intervalIntegrable 0 m)
    (hcont.intervalIntegrable m s)]
  have h1 : (∫ r in (0 : ℝ)..m, kapD r w * min r u) = ∫ r in (0 : ℝ)..m, r * kapD r w := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hm0.le] at hr
    have : min r u = r := min_eq_left (hr.2.trans (min_le_right s u))
    simp only [this, mul_comm]
  have h2 : (∫ r in m..s, kapD r w * min r u) = ∫ r in m..s, m * kapD r w := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hms] at hr
    have : min r u = m := by
      rcases le_total s u with hsu | hsu
      · have hr' : r = s := le_antisymm hr.2 (by rw [hm, min_eq_left hsu] at hr; exact hr.1)
        rw [hr', hm]
      · rw [hm, min_eq_right hsu] at hr ⊢
        exact min_eq_right hr.1
    simp only [this, mul_comm]
  have hibp : (∫ r in (0 : ℝ)..m, r * kapD r w) = m * kap m w - 0 * kap 0 w - ∫ r in (0 : ℝ)..m, 1 * kap r w :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun r _ => hasDerivAt_id r)
      (fun r _ => hasDerivAt_kap r w) (continuous_const.intervalIntegrable _ _) (hk.intervalIntegrable _ _)
  have hftc : (∫ r in m..s, kapD r w) = kap s w - kap m w :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hasDerivAt_kap r w) (hk.intervalIntegrable _ _)
  rw [h1, h2, hibp, intervalIntegral.integral_const_mul m (fun r => kapD r w), hftc,
    bandG_eq_integral_kap hm0.le]
  simp only [one_mul, zero_mul, sub_zero]
  ring

/-! ## The band vectors along a radial line, and the residual vector -/

theorem norm_bandT_sub_sq_le (t s : ℝ) (x : Rd d) : ‖bandT t x - bandT s x‖ ^ 2 ≤ |t - s| := by
  rw [← ConformalDimension.Chaos.bandT_max_zero t x, ← ConformalDimension.Chaos.bandT_max_zero s x]
  have hlip := abs_max_sub_max_le_abs t s 0
  rcases le_total (max s 0) (max t 0) with h | h
  · rw [ConformalDimension.Chaos.norm_bandT_sub_sq (le_max_right s 0) h x]
    exact (le_abs_self _).trans hlip
  · rw [norm_sub_rev, ConformalDimension.Chaos.norm_bandT_sub_sq (le_max_right t 0) h x]
    exact (le_abs_self _).trans ((abs_sub_comm _ _).trans_le hlip)

theorem continuous_bandT_left (x : Rd d) : Continuous fun t : ℝ => bandT t x := by
  rw [Metric.continuous_iff]
  intro b ε hε
  refine ⟨ε ^ 2, by positivity, fun a ha => ?_⟩
  rw [dist_eq_norm]
  rw [Real.dist_eq] at ha
  have h2 : ‖bandT a x - bandT b x‖ ^ 2 < ε ^ 2 := (norm_bandT_sub_sq_le a b x).trans_lt ha
  exact lt_of_pow_lt_pow_left₀ 2 hε.le h2

/-- `∫_{(0,s]} ∂_rκ(r, w) bandT r x dr` (Bochner integral in `WN d`). -/
def vInt (x w : Rd d) (s : ℝ) : WN d := ∫ r in Ioc (0 : ℝ) s, kapD r w • bandT r x

theorem integrableOn_kapD_smul_bandT (x w : Rd d) (s : ℝ) :
    IntegrableOn (fun r => kapD r w • bandT r x) (Ioc 0 s) volume :=
  (((continuous_kapD_left w).smul (continuous_bandT_left x)).integrableOn_Icc).mono_set Ioc_subset_Icc_self

theorem inner_vInt (x w : Rd d) (s : ℝ) (g : WN d) :
    ⟪vInt x w s, g⟫ = ∫ r in Ioc (0 : ℝ) s, kapD r w * ⟪bandT r x, g⟫ := by
  rw [vInt, real_inner_comm, ← integral_inner (integrableOn_kapD_smul_bandT x w s)]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  show ⟪g, kapD r w • bandT r x⟫ = kapD r w * ⟪bandT r x, g⟫
  rw [real_inner_smul_right, real_inner_comm]

/-- The residual vector at `(s, y)`: `bandT s y − κ(s, y − x) bandT s x + ∫_{(0,s]} ∂_rκ(r, y − x) bandT r x dr` for
`s > 0` (and `0` for `s ≤ 0`). -/
def vPerp (x y : Rd d) (s : ℝ) : WN d :=
  if 0 < s then bandT s y - kap s (y - x) • bandT s x + vInt x (y - x) s else 0

/-- **Orthogonality** (blueprint §4.14 step 1): the residual vector is orthogonal to the whole radial line at `x`. -/
theorem inner_vPerp_bandT (x y : Rd d) (s u : ℝ) : ⟪vPerp x y s, bandT u x⟫ = 0 := by
  unfold vPerp
  split_ifs with hs
  · rcases le_or_gt u 0 with hu | hu
    · rw [ConformalDimension.Chaos.bandT_of_nonpos hu, inner_zero_right]
    rw [inner_add_left, inner_sub_left, real_inner_smul_left, inner_vInt, ConformalDimension.Chaos.inner_bandT,
      ConformalDimension.Chaos.inner_bandT, sub_self, ConformalDimension.Chaos.bandG_self (le_min hs.le hu.le)]
    have hI : (∫ r in Ioc (0 : ℝ) s, kapD r (y - x) * ⟪bandT r x, bandT u x⟫) =
        ∫ r in (0 : ℝ)..s, kapD r (y - x) * min r u := by
      rw [intervalIntegral.integral_of_le hs.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
      rw [ConformalDimension.Chaos.inner_bandT, sub_self,
        ConformalDimension.Chaos.bandG_self (le_min hr.1.le hu.le)]
    rw [hI]
    exact bandG_min_sub_add_integral (y - x) hs hu
  · exact inner_zero_left _

/-! ## Maps on the space of continuous band paths -/

/-- The radial path `u ↦ f(u, x)`, `u ≥ 0`. -/
def pathE (x : Rd d) (f : C(ℝ × Rd d, ℝ)) : C(ℝ≥0, ℝ) :=
  f.comp ⟨fun u : ℝ≥0 => ((u : ℝ), x), NNReal.continuous_coe.prodMk continuous_const⟩

/-- The orthogonal residual `f − radialProj x · f_·(x)`. -/
def perpE (x : Rd d) (f : C(ℝ × Rd d, ℝ)) : ℝ × Rd d → ℝ :=
  fun p => f p - radialProj x p.2 (fun u => f (u, x)) p.1

/-- Adding the radial projection of a path `b` (read at `u.toNNReal`). -/
def addRad (x : Rd d) (q : (ℝ × Rd d → ℝ) × C(ℝ≥0, ℝ)) : ℝ × Rd d → ℝ :=
  fun p => q.1 p + radialProj x p.2 (fun u => q.2 u.toNNReal) p.1

/-- The rooted field as a function of the root, the radial path and the band path. -/
def rootE (γ : ℝ) (q : Rd d × C(ℝ≥0, ℝ) × C(ℝ × Rd d, ℝ)) : ℝ × Rd d → ℝ :=
  fun p => rootBand γ q.1 (fun s y => q.2.2 (s, y)) (fun u => q.2.1 u.toNNReal) p.1 p.2

theorem measurable_radialProj {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {X : Z → Rd d} (hX : Continuous X) {c : Z → ℝ → ℝ} (hc : Continuous fun q : Z × ℝ => c q.1 q.2)
    (y : Rd d) (s : ℝ) : Measurable fun z => radialProj (X z) y (c z) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have e : (fun z => radialProj (X z) y (c z) s) = fun _ => 0 := funext fun z => radialProj_of_neg _ _ _ hs
    rw [e]; exact measurable_const
  · have e : (fun z => radialProj (X z) y (c z) 0) = fun z => bandKer 0 (y - X z) * c z 0 :=
      funext fun z => radialProj_zero _ _ _
    rw [e]
    have hg : Measurable fun z : Z => ((y - X z, (0 : ℝ)) : Rd d × ℝ) :=
      (measurable_const.sub hX.measurable).prodMk measurable_const
    have hb := (measurable_bandKer_uncurry (d := d)).comp hg
    have hc0 : Continuous fun z : Z => c z 0 := hc.comp (continuous_id.prodMk continuous_const)
    exact Measurable.mul (f := fun z : Z => bandKer (d := d) 0 (y - X z)) (g := fun z => c z 0) hb
      hc0.measurable
  · have e : (fun z => radialProj (X z) y (c z) s) =
        fun z => kap s (y - X z) * c z s - ∫ u in (0 : ℝ)..s, c z u * kapD u (y - X z) :=
      funext fun z => radialProj_of_pos _ _ _ hs
    rw [e]
    refine Continuous.measurable ?_
    have hk : Continuous fun q : Z × ℝ => kapD q.2 (y - X q.1) :=
      continuous_kapD.comp (continuous_snd.prodMk (continuous_const.sub (hX.comp continuous_fst)))
    have h1 : Continuous fun z : Z => kap s (y - X z) :=
      ConformalDimension.Field.continuous_kk.comp ((continuous_const.sub hX).const_smul (Real.exp s))
    have h2 : Continuous fun z : Z => c z s := hc.comp (continuous_id.prodMk continuous_const)
    have h3 : Continuous fun z : Z => ∫ u in (0 : ℝ)..s, c z u * kapD u (y - X z) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun z u => c z u * kapD u (y - X z)) (hc.mul hk) 0 s
    exact (h1.mul h2).sub h3

theorem continuous_eval_path (x : Rd d) :
    Continuous fun q : C(ℝ × Rd d, ℝ) × ℝ => q.1 (q.2, x) :=
  continuous_eval.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))

theorem continuous_eval_toNNReal : Continuous fun q : C(ℝ≥0, ℝ) × ℝ => q.1 q.2.toNNReal :=
  continuous_eval.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))

theorem measurable_pathE (x : Rd d) : Measurable (pathE (d := d) x) :=
  ContinuousMap.measurable_iff_eval.2 fun u => (continuous_eval_const (((u : ℝ), x) : ℝ × Rd d)).measurable

theorem measurable_perpE (x : Rd d) : Measurable (perpE (d := d) x) := by
  refine measurable_pi_iff.2 fun p => ?_
  exact (continuous_eval_const p).measurable.sub
    (measurable_radialProj continuous_const (c := fun (f : C(ℝ × Rd d, ℝ)) u => f (u, x))
      (continuous_eval_path x) p.2 p.1)

theorem measurable_addRad (x : Rd d) : Measurable (addRad (d := d) x) := by
  refine measurable_pi_iff.2 fun p => ?_
  exact ((measurable_pi_apply p).comp measurable_fst).add
    ((measurable_radialProj continuous_const (c := fun (b : C(ℝ≥0, ℝ)) u => b u.toNNReal)
      continuous_eval_toNNReal p.2 p.1).comp measurable_snd)

theorem measurable_rootE (γ : ℝ) : Measurable (rootE (d := d) γ) := by
  refine measurable_pi_iff.2 fun p => ?_
  have h1 : Continuous fun q : Rd d × C(ℝ≥0, ℝ) × C(ℝ × Rd d, ℝ) => q.2.2 (p.1, p.2) :=
    (continuous_eval_const (p.1, p.2)).comp (continuous_snd.comp continuous_snd)
  have h2 : Continuous fun q : Rd d × C(ℝ≥0, ℝ) × C(ℝ × Rd d, ℝ) => γ * bandG p.1 (p.2 - q.1) :=
    continuous_const.mul (ConformalDimension.Chaos.continuous_bandG.comp
      (continuous_const.prodMk (continuous_const.sub continuous_fst)))
  have hc : Continuous fun r : (Rd d × C(ℝ≥0, ℝ) × C(ℝ × Rd d, ℝ)) × ℝ =>
      r.1.2.1 r.2.toNNReal - r.1.2.2 (r.2, r.1.1) := by
    refine (continuous_eval_toNNReal.comp ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
      continuous_snd)).sub ?_
    exact continuous_eval.comp ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk
      (continuous_snd.prodMk (continuous_fst.comp continuous_fst)))
  exact (h1.measurable.add h2.measurable).add
    (measurable_radialProj continuous_fst (c := fun (q : Rd d × C(ℝ≥0, ℝ) × C(ℝ × Rd d, ℝ)) u =>
      q.2.1 u.toNNReal - q.2.2 (u, q.1)) hc p.2 p.1)

section Band

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The band path `(t, x) ↦ H_t(x)` as a random continuous function. -/
def bandE (P : Measure Ω) (W : WN d → Ω → ℝ) (ω : Ω) : C(ℝ × Rd d, ℝ) :=
  ⟨fun p => bandField P W p.1 p.2 ω, MinkowskiContent.Field.continuous_bandField ω⟩

theorem measurable_bandE (P : Measure Ω) (W : WN d → Ω → ℝ) : Measurable (bandE (d := d) P W) :=
  ContinuousMap.measurable_iff_eval.2 fun p => MinkowskiContent.Field.measurable_bandField p.1 p.2

theorem bandE_eq_addRad (P : Measure Ω) (W : WN d → Ω → ℝ) (x : Rd d) (ω : Ω) :
    (⇑(bandE P W ω) : ℝ × Rd d → ℝ) = addRad x (perpE x (bandE P W ω), pathE x (bandE P W ω)) := by
  funext p
  have hpath : (fun u : ℝ => pathE x (bandE P W ω) u.toNNReal) = fun u => bandE P W ω (u, x) := by
    funext u
    show bandField P W ((u.toNNReal : ℝ)) x ω = bandField P W u x ω
    rcases le_total u 0 with hu | hu
    · rw [Real.toNNReal_of_nonpos hu, NNReal.coe_zero, ConformalDimension.Chaos.bandField_of_nonpos le_rfl,
        ConformalDimension.Chaos.bandField_of_nonpos hu]
    · rw [Real.coe_toNNReal u hu]
  simp only [addRad, perpE, hpath, sub_add_cancel]

theorem rootE_eq (γ : ℝ) (x : Rd d) (b : C(ℝ≥0, ℝ)) (f : C(ℝ × Rd d, ℝ)) :
    rootE γ (x, b, f) = fun p => addRad x (perpE x f, b) p + γ * bandG p.1 (p.2 - x) := by
  funext p
  have hb : Continuous fun u : ℝ => b u.toNNReal := b.continuous.comp continuous_real_toNNReal
  have hf : Continuous fun u : ℝ => f (u, x) := f.continuous.comp (continuous_id.prodMk continuous_const)
  simp only [rootE, rootBand, addRad, perpE]
  rw [radialProj_sub x p.2 hb hf]
  ring

variable {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **The residual is a white-noise variable** (stochastic Fubini, `ConformalDimension.Field.wn_ae_integral_mul_eq`). -/
theorem ae_perpE_eq (hW : IsWhiteNoise P W) (x : Rd d) (p : ℝ × Rd d) :
    (fun ω => perpE x (bandE P W ω) p) =ᵐ[P] W (vPerp x p.2 p.1) := by
  obtain ⟨s, y⟩ := p
  have hH := ConformalDimension.Chaos.isBandField_bandField hW
  rcases le_or_gt s 0 with hs | hs
  · have hv : vPerp x y s = 0 := by simp [vPerp, not_lt.2 hs]
    simp only [hv]
    filter_upwards [ConformalDimension.Field.wn_ae_zero hW] with ω hω
    rw [hω, Pi.zero_apply]
    show bandField P W s y ω - radialProj x y (fun u => bandField P W u x ω) s = 0
    rcases hs.lt_or_eq with hs | rfl
    · rw [radialProj_of_neg _ _ _ hs, ConformalDimension.Chaos.bandField_of_nonpos hs.le, sub_zero]
    · rw [radialProj_zero, ConformalDimension.Chaos.bandField_of_nonpos le_rfl,
        ConformalDimension.Chaos.bandField_of_nonpos le_rfl, mul_zero, sub_zero]
  · have hYm : Measurable fun q : Ω × ℝ => bandField P W q.2 x q.1 :=
      hH.measurable_uncurry.comp ((measurable_snd.prodMk measurable_const).prodMk measurable_fst)
    have hψ : Integrable (fun r => kapD r (y - x)) (volume.restrict (Ioc (0 : ℝ) s)) :=
      ((continuous_kapD_left (y - x)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hψu : Integrable (fun r => kapD r (y - x) * ‖bandT r x‖ ^ 2) (volume.restrict (Ioc (0 : ℝ) s)) :=
      (((continuous_kapD_left (y - x)).mul ((continuous_bandT_left x).norm.pow 2)).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
    have hSF := ConformalDimension.Field.wn_ae_integral_mul_eq (ν := volume.restrict (Ioc (0 : ℝ) s)) hW
      (u := fun r => bandT r x) (Y := fun r ω => bandField P W r x ω) hYm (fun r => hH.ae_eq r x)
      (continuous_kapD_left (y - x)).measurable hψ hψu (V := vInt x (y - x) s)
      (fun g => (inner_vInt x (y - x) s g).symm)
    have hv : vPerp x y s = bandT s y - kap s (y - x) • bandT s x + vInt x (y - x) s := by
      simp only [vPerp, hs, ↓reduceIte]
    rw [hv]
    filter_upwards [hSF, hH.ae_eq s y, hH.ae_eq s x, hW.add_ae (bandT s y - kap s (y - x) • bandT s x)
      (vInt x (y - x) s), hW.sub_ae (bandT s y) (kap s (y - x) • bandT s x), hW.smul_ae (kap s (y - x))
      (bandT s x)] with ω h1 h2 h3 h4 h5 h6
    show bandField P W s y ω - radialProj x y (fun u => bandField P W u x ω) s = _
    rw [radialProj_of_pos _ _ _ hs, h4, h5, h6, ← h2, ← h3, ← h1, intervalIntegral.integral_of_le hs.le]
    have e : (∫ u in Ioc (0 : ℝ) s, bandField P W u x ω * kapD u (y - x)) =
        ∫ u in Ioc (0 : ℝ) s, kapD u (y - x) * bandField P W u x ω :=
      integral_congr_ae (Eventually.of_forall fun u => mul_comm _ _)
    rw [e]; ring

/-- **Residual and radial path are independent** (orthogonality ⇒ independence for white noise). -/
theorem indepFun_perpE_pathE (hW : IsWhiteNoise P W) (x : Rd d) :
    IndepFun (fun ω => perpE x (bandE P W ω)) (fun ω => pathE x (bandE P W ω)) P := by
  have hH := ConformalDimension.Chaos.isBandField_bandField hW
  have h1 := hW.indepFun_of_ae_eq (fun p : ℝ × Rd d => vPerp x p.2 p.1) (fun u : ℝ≥0 => bandT (u : ℝ) x)
    (fun p u => inner_vPerp_bandT x p.2 p.1 u) (X := fun p ω => perpE x (bandE P W ω) p)
    (Y := fun u ω => bandField P W (u : ℝ) x ω) (fun p => ae_perpE_eq hW x p) (fun u => hH.ae_eq u x)
  rw [IndepFun_iff_Indep] at h1 ⊢
  have hc : MeasurableSpace.comap (fun ω => pathE x (bandE P W ω)) (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) =
      MeasurableSpace.comap (fun ω (u : ℝ≥0) => bandField P W (u : ℝ) x ω) MeasurableSpace.pi := by
    rw [CriticalCase.Prob.contMap_measurableSpace_eq_comap_pi, MeasurableSpace.comap_comp]
    rfl
  rw [hc]
  exact h1

/-- **The radial path has the Wiener law** (MinkowskiContent F1). -/
theorem map_pathE (hW : IsWhiteNoise P W) (x : Rd d) :
    P.map (fun ω => pathE x (bandE P W ω)) = BouRabeeGwynne.realWienerLaw := by
  have e : (fun ω => pathE x (bandE P W ω)) = MinkowskiContent.Filtration.incrPath P W 0 x := by
    funext ω; ext u
    show bandField P W (u : ℝ) x ω = bandField P W (0 + u) x ω - bandField P W 0 x ω
    rw [zero_add, ConformalDimension.Chaos.bandField_of_nonpos le_rfl, sub_zero]
  rw [e]; exact MinkowskiContent.Filtration.map_incrPath hW le_rfl x

/-- **(★) Replacing the radial path** (blueprint §4.14 step 2): for measurable `Ψ ≥ 0` of the field and `h ≥ 0` of the
radial path, `E[h(B) Ψ(H)] = ∫ h(b) E[Ψ(H^⊥ + P^x b)] W(db)`. -/
theorem lintegral_mul_eq_wiener (hW : IsWhiteNoise P W) (x : Rd d) {Ψ : (ℝ × Rd d → ℝ) → ℝ≥0∞}
    (hΨ : Measurable Ψ) {h : C(ℝ≥0, ℝ) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ω, h (pathE x (bandE P W ω)) * Ψ (bandE P W ω) ∂P =
      ∫⁻ b, h b * ∫⁻ ω, Ψ (addRad x (perpE x (bandE P W ω), b)) ∂P ∂BouRabeeGwynne.realWienerLaw := by
  have := hW.isProbabilityMeasure
  have hFpm : Measurable fun ω => perpE x (bandE P W ω) := (measurable_perpE x).comp (measurable_bandE P W)
  have hBpm : Measurable fun ω => pathE x (bandE P W ω) := (measurable_pathE x).comp (measurable_bandE P W)
  set G : (ℝ × Rd d → ℝ) × C(ℝ≥0, ℝ) → ℝ≥0∞ := fun q => h q.2 * Ψ (addRad x q) with hG
  have hGm : Measurable G := (hh.comp measurable_snd).mul (hΨ.comp (measurable_addRad x))
  have hL : ∀ ω, h (pathE x (bandE P W ω)) * Ψ (bandE P W ω) =
      G (perpE x (bandE P W ω), pathE x (bandE P W ω)) := fun ω => by
    simp only [hG]; rw [← bandE_eq_addRad P W x ω]
  have hind := (indepFun_iff_map_prod_eq_prod_map_map hFpm.aemeasurable hBpm.aemeasurable).1
    (indepFun_perpE_pathE hW x)
  calc ∫⁻ ω, h (pathE x (bandE P W ω)) * Ψ (bandE P W ω) ∂P
      = ∫⁻ ω, G (perpE x (bandE P W ω), pathE x (bandE P W ω)) ∂P := lintegral_congr fun ω => hL ω
    _ = ∫⁻ q, G q ∂(P.map fun ω => (perpE x (bandE P W ω), pathE x (bandE P W ω))) :=
        (lintegral_map hGm (hFpm.prodMk hBpm)).symm
    _ = ∫⁻ q, G q ∂((P.map fun ω => perpE x (bandE P W ω)).prod BouRabeeGwynne.realWienerLaw) := by
        rw [hind, map_pathE hW x]
    _ = ∫⁻ b, ∫⁻ g, G (g, b) ∂(P.map fun ω => perpE x (bandE P W ω)) ∂BouRabeeGwynne.realWienerLaw :=
        lintegral_prod_symm _ hGm.aemeasurable
    _ = ∫⁻ b, ∫⁻ ω, G (perpE x (bandE P W ω), b) ∂P ∂BouRabeeGwynne.realWienerLaw := by
        refine lintegral_congr fun b => ?_
        exact lintegral_map (hGm.comp (measurable_id.prodMk measurable_const)) hFpm
    _ = _ := by
        refine lintegral_congr fun b => ?_
        simp only [hG]
        exact lintegral_const_mul _ ((hΨ.comp (measurable_addRad x)).comp (hFpm.prodMk measurable_const))

end Band

/-! ## The cutoff identity (blueprint §4.14 step 2) -/

section Cutoff

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

theorem coe_bandE (P : Measure Ω) (W : WN d → Ω → ℝ) (ω : Ω) :
    (⇑(bandE P W ω) : ℝ × Rd d → ℝ) = fun p => bandField P W p.1 p.2 ω := rfl

theorem measurable_coe_band : Measurable fun f : C(ℝ × Rd d, ℝ) => (f : ℝ × Rd d → ℝ) :=
  measurable_pi_iff.2 fun p => (continuous_eval_const p).measurable

/-- The countable form of `{f | ∀ s ∈ [0, t], 0 < L + γ s − f(s, x)}` (`MinkowskiContent.Filtration.forall_Icc_pos_iff`). -/
def aliveSet (γ L t : ℝ) (x : Rd d) : Set (ℝ × Rd d → ℝ) :=
  {f | ∃ n : ℕ, ∀ q : ℚ, 1 / ((n : ℝ) + 1) ≤ L + γ * max 0 (min (q : ℝ) t) - f (max 0 (min (q : ℝ) t), x)}

theorem measurableSet_aliveSet (γ L t : ℝ) (x : Rd d) : MeasurableSet (aliveSet γ L t x) := by
  have e : aliveSet γ L t x = ⋃ n : ℕ, ⋂ q : ℚ,
      {f : ℝ × Rd d → ℝ | 1 / ((n : ℝ) + 1) ≤ L + γ * max 0 (min (q : ℝ) t) - f (max 0 (min (q : ℝ) t), x)} := by
    ext f; simp only [aliveSet, mem_iUnion, mem_iInter, mem_ofPred_eq]
  rw [e]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun q =>
    measurableSet_le measurable_const (measurable_const.sub (measurable_pi_apply _))

theorem mem_aliveSet_iff {γ L t : ℝ} (ht : 0 ≤ t) {x : Rd d} {f : ℝ × Rd d → ℝ}
    (hf : Continuous fun s => f (s, x)) :
    f ∈ aliveSet γ L t x ↔ ∀ s ∈ Icc (0 : ℝ) t, 0 < L + γ * s - f (s, x) :=
  (MinkowskiContent.Filtration.forall_Icc_pos_iff (g := fun s => L + γ * s - f (s, x))
    ((continuous_const.add (continuous_const.mul continuous_id)).sub hf) ht).symm

/-- The barrier weight `1_{alive} (L + γ t − f(t, x))`. -/
def aliveWt (γ L t : ℝ) (x : Rd d) (f : ℝ × Rd d → ℝ) : ℝ≥0∞ :=
  (aliveSet γ L t x).indicator (fun f => ENNReal.ofReal (L + γ * t - f (t, x))) f

theorem measurable_aliveWt (γ L t : ℝ) (x : Rd d) : Measurable (aliveWt (d := d) γ L t x) :=
  (ENNReal.measurable_ofReal.comp (measurable_const.sub (measurable_pi_apply _))).indicator
    (measurableSet_aliveSet γ L t x)

theorem ofReal_barDens_eq {γ L : ℝ} (hγd : γ ^ 2 = 2 * d) {t : ℝ} (ht : 0 ≤ t) (x : Rd d) {F : ℝ → Rd d → ℝ}
    (hF : Continuous fun s => F s x) :
    ENNReal.ofReal (barDens d γ L F t x) =
      aliveWt γ L t x (fun p => F p.1 p.2) * ENNReal.ofReal (Real.exp (γ * F t x - γ ^ 2 * t / 2)) := by
  have hdt : (d : ℝ) * t = γ ^ 2 * t / 2 := by rw [hγd]; ring
  have hm := mem_aliveSet_iff (γ := γ) (L := L) ht (f := fun p => F p.1 p.2) hF
  unfold barDens aliveWt
  by_cases h : ∀ s ∈ Icc (0 : ℝ) t, 0 < L + γ * s - F s x
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), indicator_of_mem (hm.2 h), hdt]
    exact ENNReal.ofReal_mul (h t ⟨ht, le_rfl⟩).le
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), indicator_of_notMem (fun h' => h (hm.1 h')), ENNReal.ofReal_zero,
      zero_mul]

/-- **Gaussian tilt of the barrier density** (`MinkowskiContent.Coarse.lintegral_mul_tilt_bandField`). -/
theorem lintegral_barDens_mul_tilt (hW : IsWhiteNoise P W) {γ L : ℝ} (hγd : γ ^ 2 = 2 * d) {t : ℝ} (ht : 0 ≤ t)
    (x : Rd d) {Ψ : (ℝ × Rd d → ℝ) → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ ω, ENNReal.ofReal (barDens d γ L (bandPathFun P W ω) t x) * Ψ (bandE P W ω) ∂P =
      ∫⁻ ω, (aliveWt γ L t x * Ψ) (fun p => bandField P W p.1 p.2 ω + γ * bandG (min p.1 t) (p.2 - x)) ∂P := by
  rw [← MinkowskiContent.Coarse.lintegral_mul_tilt_bandField hW ht x γ ((measurable_aliveWt γ L t x).mul hΨ)]
  refine lintegral_congr fun ω => ?_
  have hc : Continuous fun s => bandPathFun P W ω s x :=
    (bandE P W ω).continuous.comp (continuous_id.prodMk continuous_const)
  rw [ofReal_barDens_eq hγd ht x hc, coe_bandE, Pi.mul_apply]
  ring

open Classical in
/-- `1_{alive}` of the tilted field is the Doob weight of the radial path. -/
theorem aliveWt_shift {γ L t : ℝ} (ht : 0 ≤ t) (x : Rd d) {f : ℝ × Rd d → ℝ}
    (hf : Continuous fun s => f (s, x)) :
    aliveWt γ L t x (fun p => f p + γ * bandG (min p.1 t) (p.2 - x)) =
      ENNReal.ofReal (L - f (t, x)) * (if ∀ s ∈ Icc (0 : ℝ) t, f (s, x) < L then 1 else 0) := by
  have hs : ∀ s ∈ Icc (0 : ℝ) t, f (s, x) + γ * bandG (min s t) (x - x) = f (s, x) + γ * s := fun s hs => by
    rw [min_eq_left hs.2, sub_self, ConformalDimension.Chaos.bandG_self hs.1]
  have hc : Continuous fun s => f (s, x) + γ * bandG (min s t) (x - x) :=
    hf.add (continuous_const.mul (ConformalDimension.Chaos.continuous_bandG.comp
      ((continuous_id.min continuous_const).prodMk continuous_const)))
  have hm := mem_aliveSet_iff (γ := γ) (L := L) ht (f := fun p => f p + γ * bandG (min p.1 t) (p.2 - x)) hc
  unfold aliveWt
  by_cases h : ∀ s ∈ Icc (0 : ℝ) t, f (s, x) < L
  · have hmem : (fun p => f p + γ * bandG (min p.1 t) (p.2 - x)) ∈ aliveSet γ L t x := by
      refine hm.2 fun s hs' => ?_
      show 0 < L + γ * s - (f (s, x) + γ * bandG (min s t) (x - x))
      rw [hs s hs']; linarith [h s hs']
    rw [indicator_of_mem hmem, ite_eq_left_of_eq_true _ _ (eq_true h), mul_one]
    show ENNReal.ofReal (L + γ * t - (f (t, x) + γ * bandG (min t t) (x - x))) = _
    rw [hs t ⟨ht, le_rfl⟩]
    congr 1; ring
  · have hmem : (fun p => f p + γ * bandG (min p.1 t) (p.2 - x)) ∉ aliveSet γ L t x := by
      intro hmem
      refine h fun s hs' => ?_
      have h1 : 0 < L + γ * s - (f (s, x) + γ * bandG (min s t) (x - x)) := hm.1 hmem s hs'
      rw [hs s hs'] at h1; linarith
    rw [indicator_of_notMem hmem, ite_eq_right_of_eq_false _ _ (eq_false h), mul_zero]

open Classical in
/-- The Doob weight `(L − b_t) 1{b < L on [0, t]}` of the radial path. -/
def doobWt (L : ℝ) (t : ℝ≥0) (b : C(ℝ≥0, ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (L - b t) * (if ∀ s ≤ t, b s < L then 1 else 0)

theorem measurableSet_below (L : ℝ) (t : ℝ≥0) : MeasurableSet {b : C(ℝ≥0, ℝ) | ∀ s ≤ t, b s < L} := by
  have e : {b : C(ℝ≥0, ℝ) | ∀ s ≤ t, b s < L} = {b : C(ℝ≥0, ℝ) | MapsTo b (Icc 0 t) (Iio L)} :=
    Set.ext fun b => ⟨fun h s hs => h s hs.2, fun h s hs => h ⟨s.zero_le_coe, hs⟩⟩
  rw [e]
  exact (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc isOpen_Iio).measurableSet

theorem measurable_doobWt (L : ℝ) (t : ℝ≥0) : Measurable (doobWt L t) := by
  classical
  exact (ENNReal.measurable_ofReal.comp (measurable_const.sub (continuous_eval_const t).measurable)).mul
    (Measurable.ite (measurableSet_below L t) measurable_const measurable_const)

theorem rootE_congr (γ : ℝ) (x : Rd d) {b b' : C(ℝ≥0, ℝ)} (f : C(ℝ × Rd d, ℝ)) {t : ℝ≥0}
    (hbb : ∀ s ≤ t, b s = b' s) {p : ℝ × Rd d} (hp : p.1 ≤ t) :
    rootE γ (x, b, f) p = rootE γ (x, b', f) p := by
  simp only [rootE, rootBand]
  congr 1
  rcases lt_or_ge p.1 0 with h | h
  · rw [radialProj_of_neg _ _ _ h, radialProj_of_neg _ _ _ h]
  · refine radialProj_congr _ _ h fun u hu => ?_
    rw [hbb u.toNNReal (Real.toNNReal_le_iff_le_coe.2 (hu.2.trans hp))]

theorem measurable_rootE_bandE (γ : ℝ) (P : Measure Ω) (W : WN d → Ω → ℝ) :
    Measurable fun q : Rd d × C(ℝ≥0, ℝ) × Ω => rootE γ (q.1, q.2.1, bandE P W q.2.2) :=
  (measurable_rootE γ).comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    ((measurable_bandE P W).comp (measurable_snd.comp measurable_snd))))

open Classical in
/-- **The cutoff identity** (blueprint §4.14 step 2, CD l. 1141–1156): for `Ψ ≥ 0` depending on scales `≤ t`,
`E[ν^L_t(x) Ψ(H)] = L ∫ E[Ψ(H rooted at x with radial path L − R)] dQ_L`. -/
theorem lintegral_barDens_mul_eq (hW : IsWhiteNoise P W) {γ : ℝ} (hγd : γ ^ 2 = 2 * d) {L : ℝ} (hL : 0 < L)
    {Q : Measure C(ℝ≥0, ℝ)} (hQ : CriticalCase.Prob.IsQL L Q) (t : ℝ≥0) (x : Rd d)
    {Ψ : (ℝ × Rd d → ℝ) → ℝ≥0∞} (hΨ : Measurable Ψ)
    (hΨt : ∀ f g : ℝ × Rd d → ℝ, (∀ p : ℝ × Rd d, p.1 ≤ t → f p = g p) → Ψ f = Ψ g) :
    ∫⁻ ω, ENNReal.ofReal (barDens d γ L (bandPathFun P W ω) t x) * Ψ (bandE P W ω) ∂P =
      ENNReal.ofReal L * ∫⁻ b, ∫⁻ ω, Ψ (rootE γ (x, b, bandE P W ω)) ∂P ∂Q := by
  have := hW.isProbabilityMeasure
  set Ψ' : (ℝ × Rd d → ℝ) → ℝ≥0∞ := fun f => Ψ (fun p => f p + γ * bandG p.1 (p.2 - x)) with hΨ'
  have hΨ'm : Measurable Ψ' :=
    hΨ.comp (measurable_pi_iff.2 fun p => (measurable_pi_apply p).add measurable_const)
  set ΦQ : C(ℝ≥0, ℝ) → ℝ≥0∞ := fun b => ∫⁻ ω, Ψ (rootE γ (x, b, bandE P W ω)) ∂P with hΦQ
  have hΦQm : Measurable ΦQ :=
    Measurable.lintegral_prod_right' (f := fun q : C(ℝ≥0, ℝ) × Ω => Ψ (rootE γ (x, q.1, bandE P W q.2)))
      (hΨ.comp ((measurable_rootE_bandE γ P W).comp (measurable_const.prodMk measurable_id)))
  have hΦQt : ∀ b b' : C(ℝ≥0, ℝ), (∀ s ≤ t, b s = b' s) → ΦQ b = ΦQ b' := fun b b' hbb =>
    lintegral_congr fun ω => hΨt _ _ fun p hp => rootE_congr γ x (bandE P W ω) hbb hp
  have h2 : ∀ ω, (aliveWt γ L t x * Ψ) (fun p => bandField P W p.1 p.2 ω + γ * bandG (min p.1 t) (p.2 - x)) =
      doobWt L t (pathE x (bandE P W ω)) * Ψ' (bandE P W ω) := by
    intro ω
    have hc : Continuous fun s => bandField P W s x ω :=
      (bandE P W ω).continuous.comp (continuous_id.prodMk continuous_const)
    rw [Pi.mul_apply, aliveWt_shift (γ := γ) (L := L) t.coe_nonneg x (f := fun p => bandField P W p.1 p.2 ω) hc]
    have hiff : (∀ s ∈ Icc (0 : ℝ) t, bandField P W s x ω < L) ↔ ∀ s ≤ t, pathE x (bandE P W ω) s < L := by
      constructor
      · intro h s hs; exact h s ⟨s.coe_nonneg, NNReal.coe_le_coe.2 hs⟩
      · intro h s hs
        have h' : bandField P W ((s.toNNReal : ℝ)) x ω < L := h s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hs.2)
        rwa [Real.coe_toNNReal s hs.1] at h'
    rw [doobWt]
    congr 1
    · exact congrArg₂ _ rfl (if_congr hiff rfl rfl)
    · exact hΨt _ _ fun p hp => by simp only [min_eq_left hp]; rfl
  calc ∫⁻ ω, ENNReal.ofReal (barDens d γ L (bandPathFun P W ω) t x) * Ψ (bandE P W ω) ∂P
      = ∫⁻ ω, doobWt L t (pathE x (bandE P W ω)) * Ψ' (bandE P W ω) ∂P := by
        rw [lintegral_barDens_mul_tilt hW hγd t.coe_nonneg x hΨ]; exact lintegral_congr h2
    _ = ∫⁻ b, doobWt L t b * ∫⁻ ω, Ψ' (addRad x (perpE x (bandE P W ω), b)) ∂P ∂BouRabeeGwynne.realWienerLaw :=
        lintegral_mul_eq_wiener hW x hΨ'm (measurable_doobWt L t)
    _ = ∫⁻ b, doobWt L t b * ΦQ b ∂BouRabeeGwynne.realWienerLaw := by
        refine lintegral_congr fun b => ?_
        congr 1
        refine lintegral_congr fun ω => ?_
        show Ψ (fun p => addRad x (perpE x (bandE P W ω), b) p + γ * bandG p.1 (p.2 - x)) = _
        rw [rootE_eq]
    _ = ENNReal.ofReal L * ∫⁻ b, ΦQ b ∂Q := by
        rw [hQ.2 t ΦQ hΦQm hΦQt, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun b => ?_
        have hsplit : ENNReal.ofReal (L - b t) = ENNReal.ofReal L * ENNReal.ofReal ((L - b t) / L) := by
          rw [← ENNReal.ofReal_mul hL.le]; congr 1; field_simp
        rw [doobWt, hsplit]; ring

end Cutoff

/-! ## The independent mark `U` -/

section Mark

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
variable {𝒰 : Type*} [MeasurableSpace 𝒰]

theorem comap_bandE (P : Measure Ω) (W : WN d → Ω → ℝ) :
    MeasurableSpace.comap (bandE (d := d) P W) inferInstance =
      ⨆ p : ℝ × Rd d, MeasurableSpace.comap (bandField P W p.1 p.2) inferInstance := by
  have h1 : (inferInstance : MeasurableSpace C(ℝ × Rd d, ℝ)) =
      ⨆ p : ℝ × Rd d, MeasurableSpace.comap (fun f : C(ℝ × Rd d, ℝ) => f p) inferInstance :=
    ContinuousMap.measurableSpace_eq_iSup_comap_eval
  rw [h1, MeasurableSpace.comap_iSup]
  refine iSup_congr fun p => ?_
  rw [MeasurableSpace.comap_comp]
  rfl

theorem indepFun_bandE {U : Ω → 𝒰}
    (hUind : Indep (MeasurableSpace.comap U inferInstance)
      (⨆ p : ℝ × Rd d, MeasurableSpace.comap (bandField P W p.1 p.2) inferInstance) P) :
    IndepFun U (bandE P W) P := by
  rw [IndepFun_iff_Indep, comap_bandE]; exact hUind

theorem lintegral_mul_indicator_of_indep {U : Ω → 𝒰} (hU : Measurable U) (hUi : IndepFun U (bandE P W) P)
    {G : C(ℝ × Rd d, ℝ) → ℝ≥0∞} (hG : Measurable G) {D : Set 𝒰} (hD : MeasurableSet D) :
    ∫⁻ ω, G (bandE P W ω) * D.indicator 1 (U ω) ∂P =
      (∫⁻ ω, G (bandE P W ω) ∂P) * ∫⁻ ω, D.indicator 1 (U ω) ∂P :=
  lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hG.comp (measurable_bandE P W))
    ((measurable_one.indicator hD).comp hU) (hUi.symm.comp hG (measurable_one.indicator hD))

/-- **Cutoff identity with an independent mark.** -/
theorem lintegral_barDens_mul_indicator_eq (hW : IsWhiteNoise P W) {γ : ℝ} (hγd : γ ^ 2 = 2 * d) {L : ℝ}
    (hL : 0 < L) {Q : Measure C(ℝ≥0, ℝ)} (hQ : CriticalCase.Prob.IsQL L Q) (t : ℝ≥0) (x : Rd d)
    {Ψ : (ℝ × Rd d → ℝ) → ℝ≥0∞} (hΨ : Measurable Ψ)
    (hΨt : ∀ f g : ℝ × Rd d → ℝ, (∀ p : ℝ × Rd d, p.1 ≤ t → f p = g p) → Ψ f = Ψ g)
    {U : Ω → 𝒰} (hU : Measurable U) (hUi : IndepFun U (bandE P W) P) {D : Set 𝒰} (hD : MeasurableSet D) :
    ∫⁻ ω, ENNReal.ofReal (barDens d γ L (bandPathFun P W ω) t x) * (Ψ (bandE P W ω) * D.indicator 1 (U ω)) ∂P =
      ENNReal.ofReal L * ∫⁻ b, ∫⁻ ω, Ψ (rootE γ (x, b, bandE P W ω)) * D.indicator 1 (U ω) ∂P ∂Q := by
  have := hW.isProbabilityMeasure
  set G : C(ℝ × Rd d, ℝ) → ℝ≥0∞ := fun g =>
    aliveWt γ L t x g * ENNReal.ofReal (Real.exp (γ * g ((t : ℝ), x) - γ ^ 2 * t / 2)) * Ψ g with hGdef
  have hGm : Measurable G :=
    (((measurable_aliveWt γ L t x).comp measurable_coe_band).mul (ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp ((measurable_const.mul (continuous_eval_const _).measurable).sub
        measurable_const)))).mul (hΨ.comp measurable_coe_band)
  have hG : ∀ ω, ENNReal.ofReal (barDens d γ L (bandPathFun P W ω) t x) * Ψ (bandE P W ω) = G (bandE P W ω) := by
    intro ω
    have hc : Continuous fun s => bandPathFun P W ω s x :=
      (bandE P W ω).continuous.comp (continuous_id.prodMk continuous_const)
    rw [ofReal_barDens_eq hγd t.coe_nonneg x hc]
    rfl
  have hRm : ∀ b : C(ℝ≥0, ℝ), Measurable fun g : C(ℝ × Rd d, ℝ) => Ψ (rootE γ (x, b, g)) := fun b =>
    hΨ.comp ((measurable_rootE γ).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  have hΦQm : Measurable fun b : C(ℝ≥0, ℝ) => ∫⁻ ω, Ψ (rootE γ (x, b, bandE P W ω)) ∂P :=
    Measurable.lintegral_prod_right' (f := fun q : C(ℝ≥0, ℝ) × Ω => Ψ (rootE γ (x, q.1, bandE P W q.2)))
      (hΨ.comp ((measurable_rootE_bandE γ P W).comp (measurable_const.prodMk measurable_id)))
  calc ∫⁻ ω, ENNReal.ofReal (barDens d γ L (bandPathFun P W ω) t x) * (Ψ (bandE P W ω) * D.indicator 1 (U ω)) ∂P
      = ∫⁻ ω, G (bandE P W ω) * D.indicator 1 (U ω) ∂P :=
        lintegral_congr fun ω => by rw [← mul_assoc, hG ω]
    _ = (∫⁻ ω, G (bandE P W ω) ∂P) * ∫⁻ ω, D.indicator 1 (U ω) ∂P :=
        lintegral_mul_indicator_of_indep hU hUi hGm hD
    _ = (ENNReal.ofReal L * ∫⁻ b, ∫⁻ ω, Ψ (rootE γ (x, b, bandE P W ω)) ∂P ∂Q) * ∫⁻ ω, D.indicator 1 (U ω) ∂P := by
        rw [← lintegral_barDens_mul_eq hW hγd hL hQ t x hΨ hΨt]
        exact congrArg₂ _ (lintegral_congr fun ω => (hG ω).symm) rfl
    _ = ENNReal.ofReal L * ∫⁻ b, ∫⁻ ω, Ψ (rootE γ (x, b, bandE P W ω)) * D.indicator 1 (U ω) ∂P ∂Q := by
        rw [mul_assoc, ← lintegral_mul_const _ hΦQm]
        congr 1
        refine lintegral_congr fun b => ?_
        exact (lintegral_mul_indicator_of_indep hU hUi (hRm b) hD).symm

end Mark

/-! ## Passage to the limit: Fatou along `t = n` and the mean identity -/

section Limit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
variable {𝒰 : Type*} [MeasurableSpace 𝒰]

theorem ofReal_integral_le_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hfi : Integrable f μ
  · rw [ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall hf)]
  · rw [integral_undef hfi, ENNReal.ofReal_zero]; exact zero_le

theorem measurable_lintegral_rootE (γ : ℝ) (P : Measure Ω) [SFinite P] (W : WN d → Ω → ℝ)
    (Q : Measure C(ℝ≥0, ℝ)) [SFinite Q] {U : Ω → 𝒰} (hU : Measurable U)
    {θ : (ℝ × Rd d → ℝ) × 𝒰 → ℝ≥0∞} (hθ : Measurable θ) :
    Measurable fun x : Rd d => ∫⁻ b, ∫⁻ ω, θ (rootE γ (x, b, bandE P W ω), U ω) ∂P ∂Q := by
  have h : Measurable fun q : Rd d × C(ℝ≥0, ℝ) × Ω => θ (rootE γ (q.1, q.2.1, bandE P W q.2.2), U q.2.2) :=
    hθ.comp ((measurable_rootE_bandE γ P W).prodMk (hU.comp (measurable_snd.comp measurable_snd)))
  have h1 : Measurable fun r : (Rd d × C(ℝ≥0, ℝ)) × Ω => θ (rootE γ (r.1.1, r.1.2, bandE P W r.2), U r.2) :=
    h.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact (h1.lintegral_prod_right' (ν := P)).lintegral_prod_right' (ν := Q)

/-- **Fatou bound** (step 3, `≤`): for `Ψ ≥ 0` depending on scales `≤ n₀` and `φ ∈ C_c^+`. -/
theorem lintegral_le_of_fatou (hW : IsWhiteNoise P W) {γ : ℝ} (hγd : γ ^ 2 = 2 * d) {L : ℝ} (hL : 0 < L)
    {Z : Ω → Measure (Rd d)} (hZ : ∀ᵐ ω ∂P, IsBarrierLimit d γ L (bandPathFun P W ω) (Z ω))
    {Q : Measure C(ℝ≥0, ℝ)} (hQ : CriticalCase.Prob.IsQL L Q)
    {U : Ω → 𝒰} (hU : Measurable U) (hUi : IndepFun U (bandE P W) P)
    {Ψ : (ℝ × Rd d → ℝ) → ℝ≥0∞} (hΨ : Measurable Ψ) (n₀ : ℕ)
    (hΨt : ∀ f g : ℝ × Rd d → ℝ, (∀ p : ℝ × Rd d, p.1 ≤ n₀ → f p = g p) → Ψ f = Ψ g)
    {D : Set 𝒰} (hD : MeasurableSet D) {φ : Rd d → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφ0 : ∀ x, 0 ≤ φ x) :
    ∫⁻ ω, (∫⁻ x, ENNReal.ofReal (φ x) ∂Z ω) * (Ψ (bandE P W ω) * D.indicator 1 (U ω)) ∂P ≤
      ENNReal.ofReal L * ∫⁻ x, ENNReal.ofReal (φ x) *
        ∫⁻ b, ∫⁻ ω, Ψ (rootE γ (x, b, bandE P W ω)) * D.indicator 1 (U ω) ∂P ∂Q := by
  have := hW.isProbabilityMeasure
  set Θ : Ω → ℝ≥0∞ := fun ω => Ψ (bandE P W ω) * D.indicator 1 (U ω) with hΘ
  have hΘm : Measurable Θ :=
    (hΨ.comp (measurable_coe_band.comp (measurable_bandE P W))).mul ((measurable_one.indicator hD).comp hU)
  set ρ : ℕ → Ω → Rd d → ℝ≥0∞ := fun n ω x =>
    ENNReal.ofReal (φ x) * ENNReal.ofReal (barDens d γ L (bandPathFun P W ω) n x) with hρ
  have hρm : ∀ n, Measurable fun q : Ω × Rd d => ρ n q.1 q.2 := fun n =>
    (ENNReal.measurable_ofReal.comp (hφ.measurable.comp measurable_snd)).mul (ENNReal.measurable_ofReal.comp
      ((measurable_barDens_bandPathFun_uncurry P W hγd L (Nat.cast_nonneg n)).comp measurable_swap))
  -- step 1: the vague limit, read along `t = n`
  have hstep1 : ∀ᵐ ω ∂P, (∫⁻ x, ENNReal.ofReal (φ x) ∂Z ω) * Θ ω ≤
      liminf (fun n : ℕ => (∫⁻ x, ρ n ω x) * Θ ω) atTop := by
    filter_upwards [hZ] with ω hω
    have hlf := hω.isLocallyFiniteMeasure
    have hint : Integrable φ (Z ω) := hφ.integrable_of_hasCompactSupport hφc
    have ht := ((ENNReal.continuous_ofReal.tendsto _).comp
      ((hω.tendsto hφ hφc).comp tendsto_natCast_atTop_atTop))
    have h1 : ∫⁻ x, ENNReal.ofReal (φ x) ∂Z ω ≤ liminf (fun n : ℕ => ∫⁻ x, ρ n ω x) atTop := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hφ0), ← ht.liminf_eq]
      refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
      refine (ofReal_integral_le_lintegral fun x => mul_nonneg (hφ0 x) (barDens_nonneg L (Nat.cast_nonneg n) x)).trans
        (le_of_eq (lintegral_congr fun x => ?_))
      exact ENNReal.ofReal_mul (hφ0 x)
    calc (∫⁻ x, ENNReal.ofReal (φ x) ∂Z ω) * Θ ω
        ≤ liminf (fun n : ℕ => ∫⁻ x, ρ n ω x) atTop * liminf (fun _ : ℕ => Θ ω) atTop := by
          rw [liminf_const]; gcongr
      _ ≤ liminf (fun n : ℕ => (∫⁻ x, ρ n ω x) * Θ ω) atTop := ENNReal.le_liminf_mul
  -- step 2: Tonelli and the cutoff identity at `t = n ≥ n₀`
  have hstep2 : ∀ n : ℕ, n₀ ≤ n → ∫⁻ ω, (∫⁻ x, ρ n ω x) * Θ ω ∂P =
      ENNReal.ofReal L * ∫⁻ x, ENNReal.ofReal (φ x) *
        ∫⁻ b, ∫⁻ ω, Ψ (rootE γ (x, b, bandE P W ω)) * D.indicator 1 (U ω) ∂P ∂Q := by
    intro n hn
    have hΨn : ∀ f g : ℝ × Rd d → ℝ, (∀ p : ℝ × Rd d, p.1 ≤ ((n : ℝ≥0) : ℝ) → f p = g p) → Ψ f = Ψ g :=
      fun f g h => hΨt f g fun p hp => h p (hp.trans (by rw [NNReal.coe_natCast]; exact_mod_cast hn))
    have hCI := fun x => lintegral_barDens_mul_indicator_eq hW hγd hL hQ (n : ℝ≥0) x hΨ hΨn hU hUi hD
    simp only [NNReal.coe_natCast] at hCI
    calc ∫⁻ ω, (∫⁻ x, ρ n ω x) * Θ ω ∂P = ∫⁻ ω, ∫⁻ x, ρ n ω x * Θ ω ∂volume ∂P :=
          lintegral_congr fun ω => (lintegral_mul_const _ ((hρm n).comp (measurable_const.prodMk measurable_id))).symm
      _ = ∫⁻ x, ∫⁻ ω, ρ n ω x * Θ ω ∂P ∂volume :=
          lintegral_lintegral_swap (((hρm n).mul (hΘm.comp measurable_fst)).aemeasurable)
      _ = ∫⁻ x, ENNReal.ofReal L * (ENNReal.ofReal (φ x) *
            ∫⁻ b, ∫⁻ ω, Ψ (rootE γ (x, b, bandE P W ω)) * D.indicator 1 (U ω) ∂P ∂Q) := by
          refine lintegral_congr fun x => ?_
          simp only [hρ, hΘ, mul_assoc]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hCI x]
          ring
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  calc ∫⁻ ω, (∫⁻ x, ENNReal.ofReal (φ x) ∂Z ω) * (Ψ (bandE P W ω) * D.indicator 1 (U ω)) ∂P
      ≤ ∫⁻ ω, liminf (fun n : ℕ => (∫⁻ x, ρ n ω x) * Θ ω) atTop ∂P := lintegral_mono_ae hstep1
    _ ≤ liminf (fun n : ℕ => ∫⁻ ω, (∫⁻ x, ρ n ω x) * Θ ω ∂P) atTop :=
        lintegral_liminf_le fun n => ((hρm n).lintegral_prod_right').mul hΘm
    _ = _ := by
        rw [liminf_congr (eventually_atTop.2 ⟨n₀, hstep2⟩), liminf_const]

theorem eq_of_le_of_add3 {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ≥0∞} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃)
    (h : a₁ + a₂ + a₃ = b₁ + b₂ + b₃) (hb : b₁ + b₂ + b₃ ≠ ⊤) : a₁ = b₁ := by
  refine le_antisymm h₁ ?_
  have hb23 : b₂ + b₃ ≠ ⊤ := fun h' => hb (by rw [add_assoc, h', add_top])
  have : b₁ + (b₂ + b₃) ≤ a₁ + (b₂ + b₃) := by
    calc b₁ + (b₂ + b₃) = a₁ + a₂ + a₃ := by rw [h, add_assoc]
      _ ≤ a₁ + (b₂ + b₃) := by rw [add_assoc]; gcongr
  exact (ENNReal.add_le_add_iff_right hb23).1 this

omit [MeasurableSpace 𝒰] in
theorem indicator_add3 (Cy : Set (ℝ × Rd d → ℝ)) (D : Set 𝒰) (f : ℝ × Rd d → ℝ) (u : 𝒰) :
    Cy.indicator (1 : (ℝ × Rd d → ℝ) → ℝ≥0∞) f * D.indicator 1 u + Cyᶜ.indicator 1 f * (univ : Set 𝒰).indicator 1 u +
      Cy.indicator 1 f * Dᶜ.indicator 1 u = 1 := by
  by_cases hf : f ∈ Cy <;> by_cases hu : u ∈ D <;> simp [hf, hu]

/-- **Equality for cylinder events** (step 3, complement argument): the three Fatou bounds for `(C, D)`, `(Cᶜ, 𝒰)`,
`(C, Dᶜ)` add up to the mean identity, which is finite, so each is an equality. -/
theorem lintegral_eq_of_fatou (hW : IsWhiteNoise P W) {γ : ℝ} (hγd : γ ^ 2 = 2 * d) {L : ℝ} (hL : 0 < L)
    {Z : Ω → Measure (Rd d)} (hZm : Measurable Z) (hZ : ∀ᵐ ω ∂P, IsBarrierLimit d γ L (bandPathFun P W ω) (Z ω))
    (hmean : P.bind Z = ENNReal.ofReal L • volume)
    {Q : Measure C(ℝ≥0, ℝ)} (hQ : CriticalCase.Prob.IsQL L Q)
    {U : Ω → 𝒰} (hU : Measurable U) (hUi : IndepFun U (bandE P W) P)
    {Cy : Set (ℝ × Rd d → ℝ)} (hCy : MeasurableSet Cy) (n₀ : ℕ)
    (hCyt : ∀ f g : ℝ × Rd d → ℝ, (∀ p : ℝ × Rd d, p.1 ≤ n₀ → f p = g p) → (f ∈ Cy ↔ g ∈ Cy))
    {D : Set 𝒰} (hD : MeasurableSet D) {φ : Rd d → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφ0 : ∀ x, 0 ≤ φ x) :
    ∫⁻ ω, (∫⁻ x, ENNReal.ofReal (φ x) ∂Z ω) * (Cy.indicator 1 (bandE P W ω) * D.indicator 1 (U ω)) ∂P =
      ENNReal.ofReal L * ∫⁻ x, ENNReal.ofReal (φ x) *
        ∫⁻ b, ∫⁻ ω, Cy.indicator 1 (rootE γ (x, b, bandE P W ω)) * D.indicator 1 (U ω) ∂P ∂Q := by
  have := hW.isProbabilityMeasure
  have := hQ.1
  have hφm : Measurable fun x => ENNReal.ofReal (φ x) := ENNReal.measurable_ofReal.comp hφ.measurable
  have hI : Measurable fun ω => ∫⁻ x, ENNReal.ofReal (φ x) ∂Z ω := (Measure.measurable_lintegral hφm).comp hZm
  have hind : ∀ {C : Set (ℝ × Rd d → ℝ)}, MeasurableSet C → Measurable (C.indicator (1 : (ℝ × Rd d → ℝ) → ℝ≥0∞)) :=
    fun hC => measurable_one.indicator hC
  have hCyc : ∀ f g : ℝ × Rd d → ℝ, (∀ p : ℝ × Rd d, p.1 ≤ n₀ → f p = g p) →
      Cy.indicator (1 : (ℝ × Rd d → ℝ) → ℝ≥0∞) f = Cy.indicator 1 g := fun f g h => by
    by_cases hf : f ∈ Cy
    · have hg := (hCyt f g h).1 hf; simp [hf, hg]
    · have hg : g ∉ Cy := fun hg => hf ((hCyt f g h).2 hg); simp [hf, hg]
  have hCycc : ∀ f g : ℝ × Rd d → ℝ, (∀ p : ℝ × Rd d, p.1 ≤ n₀ → f p = g p) →
      Cyᶜ.indicator (1 : (ℝ × Rd d → ℝ) → ℝ≥0∞) f = Cyᶜ.indicator 1 g := fun f g h => by
    by_cases hf : f ∈ Cy
    · have hg := (hCyt f g h).1 hf; simp [hf, hg]
    · have hg : g ∉ Cy := fun hg => hf ((hCyt f g h).2 hg); simp [hf, hg]
  have h1 := lintegral_le_of_fatou hW hγd hL hZ hQ hU hUi (hind hCy) n₀ hCyc hD hφ hφc hφ0
  have h2 := lintegral_le_of_fatou hW hγd hL hZ hQ hU hUi (hind hCy.compl) n₀ hCycc MeasurableSet.univ hφ hφc hφ0
  have h3 := lintegral_le_of_fatou hW hγd hL hZ hQ hU hUi (hind hCy) n₀ hCyc hD.compl hφ hφc hφ0
  -- the totals
  have hθm : ∀ {C : Set (ℝ × Rd d → ℝ)} {E : Set 𝒰}, MeasurableSet C → MeasurableSet E →
      Measurable fun q : (ℝ × Rd d → ℝ) × 𝒰 => C.indicator (1 : (ℝ × Rd d → ℝ) → ℝ≥0∞) q.1 * E.indicator 1 q.2 :=
    fun hC hE => ((hind hC).comp measurable_fst).mul ((measurable_one.indicator hE).comp measurable_snd)
  have hLm : ∀ {C : Set (ℝ × Rd d → ℝ)} {E : Set 𝒰}, MeasurableSet C → MeasurableSet E →
      Measurable fun ω => (∫⁻ x, ENNReal.ofReal (φ x) ∂Z ω) * (C.indicator 1 (bandE P W ω) * E.indicator 1 (U ω)) :=
    fun hC hE => hI.mul ((hθm hC hE).comp ((measurable_coe_band.comp (measurable_bandE P W)).prodMk hU))
  have hRm : ∀ {C : Set (ℝ × Rd d → ℝ)} {E : Set 𝒰}, MeasurableSet C → MeasurableSet E →
      Measurable fun x => ENNReal.ofReal (φ x) *
        ∫⁻ b, ∫⁻ ω, C.indicator 1 (rootE γ (x, b, bandE P W ω)) * E.indicator 1 (U ω) ∂P ∂Q :=
    fun hC hE => hφm.mul (measurable_lintegral_rootE γ P W Q hU (hθm hC hE))
  have hsumL : ∫⁻ ω, (∫⁻ x, ENNReal.ofReal (φ x) ∂Z ω) * (Cy.indicator 1 (bandE P W ω) * D.indicator 1 (U ω)) ∂P +
      ∫⁻ ω, (∫⁻ x, ENNReal.ofReal (φ x) ∂Z ω) * (Cyᶜ.indicator 1 (bandE P W ω) * univ.indicator 1 (U ω)) ∂P +
      ∫⁻ ω, (∫⁻ x, ENNReal.ofReal (φ x) ∂Z ω) * (Cy.indicator 1 (bandE P W ω) * Dᶜ.indicator 1 (U ω)) ∂P =
      ENNReal.ofReal L * ∫⁻ x, ENNReal.ofReal (φ x) := by
    rw [← lintegral_add_left (hLm hCy hD), ← lintegral_add_right _ (hLm hCy hD.compl)]
    have e : ∀ ω, (∫⁻ x, ENNReal.ofReal (φ x) ∂Z ω) * (Cy.indicator 1 (bandE P W ω) * D.indicator 1 (U ω)) +
        (∫⁻ x, ENNReal.ofReal (φ x) ∂Z ω) * (Cyᶜ.indicator 1 (bandE P W ω) * univ.indicator 1 (U ω)) +
        (∫⁻ x, ENNReal.ofReal (φ x) ∂Z ω) * (Cy.indicator 1 (bandE P W ω) * Dᶜ.indicator 1 (U ω)) =
        ∫⁻ x, ENNReal.ofReal (φ x) ∂Z ω := fun ω => by
      rw [← mul_add, ← mul_add, indicator_add3, mul_one]
    rw [lintegral_congr e, ← Measure.lintegral_bind hZm.aemeasurable hφm.aemeasurable, hmean, lintegral_smul_measure,
      smul_eq_mul]
  have hsumR : (ENNReal.ofReal L * ∫⁻ x, ENNReal.ofReal (φ x) *
        ∫⁻ b, ∫⁻ ω, Cy.indicator 1 (rootE γ (x, b, bandE P W ω)) * D.indicator 1 (U ω) ∂P ∂Q) +
      (ENNReal.ofReal L * ∫⁻ x, ENNReal.ofReal (φ x) *
        ∫⁻ b, ∫⁻ ω, Cyᶜ.indicator 1 (rootE γ (x, b, bandE P W ω)) * univ.indicator 1 (U ω) ∂P ∂Q) +
      (ENNReal.ofReal L * ∫⁻ x, ENNReal.ofReal (φ x) *
        ∫⁻ b, ∫⁻ ω, Cy.indicator 1 (rootE γ (x, b, bandE P W ω)) * Dᶜ.indicator 1 (U ω) ∂P ∂Q) =
      ENNReal.ofReal L * ∫⁻ x, ENNReal.ofReal (φ x) := by
    rw [← mul_add, ← mul_add, ← lintegral_add_left (hRm hCy hD), ← lintegral_add_right _ (hRm hCy hD.compl)]
    congr 1
    refine lintegral_congr fun x => ?_
    rw [← mul_add, ← mul_add]
    conv_rhs => rw [← mul_one (ENNReal.ofReal (φ x))]
    congr 1
    have hm3 : ∀ {C : Set (ℝ × Rd d → ℝ)} {E : Set 𝒰}, MeasurableSet C → MeasurableSet E →
        Measurable fun q : C(ℝ≥0, ℝ) × Ω => C.indicator (1 : (ℝ × Rd d → ℝ) → ℝ≥0∞) (rootE γ (x, q.1, bandE P W q.2)) *
          E.indicator 1 (U q.2) := fun hC hE =>
      (hθm hC hE).comp (((measurable_rootE_bandE γ P W).comp (measurable_const.prodMk measurable_id)).prodMk
        (hU.comp measurable_snd))
    rw [← lintegral_add_left ((hm3 hCy hD).lintegral_prod_right'),
      ← lintegral_add_right _ ((hm3 hCy hD.compl).lintegral_prod_right')]
    have hm4 : ∀ {C : Set (ℝ × Rd d → ℝ)} {E : Set 𝒰}, MeasurableSet C → MeasurableSet E → ∀ b : C(ℝ≥0, ℝ),
        Measurable fun ω => C.indicator (1 : (ℝ × Rd d → ℝ) → ℝ≥0∞) (rootE γ (x, b, bandE P W ω)) *
          E.indicator 1 (U ω) := fun hC hE b => (hm3 hC hE).comp (measurable_const.prodMk measurable_id)
    have e : ∀ b : C(ℝ≥0, ℝ),
        ∫⁻ ω, Cy.indicator 1 (rootE γ (x, b, bandE P W ω)) * D.indicator 1 (U ω) ∂P +
          ∫⁻ ω, Cyᶜ.indicator 1 (rootE γ (x, b, bandE P W ω)) * univ.indicator 1 (U ω) ∂P +
          ∫⁻ ω, Cy.indicator 1 (rootE γ (x, b, bandE P W ω)) * Dᶜ.indicator 1 (U ω) ∂P = 1 := fun b => by
      rw [← lintegral_add_left (hm4 hCy hD b), ← lintegral_add_right _ (hm4 hCy hD.compl b)]
      simp only [indicator_add3, lintegral_const, measure_univ, one_mul]
    simp only [e, lintegral_const, measure_univ, one_mul]
  have hfin : ENNReal.ofReal L * ∫⁻ x, ENNReal.ofReal (φ x) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hφ.integrable_of_hasCompactSupport hφc).lintegral_lt_top.ne
  exact eq_of_le_of_add3 h1 h2 h3 (hsumL.trans hsumR.symm) (by rw [hsumR]; exact hfin)

end Limit

/-! ## Identification of the measures `A ↦ E[Z(A) 1_C 1_D]` -/

section Ident

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
variable {𝒰 : Type*} [MeasurableSpace 𝒰]

theorem isLocallyFiniteMeasure_smul_volume (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    IsLocallyFiniteMeasure (c • (volume : Measure (Rd d))) :=
  ⟨fun x => ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, by
    rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc.lt_top measure_ball_lt_top⟩⟩

omit [MeasurableSpace 𝒰] in
theorem indicator_mul_le_one (Cy : Set (ℝ × Rd d → ℝ)) (D : Set 𝒰) (f : ℝ × Rd d → ℝ) (u : 𝒰) :
    Cy.indicator (1 : (ℝ × Rd d → ℝ) → ℝ≥0∞) f * D.indicator 1 u ≤ 1 := by
  by_cases hf : f ∈ Cy <;> by_cases hu : u ∈ D <;> simp [hf, hu]

/-- **The `C_c` identity determines the measure** (Riesz uniqueness,
`MeasureTheory.Measure.ext_of_integral_eq_on_compactlySupported_nnreal`). -/
theorem bind_withDensity_eq (hW : IsWhiteNoise P W) {γ : ℝ} (hγd : γ ^ 2 = 2 * d) {L : ℝ} (hL : 0 < L)
    {Z : Ω → Measure (Rd d)} (hZm : Measurable Z) (hZ : ∀ᵐ ω ∂P, IsBarrierLimit d γ L (bandPathFun P W ω) (Z ω))
    (hmean : P.bind Z = ENNReal.ofReal L • volume)
    {Q : Measure C(ℝ≥0, ℝ)} (hQ : CriticalCase.Prob.IsQL L Q)
    {U : Ω → 𝒰} (hU : Measurable U) (hUi : IndepFun U (bandE P W) P)
    {Cy : Set (ℝ × Rd d → ℝ)} (hCy : MeasurableSet Cy) (n₀ : ℕ)
    (hCyt : ∀ f g : ℝ × Rd d → ℝ, (∀ p : ℝ × Rd d, p.1 ≤ n₀ → f p = g p) → (f ∈ Cy ↔ g ∈ Cy))
    {D : Set 𝒰} (hD : MeasurableSet D) :
    (P.withDensity fun ω => Cy.indicator 1 (bandE P W ω) * D.indicator 1 (U ω)).bind Z =
      volume.withDensity fun x => ENNReal.ofReal L *
        ∫⁻ b, ∫⁻ ω, Cy.indicator 1 (rootE γ (x, b, bandE P W ω)) * D.indicator 1 (U ω) ∂P ∂Q := by
  have := hW.isProbabilityMeasure
  have := hQ.1
  set Θ : Ω → ℝ≥0∞ := fun ω => Cy.indicator 1 (bandE P W ω) * D.indicator 1 (U ω) with hΘ
  have hΘm : Measurable Θ := ((measurable_one.indicator hCy).comp (measurable_coe_band.comp (measurable_bandE P W))).mul
    ((measurable_one.indicator hD).comp hU)
  set ρ' : Rd d → ℝ≥0∞ := fun x =>
    ∫⁻ b, ∫⁻ ω, Cy.indicator 1 (rootE γ (x, b, bandE P W ω)) * D.indicator 1 (U ω) ∂P ∂Q with hρ'
  have hρ'm : Measurable ρ' := measurable_lintegral_rootE γ P W Q hU
    (θ := fun q => Cy.indicator (1 : (ℝ × Rd d → ℝ) → ℝ≥0∞) q.1 * D.indicator 1 q.2)
    (((measurable_one.indicator hCy).comp measurable_fst).mul ((measurable_one.indicator hD).comp measurable_snd))
  have hρ'1 : ∀ x, ρ' x ≤ 1 := fun x => by
    calc ρ' x ≤ ∫⁻ b, ∫⁻ ω, (1 : ℝ≥0∞) ∂P ∂Q :=
          lintegral_mono fun b => lintegral_mono fun ω => indicator_mul_le_one Cy D _ _
      _ = 1 := by simp
  have hloc := isLocallyFiniteMeasure_smul_volume (d := d) (ENNReal.ofReal L) ENNReal.ofReal_ne_top
  have hleL : (P.withDensity Θ).bind Z ≤ ENNReal.ofReal L • volume := by
    rw [← hmean, Measure.le_iff]
    intro s hs
    have hZs : Measurable fun ω => Z ω s := (Measure.measurable_coe hs).comp hZm
    rw [Measure.bind_apply hs hZm.aemeasurable, Measure.bind_apply hs hZm.aemeasurable,
      lintegral_withDensity_eq_lintegral_mul _ hΘm hZs]
    refine lintegral_mono fun ω => ?_
    simp only [Pi.mul_apply]
    calc Θ ω * Z ω s ≤ 1 * Z ω s := by gcongr; exact indicator_mul_le_one Cy D _ _
      _ = Z ω s := one_mul _
  have hleR : volume.withDensity (fun x => ENNReal.ofReal L * ρ' x) ≤ ENNReal.ofReal L • volume := by
    rw [Measure.le_iff]
    intro s hs
    rw [withDensity_apply _ hs, Measure.smul_apply, smul_eq_mul, ← setLIntegral_const]
    refine lintegral_mono fun x => ?_
    calc ENNReal.ofReal L * ρ' x ≤ ENNReal.ofReal L * 1 := by gcongr; exact hρ'1 x
      _ = ENNReal.ofReal L := mul_one _
  have := Measure.isLocallyFiniteMeasure_of_le hleL
  have := Measure.isLocallyFiniteMeasure_of_le hleR
  refine Measure.ext_of_integral_eq_on_compactlySupported_nnreal fun f => ?_
  have hφ : Continuous fun x => (f x : ℝ) := NNReal.continuous_coe.comp f.continuous
  have hφc : HasCompactSupport fun x => (f x : ℝ) := f.hasCompactSupport.comp_left NNReal.coe_zero
  have hφ0 : ∀ x, 0 ≤ (f x : ℝ) := fun x => (f x).2
  have hφm : Measurable fun x => ENNReal.ofReal (f x : ℝ) := ENNReal.measurable_ofReal.comp hφ.measurable
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hφ0) hφ.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hφ0) hφ.aestronglyMeasurable]
  congr 1
  have hI : Measurable fun ω => ∫⁻ x, ENNReal.ofReal (f x : ℝ) ∂Z ω := (Measure.measurable_lintegral hφm).comp hZm
  have hdm : Measurable fun x => ENNReal.ofReal L *
      ∫⁻ b, ∫⁻ ω, Cy.indicator 1 (rootE γ (x, b, bandE P W ω)) * D.indicator 1 (U ω) ∂P ∂Q :=
    measurable_const.mul hρ'm
  rw [Measure.lintegral_bind hZm.aemeasurable hφm.aemeasurable, lintegral_withDensity_eq_lintegral_mul _ hΘm hI,
    lintegral_withDensity_eq_lintegral_mul _ hdm hφm]
  have hF := lintegral_eq_of_fatou hW hγd hL hZm hZ hmean hQ hU hUi hCy n₀ hCyt hD hφ hφc hφ0
  simp only [Pi.mul_apply]
  rw [lintegral_congr fun ω => mul_comm (Θ ω) _, hF, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  ring

end Ident

/-! ## An s-finite version of the kernel `ω ↦ Z ω` -/

section Kernel

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The `g`-mass of `Z ω`. -/
def zMass (Z : Ω → Measure (Rd d)) (g : Rd d → ℝ≥0) (ω : Ω) : ℝ≥0∞ := ∫⁻ x, g x ∂Z ω

theorem measurable_zMass {Z : Ω → Measure (Rd d)} (hZm : Measurable Z) {g : Rd d → ℝ≥0} (hg : Measurable g) :
    Measurable (zMass Z g) :=
  (Measure.measurable_lintegral (measurable_coe_nnreal_ennreal.comp hg)).comp hZm

/-- The finite kernel `ω ↦ (1 + ∫ g dZ_ω)⁻¹ g · Z ω`. -/
def zFin (Z : Ω → Measure (Rd d)) (hZm : Measurable Z) (g : Rd d → ℝ≥0) (hg : Measurable g) : Kernel Ω (Rd d) where
  toFun ω := (Z ω).withDensity fun x => (1 + zMass Z g ω)⁻¹ * g x
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have hgm : Measurable fun x => (g x : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp hg
    have e : ∀ ω, (Z ω).withDensity (fun x => (1 + zMass Z g ω)⁻¹ * g x) s =
        (1 + zMass Z g ω)⁻¹ * ∫⁻ x, s.indicator (fun x => (g x : ℝ≥0∞)) x ∂Z ω := fun ω => by
      rw [withDensity_apply _ hs, lintegral_const_mul _ hgm, lintegral_indicator hs]
    simp only [e]
    exact ((measurable_zMass hZm hg).const_add 1).inv.mul ((Measure.measurable_lintegral (hgm.indicator hs)).comp hZm)

instance isFiniteKernel_zFin {Z : Ω → Measure (Rd d)} {hZm : Measurable Z} {g : Rd d → ℝ≥0} {hg : Measurable g} :
    IsFiniteKernel (zFin Z hZm g hg) := by
  refine ⟨⟨1, ENNReal.one_lt_top, fun ω => ?_⟩⟩
  have hgm : Measurable fun x => (g x : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp hg
  show (Z ω).withDensity (fun x => (1 + zMass Z g ω)⁻¹ * g x) univ ≤ 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_const_mul _ hgm]
  change (1 + zMass Z g ω)⁻¹ * zMass Z g ω ≤ 1
  by_cases hM : zMass Z g ω = ⊤
  · rw [hM]; simp
  · rw [ENNReal.inv_mul_le_iff (by simp) (by simp [hM]), mul_one]; exact le_add_self

/-- The inverse density `(1 + ∫ g dZ_ω) / g` (set to `0` where `∫ g dZ_ω = ∞`). -/
def zDens (Z : Ω → Measure (Rd d)) (g : Rd d → ℝ≥0) (ω : Ω) (x : Rd d) : ℝ≥0∞ :=
  if zMass Z g ω = ⊤ then 0 else (1 + zMass Z g ω) * (g x : ℝ≥0∞)⁻¹

theorem measurable_zDens {Z : Ω → Measure (Rd d)} (hZm : Measurable Z) {g : Rd d → ℝ≥0} (hg : Measurable g) :
    Measurable (Function.uncurry (zDens Z g)) := by
  have hM := measurable_zMass hZm hg
  show Measurable fun p : Ω × Rd d => if zMass Z g p.1 = ⊤ then 0 else (1 + zMass Z g p.1) * (g p.2 : ℝ≥0∞)⁻¹
  exact Measurable.ite (measurableSet_eq_fun (hM.comp measurable_fst) measurable_const) measurable_const
    (((hM.comp measurable_fst).const_add 1).mul ((measurable_coe_nnreal_ennreal.comp hg).comp measurable_snd).inv)

omit [MeasurableSpace Ω] in
theorem zDens_ne_top {Z : Ω → Measure (Rd d)} {g : Rd d → ℝ≥0} (hg0 : ∀ x, 0 < g x) (ω : Ω) (x : Rd d) :
    zDens Z g ω x ≠ ⊤ := by
  unfold zDens
  split_ifs with h
  · exact ENNReal.zero_ne_top
  · exact ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, h⟩)
      (ENNReal.inv_ne_top.2 (ENNReal.coe_ne_zero.2 (hg0 x).ne'))

/-- The s-finite modification of `ω ↦ Z ω`. -/
def zTil (Z : Ω → Measure (Rd d)) (hZm : Measurable Z) (g : Rd d → ℝ≥0) (hg : Measurable g) : Kernel Ω (Rd d) :=
  Kernel.withDensity (zFin Z hZm g hg) (zDens Z g)

theorem isSFiniteKernel_zTil {Z : Ω → Measure (Rd d)} {hZm : Measurable Z} {g : Rd d → ℝ≥0} {hg : Measurable g}
    (hg0 : ∀ x, 0 < g x) : IsSFiniteKernel (zTil Z hZm g hg) :=
  Kernel.IsSFiniteKernel.withDensity _ fun ω x => zDens_ne_top hg0 ω x

theorem zTil_apply {Z : Ω → Measure (Rd d)} {hZm : Measurable Z} {g : Rd d → ℝ≥0} {hg : Measurable g}
    (hg0 : ∀ x, 0 < g x) {ω : Ω} (hω : zMass Z g ω ≠ ⊤) : zTil Z hZm g hg ω = Z ω := by
  have hgm : Measurable fun x => (g x : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp hg
  have hfm : Measurable fun x => (1 + zMass Z g ω)⁻¹ * (g x : ℝ≥0∞) := measurable_const.mul hgm
  have hzm : Measurable (zDens Z g ω) := (measurable_zDens hZm hg).comp (measurable_const.prodMk measurable_id)
  rw [zTil, Kernel.withDensity_apply _ (measurable_zDens hZm hg)]
  show ((Z ω).withDensity fun x => (1 + zMass Z g ω)⁻¹ * g x).withDensity (zDens Z g ω) = Z ω
  rw [← withDensity_mul _ hfm hzm]
  conv_rhs => rw [← withDensity_one (μ := Z ω)]
  congr 1
  funext x
  have h1 : (1 + zMass Z g ω) ≠ 0 := by simp
  have h2 : (1 + zMass Z g ω) ≠ ⊤ := by simp [hω]
  have h3 : (g x : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (hg0 x).ne'
  simp only [Pi.mul_apply, Pi.one_apply, zDens, hω, ite_false]
  calc (1 + zMass Z g ω)⁻¹ * g x * ((1 + zMass Z g ω) * (g x : ℝ≥0∞)⁻¹)
      = ((1 + zMass Z g ω)⁻¹ * (1 + zMass Z g ω)) * ((g x : ℝ≥0∞) * (g x : ℝ≥0∞)⁻¹) := by ring
    _ = 1 := by rw [ENNReal.inv_mul_cancel h1 h2, ENNReal.mul_inv_cancel h3 ENNReal.coe_ne_top, one_mul]

end Kernel

/-! ## Cylinder events and the generating π-system -/

section Cyl

variable {𝒰 : Type*} [MeasurableSpace 𝒰]

/-- Measurable events of the band field that depend on scales `≤ n` for some `n`. -/
def bandCyl : Set (Set (ℝ × Rd d → ℝ)) :=
  {C | MeasurableSet C ∧ ∃ n : ℕ, ∀ f g : ℝ × Rd d → ℝ, (∀ p : ℝ × Rd d, p.1 ≤ n → f p = g p) → (f ∈ C ↔ g ∈ C)}

theorem isPiSystem_bandCyl : IsPiSystem (bandCyl (d := d)) := by
  rintro s ⟨hs, n, hn⟩ t ⟨ht, m, hm⟩ -
  refine ⟨hs.inter ht, max n m, fun f g h => ?_⟩
  have hn' := hn f g fun p hp => h p (hp.trans (by exact_mod_cast le_max_left n m))
  have hm' := hm f g fun p hp => h p (hp.trans (by exact_mod_cast le_max_right n m))
  exact and_congr hn' hm'

theorem univ_mem_bandCyl : (univ : Set (ℝ × Rd d → ℝ)) ∈ bandCyl := ⟨MeasurableSet.univ, 0, fun _ _ _ => Iff.rfl⟩

theorem isCountablySpanning_bandCyl : IsCountablySpanning (bandCyl (d := d)) :=
  ⟨fun _ => univ, fun _ => univ_mem_bandCyl, iUnion_const _⟩

theorem generateFrom_bandCyl : MeasurableSpace.generateFrom (bandCyl (d := d)) = MeasurableSpace.pi := by
  refine le_antisymm (MeasurableSpace.generateFrom_le fun s hs => hs.1) ?_
  refine iSup_le fun p => ?_
  rintro s ⟨B, hB, rfl⟩
  refine MeasurableSpace.measurableSet_generateFrom ⟨measurable_pi_apply p hB, ⌈p.1⌉₊, fun f g h => ?_⟩
  simp only [mem_preimage, h p (Nat.le_ceil _)]

theorem generateFrom_rect :
    MeasurableSpace.generateFrom (image2 (· ×ˢ ·) {A : Set (Rd d) | MeasurableSet A}
      (image2 (· ×ˢ ·) (bandCyl (d := d)) {D : Set 𝒰 | MeasurableSet D})) =
      (inferInstance : MeasurableSpace (Rd d × (ℝ × Rd d → ℝ) × 𝒰)) :=
  generateFrom_eq_prod MeasurableSpace.generateFrom_measurableSet
    (generateFrom_eq_prod generateFrom_bandCyl MeasurableSpace.generateFrom_measurableSet isCountablySpanning_bandCyl
      isCountablySpanning_measurableSet)
    isCountablySpanning_measurableSet (isCountablySpanning_bandCyl.prod isCountablySpanning_measurableSet)

end Cyl

/-! ## Assembly: monotone class on `ℝ^d × (ℝ × ℝ^d → ℝ) × 𝒰` -/

section Main

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
variable {𝒰 : Type*} [MeasurableSpace 𝒰]

/-- **The rooting identity from the mean identity** `E Z = L · Leb` (blueprint §4.14, Fatou route). -/
theorem lintegral_rooting_of_mean (hW : IsWhiteNoise P W) {γ : ℝ} (hγd : γ ^ 2 = 2 * d) {L : ℝ} (hL : 0 < L)
    {Z : Ω → Measure (Rd d)} (hZm : Measurable Z) (hZ : ∀ᵐ ω ∂P, IsBarrierLimit d γ L (bandPathFun P W ω) (Z ω))
    (hmean : P.bind Z = ENNReal.ofReal L • volume)
    {Q : Measure C(ℝ≥0, ℝ)} (hQ : CriticalCase.Prob.IsQL L Q)
    {U : Ω → 𝒰} (hU : Measurable U) (hUi : IndepFun U (bandE P W) P)
    {Φ : Rd d → (ℝ × Rd d → ℝ) → 𝒰 → ℝ≥0∞}
    (hΦ : Measurable fun p : Rd d × (ℝ × Rd d → ℝ) × 𝒰 => Φ p.1 p.2.1 p.2.2) :
    ∫⁻ ω, ∫⁻ x, Φ x (fun p => bandField P W p.1 p.2 ω) (U ω) ∂(Z ω) ∂P =
      ENNReal.ofReal L * ∫⁻ x, ∫⁻ b, ∫⁻ ω,
        Φ x (fun p => rootBand γ x (bandPathFun P W ω) (fun u => b u.toNNReal) p.1 p.2) (U ω) ∂P ∂Q ∂volume := by
  have := hW.isProbabilityMeasure
  have := hQ.1
  -- an s-finite kernel equal to `Z` almost surely
  obtain ⟨g, hg0, hg, hgint⟩ := exists_pos_lintegral_lt_of_sigmaFinite (volume : Measure (Rd d)) one_ne_zero
  have hgm : Measurable fun x => (g x : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp hg
  have hmeanf : ∀ f : Rd d → ℝ≥0∞, Measurable f → ∫⁻ ω, ∫⁻ x, f x ∂Z ω ∂P = ENNReal.ofReal L * ∫⁻ x, f x :=
    fun f hf => by
      rw [← Measure.lintegral_bind hZm.aemeasurable hf.aemeasurable, hmean, lintegral_smul_measure, smul_eq_mul]
  have hfin : ∫⁻ ω, zMass Z g ω ∂P ≠ ⊤ := by
    simp only [zMass]
    rw [hmeanf _ hgm]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hgint.trans ENNReal.one_lt_top).ne
  set κ := zTil Z hZm g hg with hκdef
  have : IsSFiniteKernel κ := isSFiniteKernel_zTil hg0
  have hκ : ∀ᵐ ω ∂P, κ ω = Z ω := by
    filter_upwards [ae_lt_top (measurable_zMass hZm hg) hfin] with ω hω
    exact zTil_apply hg0 hω.ne
  -- the two measures on `ℝ^d × (ℝ × ℝ^d → ℝ) × 𝒰`
  set mapL : Ω × Rd d → Rd d × (ℝ × Rd d → ℝ) × 𝒰 := fun q => (q.2, ⇑(bandE P W q.1), U q.1) with hGLdef
  have hGL : Measurable mapL := measurable_snd.prodMk
    ((measurable_coe_band.comp ((measurable_bandE P W).comp measurable_fst)).prodMk (hU.comp measurable_fst))
  set mapR : Rd d × C(ℝ≥0, ℝ) × Ω → Rd d × (ℝ × Rd d → ℝ) × 𝒰 :=
    fun q => (q.1, rootE γ (q.1, q.2.1, bandE P W q.2.2), U q.2.2) with hGRdef
  have hGR : Measurable mapR := measurable_fst.prodMk
    ((measurable_rootE_bandE γ P W).prodMk (hU.comp (measurable_snd.comp measurable_snd)))
  set μL := (P ⊗ₘ κ).map mapL with hμLdef
  set μR := ENNReal.ofReal L • (volume.prod (Q.prod P)).map mapR with hμRdef
  have hμL : ∀ F : Rd d × (ℝ × Rd d → ℝ) × 𝒰 → ℝ≥0∞, Measurable F →
      ∫⁻ z, F z ∂μL = ∫⁻ ω, ∫⁻ x, F (x, bandE P W ω, U ω) ∂Z ω ∂P := by
    intro F hF
    have hFL : Measurable fun q => F (mapL q) := hF.comp hGL
    rw [lintegral_map hF hGL, Measure.lintegral_compProd hFL]
    refine lintegral_congr_ae ?_
    filter_upwards [hκ] with ω hω
    exact congrArg (fun μ : Measure (Rd d) => ∫⁻ x, F (x, ⇑(bandE P W ω), U ω) ∂μ) hω
  have hμR : ∀ F : Rd d × (ℝ × Rd d → ℝ) × 𝒰 → ℝ≥0∞, Measurable F →
      ∫⁻ z, F z ∂μR = ENNReal.ofReal L * ∫⁻ x, ∫⁻ b, ∫⁻ ω, F (x, rootE γ (x, b, bandE P W ω), U ω) ∂P ∂Q := by
    intro F hF
    have hFR : Measurable fun q => F (mapR q) := hF.comp hGR
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hF hGR, lintegral_prod _ hFR.aemeasurable]
    congr 1
    refine lintegral_congr fun x => ?_
    exact lintegral_prod _ (hFR.comp (measurable_const.prodMk measurable_id)).aemeasurable
  -- rectangles
  have hrectL : ∀ {A : Set (Rd d)} {Cy : Set (ℝ × Rd d → ℝ)} {D : Set 𝒰}, MeasurableSet A → MeasurableSet Cy →
      MeasurableSet D →
        μL (A ×ˢ (Cy ×ˢ D)) = ∫⁻ ω, Z ω A * (Cy.indicator 1 (bandE P W ω) * D.indicator 1 (U ω)) ∂P := by
    intro A Cy D hA hCy hD
    have hs := hA.prod (hCy.prod hD)
    rw [← lintegral_indicator_one hs, hμL _ (measurable_one.indicator hs)]
    refine lintegral_congr fun ω => ?_
    simp only [indicator_prod_one]
    rw [lintegral_mul_const _ (measurable_one.indicator hA), lintegral_indicator_one hA]
  have hrectR : ∀ {A : Set (Rd d)} {Cy : Set (ℝ × Rd d → ℝ)} {D : Set 𝒰}, MeasurableSet A → MeasurableSet Cy →
      MeasurableSet D →
        μR (A ×ˢ (Cy ×ˢ D)) = ENNReal.ofReal L * ∫⁻ x, A.indicator 1 x *
          ∫⁻ b, ∫⁻ ω, Cy.indicator 1 (rootE γ (x, b, bandE P W ω)) * D.indicator 1 (U ω) ∂P ∂Q := by
    intro A Cy D hA hCy hD
    have hs := hA.prod (hCy.prod hD)
    rw [← lintegral_indicator_one hs, hμR _ (measurable_one.indicator hs)]
    congr 1
    refine lintegral_congr fun x => ?_
    simp only [indicator_prod_one]
    have hA1 : A.indicator (1 : Rd d → ℝ≥0∞) x ≠ ⊤ := by by_cases hx : x ∈ A <;> simp [hx]
    rw [← lintegral_const_mul' _ _ hA1]
    exact lintegral_congr fun b => lintegral_const_mul' _ _ hA1
  have hμ : μL = μR := by
    refine Measure.ext_of_generateFrom_of_iUnion _
      (fun n : ℕ => Metric.closedBall (0 : Rd d) n ×ˢ ((univ : Set (ℝ × Rd d → ℝ)) ×ˢ (univ : Set 𝒰)))
      generateFrom_rect.symm (MeasurableSpace.isPiSystem_measurableSet.prod (isPiSystem_bandCyl.prod MeasurableSpace.isPiSystem_measurableSet))
      ?_ ?_ ?_ ?_
    · rw [← iUnion_prod_const, Metric.iUnion_closedBall_nat, univ_prod_univ, univ_prod_univ]
    · intro n
      exact mem_image2_of_mem (measurableSet_closedBall : MeasurableSet (Metric.closedBall (0 : Rd d) n))
        (mem_image2_of_mem univ_mem_bandCyl MeasurableSet.univ)
    · intro n
      show μL (Metric.closedBall (0 : Rd d) n ×ˢ ((univ : Set (ℝ × Rd d → ℝ)) ×ˢ (univ : Set 𝒰))) ≠ ⊤
      rw [hrectL measurableSet_closedBall MeasurableSet.univ MeasurableSet.univ]
      simp only [indicator_univ, Pi.one_apply, mul_one]
      rw [← Measure.bind_apply measurableSet_closedBall hZm.aemeasurable, hmean, Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne
    · rintro s ⟨A, hA, _, ⟨Cy, ⟨hCy, n₀, hCyt⟩, D, hD, rfl⟩, rfl⟩
      replace hA : MeasurableSet A := hA
      replace hD : MeasurableSet D := hD
      rw [hrectL hA hCy hD, hrectR hA hCy hD]
      have hB := bind_withDensity_eq hW hγd hL hZm hZ hmean hQ hU hUi hCy n₀ hCyt hD
      have hΘm : Measurable fun ω => Cy.indicator (1 : (ℝ × Rd d → ℝ) → ℝ≥0∞) (bandE P W ω) * D.indicator 1 (U ω) :=
        ((measurable_one.indicator hCy).comp (measurable_coe_band.comp (measurable_bandE P W))).mul
          ((measurable_one.indicator hD).comp hU)
      have hZA : Measurable fun ω => Z ω A := (Measure.measurable_coe hA).comp hZm
      calc ∫⁻ ω, Z ω A * (Cy.indicator 1 (bandE P W ω) * D.indicator 1 (U ω)) ∂P
          = ((P.withDensity fun ω => Cy.indicator 1 (bandE P W ω) * D.indicator 1 (U ω)).bind Z) A := by
            rw [Measure.bind_apply hA hZm.aemeasurable, lintegral_withDensity_eq_lintegral_mul _ hΘm hZA]
            exact lintegral_congr fun ω => mul_comm _ _
        _ = (volume.withDensity fun x => ENNReal.ofReal L *
              ∫⁻ b, ∫⁻ ω, Cy.indicator 1 (rootE γ (x, b, bandE P W ω)) * D.indicator 1 (U ω) ∂P ∂Q) A := by
            rw [hB]
        _ = _ := by
            rw [withDensity_apply _ hA, ← lintegral_indicator hA, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_congr fun x => ?_
            by_cases hx : x ∈ A <;> simp [hx]
  have h1 := hμL (fun z => Φ z.1 z.2.1 z.2.2) hΦ
  have h2 := hμR (fun z => Φ z.1 z.2.1 z.2.2) hΦ
  rw [hμ] at h1
  exact h1.symm.trans h2

end Main

end Rooting

/-! ## The conditional headline (plan rule D-6) -/

universe u

/-- **CH-ROOT headline, conditional form** (plan rule D-6, orchestrator decision CR16): the CH-ROOT headline
`lintegral_rooting_crit` under the predecessor headline `hNU` (CH-NU, `exists_barrierLimit`, the block of
`planning/PACKETS-MK.md` copied verbatim) **plus** `hd : 2 ≤ d`, which the CH-NU headline requires and the CH-ROOT
headline lacks (GCR filed in `planning/reports/P-CD-CH-ROOT.md`). The other predecessors enter only through their
definitions (`barDens`, `IsBarrierLimit`, CH-DEF; `IsQL`, P-QL); CH-L101 is not used. Since the CH-NU headline is proved
(`CriticalCase.Chaos.exists_barrierLimit`, `KilledPlug.lean`), `lintegral_rooting_crit_of exists_barrierLimit hd …`
is the unconditional statement for `d ≥ 2`. -/
theorem lintegral_rooting_crit_of
    (hNU : ∀ {d : ℕ} [NeZero d], 2 ≤ d → ∀ {β : ℝ}, 0 < β → β ^ 2 = 2 * d →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}, IsWhiteNoise P W →
        ∀ {a : ℝ}, 0 < a →
          ∃ ν : Ω → Measure (Rd d), (∀ B : Set (Rd d), MeasurableSet B → Measurable fun ω => ν ω B) ∧
            (∀ᵐ ω ∂P, IsBarrierLimit d β a (bandPathFun P W ω) (ν ω)) ∧
            ∀ B : Set (Rd d), MeasurableSet B → ∫⁻ ω, ν ω B ∂P = ENNReal.ofReal a * volume B)
    [NeZero d] (hd : 2 ≤ d) {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    [IsProbabilityMeasure P] (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ)
    (hγd : γ ^ 2 = 2 * d) {L : ℝ} (hL : 0 < L) {Z : Ω → Measure (Rd d)} (hZm : Measurable Z)
    (hZ : ∀ᵐ ω ∂P, IsBarrierLimit d γ L (bandPathFun P W ω) (Z ω)) {Q : Measure C(ℝ≥0, ℝ)}
    (hQ : CriticalCase.Prob.IsQL L Q)
    {𝒰 : Type*} [MeasurableSpace 𝒰] {U : Ω → 𝒰} (hU : Measurable U)
    (hUind : ProbabilityTheory.Indep (MeasurableSpace.comap U inferInstance)
      (⨆ p : ℝ × Rd d, MeasurableSpace.comap (ConformalDimension.Chaos.bandField P W p.1 p.2) inferInstance) P)
    {Φ : Rd d → (ℝ × Rd d → ℝ) → 𝒰 → ℝ≥0∞}
    (hΦ : Measurable fun p : Rd d × (ℝ × Rd d → ℝ) × 𝒰 => Φ p.1 p.2.1 p.2.2) :
    ∫⁻ ω, ∫⁻ x, Φ x (fun p => ConformalDimension.Chaos.bandField P W p.1 p.2 ω) (U ω) ∂(Z ω) ∂P =
      ENNReal.ofReal L * ∫⁻ x, ∫⁻ b, ∫⁻ ω,
        Φ x (fun p => rootBand γ x (bandPathFun P W ω) (fun u => b u.toNNReal) p.1 p.2) (U ω) ∂P ∂Q ∂volume := by
  obtain ⟨ν, -, hν, hνmean⟩ := hNU hd hγ hγd hW hL
  have hZν : ∀ᵐ ω ∂P, Z ω = ν ω := by
    filter_upwards [hZ, hν] with ω h1 h2 using IsBarrierLimit.unique h1 h2
  have hmean : P.bind Z = ENNReal.ofReal L • volume := by
    ext B hB
    rw [Measure.bind_apply hB hZm.aemeasurable, Measure.smul_apply, smul_eq_mul, ← hνmean B hB]
    exact lintegral_congr_ae (hZν.mono fun ω h => congrArg (fun μ : Measure (Rd d) => μ B) h)
  exact Rooting.lintegral_rooting_of_mean hW hγd hL hZm hZ hmean hQ hU (Rooting.indepFun_bandE hUind) hΦ

end CriticalCase.Chaos
