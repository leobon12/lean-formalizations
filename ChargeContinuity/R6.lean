import ChargeContinuity.R6Det
import ChargeContinuity.SkelRTool
import ChargeContinuity.A4Pin
import ChargeContinuity.B9Field

/-!
# Common output, (7.10)

`main : Skel.StR6 d`.

* `ae_shift`: on one event of probability one, for all continuous `f` which vanish on the support of the pin: the metric of `h + f` is locally regular, and its internal distances in every set on which `f = 0` are those of `h`. (Here `StA4` is used: the Weyl rule for all `f` at once.)
* `fsum_support`, `fsum_far`: the sum of the shifts lives in `6/5 < |x| < 9/5` and vanishes in the inspection regions of the other centres.
* `bound`: from the comparison `count` to the number `(2 + C₀C₆/(v b_v)) k`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open AllChargeCovariance (IsAdmissible)
open NonposCharge (Setup intDist)
open StrongConfluence.Tkt (Reg)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.R6
variable {d : ℕ}

/-! ### The shifts -/

theorem fsum_ne {Z : Finset (Space d × C(Space d, ℝ))} {r : ℝ} (hr : 0 < r) (hs : ∀ p ∈ Z, ∀ x, p.2 x ≠ 0 → 1 / 20 < ‖x‖ ∧ ‖x‖ < 1) {x : Space d} (h : fsum Z r x ≠ 0) : ∃ p ∈ Z, ‖x - p.1‖ < r := by
  rw [SkelR.fsum_apply] at h
  obtain ⟨p, hp, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨p, hp, SkelR.lt_of_ne (hs p hp) hr h1⟩

/-- the pin does not see a function with support in `6/5 < |x| < 9/5` -/
theorem pinF_far (hd : 0 < d) (g : Distr d) {f : C(Space d, ℝ)} (hf : ∀ x, f x ≠ 0 → 6 / 5 < ‖x‖ ∧ ‖x‖ < 9 / 5) : pinF (pinA d) (addF g f) 0 1 = addF (pinF (pinA d) g 0 1) f := by
  rw [B9.pinF_addF _ _ _ _ one_pos]
  congr 1
  ext x
  rw [B9.wt_apply, zero_add, one_smul, sub_eq_self]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  change f (0 + (1 : ℝ) • y) * (pinA d).toFun y = 0
  rw [zero_add, one_smul]
  by_contra h
  have h1 := tsupport_pinA hd (subset_tsupport _ (Function.mem_support.2 (right_ne_zero_of_mul h)))
  have h2 : 31 / 10 < ‖y - 0‖ := h1.1
  rw [sub_zero] at h2
  linarith [(hf y (left_ne_zero_of_mul h)).2]

/-- **one event for all shifts**, from `StA4` -/
theorem ae_shift [NeZero d] (hd : 2 ≤ d) {K : NoiseKernel d} {t χ : ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hD : IsMetricAssignment K t χ (D t)) {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ) :
    ∀ᵐ ω ∂μ, ∀ f : C(Space d, ℝ), (∀ x, f x ≠ 0 → 6 / 5 < ‖x‖ ∧ ‖x‖ < 9 / 5) →
      Reg (dz D t (addF (S.h ω) f)) ∧ ∀ F : Set (Space d), (∀ x ∈ F, f x = 0) → ∀ x y, intDist (dz D t (addF (S.h ω) f)) F x y = intDist (dz D t (S.h ω)) F x y := by
  have := S.isProbabilityMeasure
  have hadm : IsAdmissible (E := Space d) S.h μ := ST.isAdmissible_of_field (A2.isSpherePinnedField_h hd S).field
  have hg := A4.isAdmissible_pinF (pinA d) 0 one_pos hadm
  filter_upwards [A7.ae_reg hD μ _ hg, hD.weyl μ _ hg, A4.ae_intDist_add hD μ hg] with ω h1 h2 h3 f hf
  rw [dz, dz, pinF_far (by omega) _ hf]
  refine ⟨?_, h3 f⟩
  have hc : Continuous fun z => Real.exp (t * f z) := Real.continuous_exp.comp (f.continuous.const_mul t)
  have e : (D t (addF (pinF (pinA d) (S.h ω) 0 1) f)).toExtMetric = NonposCharge.weylMet (D t (pinF (pinA d) (S.h ω) 0 1)).toExtMetric fun z => Real.exp (t * f z) := ExtMetric.ext fun p => by
    rw [h1.weylMet_apply hc fun _ => Real.exp_pos _]; exact h2 f p.1 p.2
  rw [e]
  exact Tkt.Reg.weyl h1 hc fun _ => Real.exp_pos _

/-! ### The numbers -/

theorem bound {j k v b u ΓU ε C₀ C₆ : ℝ} (hv : 0 < v) (hb : 0 < b) (hu : 0 < u) (hk : 1 ≤ k) (hj : 0 ≤ j) (hC : 0 ≤ C₀ * C₆) (h1 : ΓU ≤ v * b * u) (h2 : ε ≤ v * b * u)
    (h : j * (10 * v * (b * u)) ≤ ΓU + C₀ * (C₆ * k * u) + (j + 1) * ε) : k + j ≤ (2 + C₀ * C₆ / (v * b)) * k := by
  have hvb : 0 < v * b := mul_pos hv hb
  have h3 : (9 * j) * (v * b) * u ≤ (2 * (v * b) + C₀ * C₆ * k) * u := by nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ j + 1)]
  have h4 := le_of_mul_le_mul_right h3 hu
  have h5 : 9 * j ≤ 2 + C₀ * C₆ / (v * b) * k := by
    have h6 : (2 + C₀ * C₆ / (v * b) * k) * (v * b) = 2 * (v * b) + C₀ * C₆ * k := by field_simp
    exact le_of_mul_le_mul_right (h4.trans_eq h6.symm) hvb
  have h7 : 0 ≤ C₀ * C₆ / (v * b) * k := by positivity
  nlinarith

/-! ### The step -/

theorem main {d : ℕ} [NeZero d] (hd : 2 ≤ d) : StR6 d := by
  classical
  refine fun K => ⟨1, 1, one_pos, one_pos, fun χ a b => ⟨0, fun D β θ R hW wB Pw pw η _ _ φ => ⟨0, fun w₀ p _ hw => ?_⟩⟩⟩
  intro q C₀ ht hs hv _ hbv hr hr1 hu hk hU₀ _ hC₆ hc hC₀ hΓ hΓU hε hεu hCU Rc X Y sel cen _ shell apart Ω _ μ S
  filter_upwards [ae_shift hd (hW.fam q.t (hW.pos_of_mem ht)) S, ae_shift hd (hW.fam q.s (hW.pos_of_mem hs)) S] with ω hωt hωs 𝒵 hZ
  have hC₀' : 0 ≤ C₀ := by linarith
  have hk' : (1 : ℝ) ≤ q.k := by exact_mod_cast hk
  have hkey : 0 ≤ C₀ * q.C₆ / (q.v * q.bv) := by positivity
  rcases 𝒵.eq_empty_or_nonempty with rfl | ⟨Z₀, hZ₀⟩
  · rw [Finset.biUnion_empty, Finset.card_empty, Nat.cast_zero]; positivity
  -- the shift `-f_Z`, its support, the output field
  have hsupp : ∀ Z ∈ 𝒵, ∀ x, (-(fsum Z q.r) : C(Space d, ℝ)) x ≠ 0 → 6 / 5 < ‖x‖ ∧ ‖x‖ < 9 / 5 := fun Z hz x hx => by
    obtain ⟨p, hp, h1⟩ := fsum_ne hr (fun p hp => ((hZ Z hz).2.1 p hp).2) (neg_ne_zero.1 hx)
    exact ball_band (shell _ ((hZ Z hz).2.1 p hp).1) hr1 h1.le
  have hout : ∀ Z : Finset (Space d × C(Space d, ℝ)), addF (addF (S.h ω) (-(fsum Z q.r))) (fsum Z q.r) = S.h ω := fun Z =>
    (addF_addF (S.h ω) (-(fsum Z q.r)) (fsum Z q.r)).trans (by rw [neg_add_cancel, addF_zero])
  obtain ⟨hcard, hlab, hA⟩ := hZ Z₀ hZ₀
  obtain ⟨hRt, hLt⟩ := hωt _ (hsupp Z₀ hZ₀)
  obtain ⟨hRs, hLs⟩ := hωs _ (hsupp Z₀ hZ₀)
  set U : Finset (Space d) := 𝒵.biUnion fun Z => Z.image Prod.fst with hU
  set C : Finset (Space d) := Z₀.image Prod.fst with hC
  have hUcen : ∀ z ∈ U, z ∈ cen ∧ ∃ Z ∈ 𝒵, ∃ p ∈ Z, p.1 = z := fun z hz => by
    obtain ⟨Z, hz1, h1⟩ := Finset.mem_biUnion.1 hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h1
    exact ⟨((hZ Z hz1).2.1 p hp).1, Z, hz1, p, hp, rfl⟩
  have hJ : ∀ z ∈ U \ C, z ∈ cen := fun z hz => (hUcen z (Finset.mem_sdiff.1 hz).1).1
  -- `f_{Z₀}` vanishes in the inspection region of a centre which is not a centre of `Z₀`
  have hvan : ∀ z ∈ U \ C, ∀ x ∈ insR z q.r, (-(fsum Z₀ q.r) : C(Space d, ℝ)) x = 0 := fun z hz x hx => by
    by_contra h
    obtain ⟨p, hp, h1⟩ := fsum_ne hr (fun p hp => (hlab p hp).2) (neg_ne_zero.1 h)
    have hne : z ≠ p.1 := fun e => (Finset.mem_sdiff.1 hz).2 (e ▸ Finset.mem_image_of_mem _ hp)
    have h2 := apart z (hJ z hz) p.1 (hlab p hp).1 hne
    have h3 : ‖x - z‖ < q.r * 12 := hx.2
    have h4 := norm_sub_le_norm_sub_add_norm_sub z x p.1
    rw [norm_sub_rev z x] at h4
    linarith
  have hgeo := hA.geo
  have hst := hA.start
  have hsp := hA.stop
  have hga := hA.gain
  have hun := hA.undo
  have hco := hA.contacts
  rw [dm, hout] at hga hun hgeo
  rw [hout] at hst hsp
  simp only [hout] at hco
  have hB : 0 ≤ q.C₆ * q.k * q.u := by positivity
  have h := count hRt hRs hw (Q := sel (S.h ω)) hv hbv hu hr hr1 hc hC₀ hΓ hε hU₀ hB hCU (U \ C) (fun z hz => shell z (hJ z hz)) (fun z hz z' hz' => apart z (hJ z hz) z' (hJ z' hz'))
    (fun z hz x y => ⟨hLt _ (hvan z hz) x y, hLs _ (hvan z hz) x y⟩)
    (fun z hz => by
      obtain ⟨-, Z, hz1, p, hp, rfl⟩ := hUcen z (Finset.mem_sdiff.1 hz).1
      have h1 := (hZ Z hz1).2.2.active p hp
      rwa [dm, dm, hout] at h1)
    hA.good (hst ▸ hA.left) (hsp ▸ hA.right) (by rw [hst, hsp]; exact hA.cost) (by rw [hst, hsp]; exact hA.bad)
    (by
      rw [hst, hsp]
      refine hun.trans (add_le_add (le_self_add.trans hga) (ENNReal.ofReal_le_ofReal ?_))
      gcongr)
    hgeo.mapsTo hco
  have h1 : (U.card : ℝ) ≤ q.k + (U \ C).card := by
    have h2 : U.card ≤ C.card + (U \ C).card := (Finset.card_le_card (by rw [Finset.union_sdiff_self_eq_union]; exact Finset.subset_union_right)).trans (Finset.card_union_le _ _)
    exact_mod_cast h2.trans (Nat.add_le_add_right (Finset.card_image_le.trans hcard) _)
  exact h1.trans (bound hv hbv hu hk' (Nat.cast_nonneg _) (by positivity) hΓU hεu h)

end ChargeContinuity.R6
