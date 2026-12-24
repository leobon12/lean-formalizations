import AlmostSureLFPP.SkelVocB
import AlmostSureLFPP.JshJoint
import NonposCharge.Proofs.S02Pin
import PositiveQMetric.S11.LFPPScaling

/-!
# B0, the zoom of a world

`exists_zoom`: for `z ∈ ℝ^d`, `r > 0` there is a world `W'` on the same probability space with the same kernel such that almost surely `h(z + r·) = h' + c` as distributions, `c = h_r(z)` (the mean of `h` over the sphere of radius `r` about `z`),
and for every cutoff `ε` almost surely `W.cut o (rε) (z + r x) = W'.cut o ε x + c` for all `x`, with the same `c`.

* Field world: `h' = h(z + r·) - h_r(z)`; the identity of the cutoffs is exact on the event of the first statement (`mollify_affine`).
* Noise world: `W'` is made from the noise `v ↦ W(noiseSim v)` with jointly continuous sharp fields (`Jsh.exists_hasJointSharpField`); the identities are `pinned_scaling` of the library, which holds for all real scales.
-/

set_option autoImplicit false
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLQGMetric (IsNormalizedLGF ofCont addConst affineComp affinePt sphereAvg)
open AlmostSureLFPP.Skel
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Slf
variable {d : ℕ}

theorem addConst_ofCont (f : C(Space d, ℝ)) (c : ℝ) : addConst (ofCont f) c = ofCont (f + ContinuousMap.const _ c) := (HigherDimLQGMetric.ofCont_add f _).symm

/-- `(g ∗ κ_{rε})(z + r x) = (g' ∗ κ_ε)(x) + c` if `g(z + r·) = g' + c`. -/
theorem mollifiedField_zoom (κ : Mollifier d) (r ε : Scale) (z : Space d) {g g' : Distribution d} {c : ℝ} (h : affineComp r.1 z g = addConst g' c) (x : Space d) :
    mollifiedField κ ⟨r.1 * ε.1, mul_pos r.2 ε.2⟩ g (z + r.1 • x) = mollifiedField κ ε g' x + c := by
  have e : S11.divScale ⟨r.1 * ε.1, mul_pos r.2 ε.2⟩ r = ε := Subtype.ext (mul_div_cancel_left₀ _ r.2.ne')
  change mollify κ _ g (z + r.1 • x) = mollify κ ε g' x + c
  rw [add_comm z, S11.mollify_affine, e, h, mollify_addConst]

variable [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem hcut_eq_ht {K : NoiseKernel d} (S : Setup K P) (ε : ℝ) (ω : Ω) : S.hcut .sphere ε ω = S.ht (cutT ε) ω := rfl

/-- `log₂(1/ε) = log₂(1/(rε)) - log₂(1/r)` -/
theorem cutT_mul {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (h1 : ε ≤ 1) (h2 : r * ε ≤ 1) : (cutT ε : ℝ) = cutT (r * ε) - -Real.logb 2 r := by
  have e : ∀ s : ℝ, 0 < s → s ≤ 1 → (cutT s : ℝ) = -Real.logb 2 s := fun s h0 hs => by
    rw [cutT, one_div, Real.logb_inv, Real.coe_toNNReal _ (neg_nonneg.2 (Real.logb_nonpos one_lt_two h0.le hs))]
  rw [e _ hε h1, e _ (mul_pos hr hε) h2, Real.logb_mul hr.ne' hε.ne']
  ring

/-- **The zoom of a world**; `c = h_r(z)`. -/
theorem exists_zoom (hd : 2 ≤ d) (W : World (d := d) P) (z : Space d) (r : Scale) : ∃ W' : World (d := d) P, W'.ker = W.ker ∧
    (∀ᵐ ω ∂P, affineComp r.1 z (W.h ω) = addConst (W'.h ω) (sphereAvg (W.h ω) r.1 z)) ∧
    ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ), W.Adm o ρ₀ → ∀ ε : Scale, (W.ker = none ∨ ε.1 ≤ 1 ∧ r.1 * ε.1 ≤ 1) →
      ∀ᵐ ω ∂P, ∀ x, W.cut o ⟨r.1 * ε.1, mul_pos r.2 ε.2⟩ ω (z + r.1 • x) = W'.cut o ε ω x + sphereAvg (W.h ω) r.1 z := by
  cases W with
  | field h hh =>
    have ha := hh.1.affineComp r.2 z
    have hn := ha.isNormalizedLGF_normalize (by omega) (ha.ae_exists_tendsto_sphereAvgSeq hd one_pos 0)
    have key : ∀ᵐ ω ∂P, affineComp r.1 z (h ω) = addConst (addConst (affineComp r.1 z (h ω)) (-sphereAvg (affineComp r.1 z (h ω)) 1 0)) (sphereAvg (h ω) r.1 z) := by
      filter_upwards [hh.1.ae_sphereAvg_affineComp hd r.2 z one_pos 0] with ω hω
      rw [mul_one, smul_zero, zero_add] at hω
      rw [hω, HigherDimLQGMetric.addConst_addConst, neg_add_cancel, HigherDimLQGMetric.addConst_zero]
    refine ⟨.field _ hn, rfl, key, fun o ρ₀ ho ε _ => ?_⟩
    cases o with
    | none => exact ho.elim
    | some κ => exact key.mono fun ω hω x => mollifiedField_zoom κ r ε z hω x
  | noise hd3 K S hS =>
    set c := -Real.logb 2 r.1 with hc
    have hrc : (2 : ℝ) ^ (-c) = r.1 := by rw [hc, neg_neg, Real.rpow_logb two_pos (by norm_num) r.2]
    obtain ⟨S', hW, hS'⟩ := Jsh.exists_hasJointSharpField K (NonposCharge.Proofs.noise_scaling hd3 S c z (LinearIsometryEquiv.refl ℝ (Space d))).1
    obtain ⟨h1, h2⟩ := NonposCharge.Proofs.pinned_scaling hd3 S c z S' hW
    rw [hrc] at h1 h2
    refine ⟨.noise hd3 K S' hS', rfl, h1, fun o ρ₀ _ ε hε => ?_⟩
    obtain ⟨h3, h4⟩ := hε.resolve_left (fun h => by cases h)
    have h5 := h2 (cutT (r.1 * ε.1)) (cutT ε.1) (cutT_mul r.2 ε.2 h3 h4)
    cases o with
    | none => exact h5
    | some κ =>
      refine h5.mono fun ω hω x => mollifiedField_zoom κ r ε z ?_ x
      rw [HigherDimLQGMetric.affineComp_ofCont r.2, addConst_ofCont]
      congr 1
      ext y
      change S.ht (cutT (r.1 * ε.1)) ω (r.1 • y + z) = _
      rw [add_comm, hω y]; rfl

end AlmostSureLFPP.Slf
