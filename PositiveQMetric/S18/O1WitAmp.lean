import PositiveQMetric.S18.O1WitLoc
import PositiveQMetric.S15.T13ACM
import PositiveQMetric.S21.ShellQuantileCanonicalQ
import PositiveQMetric.S18.T18PDbClose
import PositiveQMetric.S09.R7FieldOne
import PositiveQMetric.S18.T18O3F4
import PositiveQMetric.S18.AssemblyInputs

/-!
# O1-Geo, round 6: Lemma 13.30 amplified into the trial shell (`O1WitnessInputAll`)

`O1WitnessInputAll` (`S18/O1FrameWit.lean`) asks for `N` Lemma 13.30 witnesses (13.22) in disjoint regions of the
placed trial shell, outside probability `η'`. **Route, with no new independence argument:**

1. **Amplification (PROVED, `o1w_mid_outer_trials` in `O1WitMid.lean`).** This is O1-Placed's
   `o1p_outer_trials` run with the *middle distance witness* `o1wMidRW` instead of `T18D1R4DistRW`. It keeps the
   capped witness's middle crossing, which Lemma 13.30's localization needs (see `O1WitMid.lean`). Take `N`
   boxes in the trial shell. The trial count `n` depends only on `η'` and `N`, not on the shift `σ`. Outside
   probability `η'/2`, every box has one of its `n` trial centres `zc i k` carrying the relaxed middle witness at
   radius `64^j` (paper 4132–4140). The independence across trials is already inside: the white-noise split and
   T18-TA's fine blocks.
2. **Localization at one centre (Lemma 13.30, 4285–4345; named `O1MidLocInput`).** For every `ζ > 0`, at every
   centre, the relaxed middle witness gives a (13.22) witness in the middle shell `M = {3R/4 ≤ |· − x| ≤ 9R/4}`
   outside probability `ζ`. The ratio `c₀ < c₁` is fixed before `ζ`.
3. **Union bound over the `n·N` trial centres** with `ζ = η'/(2(nN+1))`. Since `n` does not depend on `σ`, this
   costs nothing. Then the geometry: boxes of radius `θb·64^{j+σ}` around `u i`, with `|u i| = 11/8` and pairwise
   separated, so the middle shells (of size `≤ (9/4)·64^j ≪ θb·64^{j+σ}`) lie in the trial shell `1 < |u| < 7/4`
   and are pairwise disjoint. `G.v J = 64^J • G.v 0` (QAUDIT-9 §N).

Step 1's statement is in outer form, so the trial-marks event must be null-measurable. It is: the relaxed middle
event is universally measurable (`o1w_uMeasurable_midFineEv`).

`o1wit_of_midLoc : O1MidLocInput p → O1WitnessInputAll p`, `o1w_midLoc_holds : O1MidLocInput p` (deterministic core
`o1w_loc_det` in `O1WitLoc.lean`), hence **`o1wit_holds : O1WitnessInputAll p`** (PROVED).
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry HigherDimLFPP
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

/-! ## §1. Cubical radius algebra and the unit geometry -/

section Geo

variable {d : ℕ}

theorem o1w_abs_le_cr (v : Space d) (i : Fin d) : |v i| ≤ cubicalRadius v := by
  have := norm_le_pi_norm (fun j => v j) i
  rwa [Real.norm_eq_abs] at this

theorem o1w_cr_le_of (v : Space d) {m : ℝ} (hm : 0 ≤ m) (h : ∀ i, |v i| ≤ m) :
    cubicalRadius v ≤ m := by
  unfold cubicalRadius
  exact (pi_norm_le_iff_of_nonneg hm).2 fun i => by rw [Real.norm_eq_abs]; exact h i

theorem o1w_cr_smul (c : ℝ) (x : Space d) : cubicalRadius (c • x) = |c| * cubicalRadius x := by
  unfold cubicalRadius
  have : (fun i : Fin d => (c • x) i) = c • (fun i : Fin d => x i) := by funext i; simp
  rw [this, norm_smul, Real.norm_eq_abs]

theorem o1w_abs_sub_cr (a b : Space d) :
    |cubicalRadius a - cubicalRadius b| ≤ cubicalRadius (a - b) := by
  unfold cubicalRadius
  have : (fun i : Fin d => (a - b) i) = (fun i => a i) - (fun i => b i) := by funext i; simp
  rw [this]
  exact abs_norm_sub_norm_le _ _

/-- A point of the middle shell of a trial centre in the box `B(w + r•u₀, θ r)` lies, in unit coordinates, within
cubical distance `2θ` of `u₀`, once `9R/4 ≤ θ r`. -/
theorem o1w_unit_near {w x u₀ : Space d} {r R θ : ℝ} (hr : 0 < r)
    (hx : x ∈ Metric.closedBall (w + r • u₀) (θ * r)) (hsmall : 9 / 4 * R ≤ θ * r)
    {y : Space d} (hy : y ∈ o1wMid x R) :
    cubicalRadius (r⁻¹ • (y - w) - u₀) ≤ 2 * θ := by
  have hx' : cubicalRadius (x - (w + r • u₀)) ≤ θ * r := by
    refine (cubicalRadius_le_norm _).trans ?_
    rw [← dist_eq_norm]
    exact hx
  have hyc : cubicalRadius (y - (w + r • u₀)) ≤ 2 * θ * r := by
    have := cubicalRadius_sub_le y x (w + r • u₀)
    linarith [hy.2]
  have heq : r⁻¹ • (y - w) - u₀ = r⁻¹ • (y - (w + r • u₀)) := by
    rw [sub_add_eq_sub_sub, smul_sub, smul_sub, inv_smul_smul₀ hr.ne', smul_sub]
  rw [heq, o1w_cr_smul, abs_of_pos (inv_pos.2 hr)]
  rw [inv_mul_le_iff₀ hr]
  linarith

theorem o1w_unit_pt (w : Space d) {r : ℝ} (hr : 0 < r) (y : Space d) :
    t18o1Pt w r (r⁻¹ • (y - w)) = y := by
  show w + r • r⁻¹ • (y - w) = y
  rw [smul_inv_smul₀ hr.ne', add_sub_cancel]

end Geo

/-! ## §2. The named inputs -/

/-- The witness event at one region: a Lemma 13.30 witness (13.22) for the recentred pair at `(w, r)`, in `Mreg`,
with ratio `L ≤ c₀ a`. -/
def o1wWitAt (p : Parameters) (D E : Rule p) (c₀ : ℝ) (w : Space p.d) (r : ℝ) (Mreg : Set (Space p.d)) :
    Set (Distribution p.d) :=
  {h | ∃ a L : ℝ, 0 < a ∧ L ≤ c₀ * a ∧
    Nonempty (O1Wit (D (t18wlRec r w h)) (E (t18wlRec r w h)).toExtMetric Mreg a L)}

/-- **Lemma 13.30 at one trial centre, from the middle distance witness** (4285–4345), uniform in the centre
and the capped level. For the relaxed middle witness with ratio `ρ b₂` (`1 < c₁ ρ b₂`) there is a ratio
`c₀ < c₁` such that, for every `ζ > 0`, outside probability `ζ` the relaxed middle witness at `(x, 64^j)` gives a
(13.22) witness in the middle shell `o1wMid x 64^j`. This is for the recentred pair at any `(w, r)`, which is the
pair times the common factor `e^{-ξ h_r(w)}` (`t18wl_rec_eq_scale_ae`). The paper takes `c₀ = 1/b₀` with
`1/c₁ < b₀ < ρ b₂`. The argument:
* cut a near-minimal `E`-path of the middle shell into pieces of `E`-cost below the barrier
  `inf {D(y, z) : y ∈ Mid, z ∈ ∂K}` over `c` (positive, by lower semicontinuity and compactness);
* some piece has `D[K] > c · cost`, else the internal triangle inequality contradicts the witness;
* the barrier makes that `D[K]`-bound global (as in `global_lower_of_local_test`);
* attach rational points by the local rational density of `E` (`S16LocalRationalDensityInput`), with their
  `D`-costs bounded by the comparison `c∗ D ≤ E` (Lemma 13.30's standing hypothesis; Cor. 13.9).
Pathwise it holds with `ζ = 0`. -/
def O1MidLocInput (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ (ρ c₁ : ℝ), 0 < ρ → ρ < 1 → 1 < c₁ * (ρ * b₂) →
    ∃ c₀ : ℝ, c₀ < c₁ ∧ ∀ ζ : ℝ, 0 < ζ → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂,
      ∀ (x w : Space p.d) (r : ℝ),
        i11Law p (o1wMidRW p D E c ARev ρ b₂ x j ∩
          (o1wWitAt p D E c₀ w r (o1wMid x ((64 : ℝ) ^ j)))ᶜ) ≤ ENNReal.ofReal ζ

/-- D1-R4's relaxed distance event is null-measurable (it is the fine event with the relaxed constants,
`t18d1r4_uMeasurable_fineEv`). Recorded for later use; the route above uses the middle event instead. -/
theorem o1w_distRW_nullMeasurable (p : Parameters) {D E : Rule p} (hDpre : PreStrong p D)
    (hEpre : PreStrong p E) (c : ℝ → ℝ) (ARev ρ b₂ : ℝ) (x : Space p.d) (j : ℤ) :
    NullMeasurableSet (T18D1R4DistRW p D E c ARev ρ b₂ x j) (i11Law p) :=
  (t18d1r4_uMeasurable_fineEv p hDpre.borel hEpre.borel c x ((64 : ℝ) ^ j) (ρ * b₂)
    (ARev / ρ)).nullMeasurableSet (i11Law p)

/-- The relaxed middle event is null-measurable. -/
theorem o1w_midRW_nullMeasurable (p : Parameters) {D E : Rule p} (hDpre : PreStrong p D)
    (hEpre : PreStrong p E) (c : ℝ → ℝ) (ARev ρ b₂ : ℝ) (x : Space p.d) (j : ℤ) :
    NullMeasurableSet (o1wMidRW p D E c ARev ρ b₂ x j) (i11Law p) :=
  (o1w_uMeasurable_midFineEv p hDpre.borel hEpre.borel c x ((64 : ℝ) ^ j) (ρ * b₂)
    (ARev / ρ)).nullMeasurableSet (i11Law p)

/-! ## §3. The geometry of the boxes -/

section Boxes

variable (p : Parameters)

def o1wI0 : Fin p.d := ⟨0, by have := p.dimension; omega⟩
def o1wI1 : Fin p.d := ⟨1, by have := p.dimension; omega⟩

theorem o1wI01 : o1wI0 p ≠ o1wI1 p := by
  intro h
  have := congrArg Fin.val h
  simp [o1wI0, o1wI1] at this

/-- The first unit vector. -/
def o1wE0 : Space p.d := EuclideanSpace.single (o1wI0 p) (1 : ℝ)
def o1wE1 : Space p.d := EuclideanSpace.single (o1wI1 p) (1 : ℝ)

theorem o1w_cr_e0 : cubicalRadius (o1wE0 p) = 1 := by
  apply le_antisymm
  · refine o1w_cr_le_of _ zero_le_one fun k => ?_
    by_cases h : k = o1wI0 p
    · subst h; simp [o1wE0]
    · simp [o1wE0, h]
  · have := o1w_abs_le_cr (o1wE0 p) (o1wI0 p)
    simpa [o1wE0] using this

/-- The box centres in unit coordinates: `u i = (11/8) e₀ + (i / (4(N+1))) e₁`. -/
def o1wU (N : ℕ) (i : Fin N) : Space p.d :=
  (11 / 8 : ℝ) • o1wE0 p + (((i : ℕ) : ℝ) / (4 * ((N : ℝ) + 1))) • o1wE1 p

theorem o1wU_apply (N : ℕ) (i : Fin N) (k : Fin p.d) :
    o1wU p N i k = (11 / 8 : ℝ) * (if k = o1wI0 p then 1 else 0) +
      (((i : ℕ) : ℝ) / (4 * ((N : ℝ) + 1))) * (if k = o1wI1 p then 1 else 0) := by
  simp [o1wU, o1wE0, o1wE1]

theorem o1wU_t_lt (N : ℕ) (i : Fin N) : (((i : ℕ) : ℝ) / (4 * ((N : ℝ) + 1))) < 1 / 4 := by
  have hi : ((i : ℕ) : ℝ) < (N : ℝ) + 1 := by
    have := i.2
    have : ((i : ℕ) : ℝ) < N := by exact_mod_cast this
    linarith
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

theorem o1wU_cr (N : ℕ) (i : Fin N) : cubicalRadius (o1wU p N i) = 11 / 8 := by
  have ht0 : 0 ≤ (((i : ℕ) : ℝ) / (4 * ((N : ℝ) + 1))) := by positivity
  have ht := o1wU_t_lt N i
  have h10 : o1wI1 p ≠ o1wI0 p := (o1wI01 p).symm
  apply le_antisymm
  · refine o1w_cr_le_of _ (by norm_num) fun k => ?_
    rw [o1wU_apply]
    by_cases h0 : k = o1wI0 p
    · have h1 : k ≠ o1wI1 p := h0 ▸ o1wI01 p
      rw [ite_eq_left h0, ite_eq_right h1, mul_one, mul_zero, add_zero, abs_of_pos (by norm_num)]
    · by_cases h1 : k = o1wI1 p
      · rw [ite_eq_right h0, ite_eq_left h1, mul_zero, zero_add, mul_one, abs_of_nonneg ht0]
        linarith
      · rw [ite_eq_right h0, ite_eq_right h1, mul_zero, mul_zero, add_zero, abs_zero]
        norm_num
  · have := o1w_abs_le_cr (o1wU p N i) (o1wI0 p)
    rw [o1wU_apply, ite_eq_left rfl, ite_eq_right (o1wI01 p), mul_one, mul_zero, add_zero,
      abs_of_pos (by norm_num)] at this
    exact this

theorem o1wU_sep (N : ℕ) {i i' : Fin N} (hii : i ≠ i') :
    1 / (4 * ((N : ℝ) + 1)) ≤ cubicalRadius (o1wU p N i - o1wU p N i') := by
  have := o1w_abs_le_cr (o1wU p N i - o1wU p N i') (o1wI1 p)
  have happ : (o1wU p N i - o1wU p N i') (o1wI1 p) =
      (((i : ℕ) : ℝ) - ((i' : ℕ) : ℝ)) / (4 * ((N : ℝ) + 1)) := by
    rw [PiLp.sub_apply, o1wU_apply, o1wU_apply]
    simp only [(o1wI01 p).symm, ite_false, ite_true, mul_zero, zero_add, mul_one]
    ring
  rw [happ, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * ((N : ℝ) + 1))] at this
  refine le_trans ?_ this
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hne : ((i : ℕ) : ℤ) ≠ ((i' : ℕ) : ℤ) := by
    intro h
    exact hii (Fin.ext (by exact_mod_cast h))
  have h1 : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - ((i' : ℕ) : ℤ)| := Int.one_le_abs (sub_ne_zero.2 hne)
  have h2 : ((1 : ℤ) : ℝ) ≤ ((|((i : ℕ) : ℤ) - ((i' : ℕ) : ℤ)| : ℤ) : ℝ) := by exact_mod_cast h1
  push_cast at h2
  exact h2

/-- **The geometry**: `r₀ = 1`, `v J = 64^J • e₀`, box centres `o1wU`, radius `θb = 1/(32(N+1))`. -/
def o1wGeom (K₀ : T18C7Consts) (N : ℕ) (σR : ℤ) : O1SlackGeom p.d K₀ :=
  O1SlackGeom.mk (1 / 8) 1 (fun J => (64 : ℝ) ^ J • o1wE0 p) (1 / 2) N (o1wU p N)
    (1 / (32 * ((N : ℝ) + 1))) σR (by norm_num)
    (by linarith [K₀.h_band.1]) (by linarith [K₀.h_band.2.2.1])
    (fun J => by
      rw [o1w_cr_smul, o1w_cr_e0, abs_of_pos (zpow_pos (by norm_num) J)]
      ring)
    (by norm_num) (by norm_num) (by positivity)

end Boxes

/-! ## §4. The reduction -/

/-- **`O1WitnessInputAll` from Lemma 13.30 at one centre** (the middle-witness amplification
`o1w_mid_outer_trials`, the localization `O1MidLocInput`, a union bound over the trial centres). -/
theorem o1wit_of_midLoc (p : Parameters) (HL : O1MidLocInput p) : O1WitnessInputAll p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η' hη' N
  have H := t18pdbc_xferA p hQ
  have hBD := I13CanonicalBoundedBallsInput_holdsA H D hD
  have hBE := I13CanonicalBoundedBallsInput_holdsA H E hE
  -- the reserve of the relaxed witness
  have hcb : 0 < c₁ * b₂ := by linarith
  set ρ : ℝ := (1 + 1 / (c₁ * b₂)) / 2 with hρdef
  have hinv : 1 / (c₁ * b₂) < 1 := by rw [div_lt_one hcb]; exact hc₁
  have hinv0 : 0 < 1 / (c₁ * b₂) := by positivity
  have hρ0 : 0 < ρ := by rw [hρdef]; linarith
  have hρ1 : ρ < 1 := by rw [hρdef]; linarith
  have hρc : 1 < c₁ * (ρ * b₂) := by
    have : 1 / (c₁ * b₂) < ρ := by rw [hρdef]; linarith
    rw [div_lt_iff₀ hcb] at this
    nlinarith
  obtain ⟨c₀, hc₀, Hloc⟩ := HL hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ ρ c₁ hρ0 hρ1 hρc
  -- the amplification
  obtain ⟨n, hn, Hamp⟩ := o1w_mid_outer_trials p hD hE hDpre hEpre hBD hBE c (ARev := ARev) hp0 hp1 N
    (half_pos hη')
  set θb : ℝ := 1 / (32 * ((N : ℝ) + 1)) with hθbdef
  have hθb : 0 < θb := by positivity
  set cen : Fin N → Space p.d → ℤ → Space p.d :=
    o1placedCen (fun J => (64 : ℝ) ^ J • o1wE0 p) (o1wU p N) with hcendef
  obtain ⟨σ₁, Hσ₁⟩ := Hamp ρ hρ0 hρ1 b₂ cen θb hθb
  obtain ⟨σ₂n, hσ₂n⟩ := pow_unbounded_of_one_lt (9 / 4 / θb) (by norm_num : (1 : ℝ) < 64)
  set σR : ℤ := max σ₁ (σ₂n : ℤ) with hσRdef
  refine ⟨o1wGeom p K₀ N σR, fun J => by simp [o1wGeom], fun σ hσ β _ j hj z => ?_⟩
  have hσ1 : σ₁ ≤ σ := le_trans (le_max_left _ _) hσ
  have hσ2 : (σ₂n : ℤ) ≤ σ := le_trans (le_max_right _ _) hσ
  obtain ⟨zc, hzc, Hout⟩ := Hσ₁ σ hσ1 j hj z
  -- scales
  set r : ℝ := (64 : ℝ) ^ (j + σ) with hrdef
  set R : ℝ := (64 : ℝ) ^ j with hRdef
  set w : Space p.d := z + (64 : ℝ) ^ (j + σ) • o1wE0 p with hwdef
  have hr : 0 < r := zpow_pos (by norm_num) _
  have hR : 0 < R := zpow_pos (by norm_num) _
  have hsmall : 9 / 4 * R ≤ θb * r := by
    have h64 : 9 / 4 / θb ≤ (64 : ℝ) ^ σ := by
      refine hσ₂n.le.trans ?_
      rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ (by norm_num) hσ2
    have hrR : r = R * (64 : ℝ) ^ σ := by
      rw [hrdef, hRdef, zpow_add₀ (by norm_num : (64 : ℝ) ≠ 0)]
    rw [hrR]
    have := (div_le_iff₀ hθb).1 h64
    nlinarith
  have hcen : ∀ i, cen i z (j + σ) = w + r • o1wU p N i := by
    intro i
    simp only [hcendef, o1placedCen, hwdef, hrdef]
  -- the trial-marks event and its complement
  set T := o1wMidTrialMarks p D E c ARev ρ b₂ zc j with hTdef
  have hTm : NullMeasurableSet T (i11Law p) := by
    rw [hTdef, o1wMidTrialMarks]
    exact NullMeasurableSet.iInter fun i => NullMeasurableSet.iUnion fun k =>
      o1w_midRW_nullMeasurable p hDpre hEpre c ARev ρ b₂ (zc i k) j
  have hTc : i11Law p Tᶜ ≤ ENNReal.ofReal (η' / 2) := by
    have h1 := Hout univ nullMeasurableSet_univ
    rw [univ_inter, measure_univ] at h1
    have h2 : i11Law p T + i11Law p Tᶜ = 1 := by
      rw [measure_add_measure_compl₀ hTm, measure_univ]
    have hfin : i11Law p T ≠ ∞ := measure_ne_top _ _
    rw [← h2] at h1
    exact (ENNReal.add_le_add_iff_left hfin).1 h1
  -- the localization failures at the trial centres
  set ζ : ℝ := η' / (2 * ((N : ℝ) * n + 1)) with hζdef
  have hζ : 0 < ζ := by positivity
  set WitAt : Fin N → Fin n → Set (Distribution p.d) := fun i k =>
    o1wWitAt p D E c₀ w r (o1wMid (zc i k) R) with hWitdef
  set Bad : Set (Distribution p.d) :=
    ⋃ i, ⋃ k, (o1wMidRW p D E c ARev ρ b₂ (zc i k) j ∩ (WitAt i k)ᶜ) with hBaddef
  have hBad : i11Law p Bad ≤ ENNReal.ofReal (η' / 2) := by
    calc i11Law p Bad ≤ ∑ i : Fin N, ∑ k : Fin n, i11Law p
          (o1wMidRW p D E c ARev ρ b₂ (zc i k) j ∩ (WitAt i k)ᶜ) :=
          (measure_iUnion_fintype_le _ _).trans
            (Finset.sum_le_sum fun i _ => measure_iUnion_fintype_le _ _)
      _ ≤ ∑ _i : Fin N, ∑ _k : Fin n, ENNReal.ofReal ζ :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
            Hloc ζ hζ j hj (zc i k) w r
      _ = ENNReal.ofReal ((N : ℝ) * n * ζ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, mul_assoc]
      _ ≤ ENNReal.ofReal (η' / 2) := by
          apply ENNReal.ofReal_le_ofReal
          rw [hζdef]
          have hNn : 0 ≤ (N : ℝ) * n := by positivity
          rw [show (N : ℝ) * n * (η' / (2 * ((N : ℝ) * n + 1))) =
            η' / 2 * ((N : ℝ) * n / ((N : ℝ) * n + 1)) by field_simp]
          have : (N : ℝ) * n / ((N : ℝ) * n + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          nlinarith
  -- on `T` minus the failures, the witnesses exist
  have hgood : T ∩ Badᶜ ⊆ o1fWitSet p D E c₁ N w r := by
    rintro h ⟨hT, hB⟩
    have hsel : ∀ i, ∃ k, h ∈ o1wMidRW p D E c ARev ρ b₂ (zc i k) j := by
      intro i
      have := mem_iInter.1 hT i
      exact mem_iUnion.1 this
    choose k hk using hsel
    have hw : ∀ i, h ∈ WitAt i (k i) := by
      intro i
      by_contra hno
      exact hB (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨k i, hk i, hno⟩⟩)
    choose a L ha hL hW using hw
    have hnear : ∀ i, ∀ y ∈ o1wMid (zc i (k i)) R,
        cubicalRadius (r⁻¹ • (y - w) - o1wU p N i) ≤ 2 * θb := by
      intro i y hy
      have hx := hzc i (k i)
      rw [hcen i] at hx
      exact o1w_unit_near hr hx hsmall hy
    have hθb8 : 2 * θb ≤ 1 / 16 := by
      rw [hθbdef]
      rw [show 2 * (1 / (32 * ((N : ℝ) + 1))) = 1 / (16 * ((N : ℝ) + 1)) by field_simp; ring]
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith
    refine ⟨fun i => o1wMid (zc i (k i)) R, a, L, c₀, hc₀, ha, hL, ?_, ?_, fun i => hW i⟩
    · intro i y hy
      refine ⟨r⁻¹ • (y - w), ?_, o1w_unit_pt w hr y⟩
      have h1 := hnear i y hy
      have h2 := o1w_abs_sub_cr (r⁻¹ • (y - w)) (o1wU p N i)
      rw [o1wU_cr] at h2
      have h3 := abs_le.1 (h2.trans h1)
      constructor <;> linarith [h3.1, h3.2]
    · intro i i' hii
      refine Set.disjoint_left.2 fun y hy hy' => ?_
      have h1 := hnear i y hy
      have h2 := hnear i' y hy'
      have hsep := o1wU_sep p N hii
      have htri := cubicalRadius_sub_le (o1wU p N i) (r⁻¹ • (y - w)) (o1wU p N i')
      rw [cubicalRadius_sub_comm (o1wU p N i) (r⁻¹ • (y - w))] at htri
      have h4 : 4 * θb < 1 / (4 * ((N : ℝ) + 1)) := by
        rw [hθbdef]
        rw [show 4 * (1 / (32 * ((N : ℝ) + 1))) = 1 / (8 * ((N : ℝ) + 1)) by field_simp; ring]
        apply div_lt_div_of_pos_left (by norm_num) (by positivity)
        have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        nlinarith
      linarith
  -- the bound
  have hw' : z + (o1wGeom p K₀ N σR).v (j + σ) = w := by simp [o1wGeom, hwdef]
  rw [hw']
  calc i11Law p (o1slackEvent p D E c ARev b₂ (o1wGeom p K₀ N σR) σ β z j ∩
        (o1fWitSet p D E c₁ N w ((64 : ℝ) ^ (j + σ)))ᶜ)
      ≤ i11Law p (Tᶜ ∪ Bad) := by
        refine measure_mono fun h hh => ?_
        by_contra hcon
        simp only [mem_union, mem_compl_iff, not_or, not_not] at hcon
        exact hh.2 (hgood ⟨hcon.1, hcon.2⟩)
    _ ≤ i11Law p Tᶜ + i11Law p Bad := measure_union_le _ _
    _ ≤ ENNReal.ofReal (η' / 2) + ENNReal.ofReal (η' / 2) := add_le_add hTc hBad
    _ = ENNReal.ofReal η' := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

/-! ## §5. Lemma 13.30's localization holds almost surely -/

/-- Comparability survives a common positive scaling. -/
theorem o1w_comparable_scale {X : Type*} {A B : ExtMetric X} {cs C k : ℝ} (hk : 0 < k)
    (h : MetricComparable A B cs C) :
    MetricComparable (A.scale k hk) (B.scale k hk) cs C := by
  refine ⟨h.lower_pos, h.constants_le, fun x y => ?_, fun x y => ?_⟩
  · show ENNReal.ofReal cs * (ENNReal.ofReal k * A (x, y)) ≤ ENNReal.ofReal k * B (x, y)
    rw [mul_left_comm]
    gcongr
    exact h.lower x y
  · show ENNReal.ofReal k * B (x, y) ≤ ENNReal.ofReal C * (ENNReal.ofReal k * A (x, y))
    rw [mul_left_comm]
    gcongr
    exact h.upper x y

/-- The middle distance witness survives a common positive scaling (the unit moves by the same factor). -/
theorem o1w_midWitness_scale {d : ℕ} {A B : ExtMetric (Space d)} {x : Space d} {R c s AH k : ℝ}
    (hk : 0 < k) (hW : O1MidWitness A B x R c s AH) :
    O1MidWitness (A.scale k hk) (B.scale k hk) x R c (s * k) AH := by
  have h := o1w_midWitness_transfer (A' := A.scale k hk) (B' := B.scale k hk) (α := Real.log k)
    (β := Real.log k) (γ := Real.log k) (kc := 1) (kA := 1) (s' := s * k) hW
    (fun u v => by rw [ExtMetric.internal_scale, Real.exp_log hk])
    (fun u v => by rw [ExtMetric.internal_scale, Real.exp_log hk])
    (by rw [Real.exp_log hk]) zero_le_one (by rw [sub_self, Real.exp_zero])
    (by rw [sub_self, Real.exp_zero])
  simpa only [mul_one] using h

/-- **`O1MidLocInput` holds**, with `ζ = 0`: almost surely the relaxed middle witness gives the (13.22) witness. The
regularity used, all proved: Corollary 13.9's comparison for canonical pairs (`S15.t13acm_pairCor139A`), the length
property (`s18_lengthMetric_ae_of_preStrong`), continuity of the coordinate map (`t18wl_rule_good`), local rational
density (`o1fs_reg_ae`), and recentring as a common Weyl factor (`t18wl_rec_eq_scale_ae`). The deterministic step is
`o1w_loc_det`. -/
theorem o1w_midLoc_holds (p : Parameters) : O1MidLocInput p := by
  intro hQ D E hD hDpre hE hEpre c _hc ARev pRev _hp0 _hp1 b₂ hb₂ ρ c₁ hρ0 _hρ1 hρc
  have hb₂0 : 0 < b₂ := by
    obtain ⟨-, h2, h3⟩ := hb₂
    linarith
  have hρb : 0 < ρ * b₂ := mul_pos hρ0 hb₂0
  have hc₁ : 1 / (ρ * b₂) < c₁ := by
    rw [div_lt_iff₀ hρb]
    linarith
  set c₀ : ℝ := (c₁ + 1 / (ρ * b₂)) / 2 with hc₀def
  have hc₀1 : c₀ < c₁ := by rw [hc₀def]; linarith
  have hcc : 1 < ρ * b₂ * c₀ := by
    have h1 : 1 / (ρ * b₂) < c₀ := by rw [hc₀def]; linarith
    rw [div_lt_iff₀ hρb] at h1
    linarith
  refine ⟨c₀, hc₀1, fun ζ _hζ j _hj x w r => ?_⟩
  obtain ⟨cs, Cs, hcs, hlow, hup, -⟩ := S15.t13acm_pairCor139A p (s21sq_xferA_of_pos p hQ)
    (s09_uniformEstimates_holds p hQ) D E hD hDpre hE hEpre
  have hB := t18pdbc_boundedBalls p hQ
  obtain ⟨GD, hGD, hGDc, -⟩ := t18wl_rule_good p D hDpre (hB D hD)
  have hid := (i11_isNormalizedLGF_id p).1
  have hlenD := s18_lengthMetric_ae_of_preStrong p hDpre (i11Law p) id hid.isLGFPlusCont
  have hregE := o1fs_reg_ae p hQ hE hEpre
  have hae : ∀ᵐ h ∂i11Law p, h ∈ o1wMidRW p D E c ARev ρ b₂ x j →
      h ∈ o1wWitAt p D E c₀ w r (o1wMid x ((64 : ℝ) ^ j)) := by
    filter_upwards [hlow.2, hup.2, hGD, hlenD, hregE, t18wl_rec_eq_scale_ae p D hDpre,
      t18wl_rec_eq_scale_ae p E hEpre] with h hl hu hgD hlD hrE hsDh hsEh
    intro hmid
    have hkpos : 0 < Real.exp (p.ξ.1 * -sphereAvg h r w) := Real.exp_pos _
    have hcomp : MetricComparable (D h).toExtMetric (E h).toExtMetric cs (max Cs cs) :=
      ⟨hcs, le_max_right _ _, fun x y => hl x y, fun x y => (hu x y).trans
        (by gcongr; exacts [le_max_left _ _, le_rfl])⟩
    have hcomp' : MetricComparable (D (t18wlRec r w h)).toExtMetric
        (E (t18wlRec r w h)).toExtMetric cs (max Cs cs) := by
      rw [hsDh r w, hsEh r w]
      exact o1w_comparable_scale hkpos hcomp
    have hlen' : S18LengthMetricInput (D (t18wlRec r w h)).toExtMetric := by
      rw [hsDh r w]
      exact t18o3_isLength_scale _ _ hkpos hlD
    have hW' : O1MidWitness (E (t18wlRec r w h)).toExtMetric (D (t18wlRec r w h)).toExtMetric x
        ((64 : ℝ) ^ j) (ρ * b₂)
        (i11RawUnit p c ((64 : ℝ) ^ j) x h * Real.exp (p.ξ.1 * -sphereAvg h r w)) (ARev / ρ) := by
      rw [hsDh r w, hsEh r w]
      exact o1w_midWitness_scale hkpos hmid
    exact o1w_loc_det (D (t18wlRec r w h)) (E (t18wlRec r w h)).toExtMetric hcomp' hlen'
      (hGDc h hgD r w) (hrE r w).2.2.1 (zpow_pos (by norm_num) j) hρb hcc hW'
  have hnull : i11Law p (o1wMidRW p D E c ARev ρ b₂ x j ∩
      (o1wWitAt p D E c₀ w r (o1wMid x ((64 : ℝ) ^ j)))ᶜ) = 0 := by
    rw [ae_iff] at hae
    refine measure_mono_null (fun h hh => ?_) hae
    exact fun himp => hh.2 (himp hh.1)
  rw [hnull]
  exact zero_le

/-- **`O1WitnessInputAll` holds** (Lemma 13.30's witnesses with exit tests, amplified into the trial shell). -/
theorem o1wit_holds (p : Parameters) : O1WitnessInputAll p :=
  o1wit_of_midLoc p (o1w_midLoc_holds p)

/-- **`O1RealDataProbInputAll` from (ii) and (iii)** (piece (i) is now proved). -/
theorem o1wit_realData (p : Parameters) (Hii : O1PortsInputAll p) (Hiii : O1AssemblyInputAll p) :
    O1RealDataProbInputAll p :=
  o1frame_realData_wit p Hii (o1wit_holds p) Hiii

end PositiveQMetric

#print axioms PositiveQMetric.o1w_unit_near
#print axioms PositiveQMetric.o1wU_cr
#print axioms PositiveQMetric.o1wU_sep
#print axioms PositiveQMetric.o1wit_of_midLoc
#print axioms PositiveQMetric.o1w_midLoc_holds
#print axioms PositiveQMetric.o1wit_holds
#print axioms PositiveQMetric.o1wit_realData
#print axioms PositiveQMetric.o1w_distRW_nullMeasurable
#print axioms PositiveQMetric.o1w_midRW_nullMeasurable
