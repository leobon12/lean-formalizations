import ChargeContinuity.R2Def
import ChargeContinuity.P5Det
import ChargeContinuity.SkelDSeam2
import StrongConfluence.SelInsert

/-!
# `StR2`, one site: minimizing paths as guarded paths; the clauses `span` and `alt`

`isRun_plateau`: a minimizing path of `w₀·(W·M)` in the annulus is a guarded path (`IsRun`) for `M` with `K = 1` in every part of the plateau on which `W = 1`; `ℓ` is its `w₀·W·M`-length. From this: `isSpanRun_shift` (the hypothesis of `StD6` for every change which vanishes on `5.5r ≤ |x-z| ≤ ρ`), `site_span`, `isQGeo_site`, `labS_of`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory PositiveQMetric StrongConfluence
open NonposCharge (intDist weylMet)
open StrongConfluence.Tkt (Reg)
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.R2
variable {d : ℕ} {M : ExtMetric (Space d)} {W w₀ : Space d → ℝ} {Q : ℝ → Space d} {a b pw : ℝ}

theorem plat_subset : platA d ⊆ annA d := fun x hx => by
  have := mem_platA.1 hx
  exact mem_annA.2 ⟨by linarith, by linarith⟩

section Run
variable (hM : Reg M) (hW : Continuous W) (hpos : ∀ x, 0 < W x) (hw : IsBdyWeight (annA d) w₀ pw (platA d))
include hM hW hpos hw

theorem isRun_plateau (hQ : IsMin (weylMet M W) w₀ (annA d) Q a b) {G F : Set (Space d)} (hGF : G ⊆ F) (hF : F ⊆ platA d) (h1 : ∀ x ∈ F, W x = 1) : IsRun M G F 1 Q (P5.wl (weylMet M W) w₀ Q a) a b := by
  have hM' := hM.weyl hW hpos
  have hc := A6.bdy_cont hw
  have hp := A6.bdy_pos hw
  have hs := P5.wl_spec hM' hc hp hQ
  refine ⟨hQ.curve.1, NonposCharge.Proofs.isCurve_continuousOn hM' hQ.curve, fun q hq e he hqe => (hs q e hq.1 hqe he.2).1, fun s s' h2 h3 h4 hm => ?_, fun s s' h2 h3 h4 hG hG' => ?_⟩
  · have hP' := A7.isPath_sub hQ.toIsPath h2 h3 h4
    have hP : IsPath M Q s s' := let h := (Tkt.weylMet_curve hM hW hpos).1 ⟨hP'.curve, hP'.finite⟩; ⟨h.1, h.2⟩
    refine ⟨hP, ?_⟩
    rw [← (hs s s' h2 h3 h4).2, ← wlen_one hP, A6.wlen_congr hP (w' := W) fun τ hτ => (h1 _ (hGF (hm hτ))).symm, A7.wlen_eq hM hW hpos hP]
    refine le_trans (le_of_eq ?_) (A6.le_wlen hP' (c := 1) fun τ hτ => hw.one_le _ (hQ.mapsTo ⟨h2.trans hτ.1, hτ.2.trans h4⟩))
    rw [ENNReal.ofReal_one, one_mul]
  · rw [← (hs s s' h2 h3 h4).2, (A6.isMin_sub hM' hc hp hQ h2 h3 h4).eq, ← Sel.intDist_weylMet_of_one hM hW hpos h1]
    exact P5.wdist_upp (hF.trans plat_subset) one_pos (fun y hy => (hw.plateau y (hF hy)).le) _ _

theorem spn_le_rspan (hQ : IsMin (weylMet M W) w₀ (annA d) Q a b) (B : Set (Space d)) : spn (weylMet M W) Q a b B ≤ ENNReal.ofReal (rspan Q (P5.wl (weylMet M W) w₀ Q a) a b B) := by
  unfold spn rspan
  split_ifs with hn
  · obtain ⟨h1, h2, h3⟩ := visits_bounds hn
    rw [← (P5.wl_spec (hM.weyl hW hpos) (A6.bdy_cont hw) (A6.bdy_pos hw) hQ _ _ h1 h2 h3).2]
    refine le_trans (le_of_eq ?_) (A6.le_wlen (A7.isPath_sub hQ.toIsPath h1 h2 h3) (c := 1) fun τ hτ => hw.one_le _ (hQ.mapsTo ⟨h1.trans hτ.1, hτ.2.trans h3⟩))
    rw [ENNReal.ofReal_one, one_mul]
  · exact zero_le

theorem rspan_le_cost (hQ : IsMin (weylMet M W) w₀ (annA d) Q a b) {U : ℝ} (hU : 0 ≤ U) (h : wlen (weylMet M W) w₀ Q a b ≤ ENNReal.ofReal U) (B : Set (Space d)) : rspan Q (P5.wl (weylMet M W) w₀ Q a) a b B ≤ U := by
  have hs := P5.wl_spec (hM.weyl hW hpos) (A6.bdy_cont hw) (A6.bdy_pos hw) hQ
  refine (rspan_le hQ.curve.1 (fun q hq e he hqe => (hs q e hq.1 hqe he.2).1) B).trans ?_
  rwa [(hs a b le_rfl hQ.curve.1 le_rfl).2, ENNReal.ofReal_le_ofReal_iff hU] at h

end Run

/-! ### The radii -/

theorem rad_split {A : ℝ} (hA : 2 ≤ A) {k j m : ℕ} (h : k + m ≤ j) : 2 ^ m * Skel.rad A j ≤ Skel.rad A k := by
  have hA0 : 0 < A := by linarith
  have h1 : Skel.rad A k = A ^ (j - k) * Skel.rad A j := by
    unfold Skel.rad
    rw [← zpow_natCast A (j - k), ← zpow_add₀ hA0.ne']; congr 1; omega
  rw [h1]
  refine mul_le_mul_of_nonneg_right ?_ (Skel.rad_pos hA0 j).le
  calc (2 : ℝ) ^ m ≤ 2 ^ (j - k) := pow_le_pow_right₀ one_le_two (by omega)
    _ ≤ _ := by gcongr

theorem rad_zero (A : ℝ) : Skel.rad A 0 = 1 := by simp [Skel.rad]

theorem rho_small {A : ℝ} (hA : 2 ≤ A) {n : ℕ} (hn : 24 ≤ n) : Skel.rho A n ≤ 1 / 20 := by
  have := rad_split hA (k := 0) (j := n / 2) (m := 12) (by omega)
  rw [rad_zero] at this
  unfold Skel.rho
  linarith

theorem ctr_near {w A : ℝ} (hw : 0 < w) (hw' : d * w ≤ 1 / 1000) (hA : 2 ≤ A) {n j : ℕ} (hj : j ≤ 2 * n) (x : Space d) : ‖ctr w A n j x - x‖ ≤ Skel.rad A j / 1000 := by
  have h1 : ‖ctr w A n j x - x‖ ≤ d * w * Skel.rad A j := Sep.norm_site_sub_le hw (by linarith) (by exact_mod_cast hj) x
  have h2 := mul_le_mul_of_nonneg_right hw' (Skel.rad_pos (by linarith : (0 : ℝ) < A) j).le
  linarith

/-! ### The clause `span` -/

section Site
variable {w A : ℝ} {n i : ℕ} {x : Space d}

/-- the bands and buffers of the levels in `(i-⌊n/3⌋, i]` are in `5.5r_i ≤ |x-z_i| ≤ ρ_n` and in the plateau -/
theorem buffer (hw : 0 < w) (hw' : d * w ≤ 1 / 1000) (hA : 2 ≤ A) (hn : 24 ≤ n) (hi : n ≤ i) (hi' : i ≤ 2 * n) (hx : 139 / 100 ≤ ‖ctr w A n i x‖ ∧ ‖ctr w A n i x‖ ≤ 161 / 100) {j : ℕ} (hj : j ∈ Finset.Ioc (i - n / 3) i) :
    ‖ctr w A n j x - ctr w A n i x‖ ≤ Skel.rad A j / 500 ∧ 16 * Skel.rad A j ≤ Skel.rho A n ∧
      ∀ y ∈ oband .round (ctr w A n j x) (Skel.rad A j) (11 / 2) 8, 11 / 2 * Skel.rad A i ≤ ‖y - ctr w A n i x‖ ∧ ‖y - ctr w A n i x‖ ≤ Skel.rho A n ∧ y ∈ platA d := by
  obtain ⟨hj1, hj2⟩ := Finset.mem_Ioc.1 hj
  have hA0 : 0 < A := by linarith
  have hr := Skel.rad_pos hA0 j
  have h1 := ctr_near hw hw' hA (hj2.trans hi') x
  have h2 := ctr_near hw hw' hA hi' x
  have h3 := rad_split hA (k := n / 2) (j := j) (m := 4) (by omega)
  have h4 : Skel.rad A i ≤ Skel.rad A j := by simpa using rad_split hA (k := j) (j := i) (m := 0) (by omega)
  have h5 : ‖ctr w A n j x - ctr w A n i x‖ ≤ Skel.rad A j / 500 := by
    have := norm_sub_le (ctr w A n j x - x) (ctr w A n i x - x)
    rw [sub_sub_sub_cancel_right] at this; linarith
  have h6 : 16 * Skel.rad A j ≤ Skel.rho A n := by unfold Skel.rho; linarith
  refine ⟨h5, h6, fun y hy => ?_⟩
  have hy1 : Skel.rad A j * (11 / 2) < ‖y - ctr w A n j x‖ := hy.1
  have hy2 : ‖y - ctr w A n j x‖ < Skel.rad A j * 8 := hy.2
  have e1 : ‖y - ctr w A n i x‖ ≤ ‖y - ctr w A n j x‖ + ‖ctr w A n j x - ctr w A n i x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have e2 : ‖y - ctr w A n j x‖ ≤ ‖y - ctr w A n i x‖ + ‖ctr w A n j x - ctr w A n i x‖ := by
    rw [norm_sub_rev (ctr w A n j x)]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h7 : ‖y - ctr w A n i x‖ ≤ Skel.rho A n := by linarith
  refine ⟨?_, h7, ?_⟩
  · rcases hj2.eq_or_lt with rfl | hlt
    · linarith
    · have := rad_split hA (k := j) (j := i) (m := 1) (by omega)
      linarith
  · have h8 := rho_small hA hn
    have e3 := norm_sub_norm_le y (ctr w A n i x)
    have e4 := norm_sub_norm_le (ctr w A n i x) y
    rw [norm_sub_rev] at e4
    exact mem_platA.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- **the hypothesis of `StD6`** for a minimizing path after a change which vanishes on `5.5r_i ≤ |x-z_i| ≤ ρ_n` -/
theorem isSpanRun_shift (hM : Reg M) (hW : Continuous W) (hpos : ∀ x, 0 < W x) (hw₀ : IsBdyWeight (annA d) w₀ pw (platA d)) (hw : 0 < w) (hw' : d * w ≤ 1 / 1000) (hA : 2 ≤ A) (hn : 24 ≤ n) (hi : n ≤ i) (hi' : i ≤ 2 * n)
    (hx : 139 / 100 ≤ ‖ctr w A n i x‖ ∧ ‖ctr w A n i x‖ ≤ 161 / 100) {U : ℝ} (hU : 0 ≤ U) (hUn : U ≤ Real.exp (1 * n)) (h1 : ∀ y, 11 / 2 * Skel.rad A i ≤ ‖y - ctr w A n i x‖ → ‖y - ctr w A n i x‖ ≤ Skel.rho A n → W y = 1)
    (hQ : IsMin (weylMet M W) w₀ (annA d) Q a b) (ha : Skel.rho A n ≤ ‖Q a - ctr w A n i x‖) (hb : Skel.rho A n ≤ ‖Q b - ctr w A n i x‖) (hcost : wlen (weylMet M W) w₀ Q a b ≤ ENNReal.ofReal U) :
    IsSpanRun M w A 1 1 n i x Q (P5.wl (weylMet M W) w₀ Q a) a b := by
  have hrun := isRun_plateau hM hW hpos hw₀ hQ (Subset.rfl : (∅ : Set (Space d)) ⊆ ∅) (empty_subset _) (fun _ h => absurd h (notMem_empty _))
  have hA0 : 0 < A := by linarith
  refine ⟨hrun.le, hrun.cont, hrun.mono, fun j hj => ?_, fun j hj => ?_, (rspan_le_cost hM hW hpos hw₀ hQ hU hcost _).trans hUn⟩
  · obtain ⟨h2, h3, -⟩ := buffer hw hw' hA hn hi hi' hx hj
    have hr := Skel.rad_pos hA0 j
    have key : ∀ y : Space d, Skel.rho A n ≤ ‖y - ctr w A n i x‖ → 8 * Skel.rad A j ≤ ‖y - ctr w A n j x‖ := fun y hy => by
      have := norm_sub_le_norm_sub_add_norm_sub y (ctr w A n j x) (ctr w A n i x)
      linarith
    exact ⟨key _ ha, key _ hb⟩
  · obtain ⟨-, -, h4⟩ := buffer hw hw' hA hn hi hi' hx hj
    have hr := Skel.rad_pos hA0 j
    refine isRun_plateau hM hW hpos hw₀ hQ (fun y hy => ?_) (fun y hy => (h4 y hy).2.2) fun y hy => h1 y (h4 y hy).1 (h4 y hy).2.1
    have hy1 : Skel.rad A j * 6 ≤ ‖y - ctr w A n j x‖ ∧ ‖y - ctr w A n j x‖ ≤ Skel.rad A j * 7 := hy
    exact ⟨by change Skel.rad A j * (11 / 2) < ‖y - ctr w A n j x‖; linarith, by change ‖y - ctr w A n j x‖ < Skel.rad A j * 8; linarith⟩

/-- **the clause `span`** from the conclusion of `StD6` -/
theorem site_span (hM : Reg M) (hW : Continuous W) (hpos : ∀ x, 0 < W x) (hw₀ : IsBdyWeight (annA d) w₀ pw (platA d)) (hw : 0 < w) (hw' : d * w ≤ 1 / 1000) (hA : 2 ≤ A) (hn : 24 ≤ n) (hi : n ≤ i) (hi' : i ≤ 2 * n)
    (hx : 139 / 100 ≤ ‖ctr w A n i x‖ ∧ ‖ctr w A n i x‖ ≤ 161 / 100) {U T : ℝ} (hU : 0 ≤ U) (hUn : U ≤ Real.exp (1 * n)) (h1 : ∀ y, 11 / 2 * Skel.rad A i ≤ ‖y - ctr w A n i x‖ → ‖y - ctr w A n i x‖ ≤ Skel.rho A n → W y = 1)
    (h6 : ∀ (γ : ℝ → Space d) (ℓ : ℝ → ℝ) (s₀ s₁ : ℝ), IsSpanRun M w A 1 1 n i x γ ℓ s₀ s₁ → rspan γ ℓ s₀ s₁ (Metric.closedBall (ctr w A n i x) (5 * Skel.rad A i)) ≤ T)
    (hQ : IsMin (weylMet M W) w₀ (annA d) Q a b) (ha : Skel.rho A n ≤ ‖Q a - ctr w A n i x‖) (hb : Skel.rho A n ≤ ‖Q b - ctr w A n i x‖) (hcost : wlen (weylMet M W) w₀ Q a b ≤ ENNReal.ofReal U) :
    spn (weylMet M W) Q a b (Metric.closedBall (ctr w A n i x) (5 * Skel.rad A i)) ≤ ENNReal.ofReal T :=
  (spn_le_rspan hM hW hpos hw₀ hQ _).trans (ENNReal.ofReal_le_ofReal (h6 _ _ _ _ (isSpanRun_shift hM hW hpos hw₀ hw hw' hA hn hi hi' hx hU hUn h1 hQ ha hb hcost)))

end Site

/-! ### The labels -/

/-- a minimizing path of `w₀·M` is a geodesic for comparisons in every part `F` of the plateau -/
theorem isQGeo_plateau (hM : Reg M) (hw₀ : IsBdyWeight (annA d) w₀ pw (platA d)) (hQ : IsMin M w₀ (annA d) Q a b) {F : Set (Space d)} (hF : F ⊆ platA d) : IsQGeo M F 1 Q a b := by
  refine ⟨hQ.toIsPath, fun s t hs hst ht _ _ => ?_⟩
  refine le_trans (le_trans (le_of_eq ?_) (A6.le_wlen (A7.isPath_sub hQ.toIsPath hs hst ht) (c := 1) fun τ hτ => hw₀.one_le _ (hQ.mapsTo ⟨hs.trans hτ.1, hτ.2.trans ht⟩))) ?_
  · rw [ENNReal.ofReal_one, one_mul]
  · rw [(A6.isMin_sub hM (A6.bdy_cont hw₀) (A6.bdy_pos hw₀) hQ hs hst ht).eq]
    exact P5.wdist_upp (hF.trans plat_subset) one_pos (fun y hy => (hw₀.plateau y (hF hy)).le) _ _

/-- **`TwoEnt` gives a label**: the Weyl rule is used only for changes which vanish off the shell -/
theorem labS_of {𝔇 𝔈 : C(Space d, ℝ) → ExtMetric (Space d)} {t s v g₀ bv A₀ uM uN : ℝ} {z : Space d} {r : ℝ} {𝓛 : Finset (Space d → ℝ)} (hD : Reg (𝔇 0)) (hE : Reg (𝔈 0))
    (hDw : ∀ F : C(Space d, ℝ), OffShell F → 𝔇 F = weylMet (𝔇 0) fun x => Real.exp (t * F x)) (hEw : ∀ F : C(Space d, ℝ), OffShell F → 𝔈 F = weylMet (𝔈 0) fun x => Real.exp (s * F x))
    (hr : 0 < r) (hr' : r ≤ 1 / 20) (hz : 139 / 100 ≤ ‖z‖ ∧ ‖z‖ ≤ 161 / 100) (hv : 0 < v) (hv1 : v < 1 / 100) (hg : 0 ≤ g₀) (hA : 0 ≤ A₀) (hM : 0 < uM) (hratio : uN ≤ (1 + v) * uM)
    (hc : ∀ f ∈ 𝓛, Continuous f) (hsupp : ∀ f ∈ 𝓛, ∀ x, f x ≠ 0 → ‖x‖ < 1) (h : TwoEnt (𝔇 0) (𝔈 0) t s 𝓛 z r uM uN A₀ g₀ bv v)
    {P : ℝ → Space d} {u₁ u₂ : ℝ} (hP : IsQGeo (𝔇 0) (insR z r) 1 P u₁ u₂) (h1 : 5 * r ≤ ‖P u₁ - z‖) (h2 : 5 * r ≤ ‖P u₂ - z‖) (hsp : spn (𝔇 0) P u₁ u₂ (Metric.closedBall z (5 * r)) ≤ ENNReal.ofReal (A₀ * uM))
    (hhit : (visits P u₁ u₂ (Metric.closedBall z (r / 1000))).Nonempty) : ∃ f : C(Space d, ℝ), ⇑f ∈ 𝓛 ∧ IsLab 𝔇 𝔈 v g₀ bv A₀ uM z r f P u₁ u₂ := by
  set 𝔇' : C(Space d, ℝ) → ExtMetric (Space d) := fun F => weylMet (𝔇 0) fun x => Real.exp (t * F x) with hD'
  set 𝔈' : C(Space d, ℝ) → ExtMetric (Space d) := fun F => weylMet (𝔈 0) fun x => Real.exp (s * F x) with hE'
  have e1 : 𝔇' 0 = 𝔇 0 := (hDw 0 offShell_zero).symm
  have e2 : 𝔈' 0 = 𝔈 0 := (hEw 0 offShell_zero).symm
  obtain ⟨f, hf, hl⟩ := isLab_of_twoEnt (𝔇 := 𝔇') (𝔈 := 𝔈') (by rwa [e1]) (by rwa [e2]) (fun F => by rw [e1]) (fun F => by rw [e2]) hr hv hv1 hg hA hM hratio hc (by rwa [e1, e2]) (by rwa [e1]) h1 h2 (by rwa [e1]) hhit
  have hplc : OffShell (plc f z r) := fun x hx => by
    have h3 := hsupp _ hf (r⁻¹ • (x - z)) hx
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), inv_mul_lt_iff₀ hr, mul_one] at h3
    have e3 := norm_sub_norm_le x z
    have e4 := norm_sub_norm_le z x
    rw [norm_sub_rev] at e4
    constructor <;> linarith [hz.1, hz.2]
  refine ⟨f, hf, ?_, fun f' h3 h4 Q a b h5 h6 h7 h8 => ?_⟩
  · have := hl.gain
    rwa [e1, show 𝔇' (plc f z r) = 𝔇 (plc f z r) from (hDw _ hplc).symm] at this
  · have hsum : OffShell (plc f z r + f') := fun x hx => by
      by_cases h9 : plc f z r x = 0
      · exact h4 x fun h10 => hx (by rw [ContinuousMap.add_apply, h9, h10, add_zero])
      · exact hplc x h9
    have e3 : 𝔇' (plc f z r + f') = 𝔇 (plc f z r + f') := (hDw _ hsum).symm
    have e4 : 𝔈' (plc f z r + f') = 𝔈 (plc f z r + f') := (hEw _ hsum).symm
    have := hl.alt f' h3 h4 Q a b (by rwa [e3]) h6 h7 (by rwa [e3])
    rwa [e1, e3, e4] at this

end ChargeContinuity.R2
