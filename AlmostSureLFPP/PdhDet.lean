import AlmostSureLFPP.SkelD1
import AlmostSureLFPP.DirWeyl
import AlmostSureLFPP.LocCore
import NonposCharge.Proofs.S09StaA
import NonposCharge.Proofs.S07LipLen

/-!
# D3 for the heat kernel, third file: distances in open cubes from distances in the space, for one realization

`χ` is a function with values in `[0,1]`, `0` on `C_r` and `1` on the layer `s ≤ |x| ≤ t`, `r < s < t`. With the weights `e^{ψkχ}`, `k → ∞`, the distance of two points in the whole space is a lower bound for the distance in the open cube of radius `r` and an upper bound for the distance in the open cube of radius `t`
(curves which leave this cube cross the layer).
* `le_iSup_wt`: `D(x,y; B_t) ≤ sup_k (e^{ψkχ}·D)(x,y)`; `wt_le`: `(e^{ψkχ}·D)(x,y) ≤ D(x,y; B_r)`.
* `limsup_le`, `le_liminf`: if `c_n T_n → D` in the lsc topology and `c_n (e^{ψg_n}T_n)(x,y) → (e^{ψkχ}·D)(x,y)`, `g_n → kχ` uniformly, for all `k`, then `limsup c_n T_n(x,y; B_t) ≤ D(x,y; B_r)` and `D(x,y; B_t) ≤ liminf c_n T_n(x,y; B_r)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal

namespace AlmostSureLFPP.Pdh
variable {d : ℕ}

theorem le_of_setDist (F : ExtMetric (Space d)) {A B : Set (Space d)} {x y : Space d} (h1 : x ∈ A) (h2 : y ∈ B) : setDist F A B ≤ F (x, y) := iInf₂_le_of_le x h1 (iInf₂_le y h2)

/-- the maximum norm -/
def nrm (x : Space d) : ℝ := ‖WithLp.ofLp x‖

theorem continuous_nrm : Continuous (nrm : Space d → ℝ) := (PiLp.continuous_ofLp 2 _).norm

theorem mem_obox {x : Space d} {r : ℝ} (hr : 0 < r) : x ∈ obox (0 : Space d) r ↔ nrm x < r := mem_obox_iff hr

theorem mem_lsph {x : Space d} {r : ℝ} (hr : 0 < r) : x ∈ lsph (0 : Space d) r ↔ nrm x = r := mem_lsph_zero_iff hr

/-- `e^{ψg}·F` -/
def wt (ψ : ℝ) (F : ExtMetric (Space d)) (g : Space d → ℝ) : ExtMetric (Space d) := weylMet F fun x => Real.exp (ψ * g x)

section
variable {ψ : ℝ} {F : ExtMetric (Space d)} {g : Space d → ℝ}

theorem cont_exp (ψ : ℝ) (hg : Continuous g) : Continuous fun x => Real.exp (ψ * g x) := Real.continuous_exp.comp (continuous_const.mul hg)

theorem wt_reg (hF : IsLocallyRegular F) (hg : Continuous g) : IsLocallyRegular (wt ψ F g) := weylMet_isLocallyRegular hF (cont_exp ψ hg) fun _ => Real.exp_pos _

theorem dist_univ (hF : IsLocallyRegular F) (x y : Space d) : NonposCharge.intDist F univ x y = F (x, y) := ST.intDist_univ hF.isLength x y

theorem wt_le_mul (hψ : 0 ≤ ψ) (hF : IsLocallyRegular F) (hg : Continuous g) {U : Set (Space d)} {η : ℝ} (hU : ∀ z ∈ U, g z ≤ η) (x y : Space d) :
    wt ψ F g (x, y) ≤ ENNReal.ofReal (Real.exp (ψ * η)) * NonposCharge.intDist F U x y := by
  rw [← dist_univ (wt_reg hF hg)]
  exact (NonposCharge.Proofs.intDist_anti _ (subset_univ U) x y).trans (intDist_weylMet_le_mul hF (cont_exp ψ hg) (fun _ => Real.exp_pos _) (Real.exp_pos _) (fun z hz => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hU z hz) hψ)) x y)

/-- A distance for `e^{ψg}·F` below the cost of the layer is attained inside the cube. -/
theorem intDist_le_wt (hψ : 0 ≤ ψ) (hF : IsLocallyRegular F) (hg : Continuous g) {s t k η : ℝ} (hs : 0 < s) (hst : s ≤ t) {c : ℝ≥0∞} (hc : c ≤ setDist F (lsph 0 s) (lsph 0 t))
    (hk : ∀ z, s ≤ nrm z → nrm z ≤ t → k ≤ g z) (hη : ∀ z, -η ≤ g z) {x y : Space d} (hx : nrm x ≤ s) (h : wt ψ F g (x, y) < ENNReal.ofReal (Real.exp (ψ * k)) * c) :
    NonposCharge.intDist F (obox 0 t) x y ≤ ENNReal.ofReal (Real.exp (ψ * η)) * wt ψ F g (x, y) := by
  have ht : 0 < t := hs.trans_le hst
  have hW := wt_reg (ψ := ψ) hF hg
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε0 : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (-(ψ * η))) * ε := ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' (ENNReal.coe_pos.2 hε).ne'
  have h1 : NonposCharge.intDist (wt ψ F g) univ x y < min (ENNReal.ofReal (Real.exp (ψ * k)) * c) (wt ψ F g (x, y) + ENNReal.ofReal (Real.exp (-(ψ * η))) * ε) := by
    rw [dist_univ hW]
    exact lt_min h (ENNReal.lt_add_right (h.trans_le le_top).ne hε0.ne')
  obtain ⟨l, P, hl, -, h0, h2, hlc, hlip⟩ := NonposCharge.Proofs.exists_unit_path h1
  have hL := NonposCharge.Proofs.lip_iff.2 hlip
  have hP : (wt ψ F g).IsCurve P 0 l := ⟨hl, hL.continuousOn⟩
  have hlen : (wt ψ F g).len P 0 l ≤ ENNReal.ofReal l := by simpa using NonposCharge.Proofs.len_le_of_lip hL
  have hPc : ContinuousOn P (Icc 0 l) := isCurve_continuousOn hW hP
  have hin : MapsTo P (Icc 0 l) (obox 0 t) := fun τ hτ => by
    by_contra h3
    have h4 : t ≤ nrm (P τ) := not_lt.1 fun h5 => h3 ((mem_obox ht).2 h5)
    obtain ⟨u, v, hu, huv, hv, h5, h6, h7⟩ := Loc.exists_crossing (h := fun τ => nrm (P τ)) (continuous_nrm.comp_continuousOn hPc) hst (h0 ▸ hx) hτ h4
    have h8 : MapsTo P (Icc u v) {z | s ≤ nrm z ∧ nrm z ≤ t} := fun σ hσ => h7 σ hσ
    have h9 := NonposCharge.Proofs.intDist_le_len ⟨huv, hP.2.mono (Icc_subset_Icc hu hv)⟩ h8
    have h10 := (mul_le_intDist_weylMet hF (cont_exp ψ hg) (fun _ => Real.exp_pos _) (U := {z | s ≤ nrm z ∧ nrm z ≤ t}) (m := Real.exp (ψ * k)) (fun z hz => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hk z hz.1 hz.2) hψ)) (P u) (P v)).trans h9
    have h11 : c ≤ NonposCharge.intDist F {z | s ≤ nrm z ∧ nrm z ≤ t} (P u) (P v) := by
      refine (hc.trans (le_of_setDist F ((mem_lsph hs).2 h5) ((mem_lsph ht).2 h6))).trans ?_
      rw [← dist_univ hF]; exact NonposCharge.Proofs.intDist_anti _ (subset_univ _) _ _
    have h12 := (mul_le_mul_right h11 _).trans (h10.trans ((Bind.len_mono _ P hu hv).trans hlen))
    exact (hlc.trans_le (min_le_left _ _)).not_ge h12
  have h3 := (mul_le_intDist_weylMet hF (cont_exp ψ hg) (fun _ => Real.exp_pos _) (U := obox 0 t) (m := Real.exp (-(ψ * η))) (fun z _ => Real.exp_le_exp.2 (by rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (hη z) hψ)) (P 0) (P l)).trans ((NonposCharge.Proofs.intDist_le_len hP hin).trans hlen)
  rw [h0, h2] at h3
  have h4 := mul_le_mul_right (h3.trans (hlc.trans_le (min_le_right _ _)).le) (ENNReal.ofReal (Real.exp (ψ * η)))
  have e : ENNReal.ofReal (Real.exp (ψ * η)) * ENNReal.ofReal (Real.exp (-(ψ * η))) = 1 := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]
  rwa [← mul_assoc, e, one_mul, mul_add, ← mul_assoc, e, one_mul] at h4

/-- the crossing cost of a layer is positive -/
theorem cross_pos (hF : IsLocallyRegular F) {s t : ℝ} (hs : 0 < s) (hst : s < t) : 0 < setDist F (lsph (0 : Space d) s) (lsph 0 t) := by
  refine (hF.escape_pos _ (isCompact_lsph 0 s) (t - s) (by linarith)).trans_le (le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_)
  refine iInf₂_le_of_le x hx (iInf₂_le_of_le y (fun h => ?_) le_rfl)
  have h1 : nrm (y - x) < t - s := (pi_norm_lt_iff (by linarith)).2 fun i => h i
  have h2 : nrm y ≤ nrm (y - x) + nrm x := by
    have := norm_add_le (WithLp.ofLp (y - x)) (WithLp.ofLp x)
    rwa [← WithLp.ofLp_add, sub_add_cancel] at this
  rw [(mem_lsph hs).1 hx, (mem_lsph (hs.trans hst)).1 hy] at h2
  linarith

end

/-! ### The weights `kχ` -/

/-- `χ` is `0` on `C_r` and `1` on the layer `s ≤ |x| ≤ t` -/
structure Bump (r s t : ℝ) (χ : C(Space d, ℝ)) : Prop where
  pos : 0 < r
  lt₁ : r < s
  lt₂ : s < t
  nonneg : ∀ x, 0 ≤ χ x
  zero : ∀ x, nrm x ≤ r → χ x = 0
  one : ∀ x, s ≤ nrm x → nrm x ≤ t → χ x = 1

theorem exists_exp_gt {ψ : ℝ} (hψ : 0 < ψ) {c M : ℝ≥0∞} (hc : 0 < c) (hM : M ≠ ∞) (b : ℝ) : ∃ k : ℕ, M < ENNReal.ofReal (Real.exp (ψ * (k - b))) * c := by
  obtain ⟨c', h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hc
  have hc' : 0 < c' := ENNReal.ofReal_pos.1 (lt_of_le_of_lt bot_le h2.1)
  have h3 : Tendsto (fun k : ℕ => Real.exp (ψ * ((k : ℝ) - b)) * c') atTop atTop :=
    (Real.tendsto_exp_atTop.comp ((tendsto_atTop_add_const_right _ (-b) tendsto_natCast_atTop_atTop).const_mul_atTop hψ)).atTop_mul_const hc'
  obtain ⟨k, hk⟩ := (h3.eventually_gt_atTop M.toReal).exists
  refine ⟨k, lt_of_lt_of_le ?_ (mul_le_mul_right h2.2.le _)⟩
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact (ENNReal.lt_ofReal_iff_toReal_lt hM).2 hk

section
variable {ψ r s t : ℝ} {F : ExtMetric (Space d)} {χ : C(Space d, ℝ)}

theorem wt_le (hψ : 0 < ψ) (hF : IsLocallyRegular F) (hχ : Bump r s t χ) (k : ℕ) (x y : Space d) : wt ψ F (fun z => k * χ z) (x, y) ≤ NonposCharge.intDist F (obox 0 r) x y := by
  have h := wt_le_mul hψ.le hF (g := fun z => k * χ z) (continuous_const.mul χ.continuous) (U := obox 0 r) (η := 0) (fun z hz => by rw [hχ.zero z ((mem_obox hχ.pos).1 hz).le, mul_zero]) x y
  rwa [mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul] at h

theorem le_iSup_wt (hψ : 0 < ψ) (hF : IsLocallyRegular F) (hχ : Bump r s t χ) {x : Space d} (hx : nrm x ≤ s) (y : Space d) : NonposCharge.intDist F (obox 0 t) x y ≤ ⨆ k : ℕ, wt ψ F (fun z => k * χ z) (x, y) := by
  rcases eq_or_ne (⨆ k : ℕ, wt ψ F (fun z => k * χ z) (x, y)) ∞ with h | h
  · rw [h]; exact le_top
  have hs : 0 < s := hχ.pos.trans hχ.lt₁
  obtain ⟨k, hk⟩ := exists_exp_gt hψ (cross_pos hF hs hχ.lt₂) h 0
  have h1 := intDist_le_wt hψ.le hF (g := fun z => k * χ z) (continuous_const.mul χ.continuous) hs hχ.lt₂.le le_rfl (k := k - 0) (η := 0) (fun z h1 h2 => by rw [hχ.one z h1 h2]; simp) (fun z => by rw [neg_zero]; exact mul_nonneg (Nat.cast_nonneg _) (hχ.nonneg z)) hx
    ((le_iSup (fun k : ℕ => wt ψ F (fun z => k * χ z) (x, y)) k).trans_lt hk)
  rw [mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul] at h1
  exact h1.trans (le_iSup (fun k : ℕ => wt ψ F (fun z => k * χ z) (x, y)) k)

end

/-! ### Limits -/

/-- the convergence of the distances of `x, y` for the weights `kχ` -/
def WConv (ψ : ℝ) (c : ℕ → ℝ) (φ : ℕ → C(Space d, ℝ)) (D : ExtMetric (Space d)) (χ : C(Space d, ℝ)) (x y : Space d) : Prop :=
  ∀ k : ℕ, ∃ g : ℕ → C(Space d, ℝ), (∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ z, |g n z - k * χ z| ≤ η) ∧
    Tendsto (fun n => ENNReal.ofReal (c n) * pathMet ψ (φ n + g n) (x, y)) atTop (𝓝 (wt ψ D (fun z => k * χ z) (x, y)))

section
variable {ψ r s t : ℝ} {D : LSCMetric (Space d)} {χ : C(Space d, ℝ)} {c : ℕ → ℝ} {φ : ℕ → C(Space d, ℝ)} {x y : Space d}

theorem eventually_cross (hd : 0 < d) (hD : IsLocallyRegular D.toExtMetric) (hc : ∀ n, 0 < c n) (h : Assembly.EpiConverges (fun n p => ENNReal.ofReal (c n) * lfppDist ψ (φ n) p) D) (hs : 0 < s) (hst : s < t) :
    ∃ c₀ : ℝ≥0∞, 0 < c₀ ∧ ∀ᶠ n in atTop, c₀ ≤ ENNReal.ofReal (c n) * setDist (pathMet ψ (φ n)) (lsph 0 s) (lsph 0 t) := by
  obtain ⟨c₀, h1, h2⟩ := exists_between (cross_pos hD hs hst)
  refine ⟨c₀, h1, ?_⟩
  have h3 := NonposCharge.Proofs.setDist_le_liminf (Skel.tendsto_scT.1 h) (isCompact_lsph (0 : Space d) s) (isCompact_lsph (0 : Space d) t)
  have he : ∀ n, setDist (Skel.scT ψ (c n) (φ n)) (lsph 0 s) (lsph 0 t) = ENNReal.ofReal (c n) * setDist (pathMet ψ (φ n)) (lsph 0 s) (lsph 0 t) := fun n => by
    have e : (lfppDist ψ (φ n)) = pathMet ψ (φ n) := funext fun p => (pathMet_apply ψ (φ n) p.1 p.2).symm
    rw [← e]
    exact setDist_mul _ (ENNReal.ofReal_pos.2 (hc n)).ne' ENNReal.ofReal_ne_top _ _ _
  simp only [he] at h3
  exact (eventually_lt_of_lt_liminf (lt_of_lt_of_le h2 h3)).mono fun n hn => hn.le

theorem limsup_le (hd : 0 < d) (hψ : 0 < ψ) (hD : IsLocallyRegular D.toExtMetric) (hc : ∀ n, 0 < c n) (h : Assembly.EpiConverges (fun n p => ENNReal.ofReal (c n) * lfppDist ψ (φ n) p) D) (hχ : Bump r s t χ)
    (hW : WConv ψ c φ D.toExtMetric χ x y) (hx : nrm x ≤ s) : limsup (fun n => ENNReal.ofReal (c n) * NonposCharge.intDist (pathMet ψ (φ n)) (obox 0 t) x y) atTop ≤ NonposCharge.intDist D.toExtMetric (obox 0 r) x y := by
  rcases eq_or_ne (NonposCharge.intDist D.toExtMetric (obox 0 r) x y) ∞ with h0 | h0
  · rw [h0]; exact le_top
  have hs : 0 < s := hχ.pos.trans hχ.lt₁
  obtain ⟨c₀, hc₀, hcr⟩ := eventually_cross hd hD hc h hs hχ.lt₂
  obtain ⟨k, hk⟩ := exists_exp_gt hψ hc₀ (ENNReal.add_ne_top.2 ⟨h0, ENNReal.one_ne_top⟩) 1
  obtain ⟨g, hg, hl⟩ := hW k
  have hlt : wt ψ D.toExtMetric (fun z => k * χ z) (x, y) < NonposCharge.intDist D.toExtMetric (obox 0 r) x y + 1 := (wt_le hψ hD hχ k x y).trans_lt (ENNReal.lt_add_right h0 one_ne_zero)
  refine le_trans (Dir.limsup_le_of_exp (v := fun n => ENNReal.ofReal (c n) * pathMet ψ (φ n + g n) (x, y)) fun η hη => ?_) (hl.limsup_eq.le.trans (wt_le hψ hD hχ k x y))
  filter_upwards [hcr, hg 1 one_pos, hg (η / ψ) (by positivity), hl.eventually (gt_mem_nhds hlt)] with n h1 h2 h3 h4
  have hcn : ENNReal.ofReal (c n) ≠ 0 := (ENNReal.ofReal_pos.2 (hc n)).ne'
  have e : pathMet ψ (φ n + g n) = wt ψ (pathMet ψ (φ n)) (g n) := pathMet_add ψ (φ n) (g n)
  rw [e] at h4 ⊢
  have h5 : wt ψ (pathMet ψ (φ n)) (g n) (x, y) < ENNReal.ofReal (Real.exp (ψ * (k - 1))) * setDist (pathMet ψ (φ n)) (lsph 0 s) (lsph 0 t) := by
    refine (ENNReal.mul_lt_mul_iff_right hcn ENNReal.ofReal_ne_top).1 ((h4.trans hk).trans_le ?_)
    rw [mul_left_comm]; exact mul_le_mul_right h1 _
  have h6 := intDist_le_wt hψ.le (pathMet_isLocallyRegular ψ (φ n)) (g n).continuous hs hχ.lt₂.le le_rfl (k := k - 1) (η := η / ψ) (fun z hz1 hz2 => by have := (abs_le.1 (h2 z)).1; rw [hχ.one z hz1 hz2] at this; linarith)
    (fun z => by have := (abs_le.1 (h3 z)).1; have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (hχ.nonneg z); linarith) hx h5
  rw [mul_div_cancel₀ _ hψ.ne'] at h6
  rw [mul_left_comm]
  exact mul_le_mul_right h6 _

theorem le_liminf (hψ : 0 < ψ) (hD : IsLocallyRegular D.toExtMetric) (hχ : Bump r s t χ) (hW : WConv ψ c φ D.toExtMetric χ x y) (hx : nrm x ≤ s) :
    NonposCharge.intDist D.toExtMetric (obox 0 t) x y ≤ liminf (fun n => ENNReal.ofReal (c n) * NonposCharge.intDist (pathMet ψ (φ n)) (obox 0 r) x y) atTop := by
  refine (le_iSup_wt hψ hD hχ hx y).trans (iSup_le fun k => ?_)
  obtain ⟨g, hg, hl⟩ := hW k
  refine hl.liminf_eq.ge.trans (Dir.liminf_le_of_exp fun η hη => ?_)
  filter_upwards [hg (η / ψ) (by positivity)] with n h3
  have e : pathMet ψ (φ n + g n) = wt ψ (pathMet ψ (φ n)) (g n) := pathMet_add ψ (φ n) (g n)
  have h6 := wt_le_mul hψ.le (pathMet_isLocallyRegular ψ (φ n)) (g n).continuous (U := obox 0 r) (η := η / ψ) (fun z hz => by have := (abs_le.1 (h3 z)).2; rw [hχ.zero z ((mem_obox hχ.pos).1 hz).le] at this; linarith) x y
  rw [mul_div_cancel₀ _ hψ.ne', ← e] at h6
  rw [mul_left_comm]
  exact mul_le_mul_right h6 _

end

end AlmostSureLFPP.Pdh
