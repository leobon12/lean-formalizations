import AlmostSureLFPP.SkelB4
import AlmostSureLFPP.SkelD1
import AlmostSureLFPP.NzrMedian
import AlmostSureLFPP.NzrMetric
import NonposCharge.Proofs.S14AxPath
import NonposCharge.Proofs.S09LocPath
import NonposCharge.Proofs.S12GloB
import NonposCharge.Proofs.S10OneD

/-!
# Step B9, first file: crossings of shells, one realization

* `regular_of_curves`: an lsc separating length metric whose finite curves are Euclidean continuous is locally regular in the sense of `NonposCharge`.
* `exists_cross_geod`: a finite crossing cost `X(C_a, ∂C_b)` is the length of a curve in `C_b`.
* `gain`: partners with factor `k` for the geodesics of `F` give `G(C_{a+δ'}, ∂C_{b-δ'}) ≤ k F(C_a, ∂C_b)`.
* `cross_weyl_le`, `le_cross_weyl`: a weight `e^{ψg}` with `|g| ≤ η` on `C_b` changes the crossing cost at most by the factor `e^{±ψη}`; nothing is needed outside of `C_b`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open HigherDimLQGMetric (IsNormalizedLGF)
open scoped ENNReal

namespace AlmostSureLFPP.Nog
open Skel
open NonposCharge.Proofs (exists_unit_path len_le_of_lip lip_iff mem_cbox_zero_iff mem_lsph_zero_iff isCurve_continuousOn)
variable {d : ℕ}

/-- An lsc separating length metric whose finite curves are Euclidean continuous is locally regular; every `d`. (The proof is that of `NonposCharge.Proofs.isLocallyRegular_of_shells`.) -/
theorem regular_of_curves (D : LSCMetric (Space d)) (hlen : D.toExtMetric.IsLength) (hcurve : EucCont D.toExtMetric) : IsLocallyRegular D.toExtMetric where
  isLength := hlen
  lsc_below V _ := by
    refine ⟨1, one_pos, fun x y x₀ y₀ _ _ _ _ hx hy _ => ?_⟩
    have h1 : Tendsto (fun n => (x n, y n)) atTop (𝓝 (x₀, y₀)) := hx.prodMk_nhds hy
    exact (lowerSemicontinuousAt_iff_le_liminf.1 (D.lowerSemicontinuous (x₀, y₀))).trans (liminf_le_liminf_of_le h1)
  escape_pos V hV ϱ hϱ := by
    have hw : ∀ x y, D (x, y) = weyl D.toExtMetric (fun _ => (1 : ℝ)) (x, y) := fun x y => by
      rw [weyl_const _ hlen one_pos, ENNReal.ofReal_one, one_mul]; rfl
    let g : Space d × (Fin d → ℝ) → Space d × Space d := fun q => (q.1, q.1 + WithLp.toLp 2 q.2)
    have hg : Continuous g := continuous_fst.prodMk (continuous_fst.add ((PiLp.continuous_toLp 2 _).comp continuous_snd))
    have hS : IsCompact (g '' (V ×ˢ Metric.sphere (0 : Fin d → ℝ) ϱ)) := (hV.prod (isCompact_sphere _ _)).image hg
    refine (NonposCharge.Proofs.iInf_compact_pos D hS ?_).trans_le (le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_)
    · rintro _ ⟨⟨x, u⟩, ⟨-, hu⟩, rfl⟩ h
      have h1 : x = x + WithLp.toLp 2 u := h
      have h2 : WithLp.toLp 2 u = (0 : Space d) := by simpa using h1.symm
      have h3 : u = 0 := congrArg WithLp.ofLp h2
      rw [mem_sphere_zero_iff_norm, h3, norm_zero] at hu
      exact hϱ.ne hu
    · change _ ≤ D (x, y)
      rw [hw]
      refine le_weyl fun P a b hP hL ha hb => ?_
      simp only at ha hb
      have hc := hcurve P a b hP hL
      let r : ℝ → ℝ := fun t => ‖WithLp.ofLp (P t) - WithLp.ofLp x‖
      have hr : ContinuousOn r (Icc a b) := (((PiLp.continuous_ofLp 2 _).comp_continuousOn hc).sub continuousOn_const).norm
      have hra : r a = 0 := by simp only [r, ha, sub_self, norm_zero]
      have hrb : ϱ ≤ r b := by
        by_contra h
        refine hy fun i => ?_
        have h1 := norm_le_pi_norm (WithLp.ofLp (P b) - WithLp.ofLp x) i
        rw [hb] at h1
        exact h1.trans_lt (hb ▸ not_le.1 h)
      obtain ⟨t, ht, hrt⟩ := intermediate_value_Icc hP.1 hr ⟨hra.le.trans hϱ.le, hrb⟩
      have hmem : (x, P t) ∈ g '' (V ×ˢ Metric.sphere (0 : Fin d → ℝ) ϱ) := by
        refine ⟨(x, WithLp.ofLp (P t) - WithLp.ofLp x), ⟨hx, mem_sphere_zero_iff_norm.2 hrt⟩, Prod.ext rfl ?_⟩
        change x + WithLp.toLp 2 (WithLp.ofLp (P t) - WithLp.ofLp x) = P t
        rw [WithLp.toLp_sub]; simp
      refine (iInf₂_le (x, P t) hmem).trans ?_
      rw [hw, ← ha]
      exact NonposCharge.Proofs.weyl_le_sub D.toExtMetric _ hP hL le_rfl ht.1 ht.2

/-- `D_h` is almost surely locally regular. -/
theorem ae_regular {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → Distribution d} (hD : IsLQGMetric ψ q D) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, IsLocallyRegular (D (h ω)).toExtMetric := by
  filter_upwards [ST.ae_isLength hD P h hh, Nzr.ae_continuous_val P h hD hh] with ω h1 h2
  exact regular_of_curves _ h1 fun Q a b hQ _ => h2.comp_continuousOn hQ.2

variable {X : ExtMetric (Space d)} {a b : ℝ}

/-- Below every bound larger than the crossing cost there is a crossing inside `C_b`. -/
theorem exists_inner (hX : IsLocallyRegular X) (ha : 0 < a) (hab : a < b) {c : ℝ≥0∞} (hc : crossT X a b < c) :
    ∃ x ∈ cbox (0 : Space d) a, ∃ y ∈ lsph (0 : Space d) b, NonposCharge.intDist X (cbox 0 b) x y < c := by
  have hb := ha.trans hab
  simp only [crossT, setDist, iInf_lt_iff] at hc
  obtain ⟨x, hx, y, hy, hxy⟩ := hc
  rw [← NonposCharge.Proofs.Glo12.intDist_univ hX] at hxy
  obtain ⟨l, P, hl, -, h0, h1, hlc, hlip⟩ := exists_unit_path hxy
  have hPl := lip_iff.2 hlip
  have hP : X.IsCurve P 0 l := ⟨hl, hPl.continuousOn⟩
  have hn : ContinuousOn (fun t => ‖WithLp.ofLp (P t)‖) (Icc 0 l) := ((PiLp.continuous_ofLp 2 _).comp_continuousOn (isCurve_continuousOn hX hP)).norm
  have hy' := (mem_lsph_zero_iff hb).1 hy
  have hx' := (mem_cbox_zero_iff ha.le).1 hx
  obtain ⟨t, ⟨ht, htb⟩, hmin⟩ := (isCompact_Icc.of_isClosed_subset (hn.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := b))) inter_subset_left).exists_isLeast
    ⟨l, ⟨hl, le_rfl⟩, by simpa [h1] using hy'.ge⟩
  have hin : ∀ r ∈ Icc 0 t, ‖WithLp.ofLp (P r)‖ ≤ b := by
    intro r hr
    by_contra hcon
    push Not at hcon
    obtain ⟨u, hu, hub⟩ := intermediate_value_Icc hr.1 (hn.mono (Icc_subset_Icc le_rfl (hr.2.trans ht.2))) (show b ∈ Icc _ _ from ⟨by simpa only [h0] using hx'.trans hab.le, hcon.le⟩)
    have h2 : t ≤ u := hmin ⟨⟨hu.1, hu.2.trans (hr.2.trans ht.2)⟩, hub.ge⟩
    have h3 : u = r := le_antisymm hu.2 (hr.2.trans h2)
    rw [h3] at hub
    exact hcon.ne' hub
  refine ⟨x, hx, P t, (mem_lsph_zero_iff hb).2 (le_antisymm (hin t ⟨ht.1, le_rfl⟩) htb), ?_⟩
  have hs : Icc 0 t ⊆ Icc 0 l := Icc_subset_Icc le_rfl ht.2
  have h2 := NonposCharge.Proofs.intDist_le_len (D := X) (U := cbox 0 b) (P := P) (a := 0) (b := t) ⟨ht.1, hPl.continuousOn.mono hs⟩ fun r hr => (mem_cbox_zero_iff hb.le).2 (hin r hr)
  rw [h0] at h2
  refine h2.trans_lt (lt_of_le_of_lt ?_ hlc)
  have h3 := len_le_of_lip (lip_iff.2 fun r hr r' hr' => hlip r (hs hr) r' (hs hr'))
  exact h3.trans (by simpa using ENNReal.ofReal_le_ofReal ht.2)

/-- The crossing cost is the internal distance in `C_b`. -/
theorem crossT_eq (hX : IsLocallyRegular X) (ha : 0 < a) (hab : a < b) : crossT X a b = intSetDist X (cbox 0 b) (cbox 0 a) (lsph 0 b) := by
  refine le_antisymm (iInf₂_mono fun x _ => iInf₂_mono fun y _ => ?_) (le_of_forall_gt_imp_ge_of_dense fun c hc => ?_)
  · rw [← NonposCharge.Proofs.Glo12.intDist_univ hX]; exact NonposCharge.Proofs.Bind.intDist_anti X (subset_univ _) x y
  · obtain ⟨x, hx, y, hy, h⟩ := exists_inner hX ha hab hc
    exact (iInf₂_le_of_le x hx (iInf₂_le y hy)).trans h.le

/-- **A finite crossing cost is attained by a curve in `C_b`.** -/
theorem exists_cross_geod (hX : IsLocallyRegular X) (ha : 0 < a) (hab : a < b) (hfin : crossT X a b < ∞) :
    ∃ (P : ℝ → Space d) (s t : ℝ), X.IsCurve P s t ∧ MapsTo P (Icc s t) (cbox 0 b) ∧ P s ∈ cbox (0 : Space d) a ∧ P t ∈ lsph (0 : Space d) b ∧ X.len P s t = crossT X a b := by
  have hc : Tendsto (fun n : ℕ => crossT X a b + ENNReal.ofReal (1 / (n + 1 : ℝ))) atTop (𝓝 (crossT X a b)) := by
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using tendsto_const_nhds.add h1
  choose x hx y hy hxy using fun n : ℕ => exists_inner hX ha hab (ENNReal.lt_add_right hfin.ne (ENNReal.ofReal_pos.2 (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))).ne')
  obtain ⟨p, hp, φ, hφ, hlim⟩ := ((isCompact_cbox (0 : Space d) a).prod (isCompact_lsph (0 : Space d) b)).tendsto_subseq fun n => (⟨hx n, hy n⟩ : (x n, y n) ∈ cbox (0 : Space d) a ×ˢ lsph 0 b)
  have h1 : NonposCharge.intDist X (cbox 0 b) p.1 p.2 ≤ crossT X a b :=
    NonposCharge.Proofs.One.intDist_le_of_tendsto hX (isCompact_cbox _ _) hlim.fst_nhds hlim.snd_nhds (hc.comp hφ.tendsto_atTop) fun n => (hxy (φ n)).le
  obtain ⟨P, s, t, hP, hPb, hs, ht, hl⟩ := NonposCharge.Proofs.exists_geodesic_compact hX (isCompact_cbox (0 : Space d) b) (h1.trans_lt hfin)
  refine ⟨P, s, t, hP, hPb, hs ▸ hp.1, ht ▸ hp.2, hl.trans (h1.antisymm ?_)⟩
  rw [crossT_eq hX ha hab]
  exact iInf₂_le_of_le p.1 hp.1 (iInf₂_le p.2 hp.2)

/-- **Partners of crossings.** If the `F`-geodesics have `G`-partners with factor `k` and errors `δ < δ'`, then `G(C_{a+δ'}, ∂C_{b-δ'}) ≤ k F(C_a, ∂C_b)`, as long as `b ≤ R` and `F(C_a, ∂C_b) ≤ M`. -/
theorem gain {F G : ExtMetric (Space d)} (hF : IsLocallyRegular F) (hG : IsLocallyRegular G) {R M k δ δ' : ℝ} (h : GeoPart F G R M k δ) (ha : 0 < a) (hbR : b ≤ R) (hM : crossT F a b ≤ ENNReal.ofReal M)
    (hδ : δ < δ') (hδ0 : 0 < δ') (hab : a + δ' < b - δ') : crossT G (a + δ') (b - δ') ≤ ENNReal.ofReal k * crossT F a b := by
  have hab' : a < b := by linarith
  have hfin := hM.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨P, s, t, hP, hPb, hs, ht, hl⟩ := exists_cross_geod hF ha hab' hfin
  have hPR : MapsTo P (Icc s t) (cbox 0 R) := fun r hr i => (hPb hr i).trans hbR
  have hPR1 : MapsTo P (Icc s t) (cbox 0 (R + 1)) := fun r hr i => (hPR hr i).trans (by linarith)
  have hgeo : IsGeod F (cbox 0 (R + 1)) P s t := by
    refine ⟨⟨hP, by rw [hl]; exact hfin.ne, hPR1⟩, le_antisymm ?_ (NonposCharge.Proofs.intDist_le_len hP hPR1)⟩
    rw [hl]
    refine (iInf₂_le_of_le (P s) hs (iInf₂_le (P t) ht)).trans ?_
    rw [← NonposCharge.Proofs.Glo12.intDist_univ hF]; exact NonposCharge.Proofs.Bind.intDist_anti F (subset_univ _) _ _
  obtain ⟨Q, s', t', hQ, hQs, hQt, -, hQl⟩ := h P s t hgeo hPR (hl.trans_le hM)
  rw [hl] at hQl
  refine le_trans ?_ hQl
  refine (NonposCharge.Proofs.crossT_le_of_length hG.isLength hG.continuous_val (by linarith) hab (x := Q s') (y := Q t') (fun i => ?_) fun hq => ?_).trans ?_
  · have h1 := abs_add_le (Q s' i - P s i) (P s i - (0 : Space d) i)
    rw [sub_add_sub_cancel] at h1
    linarith [hQs i, hs i]
  · refine ht.2 fun i => ?_
    have h1 := abs_add_le (P t i - Q t' i) (Q t' i - (0 : Space d) i)
    have h2 := hQt i
    rw [sub_add_sub_cancel] at h1
    rw [abs_sub_comm] at h2
    linarith [h2, hq i]
  · rw [← NonposCharge.Proofs.Glo12.intDist_univ hG]
    exact NonposCharge.Proofs.intDist_le_len hQ (mapsTo_univ _ _)

/-! ### Weights -/

theorem cont_w (ψ : ℝ) (g : C(Space d, ℝ)) : Continuous fun x => Real.exp (ψ * g x) := by fun_prop

/-- `e^{ψg}·X` -/
def W (ψ : ℝ) (X : ExtMetric (Space d)) (g : C(Space d, ℝ)) : ExtMetric (Space d) := weylMet X fun x => Real.exp (ψ * g x)

theorem W_reg (hX : IsLocallyRegular X) (ψ : ℝ) (g : C(Space d, ℝ)) : IsLocallyRegular (W ψ X g) :=
  NonposCharge.Proofs.weylMet_isLocallyRegular hX (cont_w ψ g) fun _ => Real.exp_pos _

/-- `e^{ψg}·X ≤ e^{ψη} X` for crossings, if `g ≤ η` on `C_b`. -/
theorem cross_weyl_le (hX : IsLocallyRegular X) (ha : 0 < a) (hab : a < b) {ψ η : ℝ} (hψ : 0 ≤ ψ) {g : C(Space d, ℝ)} (hg : ∀ x ∈ cbox (0 : Space d) b, |g x| ≤ η) :
    crossT (W ψ X g) a b ≤ ENNReal.ofReal (Real.exp (ψ * η)) * crossT X a b := by
  have h0 : ENNReal.ofReal (Real.exp (ψ * η)) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  rw [crossT_eq (W_reg hX ψ g) ha hab, crossT_eq hX ha hab]
  simp only [intSetDist, ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  refine iInf₂_mono fun x _ => iInf₂_mono fun y _ => ?_
  exact NonposCharge.Proofs.intDist_weylMet_le_mul hX (cont_w ψ g) (fun _ => Real.exp_pos _) (Real.exp_pos _) (fun z hz => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (abs_le.1 (hg z hz)).2 hψ)) x y

/-- `X ≤ e^{ψη} e^{ψg}·X` for crossings, if `g ≥ -η` on `C_b`. -/
theorem le_cross_weyl (hX : IsLocallyRegular X) (ha : 0 < a) (hab : a < b) {ψ η : ℝ} (hψ : 0 ≤ ψ) {g : C(Space d, ℝ)} (hg : ∀ x ∈ cbox (0 : Space d) b, |g x| ≤ η) :
    crossT X a b ≤ ENNReal.ofReal (Real.exp (ψ * η)) * crossT (W ψ X g) a b := by
  have h0 : ENNReal.ofReal (Real.exp (ψ * η)) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  rw [crossT_eq (W_reg hX ψ g) ha hab, crossT_eq hX ha hab]
  simp only [intSetDist, ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  refine iInf₂_mono fun x _ => iInf₂_mono fun y _ => ?_
  have h1 := NonposCharge.Proofs.mul_le_intDist_weylMet hX (cont_w ψ g) (fun _ => Real.exp_pos _) (U := cbox 0 b) (m := Real.exp (-(ψ * η)))
    (fun z hz => Real.exp_le_exp.2 (by nlinarith [(abs_le.1 (hg z hz)).1])) x y
  refine le_trans (le_of_eq ?_) (mul_le_mul_right h1 _)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]

end AlmostSureLFPP.Nog
