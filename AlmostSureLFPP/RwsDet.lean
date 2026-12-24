import NonposCharge.Proofs.S10Scl
import NonposCharge.Proofs.S10LclB
import NonposCharge.Proofs.S10SysE

/-!
# C7, deterministic part: weights and changes of coordinates for limits

`LimO M`: the three properties of a limit `M ∈ ∏_F LSC(F)` which C6 gives. For locally regular `E_n` with `E_n → M`, `e^{g_n}·E_n → M'` and `g_n → g` locally uniformly: `famMet M' = e^{g}·famMet M` (`famMet_weyl`).
The library proves this from uniform properties of the sequence (`S10Loc.Good`); here only properties of the two limits are used.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry NonposCharge NonposCharge.Proofs
open NonposCharge.Proofs.S10Loc NonposCharge.Proofs.S10Scl NonposCharge.Proofs.S10Lcl
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace AlmostSureLFPP.Rws
variable {d : ℕ}

/-- the properties of the limits in C6 -/
structure LimO (M : FamLSC d) : Prop where
  ext : SupercriticalLQGUniqueness.IsExtMetric (famInf M)
  reg : IsLocallyRegular (famMet M)
  out : IsOuterLimit (famMet M) M

variable {E : ℕ → ExtMetric (Space d)} {M M' : FamLSC d}

theorem LimO.famMet_le (h : LimO M) (F : Polycube d) (x y : Space d) : famMet M (x, y) ≤ ev M F x y :=
  (famMet_apply h.ext (x, y)).trans_le (iInf_le _ F)

theorem LimO.ev_le_intDist (h : LimO M) {F F' : Polycube d} (hF : F.Inside F') (x y : Space d) : ev M F' x y ≤ intDist (famMet M) F x y := by
  by_cases hxy : x ∈ F.1 ∧ y ∈ F.1
  · have h1 := h.out F (⟨x, hxy.1⟩, ⟨y, hxy.2⟩)
    rw [h1]
    refine le_trans (le_of_eq ?_) (le_iSup₂ F' hF)
    exact ev_eq M (F := F') (⟨x, interior_subset (hF hxy.1)⟩, ⟨y, interior_subset (hF hxy.2)⟩)
  · have : intDist (famMet M) F x y = ⊤ := top_le_iff.1 (not_lt.1 fun h' => hxy (intDist_mem h'))
    rw [this]; exact le_top

/-- larger polycubes have smaller limits -/
theorem ev_anti (hreg : ∀ n, IsLocallyRegular (E n)) (hM : ∀ F, Tendsto (fun n => (E n).fam F) atTop (𝓝 (M F))) {F F' : Polycube d} (hF : (F : Set (Space d)) ⊆ F') (x y : Space d) :
    ev M F' x y ≤ ev M F x y := by
  rcases eq_top_or_lt_top (ev M F x y) with h | h
  · rw [h]; exact le_top
  · exact ev_le hreg hM ((apr_ev hreg hM h).mono hF le_rfl)

/-! ### Weights -/

/-- `M'^F ≤ e^h M^F` if `g_n ≤ h` on `F` -/
theorem ev_weyl_le (hreg : ∀ n, IsLocallyRegular (E n)) (hM : ∀ F, Tendsto (fun n => (E n).fam F) atTop (𝓝 (M F))) {g : ℕ → C(Space d, ℝ)}
    (hM' : ∀ F, Tendsto (fun n => (weylMet (E n) (ew (g n))).fam F) atTop (𝓝 (M' F))) {F : Polycube d} {h : ℝ}
    (hh : ∀ᶠ n in atTop, ∀ x ∈ (F : Set (Space d)), g n x ≤ h) (x y : Space d) : ev M' F x y ≤ ENNReal.ofReal (Real.exp h) * ev M F x y := by
  have hpos : 0 < Real.exp h := Real.exp_pos h
  have h0 : ENNReal.ofReal (Real.exp h) ≠ 0 := (ENNReal.ofReal_pos.2 hpos).ne'
  rcases eq_top_or_lt_top (ev M F x y) with h1 | h1
  · rw [h1, ENNReal.mul_top h0]; exact le_top
  obtain ⟨u, v, hu, hv, huv⟩ := apr_ev hreg hM h1
  refine ev_le (fun n => weylMet_isLocallyRegular (hreg n) (ew_cont _) (ew_pos _)) hM' ⟨u, v, hu, hv, fun c hc => ?_⟩
  have h2 : ev M F x y < c / ENNReal.ofReal (Real.exp h) := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]; exact hc
  filter_upwards [huv _ h2, hh] with n g1 g2
  refine (intDist_weylMet_le_mul (hreg n) (ew_cont _) (ew_pos _) hpos (fun z hz => Real.exp_le_exp.2 (g2 z hz)) _ _).trans_lt ?_
  rw [mul_comm]
  exact (ENNReal.lt_div_iff_mul_lt (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top)).1 g1

theorem famMet_weyl_le (hreg : ∀ n, IsLocallyRegular (E n)) (hM : ∀ F, Tendsto (fun n => (E n).fam F) atTop (𝓝 (M F))) (hL : LimO M) {g : ℕ → C(Space d, ℝ)}
    {g₀ : C(Space d, ℝ)} (hg : Tendsto g atTop (𝓝 g₀)) (hM' : ∀ F, Tendsto (fun n => (weylMet (E n) (ew (g n))).fam F) atTop (𝓝 (M' F))) (hL' : LimO M') (x y : Space d) :
    famMet M' (x, y) ≤ weylMet (famMet M) (ew g₀) (x, y) := by
  have hE := hL.reg
  have hE2 := weylMet_isLocallyRegular hE (ew_cont g₀) (ew_pos g₀)
  set E₁ := famMet M
  set E2 := weylMet E₁ (ew g₀)
  refine le_of_forall_gt fun c hc => ?_
  rw [← hE2.isLength x y] at hc
  obtain ⟨l, P, hl, -, rfl, rfl, hlc, hlip⟩ := exists_unit_path (U := univ) (D := E2) (c := c) (by rw [intDist, show E2.pt '' univ = univ from image_univ_of_surjective fun z => ⟨E2.val z, rfl⟩]; exact hc)
  have hl1 := lip_iff.2 hlip
  have hlen : E2.len P 0 l ≤ ENNReal.ofReal l := by simpa using len_le_of_lip hl1
  have hP2 : E2.IsCurve P 0 l := ⟨hl, hl1.continuousOn⟩
  have hP := ((weylMet_curve_iff hE (ew_cont g₀) (ew_pos g₀) P 0 l).1 ⟨hP2, (hlen.trans_lt ENNReal.ofReal_lt_top).ne⟩).1
  have hPc := isCurve_continuousOn hE hP
  have key : ∀ ε : ℝ, 0 < ε → famMet M' (P 0, P l) ≤ ENNReal.ofReal (Real.exp (3 * ε)) * E2.len P 0 l := fun ε hε => by
    have h1 : ∀ z : Space d, ∃ F₀ F : Polycube d, F₀.Inside F ∧ z ∈ interior (F₀ : Set (Space d)) ∧
        ∀ y ∈ (F : Set (Space d)), |g₀ y - g₀ z| < ε := fun z => by
      have ho : IsOpen {y | |g₀ y - g₀ z| < ε} := isOpen_lt ((g₀.continuous.sub continuous_const).abs) continuous_const
      obtain ⟨F₀, h1, h2, h3⟩ := exists_polycube (isCompact_singleton (x := z)) isConnected_singleton ho
        (singleton_subset_iff.2 (by simpa using hε))
      obtain ⟨F, h4, h5, -⟩ := exists_polycube F₀.isCompact h3 ho h2
      exact ⟨F₀, F, h4, h1 (mem_singleton z), h5⟩
    choose F₀ F hF hz hosc using h1
    obtain ⟨t, ht0, htm, ⟨N, hN⟩, htc⟩ := exists_monotone_Icc_subset_open_cover_Icc hl
      (c := fun s : Icc 0 l => {s' : Icc 0 l | P s' ∈ interior (F₀ (P s) : Set (Space d))})
      (fun s => isOpen_interior.preimage (continuousOn_iff_continuous_domRestrict.1 hPc)) fun s _ => mem_iUnion.2 ⟨s, hz (P s)⟩
    have hstep : ∀ n, famMet M' (P (t n), P (t (n + 1))) ≤ ENNReal.ofReal (Real.exp (3 * ε)) * E2.len P (t n) (t (n + 1)) := fun n => by
      obtain ⟨i, hi⟩ := htc n
      have hle : (t n : ℝ) ≤ t (n + 1) := htm (Nat.le_succ n)
      have hin : MapsTo P (Icc (t n) (t (n + 1))) (F₀ (P i)) := fun s hs => interior_subset
        (hi (show (⟨s, (t n).2.1.trans hs.1, hs.2.trans (t (n + 1)).2.2⟩ : Icc 0 l) ∈ Icc (t n) (t (n + 1)) from hs))
      have hcur := Bind.isCurve_sub hP (t n).2.1 hle (t (n + 1)).2.2
      have hbd : ∀ᶠ k in atTop, ∀ y ∈ (F (P i) : Set (Space d)), g k y ≤ g₀ (P i) + 2 * ε :=
        (Metric.tendstoUniformlyOn_iff.1 (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 hg _ (F (P i)).isCompact) ε hε).mono
          fun k hk y hy => by
            have h2 := abs_lt.1 (hk y hy)
            have h3 := abs_lt.1 (hosc (P i) y hy)
            linarith [h2.1, h3.2]
      have h4 := mul_len_le hE (ew_cont g₀) (ew_pos g₀) hcur (m := Real.exp (g₀ (P i) - ε)) fun s hs =>
        Real.exp_le_exp.2 (by linarith [(abs_lt.1 (hosc (P i) _ (interior_subset (hF (P i) (hin hs))))).1])
      calc famMet M' (P (t n), P (t (n + 1))) ≤ ev M' (F (P i)) (P (t n)) (P (t (n + 1))) := hL'.famMet_le _ _ _
        _ ≤ ENNReal.ofReal (Real.exp (g₀ (P i) + 2 * ε)) * ev M (F (P i)) (P (t n)) (P (t (n + 1))) := ev_weyl_le hreg hM hM' hbd _ _
        _ ≤ ENNReal.ofReal (Real.exp (g₀ (P i) + 2 * ε)) * E₁.len P (t n) (t (n + 1)) :=
          mul_le_mul' le_rfl ((hL.ev_le_intDist (hF (P i)) _ _).trans (intDist_le_len hcur hin))
        _ = ENNReal.ofReal (Real.exp (3 * ε)) * (ENNReal.ofReal (Real.exp (g₀ (P i) - ε)) * E₁.len P (t n) (t (n + 1))) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 3; ring
        _ ≤ _ := mul_le_mul' le_rfl h4
    have hsum : ∀ n, famMet M' (P 0, P (t n)) ≤ ENNReal.ofReal (Real.exp (3 * ε)) * E2.len P 0 (t n) := fun n => by
      induction n with
      | zero => rw [ht0, (famMet M').self]; exact zero_le
      | succ n ih =>
        refine ((famMet M').triangle _ (P (t n)) _).trans ((add_le_add ih (hstep n)).trans_eq ?_)
        rw [← mul_add, E2.len_add P (t n).2.1 (htm (Nat.le_succ n))]
    have h2 := hsum N
    rwa [hN N le_rfl] at h2
  have h0 : Tendsto (fun ε : ℝ => ENNReal.ofReal (Real.exp (3 * ε)) * E2.len P 0 l) (𝓝[>] 0) (𝓝 (1 * E2.len P 0 l)) := by
    have h1 : Continuous fun ε : ℝ => ENNReal.ofReal (Real.exp (3 * ε)) := ENNReal.continuous_ofReal.comp (by fun_prop)
    have h2 := h1.tendsto 0
    simp only [mul_zero, Real.exp_zero, ENNReal.ofReal_one] at h2
    exact ENNReal.Tendsto.mul_const (h2.mono_left nhdsWithin_le_nhds) (Or.inl one_ne_zero)
  rw [one_mul] at h0
  exact ((ge_of_tendsto h0 (by filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε)).trans hlen).trans_lt hlc

/-- **The weight rule for limits.** -/
theorem famMet_weyl (hreg : ∀ n, IsLocallyRegular (E n)) (hM : ∀ F, Tendsto (fun n => (E n).fam F) atTop (𝓝 (M F))) (hL : LimO M) {g : ℕ → C(Space d, ℝ)}
    {g₀ : C(Space d, ℝ)} (hg : Tendsto g atTop (𝓝 g₀)) (hM' : ∀ F, Tendsto (fun n => (weylMet (E n) (ew (g n))).fam F) atTop (𝓝 (M' F))) (hL' : LimO M') :
    famMet M' = weylMet (famMet M) (ew g₀) := by
  refine ExtMetric.ext fun ⟨x, y⟩ => le_antisymm (famMet_weyl_le hreg hM hL hg hM' hL' x y) ?_
  have h1 : ∀ x y, famMet M (x, y) ≤ weylMet (famMet M') (ew (-g₀)) (x, y) :=
    famMet_weyl_le (fun n => weylMet_isLocallyRegular (hreg n) (ew_cont _) (ew_pos _)) hM' hL' (g := fun n => -g n) hg.neg (fun F => by
      simpa only [weyl_ew_neg (hreg _)] using hM F) hL
  have h2 := Nor.weylMet_mono (weylMet_isLocallyRegular hL'.reg (ew_cont (-g₀)) (ew_pos _)) hL.reg h1 (ew_cont g₀) (ew_pos g₀) x y
  have h3 := weyl_ew_neg hL'.reg (-g₀)
  rw [neg_neg] at h3
  rwa [h3] at h2

/-! ### Changes of coordinates -/

theorem reg_of_affMet {D : ExtMetric (Space d)} (c r : PosReal) (z : Space d) (h : IsLocallyRegular (affMet c r z D)) : IsLocallyRegular D :=
  Sys.affMet_back c r z D ▸ affMet_isLocallyRegular h _ _ _

theorem inside_affPoly (i : ℤ) {z : Space d} (hz : IsDyadic z) {F F' : Polycube d} : (affPoly i hz F).Inside (affPoly i hz F') ↔ F.Inside F' := by
  have h : interior (affPoly i hz F' : Set (Space d)) = affE (rat i) z '' interior (F' : Set (Space d)) := ((affH (rat i) z).image_interior (F' : Set (Space d))).symm
  change (affPoly i hz F : Set (Space d)) ⊆ interior (affPoly i hz F' : Set (Space d)) ↔ _
  rw [h, coe_affPoly, image_subset_image_iff (affE (rat i) z).injective]
  rfl

/-- `LimO` can be tested after a change of coordinates. -/
theorem limO_pull (j : ℕ) {z : Space d} (hz : IsDyadic z) (h : LimO (pullFam (-(j : ℤ)) hz M)) : LimO M := by
  have e : SupercriticalLQGUniqueness.IsExtMetric (famInf M) := by
    let φ := affE (rat (-(j : ℤ))) z
    have h1 : ∀ x y, famInf M (x, y) = famInf (pullFam (-(j : ℤ)) hz M) (φ.symm x, φ.symm y) := fun x y => by
      rw [famInf_pullFam]
      change _ = famInf M (φ (φ.symm x), φ (φ.symm y))
      rw [φ.apply_symm_apply, φ.apply_symm_apply]
    obtain ⟨a, b, c, e⟩ := h.ext
    refine ⟨fun x => ?_, fun x y hxy => ?_, fun x y => ?_, fun x y w => ?_⟩
    · rw [h1]; exact a _
    · rw [h1] at hxy; exact φ.symm.injective (b _ _ hxy)
    · rw [h1, h1]; exact c _ _
    · rw [h1, h1, h1]; exact e _ _ _
  have e2 := famMet_pullFam j hz e
  refine ⟨e, reg_of_affMet _ _ _ (e2 ▸ h.reg), fun G q => ?_⟩
  obtain ⟨F, rfl⟩ := affPoly_surjective j hz G
  obtain ⟨p, rfl⟩ : ∃ p, affPair _ hz F p = q := ⟨_, affPair_backPair _ hz F q⟩
  have h1 := h.out F p
  rw [e2, affMet_intDist, Positive.val_one, ENNReal.ofReal_one, one_mul] at h1
  refine Eq.trans h1 (le_antisymm (iSup₂_le fun F' hF' => ?_) (iSup₂_le fun G' hG' => ?_))
  · exact le_iSup₂_of_le (affPoly _ hz F') ((inside_affPoly _ hz).2 hF') le_rfl
  · obtain ⟨F', rfl⟩ := affPoly_surjective j hz G'
    exact le_iSup₂_of_le F' ((inside_affPoly _ hz).1 hG') le_rfl

/-! ### The metric on a polycube as a function of the limits in an open set -/

theorem resPsi_eq (hreg : ∀ n, IsLocallyRegular (E n)) (hM : ∀ F, Tendsto (fun n => (E n).fam F) atTop (𝓝 (M F))) (hL : LimO M)
    {U : Set (Space d)} (hU : IsOpen U) {F : Polycube d} (hF : (F : Set (Space d)) ⊆ U) :
    (famMet M).fam F = resPsi U F fun G => M G.1 := by
  refine Appendix.EpigraphFun.ext fun p => ?_
  rw [hL.reg.fam_apply F p]
  change intDist (famMet M) F p.1 p.2 = Sys.outD _ _ _ _
  refine le_antisymm ?_ (iSup₂_le fun G hG => (evF_eq M G.1 _ _).le.trans (hL.ev_le_intDist hG _ _))
  rw [hL.out F p]
  refine iSup₂_le fun F' hF' => ?_
  obtain ⟨G, h1, h2, -⟩ := exists_polycube F.isCompact (isConnected_polycube F) (hU.inter isOpen_interior) (subset_inter hF hF')
  have h3 : M F' (⟨p.1, interior_subset (hF' p.1.2)⟩, ⟨p.2, interior_subset (hF' p.2.2)⟩) = ev M F' p.1 p.2 :=
    (ev_eq M (F := F') (⟨p.1, interior_subset (hF' p.1.2)⟩, ⟨p.2, interior_subset (hF' p.2.2)⟩)).symm
  rw [h3]
  refine (ev_anti hreg hM (fun x hx => interior_subset (h2 hx).2) _ _).trans ?_
  rw [← evF_eq]
  exact le_iSup₂_of_le (f := fun (G : Sys.Idx U) (_ : (F : Set (Space d)) ⊆ interior (G.1 : Set (Space d))) => Sys.evF G.1.1 (M G.1) p.1 p.2)
    ⟨G, fun x hx => (h2 hx).1⟩ h1 le_rfl

end AlmostSureLFPP.Rws
