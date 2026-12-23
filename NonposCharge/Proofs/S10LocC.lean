import NonposCharge.Proofs.S10LocB
import NonposCharge.Proofs.S09StaA
import NonposCharge.Proofs.S10NorA

/-!
# Theorem 10.1 (`thm:local`), third part: weights

If `D_n` is `Good` and `g_n → g` locally uniformly, then `e^{g_n} · D_n` is `Good` (`Good.weyl`), and the limits `M` and `M'` satisfy `famMet M' = e^{g} · famMet M` (`Good.famMet_weyl`), Step 8 of the text.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S10Loc
open NonposCharge.Proofs.Bind

variable {d : ℕ} {D : ℕ → ExtMetric (Space d)} {M : FamLSC d}

/-- `e^{g} · D` -/
def ew (g : C(Space d, ℝ)) (x : Space d) : ℝ := Real.exp (g x)

theorem ew_cont (g : C(Space d, ℝ)) : Continuous (ew g) := Real.continuous_exp.comp g.continuous

theorem ew_pos (g : C(Space d, ℝ)) (x : Space d) : 0 < ew g x := Real.exp_pos _

theorem weyl_ew_neg {E : ExtMetric (Space d)} (hE : IsLocallyRegular E) (g : C(Space d, ℝ)) :
    weylMet (weylMet E (ew g)) (ew (-g)) = E := by
  rw [weylMet_weylMet hE (ew_cont g) (ew_pos g) (ew_cont _) (ew_pos _)]
  have h : (fun x => ew (-g) x * ew g x) = fun _ => ((1 : PosReal) : ℝ) := funext fun x => by
    simp only [ew, ContinuousMap.coe_neg, Pi.neg_apply, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Positive.val_one]
  rw [h, Nor.weylMet_const hE, Nor.smulMet_one]

/-- A convergent sequence of continuous functions is bounded on compact sets. -/
theorem exists_bound {g : ℕ → C(Space d, ℝ)} {g₀ : C(Space d, ℝ)} (hg : Tendsto g atTop (𝓝 g₀)) {V : Set (Space d)} (hV : IsCompact V) :
    ∃ m : ℝ, 0 ≤ m ∧ ∀ n, ∀ x ∈ V, |g n x| ≤ m := by
  have h1 : IsCompact ((fun p : C(Space d, ℝ) × Space d => p.1 p.2) '' (insert g₀ (range g) ×ˢ V)) :=
    (hg.isCompact_insert_range.prod hV).image continuous_eval
  obtain ⟨m, hm⟩ := h1.isBounded.exists_norm_le
  exact ⟨max m 0, le_max_right _ _, fun n x hx => (hm _ ⟨(g n, x), ⟨Or.inr ⟨n, rfl⟩, hx⟩, rfl⟩).trans (le_max_left _ _)⟩

theorem ew_le {g : C(Space d, ℝ)} {m : ℝ} {x : Space d} (h : |g x| ≤ m) : ew g x ≤ Real.exp m ∧ Real.exp (-m) ≤ ew g x :=
  ⟨Real.exp_le_exp.2 (abs_le.1 h).2, Real.exp_le_exp.2 (abs_le.1 h).1⟩

/-- Lengths of curves in a set where the weight is bounded from below. -/
theorem mul_len_le {E : ExtMetric (Space d)} (hE : IsLocallyRegular E) {w : Space d → ℝ} (hw : Continuous w) (hpos : ∀ x, 0 < w x)
    {P : ℝ → Space d} {a b : ℝ} (hP : E.IsCurve P a b) {m : ℝ} (hm : ∀ t ∈ Icc a b, m ≤ w (P t)) :
    ENNReal.ofReal m * E.len P a b ≤ (weylMet E w).len P a b := by
  rw [weylMet_len_eq hE hw hpos hP]
  exact ofReal_mul_curveLength_le_weightedLength hP.1 hm

theorem exp_mul_exp_neg (m : ℝ) : ENNReal.ofReal (Real.exp m) * ENNReal.ofReal (Real.exp (-m)) = 1 := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]

/-- `e^{g_n} · D_n` has the same properties. -/
theorem Good.weyl (hD : Good D) {g : ℕ → C(Space d, ℝ)} {g₀ : C(Space d, ℝ)} (hg : Tendsto g atTop (𝓝 g₀)) :
    Good fun n => weylMet (D n) (ew (g n)) where
  reg n := weylMet_isLocallyRegular (hD.reg n) (ew_cont _) (ew_pos _)
  esc V hV ϱ hϱ := by
    obtain ⟨m, -, hm⟩ := exists_bound hg (Bind.isCompact_supNhd hV ϱ)
    obtain ⟨δ, hδ, h⟩ := hD.esc V hV ϱ hϱ
    refine ⟨ENNReal.ofReal (Real.exp (-m)) * δ, ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' hδ.ne', fun n x hx y hy => ?_⟩
    exact weylMet_exit (hD.reg n) (ew_cont _) (ew_pos _) hϱ (fun z hz => (ew_le (hm n z ⟨x, hx, hz⟩)).2) (h n x hx) hy
  spl V hV y r ε hr hε := by
    obtain ⟨m, hm0, hm⟩ := exists_bound hg (hV.union (HigherDimLFPP.Osc.isCompact_box y r))
    set A := Real.exp m with hA
    have hA0 : 0 < A := Real.exp_pos _
    obtain ⟨η, hη, h⟩ := hD.spl V hV y r (ε / (A * A)) hr (by positivity)
    refine ⟨η, hη, h.mono fun n hn P P' a b a' b' hP hPV hPl hP' hPV' hPl' h1 h2 h3 h4 => ?_⟩
    have k := hD.reg n
    obtain ⟨q1, q2⟩ := (weylMet_curve_iff k (ew_cont (g n)) (ew_pos _) P a b).1 ⟨hP, hPl⟩
    obtain ⟨q1', q2'⟩ := (weylMet_curve_iff k (ew_cont (g n)) (ew_pos _) P' a' b').1 ⟨hP', hPl'⟩
    have hlen : ∀ (Q : ℝ → Space d) (u v : ℝ), (D n).IsCurve Q u v → MapsTo Q (Icc u v) V →
        (D n).len Q u v ≤ ENNReal.ofReal A * (weylMet (D n) (ew (g n))).len Q u v := fun Q u v hQ hQV => by
      have h5 := mul_len_le k (ew_cont (g n)) (ew_pos _) hQ (m := Real.exp (-m)) fun t ht => (ew_le (hm n _ (Or.inl (hQV ht)))).2
      calc (D n).len Q u v = ENNReal.ofReal A * (ENNReal.ofReal (Real.exp (-m)) * (D n).len Q u v) := by
            rw [← mul_assoc, exp_mul_exp_neg, one_mul]
        _ ≤ _ := mul_le_mul' le_rfl h5
    obtain ⟨t, ht, t', ht', h6⟩ := hn P P' a b a' b' q1 hPV q2 q1' hPV' q2' h1 h2 h3 h4
    refine ⟨t, ht, t', ht', (intDist_weylMet_le_mul k (ew_cont _) (ew_pos _) hA0
      (fun z hz => (ew_le (hm n z (Or.inr hz))).1) _ _).trans ?_⟩
    calc ENNReal.ofReal A * intDist (D n) (cbox y r) (P t) (P' t')
        ≤ ENNReal.ofReal A * (ENNReal.ofReal (ε / (A * A)) * (ENNReal.ofReal A * (weylMet (D n) (ew (g n))).len P a b +
            ENNReal.ofReal A * (weylMet (D n) (ew (g n))).len P' a' b')) :=
          mul_le_mul' le_rfl (h6.trans (mul_le_mul' le_rfl (add_le_add (hlen P a b q1 hPV) (hlen P' a' b' q1' hPV'))))
      _ = ENNReal.ofReal A * ENNReal.ofReal (ε / (A * A)) * ENNReal.ofReal A * ((weylMet (D n) (ew (g n))).len P a b +
            (weylMet (D n) (ew (g n))).len P' a' b') := by ring
      _ = _ := by
          rw [← ENNReal.ofReal_mul hA0.le, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; field_simp

/-- `M'^F ≤ e^h M^F` if `g_n ≤ h` on `F`. -/
theorem Good.ev_weyl_le (hD : Good D) (hM : ∀ F, Tendsto (fun n => (D n).fam F) atTop (𝓝 (M F))) {g : ℕ → C(Space d, ℝ)} {M' : FamLSC d}
    (hM' : ∀ F, Tendsto (fun n => (weylMet (D n) (ew (g n))).fam F) atTop (𝓝 (M' F))) {F : Polycube d} {h : ℝ}
    (hh : ∀ᶠ n in atTop, ∀ x ∈ (F : Set (Space d)), g n x ≤ h) (x y : Space d) : ev M' F x y ≤ ENNReal.ofReal (Real.exp h) * ev M F x y := by
  have hpos : 0 < Real.exp h := Real.exp_pos h
  have h0 : ENNReal.ofReal (Real.exp h) ≠ 0 := (ENNReal.ofReal_pos.2 hpos).ne'
  rcases eq_top_or_lt_top (ev M F x y) with h1 | h1
  · rw [h1, ENNReal.mul_top h0]; exact le_top
  obtain ⟨u, v, hu, hv, huv⟩ := apr_ev hD.reg hM h1
  refine ev_le (fun n => weylMet_isLocallyRegular (hD.reg n) (ew_cont _) (ew_pos _)) hM' ⟨u, v, hu, hv, fun c hc => ?_⟩
  have h2 : ev M F x y < c / ENNReal.ofReal (Real.exp h) := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]; exact hc
  filter_upwards [huv _ h2, hh] with n g1 g2
  refine (intDist_weylMet_le_mul (hD.reg n) (ew_cont _) (ew_pos _) hpos (fun z hz => Real.exp_le_exp.2 (g2 z hz)) _ _).trans_lt ?_
  rw [mul_comm]
  exact (ENNReal.lt_div_iff_mul_lt (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top)).1 g1

/-- Step 8, one inequality. -/
theorem Good.famMet_weyl_le (hD : Good D) (hM : ∀ F, Tendsto (fun n => (D n).fam F) atTop (𝓝 (M F))) {g : ℕ → C(Space d, ℝ)}
    {g₀ : C(Space d, ℝ)} (hg : Tendsto g atTop (𝓝 g₀)) {M' : FamLSC d}
    (hM' : ∀ F, Tendsto (fun n => (weylMet (D n) (ew (g n))).fam F) atTop (𝓝 (M' F))) (x y : Space d) :
    famMet M' (x, y) ≤ weylMet (famMet M) (ew g₀) (x, y) := by
  have hE := hD.isLocallyRegular hM
  have hE2 := weylMet_isLocallyRegular hE (ew_cont g₀) (ew_pos g₀)
  set E := famMet M
  set E2 := weylMet E (ew g₀)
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
      calc famMet M' (P (t n), P (t (n + 1))) ≤ ev M' (F (P i)) (P (t n)) (P (t (n + 1))) := (hD.weyl hg).famMet_le hM' _ _ _
        _ ≤ ENNReal.ofReal (Real.exp (g₀ (P i) + 2 * ε)) * ev M (F (P i)) (P (t n)) (P (t (n + 1))) := hD.ev_weyl_le hM hM' hbd _ _
        _ ≤ ENNReal.ofReal (Real.exp (g₀ (P i) + 2 * ε)) * E.len P (t n) (t (n + 1)) :=
          mul_le_mul' le_rfl ((hD.ev_le_intDist hM (hF (P i)) _ _).trans (intDist_le_len hcur hin))
        _ = ENNReal.ofReal (Real.exp (3 * ε)) * (ENNReal.ofReal (Real.exp (g₀ (P i) - ε)) * E.len P (t n) (t (n + 1))) := by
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

/-- Step 8. -/
theorem Good.famMet_weyl (hD : Good D) (hM : ∀ F, Tendsto (fun n => (D n).fam F) atTop (𝓝 (M F))) {g : ℕ → C(Space d, ℝ)}
    {g₀ : C(Space d, ℝ)} (hg : Tendsto g atTop (𝓝 g₀)) {M' : FamLSC d}
    (hM' : ∀ F, Tendsto (fun n => (weylMet (D n) (ew (g n))).fam F) atTop (𝓝 (M' F))) :
    famMet M' = weylMet (famMet M) (ew g₀) := by
  have hE := hD.isLocallyRegular hM
  have hE' := (hD.weyl hg).isLocallyRegular hM'
  refine ExtMetric.ext fun ⟨x, y⟩ => le_antisymm (hD.famMet_weyl_le hM hg hM' x y) ?_
  have h1 : ∀ x y, famMet M (x, y) ≤ weylMet (famMet M') (ew (-g₀)) (x, y) :=
    (hD.weyl hg).famMet_weyl_le hM' (g := fun n => -g n) hg.neg fun F => by
      simpa only [weyl_ew_neg (hD.reg _)] using hM F
  have h2 := Nor.weylMet_mono (weylMet_isLocallyRegular hE' (ew_cont (-g₀)) (ew_pos _)) hE h1 (ew_cont g₀) (ew_pos g₀) x y
  have h3 := weyl_ew_neg hE' (-g₀)
  rw [neg_neg] at h3
  rwa [h3] at h2

end NonposCharge.Proofs.S10Loc
