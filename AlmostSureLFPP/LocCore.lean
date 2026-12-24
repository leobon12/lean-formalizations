import AlmostSureLFPP.SkelJ3
import NonposCharge.Proofs.S09LocP
import NonposCharge.Proofs.S11BindBasic

/-!
# Step J19 (a), (b), tools: one weight which is close to `0` near a compact set `K` and huge on a layer around it

`exists_weight`: for `K` compact, `r > 0`, `η > 0`, `M` there is a member `f_i` of the dense family with `|f_i| ≤ η` where `dist(x,K) ≤ r`, `f_i ≥ -η` where `dist(x,K) ≤ 3r`, and such that every finite `D`-curve from `{dist(·,K) ≤ 2r}` which reaches `{dist(·,K) ≥ 3r}` costs `≥ M` for `e^{ψ f_i}·D`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open LQGMetric.MetricGeometry
open Metric (infDist)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Loc
open AlmostSureLFPP.Skel
variable {d : ℕ}

/-! ### Lengths for `φ` and `φ + f` -/

theorem isCurve_congr {ψ : ℝ} {φ φ' : C(Space d, ℝ)} {P : ℝ → Space d} {a b : ℝ} (h : (pathMet ψ φ).IsCurve P a b) : (pathMet ψ φ').IsCurve P a b :=
  (pathMet_isCurve_iff ψ φ' P a b).2 ((pathMet_isCurve_iff ψ φ P a b).1 h)

theorem len_add_le {ψ : ℝ} (hψ : 0 ≤ ψ) (φ f : C(Space d, ℝ)) {P : ℝ → Space d} {a b c : ℝ} (hP : (pathMet ψ φ).IsCurve P a b) (h : ∀ t ∈ Icc a b, f (P t) ≤ c) :
    (pathMet ψ (φ + f)).len P a b ≤ ENNReal.ofReal (Real.exp (ψ * c)) * (pathMet ψ φ).len P a b := by
  by_cases hL : (pathMet ψ φ).len P a b = ∞
  · rw [hL, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne']; exact le_top
  rw [pathMet_add, weylMet_len (pathMet_isLocallyRegular ψ φ) (by fun_prop) (fun _ => Real.exp_pos _) P a b hP hL]
  exact Bind.arcIntegral_le hP hL fun t ht => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (h t ht) hψ)

theorem len_le_add {ψ : ℝ} (hψ : 0 ≤ ψ) (φ f : C(Space d, ℝ)) {P : ℝ → Space d} {a b c : ℝ} (hP : (pathMet ψ (φ + f)).IsCurve P a b) (h : ∀ t ∈ Icc a b, -c ≤ f (P t)) :
    (pathMet ψ φ).len P a b ≤ ENNReal.ofReal (Real.exp (ψ * c)) * (pathMet ψ (φ + f)).len P a b := by
  have h1 := len_add_le hψ (φ + f) (-f) hP (c := c) fun t ht => by simpa using neg_le.1 (h t ht)
  rwa [add_neg_cancel_right] at h1

/-! ### Crossing the layer -/

/-- a continuous function which gets from `≤ p` to `≥ q` does so on an interval on which it lies in `[p,q]` -/
theorem exists_crossing {h : ℝ → ℝ} {a b t p q : ℝ} (hc : ContinuousOn h (Icc a b)) (hpq : p ≤ q) (ha : h a ≤ p) (ht : t ∈ Icc a b) (hq : q ≤ h t) :
    ∃ u v, a ≤ u ∧ u ≤ v ∧ v ≤ b ∧ h u = p ∧ h v = q ∧ ∀ s ∈ Icc u v, p ≤ h s ∧ h s ≤ q := by
  have hcl : IsCompact (Icc a b ∩ h ⁻¹' Ici q) := isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨v, hv, hvmin⟩ := hcl.exists_isLeast ⟨t, ht, hq⟩
  have hcv : ContinuousOn h (Icc a v) := hc.mono (Icc_subset_Icc le_rfl hv.1.2)
  have hlt : ∀ s ∈ Icc a v, s < v → h s < q := fun s hs hsv => lt_of_not_ge fun hge => (hvmin ⟨⟨hs.1, hs.2.trans hv.1.2⟩, hge⟩).not_gt hsv
  have hvq : h v = q := by
    obtain ⟨w, hw, hwq⟩ := intermediate_value_Icc hv.1.1 hcv ⟨ha.trans hpq, hv.2⟩
    rcases hw.2.lt_or_eq with h1 | h1
    · exact absurd hwq (hlt w hw h1).ne
    · rwa [h1] at hwq
  have hcu : IsCompact (Icc a v ∩ h ⁻¹' Iic p) := isCompact_Icc.of_isClosed_subset (hcv.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨u, hu, humax⟩ := hcu.exists_isGreatest ⟨a, ⟨le_rfl, hv.1.1⟩, ha⟩
  have hgt : ∀ s ∈ Icc a v, u < s → p < h s := fun s hs hus => lt_of_not_ge fun hge => (humax ⟨hs, hge⟩).not_gt hus
  have hup : h u = p := by
    obtain ⟨w, hw, hwp⟩ := intermediate_value_Icc hu.1.2 (hcv.mono (Icc_subset_Icc hu.1.1 le_rfl)) ⟨hu.2, hvq.symm ▸ hpq⟩
    rcases hw.1.lt_or_eq with h1 | h1
    · exact absurd hwp (hgt w ⟨hu.1.1.trans hw.1, hw.2⟩ h1).ne'
    · rwa [← h1] at hwp
  refine ⟨u, v, hu.1.1, hu.1.2, hv.1.2, hup, hvq, fun s hs => ⟨?_, ?_⟩⟩
  · rcases hs.1.lt_or_eq with h1 | h1
    · exact (hgt s ⟨hu.1.1.trans hs.1, hs.2⟩ h1).le
    · rw [← h1, hup]
  · rcases hs.2.lt_or_eq with h1 | h1
    · exact (hlt s ⟨hu.1.1.trans hs.1, hs.2⟩ h1).le
    · rw [h1, hvq]

theorem isCompact_infDist_le {K : Set (Space d)} (hK : IsCompact K) (hne : K.Nonempty) (r : ℝ) : IsCompact {x | infDist x K ≤ r} := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (Metric.continuous_infDist_pt K) continuous_const) ?_
  refine (hK.isBounded.cthickening (δ := r)).subset fun x hx => ?_
  obtain ⟨y, hy, h⟩ := hK.exists_infDist_eq_dist hne x
  exact Metric.mem_cthickening_of_dist_le x y r K hy (h ▸ hx)

/-- the length of a piece bounds the integral from below -/
theorem piece_le_arcIntegral {D : ExtMetric (Space d)} {w : Space d → ℝ} {P : ℝ → Space d} {a b u v m : ℝ} (hP : D.IsCurve P a b) (hL : D.len P a b ≠ ∞) (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b)
    (h : ∀ t ∈ Icc u v, m ≤ w (P t)) : ENNReal.ofReal m * D.len P u v ≤ arcIntegral D w P hP hL := by
  have h2 := curveArclengthMeasure_Ioc (D.pt ∘ P) hP.1 hP.2 hL ⟨hau, huv.trans hvb⟩ ⟨hau.trans huv, hvb⟩ huv
  change _ = D.len P u v at h2
  rw [← h2, ← setLIntegral_const]
  refine (setLIntegral_mono' measurableSet_Ioc fun t ht => ?_).trans (setLIntegral_le_lintegral _ _)
  exact ENNReal.ofReal_le_ofReal (h t (Ioc_subset_Icc_self ht))

/-- a weight `≥ m` on the layer `{2r ≤ dist(·,K) ≤ 3r}`: crossing it costs `≥ mc` -/
theorem exists_layer_cost (D : LSCMetric (Space d)) (hD : EucCont D.toExtMetric) {K : Set (Space d)} (hK : IsCompact K) (hne : K.Nonempty) {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ (w : Space d → ℝ) (m : ℝ), (∀ x, 2 * r ≤ infDist x K → infDist x K ≤ 3 * r → m ≤ w x) →
      ∀ (P : ℝ → Space d) (a b : ℝ) (hP : D.toExtMetric.IsCurve P a b) (hL : D.toExtMetric.len P a b ≠ ∞), infDist (P a) K ≤ 2 * r → (∃ t ∈ Icc a b, 3 * r ≤ infDist (P t) K) →
        ENNReal.ofReal m * ENNReal.ofReal c ≤ arcIntegral D.toExtMetric w P hP hL := by
  obtain ⟨c, hc, hsep⟩ := D.compact_pair_separation (isCompact_infDist_le hK hne (3 * r)) hr
  refine ⟨c, hc, fun w m hw P a b hP hL ha ⟨t, ht, hq⟩ => ?_⟩
  obtain ⟨u, v, h1, h2, h3, hu, hv, huv⟩ := exists_crossing (h := fun t => infDist (P t) K) ((Metric.continuous_infDist_pt K).comp_continuousOn (hD P a b hP hL)) (by linarith) ha ht hq
  have hdist : r ≤ dist (P u) (P v) := by
    have h4 := Metric.infDist_le_infDist_add_dist (s := K) (x := P v) (y := P u)
    rw [dist_comm] at h4
    linarith
  refine le_trans ?_ (piece_le_arcIntegral hP hL h1 h2 h3 fun s hs => hw _ (huv s hs).1 (huv s hs).2)
  gcongr
  exact (hsep _ (show infDist (P u) K ≤ 3 * r by linarith) _ hv.le hdist).trans (D.toExtMetric.le_len P h2)

/-! ### The weight -/

theorem exists_weight {ψ : ℝ} (hψ : 0 < ψ) {f : ℕ → C(Space d, ℝ)} (hf : IsDir f) (D : LSCMetric (Space d)) (hD : EucCont D.toExtMetric) {K : Set (Space d)} (hK : IsCompact K) (hne : K.Nonempty) {r η : ℝ} (hr : 0 < r) (hη : 0 < η)
    (M : ℝ) : ∃ i, (∀ x, infDist x K ≤ r → |f i x| ≤ η) ∧ (∀ x, infDist x K ≤ 3 * r → -η ≤ f i x) ∧
      (∀ x y, infDist x K ≤ 2 * r → ENNReal.ofReal M ≤ expWeight ψ (f i) D (x, y) ∨ D (x, y) ≤ ENNReal.ofReal (Real.exp (ψ * η)) * expWeight ψ (f i) D (x, y)) ∧
      ∀ x y, infDist x K ≤ 2 * r → 3 * r ≤ infDist y K → ENNReal.ofReal M ≤ expWeight ψ (f i) D (x, y) := by
  obtain ⟨c, hc, hcost⟩ := exists_layer_cost D hD hK hne hr
  let Λ : ℝ := η + |M| / c / ψ
  have hΛ : 0 ≤ Λ := by positivity
  let g : C(Space d, ℝ) := ⟨fun x => Λ * min 1 (max 0 (infDist x K / r - 1)), by have := Metric.continuous_infDist_pt K; fun_prop⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, {x | infDist x K ≤ 3 * r} ⊆ cbox 0 R := by
    obtain ⟨R, hR⟩ := (isCompact_infDist_le hK hne (3 * r)).isBounded.exists_norm_le
    exact ⟨R, fun x hx i => by simpa using (PiLp.norm_apply_le x i).trans (hR x hx)⟩
  obtain ⟨i, hi⟩ := hf g R η hη
  have g0 : ∀ x, infDist x K ≤ r → g x = 0 := fun x hx => by
    have : infDist x K / r ≤ 1 := (div_le_one hr).2 hx
    change Λ * min 1 (max 0 (infDist x K / r - 1)) = 0
    rw [max_eq_left (by linarith), min_eq_right zero_le_one, mul_zero]
  have gp : ∀ x, 0 ≤ g x := fun x => mul_nonneg hΛ (le_min zero_le_one (le_max_left _ _))
  have g1 : ∀ x, 2 * r ≤ infDist x K → g x = Λ := fun x hx => by
    have : 2 ≤ infDist x K / r := (le_div_iff₀ hr).2 hx
    change Λ * min 1 (max 0 (infDist x K / r - 1)) = Λ
    rw [min_eq_left (le_max_of_le_right (by linarith)), mul_one]
  have hlow : ∀ x, infDist x K ≤ 3 * r → g x - η ≤ f i x := fun x hx => by linarith [(abs_le.1 (hi x (hR hx))).1]
  have hneg : ∀ x, infDist x K ≤ 3 * r → -η ≤ f i x := fun x hx => by linarith [hlow x hx, gp x]
  have hbig : ENNReal.ofReal M ≤ ENNReal.ofReal (|M| / c) * ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hc.ne']
    exact ENNReal.ofReal_le_ofReal (le_abs_self M)
  have hlayer : ∀ x, 2 * r ≤ infDist x K → infDist x K ≤ 3 * r → |M| / c ≤ Real.exp (ψ * f i x) := fun x h1 h2 => by
    have h3 := hlow x h2
    rw [g1 x h1] at h3
    have h4 : |M| / c ≤ ψ * f i x := by
      have : |M| / c / ψ ≤ f i x := by simp only [Λ] at h3; linarith
      rwa [div_le_iff₀' hψ] at this
    linarith [Real.add_one_le_exp (ψ * f i x)]
  refine ⟨i, fun x hx => by simpa [g0 x hx] using hi x (hR (show infDist x K ≤ 3 * r by linarith)), hneg, fun x y hx => ?_, fun x y hx hy => ?_⟩
  · refine or_iff_not_imp_left.2 fun hM => ?_
    have h5 : Real.exp (ψ * η) * Real.exp (-(ψ * η)) = 1 := by rw [← Real.exp_add]; simp
    have key : ENNReal.ofReal (Real.exp (-(ψ * η))) * D (x, y) ≤ expWeight ψ (f i) D (x, y) := by
      refine le_of_forall_gt fun e he => ?_
      have he' : expWeight ψ (f i) D (x, y) < min e (ENNReal.ofReal M) := lt_min he (not_le.1 hM)
      simp only [expWeight, NonposCharge.weyl, iInf_lt_iff] at he'
      obtain ⟨P, a, b, hP, hL, h0, h1, h2⟩ := he'
      have hin : ∀ t ∈ Icc a b, infDist (P t) K ≤ 3 * r := fun t ht => le_of_not_gt fun h3 =>
        ((h2.trans_le (min_le_right _ _)).trans_le (hbig.trans (hcost _ _ hlayer P a b hP hL (h0 ▸ hx) ⟨t, ht, h3.le⟩))).false
      refine lt_of_le_of_lt ?_ (h2.trans_le (min_le_left _ _))
      refine le_trans ?_ (Bind.le_arcIntegral hP hL (c := Real.exp (-(ψ * η))) fun t ht => Real.exp_le_exp.2 (by nlinarith [hneg _ (hin t ht)]))
      gcongr
      exact h0 ▸ h1 ▸ D.toExtMetric.le_len P hP.1
    calc D (x, y) = ENNReal.ofReal (Real.exp (ψ * η)) * (ENNReal.ofReal (Real.exp (-(ψ * η))) * D (x, y)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, h5, ENNReal.ofReal_one, one_mul]
      _ ≤ _ := by gcongr
  · refine le_weyl fun P a b hP hL h0 h1 => hbig.trans (hcost _ _ hlayer P a b hP hL ?_ ⟨b, right_mem_Icc.2 hP.1, ?_⟩)
    · rw [h0]; exact hx
    · rw [h1]; exact hy

/-! ### Epigraph convergence with bounds -/

/-- `E > B` on a compact set of pairs: so are the prelimit metrics, for `n` large -/
theorem eventually_gt {ψ : ℝ} {φ : ℕ → C(Space d, ℝ)} {E : LSC d} (h : Tendsto (fun n => pLSC ψ (φ n)) atTop (𝓝 E)) {A : Set (Space d × Space d)} (hA : IsCompact A) {B : ℝ≥0∞} (hB : ∀ p ∈ A, B < E p) :
    ∀ᶠ n in atTop, ∀ p ∈ A, B < pathMet ψ (φ n) p :=
  h.eventually ((Appendix.EpigraphFun.isOpen_miss hA B).mem_nhds hB)

end AlmostSureLFPP.Loc
