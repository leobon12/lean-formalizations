import AlmostSureLFPP.Proofs

/-!
# Step L1: every distance which is squeezed between two sets has the exponent of `a_ε`

`h` a normalized field, `D^ε` the path metric of `e^{ψ h∗ϱ_ε}`, `q = lfppCharge ψ ϱ a`. By `AlmostSureLFPP.Proofs.lfpp_tendsto_ae`, `log a_ε / log(1/ε) → ψq - 1` and almost surely `a_ε^{-1} D^ε → D` in the lsc topology.

* `bounds`: if `D^{ε_n}(A,B) ≤ T_n`, `A`, `B` compact and disjoint, and `T_n ≤ D^{ε_n}(x,y)` for all `x ∈ U`, `y ∈ V`, `U`, `V` open with one pair at finite `D`-distance, then `a_{ε_n}^{-1} T_n` stays in a compact subset of `(0,∞)`.
* `ae_tendsto_log`: so almost surely `log T_ε / log(1/ε) → ψq - 1` as `ε ↓ 0` through all positive reals, for all such `T` at once. No concentration is used.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge AlmostSureLFPP
open HigherDimLQGMetric (IsNormalizedLGF)
open scoped ENNReal

namespace ThickPoints.La

variable {d : ℕ}

/-- The normalized costs stay in a compact subset of `(0,∞)`. -/
theorem bounds {ψ : ℝ} {c : ℕ → ℝ} (hc : ∀ n, 0 < c n) {f : ℕ → C(Space d, ℝ)} {D : LSCMetric (Space d)} (h : Assembly.EpiConverges (fun n p => ENNReal.ofReal (c n) * lfppDist ψ (f n) p) D)
    {A B U V : Set (Space d)} (hA : IsCompact A) (hB : IsCompact B) (hAB : Disjoint A B) (hU : IsOpen U) (hV : IsOpen V) {T : ℕ → ℝ≥0∞} (hlow : ∀ n, setDist (lfppDist ψ (f n)) A B ≤ T n)
    (hup : ∀ n, ∀ x ∈ U, ∀ y ∈ V, T n ≤ lfppDist ψ (f n) (x, y)) (hfin : ∃ x ∈ U, ∃ y ∈ V, D (x, y) < ∞) :
    ∃ l m : ℝ, 0 < l ∧ 0 < m ∧ ∀ᶠ n in atTop, ENNReal.ofReal l ≤ ENNReal.ofReal (c n) * T n ∧ ENNReal.ofReal (c n) * T n ≤ ENNReal.ofReal m := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hfin
  have h' := Skel.tendsto_scT.1 h
  have h1 : setDist D A B ≤ liminf (fun n => ENNReal.ofReal (c n) * T n) atTop := by
    refine (NonposCharge.Proofs.setDist_le_liminf h' hA hB).trans (liminf_le_liminf (Eventually.of_forall fun n => ?_))
    exact (setDist_mul _ (ENNReal.ofReal_pos.2 (hc n)).ne' ENNReal.ofReal_ne_top (lfppDist ψ (f n)) A B).le.trans (mul_le_mul_right (hlow n) _)
  have h2 : limsup (fun n => ENNReal.ofReal (c n) * T n) atTop ≤ D (x, y) :=
    NonposCharge.Proofs.limsup_le_of_epigraph h' (W := U ×ˢ V) (hU.prod hV) (fun n p hp => mul_le_mul_right (hup n p.1 hp.1 p.2 hp.2) _) ⟨hx, hy⟩
  obtain ⟨l, hl0, hl⟩ := ENNReal.lt_iff_exists_real_btwn.1 (NonposCharge.Proofs.setDist_pos_of_disjoint D hA hB hAB)
  obtain ⟨m, hm0, hm, -⟩ := ENNReal.lt_iff_exists_real_btwn.1 hxy
  refine ⟨l, m, ENNReal.ofReal_pos.1 hl.1, ENNReal.ofReal_pos.1 (bot_le.trans_lt hm), ?_⟩
  filter_upwards [eventually_lt_of_lt_liminf (hl.2.trans_le h1), eventually_lt_of_limsup_lt (h2.trans_lt hm)] with n h3 h4
  exact ⟨h3.le, h4.le⟩

/-- `log(1/ε) → ∞` as `ε ↓ 0`. -/
theorem tendsto_log_one_div {ε : ℕ → Scale} (hε : Tendsto (fun n => (ε n).1) atTop (𝓝 0)) : Tendsto (fun n => Real.log (1 / (ε n).1)) atTop atTop := by
  have h : Tendsto (fun n => (ε n).1) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hε, Eventually.of_forall fun n => (ε n).2⟩
  refine (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h)).congr fun n => ?_
  rw [Function.comp_apply, Function.comp_apply, one_div, Real.log_inv]

/-- A factor in a compact subset of `(0,∞)` does not change the exponent. -/
theorem tendsto_log_div {a t L : ℕ → ℝ} {l m e : ℝ} (hl : 0 < l) (hm : 0 < m) (ha : ∀ n, 0 < a n) (ht : ∀ n, 0 < t n) (hL : Tendsto L atTop atTop) (h : ∀ᶠ n in atTop, l * a n ≤ t n ∧ t n ≤ m * a n)
    (hlim : Tendsto (fun n => Real.log (a n) / L n) atTop (𝓝 e)) : Tendsto (fun n => Real.log (t n) / L n) atTop (𝓝 e) := by
  have h0 : Tendsto (fun n => (Real.log (t n) - Real.log (a n)) / L n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (hL.const_div_atTop (|Real.log l| + |Real.log m|))
    filter_upwards [h, hL.eventually_gt_atTop 0] with n hn hLn
    have h1 := Real.log_le_log (mul_pos hl (ha n)) hn.1
    have h2 := Real.log_le_log (ht n) hn.2
    rw [Real.log_mul hl.ne' (ha n).ne'] at h1
    rw [Real.log_mul hm.ne' (ha n).ne'] at h2
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hLn]
    refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) hLn.le
    · linarith [neg_abs_le (Real.log l), abs_nonneg (Real.log m)]
    · linarith [le_abs_self (Real.log m), abs_nonneg (Real.log l)]
  have h3 := h0.add hlim
  rw [zero_add] at h3
  exact h3.congr fun n => by ring

/-- **The exponent of all squeezed distances, on one event, as `ε ↓ 0` through all positive reals.** -/
theorem ae_tendsto_log (hd : 2 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ : Mollifier d) {a : ℝ} (ha : 0 < a) (ha' : a < 1 / (100 * √d)) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Distribution d) (hh : IsNormalizedLGF h P) {A B U V : Set (Space d)} (hA : IsCompact A) (hB : IsCompact B) (hAB : Disjoint A B) (hU : IsOpen U) (hV : IsOpen V) (hUn : U.Nonempty) (hVn : V.Nonempty) (hUV : Disjoint U V) :
    ∀ᵐ ω ∂P, ∀ t : Scale → ℝ, (∀ ε, 0 < t ε) → (∀ ε, setDist (lfppDist ψ (mollify ϱ ε (h ω))) A B ≤ ENNReal.ofReal (t ε)) →
      (∀ ε, ∀ x ∈ U, ∀ y ∈ V, ENNReal.ofReal (t ε) ≤ lfppDist ψ (mollify ϱ ε (h ω)) (x, y)) →
        Tendsto (fun ε : Scale => Real.log (t ε) / Real.log (1 / ε.1)) Assembly.smallScales (𝓝 (ψ * lfppCharge ψ ϱ a - 1)) := by
  obtain ⟨hexp, ⟨D, hD, hDn⟩, -, hconv⟩ := AlmostSureLFPP.Proofs.lfpp_tendsto_ae hd hψ ϱ ha ha'
  obtain ⟨z₁, hz₁⟩ := hUn
  obtain ⟨z₂, hz₂⟩ := hVn
  obtain ⟨r₁, hr₁, h1⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz₁)
  obtain ⟨r₂, hr₂, h2⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hV.mem_nhds hz₂)
  have : (Assembly.smallScales).IsCountablyGenerated := by unfold Assembly.smallScales; infer_instance
  filter_upwards [hconv D hD hDn P h hh, Nzr.ae_exists_balls P h hD hh (U := ⊤) (by simpa using (isConnected_univ (α := Space d))) hr₁ hr₂ (subset_univ _) (subset_univ _) (hUV.mono h1 h2)] with ω hω ⟨x, hx, y, hy, hxy⟩ t ht hlow hup
  refine tendsto_of_seq_tendsto fun ε hε => ?_
  have hε' := ST.tendsto_smallScales.1 hε
  have hapos : ∀ n, 0 < aEps ψ ϱ a (ε n) := fun n => ST.aEps_pos hd ψ ϱ ha ha' (ε n)
  have hepi : Assembly.EpiConverges (fun n p => ENNReal.ofReal (aEps ψ ϱ a (ε n))⁻¹ * lfppDist ψ (mollifiedField ϱ (ε n) (h ω)) p) (D (h ω)) :=
    ⟨fun p q hp => hω.lower ε hε' q.1 q.2 (fun n => (p n).1) (fun n => (p n).2) hp.fst_nhds hp.snd_nhds, fun q => by
      obtain ⟨xs, ys, hxs, hys, hl⟩ := hω.recovery ε hε' q.1 q.2
      exact ⟨fun n => (xs n, ys n), hxs.prodMk_nhds hys, hl⟩⟩
  obtain ⟨l, m, hl, hm, hb⟩ := bounds (fun n => inv_pos.2 (hapos n)) hepi hA hB hAB hU hV (T := fun n => ENNReal.ofReal (t (ε n))) (fun n => hlow (ε n)) (fun n => hup (ε n))
    ⟨x, h1 hx, y, h2 hy, (AllChargeCovariance.Plane.le_intDist_self (D (h ω)).toExtMetric _ x y).trans_lt hxy⟩
  refine tendsto_log_div hl hm hapos (fun n => ht (ε n)) (tendsto_log_one_div hε') (hb.mono fun n hn => ?_) (hexp.comp hε)
  have hai := inv_pos.2 (hapos n)
  rw [← ENNReal.ofReal_mul hai.le, ENNReal.ofReal_le_ofReal_iff (mul_pos hai (ht _)).le, ENNReal.ofReal_le_ofReal_iff hm.le, inv_mul_eq_div, le_div_iff₀ (hapos n), div_le_iff₀ (hapos n)] at hn
  exact hn

end ThickPoints.La
