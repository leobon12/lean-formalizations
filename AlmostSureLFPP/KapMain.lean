import AlmostSureLFPP.KapRatio
import AlmostSureLFPP.NzrMedian
import AlmostSureLFPP.SlfLevel

/-!
# Step KAP: ratios of the units

`main : Skel.StKap d`. By B0 (`Slf.exists_level`) the pair `(D_h, T_{v_n})` at the scale `2^{-j}` about `0` is, up to the units `s_D`, `s_T = κ s_D`, the pair `(D_{h'}, T'_{v_n-j})` of a second world `W'` with the same law. `Near` gives `Cmp` for both (`cmp_of_near`, and `cmp_law` for `W'`);
`ratio_le` in both directions gives `κ, κ⁻¹ ≤ e C_E²`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open HigherDimLQGMetric (IsNormalizedLGF sphereAvg)
open AlmostSureLFPP.Skel
open scoped ENNReal

namespace AlmostSureLFPP.Kap
variable {d : ℕ}

/-! ### Facts about `D_h` -/

/-- A lsc separating length metric whose finite curves are Euclidean continuous is locally regular. (The same proof as in `LczReg`, step J19c.) -/
theorem regular (D : LSCMetric (Space d)) (hlen : D.toExtMetric.IsLength) (hc : Continuous D.toExtMetric.val) : IsLocallyRegular D.toExtMetric where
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
    refine (iInf_compact_pos D hS ?_).trans_le (le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_)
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
      have hPc := hc.comp_continuousOn hP.2
      let r : ℝ → ℝ := fun t => ‖WithLp.ofLp (P t) - WithLp.ofLp x‖
      have hr : ContinuousOn r (Icc a b) := (((PiLp.continuous_ofLp 2 _).comp_continuousOn hPc).sub continuousOn_const).norm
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
      exact weyl_le_sub D.toExtMetric _ hP hL le_rfl ht.1 ht.2

section AE
variable {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution d}

theorem ae_regular (hD : IsLQGMetric ψ q D) (hh : IsNormalizedLGF h P) : ∀ᵐ ω ∂P, IsLocallyRegular (D (h ω)).toExtMetric := by
  filter_upwards [ST.ae_isLength hD P h hh, Nzr.ae_continuous_val P h hD hh] with ω h1 h2 using regular _ h1 h2

theorem ae_nice (hd : 2 ≤ d) (hD : IsLQGMetric ψ q D) (hh : IsNormalizedLGF h P) : ∀ᵐ ω ∂P, Nice (D (h ω)).toExtMetric := by
  filter_upwards [ae_regular hD hh, Nzr.ae_shell_lt_top P h hd hD hh (a := 2 / 3) (by norm_num)] with ω h1 h2
  refine ⟨fun α α' β' β h3 h4 h5 => cross_mono h1 h3 h4 h5, ?_, ?_⟩
  · refine (iInf_compact_pos (D (h ω)) (S := cbox 0 (7 / 8) ×ˢ lsph 0 (9 / 8)) ((isCompact_cbox _ _).prod (isCompact_lsph _ _)) ?_).trans_le (le_iInf₂ fun x hx => le_iInf₂ fun y hy => iInf₂_le (x, y) ⟨hx, hy⟩)
    rintro ⟨x, y⟩ ⟨hx, hy⟩ (rfl : x = y)
    exact hy.2 fun i => (hx i).trans_lt (by norm_num)
  · have h3 : (fun p : Space d × Space d => AllChargeCovariance.intDist (D (h ω)).toExtMetric univ p.1 p.2) = (D (h ω)).toExtMetric := funext fun p => ST.intDist_univ h1.isLength p.1 p.2
    have h4 : crossT (fun p : Space d × Space d => AllChargeCovariance.intDist (D (h ω)).toExtMetric univ p.1 p.2) (2 / 3) (2 * (2 / 3)) < ∞ := h2
    rw [h3] at h4
    norm_num at h4 ⊢
    exact h4

/-! ### The second world -/

theorem measurable_cross_D (hD : IsLQGMetric ψ q D) (α β : ℝ) : Measurable fun g => crossT (D g).toExtMetric α β :=
  Nzr.measurable_setDist hD (isCompact_cbox _ _) (isCompact_lsph _ _)

theorem measurable_cross_T (ψ a α β : ℝ) : Measurable fun φ : C(Space d, ℝ) => crossT (pathMet ψ (nfld ψ a φ)) α β := by
  have h1 : Continuous fun φ : C(Space d, ℝ) => nfld ψ a φ := continuous_id.sub continuous_const
  have h2 : (fun φ : C(Space d, ℝ) => crossT (pathMet ψ (nfld ψ a φ)) α β) = fun φ => setDist (lfppDist ψ (nfld ψ a φ)) (cbox 0 α) (lsph 0 β) := funext fun φ => by
    have h3 : (pathMet ψ (nfld ψ a φ) : Space d × Space d → ℝ≥0∞) = lfppDist ψ (nfld ψ a φ) := funext fun p => pathMet_apply ψ _ p.1 p.2
    rw [h3]; rfl
  rw [h2]
  exact (ST.measurable_setDist_lfppDist ψ _ _).comp h1.measurable

omit [IsProbabilityMeasure P] in
theorem adm_of_ker [NeZero d] {W W' : World (d := d) P} (hk : W'.ker = W.ker) {o : Option (Mollifier d)} {ρ : ℝ} (hA : W.Adm o ρ) : W'.Adm o ρ := by
  cases W <;> cases W' <;> cases o <;> first | exact hA | exact trivial | cases hk

/-- Events of `(h, W.cut)` have the same probability for two worlds with one kernel. -/
theorem law_le [NeZero d] (hd : 2 ≤ d) {W W' : World (d := d) P} (hk : W'.ker = W.ker) {o : Option (Mollifier d)} {ρ : ℝ} (hA : W.Adm o ρ) {v : ℝ} (hv : 0 ≤ v) {S : Set (Distribution d × C(Space d, ℝ))} (hS : MeasurableSet S) :
    P {ω | (W'.h ω, W'.cut o (dep v) ω) ∈ S} ≤ P {ω | (W.h ω, W.cut o (dep v) ω) ∈ S} := by
  have hε : W.ker = none ∨ (dep v).1 ≤ 1 := Or.inr (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith))
  obtain ⟨m1, m2⟩ := Slf.main_law d hd P P W W' hk.symm o ρ hA (dep v) hε
  have m3 := (Slf.main_law d hd P P W' W hk o ρ (adm_of_ker hk hA) (dep v) (hk ▸ hε)).1
  have e1 := Measure.map_apply_of_aemeasurable m1 hS
  have e2 := Measure.map_apply_of_aemeasurable m3 hS
  rw [← m2] at e2
  exact (e2.symm.trans e1).le

/-- `Cmp` depends only on the law of `(h, W.cut)`. -/
theorem cmp_law [NeZero d] (hd : 2 ≤ d) (hD : IsLQGMetric ψ q D) {C : ℝ} {W W' : World (d := d) P} (hk : W'.ker = W.ker) {o : ℕ → Option (Mollifier d)} {ρ : ℕ → ℝ} {a : ℕ → Scale → ℝ} {v : ℕ → ℝ}
    (hA : ∀ n, W.Adm (o n) (ρ n)) (hv : ∀ᶠ n in atTop, 0 ≤ v n) :
    (Cmp P C (fun _ ω => W.M D ω) (fun n ω => W.T (o n) ψ (a n) (v n) ω) → Cmp P C (fun _ ω => W'.M D ω) fun n ω => W'.T (o n) ψ (a n) (v n) ω) ∧
    (Cmp P C (fun n ω => W.T (o n) ψ (a n) (v n) ω) (fun _ ω => W.M D ω) → Cmp P C (fun n ω => W'.T (o n) ψ (a n) (v n) ω) fun _ ω => W'.M D ω) := by
  constructor
  all_goals
    intro h α α' β' β b b' h0 h1 h2 h3 hb hbb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h α α' β' β b b' h0 h1 h2 h3 hb hbb) (Eventually.of_forall fun _ => bot_le) (hv.mono fun n hn => ?_)
  · exact law_le hd hk (hA n) hn (S := {p | crossT (D p.1).toExtMetric α β ≤ ENNReal.ofReal b ∧ ENNReal.ofReal b' ≤ crossT (pathMet ψ (nfld ψ (a n (dep (v n))) p.2)) α' β'})
      ((measurableSet_le ((measurable_cross_D hD α β).comp measurable_fst) measurable_const).inter (measurableSet_le measurable_const ((measurable_cross_T ψ _ α' β').comp measurable_snd)))
  · exact law_le hd hk (hA n) hn (S := {p | crossT (pathMet ψ (nfld ψ (a n (dep (v n))) p.2)) α β ≤ ENNReal.ofReal b ∧ ENNReal.ofReal b' ≤ crossT (D p.1).toExtMetric α' β'})
      ((measurableSet_le ((measurable_cross_T ψ _ α β).comp measurable_snd) measurable_const).inter (measurableSet_le measurable_const ((measurable_cross_D hD α' β').comp measurable_fst)))

end AE

/-! ### The theorem -/

theorem smul_of_aff {F G : ExtMetric (Space d)} {c r : PosReal} (h : affMet c⁻¹ r 0 F = G) (x y : Space d) : F ((r : ℝ) • x, (r : ℝ) • y) = ENNReal.ofReal c * G (x, y) := by
  rw [← h, affMet_apply, zero_add, zero_add, ← mul_assoc, ← ENNReal.ofReal_mul c.2.le]
  have h1 : (c : ℝ) * ((c⁻¹ : PosReal) : ℝ) = 1 := mul_inv_cancel₀ c.2.ne'
  rw [h1, ENNReal.ofReal_one, one_mul]

theorem invert {F G : Space d × Space d → ℝ≥0∞} {k r : ℝ} (hk : 0 < k) (hr : 0 < r) (h : ∀ x y, F (r • x, r • y) = ENNReal.ofReal k * G (x, y)) (x y : Space d) : G (r⁻¹ • x, r⁻¹ • y) = ENNReal.ofReal k⁻¹ * F (x, y) := by
  have h1 := h (r⁻¹ • x) (r⁻¹ • y)
  rw [smul_inv_smul₀ hr.ne', smul_inv_smul₀ hr.ne'] at h1
  rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 hk).le, inv_mul_cancel₀ hk.ne', ENNReal.ofReal_one, one_mul]

/-- **Step KAP.** -/
theorem main (d : ℕ) [NeZero d] : StKap d := by
  intro hd ψ q D hD f hf CE hCE Ω _ P _ W o ρ a v j hA ha hv _ hN hN'
  have hψ : 0 < ψ := by cases hD with
    | plane h _ => exact h
    | higher h _ _ => exact h
  obtain ⟨W', hk, hlev⟩ := Slf.exists_level hd P W 0 j
  have hreg := ae_regular hD W.isNormalizedLGF
  have c1 := cmp_of_near hψ hCE hf hreg hN
  have c2 := cmp_of_near hψ hCE hf hreg hN'
  have hv' : ∀ᶠ n in atTop, (j : ℝ) ≤ v n := hv.eventually_ge_atTop _
  have hv0 : ∀ᶠ n in atTop, 0 ≤ v n - j := hv'.mono fun n h => sub_nonneg.2 h
  have l2 := cmp_law hd hD (C := CE) hk (a := a) (v := fun n => v n - j) hA hv0
  set u : Ω → ℝ := fun ω => (uD ψ q j (sphereAvg (W.h ω) (rad j) 0) : ℝ) with hu
  have hu0 : ∀ ω, 0 < u ω := fun ω => (uD ψ q j (sphereAvg (W.h ω) (rad j) 0)).2
  have hr : (0 : ℝ) < rad j := (rad j).2
  have hκ : ∀ n, 0 < kap ψ q (a n) (v n) j := fun n => kap_pos (ha n) j
  -- both metrics at the scale `2^{-j}`
  have key : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, (∀ x y, W.M D ω ((rad j : ℝ) • x, (rad j : ℝ) • y) = ENNReal.ofReal (u ω) * W'.M D ω (x, y)) ∧
      ∀ x y, W.T (o n) ψ (a n) (v n) ω ((rad j : ℝ) • x, (rad j : ℝ) • y) = ENNReal.ofReal (kap ψ q (a n) (v n) j * u ω) * W'.T (o n) ψ (a n) (v n - j) ω (x, y) := by
    filter_upwards [hv'] with n hn
    filter_upwards [hlev ψ q D hD (o n) (ρ n) (hA n) (a n) (ha n) (v n) (Or.inr hn)] with ω hω
    refine ⟨smul_of_aff (congrArg Prod.fst hω), fun x y => ?_⟩
    rw [← uT_div_uD (c := sphereAvg (W.h ω) (rad j) 0) (ha n) j, div_mul_cancel₀ _ (hu0 ω).ne']
    exact smul_of_aff (congrArg Prod.snd hω) x y
  have hM : ∀ᵐ ω ∂P, ∀ x y, W.M D ω ((rad j : ℝ) • x, (rad j : ℝ) • y) = ENNReal.ofReal (u ω) * W'.M D ω (x, y) := by
    obtain ⟨n, hn⟩ := key.exists
    exact hn.mono fun _ h => h.1
  have r1 := ratio_le hCE hr hu0 hκ hM (key.mono fun n hn => hn.mono fun _ h => h.2) (ae_nice hd hD W'.isNormalizedLGF) c1.1 (l2.2 c2.2)
  have r2 := ratio_le (M₁ := fun ω => W'.M D ω) (M₂ := fun ω => W.M D ω) (T₁ := fun n ω => W'.T (o n) ψ (a n) (v n - j) ω) (T₂ := fun n ω => W.T (o n) ψ (a n) (v n) ω) (u := fun ω => (u ω)⁻¹) (κ := fun n => (kap ψ q (a n) (v n) j)⁻¹)
    hCE (inv_pos.2 hr) (fun ω => inv_pos.2 (hu0 ω)) (fun n => inv_pos.2 (hκ n)) (hM.mono fun ω h => invert (hu0 ω) hr h)
    (key.mono fun n hn => hn.mono fun ω h => by rw [← mul_inv]; exact invert (mul_pos (hκ n) (hu0 ω)) hr h.2) (ae_nice hd hD W.isNormalizedLGF) (l2.1 c2.1) c1.2
  have hC0 : 0 < CE := one_pos.trans_le hCE
  have hlog : Real.log (CE ^ 2 * Real.exp 1) = 2 * Real.log CE + 1 := by
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]; norm_num
  filter_upwards [r1, r2] with n h1 h2
  have h3 := Real.log_le_log (hκ n) h1
  have h4 := Real.log_le_log (inv_pos.2 (hκ n)) h2
  rw [hlog] at h3 h4
  rw [Real.log_inv] at h4
  exact abs_le.2 ⟨by linarith, h3⟩

end AlmostSureLFPP.Kap
