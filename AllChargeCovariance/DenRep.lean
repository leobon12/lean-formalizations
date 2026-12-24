import AllChargeCovariance.DenFam
import AllChargeCovariance.CloChart
import AllChargeCovariance.PulDefs

/-!
# The representing fields are close to the fields

`Reps`: charts `ψ_{p_k}`, `|p_k| → ∞`, whole-space fields `η_k`, and representations `G_k + c_k + q u_k` of `η_k^{ψ_{p_k}}` near growing sets.
`pairing_close`: `⟨G_k, f⟩ + c_k ∫f - ⟨η_k, f⟩ → 0` in probability. `nz_close`: the same for the normalized fields `G_k - ⟨G_k, ρ₀⟩`, `η_k - ⟨η_k, ρ₀⟩`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal Distributions

namespace AllChargeCovariance.Den
open AllChargeCovariance.Clo AllChargeCovariance.Coa

attribute [local instance] cylinder

variable {d : ℕ}

/-- A sequence of representations. -/
structure Reps (q : ℝ) {p : ℕ → Space d} (hp : ∀ k, p k ≠ 0) (N : ℕ → Opens (Space d)) (u : ℕ → C(Space d, ℝ)) {Ω : ℕ → Type} [∀ k, MeasurableSpace (Ω k)] (P : ∀ k, Measure (Ω k))
    (η : ∀ k, Ω k → Distribution d) (Q : ∀ k, Measure (Ω k × Distribution d)) (c : ∀ k, Ω k × Distribution d → ℝ) : Prop where
  pole : Tendsto (fun k => ‖p k‖) atTop atTop
  sub : ∀ k, N k ≤ Cha.away (p k)
  grow : ∀ V : Set (Space d), IsCompact V → ∀ᶠ k in atTop, V ⊆ N k
  log : ∀ k, ∀ y ∈ Glu.img (Cha.chart (hp k)) (N k), u k y = Real.log ((Cha.chart (hp k)).symm.lam y)
  field : ∀ k, IsWholeSpaceField (E := Space d) (η k) (P k)
  rep : ∀ k, Pul.IsRep q (Cha.chart (hp k)) (N k) (P k) (η k) (Q k) Prod.fst fun ω => ω.2 + Distribution.ofFun ⊤ (fun y => c k ω + q * u k y) volume ⊤

variable {q : ℝ} {p : ℕ → Space d} {hp : ∀ k, p k ≠ 0} {N : ℕ → Opens (Space d)} {u : ℕ → C(Space d, ℝ)} {Ω : ℕ → Type} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
  {η : ∀ k, Ω k → Distribution d} {Q : ∀ k, Measure (Ω k × Distribution d)} {c : ∀ k, Ω k × Distribution d → ℝ}

theorem Reps.img_grow (h : Reps q hp N u P η Q c) (hd : 0 < d) {V : Set (Space d)} (hV : IsCompact V) : ∀ᶠ k in atTop, V ⊆ Glu.img (Cha.chart (hp k)) (N k) := by
  have hs := confTo_chart_symm hd hp h.pole
  filter_upwards [hs.dom V hV, Metric.tendstoUniformlyOn_iff.1 (hs.unif V hV) 1 one_pos, h.grow _ (hV.cthickening (r := 1))] with k h1 h2 h3 y hy
  refine ⟨h1 hy, h3 (Metric.mem_cthickening_of_dist_le _ y _ _ hy ?_)⟩
  rw [dist_comm]; exact (h2 y hy).le

theorem Reps.u_small (h : Reps q hp N u P η Q c) (hd : 0 < d) {V : Set (Space d)} (hV : IsCompact V) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ k in atTop, ∀ y ∈ V, |q * u k y| ≤ δ := by
  have hs := confTo_chart_symm hd hp h.pole
  obtain ⟨δ', hδ', h1⟩ := Metric.continuousAt_iff.1 (Real.continuousAt_log one_ne_zero) (δ / (|q| + 1)) (by positivity)
  filter_upwards [h.img_grow hd hV, Metric.tendstoUniformlyOn_iff.1 (hs.lam V hV) δ' hδ'] with k h2 h3 y hy
  have h4 := h1 ((dist_comm _ _).trans_lt (h3 y hy))
  rw [Real.log_one, dist_zero_right, Real.norm_eq_abs, ← h.log k y (h2 hy), lt_div_iff₀ (by positivity)] at h4
  rw [abs_mul]
  nlinarith [abs_nonneg q, abs_nonneg (u k y)]

/-- `f` as a test function on an open set which contains its support. -/
def cut (f : Test d) (B : Opens (Space d)) (h : tsupport f ⊆ (B : Set (Space d))) : 𝓓(B, ℝ) := ⟨f, f.contDiff, f.hasCompactSupport, h⟩

theorem pairing_close (h : Reps q hp N u P η Q c) (hd : 0 < d) (f : Test d) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => Q k {ω | ε ≤ |ω.2 f + c k ω * (∫ x, f x) - η k ω.1 f|}) atTop (𝓝 0) := by
  classical
  let fk : ∀ k, 𝓓(Cha.away (-p k), ℝ) := fun k => if hk : tsupport f ⊆ (Glu.img (Cha.chart (hp k)) (N k) : Set (Space d)) then
    cut f _ (hk.trans (Glu.img_le (Cha.chart (hp k)) (N k))) else 0
  have himg := h.img_grow hd f.hasCompactSupport.isCompact
  have hfk : ∀ᶠ k in atTop, ⇑(fk k) = f := himg.mono fun k hk => by simp only [fk, dite_eq_left hk]; rfl
  have hs := confTo_chart_symm hd hp h.pole
  have h1 := push_prob (P := P) (by omega) q (confTo_chart hd hp h.pole) hs h.field hfk (half_pos hε)
  have h2 := shift_tendsto q hs hfk
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [himg, hfk, h2.eventually (Metric.ball_mem_nhds 0 (half_pos hε))] with k g1 g2 g3
  have hmp := (h.rep k).mp
  refine le_trans (measure_mono_ae ?_) ((Measure.le_map_apply hmp.measurable.aemeasurable _).trans_eq (by rw [hmp.map_eq]))
  filter_upwards [(h.rep k).eq] with ω he hω
  have k1 := congrArg (fun T : 𝓓'(Glu.img (Cha.chart (hp k)) (N k), ℝ) => T (cut f _ g1)) he
  have k2 : TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := Glu.img (Cha.chart (hp k)) (N k)) (Ω₂ := Cha.away (-p k)) (cut f _ g1) = fk k := by
    ext x; rw [g2]; exact congrFun (ST.coe_mono (Glu.img_le _ _) (cut f _ g1)) x
  have k3 : TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := Glu.img (Cha.chart (hp k)) (N k)) (Ω₂ := ⊤) (cut f _ g1) = f := by
    ext x; exact congrFun (ST.coe_mono le_top (cut f _ g1)) x
  change (ω.2 + Distribution.ofFun ⊤ (fun y => c k ω + q * u k y) volume ⊤) (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := Glu.img (Cha.chart (hp k)) (N k)) (Ω₂ := ⊤) (cut f _ g1)) =
    confPush q (Cha.chart (hp k)) (restr (Cha.away (p k)) (η k ω.1)) (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := Glu.img (Cha.chart (hp k)) (N k)) (Ω₂ := Cha.away (-p k)) (cut f _ g1)) at k1
  have hc : Continuous fun y => c k ω + q * u k y := by fun_prop
  have hfi : Integrable f := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hfu : Integrable fun y => f y * (q * u k y) := (f.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right
  have k4 : Distribution.ofFun ⊤ (fun y => c k ω + q * u k y) volume ⊤ f = c k ω * (∫ x, f x) + shift q (Cha.chart (hp k)) (fk k) := by
    have hl : LocallyIntegrableOn (fun y => c k ω + q * u k y) ((⊤ : Opens (Space d)) : Set (Space d)) volume := hc.locallyIntegrable.locallyIntegrableOn _
    rw [Distribution.ofFun_apply hl]
    have e : (fun y => f y • (c k ω + q * u k y)) = fun y => c k ω * f y + f y * (q * u k y) := by funext y; rw [smul_eq_mul]; ring
    rw [e, integral_add (hfi.const_mul _) hfu, integral_const_mul, shift]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change f y * (q * u k y) = fk k y * (q * Real.log ((Cha.chart (hp k)).symm.lam y))
    rw [g2]
    by_cases hy : y ∈ tsupport f
    · rw [h.log k y (g1 hy)]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, zero_mul]
  rw [k2, k3] at k1
  have k5 : ω.2 f + (c k ω * (∫ x, f x) + shift q (Cha.chart (hp k)) (fk k)) = confPush q (Cha.chart (hp k)) (restr (Cha.away (p k)) (η k ω.1)) (fk k) := by
    rw [← k1, ← k4]; rfl
  have k6 : |shift q (Cha.chart (hp k)) (fk k)| < ε / 2 := by simpa [Real.dist_eq] using g3
  change ε / 2 ≤ |confPush q (Cha.chart (hp k)) (restr (Cha.away (p k)) (η k ω.1)) (fk k) - η k ω.1 f|
  have k7 : ε ≤ |ω.2 f + c k ω * (∫ x, f x) - η k ω.1 f| := hω
  rw [← k5]
  have e : ω.2 f + c k ω * (∫ x, f x) - η k ω.1 f = (ω.2 f + (c k ω * (∫ x, f x) + shift q (Cha.chart (hp k)) (fk k)) - η k ω.1 f) - shift q (Cha.chart (hp k)) (fk k) := by ring
  rw [e] at k7
  linarith [k7.trans (abs_sub _ _)]

theorem nz_close (h : Reps q hp N u P η Q c) (hd : 0 < d) {ρ₀ : Test d} (hρ : ∫ x, ρ₀ x = 1) (f : Test d) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => Q k {ω | ε ≤ |nz ρ₀ ω.2 f - nz ρ₀ (η k ω.1) f|}) atTop (𝓝 0) := by
  set I := ∫ x, f x with hI
  have h1 := pairing_close h hd f (half_pos hε)
  have h2 := pairing_close h hd ρ₀ (ε := ε / 2 / (|I| + 1)) (by positivity)
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le) fun k => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_contra hno
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hno
  obtain ⟨n1, n2⟩ := hno
  have hω' : ε ≤ |nz ρ₀ ω.2 f - nz ρ₀ (η k ω.1) f| := hω
  rw [hρ, mul_one, lt_div_iff₀ (by positivity)] at n2
  have e : nz ρ₀ ω.2 f - nz ρ₀ (η k ω.1) f = (ω.2 f + c k ω * I - η k ω.1 f) - (ω.2 ρ₀ + c k ω - η k ω.1 ρ₀) * I := by
    rw [nz, nz, addConst_apply, addConst_apply, ← hI]; ring
  rw [e] at hω'
  have h4 := hω'.trans (abs_sub _ _)
  rw [abs_mul] at h4
  nlinarith [abs_nonneg I, abs_nonneg (ω.2 ρ₀ + c k ω - η k ω.1 ρ₀)]

end AllChargeCovariance.Den
