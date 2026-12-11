import LBMHigherDim.GMC.Ident.Sigma
import GMCTilings.GMC.SphereNorm
import GMCTilings.GMC.NegLimit
import GMCTilings.GMC.Core

/-!
# Two-scale covariances of GST's mollified field (blueprint L1, Lemma L1.3 (a), (b) for `θ = θ' = ρ`)

For the mollifier `ρ` of GMCTilings (`mollTest`), with two scales `s, t ∈ (0,1]`:
* `logCovRd_mollTest_le_two`: `I(ρ_{s,x}, ρ_{t,y}) ≤ -log|x-y| + c` (Lemma L1.3 (a), upper bound);
* `tendsto_logCovRd_mollTest_two`: `I(ρ_{s,x}, ρ_{t,y}) → -log|x-y|` as `(s,t) → (0,0)`, `x ≠ y` (Lemma L1.3 (b));
* `exp_aK_le_two`, `tendsto_exp_aK_two`: the same for GST's two-point exponent `aK` of `E[µ^s(f) µ^t(g)]`;
* `tendsto_integral_kernel_filter`: GST's dominated convergence for two-point kernels, along any countably generated filter.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- Translation form of the two-scale logarithmic covariance. -/
theorem logCovRd_mollTest_eq_two {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (u v : Rd d) :
    logCovRd (mollTest s u) (mollTest t v) = ∫ b, mollTest s 0 b * markovLogPot (mollTest t 0) (b + u - v) := by
  rw [logCovRd_eq_integral_mul_pot, ← integral_sub_right_eq_self
    (fun b => mollTest s 0 b * markovLogPot (mollTest t 0) (b + u - v)) u]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  simp only
  rw [mollTest_translate hs u a, markovLogPot_mollTest_translate ht v a, sub_add_cancel]

theorem continuous_logCovRd_mollTest_two (hd : 1 ≤ d) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Continuous fun p : Rd d × Rd d => logCovRd (mollTest s p.1) (mollTest t p.2) := by
  have hQ := continuous_markovLogPot hd (mollTest t (0 : Rd d))
  simp_rw [logCovRd_mollTest_eq_two hs ht]
  rw [← continuousOn_univ]
  refine continuousOn_integral_of_compact_support (f := fun (p : Rd d × Rd d) b =>
    mollTest s 0 b * markovLogPot (mollTest t 0) (b + p.1 - p.2)) (mollTest s (0 : Rd d)).hasCompactSupport ?_ ?_
  · refine Continuous.continuousOn ?_
    exact ((mollTest s (0 : Rd d)).continuous.comp continuous_snd).mul (hQ.comp (by fun_prop))
  · intro p b _ hb
    simp [image_eq_zero_of_notMem_tsupport hb]

/-- Two-scale upper bound, `s ≤ t`: `I(ρ_{s,x}, ρ_{t,y}) ≤ -log(|x-y| ∨ t) + c`. -/
theorem logCovRd_mollTest_le_of_le (hd : 1 ≤ d) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (x y : Rd d) :
    logCovRd (mollTest s x) (mollTest t y) ≤ -Real.log (max ‖x - y‖ t) + (cPotUp d + Real.log 2) := by
  have ht : 0 < t := hs.trans_le hst
  rw [logCovRd_eq_integral_mul_pot]
  have hc := continuous_markovLogPot hd (mollTest t y)
  have hi : Integrable fun u => mollTest s x u * markovLogPot (mollTest t y) u :=
    ((mollTest s x).continuous.mul hc).integrable_of_hasCompactSupport (mollTest s x).hasCompactSupport.mul_right
  have hbd : ∀ u, mollTest s x u * markovLogPot (mollTest t y) u ≤
      mollTest s x u * (-Real.log (max ‖x - y‖ t) + (cPotUp d + Real.log 2)) := by
    intro u
    by_cases hu : s ≤ ‖u - x‖
    · rw [mollTest_eq_zero hs hu]
      simp
    · refine mul_le_mul_of_nonneg_left ?_ (mollTest_nonneg hs x u)
      have hu' : ‖u - x‖ < s := not_le.1 hu
      have h1 := markovLogPot_mollTest_le hd ht y u
      have hm1 : 0 < max ‖u - y‖ t := lt_max_of_lt_right ht
      have hm2 : 0 < max ‖x - y‖ t := lt_max_of_lt_right ht
      have h2 : max ‖x - y‖ t ≤ 2 * max ‖u - y‖ t := by
        refine max_le ?_ ?_
        · have h3 : ‖x - y‖ ≤ ‖x - u‖ + ‖u - y‖ := norm_sub_le_norm_sub_add_norm_sub x u y
          rw [norm_sub_rev x u] at h3
          have h4 := le_max_left ‖u - y‖ t
          have h5 := le_max_right ‖u - y‖ t
          linarith
        · have h5 := le_max_right ‖u - y‖ t
          linarith
      have h6 := Real.log_le_log hm2 h2
      rw [Real.log_mul (by norm_num) hm1.ne'] at h6
      linarith
  have h7 := integral_mono hi ((integrable_mollTest s x).mul_const _) hbd
  rwa [integral_mul_const, integral_mollTest hs, one_mul] at h7

/-- **Lemma L1.3 (a), upper bound, two scales**: `I(ρ_{s,x}, ρ_{t,y}) ≤ -log|x-y| + c` for all `s, t > 0`. -/
theorem logCovRd_mollTest_le_two (hd : 1 ≤ d) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {x y : Rd d} (hxy : x ≠ y) :
    logCovRd (mollTest s x) (mollTest t y) ≤ -Real.log ‖x - y‖ + (cPotUp d + Real.log 2) := by
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  rcases le_total s t with hst | hts
  · have h1 := logCovRd_mollTest_le_of_le hd hs hst x y
    have h2 := Real.log_le_log hr (le_max_left ‖x - y‖ t)
    linarith
  · rw [markov_logCovRd_comm hd]
    have h1 := logCovRd_mollTest_le_of_le hd ht hts y x
    rw [norm_sub_rev y x] at h1
    have h2 := Real.log_le_log hr (le_max_left ‖x - y‖ s)
    linarith

/-- **Lemma L1.3 (b), two scales**: `|I(ρ_{s,v}, ρ_{t,w}) + log|v-w|| ≤ 2(s+t)/|v-w|` when `2(s+t) ≤ |v-w|`. -/
theorem abs_logCovRd_mollTest_sub_le_two (hd : 1 ≤ d) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {v w : Rd d} (hvw : v ≠ w)
    (hst : 2 * (s + t) ≤ ‖v - w‖) :
    |logCovRd (mollTest s v) (mollTest t w) - -Real.log ‖v - w‖| ≤ 2 * (s + t) / ‖v - w‖ := by
  have hne : v - w ≠ 0 := sub_ne_zero.2 hvw
  set r := ‖v - w‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 hne
  rw [logCovRd_eq_integral_mul_pot]
  have hc := continuous_markovLogPot hd (mollTest t w)
  have hi : Integrable fun x => mollTest s v x * markovLogPot (mollTest t w) x :=
    ((mollTest s v).continuous.mul hc).integrable_of_hasCompactSupport (mollTest s v).hasCompactSupport.mul_right
  refine abs_integral_mollTest_sub_le hs hi fun x hx => ?_
  have e : markovLogPot (mollTest t w) x = ∫ y, mollTest t w y * -Real.log ‖x - y‖ := by
    unfold markovLogPot
    exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
  rw [e]
  have hi2 : Integrable fun y => mollTest t w y * -Real.log ‖x - y‖ :=
    (integrable_mul_log hd (mollTest t w) x).congr (ae_of_all _ fun y => mul_comm _ _)
  refine abs_integral_mollTest_sub_le ht hi2 fun y hy => ?_
  set p : Rd d := (x - v) - (y - w) with hp
  have hpn : ‖p‖ ≤ s + t := by
    have := norm_sub_le (x - v) (y - w)
    rw [← hp] at this
    linarith
  have e2 : x - y = (v - w) + p := by rw [hp]; abel
  have h3 := abs_log_norm_add_sub_le hne (p := p) (by rw [← hr]; linarith)
  rw [← e2, ← hr] at h3
  have e3 : -Real.log ‖x - y‖ - -Real.log r = -(Real.log ‖x - y‖ - Real.log r) := by ring
  rw [e3, abs_neg]
  refine h3.trans ?_
  rw [div_le_div_iff_of_pos_right hr0]
  linarith

/-- **Lemma L1.3 (b), two scales**: `I(ρ_{s,v}, ρ_{t,w}) → -log|v-w|` as `(s,t) → (0,0)`, `v ≠ w`. -/
theorem tendsto_logCovRd_mollTest_two (hd : 1 ≤ d) {v w : Rd d} (hvw : v ≠ w) :
    Tendsto (fun p : ℝ × ℝ => logCovRd (mollTest p.1 v) (mollTest p.2 w)) (𝓝[>] 0 ×ˢ 𝓝[>] 0)
      (𝓝 (-Real.log ‖v - w‖)) := by
  set r := ‖v - w‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 hvw)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpos : 0 < min (r / 4) (ε * r / 8) := lt_min (by positivity) (by positivity)
  filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT hpos) (Ioo_mem_nhdsGT hpos)] with p hp
  obtain ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩ := hp
  have h1 : p.1 < r / 4 := hs1.trans_le (min_le_left _ _)
  have h2 : p.1 < ε * r / 8 := hs1.trans_le (min_le_right _ _)
  have h3 : p.2 < r / 4 := ht1.trans_le (min_le_left _ _)
  have h4 : p.2 < ε * r / 8 := ht1.trans_le (min_le_right _ _)
  rw [Real.dist_eq]
  refine (abs_logCovRd_mollTest_sub_le_two hd hs0 ht0 hvw (by rw [← hr]; linarith)).trans_lt ?_
  rw [← hr, div_lt_iff₀ hr0]
  nlinarith

/-- The constant of the two-scale domination of `exp aK`. -/
noncomputable def cAK2 (d : ℕ) (β R : ℝ) : ℝ :=
  Real.exp (3 * β ^ 2 * kappaSphere d + 4 * β ^ 2 * (2 ^ d + Real.log (R + 2)) + β ^ 2 * (cPotUp d + Real.log 2))

/-- **Domination of the two-point exponent, two scales**: `exp aK(s,t,x,y) ≤ C |x-y|^{-β²}` on `B̄(0,R)`. -/
theorem exp_aK_le_two (hd : 2 ≤ d) (β : ℝ) {s t : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1) {R : ℝ}
    {x y : Rd d} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (hxy : x ≠ y) :
    Real.exp (aK β s t x y) ≤ cAK2 d β R * rz (β ^ 2) (x - y) := by
  have hd1 : 1 ≤ d := by omega
  have ha : |sphA (mollTest s x)| ≤ 2 ^ d + Real.log (R + 2) :=
    (abs_sphA_mollTest_le hd hs hs1 x).trans (add_le_add le_rfl (Real.log_le_log (by positivity) (by linarith)))
  have hb : |sphA (mollTest t y)| ≤ 2 ^ d + Real.log (R + 2) :=
    (abs_sphA_mollTest_le hd ht ht1 y).trans (add_le_add le_rfl (Real.log_le_log (by positivity) (by linarith)))
  unfold aK cAK2 rz
  exact exp_three_le ha hb (logCovRd_mollTest_le_two hd1 hs ht hxy) (norm_pos_iff.2 (sub_ne_zero.2 hxy))

/-- The two-point exponent converges as `(s,t) → (0,0)`, `x ≠ y`. -/
theorem tendsto_exp_aK_two (hd : 2 ≤ d) (β : ℝ) {x y : Rd d} (hxy : x ≠ y) :
    Tendsto (fun p : ℝ × ℝ => Real.exp (aK β p.1 p.2 x y)) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (q2K β x y)) := by
  have hd1 : 1 ≤ d := by omega
  unfold aK q2K
  refine Real.continuous_exp.continuousAt.tendsto.comp ?_
  exact ((((tendsto_sphA_mollTest hd x).comp tendsto_fst).const_mul _ |>.const_sub _).sub
    (((tendsto_sphA_mollTest hd y).comp tendsto_snd).const_mul _)).add
    ((tendsto_logCovRd_mollTest_two hd1 hxy).const_mul _)

theorem measurable_exp_aK_two (hd : 2 ≤ d) (β : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Measurable fun p : Rd d × Rd d => Real.exp (aK β s t p.1 p.2) := by
  have hd1 : 1 ≤ d := by omega
  unfold aK
  have h1 := (continuous_sphA_mollTest (d := d) hd hs).measurable
  have h2 := (continuous_sphA_mollTest (d := d) hd ht).measurable
  exact Real.measurable_exp.comp (((measurable_const.sub ((h1.comp measurable_fst).const_mul _)).sub
    ((h2.comp measurable_snd).const_mul _)).add ((continuous_logCovRd_mollTest_two (d := d) hd1 hs ht).measurable.const_mul _))

/-- **Dominated convergence for two-point kernels along any countably generated filter** (GST's
`tendsto_integral_kernel`, with `𝓝[>] 0` replaced by `l`). -/
theorem tendsto_integral_kernel_filter {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] (hd : 1 ≤ d) {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ : κ < d) {f g : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hg : Continuous g)
    (hgc : HasCompactSupport g) {K : ι → Rd d × Rd d → ℝ} {K₀ : Rd d × Rd d → ℝ} (hKm : ∀ᶠ r in l, Measurable (K r))
    (hK0 : ∀ᶠ r in l, ∀ p, 0 ≤ K r p)
    (hdom : ∀ R : ℝ, ∃ c : ℝ, ∀ᶠ r in l, ∀ p : Rd d × Rd d, ‖p.1‖ ≤ R → ‖p.2‖ ≤ R → p.1 ≠ p.2 →
      K r p ≤ c * rz κ (p.1 - p.2))
    (hlim : ∀ᵐ p : Rd d × Rd d, Tendsto (fun r => K r p) l (𝓝 (K₀ p))) :
    (∀ᶠ r in l, Integrable fun p : Rd d × Rd d => f p.1 * g p.2 * K r p) ∧
      Tendsto (fun r => ∫ p : Rd d × Rd d, f p.1 * g p.2 * K r p) l (𝓝 (∫ p : Rd d × Rd d, f p.1 * g p.2 * K₀ p)) := by
  obtain ⟨R₁, hR₁⟩ := hfc.isCompact.isBounded.subset_closedBall (0 : Rd d)
  obtain ⟨R₂, hR₂⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : Rd d)
  set R := max R₁ R₂ with hRdef
  have hfR : ∀ x, ¬ ‖x‖ ≤ R → f x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun hm =>
    hx ((by simpa using hR₁ hm : ‖x‖ ≤ R₁).trans (le_max_left _ _))
  have hgR : ∀ x, ¬ ‖x‖ ≤ R → g x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun hm =>
    hx ((by simpa using hR₂ hm : ‖x‖ ≤ R₂).trans (le_max_right _ _))
  obtain ⟨c, hc⟩ := hdom R
  have hI := integrable_mul_rz hd hκ0 hκ hf.norm (hfc.norm) hg.norm (hgc.norm)
  have hbound : Integrable fun p : Rd d × Rd d => ‖f p.1‖ * ‖g p.2‖ * rz κ (p.1 - p.2) * |c| := hI.mul_const _
  have hb : ∀ᶠ r in l, ∀ᵐ p : Rd d × Rd d, ‖f p.1 * g p.2 * K r p‖ ≤
      ‖f p.1‖ * ‖g p.2‖ * rz κ (p.1 - p.2) * |c| := by
    filter_upwards [hc, hK0] with r h1 h2
    filter_upwards [ae_fst_ne_snd hd] with p hp
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (h2 p)]
    by_cases h3 : ‖p.1‖ ≤ R
    · by_cases h4 : ‖p.2‖ ≤ R
      · have h5 := (h1 p h3 h4 hp).trans (mul_le_mul_of_nonneg_right (le_abs_self c) (rz_nonneg _ _))
        calc ‖f p.1‖ * ‖g p.2‖ * K r p ≤ ‖f p.1‖ * ‖g p.2‖ * (|c| * rz κ (p.1 - p.2)) :=
              mul_le_mul_of_nonneg_left h5 (by positivity)
          _ = _ := by ring
      · simp [hgR _ h4]
    · simp [hfR _ h3]
  have hmeas : ∀ᶠ r in l, Measurable fun p : Rd d × Rd d => f p.1 * g p.2 * K r p := by
    filter_upwards [hKm] with r hr
    exact ((hf.comp continuous_fst).mul (hg.comp continuous_snd)).measurable.mul hr
  refine ⟨?_, ?_⟩
  · filter_upwards [hb, hmeas] with r h1 h2
    exact hbound.mono' h2.aestronglyMeasurable h1
  · refine tendsto_integral_filter_of_dominated_convergence _ (hmeas.mono fun r hr => hr.aestronglyMeasurable) hb
      hbound ?_
    filter_upwards [hlim] with p hp
    exact hp.const_mul _

end LBMHigherDim
