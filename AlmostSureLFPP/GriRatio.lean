import AlmostSureLFPP.GriDet
import AlmostSureLFPP.KapCross
import AlmostSureLFPP.NogDet
import AlmostSureLFPP.OscMain
import AlmostSureLFPP.ShjMain

/-!
# Step B10, fourth part: the normalizer between two grid points

If `T_ε/a_ε → D_h` in probability, then `log a_ε - log a_ε' → 0` uniformly for `ε, ε'` in one interval of the grid `n^{-A}`. The crossing cost of one shell is compared on one realization. The shell depends on the realization: the crossing cost is monotone in the width, so all widths but countably many are continuity points, and D1 is not needed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal

namespace AlmostSureLFPP.Gri
open Skel
variable {d : ℕ}

/-- the crossing cost of `{a ≤ |x| ≤ b}` sees the field only in `Q_b` -/
theorem crossT_near (ψ : ℝ) (f g : C(Space d, ℝ)) {a b κ : ℝ} (ha : 0 < a) (hab : a < b) (h : ∀ z ∈ cbox (0 : Space d) b, ψ * f z ≤ ψ * g z + κ) : crossT (lfppDist ψ f) a b ≤ ENNReal.ofReal (Real.exp κ) * crossT (lfppDist ψ g) a b := by
  have e : ∀ f : C(Space d, ℝ), crossT (lfppDist ψ f) a b = weightedSetDistanceIn ψ f (cbox 0 b \ obox 0 a) (lsph 0 a) (lsph 0 b) := fun f => by
    rw [← crossT_plDist_eq_shell ψ f.continuous hab]
    exact congrArg (fun F => crossT F a b) (funext fun p => ST.lfppDist_eq_polygonal ψ f.continuous p.1 p.2)
  rw [e, e, weightedSetDistanceIn, weightedSetDistanceIn, ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top]
  exact iInf_mono fun p => Nzr.weightedDistanceIn_le_mul (fun z hz => h z hz.1) _ _

/-- a shell whose crossing cost is positive, finite and continuous in the width -/
theorem exists_level (D : LSCMetric (Space d)) (hD : IsLocallyRegular D.toExtMetric) (hfin : crossT D 1 2 < ∞) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b ≤ 2 ∧ 0 < crossT D a b ∧ crossT D a b < ∞ ∧ Tendsto (fun δ => crossT D (a - δ) (b + δ)) (𝓝[>] 0) (𝓝 (crossT D a b)) := by
  let cl : ℝ → ℝ := fun t => max (1 / 8) (min t (3 / 8))
  have h1 : ∀ t, 1 / 8 ≤ cl t ∧ cl t ≤ 3 / 8 := fun t => ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have h2 : Monotone cl := fun s t h => max_le_max le_rfl (min_le_min h le_rfl)
  have h3 : ∀ t ∈ Ioo (1 / 8 : ℝ) (3 / 8), cl t = t := fun t ht => by simp only [cl]; rw [min_eq_left ht.2.le, max_eq_right ht.1.le]
  let G : ℝ → ℝ≥0∞ := fun t => crossT D (3 / 2 - cl t) (3 / 2 + cl t)
  have hG : Monotone G := fun s t h => Kap.cross_mono hD (by linarith [h2 h]) (by linarith [(h1 s).1]) (by linarith [h2 h])
  obtain ⟨t, ht, hc⟩ : ∃ t ∈ Ioo (1 / 8 : ℝ) (3 / 8), ContinuousAt G t := by
    obtain ⟨t, h4, h5⟩ := (hG.countable_not_continuousAt.dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 (by norm_num : (1 / 8 : ℝ) < 3 / 8))
    exact ⟨t, h5, not_not.1 h4⟩
  have e : G t = crossT D (3 / 2 - t) (3 / 2 + t) := by simp only [G, h3 t ht]
  refine ⟨3 / 2 - t, 3 / 2 + t, by linarith [ht.2], by linarith [ht.1], by linarith [ht.2], ?_, ?_, ?_⟩
  · exact NonposCharge.Proofs.setDist_pos_of_disjoint D (isCompact_cbox _ _) (isCompact_lsph _ _) (disjoint_left.2 fun x hx hy => hy.2 fun i => (hx i).trans_lt (by linarith [ht.1]))
  · exact (Kap.cross_mono hD (by linarith [ht.2]) (by linarith [ht.1]) (by linarith [ht.2])).trans_lt hfin
  · have h5 : Tendsto (fun δ : ℝ => t + δ) (𝓝[>] 0) (𝓝 t) := by
      have : Tendsto (fun δ : ℝ => t + δ) (𝓝 0) (𝓝 (t + 0)) := (continuous_const.add continuous_id).tendsto 0
      rw [add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h6 := hc.tendsto.comp h5
    rw [e] at h6
    refine h6.congr' ?_
    filter_upwards [h5.eventually (Ioo_mem_nhds ht.1 ht.2)] with δ hδ
    simp only [G, Function.comp_apply, h3 _ hδ]
    congr 1 <;> ring

/-- **one realization**: two sequences of normalized metrics with the same limit, whose fields get close in `Q_2`, have normalizers with ratio `→ 1` -/
theorem ratio_seq (hd : 0 < d) {ψ : ℝ} (hψ : 0 < ψ) {D : LSCMetric (Space d)} (hD : IsLocallyRegular D.toExtMetric) (hfin : crossT D 1 2 < ∞) {a a' : ℕ → ℝ} (ha : ∀ n, 0 < a n) (ha' : ∀ n, 0 < a' n) {f f' : ℕ → C(Space d, ℝ)}
    (h : Assembly.EpiConverges (fun n p => ENNReal.ofReal (a n)⁻¹ * lfppDist ψ (f n) p) D) (h' : Assembly.EpiConverges (fun n p => ENNReal.ofReal (a' n)⁻¹ * lfppDist ψ (f' n) p) D)
    (hf : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ x ∈ cbox (0 : Space d) 2, |f n x - f' n x| ≤ η) {η : ℝ} (hη : 0 < η) : ∀ᶠ n in atTop, |Real.log (a n) - Real.log (a' n)| ≤ η := by
  obtain ⟨r, s, hr, hrs, hs, h0, h1, h2⟩ := exists_level D hD hfin
  have h3 := epi_crossT hd (fun n => inv_pos.2 (ha n)) h hr hrs h2
  have h3' := epi_crossT hd (fun n => inv_pos.2 (ha' n)) h' hr hrs h2
  set X : ℕ → ℝ≥0∞ := fun n => crossT (lfppDist ψ (f n)) r s with hX
  set X' : ℕ → ℝ≥0∞ := fun n => crossT (lfppDist ψ (f' n)) r s with hX'
  have hc : 0 < (crossT D r s).toReal := ENNReal.toReal_pos h0.ne' h1.ne
  have lim : ∀ {b : ℕ → ℝ} {Y : ℕ → ℝ≥0∞}, (∀ n, 0 < b n) → Tendsto (fun n => ENNReal.ofReal (b n)⁻¹ * Y n) atTop (𝓝 (crossT D r s)) →
      Tendsto (fun n => Real.log (Y n).toReal - Real.log (b n)) atTop (𝓝 (Real.log (crossT D r s).toReal)) ∧ ∀ᶠ n in atTop, 0 < (Y n).toReal ∧ Y n ≠ ∞ := fun {b Y} hb hY => by
    have h4 := (ENNReal.tendsto_toReal h1.ne).comp hY
    have h5 : ∀ᶠ n in atTop, 0 < (Y n).toReal ∧ Y n ≠ ∞ := by
      filter_upwards [h4.eventually (lt_mem_nhds hc)] with n hn
      simp only [Function.comp_apply, ENNReal.toReal_mul] at hn
      have h6 : 0 < (Y n).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg fun h => by rw [← h, mul_zero] at hn; exact lt_irrefl _ hn
      exact ⟨h6, fun h => by rw [h] at h6; simp at h6⟩
    refine ⟨((Real.continuousAt_log hc.ne').tendsto.comp h4).congr' ?_, h5⟩
    filter_upwards [h5] with n hn
    simp only [Function.comp_apply, ENNReal.toReal_mul]
    rw [ENNReal.toReal_ofReal (inv_pos.2 (hb n)).le, Real.log_mul (inv_pos.2 (hb n)).ne' hn.1.ne', Real.log_inv]; ring
  obtain ⟨h4, h5⟩ := lim ha h3
  obtain ⟨h4', h5'⟩ := lim ha' h3'
  have h6 := h4.sub h4'
  rw [sub_self] at h6
  filter_upwards [h5, h5', hf (η / 2 / ψ) (by positivity), h6.eventually (Metric.closedBall_mem_nhds 0 (half_pos hη))] with n h7 h7' h8 h9
  have h10 : ∀ x ∈ cbox (0 : Space d) s, |ψ * f n x - ψ * f' n x| ≤ η / 2 := fun x hx => by
    rw [← mul_sub, abs_mul, abs_of_pos hψ]
    exact (mul_le_mul_of_nonneg_left (h8 x (cbox_mono _ hs hx)) hψ.le).trans (mul_div_cancel₀ _ hψ.ne').le
  have cmp : ∀ {Y Y' : ℝ≥0∞}, 0 < Y.toReal → 0 < Y'.toReal → Y' ≠ ∞ → Y ≤ ENNReal.ofReal (Real.exp (η / 2)) * Y' → Real.log Y.toReal ≤ η / 2 + Real.log Y'.toReal := fun {Y Y'} g1 g2 g3 g4 => by
    have g5 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top g3) g4
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at g5
    have g6 := Real.log_le_log g1 g5
    rwa [Real.log_mul (Real.exp_pos _).ne' g2.ne', Real.log_exp] at g6
  have h11 := cmp h7.1 h7'.1 h7'.2 (crossT_near ψ (f n) (f' n) hr hrs fun z hz => by linarith [(abs_le.1 (h10 z hz)).2])
  have h12 := cmp h7'.1 h7.1 h7.2 (crossT_near ψ (f' n) (f n) hr hrs fun z hz => by linarith [(abs_le.1 (h10 z hz)).1])
  rw [Real.dist_eq, sub_zero, abs_le] at h9
  rw [abs_le]
  constructor <;> linarith [h9.1, h9.2]

theorem tendsto_of_cell {A : ℝ} (hA : 0 < A) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {ε : ℕ → Scale} (h : ∀ k, (ε k).1 ∈ cell A (n k)) : Tendsto ε atTop Assembly.smallScales :=
  ST.tendsto_smallScales.2 (squeeze_zero (fun k => (ε k).2.le) (fun k => (h k).2) ((tendsto_rpow_neg_atTop hA).comp (tendsto_natCast_atTop_atTop.comp hn)))

/-- **the normalizer in one interval of the grid** -/
theorem ratio [NeZero d] (hd : 2 ≤ d) {ψ q : ℝ} (hψ : 0 < ψ) {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P) {o : Option (Mollifier d)} {ρ₀ : ℝ} (ho : W.Adm o ρ₀)
    {a : Scale → ℝ} (ha : ∀ ε, 0 < a ε) (H : ConvP P ψ a (W.cut o) fun ω => D (W.h ω)) {A : ℝ} (hA : 0 < A) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ ε ε' : Scale, ε.1 ∈ cell A n → ε'.1 ∈ cell A n → |Real.log (a ε) - Real.log (a ε')| ≤ η := by
  by_contra hcon
  obtain ⟨n, hn, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  push Not at hbad
  choose ε ε' h1 h2 h3 using hbad
  obtain ⟨s, hs, H1⟩ := H ε (tendsto_of_cell hA hn.tendsto_atTop h1)
  obtain ⟨t, ht, H2⟩ := H (fun k => ε' (s k)) (tendsto_of_cell hA (hn.comp hs).tendsto_atTop fun k => h2 (s k))
  obtain ⟨ω, g1, g2, g3, g4, g5⟩ := (H1.and (H2.and ((gridOsc (Osc.main_a d) (Shj.main d) hd W o ho hA).and ((Nog.ae_regular P hD W.isNormalizedLGF).and (Nzr.ae_shell_lt_top P W.h hd hD W.isNormalizedLGF one_pos))))).exists
  have hfin : crossT (D (W.h ω)) 1 2 < ∞ := by
    have h4 : crossT (fun p : Space d × Space d => AllChargeCovariance.intDist (D (W.h ω)).toExtMetric univ p.1 p.2) 1 (2 * 1) < ∞ := g5
    rw [show (fun p : Space d × Space d => AllChargeCovariance.intDist (D (W.h ω)).toExtMetric univ p.1 p.2) = (D (W.h ω)).toExtMetric from funext fun p => ST.intDist_univ g4.isLength p.1 p.2, mul_one] at h4
    exact h4
  have g1' : Assembly.EpiConverges (fun k p => ENNReal.ofReal (a (ε (s (t k))))⁻¹ * lfppDist ψ (W.cut o (ε (s (t k))) ω) p) (D (W.h ω)) := tendsto_scT.2 ((tendsto_scT.1 g1).comp ht.tendsto_atTop)
  obtain ⟨k, hk⟩ := (ratio_seq (by omega) hψ g4 hfin (fun _ => ha _) (fun _ => ha _) g1' g2 (fun η hη => ((hn.comp (hs.comp ht)).tendsto_atTop.eventually (g3 2 η hη)).mono fun k hk => hk _ _ (h1 _) (h2 _)) hη).exists
  exact absurd hk (not_le.2 (h3 _))

end AlmostSureLFPP.Gri
