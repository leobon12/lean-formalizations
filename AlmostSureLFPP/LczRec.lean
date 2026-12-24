import AlmostSureLFPP.LczReg
import AlmostSureLFPP.SkelJ1

/-!
# Step J19c, second part: recovery

`recovery`: if `(e^{ψ g₀}·D)(x,y) < c`, then for `n` large there are points close to `x`, `y` with `T_n^{g_n}`-distance `< c`. From J19a for the setting with the weight `f_i ≈ g₀` on a big cube. `epi_of`: this and the lower bound give convergence in the lsc topology.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal

namespace AlmostSureLFPP.Lcz
open Skel
variable {d : ℕ} {ψ : ℝ} {f : ℕ → C(Space d, ℝ)} {D : LSCMetric (Space d)} {φ : ℕ → C(Space d, ℝ)}

theorem subset_cbox {S : Set (Space d)} (hS : IsCompact S) : ∃ R : ℝ, 0 ≤ R ∧ S ⊆ cbox 0 R := by
  obtain ⟨R, hR⟩ := hS.isBounded.exists_norm_le
  refine ⟨max R 0, le_max_right _ _, fun x hx i => ?_⟩
  rw [PiLp.zero_apply, sub_zero]
  exact ((PiLp.norm_apply_le x i).trans (hR x hx)).trans (le_max_left _ _)

theorem unif_cbox {g : ℕ → C(Space d, ℝ)} {g₀ : C(Space d, ℝ)} (hg : Tendsto g atTop (𝓝 g₀)) (R : ℝ) {η : ℝ} (hη : 0 < η) : ∀ᶠ n in atTop, ∀ x ∈ cbox (0 : Space d) R, |g n x - g₀ x| ≤ η :=
  (Metric.tendstoUniformlyOn_iff.1 (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 hg _ (HigherDimLFPP.Osc.isCompact_box 0 R)) η hη).mono fun n hn x hx => by
    have := hn x hx
    rw [dist_comm, Real.dist_eq] at this
    exact this.le

/-- **the curves of `T_n^{f_i}` and of `T_n^{g_n}`** in a cube on which `f_i` and `g_n` are close to `g₀` -/
theorem path_change (hψ : 0 < ψ) {g g₀ f' φ' : C(Space d, ℝ)} {S : Set (Space d)} {η : ℝ} (h1 : ∀ x ∈ S, |g x - g₀ x| ≤ η) (h2 : ∀ x ∈ S, |f' x - g₀ x| ≤ η) {P : ℝ → Space d} {a b : ℝ} :
    (FinCurve (pathMet ψ (φ' + f')) S P a b → FinCurve (pathMet ψ (φ' + g)) S P a b ∧ (pathMet ψ (φ' + g)).len P a b ≤ ENNReal.ofReal (Real.exp (ψ * (2 * η))) * (pathMet ψ (φ' + f')).len P a b) ∧
    (FinCurve (pathMet ψ (φ' + g)) S P a b → FinCurve (pathMet ψ (φ' + f')) S P a b ∧ (pathMet ψ (φ' + f')).len P a b ≤ ENNReal.ofReal (Real.exp (ψ * (2 * η))) * (pathMet ψ (φ' + g)).len P a b) := by
  have hr := pathMet_isLocallyRegular ψ φ'
  rw [pathMet_W, pathMet_W]
  constructor <;> intro h <;> refine len_change hψ hr _ _ h fun x hx => ?_ <;>
  · have k1 := abs_le.1 (h1 x hx)
    have k2 := abs_le.1 (h2 x hx)
    linarith [k1.1, k1.2, k2.1, k2.2]

theorem exists_eta {ψ l c : ℝ} (h : l < c) : ∃ η : ℝ, 0 < η ∧ Real.exp (ψ * (2 * η)) * (Real.exp (ψ * η) * l + η) < c := by
  have h1 : ContinuousAt (fun η : ℝ => Real.exp (ψ * (2 * η)) * (Real.exp (ψ * η) * l + η)) 0 := by fun_prop
  have h2 : ∀ᶠ η in 𝓝 (0 : ℝ), Real.exp (ψ * (2 * η)) * (Real.exp (ψ * η) * l + η) < c := h1.eventually_lt continuousAt_const (by simpa using h)
  obtain ⟨η, h3, h4⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin : ∀ᶠ η in 𝓝[>] (0 : ℝ), _ ∧ η ∈ Ioi 0).exists
  exact ⟨η, h4, h3⟩

/-- **recovery** -/
theorem recovery (hA : StJ19a d) (hd : 2 ≤ d) (h : Lim ψ 1 f D φ) {g : ℕ → C(Space d, ℝ)} {g₀ : C(Space d, ℝ)} (hg : Tendsto g atTop (𝓝 g₀)) {x y : Space d} {c : ℝ≥0∞} (hc : W ψ D.toExtMetric g₀ (x, y) < c) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ n in atTop, ∃ x' ∈ cbox x ρ, ∃ y' ∈ cbox y ρ, pathMet ψ (φ n + g n) (x', y') < c := by
  have hD := reg h
  have hE := W_reg (ψ := ψ) hD g₀
  rw [← hE.isLength x y] at hc
  obtain ⟨l, P, hl, -, rfl, rfl, hlc, hlip⟩ := exists_unit_path (U := univ) (D := W ψ D.toExtMetric g₀) (c := c) (by
    rw [NonposCharge.intDist, show (W ψ D.toExtMetric g₀).pt '' univ = univ from image_univ_of_surjective fun z => ⟨(W ψ D.toExtMetric g₀).val z, rfl⟩]; exact hc)
  obtain ⟨c', hc1, hc2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hlc |>.imp fun c' h => (⟨(ENNReal.ofReal_lt_ofReal_iff_of_nonneg hl).1 h.2.1, h.2.2⟩ : l < c' ∧ ENNReal.ofReal c' < c)
  have hl1 := lip_iff.2 hlip
  have hlen : (W ψ D.toExtMetric g₀).len P 0 l ≤ ENNReal.ofReal l := by simpa using len_le_of_lip hl1
  have hP : (W ψ D.toExtMetric g₀).IsCurve P 0 l := ⟨hl, hl1.continuousOn⟩
  obtain ⟨R, hR0, hR⟩ := subset_cbox (isCompact_Icc.image_of_continuousOn (isCurve_continuousOn hE hP))
  have hPR : FinCurve (W ψ D.toExtMetric g₀) (cbox 0 (R + ρ)) P 0 l := ⟨hP, (hlen.trans_lt ENNReal.ofReal_lt_top).ne, fun t ht i => (hR (mem_image_of_mem P ht) i).trans (by linarith)⟩
  obtain ⟨η, hη, hηc⟩ := exists_eta (ψ := ψ) hc1
  obtain ⟨i, hi⟩ := h.dir g₀ (R + ρ) η hη
  obtain ⟨D', hD', h'⟩ := shift h i
  obtain ⟨k1, k2⟩ := len_change h.pos hD g₀ (f i) hPR fun z hz => (abs_le.1 (hi z hz)).2
  rw [← hD'] at k1 k2
  filter_upwards [hA hd ψ 1 _ D' _ h' P 0 l ρ η hρ hη ⟨k1.1, k1.2, mapsTo_univ _ _⟩, unif_cbox hg (R + ρ) hη] with n hn hgn
  obtain ⟨P', a', b', hP', ha, hb, htr, hlen'⟩ := hn
  have hS : MapsTo P' (Icc a' b') (cbox 0 (R + ρ)) := fun t ht => by
    obtain ⟨z, hz, hz'⟩ := htr (mem_image_of_mem P' ht)
    intro i
    have h1 := hR hz i
    have h2 := abs_add_le (P' t i - z i) (z i - (0 : Space d) i)
    rw [sub_add_sub_cancel] at h2
    linarith [hz' i]
  have hfin : (pathMet ψ (φ n + f i)).len P' a' b' ≤ ENNReal.ofReal (Real.exp (ψ * η) * l + η) := by
    refine hlen'.trans ?_
    rw [ENNReal.ofReal_one, one_mul, ENNReal.ofReal_add (by positivity) hη.le, ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact add_le_add (k2.trans (mul_le_mul' le_rfl hlen)) le_rfl
  obtain ⟨m1, m2⟩ := (path_change h.pos (φ' := φ n) hgn hi).1 ⟨hP', (hfin.trans_lt ENNReal.ofReal_lt_top).ne, hS⟩
  refine ⟨_, ha, _, hb, lt_of_le_of_lt ((ExtMetric.le_len _ P' hP'.1).trans (m2.trans ((mul_le_mul' le_rfl hfin).trans ?_))) hc2⟩
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal hηc.le

/-- a small cube is in a ball -/
theorem exists_cbox_sub_ball (x : Space d) {ε : ℝ} (hε : 0 < ε) : ∃ ρ : ℝ, 0 < ρ ∧ cbox x ρ ⊆ Metric.ball x ε := by
  have hc' : Continuous fun y : Fin d → ℝ => (WithLp.toLp 2 y : Space d) := PiLp.continuous_toLp 2 _
  obtain ⟨ϱ, hϱ, h⟩ := Metric.continuousAt_iff.1 (hc'.continuousAt (x := WithLp.ofLp x)) ε hε
  exact ⟨ϱ / 2, by positivity, fun y hy => h ((dist_pi_lt_iff hϱ).2 fun i => (hy i).trans_lt (by linarith))⟩

/-- The two clauses of convergence from the lower bound and from recovery near every point. -/
theorem epi_of {F : ℕ → Space d × Space d → ℝ≥0∞} {G : Space d × Space d → ℝ≥0∞} (h1 : ∀ (z : ℕ → Space d × Space d) (p : Space d × Space d), Tendsto z atTop (𝓝 p) → G p ≤ liminf (fun n => F n (z n)) atTop)
    (h2 : ∀ (p : Space d × Space d) (c : ℝ≥0∞) (ε : ℝ), G p < c → 0 < ε → ∀ᶠ n in atTop, ∃ z, dist z p < ε ∧ F n z < c) : Assembly.EpiConverges F G := by
  refine ⟨h1, fun p => ?_⟩
  suffices H : ∃ z : ℕ → Space d × Space d, Tendsto z atTop (𝓝 p) ∧ limsup (fun n => F n (z n)) atTop ≤ G p by
    obtain ⟨z, hz, hz'⟩ := H
    exact ⟨z, hz, tendsto_of_le_liminf_of_limsup_le (h1 z p hz) hz'⟩
  rcases eq_or_ne (G p) ∞ with hp | hp
  · exact ⟨fun _ => p, tendsto_const_nhds, hp ▸ le_top⟩
  let e : ℕ → ℝ≥0∞ := fun n => ⨅ z, max (ENNReal.ofReal (dist z p)) (F n z - G p)
  have he : Tendsto e atTop (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
    obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ δ := by
      obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hδ
      exact ⟨r, by exact_mod_cast hr0, by rw [ENNReal.ofReal_coe_nnreal]; exact hr.le⟩
    filter_upwards [h2 p (G p + ENNReal.ofReal r) r (ENNReal.lt_add_right hp (ENNReal.ofReal_pos.2 hr0).ne') hr0] with n ⟨z, hz, hz'⟩
    exact (iInf_le _ z).trans (max_le ((ENNReal.ofReal_le_ofReal hz.le).trans hr) ((tsub_le_iff_left.2 hz'.le).trans hr))
  have hu : ∀ n : ℕ, 0 < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n => ENNReal.ofReal_pos.2 (by positivity)
  have he' : Tendsto (fun n => e n + ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using he.add (ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have hz : ∀ n, ∃ z, e n < ∞ → max (ENNReal.ofReal (dist z p)) (F n z - G p) < e n + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n => by
    by_cases hn : e n < ∞
    · obtain ⟨z, hz⟩ := iInf_lt_iff.1 (ENNReal.lt_add_right hn.ne (hu n).ne')
      exact ⟨z, fun _ => hz⟩
    · exact ⟨p, fun h => absurd h hn⟩
  choose z hz using hz
  have hfin : ∀ᶠ n in atTop, e n < ∞ := he.eventually (gt_mem_nhds ENNReal.zero_lt_top)
  refine ⟨z, tendsto_iff_dist_tendsto_zero.2 ?_, ?_⟩
  · have h3 : Tendsto (fun n => ENNReal.ofReal (dist (z n) p)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he' (Eventually.of_forall fun _ => zero_le) (hfin.mono fun n hn => (le_max_left _ _).trans (hz n hn).le)
    have h4 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3
    simpa [Function.comp_def, ENNReal.toReal_ofReal dist_nonneg] using h4
  · have h5 : Tendsto (fun n => G p + (e n + ENNReal.ofReal (1 / ((n : ℝ) + 1)))) atTop (𝓝 (G p)) := by simpa using he'.const_add (G p)
    rw [← h5.limsup_eq]
    exact limsup_le_limsup (hfin.mono fun n hn => tsub_le_iff_left.1 ((le_max_right _ _).trans (hz n hn).le))

end AlmostSureLFPP.Lcz
