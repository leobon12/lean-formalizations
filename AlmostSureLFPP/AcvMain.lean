import AlmostSureLFPP.AcvArm
import AlmostSureLFPP.JonMain

/-!
# Step B12L: local comparison of all curves and `S_∞` give the lsc convergence

`main_a : Skel.StB12L d`; J1 (`Jon.main_a`) is the only step which is used.
* `lower`: if `T_n(x_n,y_n) < M < M' < D(x,y)` for infinitely many `n`, then with `s` small, `N ≥ C/s` shells of `S_∞` around `0` and a cube `Q_R` which contains them, `transfer` gives points close to `x`, `y` with `D ≤ (1+s)((1+s)M+2s) ≤ M'`. This contradicts the lower semicontinuity of `D`.
* `recovery`: a nearly shortest `D`-curve from `x` to `y` lies in a cube, and `LCon` gives `T_n`-curves; diagonal sequence. If `D(x,y) = ∞`, constant sequences.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open NonposCharge.Proofs.Bind (cbox_trans cbox_le self_mem_cbox)
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Acv
variable {d : ℕ}

/-! ### Cubes and limits -/

theorem cbox_mem_nhds (x : Space d) {r : ℝ} (hr : 0 < r) : cbox x r ∈ 𝓝 x :=
  mem_of_superset ((HigherDimLFPP.DGZ.isOpen_obox x r).mem_nhds fun i => by simpa using hr) (HigherDimLFPP.DGZ.obox_subset_cbox _ _)

theorem mem_cbox_norm (x : Space d) : x ∈ cbox 0 ‖x‖ := fun i => by simpa using PiLp.norm_apply_le x i

theorem tendsto_of_cbox {x : Space d} {p : ℕ → Space d} {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (h : ∀ᶠ n in atTop, p n ∈ cbox x (r n)) : Tendsto p atTop (𝓝 x) := by
  have h1 : Tendsto (fun n => WithLp.ofLp (p n)) atTop (𝓝 (WithLp.ofLp x)) := tendsto_pi_nhds.2 fun i =>
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (h.mono fun n hn => hn i) hr)
  exact ((PiLp.continuous_toLp 2 _).tendsto _).comp h1

/-- a diagonal sequence -/
theorem exists_diag {A : ℕ → ℕ → Prop} (h : ∀ k, ∀ᶠ n in atTop, A k n) : ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ᶠ n in atTop, A (k n) n := by
  choose T hT using fun k => eventually_atTop.1 (h k)
  refine ⟨fun n => Nat.findGreatest (fun k => T k ≤ n) n, tendsto_atTop.2 fun K => ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (max K (T K))] with n hn
    exact Nat.le_findGreatest ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)
  · filter_upwards [eventually_ge_atTop (T 0)] with n hn
    exact hT _ n (Nat.findGreatest_spec (P := fun k => T k ≤ n) (Nat.zero_le n) hn)

theorem eucCont_pathMet (ψ : ℝ) (f : C(Space d, ℝ)) : EucCont (pathMet ψ f) := fun P a b h _ => ((NonposCharge.Proofs.pathMet_isCurve_iff ψ f P a b).1 h).2

/-- finitely many shells of `S_∞`, beyond any radius -/
theorem exists_shells {D : ExtMetric (Space d)} {C : ℝ} (h : ∃ᶠ j : ℕ in atTop, Contact D 0 (4 ^ j) C) (R₀ : ℝ) (N : ℕ) :
    ∃ S : Finset ℕ, S.card = N ∧ ∀ j ∈ S, Contact D 0 (4 ^ j) C ∧ R₀ + 1 ≤ 4 ^ j := by
  have h1 : ∀ᶠ j : ℕ in atTop, R₀ + 1 ≤ (4 : ℝ) ^ j := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).eventually (eventually_ge_atTop _)
  obtain ⟨S, hS, hc⟩ := (Nat.frequently_atTop_iff_infinite.1 (h.and_eventually h1)).exists_subset_card_eq N
  exact ⟨S, hc, fun j hj => hS hj⟩

/-- `(1+s)((1+s)M+2s) ≤ M'` for a small `s` -/
theorem exists_small {M M' : ℝ} (h : M < M') : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ (1 + s) * ((1 + s) * M + 2 * s) ≤ M' := by
  have h1 : Tendsto (fun s : ℝ => (1 + s) * ((1 + s) * M + 2 * s)) (𝓝[>] 0) (𝓝 ((1 + 0) * ((1 + 0) * M + 2 * 0))) :=
    (Continuous.tendsto (by fun_prop) (0 : ℝ)).mono_left nhdsWithin_le_nhds
  obtain ⟨s, h2, h3⟩ := ((h1.eventually (Iio_mem_nhds (by linarith : (1 + 0) * ((1 + 0) * M + 2 * 0) < M'))).and (Ioc_mem_nhdsGT one_pos)).exists
  exact ⟨s, h3.1, h3.2, h2.le⟩

/-! ### The two halves -/

/-- both comparisons along a sequence of functions `φ_n` -/
def Loc (ψ : ℝ) (D : LSCMetric (Space d)) (φ : ℕ → C(Space d, ℝ)) : Prop :=
  ∀ R M ρ : ℝ, 0 < ρ → ∀ᶠ n in atTop, LCon (pathMet ψ (φ n)) D.toExtMetric R M ρ ∧ LCon D.toExtMetric (pathMet ψ (φ n)) R M ρ

theorem lower (hJ : StJ1 d) {ψ : ℝ} {D : LSCMetric (Space d)} {φ : ℕ → C(Space d, ℝ)} (hc : EucCont D.toExtMetric) (hS : SInf D.toExtMetric) (H : Loc ψ D φ)
    {x y : Space d} {xs ys : ℕ → Space d} (hx : Tendsto xs atTop (𝓝 x)) (hy : Tendsto ys atTop (𝓝 y)) : D (x, y) ≤ liminf (fun n => lfppDist ψ (φ n) (xs n, ys n)) atTop := by
  by_contra! hcon
  obtain ⟨M, hM1, hM2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hcon
  obtain ⟨M', hM3, hM4⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hM2
  have hMM : (M : ℝ) < M' := by exact_mod_cast hM3
  -- a neighbourhood in which `D > M'`
  have hn : ∀ᶠ p in 𝓝 (x, y), (M' : ℝ≥0∞) < D p := D.2.2 (x, y) _ hM4
  obtain ⟨s, hs, hs1, hsM⟩ := exists_small hMM
  obtain ⟨δ, hδ, hδD⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ cbox x δ, ∀ v ∈ cbox y δ, (M' : ℝ≥0∞) < D (u, v) := by
    by_contra! hno
    choose u hu v hv huv using fun n : ℕ => hno (1 / ((n : ℝ) + 1)) (by positivity)
    have h1 := (tendsto_of_cbox tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hu)).prodMk_nhds (tendsto_of_cbox tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hv))
    obtain ⟨n, h2⟩ := (h1.eventually hn).exists
    exact absurd h2 (not_lt.2 (huv n))
  -- the constants
  obtain ⟨C, hC⟩ := hS
  set ρ : ℝ := min s (δ / 2) with hρdef
  have hρ : 0 < ρ := lt_min hs (by linarith)
  have hρs : ρ ≤ s := min_le_left _ _
  have hρδ : ρ ≤ δ / 2 := min_le_right _ _
  set R₀ : ℝ := ‖x‖ + ‖y‖ + 1 with hR₀
  obtain ⟨N, hN⟩ := exists_nat_gt (max C 0 / s)
  have hN0 : (0 : ℝ) < N := (div_nonneg (le_max_right _ _) hs.le).trans_lt hN
  obtain ⟨S, hcard, hSh⟩ := exists_shells hC R₀ N
  have hSne : S.Nonempty := Finset.card_pos.1 (by rw [hcard]; exact_mod_cast hN0)
  set R : ℝ := R₀ + 1 + ∑ j ∈ S, 2 * (4 : ℝ) ^ j with hR
  have hsum : 0 ≤ ∑ j ∈ S, 2 * (4 : ℝ) ^ j := Finset.sum_nonneg fun _ _ => by positivity
  have hR0 : 0 ≤ R₀ := by positivity
  have hfr : ∃ᶠ n in atTop, lfppDist ψ (φ n) (xs n, ys n) < M := frequently_lt_of_liminf_lt (by isBoundedDefault) hM1
  obtain ⟨n, hlt, hLC, hxn, hyn⟩ := (hfr.and_eventually ((H R M ρ hρ).and ((hx.eventually (cbox_mem_nhds x hρ)).and (hy.eventually (cbox_mem_nhds y hρ))))).exists
  obtain ⟨P, a, b, hP, ha, hb, hl⟩ := NonposCharge.Proofs.exists_isCurve_len_lt (pathMet_isLength ψ (φ n)) (x := xs n) (y := ys n) (X := M) ((pathMet_apply ψ _ _ _).trans_lt hlt)
  have hx0 : xs n ∈ cbox 0 R₀ := cbox_le (cbox_trans hxn (mem_cbox_norm x)) (by linarith [norm_nonneg y])
  have hy0 : ys n ∈ cbox 0 R₀ := cbox_le (cbox_trans hyn (mem_cbox_norm y)) (by linarith [norm_nonneg x])
  obtain ⟨u, hu, v, hv, huv⟩ := transfer hJ (eucCont_pathMet ψ (φ n)) hc hSne (le_max_right C 0) (fun j hj => (hSh j hj).1.mono (le_max_left _ _)) (R := R) (NNReal.coe_nonneg M) hρ (hρs.trans hs1)
    (by linarith) (fun j hj => (hSh j hj).2) (fun j hj => by linarith [Finset.single_le_sum (f := fun j => 2 * (4 : ℝ) ^ j) (fun _ _ => by positivity) hj]) hLC.1 hP
    (by rw [ENNReal.ofReal_coe_nnreal]; exact hl.le) (ha ▸ hx0) (hb ▸ hy0)
  rw [ha] at hu
  rw [hb] at hv
  refine absurd (hδD u (cbox_le (cbox_trans hu hxn) (by linarith)) v (cbox_le (cbox_trans hv hyn) (by linarith))) (not_lt.2 (huv.trans ?_))
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ hsM)
  have h1 : max C 0 / (S.card : ℝ) ≤ s := by
    rw [hcard, div_le_iff₀ hN0]
    have := (div_lt_iff₀ hs).1 hN
    linarith
  have h2 : (0 : ℝ) ≤ M := NNReal.coe_nonneg M
  gcongr

theorem recovery_step {ψ : ℝ} {D : LSCMetric (Space d)} {φ : ℕ → C(Space d, ℝ)} (hl : D.toExtMetric.IsLength) (hc : EucCont D.toExtMetric) (H : Loc ψ D φ)
    {x y : Space d} (hD : D (x, y) ≠ ∞) {e : ℝ} (he : 0 < e) : ∀ᶠ n in atTop, ∃ p ∈ cbox x e, ∃ q ∈ cbox y e, lfppDist ψ (φ n) (p, q) ≤ D (x, y) + ENNReal.ofReal e := by
  have he2 : 0 < e / 2 := by linarith
  obtain ⟨P, a, b, hP, ha, hb, hlen⟩ := NonposCharge.Proofs.exists_isCurve_len_lt hl (x := x) (y := y) (X := D (x, y) + ENNReal.ofReal (e / 2)) (ENNReal.lt_add_right hD (ENNReal.ofReal_pos.2 he2).ne')
  have hfin : D.toExtMetric.len P a b ≠ ∞ := hlen.ne_top
  obtain ⟨R, hR⟩ : ∃ R : ℝ, MapsTo P (Icc a b) (cbox 0 R) := by
    obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn (hc P a b hP hfin)).isBounded.exists_norm_le
    exact ⟨R, fun t ht => cbox_le (mem_cbox_norm _) (hR _ (mem_image_of_mem _ ht))⟩
  set M : ℝ := (D.toExtMetric.len P a b).toReal with hMdef
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hlM : D.toExtMetric.len P a b = ENNReal.ofReal M := (ENNReal.ofReal_toReal hfin).symm
  set ρ : ℝ := e / 2 / (M + 1) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρe : ρ ≤ e := (div_le_self he2.le (by linarith)).trans (by linarith)
  filter_upwards [H R M ρ hρ] with n hn
  obtain ⟨Q, s, t, hQ, h1, h2, h3⟩ := hn.2 P a b ⟨hP, hfin, hR⟩ hlM.le
  refine ⟨Q s, ha ▸ cbox_le h1 hρe, Q t, hb ▸ cbox_le h2 hρe, ?_⟩
  have h4 : lfppDist ψ (φ n) (Q s, Q t) ≤ (pathMet ψ (φ n)).len Q s t := (pathMet_apply ψ (φ n) (Q s) (Q t)).symm.trans_le (ExtMetric.le_len _ Q hQ.curve.1)
  calc _ ≤ ENNReal.ofReal (1 + ρ) * ENNReal.ofReal M + ENNReal.ofReal ρ := by rw [← hlM]; exact h4.trans h3
    _ = ENNReal.ofReal M + ENNReal.ofReal (e / 2) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) hρ.le, ← ENNReal.ofReal_add hM he2.le]
      congr 1
      rw [hρdef]; field_simp; ring
    _ ≤ (D (x, y) + ENNReal.ofReal (e / 2)) + ENNReal.ofReal (e / 2) := by rw [← hlM]; gcongr
    _ = _ := by rw [add_assoc, ← ENNReal.ofReal_add he2.le he2.le, add_halves]

theorem recovery (hJ : StJ1 d) {ψ : ℝ} {D : LSCMetric (Space d)} {φ : ℕ → C(Space d, ℝ)} (hl : D.toExtMetric.IsLength) (hc : EucCont D.toExtMetric) (hS : SInf D.toExtMetric) (H : Loc ψ D φ)
    (x y : Space d) : ∃ xs ys : ℕ → Space d, Tendsto xs atTop (𝓝 x) ∧ Tendsto ys atTop (𝓝 y) ∧ Tendsto (fun n => lfppDist ψ (φ n) (xs n, ys n)) atTop (𝓝 (D (x, y))) := by
  by_cases hD : D (x, y) = ∞
  · refine ⟨fun _ => x, fun _ => y, tendsto_const_nhds, tendsto_const_nhds, ?_⟩
    exact tendsto_of_le_liminf_of_limsup_le (lower hJ hc hS H tendsto_const_nhds tendsto_const_nhds) (by rw [hD]; exact le_top)
  · let e : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
    obtain ⟨k, hk, h⟩ := exists_diag fun k => recovery_step hl hc H hD (e := e k) (by positivity)
    have h' : ∀ n, ∃ p q : Space d, (∃ p ∈ cbox x (e (k n)), ∃ q ∈ cbox y (e (k n)), lfppDist ψ (φ n) (p, q) ≤ D (x, y) + ENNReal.ofReal (e (k n))) →
        p ∈ cbox x (e (k n)) ∧ q ∈ cbox y (e (k n)) ∧ lfppDist ψ (φ n) (p, q) ≤ D (x, y) + ENNReal.ofReal (e (k n)) := fun n => by
      by_cases hn : ∃ p ∈ cbox x (e (k n)), ∃ q ∈ cbox y (e (k n)), lfppDist ψ (φ n) (p, q) ≤ D (x, y) + ENNReal.ofReal (e (k n))
      · obtain ⟨p, hp, q, hq, hpq⟩ := hn
        exact ⟨p, q, fun _ => ⟨hp, hq, hpq⟩⟩
      · exact ⟨x, y, fun h => absurd h hn⟩
    choose xs ys hxy using h'
    have he : Tendsto (fun n => e (k n)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hk
    have hx : Tendsto xs atTop (𝓝 x) := tendsto_of_cbox he (h.mono fun n hn => (hxy n hn).1)
    have hy : Tendsto ys atTop (𝓝 y) := tendsto_of_cbox he (h.mono fun n hn => (hxy n hn).2.1)
    refine ⟨xs, ys, hx, hy, tendsto_of_le_liminf_of_limsup_le (lower hJ hc hS H hx hy) ?_⟩
    have h1 : Tendsto (fun n => D (x, y) + ENNReal.ofReal (e (k n))) atTop (𝓝 (D (x, y) + ENNReal.ofReal 0)) := tendsto_const_nhds.add (ENNReal.tendsto_ofReal he)
    rw [ENNReal.ofReal_zero, add_zero] at h1
    exact (limsup_le_limsup (h.mono fun n hn => (hxy n hn).2.2)).trans h1.limsup_eq.le

/-- **B12L** -/
theorem main_a : Skel.StB12L d := by
  have hJ : StJ1 d := Jon.main_a
  intro _ ψ D φ hl hc hS H
  have H' : ∀ ε : ℕ → Scale, Tendsto (fun i => (ε i).1) atTop (𝓝 0) → Loc ψ D fun n => φ (ε n) := fun ε hε R M ρ hρ => (ST.tendsto_smallScales.2 hε).eventually (H R M ρ hρ)
  exact ⟨fun ε hε x y xs ys hx hy => lower hJ hc hS (H' ε hε) hx hy, fun ε hε x y => recovery hJ hl hc hS (H' ε hε) x y⟩

end AlmostSureLFPP.Acv
