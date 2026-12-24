import AlmostSureLFPP.JonMain
import AlmostSureLFPP.OrtCurve
import AlmostSureLFPP.SkelB3
import AlmostSureLFPP.StatementCheckMetric

/-!
# Step B6n, deterministic part: partners for all curves in all cubes, both ways, make the limit comparable with `D`

One realization. `T_n` is the path metric of `χ_n`, `T_n → E` in the lsc topology, `D` a separating lsc length metric whose finite curves are Euclidean continuous, with contact with one constant in infinitely many shells `A_{4^j}(0)`.
If for all `R, M` all curves in `Q_R` of length `≤ M` have partners with the factor `C₀`, errors `δ_n → 0`, for `n` large, from `D` to `T_n` and from `T_n` to `D`, then `C₀⁻¹ D ≤ E ≤ C₀ D` (`upper`, `lower`).

`lower`: near-minimal `T_n`-curves between points of a recovery sequence. If infinitely many stay in one cube, take partners. If not, cut at the first exit of `Q_R` and at the last return; the `D`-partners of the two pieces cross `N` shells of `S_∞` inside `Q_R`, so by J1 they are joined at the cost
`(C/N)·(sum of the lengths)`; `N → ∞`. No limits of curves are needed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs AlmostSureLFPP.Skel LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal

namespace AlmostSureLFPP.Lim
variable {d : ℕ}

theorem eucCont_pathMet (ψ : ℝ) (φ : C(Space d, ℝ)) : EucCont (pathMet ψ φ) :=
  fun _ _ _ hP _ => (pathMet_isLocallyRegular ψ φ).continuous_val.comp_continuousOn hP.2

theorem intDist_univ {D : ExtMetric (Space d)} (hD : D.IsLength) (x y : Space d) : intDist D univ x y = D (x, y) := D.internal_univ hD x y

/-- a curve whose length is almost the distance -/
theorem exists_curve_lt {D : ExtMetric (Space d)} (hD : D.IsLength) {x y : Space d} {c : ℝ≥0∞} (h : D (x, y) < c) :
    ∃ (Q : ℝ → Space d) (s t : ℝ), D.IsCurve Q s t ∧ Q s = x ∧ Q t = y ∧ D.len Q s t < c := by
  obtain ⟨Q, s, t, h1, h2, h3, -, h4⟩ := Jon.exists_curve ((intDist_univ hD x y).trans_lt h)
  exact ⟨Q, s, t, h1, h2, h3, h4⟩

theorem sup_zero_le (x : Space d) : Ort.sup 0 x ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  simpa using PiLp.norm_apply_le x i

theorem dist_lt_of_cbox (x : Space d) {ε : ℝ} (hε : 0 < ε) : ∃ ρ : ℝ, 0 < ρ ∧ cbox x ρ ⊆ Metric.ball x ε := by
  have hc : Continuous fun y : Fin d → ℝ => (WithLp.toLp 2 y : Space d) := PiLp.continuous_toLp 2 _
  obtain ⟨ρ, hρ, h⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := WithLp.ofLp x)) ε hε
  refine ⟨ρ / 2, by positivity, fun y hy => h (x := WithLp.ofLp y) ?_⟩
  exact (dist_pi_lt_iff hρ).2 fun i => (hy i).trans_lt (by linarith)

theorem cbox_mem_nhds (x : Space d) {ρ : ℝ} (hρ : 0 < ρ) : cbox x ρ ∈ 𝓝 x := by
  refine Metric.mem_nhds_iff.2 ⟨ρ, hρ, fun y hy i => ?_⟩
  have h1 := PiLp.norm_apply_le (y - x) i
  have h2 : ‖y - x‖ < ρ := by rwa [← dist_eq_norm]
  exact h1.trans h2.le

/-- a compact curve lies in a cube -/
theorem exists_cube {D : ExtMetric (Space d)} (hc : EucCont D) {Q : ℝ → Space d} {s t : ℝ} (h : D.IsCurve Q s t) (hf : D.len Q s t ≠ ∞) : ∃ R : ℕ, 1 ≤ R ∧ MapsTo Q (Icc s t) (cbox 0 R) := by
  obtain ⟨r, hr⟩ := (isCompact_Icc.image_of_continuousOn (hc Q s t h hf)).isBounded.exists_norm_le
  obtain ⟨R, hR⟩ := exists_nat_ge (max r 1)
  have h1 : (1 : ℝ) ≤ R := (le_max_right _ _).trans hR
  refine ⟨R, by exact_mod_cast h1, fun u hu => (Ort.mem_cbox_iff (by linarith)).2 ?_⟩
  exact (sup_zero_le _).trans ((hr _ (mem_image_of_mem Q hu)).trans ((le_max_left _ _).trans hR))

/-- values at points close to `(x,y)` bound the value of an lsc function -/
theorem le_of_near {D : Space d × Space d → ℝ≥0∞} (hD : LowerSemicontinuous D) {x y : Space d} {B : ℝ≥0∞} (h : ∀ ρ : ℝ, 0 < ρ → ∃ u ∈ cbox x ρ, ∃ w ∈ cbox y ρ, D (u, w) ≤ B) : D (x, y) ≤ B := by
  by_contra hlt
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hD (x, y) B (not_le.1 hlt))
  obtain ⟨ρ₁, h1, h1'⟩ := dist_lt_of_cbox x hε
  obtain ⟨ρ₂, h2, h2'⟩ := dist_lt_of_cbox y hε
  obtain ⟨u, hu, w, hw, hB⟩ := h (min ρ₁ ρ₂) (lt_min h1 h2)
  refine absurd hB (not_le.2 (hb (u, w) ?_))
  rw [Metric.mem_ball, Prod.dist_eq]
  exact max_lt (h1' fun i => (hu i).trans (min_le_left _ _)) (h2' fun i => (hw i).trans (min_le_right _ _))

/-- the same for the limit of a sequence -/
theorem le_of_near_seq {F : ℕ → LSC d} {E : LSC d} (hE : Tendsto F atTop (𝓝 E)) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) {x y : Space d} {B : ℝ≥0∞}
    (h : ∀ᶠ n in atTop, ∃ u ∈ cbox x (δ n), ∃ w ∈ cbox y (δ n), F n (u, w) ≤ B) : E (x, y) ≤ B := by
  classical
  let p : ℕ → Space d × Space d := fun n => if h : ∃ u ∈ cbox x (δ n), ∃ w ∈ cbox y (δ n), F n (u, w) ≤ B then (h.choose, h.choose_spec.2.choose) else (x, y)
  have hp : ∀ n, (∃ u ∈ cbox x (δ n), ∃ w ∈ cbox y (δ n), F n (u, w) ≤ B) → (p n).1 ∈ cbox x (δ n) ∧ (p n).2 ∈ cbox y (δ n) ∧ F n (p n) ≤ B := fun n hn => by
    simp only [p, dite_eq_left hn]
    exact ⟨hn.choose_spec.1, hn.choose_spec.2.choose_spec.1, hn.choose_spec.2.choose_spec.2⟩
  have h1 : Tendsto p atTop (𝓝 (x, y)) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨ρ₁, g1, g1'⟩ := dist_lt_of_cbox x hε
    obtain ⟨ρ₂, g2, g2'⟩ := dist_lt_of_cbox y hε
    filter_upwards [h, hδ.eventually (gt_mem_nhds (lt_min g1 g2))] with n hn hn'
    obtain ⟨k1, k2, -⟩ := hp n hn
    rw [Prod.dist_eq]
    exact max_lt (g1' fun i => (k1 i).trans (hn'.le.trans (min_le_left _ _))) (g2' fun i => (k2 i).trans (hn'.le.trans (min_le_right _ _)))
  refine (((lsc_tendsto_iff _ _).1 hE).1 p (x, y) h1).trans ?_
  exact liminf_le_of_frequently_le' (h.mono fun n hn => (hp n hn).2.2).frequently

/-- **`E ≤ C₀ D`** -/
theorem upper {ψ C₀ : ℝ} (hC₀ : 1 ≤ C₀) {D : LSCMetric (Space d)} (hl : D.toExtMetric.IsLength) (hc : EucCont D.toExtMetric) {χ : ℕ → C(Space d, ℝ)} {E : LSC d} (hE : Tendsto (fun n => pLSC ψ (χ n)) atTop (𝓝 E))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (H : ∀ R M : ℕ, 1 ≤ R → 1 ≤ M → ∀ᶠ n in atTop, AllPart D.toExtMetric (pathMet ψ (χ n)) R M C₀ (δ n)) (x y : Space d) :
    E (x, y) ≤ ENNReal.ofReal C₀ * D (x, y) := by
  have h0 : ENNReal.ofReal C₀ ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  rw [mul_comm, ← ENNReal.div_le_iff h0 ENNReal.ofReal_ne_top]
  refine le_of_forall_gt_imp_ge_of_dense fun c hlt => ?_
  rw [ENNReal.div_le_iff h0 ENNReal.ofReal_ne_top, mul_comm]
  obtain ⟨Q, s, t, h1, rfl, rfl, h4⟩ := exists_curve_lt hl (show D.toExtMetric (x, y) < c from hlt)
  have hf : D.toExtMetric.len Q s t ≠ ∞ := h4.ne_top
  obtain ⟨R, hR, h5⟩ := exists_cube hc h1 hf
  obtain ⟨M, hM⟩ := exists_nat_ge (max (D.toExtMetric.len Q s t).toReal 1)
  have hM1 : (1 : ℝ) ≤ M := (le_max_right _ _).trans hM
  have h6 : D.toExtMetric.len Q s t ≤ ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal hf]; exact ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans hM)
  refine le_of_near_seq hE hδ ?_
  filter_upwards [H R M hR (by exact_mod_cast hM1)] with n hn
  obtain ⟨P', a', b', g1, g2, g3, -, g5⟩ := hn Q s t ⟨h1, hf, h5⟩ h6
  exact ⟨_, g2, _, g3, ((pathMet ψ (χ n)).le_len P' g1.1).trans (g5.trans (by gcongr))⟩

/-! ### Curves which leave a cube -/

/-- first exit: the first time at which `g` reaches the level `R` -/
theorem first_exit {g : ℝ → ℝ} {a t R : ℝ} (hg : ContinuousOn g (Icc a t)) (hat : a ≤ t) (ha : g a ≤ R) (ht : R ≤ g t) : ∃ u ∈ Icc a t, g u = R ∧ ∀ s ∈ Icc a u, g s ≤ R := by
  have hK : IsCompact (Icc a t ∩ g ⁻¹' Ici R) := isCompact_Icc.of_isClosed_subset (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨u, ⟨hu, hgu⟩, hmin⟩ := hK.exists_isLeast ⟨t, ⟨hat, le_rfl⟩, ht⟩
  have h1 : g u = R := by
    obtain ⟨r, hr, hrt⟩ := intermediate_value_Icc hu.1 (hg.mono (Icc_subset_Icc le_rfl hu.2)) ⟨ha, hgu⟩
    have h2 : u ≤ r := hmin ⟨⟨hr.1, hr.2.trans hu.2⟩, hrt.ge⟩
    rw [le_antisymm h2 hr.2]; exact hrt
  refine ⟨u, hu, h1, fun s hs => ?_⟩
  rcases hs.2.eq_or_lt with h2 | h2
  · rw [h2, h1]
  · exact (not_le.1 fun h3 => h2.not_ge (hmin ⟨⟨hs.1, hs.2.trans hu.2⟩, h3⟩)).le

/-- last return -/
theorem last_return {g : ℝ → ℝ} {t b R : ℝ} (hg : ContinuousOn g (Icc t b)) (htb : t ≤ b) (hb : g b ≤ R) (ht : R ≤ g t) : ∃ u ∈ Icc t b, g u = R ∧ ∀ s ∈ Icc u b, g s ≤ R := by
  have hm : MapsTo (fun s : ℝ => t + b - s) (Icc t b) (Icc t b) := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨u, hu, h1, h2⟩ := first_exit (g := fun s => g (t + b - s)) (hg.comp (by fun_prop) hm) htb (by simpa using hb) (by simpa using ht)
  refine ⟨t + b - u, hm hu, h1, fun s hs => ?_⟩
  simpa using h2 (t + b - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩

theorem intSetDist_ge (D : ExtMetric (Space d)) (U A B : Set (Space d)) {S x : ℝ≥0∞} (h : ∀ u ∈ A, ∀ w ∈ B, x ≤ S + D (u, w)) : x ≤ S + intSetDist D U A B := by
  rw [← tsub_le_iff_left]
  exact le_iInf₂ fun u hu => le_iInf₂ fun w hw => (tsub_le_iff_left.2 (h u hu w hw)).trans (show D (u, w) ≤ intDist D U u w from edist_le_internalEDist (D.pt '' U) (D.pt u) (D.pt w))

/-- **Joining through `N` shells `A_{4^j}(0)`**: `Q₁` runs from inside all shells to the outside, `Q₂` from the outside to the inside. -/
theorem joined {D : ExtMetric (Space d)} (hc : EucCont D) {Q₁ Q₂ : ℝ → Space d} {a₁ b₁ a₂ b₂ : ℝ} (h₁ : D.IsCurve Q₁ a₁ b₁) (hf₁ : D.len Q₁ a₁ b₁ ≠ ∞) (h₂ : D.IsCurve Q₂ a₂ b₂) (hf₂ : D.len Q₂ a₂ b₂ ≠ ∞)
    {N : ℕ} (hN : 0 < N) {C : ℝ} (hC : 0 ≤ C) {e : Fin N → ℕ} (he : StrictMono e) (hcon : ∀ i, Contact D 0 (4 ^ e i) C) (g₁ : ∀ i, Ort.sup 0 (Q₁ a₁) ≤ 4 ^ e i) (g₁' : ∀ i, 2 * 4 ^ e i ≤ Ort.sup 0 (Q₁ b₁))
    (g₂ : ∀ i, Ort.sup 0 (Q₂ b₂) ≤ 4 ^ e i) (g₂' : ∀ i, 2 * 4 ^ e i ≤ Ort.sup 0 (Q₂ a₂)) :
    D (Q₁ a₁, Q₂ b₂) ≤ ENNReal.ofReal (1 + C / N) * (D.len Q₁ a₁ b₁ + D.len Q₂ a₂ b₂) := by
  set R : ℝ → Space d := fun s => Q₂ (a₂ + b₂ - s) with hR
  have hRc : D.IsCurve R a₂ b₂ := Bind.isCurve_reverse h₂
  have hRl : D.len R a₂ b₂ = D.len Q₂ a₂ b₂ := D.len_reverse Q₂ h₂.1
  have hr : ∀ i, (0 : ℝ) < 4 ^ e i := fun i => by positivity
  have hd' : ∀ i k, i < k → Disjoint (buf (0 : Space d) (4 ^ e i)) (buf (0 : Space d) (4 ^ e k)) := fun i k hik => disjoint_buf 0 (by
    have h3 : (4 : ℝ) ^ (e i + 1) ≤ 4 ^ e k := pow_le_pow_right₀ (by norm_num) (he hik)
    rw [pow_succ] at h3
    linarith [hr i])
  have hd : Pairwise fun i k => Disjoint (buf (0 : Space d) (4 ^ e i)) (buf (0 : Space d) (4 ^ e k)) := fun i k hik => (lt_or_gt_of_ne hik).elim (hd' i k) fun h => (hd' k i h).symm
  obtain ⟨i, hi⟩ := Jon.main_a D D N (fun _ => 0) (fun i => 4 ^ e i) (fun _ => 1) C 1 0 hN hC hr (fun _ => le_rfl) hd (fun i => (hcon i).mixed le_rfl) R a₂ b₂ Q₁ a₁ b₁
    (fun i => by
      obtain ⟨s, t, k1, k2, k3, k4⟩ := Ort.exists_arm hc (z := 0) (hr i) hRc (hRl ▸ hf₂) (by simpa [hR] using g₂ i) (by simpa [hR] using g₂' i)
      exact ⟨s, t, k1, k2.le, k3, Or.inl k4⟩)
    (fun i => by
      obtain ⟨s, t, k1, k2, k3, k4⟩ := Ort.exists_arm hc (z := 0) (hr i) h₁ hf₁ (g₁ i) (g₁' i)
      exact ⟨s, t, k1, k2.le, k3, Or.inl k4⟩)
  rw [Jon.nb_zero, ENNReal.ofReal_one, one_mul, hRl] at hi
  have h3 : D (Q₁ a₁, Q₂ b₂) ≤ (D.len Q₁ a₁ b₁ + D.len Q₂ a₂ b₂) + intSetDist D (buf 0 (4 ^ e i)) (tr Q₁ a₁ b₁) (tr R a₂ b₂) := by
    refine intSetDist_ge _ _ _ _ ?_
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    have k1 : D (Q₁ a₁, Q₁ s) ≤ D.len Q₁ a₁ b₁ := (D.le_len Q₁ hs.1).trans (Bind.len_mono D Q₁ le_rfl hs.2)
    have k2 : D (R t, Q₂ b₂) ≤ D.len Q₂ a₂ b₂ := (D.le_len Q₂ (show a₂ + b₂ - t ≤ b₂ by linarith [ht.1])).trans (Bind.len_mono D Q₂ (by linarith [ht.2]) le_rfl)
    calc D (Q₁ a₁, Q₂ b₂) ≤ D (Q₁ a₁, Q₁ s) + (D (Q₁ s, R t) + D (R t, Q₂ b₂)) := (D.triangle _ (Q₁ s) _).trans (add_le_add_right (D.triangle _ (R t) _) _)
      _ ≤ D.len Q₁ a₁ b₁ + (D (Q₁ s, R t) + D.len Q₂ a₂ b₂) := by gcongr
      _ = _ := by ring
  refine h3.trans ((add_le_add_right hi _).trans (le_of_eq ?_))
  rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul]

/-- infinitely many levels: `N` of them above any given one -/
theorem exists_levels {p : ℕ → Prop} (h : ∃ᶠ j in atTop, p j) (N j₀ : ℕ) : ∃ e : Fin N → ℕ, StrictMono e ∧ ∀ i, j₀ ≤ e i ∧ p (e i) := by
  have h1 : ∃ᶠ j in atTop, j₀ ≤ j ∧ p j := (h.and_eventually (eventually_ge_atTop j₀)).mono fun j hj => ⟨hj.2, hj.1⟩
  obtain ⟨φ, hφ, h2⟩ := extraction_of_frequently_atTop h1
  exact ⟨fun i => φ i, fun i k hik => hφ hik, fun i => h2 i⟩

/-- one step of `lower`: for every `N` and every accuracy `ρ` -/
theorem lower_step {ψ C₀ : ℝ} {D : LSCMetric (Space d)} (hc : EucCont D.toExtMetric) {C : ℝ} (hC : 0 ≤ C) (hS : ∃ᶠ j : ℕ in atTop, Contact D.toExtMetric 0 (4 ^ j) C)
    {χ : ℕ → C(Space d, ℝ)} {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (H : ∀ R M : ℕ, 1 ≤ R → 1 ≤ M → ∀ᶠ n in atTop, AllPart (pathMet ψ (χ n)) D.toExtMetric R M C₀ (δ n))
    {x y : Space d} {p : ℕ → Space d × Space d} (hp : Tendsto p atTop (𝓝 (x, y))) {B : ℝ≥0∞} (hB : B ≠ ∞) (hpB : ∀ᶠ n in atTop, pathMet ψ (χ n) (p n) < B) {N : ℕ} (hN : 0 < N) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ u ∈ cbox x ρ, ∃ w ∈ cbox y ρ, D (u, w) ≤ ENNReal.ofReal (1 + C / N) * (ENNReal.ofReal C₀ * B) := by
  -- the shells
  obtain ⟨j₀, hj₀⟩ := pow_unbounded_of_one_lt (max (Ort.sup 0 x) (Ort.sup 0 y) + 1) (show (1 : ℝ) < 4 by norm_num)
  obtain ⟨e, he, he'⟩ := exists_levels hS N j₀
  have hge : ∀ i, max (Ort.sup 0 x) (Ort.sup 0 y) + 1 ≤ (4 : ℝ) ^ e i := fun i => hj₀.le.trans (pow_le_pow_right₀ (by norm_num) (he' i).1)
  obtain ⟨R, hR⟩ := exists_nat_ge (∑ i, 2 * (4 : ℝ) ^ e i + (max (Ort.sup 0 x) (Ort.sup 0 y) + 1) + 1)
  have hsx : 0 ≤ Ort.sup 0 x := norm_nonneg _
  have hs0 : 0 ≤ max (Ort.sup 0 x) (Ort.sup 0 y) := hsx.trans (le_max_left _ _)
  have hsum : ∀ i, 2 * (4 : ℝ) ^ e i ≤ ∑ i, 2 * (4 : ℝ) ^ e i := fun i => Finset.single_le_sum (f := fun i => 2 * (4 : ℝ) ^ e i) (fun _ _ => by positivity) (Finset.mem_univ i)
  have hsum0 : 0 ≤ ∑ i, 2 * (4 : ℝ) ^ e i := Finset.sum_nonneg fun _ _ => by positivity
  have hRe : ∀ i, 2 * (4 : ℝ) ^ e i + 1 ≤ R := fun i => by linarith [hsum i]
  have hRx : max (Ort.sup 0 x) (Ort.sup 0 y) + 1 ≤ R := by linarith
  have hR1 : (1 : ℝ) ≤ R := by linarith
  obtain ⟨M, hM⟩ := exists_nat_ge (max B.toReal 1)
  have hM1 : (1 : ℝ) ≤ M := (le_max_right _ _).trans hM
  have hBM : B ≤ ENNReal.ofReal M := by rw [← ENNReal.ofReal_toReal hB]; exact ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans hM)
  have hx : ∀ᶠ n in atTop, (p n).1 ∈ cbox x (ρ / 2) := hp.fst_nhds.eventually (cbox_mem_nhds x (by positivity))
  have hy : ∀ᶠ n in atTop, (p n).2 ∈ cbox y (ρ / 2) := hp.snd_nhds.eventually (cbox_mem_nhds y (by positivity))
  obtain ⟨n, hnp, hnx, hny, hnδ, hnA⟩ := (hpB.and (hx.and (hy.and ((hδ.eventually (gt_mem_nhds (half_pos hρ))).and (H R M (by exact_mod_cast hR1) (by exact_mod_cast hM1)))))).exists
  set T := pathMet ψ (χ n) with hT
  obtain ⟨P, a, b, hPc, hPa, hPb, hPl⟩ := exists_curve_lt (pathMet_isLength ψ (χ n)) (x := (p n).1) (y := (p n).2) hnp
  have hPf : T.len P a b ≠ ∞ := hPl.ne_top
  have hbound : 1 ≤ ENNReal.ofReal (1 + C / N) := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [show 0 ≤ C / N by positivity])
  have near : ∀ {u v w : Space d}, u ∈ cbox v (δ n) → v ∈ cbox w (ρ / 2) → u ∈ cbox w ρ := fun h1 h2 => Bind.cbox_le (Bind.cbox_trans h1 h2) (by linarith)
  -- change of the maximum norm
  have hsup : ∀ {u v : Space d} {r : ℝ}, 0 ≤ r → u ∈ cbox v r → Ort.sup 0 u ≤ Ort.sup 0 v + r ∧ Ort.sup 0 v ≤ Ort.sup 0 u + r := fun {u v r} h0 h => by
    have h1 := (Ort.mem_cbox_iff h0).1 h
    have h2 := Ort.sup_triangle u v 0
    have h3 := Ort.sup_triangle v u 0
    rw [Ort.sup_comm u v] at h3
    exact ⟨by linarith, by linarith⟩
  by_cases hin : MapsTo P (Icc a b) (cbox 0 R)
  · -- the curve stays in the cube
    obtain ⟨Q, s, t, k1, k2, k3, -, k5⟩ := hnA P a b ⟨hPc, hPf, hin⟩ (hPl.le.trans hBM)
    refine ⟨_, near k2 (hPa ▸ hnx), _, near k3 (hPb ▸ hny), ?_⟩
    calc D (Q s, Q t) ≤ D.toExtMetric.len Q s t := D.toExtMetric.le_len Q k1.1
      _ ≤ ENNReal.ofReal C₀ * T.len P a b := k5
      _ ≤ 1 * (ENNReal.ofReal C₀ * B) := by rw [one_mul]; gcongr
      _ ≤ _ := by gcongr
  · -- it leaves the cube: cut at the first exit and at the last return
    simp only [MapsTo, not_forall] at hin
    obtain ⟨t, ht, hout⟩ := hin
    have hout' : (R : ℝ) ≤ Ort.sup 0 (P t) := (not_le.1 fun h => hout ((Ort.mem_cbox_iff (by linarith)).2 h)).le
    have hg := Ort.continuousOn_sup (eucCont_pathMet ψ (χ n) P a b hPc hPf) 0
    have hga : Ort.sup 0 (P a) ≤ R := by have := (hsup (by positivity) (hPa ▸ hnx)).1; linarith [le_max_left (Ort.sup 0 x) (Ort.sup 0 y)]
    have hgb : Ort.sup 0 (P b) ≤ R := by have := (hsup (by positivity) (hPb ▸ hny)).1; linarith [le_max_right (Ort.sup 0 x) (Ort.sup 0 y)]
    obtain ⟨t₁, ht₁, h1, h1'⟩ := first_exit (hg.mono (Icc_subset_Icc le_rfl ht.2)) ht.1 hga hout'
    obtain ⟨t₂, ht₂, h2, h2'⟩ := last_return (hg.mono (Icc_subset_Icc ht.1 le_rfl)) ht.2 hgb hout'
    have hsum : T.len P a t₁ + T.len P t₂ b ≤ B := by
      calc T.len P a t₁ + T.len P t₂ b ≤ T.len P a t + T.len P t b := add_le_add (Bind.len_mono T P le_rfl ht₁.2) (Bind.len_mono T P ht₂.1 le_rfl)
        _ = T.len P a b := T.len_add P ht.1 ht.2
        _ ≤ B := hPl.le
    have hl₁ : T.len P a t₁ ≤ B := le_self_add.trans hsum
    have hl₂ : T.len P t₂ b ≤ B := le_add_self.trans hsum
    obtain ⟨Q₁, a₁, b₁, k1, k2, k3, -, k5⟩ := hnA P a t₁ ⟨Bind.isCurve_sub hPc le_rfl ht₁.1 (ht₁.2.trans ht.2), ne_top_of_le_ne_top hB hl₁, fun s hs => (Ort.mem_cbox_iff (by linarith)).2 (h1' s hs)⟩ (hl₁.trans hBM)
    obtain ⟨Q₂, a₂, b₂, l1, l2, l3, -, l5⟩ := hnA P t₂ b ⟨Bind.isCurve_sub hPc (ht.1.trans ht₂.1) ht₂.2 le_rfl, ne_top_of_le_ne_top hB hl₂, fun s hs => (Ort.mem_cbox_iff (by linarith)).2 (h2' s hs)⟩ (hl₂.trans hBM)
    have hx' := near k2 (hPa ▸ hnx)
    have hy' := near l3 (hPb ▸ hny)
    have fin : ∀ {A : ℝ≥0∞}, A ≤ B → ENNReal.ofReal C₀ * A ≠ ∞ := fun h => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top hB h)
    refine ⟨_, hx', _, hy', ?_⟩
    have k3' : P t₁ ∈ cbox (Q₁ b₁) 1 := Bind.cbox_le (Bind.cbox_symm k3) (by linarith)
    have l2' : P t₂ ∈ cbox (Q₂ a₂) 1 := Bind.cbox_le (Bind.cbox_symm l2) (by linarith)
    have m1 := (hsup zero_le_one k3').1
    have m2 := (hsup zero_le_one l2').1
    have m3 := (hsup hρ.le hx').1
    have m4 := (hsup hρ.le hy').1
    refine (joined hc k1 (ne_top_of_le_ne_top (fin hl₁) k5) l1 (ne_top_of_le_ne_top (fin hl₂) l5) hN hC he (fun i => (he' i).2) (fun i => ?_) (fun i => ?_) (fun i => ?_) fun i => ?_).trans ?_
    · linarith [hge i, le_max_left (Ort.sup 0 x) (Ort.sup 0 y)]
    · linarith [hRe i]
    · linarith [hge i, le_max_right (Ort.sup 0 x) (Ort.sup 0 y)]
    · linarith [hRe i]
    · gcongr
      exact (add_le_add k5 l5).trans (by rw [← mul_add]; gcongr)

/-- **`D ≤ C₀ E`** -/
theorem lower {ψ C₀ : ℝ} (hC₀ : 1 ≤ C₀) {D : LSCMetric (Space d)} (hc : EucCont D.toExtMetric) (hS : SInf D.toExtMetric)
    {χ : ℕ → C(Space d, ℝ)} {E : LSC d} (hE : Tendsto (fun n => pLSC ψ (χ n)) atTop (𝓝 E))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (H : ∀ R M : ℕ, 1 ≤ R → 1 ≤ M → ∀ᶠ n in atTop, AllPart (pathMet ψ (χ n)) D.toExtMetric R M C₀ (δ n)) (x y : Space d) :
    D (x, y) ≤ ENNReal.ofReal C₀ * E (x, y) := by
  obtain ⟨C, hS⟩ := hS
  have hS' : ∃ᶠ j : ℕ in atTop, Contact D.toExtMetric 0 (4 ^ j) (max C 0) := hS.mono fun j hj => hj.mono (le_max_left _ _)
  have hC : 0 ≤ max C 0 := le_max_right _ _
  have h0 : ENNReal.ofReal C₀ ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  rw [mul_comm, ← ENNReal.div_le_iff h0 ENNReal.ofReal_ne_top]
  refine le_of_forall_gt_imp_ge_of_dense fun B hB => ?_
  rw [ENNReal.div_le_iff h0 ENNReal.ofReal_ne_top, mul_comm]
  rcases eq_or_ne B ∞ with rfl | hBt
  · rw [ENNReal.mul_top h0]; exact le_top
  obtain ⟨p, hp, hpl⟩ := ((lsc_tendsto_iff _ _).1 hE).2 (x, y)
  have hpB : ∀ᶠ n in atTop, pathMet ψ (χ n) (p n) < B := hpl.eventually (gt_mem_nhds hB)
  have key : ∀ N : ℕ, 0 < N → D (x, y) ≤ ENNReal.ofReal (1 + max C 0 / N) * (ENNReal.ofReal C₀ * B) := fun N hN => le_of_near D.2.2 fun ρ hρ => by
    obtain ⟨u, hu, w, hw, h⟩ := lower_step hc hC hS' hδ H hp hBt hpB hN (lt_min hρ one_pos) (min_le_right ρ 1)
    exact ⟨u, Bind.cbox_le hu (min_le_left _ _), w, Bind.cbox_le hw (min_le_left _ _), h⟩
  have hlim : Tendsto (fun N : ℕ => ENNReal.ofReal (1 + max C 0 / N) * (ENNReal.ofReal C₀ * B)) atTop (𝓝 (ENNReal.ofReal (1 + 0) * (ENNReal.ofReal C₀ * B))) :=
    ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _))) (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBt))
  rw [add_zero, ENNReal.ofReal_one, one_mul] at hlim
  exact ge_of_tendsto hlim ((eventually_gt_atTop 0).mono key)

end AlmostSureLFPP.Lim
