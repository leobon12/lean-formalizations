import ChargeContinuity.C2Comp
import ChargeContinuity.C2Avg
import ChargeContinuity.B2
import ChargeContinuity.B1
import ChargeContinuity.B11Det

/-!
# Lemma 3.2, the low event

`main : (∀ K, StB7 d K) → StC1n d → StC1 d → StC2 d`; `main_of` has also `StB2` as a hypothesis.

`Hits … n ω`: the target with the index `n` serves `ω`. `prob_hits`: one of the targets of the menu does with probability `≥ (p₀/2)/card`. `g_of_hits`: then `g ≤ λεm + 2 log 2` for each translation, almost surely.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence NonposCharge
open StrongConfluence.Tkt (Reg)
open NonposCharge.Proofs.Mean (Fld lev kf sh)
open HigherDimLFPP.DGZ (cbox)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.C2
open Skel Skel.Sec3
variable {d : ℕ}

/-- the target `n` serves the metric `D` and the levels `f` -/
def Serves (D : ExtMetric (Space d)) (f : Fld d) (χ t η : ℝ) (m : ℕ) (n : Mn d (menuN d m)) : Prop :=
  Reg D ∧ (∀ x ∈ cbox (0 : Space d) (5 / 2), ∀ y : Space d, ‖x - y‖ ≤ msh m → |f m x - f m y| ≤ η * m) ∧ (mt m n).Ok ∧
    ∃ (P : ℝ → Space d) (u v : ℝ), IsPath D P u v ∧ ContinuousOn P (Icc u v) ∧ MapsTo P (Icc u v) (cbox 0 2) ∧ D.len P u v ≤ 2 ∧
      ∀ i, ∃ a b c, u ≤ a ∧ c ≤ v ∧ StepData D f χ t η m ((mt m n).z i) ((mt m n).j i) ((mt m n).s i) P a b c

/-- **the bound of `g` at one translation** (deterministic) -/
theorem g_of_serves (hd : 0 < d) {D : ExtMetric (Space d)} {f : Fld d} {χ t η δ : ℝ} {m : ℕ} {n : Mn d (menuN d m)} (h : Serves D f χ t η m n) {Q : Par d} {x : St d} (hx : x.2 = f) {v : Space d}
    (hv : ‖v‖ ≤ msh m / (100 * d)) (hE : Q.E (shSt v x) = affMet 1 1 v D) (hw : ∀ y ∈ Pl3 d, Q.w y = 1) (hal : Q.al = χ / t - δ) (hQm : Q.m = m) (hQT : Q.T = mt m n) (hl : 0 ≤ Q.lam)
    {a₀ ε : ℝ} (ha₀ : 0 < a₀) (hat : a₀ ≤ t) (hδ : t * δ ≤ 1 / 2) (hη0 : 0 ≤ η) (hη : η ≤ Real.log 2 / 4) (hηε : η * (1 + 2 / a₀) ≤ ε / 2) (hmε : 18 * d / (a₀ * (1 - q₀)) ≤ ε / 2 * m) :
    Q.g (shSt v x) ≤ Q.lam * ε * m + 2 * Real.log 2 := by
  obtain ⟨hD, hosc, hOk, P, u, v', hP, hc, hbox, hL, hst⟩ := h
  have ht : 0 < t := ha₀.trans_le hat
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hr := msh_pos m
  have hq : 0 < 1 - q₀ := by linarith [q₀_lt]
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have hv1 : msh m / (100 * d) ≤ msh m / 100 := div_le_div_of_nonneg_left hr.le (by norm_num) (by linarith)
  have hεm : 0 ≤ ε * m := by
    have : 0 ≤ 18 * d / (a₀ * (1 - q₀)) := by positivity
    linarith
  have h1 : 2 * η * m / t + η * m ≤ ε / 2 * m := by
    have h2 : 2 * η * m / t ≤ 2 * η * m / a₀ := div_le_div_of_nonneg_left (by positivity) ha₀ hat
    have h3 : 2 * η * m / a₀ + η * m = η * (1 + 2 / a₀) * m := by field_simp; ring
    linarith [mul_le_mul_of_nonneg_right hηε hm0]
  have h2 : 18 * d / (t * (1 - q₀)) ≤ ε / 2 * m :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_right hat hq.le)).trans hmε
  refine (g_le (Q := Q) hd hD hE (by linarith [msh_le_one m]) hw hP hc hbox hL hl hεm fun i => ?_).trans_eq (by ring)
  obtain ⟨a, b, c, hua, hcv, hs⟩ := hst i
  subst hQm
  rw [hal, hQT, hx]
  refine (pen_le_step hs ht hδ hη hv ?_ (A := (fun s => P s - v) '' Icc u v') (fun s hs' => mem_image_of_mem (fun s => P s - v) ⟨hua.trans hs'.1, hs'.2.trans hcv⟩)).trans ?_
  · rw [abs_sub_comm]
    refine hosc _ (hOk.mem i) _ ?_
    rw [sub_add_cancel_left, norm_neg]; linarith
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

variable [NeZero d] {K : NoiseKernel d}

theorem un_eq_uk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (χ : ℝ → ℝ) (t : ℝ) (k : ℕ) (x : Space d) (ω : Ω) : un (χ t) t (lev S ω) k x = uk S χ k t x ω := by
  rw [un, uk, lev, S.bandC_apply (Nat.cast_nonneg k)]

/-- the probability of a target: pigeonhole over a finite menu -/
theorem exists_large {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] {E : ι → Set Ω} {A : Set Ω} {p q : ℝ} (hq : 0 ≤ q) (hqp : q < p) (hA : ENNReal.ofReal p ≤ P A)
    (hE : A ⊆ ⋃ i, E i) : ∃ i, ENNReal.ofReal (q / Fintype.card ι) ≤ P (E i) := by
  by_contra hcon
  push Not at hcon
  have h1 : P A ≤ ENNReal.ofReal q := by
    refine (measure_mono hE).trans ((measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun i _ => (hcon i).le).trans ?_))
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases eq_or_ne (Fintype.card ι : ℝ) 0 with h | h
    · rw [h, zero_mul]; exact hq
    · rw [mul_div_cancel₀ _ h]
  have h2 := hA.trans h1
  rw [ENNReal.ofReal_le_ofReal_iff hq] at h2
  linarith

/-- **the low event**: for large `m`, all `t ∈ I` and every noise, one target of the menu serves with probability `≥ (p₀/2)/card` -/
theorem prob_serves (hd : 2 ≤ d) {pm : ℝ} (hB2 : ∀ b Λ : ℝ, B2.ExitSt K pm b Λ) (hB7 : StB7 d K) {Y : Dat d} (hY : Y.Ok K) (hp : Y.p₀ ≤ pm) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ t ∈ Icc Y.a Y.b, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P),
      ∃ n : Mn d (menuN d m), ENNReal.ofReal (Y.p₀ / 2 / Fintype.card (Mn d (menuN d m))) ≤ P {ω | Serves (Y.D t (S.Hfine ω)).toExtMetric (lev S ω) (Y.χ t) t η m n} := by
  have hd0 : 0 < d := by omega
  have hp₀ := hY.p₀_pos
  obtain ⟨ha7, -, h7⟩ := hB7 hd Y.χ Y.D hY.fam
  obtain ⟨-, h7⟩ := h7 Y.a Y.b hY.a_pos hY.a_le
  obtain ⟨m₁, h7⟩ := h7 (2 * d + 1) 4 (1 / 16) η (Y.p₀ / 8) (by norm_num) hη (by positivity)
  let Λ := |Y.χ Y.a| + √(2 * d) * (Y.b - Y.a)
  have hbd : ∀ r : ℝ, Bornology.IsBounded (cbox (0 : Space d) r) := fun r => (Nrm.isCompact_cbox _ _).isBounded
  obtain ⟨c, C, Φ, hc, hC, -, h2⟩ := hB2 Y.b Λ (cbox 0 2) (hbd 2)
  obtain ⟨c', C', hc', hC', hos⟩ := A2.H_osc_tail K hd (pinA d) (hbd (5 / 2)) (Polynomial.C 1)
  let rt : ℕ → ℝ := fun k => C * Real.exp (C * k - c * η ^ 2 * k ^ 2 / Real.log (k + 2))
  have hrt : ∀ k, 0 ≤ rt k := fun k => by positivity
  have hsum : Summable rt := B11.summable_rate hc hη
  have e1 : ∀ᶠ m : ℕ in atTop, ∑' l, rt (l + m) ≤ Y.p₀ / 8 := (tendsto_sum_nat_add rt).eventually_le_const (by positivity)
  have e2 : ∀ᶠ m : ℕ in atTop, C' * Real.exp (C' * m - c' * η ^ 2 * m ^ 2 / Real.log (m + 2)) ≤ Y.p₀ / 8 := (B7.exp_quad_tendsto hc' hC' hη).eventually_le_const (by positivity)
  have e3 : ∀ᶠ m : ℕ in atTop, msh m ≤ 1 / 1000 := B7.msh_tendsto.eventually_le_const (by norm_num)
  have e4 : ∀ᶠ m : ℕ in atTop, Φ (1 / η) ≤ m := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 ((((e1.and e2).and e3).and e4).and (eventually_ge_atTop m₁))
  refine ⟨m₀, fun m hm t ht Ω _ P S => ?_⟩
  obtain ⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩ := hm₀ m hm
  have : IsProbabilityMeasure P := S.whiteNoise.isProbabilityMeasure
  have ht0 : 0 < t := hY.a_pos.trans_le ht.1
  have hpar : IsPar K Y.χ Y.D Y.b Λ {t} := by
    refine ⟨hY.fam, countable_singleton _, fun s hs => by rwa [mem_singleton_iff.1 hs], fun s hs => by rw [mem_singleton_iff.1 hs]; exact ht.2, fun s hs => ?_⟩
    rw [mem_singleton_iff.1 hs]
    have h1 := ha7 Y.a t hY.a_pos ht0
    rw [abs_of_nonneg (sub_nonneg.2 ht.1)] at h1
    have h3 : √(2 * d) * (t - Y.a) ≤ √(2 * d) * (Y.b - Y.a) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) (Real.sqrt_nonneg _)
    have h4 : Y.χ t = Y.χ Y.a + (Y.χ t - Y.χ Y.a) := by ring
    rw [h4]; exact (abs_add_le _ _).trans (add_le_add le_rfl (h1.trans h3))
  -- the good events
  have g1 : Off P (∑' l, rt (l + m)) fun ω => ∀ l : ℕ, ∀ x ∈ cbox (0 : Space d) 2, ∀ (Q : ℝ → Space d) (s s' : ℝ), IsPath (Y.D t (S.Hfine ω)).toExtMetric Q s s' → Q s = x → msh (m + l) ≤ ‖Q s' - x‖ →
      ENNReal.ofReal (Real.exp (-η * ↑(m + l)) * un (Y.χ t) t (lev S ω) (m + l) x) ≤ (Y.D t (S.Hfine ω)).toExtMetric.len Q s s' := by
    refine Off.all (p := fun l => rt (l + m)) (fun l => ?_) (fun l => hrt _) ((summable_nat_add_iff m).2 hsum)
    have h3 := h2 Y.χ Y.D {t} 1 hpar one_pos le_rfl (Low.mono (hY.unit.low t ht) subset_rfl le_rfl hp) S S.Hfine (Or.inl rfl) η (l + m) hη hη1 (e4.trans (by exact_mod_cast Nat.le_add_left m l))
    refine Off.mono h3 fun ω hω x hx Q s s' hQ hQs hs' => ?_
    have h4 := hω t (mem_singleton t) x hx Q s s' hQ hQs (by rwa [add_comm l m])
    rwa [one_mul, add_comm l m, ← un_eq_uk] at h4
  have g2 : Off P (Y.p₀ / 8) fun ω => ∀ x ∈ cbox (0 : Space d) (5 / 2), ∀ y : Space d, ‖x - y‖ ≤ msh m → |lev S ω m x - lev S ω m y| ≤ η * m := by
    refine le_trans (measure_mono fun ω hω => ?_) ((hos S m (η * m) (by positivity)).trans (ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) e2)))
    · simp only [mem_ofPred_eq] at hω
      push Not at hω
      obtain ⟨x, hx, y, hxy, hlt⟩ := hω
      refine ⟨x, hx, y, by simpa [msh] using hxy, ?_⟩
      rw [lev, S.bandC_apply (Nat.cast_nonneg m), S.bandC_apply (Nat.cast_nonneg m)] at hlt
      linarith [abs_nonneg (smoothAvg (pinA d) (S.h ω) m x - S.H 0 m x ω)]
    · congr 3; ring
  have g3 : Off P 0 fun ω => Reg (Y.D t (S.Hfine ω)).toExtMetric := off_zero.2 (A7.ae_reg (hY.fam t ht0) P S.Hfine (ST.isAdmissible_X S))
  have g := ((g1.and g2 (tsum_nonneg fun l => hrt _) (by positivity)).and (h7 S m e5) (add_nonneg (tsum_nonneg fun l => hrt _) (by positivity)) (by positivity)).and g3 (add_nonneg (add_nonneg (tsum_nonneg fun l => hrt _) (by positivity)) (by positivity)) le_rfl
  replace g := g.le (q := 3 * (Y.p₀ / 8)) (by linarith)
  set Gd : Ω → Prop := _ with hGd
  change Off P _ Gd at g
  let A : Set Ω := {ω | TX (Y.D t (S.Hfine ω)).toExtMetric ≤ 1}
  have hA : ENNReal.ofReal (5 * (Y.p₀ / 8)) ≤ P (A \ {ω | ¬ Gd ω}) := by
    have h3 : ENNReal.ofReal Y.p₀ ≤ P A := hY.unit.upp t ht S
    have h4 : 5 * (Y.p₀ / 8) = Y.p₀ - 3 * (Y.p₀ / 8) := by ring
    rw [h4, ENNReal.ofReal_sub _ (by positivity)]
    exact (tsub_le_tsub h3 g).trans le_measure_sdiff
  refine exists_large (by positivity) (by linarith : Y.p₀ / 2 < 5 * (Y.p₀ / 8)) hA fun ω hω => ?_
  obtain ⟨hω1, hω2⟩ := hω
  obtain ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩ : Gd ω := not_not.1 hω2
  obtain ⟨n, hn, hP⟩ := exists_target hd0 h6 (f := lev S ω) (χ := Y.χ t) (t := t) (η := η) e3 hω1 (fun N z hz hs hf => by
    simp only [un_eq_uk]; exact h5 t ht N z hz hs hf) h3
  exact mem_iUnion.2 ⟨n, h6, h4, hn, hP⟩

/-- **`StC2` from the statements of** `StB2`, `StB7`, `StC1n`, `StC1` -/
theorem main_of (hB2 : ∀ K : NoiseKernel d, StB2 d K) (hB7 : ∀ K : NoiseKernel d, StB7 d K) (hC1n : StC1n d) (hC1 : StC1 d) : StC2 d := by
  intro hd K
  have hd0 : 0 < d := by omega
  obtain ⟨pm, hpm, h2⟩ := hB2 K hd
  refine ⟨pm, hpm, fun Y hY hp0 _ => ?_⟩
  have hlog := Real.log_pos one_lt_two
  have hp₀ := hY.p₀_pos
  have ha := hY.a_pos
  let K₀ : ℝ := (403 * d) ^ (2 * d) * (4 * d ^ 2)
  have hd1 : (0 : ℝ) < d := by exact_mod_cast hd0
  have hK₀ : 0 < K₀ := by positivity
  let C₂ : ℝ := |Real.log (Y.p₀ / 2 / K₀)| + 2 * d * Real.log 2
  have hC₂ : 0 < C₂ := by positivity
  refine ⟨2 * Real.log 2, C₂, by positivity, hC₂, fun ε hε => ?_⟩
  let η : ℝ := min (Real.log 2 / 4) (ε / 2 / (1 + 2 / Y.a))
  have hη : 0 < η := by positivity
  have hη4 : η ≤ Real.log 2 / 4 := min_le_left _ _
  have hη1 : η ≤ 1 := hη4.trans (by linarith [Real.log_two_lt_d9])
  have hηε : η * (1 + 2 / Y.a) ≤ ε / 2 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  obtain ⟨m₁, hm₁⟩ := prob_serves hd (fun b Λ => (h2 b Λ).1) (hB7 K) hY hp0 hη hη1
  obtain ⟨m₂, hm₂⟩ := exists_nat_ge (18 * d / (Y.a * (1 - q₀)) / (ε / 2))
  refine ⟨max m₁ (max m₂ 1), fun m hm t ht lam hlam => ?_⟩
  have ht0 : 0 < t := ha.trans_le ht.1
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  have hmε : 18 * d / (Y.a * (1 - q₀)) ≤ ε / 2 * m := by
    have h3 := hm₂.trans (Nat.cast_le.2 ((le_max_left m₂ 1).trans ((le_max_right _ _).trans hm)))
    rw [div_le_iff₀ (by positivity)] at h3; linarith
  have hδ : t * Y.δ₀ ≤ 1 / 2 := (mul_le_mul_of_nonneg_right ht.2 hY.del_pos.le).trans hY.del_le
  obtain ⟨Ω₀, _, _, P₀, hP₀, S₀, -⟩ := A2.exists_noise hd K
  obtain ⟨n, hn⟩ := hm₁ m ((le_max_left _ _).trans hm) t ht S₀
  -- the number
  have hnum : Real.exp (-(C₂ * m)) ≤ Y.p₀ / 2 / Fintype.card (Mn d (menuN d m)) := by
    have : Nonempty (Mn d (menuN d m)) := ⟨n⟩
    have hcard : (0 : ℝ) < Fintype.card (Mn d (menuN d m)) := by exact_mod_cast Fintype.card_pos
    have h3 : Y.p₀ / 2 / (K₀ * 2 ^ (2 * d * m)) ≤ Y.p₀ / 2 / Fintype.card (Mn d (menuN d m)) := div_le_div_of_nonneg_left (by positivity) hcard (card_menu hd0 m)
    refine le_trans ?_ h3
    have h4 : Y.p₀ / 2 / (K₀ * 2 ^ (2 * d * m)) = Real.exp (Real.log (Y.p₀ / 2 / K₀) - (2 * d * m : ℕ) * Real.log 2) := by
      rw [Real.exp_sub, Real.exp_log (by positivity), Real.exp_nat_mul, Real.exp_log two_pos]; exact (div_div _ _ _).symm
    rw [h4]
    refine Real.exp_le_exp.2 ?_
    have h5 := neg_abs_le (Real.log (Y.p₀ / 2 / K₀))
    have h6 := mul_le_mul_of_nonneg_left hm1 (abs_nonneg (Real.log (Y.p₀ / 2 / K₀)))
    have h7 : C₂ * m = |Real.log (Y.p₀ / 2 / K₀)| * m + 2 * d * Real.log 2 * m := add_mul _ _ _
    rw [h7]; push_cast; linarith
  have hcpos : 0 < P₀ {ω | Serves (Y.D t (S₀.Hfine ω)).toExtMetric (lev S₀ ω) (Y.χ t) t η m n} := (ENNReal.ofReal_pos.2 ((Real.exp_pos _).trans_le hnum)).trans_le hn
  obtain ⟨ω₀, hω₀⟩ := nonempty_of_measure_ne_zero hcpos.ne'
  refine ⟨mt m n, hω₀.2.2.1, fun {Ω _ P} S => ?_⟩
  have hP : IsProbabilityMeasure P := S.whiteNoise.isProbabilityMeasure
  let Q : Par d := Y.par t lam m (mt m n)
  have hmeas : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), AEMeasurable (fun p : Space d × St d => Q.g (shSt p.1 p.2)) ((tru d Q.m).prod (P.map (stX S))) := fun S =>
    (hC1 hd K (Y.χ t) Y.pw Q ht0 (hY.fam t ht0) hY.weight hlam S).2.1
  change _ ≤ P {ω | Q.gbar (stX S ω) ≤ _}
  rw [gbar_law S (hmeas S), (hC1n K S₀).1 S, ← gbar_law S₀ (hmeas S₀)]
  refine (ENNReal.ofReal_le_ofReal hnum).trans (hn.trans ?_)
  have hlam0 : 0 ≤ lam := by linarith
  refine avg_le (G := fun p : Space d × Ω₀ => Q.g (shSt p.1 (stX S₀ p.2))) (aemeasurable_trans S₀ (hmeas S₀)) (by positivity) ?_
  filter_upwards [ae_cond_mem (μ := (volume : Measure (Space d))) (s := Metric.closedBall 0 (msh Q.m / (100 * d))) Metric.isClosed_closedBall.measurableSet] with v hv
  rw [mem_closedBall_zero_iff] at hv
  filter_upwards [ae_transl (hY.fam t ht0) S₀ v] with ω hω hs
  exact g_of_serves hd0 hs (Q := Q) (x := stX S₀ ω) rfl hv hω hY.weight.plateau rfl rfl rfl hlam0 ha ht.1 hδ hη.le hη4 hηε hmε

/-- **`StC2`**, from the statements of `StB7`, `StC1n`, `StC1` -/
theorem main (hB7 : ∀ K : NoiseKernel d, StB7 d K) (hC1n : StC1n d) (hC1 : StC1 d) : StC2 d := main_of (fun K => B2.main (B1.main K)) hB7 hC1n hC1

end ChargeContinuity.C2
