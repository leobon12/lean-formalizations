import ChargeContinuity.SkelC
import ChargeContinuity.SkelCB
import ChargeContinuity.CanHiChaosOpen

/-!
# Section 3, derivations, part 1 (the statements of the steps are hypotheses)

`deriv_cap`: at the cap the derivative of `g` is `0`. `lim_ball_le`: a bound for near minimizers passes to every weak limit `ν`. `energy_of`: `StC4`, `StC6b`, `StC7` give the energy bound (3.14) for the `ν` of `StC6b`. `c8_of`: `StC8` from the mean `StC8m` and `StC1`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence NonposCharge
open NonposCharge.Proofs.Mean (Fld lev kf hypInt)
open HigherDimLFPP.Perc (Zd)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.SkelC
open Skel Skel.Sec3
variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- at the cap the derivative is `0` (there `g` has a maximum) -/
theorem deriv_cap {K : NoiseKernel d} {Q : Par d} (hl : 0 ≤ Q.lam) {x : St d} {L : ℕ} {v y : WhiteNoiseIndex d} (h : Q.g (addSt K v L x) = Q.cap) {δ : ℝ}
    (hδ : HasDerivAt (fun s : ℝ => Q.g (addSt K (v + s • y) L x)) δ 0) : δ = 0 := by
  refine IsLocalMax.hasDerivAt_eq_zero (Eventually.of_forall fun s => ?_) hδ
  simp only [zero_smul, add_zero, h]
  exact Q.g_le_cap hl _

omit [NeZero d] in
theorem obj_pos {Q : Par d} (hl : 0 ≤ Q.lam) {x : St d} {G : Gr d} (hG : IsGr (Q.E x) (V3 d) G) : 0 < Q.obj x G :=
  two_pos.trans_le ((Q.two_le_F hl x).trans (iInf₂_le G hG))

omit [NeZero d] in
/-- **`StC4` ⇒ the bound for every weak limit**: if every competitor with objective `≤ (1+ζ)F` has at most the part `B + ζ` of its objective in `B̄(x,2r)`, for all `ζ ∈ (0,1]`, then `ν(B̄(x,r)) ≤ B`. -/
theorem lim_ball_le {Q : Par d} (hl : 0 ≤ Q.lam) {x : St d} (hF : Q.F x ≠ ∞) {ν : Measure (Space d)} (hν : Q.IsLim x ν) {B r : ℝ} (hB : 0 ≤ B) (hr : 0 < r) (z : Space d)
    (h : ∀ ζ ∈ Icc (0 : ℝ) 1, ∀ G : Gr d, IsGr (Q.E x) (V3 d) G → Q.obj x G ≤ ENNReal.ofReal (1 + ζ) * Q.F x → G.mass (Q.E x) Q.w (Metric.closedBall z (2 * r)) ≤ ENNReal.ofReal (B + ζ) * Q.obj x G) :
    ν (Metric.closedBall z r) ≤ ENNReal.ofReal B := by
  obtain ⟨G, hG, hlim, hv⟩ := hν
  have h0 : Q.F x ≠ 0 := (two_pos.trans_le (Q.two_le_F hl x)).ne'
  have hle1 : ∀ n, ((Q.obj x (G n))⁻¹ • (G n).mass (Q.E x) Q.w) univ ≤ 1 := fun n => by
    rw [Measure.smul_apply, smul_eq_mul]
    exact (mul_le_mul_right (le_add_of_nonneg_right zero_le) _).trans (ENNReal.inv_mul_le_one _)
  have hlf : ∀ n, IsLocallyFiniteMeasure ((Q.obj x (G n))⁻¹ • (G n).mass (Q.E x) Q.w) := fun n => by
    have : IsFiniteMeasure ((Q.obj x (G n))⁻¹ • (G n).mass (Q.E x) Q.w) := ⟨(hle1 n).trans_lt ENNReal.one_lt_top⟩
    infer_instance
  refine ENNReal.le_of_forall_pos_le_add fun e he _ => ?_
  set ζ : ℝ := min (e : ℝ) 1 with hζ
  have hζ0 : 0 < ζ := lt_min (by exact_mod_cast he) one_pos
  have h1 : Q.F x < ENNReal.ofReal (1 + ζ) * Q.F x := by
    conv_lhs => rw [← one_mul (Q.F x)]
    exact (ENNReal.mul_lt_mul_iff_left h0 hF).2 (ENNReal.one_lt_ofReal.2 (by linarith))
  have h2 : ∀ᶠ n in atTop, ((Q.obj x (G n))⁻¹ • (G n).mass (Q.E x) Q.w) (Metric.ball z (2 * r)) ≤ ENNReal.ofReal (B + ζ) := by
    filter_upwards [hlim.eventually_lt_const h1] with n hn
    have h3 := h ζ ⟨hζ0.le, min_le_right _ _⟩ (G n) (hG n) hn.le
    have h4 : Q.obj x (G n) ≠ ∞ := ne_top_of_lt hn
    rw [Measure.smul_apply, smul_eq_mul]
    refine (mul_le_mul_right ((measure_mono Metric.ball_subset_closedBall).trans h3) _).trans_eq ?_
    rw [mul_left_comm, ENNReal.inv_mul_cancel (obj_pos hl (hG n)).ne' h4, mul_one]
  calc ν (Metric.closedBall z r) ≤ ν (Metric.ball z (2 * r)) := measure_mono (Metric.closedBall_subset_ball (by linarith))
    _ ≤ liminf (fun n => ((Q.obj x (G n))⁻¹ • (G n).mass (Q.E x) Q.w) (Metric.ball z (2 * r))) atTop := CanHi.vague_open_le hlf hv Metric.isOpen_ball Metric.isBounded_ball
    _ ≤ ENNReal.ofReal (B + ζ) := (liminf_le_liminf h2).trans_eq (Tendsto.liminf_eq tendsto_const_nhds)
    _ ≤ ENNReal.ofReal B + e := by
      rw [ENNReal.ofReal_add hB hζ0.le]
      gcongr
      exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_eq (ENNReal.ofReal_coe_nnreal)

omit [NeZero d] in
/-- the ball bound with room is a measurable event of `ν` -/
theorem off_map {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] {P : Measure Ω} {X : Ω → Y} (hX : Measurable X) {ν : Y → Measure (Space d)} (hν : Measurable ν) {p r : ℝ} (hr : 0 < r) {B : ℝ≥0∞}
    (h : Off P p fun ω => ∀ x : Space d, ν (X ω) (Metric.closedBall x (2 * r)) ≤ B) : Off (P.map X) p fun y => ∀ x : Space d, ν y (Metric.closedBall x r) ≤ B := by
  obtain ⟨s, hs, hd⟩ := exists_countable_dense (Space d)
  have hm : MeasurableSet {y | ¬ ∀ x ∈ s, ν y (Metric.closedBall x (2 * r)) ≤ B} := by
    have h0 : {y | ∀ x ∈ s, ν y (Metric.closedBall x (2 * r)) ≤ B} = ⋂ x ∈ s, {y | ν y (Metric.closedBall x (2 * r)) ≤ B} := by ext; simp
    refine MeasurableSet.compl (?_ : MeasurableSet {y | ∀ x ∈ s, ν y (Metric.closedBall x (2 * r)) ≤ B})
    rw [h0]
    refine MeasurableSet.biInter hs fun x _ => ?_
    exact measurableSet_le ((Measure.measurable_coe Metric.isClosed_closedBall.measurableSet).comp hν) measurable_const
  have h1 : Off (P.map X) p fun y => ∀ x ∈ s, ν y (Metric.closedBall x (2 * r)) ≤ B := by
    rw [Off, Measure.map_apply hX hm]
    exact (h.mono fun ω hω x _ => hω x : Off P p fun ω => ∀ x ∈ s, ν (X ω) (Metric.closedBall x (2 * r)) ≤ B)
  refine h1.mono fun y hy x => ?_
  obtain ⟨q, hq, hqs⟩ := hd.exists_dist_lt x hr
  exact (measure_mono (Metric.closedBall_subset_closedBall' (by linarith))).trans (hy q hq)

/-- **`StC4`, `StC6b`, `StC7` ⇒ the energy bound (3.14)** for the `ν` of `StC6b`. The energy of the mass part of the gradient is `≤ C(log R + 1)`. -/
theorem energy_of (h4 : StC4 d) (h6 : StC6b d) (h7 : StC7 d) : 2 ≤ d → ∀ K : NoiseKernel d, ∃ ps : ℝ, 0 < ps ∧ ∀ Y : Dat d, Y.Ok K → Y.p₀ ≤ ps → Y.p₁ ≤ ps → ∃ C : ℝ, 0 < C ∧
    ∀ t ∈ Icc Y.a Y.b, ∀ R : ℝ, 1 ≤ R → Up K Y.χ Y.D Y.β {t} R Y.p₁ → ∀ (m : ℕ) (lam : ℝ), 2 ≤ m → 1 ≤ lam → lam * m ≤ Real.log R → ∀ T : Tgt d, T.Ok →
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∃ ν : St d → Measure (Space d), Measurable ν ∧ (∀ x, ν x univ ≤ 1) ∧ (∀ x, ν x (V3c d)ᶜ = 0) ∧
        (∀ᵐ x ∂(P.map (stX S)), ((Y.par t lam m T).g x < (Y.par t lam m T).cap → (Y.par t lam m T).IsLim x (ν x)) ∧ ((Y.par t lam m T).g x = (Y.par t lam m T).cap → ν x = 0)) ∧
        ∀ L : ℕ, ∫⁻ q : ℝ × Space d, hypInt ((tru d m).prod (P.map (stX S))) (fun p => Mden K t L p.1 (ν p.2) q) ≤ ENNReal.ofReal (C * (Real.log R + 1)) := by
  intro hd K
  obtain ⟨ps, hps, h4⟩ := h4 hd K
  obtain ⟨C', hC', h7⟩ := h7 K
  refine ⟨ps, hps, fun Y hY hp0 hp1 => ?_⟩
  obtain ⟨c, C₀, hc, hC₀, h4⟩ := h4 Y hY hp0 hp1 (2 * (2 * C')) (by positivity)
  obtain ⟨C, hC, h7⟩ := h7 Y.b c C₀ (hY.a_pos.trans_le hY.a_le) hc hC₀
  refine ⟨C, hC, fun t ht R hR hup m lam hm hl hlm T hT {Ω _ P} S => ?_⟩
  have := S.whiteNoise.isProbabilityMeasure
  have ht0 := hY.a_pos.trans_le ht.1
  have hR0 : 0 < R := by linarith
  obtain ⟨ν, hν, hν1, hνV, hae⟩ := h6 hd K (Y.χ t) Y.pw (Y.par t lam m T) ht0 (hY.fam t ht0) hY.weight hl S
  have : IsProbabilityMeasure (P.map (stX S)) := ⟨by rw [Measure.map_apply (measurable_stX S) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine ⟨ν, hν, hν1, hνV, hae, h7 (P.map (stX S)) ν hν hν1 hνV t lam R m ht0 ht.2 hR hm hl hlm fun k hk => ?_⟩
  refine off_map (measurable_stX S) hν (mul_pos hC' (msh_pos k)) ((h4 t ht R hR hup m lam hm hl hlm T hT S k hk).of_ae ?_)
  filter_upwards [ae_of_ae_map (measurable_stX S).aemeasurable hae] with ω h1 h2 x
  have hB : 0 ≤ C₀ * R / k + C₀ * lam * m * (2 : ℝ) ^ ((m : ℝ) - c * k) := by positivity
  rcases lt_or_ge ((Y.par t lam m T).g (stX S ω)) (Y.par t lam m T).cap with h3 | h3
  · refine lim_ball_le (zero_le_one.trans hl) (ne_top_of_lt ((Y.par t lam m T).lt_exp_of_g_lt le_rfl h3)) (h1.1 h3) hB (mul_pos two_pos (mul_pos hC' (msh_pos k))) x fun ζ hζ G hG hGo => ?_
    have h5 := h2 h3 ζ hζ G hG hGo x
    rwa [show 2 * (2 * C') * msh k = 2 * (2 * (C' * msh k)) by ring] at h5
  · rw [h1.2 (le_antisymm ((Y.par t lam m T).g_le_cap (zero_le_one.trans hl) _) h3)]; exact zero_le

/-- the integrand is nonnegative; where it is infinite nothing is lost -/
theorem exists_low {α : ℝ} {m : ℕ} {T : Tgt d} {i : Fin 2} {f : Fld d} {A : Set (Space d)} {s : ℝ} (hs : 0 < s) (hsm : 3 * s ≤ m) (h : (pen α m T i f A).toReal ≤ s) :
    ∃ x ∈ A ∩ T.W m i, lexc α m (T.z i) f x ≤ ENNReal.ofReal (3 * s) := by
  by_contra hne
  push Not at hne
  obtain ⟨h0, h1⟩ := volume_J T m i
  have h2 : ENNReal.ofReal (3 * s) ≤ pen α m T i f A := by
    rw [pen, ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl h1), ← setLIntegral_const]
    refine lintegral_mono fun r => le_min ?_ (le_iInf₂ fun x hx => (hne x hx.1).le)
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hsm
  have h3 := ENNReal.toReal_mono (ne_top_of_le_ne_top (ENNReal.natCast_ne_top m) (pen_le α m T i f A)) h2
  rw [ENNReal.toReal_ofReal (by positivity)] at h3
  linarith

/-- **`StC8` from its first part and `StC1`**: Markov's inequality for `g ≥ log 2 > 0`. -/
theorem c8_of (h1 : StC1 d) (h : StC8m d) : StC8 d := by
  intro hd K
  obtain ⟨ps, hps, h⟩ := h hd K
  refine ⟨ps, hps, fun Y hY hp0 hp1 => ?_⟩
  obtain ⟨Ds, C, hDs, hC, h⟩ := h Y hY hp0 hp1
  refine ⟨Ds, C, hDs, hC, fun ε τ₀ hε hτ hτ8 => ?_⟩
  obtain ⟨m₀, hm₀, h⟩ := h ε hε
  refine ⟨m₀, hm₀, fun m hm => ?_⟩
  obtain ⟨S₀, hS₀, h⟩ := h m hm
  refine ⟨S₀, hS₀, fun t ht R hR hup hSR => ?_⟩
  obtain ⟨T, hT, h⟩ := h t ht R hR hup hSR
  refine ⟨T, hT, fun {Ω _ P} S => ?_⟩
  have hE := h S
  have := S.whiteNoise.isProbabilityMeasure
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm₀.trans hm
  set lam := Real.exp (Ds * m) * √(Real.log R) with hlam
  have hl : 1 ≤ lam := one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) (Real.one_le_sqrt.2 (hS₀.trans hSR))
  set Q := Y.par t lam m T with hQ
  have hcap : Q.cap = lam * m / 2 := rfl
  have hcap1 : 1 ≤ Q.cap := by rw [hcap]; nlinarith
  have hlog := Q.log_two_le_g (zero_le_one.trans hl) ((Real.log_two_lt_d9.le.trans (by norm_num)).trans hcap1)
  have hlog0 : ∀ x, 0 ≤ Q.g x := fun x => (Real.log_pos one_lt_two).le.trans (hlog x)
  obtain ⟨ha, -, -⟩ := h1 hd K (Y.χ t) Y.pw Q (hY.a_pos.trans_le ht.1) (hY.fam t (hY.a_pos.trans_le ht.1)) hY.weight hl S
  have hi : Integrable (fun ω => Q.g (stX S ω)) P := Integrable.of_bound (ha.comp_measurable (measurable_stX S)).aestronglyMeasurable Q.cap
    (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (hlog0 _)]; exact Q.g_le_cap (zero_le_one.trans hl) _)
  have hlm : 0 < lam * m := by nlinarith
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω => hlog0 (stX S ω)) hi (τ₀ * (lam * m))
  have hr : 0 ≤ (ε + C / √m) / τ₀ := by positivity
  have hP : Off P ((ε + C / √m) / τ₀) fun ω => Q.g (stX S ω) < τ₀ * (lam * m) := by
    rw [Off, ← ofReal_measureReal]
    simp only [not_lt]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 := hmk.trans hE
    rw [le_div_iff₀ hτ]
    refine le_of_mul_le_mul_left ?_ hlm
    linarith
  refine hP.mono fun ω hω => ?_
  have hF := Q.lt_exp_of_g_lt (by rw [hcap]; nlinarith) hω
  simp only [Par.F, iInf_lt_iff] at hF
  obtain ⟨G, hG, hGo⟩ := hF
  have hsum : ∀ i : Fin 2, (pen Q.al m T i (lev S ω) G.im).toReal ≤ τ₀ * m := fun i => by
    have h5 : ENNReal.ofReal (Real.exp (lam * (pen Q.al m T i (lev S ω) G.im).toReal)) ≤ Q.obj (stX S ω) G :=
      (Finset.single_le_sum (f := fun i : Fin 2 => ENNReal.ofReal (Real.exp (lam * (pen Q.al m T i (lev S ω) G.im).toReal))) (fun _ _ => zero_le) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le)
    have h6 := (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).1 (h5.trans_lt hGo)
    rw [Real.exp_lt_exp] at h6
    refine le_of_mul_le_mul_left ?_ (zero_lt_one.trans_le hl)
    linarith
  refine ⟨G, hG, ((le_add_of_nonneg_right zero_le).trans hGo.le).trans (ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos (τ₀ * (lam * m))])), ?_⟩
  have hx := fun i => exists_low (α := Q.al) (T := T) (i := i) (f := lev S ω) (s := τ₀ * m) (by positivity) (by nlinarith) (hsum i)
  choose x hx1 hx2 using hx
  refine ⟨x, fun i => ⟨hx1 i, ?_⟩⟩
  rw [mul_assoc]; exact hx2 i

end ChargeContinuity.SkelC
