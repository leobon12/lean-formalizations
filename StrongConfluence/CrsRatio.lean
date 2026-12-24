import StrongConfluence.CrsTail
import StrongConfluence.NrmTransfer
import StrongConfluence.NoiMain
import NonposCharge.Proofs.S09StaA

/-!
# The lower bound for crossings, part 5: the crossing cost in the unit `s_r(z)`

`ratio ξ q ρ D z r a b g = Cross(z + r·A(a,b)) / s_r(z)` for the metric `D̃(g)`.

* `ratio_loc`: almost surely it is the crossing cost of `A(a,b)` for the template `D̃(k_{z,r})`, i.e. `ratio` at `(0,1)` for `k_{z,r}`.
* `prob_ratio`: its law is the same for all whole-space fields, whatever their additive constant.
* **`tail_ratio`**: the uniform tail, for every whole-space field and every `(z,r)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox)
open HigherDimLQGMetric (affineComp)
open StrongConfluence.Tkt StrongConfluence.Noi StrongConfluence.Lem StrongConfluence.Nrm
open AllChargeCovariance (IsWholeSpaceField)
open scoped ENNReal

namespace StrongConfluence.Crs
variable {d : ℕ} {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)}

/-- **`Cross(z + r·A(a,b)) / s_r(z)`** in the metric `D̃(g)` -/
def ratio (ξ q : ℝ) (ρ : PinDensity (Space d)) (D : Dist (Space d) → LSCMetric (Space d)) (z : Space d) (r a b : ℝ) (g : Dist (Space d)) : ℝ≥0∞ :=
  shCross (nrm ξ ρ D g).toExtMetric z r a b / ENNReal.ofReal (unit ξ q g r z)

theorem ratio_addC {r : ℝ} (hr : 0 < r) (z : Space d) (a b : ℝ) (g : Dist (Space d)) (c : ℝ) : ratio ξ q ρ D z r a b (addF g fun _ => c) = ratio ξ q ρ D z r a b g := by
  have h1 : (nrm ξ ρ D (addF g fun _ => c)).toExtMetric = smulMet ⟨_, Real.exp_pos (ξ * c)⟩ (nrm ξ ρ D g).toExtMetric := ExtMetric.ext fun x => by
    rw [show x = (x.1, x.2) from rfl, smulMet_apply]; exact nrm_addC g c (x.1, x.2)
  rw [ratio, h1, unit_addC hr, ratio, shCross, cross, intSetDist_smulMet, ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top

theorem ratio_of_scaling {r : ℝ} (hr : 0 < r) {z : Space d} {g : Dist (Space d)} (h : ScalingAt ξ q ρ D z r g) (a b : ℝ) : ratio ξ q ρ D z r a b g = ratio ξ q ρ D 0 1 a b (loc g r z) := by
  have hu := unit_pos hr ξ q g z
  have h1 : affMet 1 ⟨r, hr⟩ z (nrm ξ ρ D g).toExtMetric = smulMet ⟨_, hu⟩ (nrm ξ ρ D (loc g r z)).toExtMetric := ExtMetric.ext fun x => by
    rw [show x = (x.1, x.2) from rfl, smulMet_apply, affMet_apply, Positive.val_one, ENNReal.ofReal_one, one_mul]; exact h x.1 x.2
  have h2 := shCross_affMet (D := (nrm ξ ρ D g).toExtMetric) (c := 1) (r := ⟨r, hr⟩) (z := z) 0 1 a b
  rw [h1, Positive.val_one, ENNReal.ofReal_one, one_mul, smul_zero, add_zero, mul_one, shCross, cross, intSetDist_smulMet] at h2
  have h3 : unit ξ q (loc g r z) 1 0 = 1 := by
    change unit ξ q (addF (affineComp r z g) fun _ => -avg g r z) 1 0 = 1
    rw [unit_one, avg_addC one_pos, avg_sim, mul_one, smul_zero, add_zero, add_neg_cancel, mul_zero, Real.exp_zero]
  rw [ratio, ratio, h3, ENNReal.ofReal_one, div_one]
  refine (congrArg (· / _) h2.symm).trans ?_
  rw [mul_comm]
  exact ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.2 hu).ne' ENNReal.ofReal_ne_top

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Dist (Space d)}

theorem ratio_loc (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) (hh : IsWholeSpaceField h P) (z : Space d) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂P, ∀ a b, ratio ξ q ρ D z r a b (h ω) = ratio ξ q ρ D 0 1 a b (loc (h ω) r z) :=
  ((as_scaling (by omega) hD z hr).field (inv_scalingAt hr z) P h hh).mono fun _ hω a b => ratio_of_scaling hr hω a b

/-! ### The law -/

theorem aemeasurable_ratio (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) (z : Space d) {r a b : ℝ} (hr : 0 < r) (hab : a ≤ b) : AEMeasurable (ratio ξ q ρ D z r a b) (law ρ) := by
  have := isProb_law (by omega) ρ
  have hp := pinned_law (by omega) ρ
  have hm : AEMeasurable (nrm ξ ρ D) (law ρ) := aemeasurable_nrm hD (law ρ) id hp
  have hg := (as_good hD).on (law ρ) id hp
  have h1 : Measurable fun M : LSCMetric (Space d) => Sca.Crs.crossOf z r a b (wcode (Sca.Crs.csh z r a b) (M, 0)) :=
    (Sca.Crs.measurable_crossOf z r a b).comp ((measurable_wcode (isCompact_cshl z r a b)).comp (measurable_id.prodMk measurable_const))
  refine AEMeasurable.div ?_ (measurable_unit ξ q r z).ennreal_ofReal.aemeasurable
  refine (h1.comp_aemeasurable hm).congr ?_
  filter_upwards [hg] with g hg
  have hR : Reg (nrm ξ ρ D g).toExtMetric := hg.regular
  have h2 : weylMet (nrm ξ ρ D g).toExtMetric (fun x => Real.exp ((0 : C(Space d, ℝ)) x)) = (nrm ξ ρ D g).toExtMetric := by
    have e : (fun x : Space d => Real.exp ((0 : C(Space d, ℝ)) x)) = fun _ => (1 : ℝ) := funext fun _ => Real.exp_zero
    rw [e]; exact (NonposCharge.Proofs.Nor.weylMet_const hR 1).trans (NonposCharge.Proofs.Nor.smulMet_one _)
  have h3 := code_apply_exp (F := Sca.Crs.csh z r a b) (isCompact_cshl z r a b) hR 0
  have h4 := code_exp (F := Sca.Crs.csh z r a b) hR 0
  rw [h2] at h3 h4
  change Sca.Crs.setInf _ _ (wcode (Sca.Crs.csh z r a b) (nrm ξ ρ D g, 0)) = _
  rw [← h4]
  exact Sca.Crs.setInf_eq (cshl_mono z hr.le le_rfl hab) (cshl_mono z hr.le hab le_rfl) h3

omit [IsProbabilityMeasure P] in
/-- the law of the ratio: any whole-space field, any event -/
theorem prob_ratio (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) (hh : IsWholeSpaceField h P) (z : Space d) {r a b : ℝ} (hr : 0 < r) (hab : a ≤ b) {A : Set ℝ≥0∞} (hA : MeasurableSet A) :
    P {ω | ratio ξ q ρ D z r a b (h ω) ∈ A} = law ρ {g | ratio ξ q ρ D z r a b g ∈ A} := by
  have hp := Pin.isPinnedField_repin ρ hh
  have h1 := map_eq_law (by omega : 1 ≤ d) hp
  have h2 : {ω | ratio ξ q ρ D z r a b (h ω) ∈ A} = (fun ω => addF (h ω) fun _ => -(h ω ρ.toFun)) ⁻¹' {g | ratio ξ q ρ D z r a b g ∈ A} := by
    ext ω; change _ ↔ ratio ξ q ρ D z r a b (addF (h ω) fun _ => -(h ω ρ.toFun)) ∈ A
    rw [ratio_addC hr]; rfl
  have hn : NullMeasurableSet {g | ratio ξ q ρ D z r a b g ∈ A} (law ρ) := (aemeasurable_ratio hd hD z hr hab).nullMeasurableSet_preimage hA
  rw [h2, ← Measure.map_apply₀ (measurable_field hp).aemeasurable (by rw [h1]; exact hn), h1]

omit [IsProbabilityMeasure P] in
theorem aemeasurable_ratio_field (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) (hh : IsWholeSpaceField h P) (z : Space d) {r a b : ℝ} (hr : 0 < r) (hab : a ≤ b) :
    AEMeasurable (fun ω => ratio ξ q ρ D z r a b (h ω)) P := by
  have hp := Pin.isPinnedField_repin ρ hh
  have h1 := map_eq_law (by omega : 1 ≤ d) hp
  have h2 := (h1 ▸ aemeasurable_ratio hd hD z hr hab : AEMeasurable _ (P.map _)).comp_aemeasurable (measurable_field hp).aemeasurable
  exact h2.congr (Eventually.of_forall fun ω => ratio_addC hr z a b (h ω) _)

/-! ### The tail -/

theorem tail_ratio_setup [NeZero d] (K : NoiseKernel d) (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsExponentialMetric ξ q ρ D) (b₀ : ℝ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (a δ v : ℝ), 0 < a → 0 < δ → δ ≤ 1 → a + δ ≤ b₀ → 0 ≤ v →
      P {ω | ratio ξ q ρ D 0 1 a (a + δ) (field S ω) < ENNReal.ofReal (Real.exp (-v))} ≤ ENNReal.ofReal (rate c C δ v) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, h₁⟩ := tail_strip K hd hξ hD b₀
  obtain ⟨N, hN⟩ := exists_nat_ge b₀
  obtain ⟨c₂, C₂, hc₂, hC₂, h₂⟩ := Gbd.sup_g_tail K (Nat.cast_nonneg (α := ℝ) N)
  obtain ⟨c₃, C₃, hc₃, hC₃, h₃⟩ := Gbd.sup_diff_tail K
  set e : ℝ := (1 / (8 * ξ)) ^ 2 with he
  have he0 : 0 < e := by positivity
  refine ⟨min (c₁ / 4) (min (c₂ * e) (c₃ * e)), C₁ + (C₂ + C₃), by positivity, by positivity, fun {Ω _ P} S a δ v ha hδ hδ1 hab hv => ?_⟩
  set t : ℝ := 1 / (8 * ξ) * v with ht
  have ht0 : 0 ≤ t := by positivity
  have hξt : ξ * t = v / 8 := by rw [ht]; field_simp
  let E₁ := {ω | shCross (strip ξ q ρ D S 1 ω) 0 1 a (a + δ) < ENNReal.ofReal (Real.exp (-(v / 2)))}
  let E₂ := {ω | ∃ x ∈ cbox (0 : Space d) N, t < |S.g ω x|}
  let E₃ := {ω | ∃ y ∈ cbox (0 : Space d) 1, t < |avg (field S ω) 1 y - S.g ω y|}
  have hr : ∀ {c C : ℝ}, 0 < C → 0 ≤ rate c C δ v := fun h => rate_nonneg h.le
  have p₁ : P E₁ ≤ ENNReal.ofReal (rate (c₁ / 4) C₁ δ v) := (h₁ S a δ (v / 2) ha hδ hδ1 hab (by positivity)).trans (ENNReal.ofReal_le_ofReal (rate_half hδ hδ1 hv hc₁.le hC₁.le))
  have p₂ : P E₂ ≤ ENNReal.ofReal (rate (c₂ * e) C₂ δ v) := (h₂ S t ht0).trans (ENNReal.ofReal_le_ofReal (by
    refine le_trans (le_of_eq ?_) (gauss_le_rate hδ hδ1 hv (by positivity) hC₂.le); rw [ht, he]; congr 2; ring))
  have p₃ : P E₃ ≤ ENNReal.ofReal (rate (c₃ * e) C₃ δ v) := (h₃ S t ht0).trans (ENNReal.ofReal_le_ofReal (by
    refine le_trans (le_of_eq ?_) (gauss_le_rate hδ hδ1 hv (by positivity) hC₃.le); rw [ht, he]; congr 2; ring))
  have hsub : {ω | ratio ξ q ρ D 0 1 a (a + δ) (field S ω) < ENNReal.ofReal (Real.exp (-v))} ≤ᵐ[P] (E₁ ∪ (E₂ ∪ E₃) : Set Ω) := by
    filter_upwards [nrm_reg hD S] with ω hω
    refine fun hlt : ratio ξ q ρ D 0 1 a (a + δ) (field S ω) < _ => ?_
    by_contra hn
    have hn2 : ∀ x ∈ cbox (0 : Space d) N, |S.g ω x| ≤ t := fun x hx => not_lt.1 fun h => hn (Or.inr (Or.inl ⟨x, hx, h⟩))
    have hn3 : ∀ y ∈ cbox (0 : Space d) 1, |avg (field S ω) 1 y - S.g ω y| ≤ t := fun x hx => not_lt.1 fun h => hn (Or.inr (Or.inr ⟨x, hx, h⟩))
    refine hn (Or.inl ?_)
    have h0 : ∀ R : ℝ, 0 ≤ R → (0 : Space d) ∈ cbox (0 : Space d) R := fun R hR => mem_cbox_zero.2 fun i => by simpa using hR
    have h4 := abs_le.1 (hn2 0 (h0 _ (Nat.cast_nonneg N))); have h5 := abs_le.1 (hn3 0 (h0 _ zero_le_one))
    have hs := unit_pos one_pos ξ q (field S ω) 0
    have hlt2 : shCross (nrm ξ ρ D (field S ω)).toExtMetric 0 1 a (a + δ) < ENNReal.ofReal (Real.exp (-v)) * ENNReal.ofReal (unit ξ q (field S ω) 1 0) :=
      (ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.2 hs).ne') (Or.inl ENNReal.ofReal_ne_top)).1 hlt
    have h6 : shCross (strip ξ q ρ D S 1 ω) 0 1 a (a + δ) ≤ ENNReal.ofReal (Real.exp (ξ * t)) * shCross (nrm ξ ρ D (field S ω)).toExtMetric 0 1 a (a + δ) :=
      intSetDist_weylMet_le_mul hω (continuous_wt ξ q S 1 ω) (wt_pos ξ q S one_pos ω) (Real.exp_pos _) fun x hx => by
        have h7 := (abs_le.1 (hn2 x (Nrm.cbox_mono 0 (by rw [one_mul]; exact hab.trans hN) hx.1))).1
        rw [wt, Real.one_rpow, one_mul, H_one]
        exact Real.exp_le_exp.2 (by nlinarith)
    change shCross (strip ξ q ρ D S 1 ω) 0 1 a (a + δ) < ENNReal.ofReal (Real.exp (-(v / 2)))
    refine h6.trans_lt ((ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top hlt2).trans_le ?_)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, unit_one, ← Real.exp_add, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h8 : ξ * avg (field S ω) 1 0 ≤ ξ * (2 * t) := mul_le_mul_of_nonneg_left (by linarith) hξ.le
    linarith
  refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ((add_le_add p₁ ((measure_union_le _ _).trans (add_le_add p₂ p₃))).trans ?_))
  rw [← ENNReal.ofReal_add (hr hC₂) (hr hC₃), ← ENNReal.ofReal_add (hr hC₁) (add_nonneg (hr hC₂) (hr hC₃))]
  exact ENNReal.ofReal_le_ofReal ((add_le_add le_rfl (rate_add hδ hδ1 hv hC₂.le hC₃.le)).trans (rate_add hδ hδ1 hv hC₁.le (by positivity)))

/-- **The tail of `Cross(z + r·A(a,a+δ)) / s_r(z)`**: every whole-space field `h`, every `z`, `r`, `a`, `δ`; `c`, `C` depend on `b₀` only. -/
theorem tail_ratio (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsExponentialMetric ξ q ρ D) (b₀ : ℝ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Dist (Space d)), IsWholeSpaceField h P → ∀ (z : Space d) (r a δ v : ℝ), 0 < r → 0 < a → 0 < δ → δ ≤ 1 → a + δ ≤ b₀ → 0 ≤ v →
      P {ω | ratio ξ q ρ D z r a (a + δ) (h ω) < ENNReal.ofReal (Real.exp (-v))} ≤ ENNReal.ofReal (rate c C δ v) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨K, -⟩ := exists_kernel d
  obtain ⟨c, C, hc, hC, H⟩ := tail_ratio_setup K hd hξ hD b₀
  refine ⟨c, C, hc, hC, fun {Ω _} P _ h hh z r a δ v hr ha hδ hδ1 hab hv => ?_⟩
  have hprob := isProb (canon K)
  have hl := (Pin.isPinnedField_repin (rho0 d) (isField_affineComp hh hr z)).field
  have h1 : P {ω | ratio ξ q ρ D z r a (a + δ) (h ω) < ENNReal.ofReal (Real.exp (-v))} = P {ω | ratio ξ q ρ D 0 1 a (a + δ) (loc (h ω) r z) ∈ Iio (ENNReal.ofReal (Real.exp (-v)))} :=
    measure_congr ((ratio_loc hd hD hh z hr).mono fun ω hω => by
      change (ratio ξ q ρ D z r a (a + δ) (h ω) < _) = (ratio ξ q ρ D 0 1 a (a + δ) (loc (h ω) r z) < _); rw [hω])
  have h2 := prob_ratio hd hD hl 0 one_pos (show a ≤ a + δ by linarith) (measurableSet_Iio (a := ENNReal.ofReal (Real.exp (-v))))
  have h3 := prob_ratio hd hD (isWholeSpaceField (canon K)) 0 one_pos (show a ≤ a + δ by linarith) (measurableSet_Iio (a := ENNReal.ofReal (Real.exp (-v))))
  exact (h1.trans (h2.trans h3.symm)).trans_le (H (canon K) a δ v ha hδ hδ1 hab hv)

end StrongConfluence.Crs
