import AlmostSureLFPP.BctMeas
import AlmostSureLFPP.MixAux

/-!
# Step B2: one constant `A` for the limit metric

* `ae_fin`: almost surely all pairs of cubes in the buffer have finite distances (`Fin'`, solid cubes).
* `exists_gd`: if contact of `D(h)` on `A_1(0)` has probability near 1 for large constants (`Ctc`), then so has `Gd (D(h)) A`, with one `A` for every realization `(Ω, P, h)` of the field.
* `ctc_of_exp`: `Ctc` for exponential metrics (`StrongConfluence.Suc.exists_const`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open HigherDimLQGMetric (IsNormalizedLGF addConst normLGFLaw)
open StrongConfluence.Tkt
open StrongConfluence (IsExponentialMetric PinDensity)
open scoped ENNReal

namespace AlmostSureLFPP.Bct
open AlmostSureLFPP.Skel
variable {d : ℕ}

/-! ### Finite distances of cubes -/

/-- all pairs of cubes around points of the buffer have finite distances -/
def Fin2 (D : ExtMetric (Space d)) : Prop := ∀ x ∈ buf (0 : Space d) 1, ∀ y ∈ buf (0 : Space d) 1, ∀ ρ : ℝ, 0 < ρ → intSetDist D (buf 0 1) (cbox x ρ) (cbox y ρ) < ∞

theorem Fin2.fin' {D : ExtMetric (Space d)} (h : Fin2 D) : Fin' D := fun x hx y hy => h x (shl_subset_buf _ one_pos hx) y (shl_subset_buf _ one_pos hy)

theorem ae_fin (hd : 2 ≤ d) {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, Fin2 (D (h ω)).toExtMetric := by
  let U : Opens (Space d) := ⟨buf 0 1, isOpen_buf 0 1⟩
  obtain ⟨S, hS, hSd⟩ := exists_countable_dense (Space d)
  have key : ∀ᵐ ω ∂P, ∀ z₁ ∈ S, ∀ z₂ ∈ S, ∀ n : ℕ, Metric.closedBall z₁ (1 / ((n : ℝ) + 1)) ⊆ buf 0 1 → Metric.closedBall z₂ (1 / ((n : ℝ) + 1)) ⊆ buf 0 1 → Disjoint (Metric.closedBall z₁ (1 / ((n : ℝ) + 1))) (Metric.closedBall z₂ (1 / ((n : ℝ) + 1))) →
      ∃ x ∈ Metric.closedBall z₁ (1 / ((n : ℝ) + 1)), ∃ y ∈ Metric.closedBall z₂ (1 / ((n : ℝ) + 1)), intDist (D (h ω)).toExtMetric (buf 0 1) x y < ∞ := by
    refine (ae_ball_iff hS).2 fun z₁ _ => (ae_ball_iff hS).2 fun z₂ _ => ae_all_iff.2 fun n => ?_
    by_cases hc : Metric.closedBall z₁ (1 / ((n : ℝ) + 1)) ⊆ buf 0 1 ∧ Metric.closedBall z₂ (1 / ((n : ℝ) + 1)) ⊆ buf 0 1 ∧ Disjoint (Metric.closedBall z₁ (1 / ((n : ℝ) + 1))) (Metric.closedBall z₂ (1 / ((n : ℝ) + 1)))
    · filter_upwards [Nzr.ae_exists_balls P h hD hh (U := U) (Mix.isConnected_buf hd) (by positivity) (by positivity) hc.1 hc.2.1 hc.2.2] with ω hω _ _ _ using hω
    · exact Eventually.of_forall fun ω h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc
  filter_upwards [key] with ω hω x hx y hy ρ hρ
  rcases eq_or_ne x y with rfl | hxy
  · refine ((iInf₂_le x fun i => by simpa using hρ.le).trans (iInf₂_le x fun i => by simpa using hρ.le)).trans_lt ?_
    rw [intDist_self hx]; exact ENNReal.zero_lt_top
  have hO : ∀ x ∈ buf (0 : Space d) 1, ∃ r > 0, Metric.closedBall x r ⊆ obox x ρ ∩ buf 0 1 := fun x hx =>
    Metric.nhds_basis_closedBall.mem_iff.1 (((HigherDimLFPP.DGZ.isOpen_obox x ρ).inter (isOpen_buf 0 1)).mem_nhds ⟨fun i => by simpa using hρ, hx⟩)
  obtain ⟨r₁, hr₁, h1⟩ := hO x hx
  obtain ⟨r₂, hr₂, h2⟩ := hO y hy
  have hdp : 0 < dist x y := dist_pos.2 hxy
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < min (min r₁ r₂) (dist x y / 2) / 2 by positivity)
  set s := 1 / ((n : ℝ) + 1)
  have hs : 0 < s := by positivity
  have hsm : 2 * s < min (min r₁ r₂) (dist x y / 2) := by linarith
  have e1 : 2 * s < r₁ := hsm.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have e2 : 2 * s < r₂ := hsm.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have e3 : 2 * s < dist x y / 2 := hsm.trans_le (min_le_right _ _)
  obtain ⟨z₁, hz₁S, hz₁⟩ := hSd.exists_dist_lt x hs
  obtain ⟨z₂, hz₂S, hz₂⟩ := hSd.exists_dist_lt y hs
  have b1 : ∀ {x z u : Space d}, dist x z < s → u ∈ Metric.closedBall z s → dist u x < 2 * s := fun {x z u} h1 h2 => by
    have := dist_triangle u z x; rw [Metric.mem_closedBall] at h2; rw [dist_comm] at h1; linarith
  have c1 : Metric.closedBall z₁ s ⊆ obox x ρ ∩ buf 0 1 := fun u hu => h1 (Metric.mem_closedBall.2 ((b1 hz₁ hu).le.trans e1.le))
  have c2 : Metric.closedBall z₂ s ⊆ obox y ρ ∩ buf 0 1 := fun u hu => h2 (Metric.mem_closedBall.2 ((b1 hz₂ hu).le.trans e2.le))
  obtain ⟨u, hu, v, hv, huv⟩ := hω z₁ hz₁S z₂ hz₂S n (c1.trans inter_subset_right) (c2.trans inter_subset_right) (disjoint_left.2 fun u hu hv => by
    have h3 := b1 hz₁ hu; have h4 := b1 hz₂ hv; have h5 := dist_triangle x u y; rw [dist_comm x u] at h5; linarith)
  exact ((iInf₂_le u fun i => ((c1 hu).1 i).le).trans (iInf₂_le v fun i => ((c2 hv).1 i).le)).trans_lt huv

/-! ### The crossing cost of `D` -/

/-- an lsc metric has a positive distance between `|x| = 1` and `|x| = 2` -/
theorem crs_shl_pos (D : LSCMetric (Space d)) : 0 < crs D.toExtMetric (shl 0 1) := by
  have hc : ∀ r, IsCompact (lsph (0 : Space d) r) := fun r => (isCompact_cbox _ _).diff (HigherDimLFPP.DGZ.isOpen_obox _ _)
  rcases (lsph (0 : Space d) 1 ×ˢ lsph (0 : Space d) 2).eq_empty_or_nonempty with he | hne
  · have h1 : crs D.toExtMetric (shl 0 1) = ∞ := by
      rw [crs_shl]
      rcases prod_eq_empty_iff.1 he with h | h <;> simp [intSetDist, h]
    rw [h1]; exact ENNReal.zero_lt_top
  obtain ⟨p, hp, hm⟩ := (D.2.2.lowerSemicontinuousOn _).exists_isMinOn hne ((hc 1).prod (hc 2))
  have hp0 : p.1 ≠ p.2 := fun h => by
    exact hp.2.2 (h ▸ fun i => (hp.1.1 i).trans_lt (by norm_num))
  have h0 : 0 < D.toExtMetric (p.1, p.2) := pos_iff_ne_zero.2 fun h => hp0 ((D.toExtMetric.eq_zero_iff _ _).1 h)
  refine h0.trans_le ?_
  rw [crs_shl]
  exact le_iInf₂ fun x hx => le_iInf₂ fun y hy => (hm (show (x, y) ∈ _ from ⟨hx, hy⟩)).trans (LQGMetric.MetricGeometry.edist_le_internalEDist _ _ _)

/-! ### One constant -/

theorem ae_reg {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, Reg (D (h ω)).toExtMetric := by
  filter_upwards [Nzr.ae_continuous_val P h hD hh, ST.ae_isLength hD P h hh] with ω h1 h2
  exact Reg.of_curves _ h2 fun _ _ _ hP _ => h1.comp_continuousOn hP.2

/-- An almost surely finite random variable is bounded with probability near 1. -/
theorem exists_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ≥0∞} (hX : AEMeasurable X P) (hf : ∀ᵐ ω ∂P, X ω < ∞) {p : ℝ≥0∞} (hp : 0 < p) : ∃ N : ℕ, P {ω | ¬ X ω ≤ N} ≤ p := by
  have h1 : Tendsto (fun N : ℕ => P {ω | ¬ X ω ≤ N}) atTop (𝓝 (P (⋂ N : ℕ, {ω | ¬ X ω ≤ N}))) := by
    refine tendsto_measure_iInter_atTop (fun N => (nullMeasurableSet_le hX aemeasurable_const).compl) (fun N M hNM ω hω h => hω (h.trans (by exact_mod_cast hNM))) ⟨0, measure_ne_top _ _⟩
  have h2 : P (⋂ N : ℕ, {ω | ¬ X ω ≤ N}) = 0 := by
    refine measure_mono_null (t := {ω | ¬ X ω < ∞}) (fun ω hω h => ?_) (ae_iff.1 hf)
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (ne_of_lt h)
    exact mem_iInter.1 hω N hN.le
  rw [h2] at h1
  exact (h1.eventually (ge_mem_nhds hp)).exists

/-- contact of `D` on `A_1(0)` has probability near 1 for large constants -/
def Ctc (D : Distribution d → LSCMetric (Space d)) : Prop := ∀ p : ℝ, 0 < p → ∃ K : ℝ, normLGFLaw d {g | ¬ Contact (D g).toExtMetric 0 1 K} ≤ ENNReal.ofReal p

theorem exists_gd (hd : 2 ≤ d) {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) (hc : Ctc D) {p : ℝ} (hp : 0 < p) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P → P {ω | ¬ Gd (D (h ω)).toExtMetric A} ≤ ENNReal.ofReal p := by
  have H := HigherDimLQGMetric.normLGFLaw_spec d hd
  have := H.1
  have hh : IsNormalizedLGF (fun g : Distribution d => g) (normLGFLaw d) := H.2.1
  have hR : ∀ᵐ g ∂(normLGFLaw d), Reg (D g).toExtMetric := ae_reg hD _ (fun g : Distribution d => g) hh
  have hDm : AEMeasurable D (normLGFLaw d) := (measurable_metric hD).aemeasurable
  let T := (finite_solidCtr d).toFinset
  let s : Distribution d → ℝ≥0∞ := fun g => ∑ w ∈ T, ∑ w' ∈ T, intSetDist (D g).toExtMetric (buf 0 1) (cbox w (1 / 32)) (cbox w' (1 / 32))
  let X : Distribution d → ℝ≥0∞ := fun g => (crs (D g).toExtMetric (shl 0 1))⁻¹ + s g
  have hsm : AEMeasurable s (normLGFLaw d) := Finset.aemeasurable_fun_sum _ fun w _ => Finset.aemeasurable_fun_sum _ fun w' _ => aemeasurable_buf hDm hR (isCompact_cbox _ _).isClosed (isCompact_cbox _ _).isClosed
  have hXm : AEMeasurable X (normLGFLaw d) := (aemeasurable_crs hDm (isCompact_shl 0 1)).inv.add hsm
  have hctr : ∀ w ∈ solidCtr d, w ∈ buf (0 : Space d) 1 := fun w hw => hw.2 fun i => by simp
  have hXf : ∀ᵐ g ∂(normLGFLaw d), X g < ∞ := by
    filter_upwards [ae_fin hd hD _ (fun g : Distribution d => g) hh] with g hg
    refine ENNReal.add_lt_top.2 ⟨ENNReal.inv_lt_top.2 (crs_shl_pos _), ENNReal.sum_lt_top.2 fun w hw => ENNReal.sum_lt_top.2 fun w' hw' => hg _ (hctr w ?_) _ (hctr w' ?_) _ (by norm_num)⟩
    · simpa [T] using hw
    · simpa [T] using hw'
  obtain ⟨N, hN⟩ := exists_tail hXm hXf (p := ENNReal.ofReal (p / 2)) (ENNReal.ofReal_pos.2 (by linarith))
  obtain ⟨K, hK⟩ := hc (p / 2) (by linarith)
  let A : ℝ := max 1 (max N K)
  have hA1 : 1 ≤ A := le_max_left _ _
  have hAN : (N : ℝ≥0∞) ≤ ENNReal.ofReal A := by rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨A, hA1, fun P _ h hh' => ?_⟩
  have hsub : ∀ᵐ g ∂(normLGFLaw d), ¬ Gd (D g).toExtMetric A → g ∈ {g | ¬ X g ≤ N} ∪ {g | ¬ Contact (D g).toExtMetric 0 1 K} := by
    filter_upwards [Nzr.ae_continuous_val _ (fun g : Distribution d => g) hD hh] with g hg hG
    by_contra hn
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hn
    obtain ⟨h1, h2⟩ := hn
    refine hG ?_
    have h3 : X g ≤ ENNReal.ofReal A := h1.trans hAN
    have hsol : ∀ w ∈ solidCtr d, ∀ w' ∈ solidCtr d, intSetDist (D g).toExtMetric (buf 0 1) (cbox w (1 / 32)) (cbox w' (1 / 32)) ≤ ENNReal.ofReal A := fun w hw w' hw' =>
      ((Finset.single_le_sum (f := fun w' => intSetDist (D g).toExtMetric (buf 0 1) (cbox w (1 / 32)) (cbox w' (1 / 32))) (fun _ _ => zero_le) (show w' ∈ T by simpa [T] using hw')).trans
        (Finset.single_le_sum (f := fun w => ∑ w' ∈ T, intSetDist (D g).toExtMetric (buf 0 1) (cbox w (1 / 32)) (cbox w' (1 / 32))) (fun _ _ => zero_le) (show w ∈ T by simpa [T] using hw))).trans (le_add_self.trans h3)
    have hsol' : ∀ w ∈ solidCtr d, ∀ w' ∈ solidCtr d, intSetDist (D g).toExtMetric (buf 0 1) (cbox w (1 / 16)) (cbox w' (1 / 16)) ≤ ENNReal.ofReal A := fun w hw w' hw' =>
      (intSetDist_mono_sets (fun x hx i => (hx i).trans (by norm_num)) (fun x hx i => (hx i).trans (by norm_num))).trans (hsol w hw w' hw')
    refine ⟨⟨?_, ?_, hsol', h2.mono ((le_max_right _ _).trans (le_max_right _ _))⟩, hsol⟩
    · rw [← crs_shl, ENNReal.ofReal_inv_of_pos (by linarith), ENNReal.inv_le_iff_inv_le]
      exact le_self_add.trans h3
    · rw [← crs_shl]
      obtain ⟨i1, i2⟩ := inner_solid (d := d) (by omega)
      obtain ⟨o1, o2⟩ := outer_solid (d := d) (by omega)
      exact (crs_le_of_cross (eucCont_of hg) i2 o2).trans (hsol' _ i1 _ o1)
  have hle : normLGFLaw d {g | ¬ Gd (D g).toExtMetric A} ≤ ENNReal.ofReal p := by
    refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ((add_le_add hN hK).trans (le_of_eq ?_)))
    rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]
  rw [← ST.map_eq_normLGFLaw hd hh'] at hle
  exact (Measure.le_map_apply hh'.1.measurable.aemeasurable _).trans hle

/-! ### Contact of exponential metrics -/

theorem ctc_of_exp (hd : 2 ≤ d) {ξ q : ℝ} (hξ : 0 < ξ) {ρ : PinDensity (Space d)} {D : Distribution d → LSCMetric (Space d)} (hD : IsExponentialMetric ξ q ρ D)
    (hc : ∀ᵐ g ∂(normLGFLaw d), ∀ (c : ℝ) (x y : Space d), D (addConst g c) (x, y) = ENNReal.ofReal (Real.exp (ξ * c)) * D g (x, y)) : Ctc D := by
  intro p hp
  have H := HigherDimLQGMetric.normLGFLaw_spec d hd
  have := H.1
  have hh : IsNormalizedLGF (fun g : Distribution d => g) (normLGFLaw d) := H.2.1
  have hf : AllChargeCovariance.IsWholeSpaceField (fun g : Distribution d => g) (normLGFLaw d) := (AllChargeCovariance.ST.isWholeSpaceField_iff_LGF _ _).2 hh.1
  have hn : ∀ᵐ g ∂(normLGFLaw d), StrongConfluence.Nrm.nrm ξ ρ D g = D g := by
    filter_upwards [hc] with g hω
    refine StrongConfluence.Nrm.lsc_ext fun ⟨x, y⟩ => ?_
    have h1 : D (StrongConfluence.Lfp.repin ρ g) (x, y) = _ := hω (-(g ρ.toFun)) x y
    rw [StrongConfluence.Nrm.nrm_apply, h1, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_neg, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  wlog hp1 : p ≤ 1 generalizing p
  · obtain ⟨K, hK⟩ := this 1 one_pos le_rfl
    exact ⟨K, hK.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩
  obtain ⟨K, -, hK⟩ := StrongConfluence.Suc.exists_const hd hξ hD (a := 1) (b := 2) one_pos one_lt_two (by norm_num) (p := 1 - p) (by linarith)
  refine ⟨K / 2, ?_⟩
  have h1 : normLGFLaw d {g | StrongConfluence.Tkt.ShSucc (StrongConfluence.Nrm.nrm ξ ρ D g).toExtMetric 0 1 1 2 K}ᶜ ≤ ENNReal.ofReal p := by
    rw [prob_compl_eq_one_sub₀ (StrongConfluence.Suc.nullMeasurable_field hd hD hf 0 _ 1 2 K), StrongConfluence.Suc.prob_shSucc hd hD hf 0 one_pos 1 2 K]
    refine (tsub_le_tsub_left (hK K le_rfl) 1).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith), sub_sub_cancel]
  refine (measure_mono_ae ?_).trans h1
  filter_upwards [hn] with g e hg h2
  rw [mem_ofPred_eq, e] at h2
  exact hg (Shl.contact_of_shSucc one_pos h2)

end AlmostSureLFPP.Bct
