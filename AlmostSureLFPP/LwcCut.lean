import AlmostSureLFPP.LwcPair
import AlmostSureLFPP.AtmLimit
import AlmostSureLFPP.AtmCut
import AlmostSureLFPP.CncMain
import AlmostSureLFPP.LimDet

/-!
# Step C5 (`Lwc`), part 9: a path under the micro-noise

`micro_cut`: a path of length `< t` for `e^{ψφ}` from `z` to `w` is cut into at most `J + 1` pieces, with jumps of size `O(1/r)` between them, so that with probability `≥ 1/2` the sum of the distances of the ends of the pieces for `e^{ψ(φ + N(r·))}` is at most `C_σ t`, `C_σ = 2e^{ψ²σ²/2}`.
(J11a cuts out the cubes of size `1/r` with much mass; J10 for the rest.)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set PositiveQMetric NonposCharge NonposCharge.Proofs AlmostSureLFPP.Skel
open HigherDimLQGMetric (lfppLen IsPiecewiseC1Path)
open HigherDimLFPP.DGZ (cbox)
open scoped ENNReal

namespace AlmostSureLFPP.Lwc
variable {d : ℕ}

theorem dil_gauss {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → C(Space d, ℝ)} (h : IsCGauss P N) (r : ℝ) : IsCGauss P fun ω => dil r (N ω) :=
  ⟨(measurable_dil r).comp h.measurable, h.gaussian.comp_right fun x : Space d => r • x, fun x => h.centered (r • x)⟩

theorem mem_dil {x y : Space d} {r A : ℝ} (hr : 0 < r) (h : y ∉ cbox x (A / r)) : r • y ∉ cbox (r • x) A := fun h' => h fun i => by
  have h1 := h' i
  rw [le_div_iff₀ hr]
  have e : (r • y : Space d) i - (r • x : Space d) i = r * (y i - x i) := by simp [mul_sub]
  rw [e, abs_mul, abs_of_pos hr] at h1
  linarith

/-- the length measure for the field `φ + v` -/
theorem wTime_add {ψ : ℝ} {φ v : C(Space d, ℝ)} {Q : ℝ → Space d} (hQ : ContinuousOn Q (Icc 0 1)) {S : Set ℝ} (hS : MeasurableSet S) :
    wTime ψ (φ + v : C(Space d, ℝ)) Q S = ∫⁻ t in S, ENNReal.ofReal (Real.exp (ψ * v (Q t))) ∂wTime ψ φ Q := by
  have hQm : AEMeasurable Q (volume.restrict (Icc 0 1)) := hQ.aemeasurable measurableSet_Icc
  have hw : AEMeasurable (fun t => ENNReal.ofReal (Real.exp (ψ * φ (Q t)) * ‖deriv Q t‖)) (volume.restrict (Icc 0 1)) :=
    (((Real.continuous_exp.comp (φ.continuous.const_mul ψ)).measurable.comp_aemeasurable hQm).mul (measurable_deriv Q).norm.aemeasurable).ennreal_ofReal
  have hv : AEMeasurable (fun t => ENNReal.ofReal (Real.exp (ψ * v (Q t)))) (volume.restrict (Icc 0 1)) :=
    ((Real.continuous_exp.comp (v.continuous.const_mul ψ)).measurable.comp_aemeasurable hQm).ennreal_ofReal
  have h1 : ((volume.restrict (Icc (0 : ℝ) 1)).restrict S) ≪ volume.restrict (Icc 0 1) := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  rw [wTime, withDensity_apply _ hS, wTime, restrict_withDensity hS, lintegral_withDensity_eq_lintegral_mul₀ (hw.mono_ac h1) (hv.mono_ac h1)]
  refine lintegral_congr fun t => ?_
  simp only [Pi.mul_apply, ContinuousMap.add_apply]
  rw [← ENNReal.ofReal_mul (by positivity), mul_add, Real.exp_add]
  congr 1; ring

theorem sup_le_of_cbox {x y z : Space d} {ρ : ℝ} (hρ : 0 ≤ ρ) (h1 : y ∈ cbox x ρ) (h2 : z ∈ cbox x ρ) : Ort.sup y z ≤ 2 * ρ := by
  have k1 := (Ort.mem_cbox_iff hρ).1 h1
  have k2 := (Ort.mem_cbox_iff hρ).1 h2
  have := Ort.sup_triangle z x y
  rw [Ort.sup_comm y x] at this
  linarith

/-- **the cuts as a sequence** `0 = a_0 ≤ b_0 ≤ a_1 ≤ b_1 ≤ … ≤ b_J = 1` -/
theorem cut_seq {P : ℝ → Space d} (hP : ContinuousOn P (Icc 0 1)) {μ : Measure ℝ} (hμ : NullSingletonClass μ) (h1 : μ (Icc 0 1) ≤ 1) {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η) {J : ℕ} (hJ : 1 / η ≤ J) :
    ∃ (a b : ℕ → ℝ) (R : Set ℝ), a 0 = 0 ∧ b J = 1 ∧ (∀ j, 0 ≤ a j ∧ a j ≤ b j ∧ b j ≤ a (j + 1) ∧ b j ≤ 1 ∧ Ort.sup (P (b j)) (P (a (j + 1))) ≤ 2 * ρ) ∧ MeasurableSet R ∧ R ⊆ Icc 0 1 ∧ (∀ j, Icc (a j) (b j) ⊆ R) ∧
      ∀ x, μ (R ∩ P ⁻¹' cbox x ρ) ≤ ENNReal.ofReal η := by
  obtain ⟨N, s, t, hN, h2, h3, h4⟩ := Atm.main_a P 0 1 zero_le_one hP μ hμ h1 ρ η hρ hη
  have hNJ : N ≤ J := by
    have : (N : ℝ) ≤ 1 / η := (le_div_iff₀ hη).2 hN
    exact_mod_cast this.trans hJ
  set a : ℕ → ℝ := fun j => j.casesOn 0 fun j => if h : j < N then t ⟨j, h⟩ else 1 with ha
  set b : ℕ → ℝ := fun j => if h : j < N then s ⟨j, h⟩ else 1 with hb
  have aS : ∀ j, a (j + 1) = if h : j < N then t ⟨j, h⟩ else 1 := fun j => rfl
  have bS : ∀ j, b j = if h : j < N then s ⟨j, h⟩ else 1 := fun j => rfl
  have k0 : ∀ j, 0 ≤ a j ∧ a j ≤ 1 := fun j => by
    cases j with
    | zero => exact ⟨le_rfl, zero_le_one⟩
    | succ j =>
      rw [aS]; split_ifs with h
      · exact ⟨(h2 _).1.trans (h2 _).2.1, (h2 _).2.2.1⟩
      · exact ⟨zero_le_one, le_rfl⟩
  have k1 : ∀ j, a j ≤ b j := fun j => by
    rw [bS]; split_ifs with h
    · cases j with
      | zero => exact (h2 _).1
      | succ j => rw [aS, dite_eq_left (by omega : j < N)]; exact h3 _ _ (Fin.mk_lt_mk.2 (Nat.lt_succ_self j))
    · exact (k0 j).2
  have k2 : ∀ (i : Fin N) j, i.1 < j → t i ≤ a j := fun i j hij => by
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [aS]; split_ifs with h
    · rcases (Nat.lt_succ_iff.1 hij).eq_or_lt with e | e
      · exact (congrArg t (Fin.ext e)).le
      · exact (h3 i ⟨j, h⟩ e).trans (h2 _).2.1
    · exact (h2 i).2.2.1
  have k3 : ∀ (i : Fin N) j, j ≤ i.1 → b j ≤ s i := fun i j hij => by
    rw [bS, dite_eq_left (hij.trans_lt i.2)]
    rcases hij.eq_or_lt with e | e
    · exact (congrArg s (Fin.ext e)).le
    · exact (h2 _).2.1.trans (h3 ⟨j, _⟩ i e)
  refine ⟨a, b, Icc 0 1 ∩ ⋂ i, (Ioo (s i) (t i))ᶜ, rfl, by rw [bS, dite_eq_right hNJ.not_gt], fun j => ⟨(k0 j).1, k1 j, ?_, ?_, ?_⟩, measurableSet_Icc.inter (MeasurableSet.iInter fun i => measurableSet_Ioo.compl), inter_subset_left, fun j τ hτ => ⟨?_, ?_⟩, fun x => ?_⟩
  · rw [aS, bS]; split_ifs with h
    · exact (h2 _).2.1
    · exact le_rfl
  · rw [bS]; split_ifs with h
    · exact (h2 _).2.1.trans (h2 _).2.2.1
    · exact le_rfl
  · rw [aS, bS]; split_ifs with h
    · obtain ⟨x, hx, hx'⟩ := (h2 ⟨j, h⟩).2.2.2
      exact sup_le_of_cbox hρ.le hx hx'
    · have : Ort.sup (P 1) (P 1) = 0 := by simp only [Ort.sup, sub_self]; exact norm_zero
      rw [this]; positivity
  · refine ⟨(k0 j).1.trans hτ.1, hτ.2.trans ?_⟩
    rw [bS]; split_ifs with h
    · exact (h2 _).2.1.trans (h2 _).2.2.1
    · exact le_rfl
  · refine mem_iInter.2 fun i hi => ?_
    rcases lt_or_ge i.1 j with h | h
    · exact absurd (hτ.1.trans_lt hi.2) (k2 i j h).not_gt
    · exact absurd (hi.1.trans_le hτ.2) (k3 i j h).not_gt
  · refine (measure_mono fun τ hτ => ?_).trans (h4 x)
    exact ⟨hτ.1.1, fun i => mem_iInter.1 hτ.1.2 i, hτ.2⟩

/-- the pieces are disjoint up to their ends -/
theorem sum_pieces {μ : Measure ℝ} [NullSingletonClass μ] {a b : ℕ → ℝ} (hab : ∀ j, a j ≤ b j ∧ b j ≤ a (j + 1)) {R : Set ℝ} (hR : ∀ j, Icc (a j) (b j) ⊆ R) (J : ℕ) : ∑ j ∈ Finset.range J, μ (Icc (a j) (b j)) ≤ μ R := by
  have hm : Monotone a := monotone_nat_of_le_succ fun j => (hab j).1.trans (hab j).2
  have h1 : ∀ i j, i < j → Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)) := fun i j hij => disjoint_left.2 fun τ h1 h2 => by
    linarith [h1.2, h2.1, (hab i).2, hm (Nat.succ_le_of_lt hij)]
  calc _ = ∑ j ∈ Finset.range J, μ (Ioo (a j) (b j)) := Finset.sum_congr rfl fun j _ => (measure_congr Ioo_ae_eq_Icc).symm
    _ = μ (⋃ j ∈ Finset.range J, Ioo (a j) (b j)) := (measure_biUnion_finset (fun i _ j _ hij => (lt_or_gt_of_ne hij).elim (h1 i j) fun h => (h1 j i h).symm) fun _ _ => measurableSet_Ioo).symm
    _ ≤ μ R := measure_mono (iUnion₂_subset fun j _ => Ioo_subset_Icc_self.trans (hR j))

theorem exists_path {ψ : ℝ} {φ : C(Space d, ℝ)} {z w : Space d} {t : ℝ≥0∞} (h : lfppDist ψ φ (z, w) < t) : ∃ P : ℝ → Space d, IsPiecewiseC1Path P z w ∧ lfppLen ψ φ P < t := by
  obtain ⟨P, hP⟩ := iInf_lt_iff.1 h
  exact ⟨P.1, P.2.1, hP⟩

/-- **a path under the micro-noise** -/
theorem micro_cut {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {N : Ω → C(Space d, ℝ)} {σ : ℝ} (hN : Micro Q N σ) (ψ : ℝ) : ∃ (A : ℝ) (J : ℕ), 0 < A ∧ ∀ (r : ℝ), 0 < r → ∀ (φ : C(Space d, ℝ)) (t : ℝ), 0 < t → ∀ z w : Space d, lfppDist ψ φ (z, w) < ENNReal.ofReal t →
    ∃ (x y : ℕ → Space d) (G : Set Ω), MeasurableSet G ∧ 2⁻¹ ≤ Q G ∧ x 0 = z ∧ y J = w ∧ (∀ j, Ort.sup (y j) (x (j + 1)) ≤ 2 * (A / r)) ∧
      ∀ ω ∈ G, ∑ j ∈ Finset.range (J + 1), pathMet ψ (φ + dil r (N ω)) (x j, y j) ≤ ENNReal.ofReal (2 * Real.exp (ψ ^ 2 * σ ^ 2 / 2) * t) := by
  obtain ⟨C, hC, H⟩ := Cnc.main ψ σ
  set η := 1 / (4 * C) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨A, hA, hdec⟩ := hN.decay η hη0
  obtain ⟨J, hJ⟩ := exists_nat_ge (1 / η)
  refine ⟨A, J, hA, fun r hr φ t ht z w hzw => ?_⟩
  obtain ⟨P, hP, hPl⟩ := exists_path hzw
  have hPc : ContinuousOn P (Icc 0 1) := hP.continuousOn
  set T := ENNReal.ofReal t with hT
  have hT0 : T ≠ 0 := (ENNReal.ofReal_pos.2 ht).ne'
  have hTt : T ≠ ∞ := ENNReal.ofReal_ne_top
  set μ := wTime ψ φ P with hμ
  have hμ1 : μ univ < T := by rw [hμ, wTime_univ]; exact hPl
  have hμ0 := Atm.wTime_nullSingleton ψ φ P
  have hns : NullSingletonClass (T⁻¹ • μ) := ⟨fun x => by rw [Measure.smul_apply, hμ0.measure_singleton, smul_zero]⟩
  have hle : (T⁻¹ • μ) univ ≤ 1 := by
    rw [Measure.smul_apply, smul_eq_mul, mul_comm, ← div_eq_mul_inv]; exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact hμ1.le)
  obtain ⟨a, b, R, a0, bJ, hab, hR, hR1, hRI, hRm⟩ := cut_seq hPc hns ((measure_mono (subset_univ _)).trans hle) (div_pos hA hr) hη0 hJ
  have hPm : AEMeasurable P (μ.restrict R) := (hPc.aemeasurable measurableSet_Icc).mono_ac ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans (withDensity_absolutelyContinuous _ _))
  have hPm' : AEMeasurable P (T⁻¹ • μ.restrict R) := hPm.mono_ac Measure.smul_absolutelyContinuous
  set m := (T⁻¹ • μ.restrict R).map P with hm
  have m1 : m univ ≤ 1 := by
    rw [hm, Measure.map_apply_of_aemeasurable hPm' MeasurableSet.univ, preimage_univ]
    refine le_trans ?_ hle
    simp only [Measure.smul_apply, smul_eq_mul]
    gcongr
    exact Measure.restrict_le_self
  have m2 : ∀ x, m (cbox x (A / r)) ≤ ENNReal.ofReal η := fun x => by
    rw [hm, Measure.map_apply_of_aemeasurable hPm' (HigherDimLFPP.DGZ.isClosed_cbox _ _).measurableSet, ← Measure.restrict_smul, Measure.restrict_apply' hR, inter_comm]
    exact hRm x
  have hV := dil_gauss hN.gauss r
  have v1 : ∀ x, ∫ ω, dil r (N ω) x ^ 2 ∂Q ≤ σ ^ 2 := fun x => hN.var (r • x)
  have v2 : ∀ x y, y ∉ cbox x (A / r) → |∫ ω, dil r (N ω) x * dil r (N ω) y ∂Q| ≤ η := fun x y hxy => hdec _ _ (mem_dil hr hxy)
  have h1 := H Q (fun ω => dil r (N ω)) hV v1 (A / r) η η hη0.le hη0.le v2 m m1 m2
  have hmeas : Measurable fun ω => ∫⁻ x, ENNReal.ofReal (Real.exp (ψ * dil r (N ω) x)) ∂m := (Cnc.hyp hV v1 v2 m1 m2).meas_eMass ψ
  refine ⟨fun j => P (a j), fun j => P (b j), {ω | ∫⁻ x, ENNReal.ofReal (Real.exp (ψ * dil r (N ω) x)) ∂m ≤ ENNReal.ofReal (2 * Real.exp (ψ ^ 2 * σ ^ 2 / 2))}, measurableSet_le hmeas measurable_const, ?_, (congrArg P a0).trans hP.source, (congrArg P bJ).trans hP.target, fun j => (hab j).2.2.2.2, fun ω hω => ?_⟩
  · have e : C * (η + η) = 1 / 2 := by rw [hη]; field_simp; norm_num
    rw [e] at h1
    have e2 : {ω | ∫⁻ x, ENNReal.ofReal (Real.exp (ψ * dil r (N ω) x)) ∂m ≤ ENNReal.ofReal (2 * Real.exp (ψ ^ 2 * σ ^ 2 / 2))} = {ω | ENNReal.ofReal (2 * Real.exp (ψ ^ 2 * σ ^ 2 / 2)) < ∫⁻ x, ENNReal.ofReal (Real.exp (ψ * dil r (N ω) x)) ∂m}ᶜ := by ext ω; simp
    have e3 : ENNReal.ofReal (1 / 2) = 2⁻¹ := by rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp
    rw [e2, prob_compl_eq_one_sub (measurableSet_lt measurable_const hmeas)]
    rw [e3] at h1
    calc (2⁻¹ : ℝ≥0∞) = 1 - 2⁻¹ := ENNReal.one_sub_inv_two.symm
      _ ≤ _ := tsub_le_tsub_left h1 1
  · have hns' := Atm.wTime_nullSingleton ψ (φ + dil r (N ω) : C(Space d, ℝ)) P
    calc ∑ j ∈ Finset.range (J + 1), pathMet ψ (φ + dil r (N ω)) (P (a j), P (b j)) ≤ ∑ j ∈ Finset.range (J + 1), wTime ψ (φ + dil r (N ω) : C(Space d, ℝ)) P (Icc (a j) (b j)) := Finset.sum_le_sum fun j _ => by
          refine le_trans ?_ (Atm.intDist_le_wTime hP (mapsTo_univ _ _) (hab j).1 (hab j).2.1 (hab j).2.2.2.1)
          exact (Lim.intDist_univ (pathMet_isLocallyRegular ψ _).isLength _ _).ge
      _ ≤ wTime ψ (φ + dil r (N ω) : C(Space d, ℝ)) P R := sum_pieces (fun j => ⟨(hab j).2.1, (hab j).2.2.1⟩) hRI _
      _ = ∫⁻ τ, ENNReal.ofReal (Real.exp (ψ * dil r (N ω) (P τ))) ∂μ.restrict R := wTime_add hPc hR
      _ = T * ∫⁻ x, ENNReal.ofReal (Real.exp (ψ * dil r (N ω) x)) ∂m := by
          have hf : Measurable fun x => ENNReal.ofReal (Real.exp (ψ * dil r (N ω) x)) := (Real.continuous_exp.comp ((dil r (N ω)).continuous.const_mul ψ)).measurable.ennreal_ofReal
          rw [hm, lintegral_map' hf.aemeasurable hPm', lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel hT0 hTt, one_mul]
      _ ≤ T * ENNReal.ofReal (2 * Real.exp (ψ ^ 2 * σ ^ 2 / 2)) := by gcongr; exact hω
      _ = _ := by rw [hT, ← ENNReal.ofReal_mul ht.le, mul_comm]

end AlmostSureLFPP.Lwc
