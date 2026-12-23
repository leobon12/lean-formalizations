import NonposCharge.Defs.S02

/-!
# Lemma 2.23 (`lem:lip`): Lipschitz constants

`abs_shifted_sub_shifted_le` is Cauchy-Schwarz with `‖k_{s,t,x}‖² = (t-s) log 2`; `weightedSetDistanceIn_le_of_abs_le` compares the
distances of two sets for two fields at uniform distance `M`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- `‖k_{s,t,x}‖ = √((t-s) log 2)`, also for `s = t`. -/
theorem norm_bandKer (K : NoiseKernel d) {s t : ℝ} (hst : s ≤ t) (x : Space d) :
    ‖bandKer K s t x‖ = Real.sqrt ((t - s) * Real.log 2) := by
  have h2 : (0 : ℝ) < 2 := two_pos
  have h := HigherDimLFPP.norm_bandVec_sq K.2 (Real.rpow_pos_of_pos h2 (-t))
    (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hst)) x
  rw [← Real.rpow_sub h2, Real.log_rpow h2, show -s - -t = t - s by ring] at h
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

theorem abs_shifted_sub_shifted_le [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (S : Setup K P) {s t : ℝ} (hst : s ≤ t) (v v' : WhiteNoiseIndex d) (ω : Ω) (x : Space d) :
    |S.shifted v s t x ω - S.shifted v' s t x ω| ≤ Real.sqrt ((t - s) * Real.log 2) * ‖v - v'‖ := by
  have h : S.shifted v s t x ω - S.shifted v' s t x ω = ⟪v - v', bandKer K s t x⟫ := by
    rw [Setup.shifted, Setup.shifted, inner_sub_left]; ring
  rw [h, ← norm_bandKer K hst x, mul_comm]
  exact abs_real_inner_le_norm _ _

theorem shifted_zero [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (S : Setup K P) (s t : ℝ) (x : Space d) (ω : Ω) : S.shifted 0 s t x ω = S.H s t x ω := by
  rw [Setup.shifted, inner_zero_left, add_zero]

/-- If `|f - g| ≤ M` on `U`, then `len_f(P) ≤ e^{ξM} len_g(P)` for every path `P` in `U`. -/
theorem weightedLength_le_of_abs_le {ξ : ℝ} (hξ : 0 ≤ ξ) {f g : Space d → ℝ} {U : Set (Space d)} {M : ℝ}
    (h : ∀ x ∈ U, |f x - g x| ≤ M) {γ : ℝ → Space d} (hγ : MapsTo γ (Icc 0 1) U) :
    weightedLength ξ f γ ≤ ENNReal.ofReal (Real.exp (ξ * M)) * weightedLength ξ g γ := by
  unfold PositiveQMetric.weightedLength HigherDimLQGMetric.lfppLen
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun t ht => ?_))
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _))
  have h1 := (abs_le.1 (h _ (hγ ht))).2
  nlinarith

/-- If `|f - g| ≤ M` on `U`, then `D_f(A,B;U) ≤ e^{ξM} D_g(A,B;U)`, for all sets `A, B, U` and with infinite values allowed. -/
theorem weightedSetDistanceIn_le_of_abs_le {ξ : ℝ} (hξ : 0 ≤ ξ) {f g : Space d → ℝ} {U : Set (Space d)} {M : ℝ}
    (h : ∀ x ∈ U, |f x - g x| ≤ M) (A B : Set (Space d)) :
    weightedSetDistanceIn ξ f U A B ≤ ENNReal.ofReal (Real.exp (ξ * M)) * weightedSetDistanceIn ξ g U A B := by
  have h0 := (ENNReal.ofReal_pos.2 (Real.exp_pos (ξ * M))).ne'
  unfold weightedSetDistanceIn weightedDistanceIn HigherDimLQGMetric.fieldDistIn
  simp only [ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  exact iInf_mono fun _ => iInf_mono fun γ => weightedLength_le_of_abs_le hξ h γ.2.2

/-- `|log a - log b| ≤ c` for `a, b ∈ (0,∞)` with `a ≤ e^c b` and `b ≤ e^c a`. -/
theorem abs_log_toReal_sub_le {a b : ℝ≥0∞} (ha : 0 < a) (ha' : a < ∞) (hb : 0 < b) (hb' : b < ∞) {c : ℝ}
    (h : a ≤ ENNReal.ofReal (Real.exp c) * b) (h' : b ≤ ENNReal.ofReal (Real.exp c) * a) :
    |Real.log a.toReal - Real.log b.toReal| ≤ c := by
  have key : ∀ {a b : ℝ≥0∞}, 0 < a → a < ∞ → 0 < b → b < ∞ → a ≤ ENNReal.ofReal (Real.exp c) * b →
      Real.log a.toReal ≤ c + Real.log b.toReal := fun {a b} ha ha' hb hb' h => by
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb'.ne) h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos c).le] at h1
    have h2 := Real.log_le_log (ENNReal.toReal_pos ha.ne' ha'.ne) h1
    rwa [Real.log_mul (Real.exp_pos c).ne' (ENNReal.toReal_pos hb.ne' hb'.ne).ne', Real.log_exp] at h2
  have h1 := key ha ha' hb hb' h
  have h2 := key hb hb' ha ha' h'
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Lemma 2.23** (`lem:lip`). -/
theorem lipschitz_constants (hd : 3 ≤ d) [NeZero d] {K : NoiseKernel d} {ξ : ℝ} (hξ : 0 < ξ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) :
    (∀ {s t : ℝ}, s ≤ t → ∀ (v : WhiteNoiseIndex d) (ω : Ω) (x : Space d),
      |S.shifted v s t x ω - S.H s t x ω| ≤ Real.sqrt ((t - s) * Real.log 2) * ‖v‖) ∧
    ∀ (t : ℝ≥0) (U A B : Set (Space d)),
      let D : WhiteNoiseIndex d → Ω → ℝ≥0∞ := fun v ω => weightedSetDistanceIn ξ (fun x => S.shifted v 0 t x ω) U A B
      (∀ ω, 0 < weightedSetDistanceIn ξ (S.sharp t ω) U A B → weightedSetDistanceIn ξ (S.sharp t ω) U A B < ∞ →
        ∀ v v' : WhiteNoiseIndex d, 0 < D v ω ∧ D v ω < ∞ ∧
          |Real.log (D v ω).toReal - Real.log (D v' ω).toReal| ≤ ξ * Real.sqrt (t * Real.log 2) * ‖v - v'‖) ∧
      ((∀ᵐ ω ∂P, 0 < weightedSetDistanceIn ξ (S.sharp t ω) U A B ∧ weightedSetDistanceIn ξ (S.sharp t ω) U A B < ∞) →
        LipschitzInNoise P (fun v ω => Real.log (D v ω).toReal) (ξ * Real.sqrt (t * Real.log 2))) := by
  refine ⟨fun {s t} hst v ω x => ?_, fun t U A B => ?_⟩
  · simpa only [shifted_zero, sub_zero] using abs_shifted_sub_shifted_le S hst v 0 ω x
  intro D
  have hD : ∀ v v' ω, D v ω ≤ ENNReal.ofReal (Real.exp (ξ * Real.sqrt (t * Real.log 2) * ‖v - v'‖)) * D v' ω := by
    intro v v' ω
    have h := weightedSetDistanceIn_le_of_abs_le hξ.le (U := U)
      (fun x _ => abs_shifted_sub_shifted_le S (s := 0) (t := t) t.2 v v' ω x) A B
    rwa [sub_zero, ← mul_assoc] at h
  have hD0 : ∀ ω, D 0 ω = weightedSetDistanceIn ξ (S.sharp t ω) U A B := fun ω => by
    simp only [D, shifted_zero]; rfl
  have main : ∀ ω, 0 < weightedSetDistanceIn ξ (S.sharp t ω) U A B → weightedSetDistanceIn ξ (S.sharp t ω) U A B < ∞ →
      ∀ v v' : WhiteNoiseIndex d, 0 < D v ω ∧ D v ω < ∞ ∧
        |Real.log (D v ω).toReal - Real.log (D v' ω).toReal| ≤ ξ * Real.sqrt (t * Real.log 2) * ‖v - v'‖ := by
    intro ω h0 h1
    rw [← hD0] at h0 h1
    have hpos : ∀ v, 0 < D v ω := fun v => pos_iff_ne_zero.2 fun h => by
      have := hD 0 v ω
      rw [h, mul_zero] at this
      exact h0.not_ge this
    have hfin : ∀ v, D v ω < ∞ := fun v => (hD v 0 ω).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1)
    refine fun v v' => ⟨hpos v, hfin v, abs_log_toReal_sub_le (hpos v) (hfin v) (hpos v') (hfin v') (hD v v' ω) ?_⟩
    rw [norm_sub_rev]; exact hD v' v ω
  refine ⟨main, fun hae => ?_⟩
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hae)
  refine ⟨Nᶜ, hNm.compl, by rwa [compl_compl], fun ω hω v v' => ?_⟩
  have h := not_not.1 fun h => hω (hN h)
  exact (main ω h.1 h.2 v v').2.2

end NonposCharge.Proofs
