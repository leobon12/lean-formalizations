import NonposCharge.Proofs.S06MomDet
import NonposCharge.Proofs.S05CorM
import NonposCharge.Proofs.S02LipMargins
import NonposCharge.Proofs.S16PolExp

/-!
# Proposition 6.2 (`prop:moment`): the series of the chains, and the event `M_t = ∞`
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S06Mom

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-! ### The series -/

/-- `Σ_j (K₁ 2^{-(ξ(q+β)-1/20)j})^u e^{uξH_j(w)}` over all `j`. -/
def chainSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ξ K₁ u : ℝ) (w : Space d) (ω : Ω) : ℝ≥0∞ :=
  ∑' j : ℕ, ENNReal.ofReal ((K₁ * (2 : ℝ) ^ (-rate K ξ * (j : ℝ))) ^ u) * ENNReal.ofReal (Real.exp (u * ξ * S.H 0 j w ω))

theorem measurable_term {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ξ u : ℝ) (w : Space d) (j : ℕ) :
    Measurable fun ω => ENNReal.ofReal (Real.exp (u * ξ * S.H 0 j w ω)) :=
  (Real.measurable_exp.comp ((S.measurable_H j.cast_nonneg w).const_mul _)).ennreal_ofReal

theorem measurable_chainSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ξ K₁ u : ℝ) (w : Space d) :
    Measurable (chainSum S ξ K₁ u w) :=
  Measurable.ennreal_tsum fun j => (measurable_term S ξ u w j).const_mul _

theorem sum_rpow_le {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (s : Finset ℕ) (a : ℕ → ℝ≥0∞) : (∑ j ∈ s, a j) ^ u ≤ ∑ j ∈ s, a j ^ u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hu]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hu.le hu1).trans (add_le_add le_rfl ih)

theorem le_chainSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {ξ K₁ u : ℝ} (hK : 0 ≤ K₁) (hu : 0 < u) (hu1 : u ≤ 1)
    (w : Space d) (ω : Ω) (s : Finset ℕ) :
    ENNReal.ofReal (K₁ * ∑ j ∈ s, (2 : ℝ) ^ (-rate K ξ * (j : ℝ)) * Real.exp (ξ * S.H 0 j w ω)) ^ u ≤ chainSum S ξ K₁ u w ω := by
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
  refine (sum_rpow_le hu hu1 s _).trans ((Finset.sum_le_sum fun j _ => ?_).trans (ENNReal.sum_le_tsum s))
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hu.le, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [← mul_assoc, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
  congr 2; ring

/-- `E` of the series is finite, uniformly in the point: the margin `31/64` of Lemma 3.7. -/
theorem chainSum_moment (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {K₁ : ℝ} (hK : 0 < K₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (w : Space d),
      ∫⁻ ω, chainSum S ξ K₁ (4 * pPar ξ) w ω ∂P ≤ ENNReal.ofReal C := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hmar⟩ := parameter_margins hd K hξ hq
  have hu : 0 < 4 * pPar ξ := by have := pPar_pos hξ; positivity
  set u := 4 * pPar ξ with hud
  have hm := hmar u hu le_rfl
  set r : ℝ := (2 : ℝ) ^ (-(2 / 5 * u)) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hs := (summable_geometric_of_lt_one hr0.le hr1).mul_left (K₁ ^ u)
  refine ⟨K₁ ^ u * (1 - r)⁻¹, mul_pos (Real.rpow_pos_of_pos hK _) (inv_pos.2 (by linarith)), fun {Ω _ P} S w => ?_⟩
  unfold chainSum
  rw [lintegral_tsum fun j => ((measurable_term S ξ u w j).const_mul _).aemeasurable]
  refine (ENNReal.tsum_le_tsum fun j => ?_).trans_eq
    ((ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs).symm.trans (by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1]))
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_exp_band S (u * ξ) j.cast_nonneg w, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.mul_rpow hK.le (by positivity), mul_assoc, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos, hr, ← Real.rpow_mul_natCast two_pos.le]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (Real.rpow_nonneg hK.le _)
  have hj := j.cast_nonneg (α := ℝ)
  have h1 : -rate K ξ * j * u + (u * ξ) ^ 2 * (j - 0) / 2 =
      -(u * ξ * (charge K ξ + betaPar d ξ) - 1 / 2 * u ^ 2 * ξ ^ 2) * j + u / 20 * j := by unfold rate; ring
  rw [h1]
  nlinarith [mul_le_mul_of_nonneg_right hm hj, mul_nonneg hu.le hj]

/-! ### The event `M_t = ∞` -/

/-- `sup |H_t|` on `[-R,R]^d`, for real `t`. -/
def supT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (R : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) R, |S.H 0 t z ω|

theorem le_supT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {R : ℝ} (t : ℝ≥0) (ω : Ω) {x : Space d} (hx : x ∈ cbox 0 R) :
    |S.H 0 t x ω| ≤ supT S R t ω := by
  have hbox : IsCompact (HigherDimLFPP.Osc.box (0 : Space d) R) := HigherDimLFPP.Osc.isCompact_box _ _
  have hbdd : BddAbove (range fun z : HigherDimLFPP.Osc.box (0 : Space d) R => |S.H 0 t z ω|) := by
    refine ((hbox.image (S.continuous_H t.coe_nonneg ω).abs).bddAbove).mono ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨z, z.2, rfl⟩
  exact le_ciSup hbdd ⟨x, fun i => by simpa using hx i⟩

/-- (`eq:supH`) for real `t`. -/
theorem supT_moment (K : NoiseKernel d) {R u : ℝ} (hR : 0 ≤ R) (hu : 0 < u) : ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0),
      AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (u * supT S R t ω))) P ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp (u * supT S R t ω)) ∂P ≤ ENNReal.ofReal (Real.exp (C * (t + 1))) := by
  obtain ⟨C, hC, h⟩ := sharp_field_exp_sup_abs K.2 hR hu
  refine ⟨C, hC, fun {Ω _ P} S t => ?_⟩
  have hb := S.band_le (s := 0) (t := t) t.coe_nonneg
  rw [neg_zero, Real.rpow_zero] at hb
  obtain ⟨hint, hle⟩ := h S.whiteNoise (scale_pos (-(t : ℝ))) (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by simp)) hb 0
  refine ⟨hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal, ?_⟩
  change ∫⁻ ω, ENNReal.ofReal (Real.exp (u * ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) R, |S.H 0 t z ω|)) ∂P ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal (hle.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hC.le)))
  have h1 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (two_pos (α := ℝ)); linarith
  rw [one_div, Real.log_inv, Real.log_rpow two_pos]
  nlinarith [t.coe_nonneg]

/-- Step 2: the straight segment on `{M_t = ∞}`; `c, C` are the constants of the tail of `M_t`. -/
theorem top_le (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {K₁ : ℝ} (hK : 0 < K₁) {b : ℝ} (hb : 0 < b)
    (G : Geometry d) (C₀ : ℝ) (P₀ : Polynomial ℝ) (m₀ : ℕ) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) {u : ℝ} (hu : 0 < u) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} (X : MeshPoints S ξ) (Θ : Set ℝ≥0) (B : ℝ≥0 → ℝ),
      IsUpperProfile S ξ Θ K₁ B → ∀ t ∈ Θ,
        (∀ m : ℕ, m₀ ≤ m → (m : ℝ≥0) ≤ t → P {ω | ¬ X.depth ⟨G, C₀, P₀, m₀, B⟩ t ω ≤ m} ≤
          ENNReal.ofReal (C * Real.exp (-c * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2)))) →
        ∀ x ∈ cbox (0 : Space d) b, ∀ y ∈ cbox (0 : Space d) b, ∀ f : Ω → Space d → ℝ, (∀ ω z, f ω z ≤ S.H 0 t z ω) →
          ∫⁻ ω in {ω | X.depth ⟨G, C₀, P₀, m₀, B⟩ t ω = ⊤}, (weightedDistanceIn ξ (f ω) (cbox 0 b) x y / ENNReal.ofReal (B t)) ^ u ∂P ≤
            ENNReal.ofReal C' := by
  obtain ⟨c₀, hc₀, hlow⟩ := Sha.exists_le_profile hd K hξ hq
  obtain ⟨E, hE, hsup⟩ := supT_moment K hb.le (by positivity : 0 < 2 * (u * ξ))
  set γ := |chi K ξ + 1 / 100| with hγ
  set l := Real.sqrt d * (b + b) with hl
  have hl0 : 0 ≤ l := by positivity
  set Q := l * K₁ / c₀ with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set a : ℕ → ℝ := fun n => (Q * (2 : ℝ) ^ (γ * (n : ℝ))) ^ u with ha
  have ha0 : ∀ n, 0 ≤ a n := fun n => by positivity
  set A : ℝ := C + Real.exp (c * (2 * (m₀ : ℝ) ^ 2)) with hA
  have hA0 : 0 < A := by positivity
  set g : ℕ → ℝ := fun n => Real.exp (-(c / 2) * (n : ℝ) ^ 2 / Real.log ((n : ℝ) + 2)) with hg
  have hg0 : ∀ n, 0 < g n := fun n => Real.exp_pos _
  have hgg : ∀ n : ℕ, Real.exp (-c * (n : ℝ) ^ 2 / Real.log ((n : ℝ) + 2)) = g n * g n := fun n => by
    simp only [hg]; rw [← Real.exp_add]; congr 1; ring
  set τ : ℕ → ℝ := fun n => g n * a n ^ 2 * Real.exp (E * (n + 2)) + (g n)⁻¹ * (A * (g n * g n)) with hτ
  have hτ0 : ∀ n, 0 ≤ τ n := fun n => by have := hg0 n; positivity
  have hτs : Summable τ := by
    set κ := 2 * u * γ * Real.log 2 with hκ
    have h1 := (summable_exp_log (half_pos hc) ((Q ^ u) ^ 2 * Real.exp (E - κ)) (κ + E)).add (summable_exp_log (half_pos hc) A 0)
    refine h1.congr fun n => ?_
    have e1 : a n ^ 2 * Real.exp (E * (n + 2)) = Real.exp ((κ + E) * (n + 1)) * ((Q ^ u) ^ 2 * Real.exp (E - κ)) := by
      have e0 : a n = Q ^ u * Real.exp (u * γ * Real.log 2 * n) := by
        simp only [ha]
        rw [Real.mul_rpow hQ0 (by positivity), ← Real.rpow_mul two_pos.le, Real.rpow_def_of_pos two_pos]
        congr 2; ring
      rw [e0, mul_pow, ← Real.exp_nat_mul]
      have e3 : Real.exp (((2 : ℕ) : ℝ) * (u * γ * Real.log 2 * n)) * Real.exp (E * (n + 2)) = Real.exp ((κ + E) * (n + 1)) * Real.exp (E - κ) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hκ]; push_cast; ring
      calc _ = (Q ^ u) ^ 2 * (Real.exp (((2 : ℕ) : ℝ) * (u * γ * Real.log 2 * n)) * Real.exp (E * (n + 2))) := by ring
        _ = _ := by rw [e3]; ring
    have e2 : (g n)⁻¹ * (A * (g n * g n)) = A * g n := by have := (hg0 n).ne'; field_simp
    simp only [hτ]
    rw [mul_assoc (g n), e1, e2, zero_mul, Real.exp_zero, one_mul]
    simp only [hg]; ring
  refine ⟨1 + ∑' n, τ n, add_pos_of_pos_of_nonneg one_pos (tsum_nonneg hτ0), fun {Ω _ P S} X Θ B hB t ht htail x hx y hy f hf => ?_⟩
  have := S.isProbabilityMeasure
  set D : DepthParam d := ⟨G, C₀, P₀, m₀, B⟩ with hD
  set n := ⌊t⌋₊ with hn
  have hnt : (n : ℝ≥0) ≤ t := Nat.floor_le zero_le
  have hBt : 0 < B t := hB.pos t ht
  -- the lower bound of the profile
  have hBl : l / B t ≤ Q * (2 : ℝ) ^ (γ * (n : ℝ)) := by
    have hΘ : t - n ∈ Θ := by
      rcases hB.index with h | h
      · rw [h] at ht ⊢
        obtain ⟨k, rfl⟩ := ht
        exact ⟨k - n, by simp⟩
      · rw [h]; trivial
    have h1 := hlow hB _ hΘ (by rw [tsub_le_iff_left, add_comm]; exact (Nat.lt_floor_add_one t).le.trans_eq (by rw [add_comm]))
    have h2 := h1.trans (hB.sub_le t ht n hnt)
    have h3 : (2 : ℝ) ^ ((chi K ξ + 1 / 100) * (n : ℝ)) ≤ (2 : ℝ) ^ (γ * (n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right (le_abs_self _) n.cast_nonneg)
    have h4 : c₀ ≤ K₁ * (2 : ℝ) ^ (γ * (n : ℝ)) * B t := h2.trans (by gcongr)
    rw [div_le_iff₀ hBt]
    calc l = l / c₀ * c₀ := by field_simp
      _ ≤ l / c₀ * (K₁ * (2 : ℝ) ^ (γ * (n : ℝ)) * B t) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by rw [hQ]; ring
  -- the segment
  have hseg : ∀ ω, (weightedDistanceIn ξ (f ω) (cbox 0 b) x y / ENNReal.ofReal (B t)) ^ u ≤ ENNReal.ofReal (a n * Real.exp (u * ξ * supT S b t ω)) := fun ω => by
    have hyx : ‖y - x‖ ≤ l := norm_le_of_mem_cbox_S04Aco (Con.cbox_trans hy (Con.cbox_symm hx))
    have h1 : weightedDistanceIn ξ (f ω) (cbox 0 b) x y ≤ ENNReal.ofReal (Real.exp (ξ * supT S b t ω) * l) := by
      refine (weightedDistanceIn_mono hξ.le (hf ω) _ _ _).trans ((Con.Joined.dist_le (Sha.joined_seg (S.continuous_H t.coe_nonneg ω)
        (PositiveQMetric.convex_cbox' _ _) hx hy (B := Real.exp (ξ * supT S b t ω)) fun z hz => ?_)).trans (ENNReal.ofReal_le_ofReal ?_))
      · exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_supT S t ω hz)) hξ.le)
      · exact mul_le_mul_of_nonneg_left hyx (Real.exp_pos _).le
    have h2 : weightedDistanceIn ξ (f ω) (cbox 0 b) x y / ENNReal.ofReal (B t) ≤
        ENNReal.ofReal (Q * (2 : ℝ) ^ (γ * (n : ℝ)) * Real.exp (ξ * supT S b t ω)) := by
      refine (ENNReal.div_le_div_right h1 _).trans ?_
      rw [← ENNReal.ofReal_div_of_pos hBt]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_div_assoc, mul_comm]
      exact mul_le_mul_of_nonneg_right hBl (Real.exp_pos _).le
    refine (ENNReal.rpow_le_rpow h2 hu.le).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hu.le, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
    congr 3; ring
  have hprob : P {ω | X.depth D t ω = ⊤} ≤ ENNReal.ofReal (A * (g n * g n)) := by
    rw [← hgg]
    have hpos := Real.exp_pos (-c * (n : ℝ) ^ 2 / Real.log ((n : ℝ) + 2))
    by_cases hmn : m₀ ≤ n
    · refine (measure_mono fun ω hω => ?_).trans ((htail n hmn hnt).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (by rw [hA]; linarith [Real.exp_pos (c * (2 * (m₀ : ℝ) ^ 2))]) hpos.le)))
      intro hle
      rw [show X.depth D t ω = ⊤ from hω, top_le_iff] at hle
      exact ENat.natCast_ne_top n hle
    · refine prob_le_one.trans ?_
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ((S05Mta.one_le_tail hc (not_le.1 hmn).le).trans (mul_le_mul_of_nonneg_right (by rw [hA]; linarith) hpos.le))
  obtain ⟨hF1, hF2⟩ := hsup S t
  have hF3 : ENNReal.ofReal (Real.exp (E * (t + 1))) ≤ ENNReal.ofReal (Real.exp (E * (n + 2))) := by
    have h1 : (t : ℝ) < n + 1 := by exact_mod_cast Nat.lt_floor_add_one t
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hE.le))
  simp only [mul_assoc] at hF1 hF2
  refine (lintegral_mono hseg).trans ((S05Cor.piece (f := fun ω => u * ξ * supT S b t ω) (ha0 n) (hg0 n) (by simpa only [mul_assoc] using hF1)
    (by simpa only [mul_assoc] using hF2.trans hF3) hprob (Real.exp_pos _).le (by have := hg0 n; positivity) fun ω _ => le_rfl).trans ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  have := hτs.le_tsum n fun j _ => hτ0 j
  linarith

end NonposCharge.Proofs.S06Mom
