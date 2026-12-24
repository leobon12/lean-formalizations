import ThickPoints.HeGrid
import BouRabeeGwynne.Upstream.BrownianMotion.Continuity.KolmogorovChentsovInequality
import BouRabeeGwynne.Upstream.BrownianMotion.Continuity.CoveringNumber
import BouRabeeGwynne.Upstream.BrownianMotion.Continuity.HasBoundedInternalCoveringNumber

/-!
# Step H6: the quantitative Kolmogorov bound at a small mesh, part 1: one cell of the grid

The Kolmogorov–Chentsov inequality is the one of the library `BouRabeeGwynne`. It is not taken from the library `BrownianMotion`, since steps H11 and H11a load `BouRabeeGwynne`, and the two cannot be loaded together (they contain declarations of the same names). In this version the constant `constL` also depends on the set.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric ProbabilityTheory
open PositiveQMetric (Space)
open scoped ENNReal NNReal

namespace ThickPoints.Mg.Kol
open ThickPoints.He

section Core
/-! ### Balls of `ℝ^k` have covering exponent `k` -/

theorem hasCoveringExponent_ball {k : ℕ} (hk : 1 ≤ k) (x : Space k) {s : ℝ≥0} (hs : s ≠ 0) :
    HasBoundedCoveringNumber (ball x (s : ℝ)) ((6 * (s : ℝ≥0∞)) ^ k) k := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hsub : ball x (s : ℝ) ⊆ closedEBall x (s : ℝ≥0∞) := by
    intro y hy
    rw [mem_closedEBall, edist_dist]
    rw [mem_ball] at hy
    exact ENNReal.ofReal_le_of_le_toReal (by simpa using hy.le)
  have hdiam : ediam (ball x (s : ℝ)) ≤ 2 * (s : ℝ≥0∞) := (ediam_mono hsub).trans ediam_closedEBall_le
  refine ⟨hdiam.trans_lt (by finiteness), fun ε hε => ?_⟩
  by_cases hε0 : ε = 0
  · subst hε0
    have h6 : (6 * (s : ℝ≥0∞)) ^ k ≠ 0 := by positivity
    simp [ENNReal.top_pow (show k ≠ 0 by omega), ENNReal.mul_top h6]
  have hε2 : ε / 2 ≤ s := by
    have h' : (ε : ℝ≥0∞) ≤ 2 * (s : ℝ≥0∞) := hε.trans hdiam
    have h'' : ε ≤ 2 * s := by exact_mod_cast h'
    rw [div_le_iff₀ (by norm_num), mul_comm]; exact h''
  calc (coveringNumber ε (ball x (s : ℝ)) : ℝ≥0∞)
      ≤ coveringNumber (ε / 2) (closedEBall x (s : ℝ≥0∞)) := by
        gcongr; exact coveringNumber_subset_le hsub
    _ ≤ (3 * (s : ℝ≥0∞) / ((ε / 2 : ℝ≥0) : ℝ≥0∞)) ^ Module.finrank ℝ (Space k) :=
        coveringNumber_closedBall_le_three_mul (E := Space k) hs hε2
    _ = (6 * (s : ℝ≥0∞)) ^ k * ((ε : ℝ≥0∞)⁻¹) ^ (k : ℝ) := by
        rw [finrank_euclideanSpace_fin, ENNReal.coe_div (by norm_num), div_eq_mul_inv,
          ENNReal.div_eq_inv_mul, ENNReal.mul_inv (by simp) (by simp), inv_inv, ENNReal.rpow_natCast, ← mul_pow]
        congr 1
        push_cast
        ring

/-! ### The projection onto the cube -/

/-- Coordinatewise projection of `ℝ^k` onto `[-1,1]^k`. -/
def proj {k : ℕ} (v : Space k) : Space k := WithLp.toLp 2 fun i => max (-1) (min 1 (v i))

theorem proj_mem {k : ℕ} (v : Space k) : proj v ∈ cube (d := k) 1 := by
  intro i
  simp only [proj, abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem proj_eq {k : ℕ} {v : Space k} (hv : v ∈ cube (d := k) 1) : proj v = v := by
  ext i
  have := abs_le.1 (hv i)
  simp [proj, this.1, this.2]

theorem dist_proj_le {k : ℕ} (v w : Space k) : dist (proj v) (proj w) ≤ dist v w := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  refine pow_le_pow_left₀ dist_nonneg ?_ 2
  simp only [proj, Real.dist_eq]
  exact (abs_max_sub_max_le_max _ _ _ _).trans (by
    rw [sub_self, abs_zero]
    exact max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans (by simp)))

theorem continuous_proj {k : ℕ} : Continuous (proj (k := k)) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun v w => by simpa using dist_proj_le v w).continuous

theorem norm_le_of_coord {k : ℕ} {w : Space k} (hw : ∀ i, |w i| ≤ 1) : ‖w‖ ≤ k := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc ∑ i, ‖w i‖ ^ 2 ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        rw [Real.norm_eq_abs]; exact pow_le_one₀ (abs_nonneg _) (hw i)
    _ = k := by simp
    _ ≤ (k : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero k

/-! ### The constant -/

/-- The Hölder exponent used, half of the critical one. -/
def bet (k q : ℕ) : ℝ≥0 := (((q : ℝ) - k) / q / 2).toNNReal

/-- The constant of one cell. -/
def kolC (k q : ℕ) : ℝ≥0∞ :=
  constL (Space k) ((6 * (((k + 1 : ℕ) : ℝ≥0) : ℝ≥0∞)) ^ k) k q q (bet k q) (ball 0 ((k : ℝ) + 1)) * ((k : ℝ≥0∞) + 1) ^ ((bet k q : ℝ) * q)

variable {k q : ℕ}

theorem bet_pos (hkq : k < q) : 0 < bet k q := by
  have : (k : ℝ) < q := by exact_mod_cast hkq
  have hq : (0 : ℝ) < q := by exact_mod_cast (Nat.zero_le k).trans_lt hkq
  exact Real.toNNReal_pos.2 (div_pos (div_pos (by linarith) hq) two_pos)

theorem kolC_lt_top (hk : 1 ≤ k) (hkq : k < q) : kolC k q < ∞ := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h : (k : ℝ) < q := by exact_mod_cast hkq
  have hq : (0 : ℝ) < q := hk'.trans h
  have hβ : (bet k q : ℝ) < ((q : ℝ) - k) / q := by
    have : 0 < ((q : ℝ) - k) / q := div_pos (by linarith) hq
    rw [bet, Real.coe_toNNReal _ (by linarith)]; linarith
  have hc : (6 * (((k + 1 : ℕ) : ℝ≥0) : ℝ≥0∞)) ^ k ≠ ∞ := ENNReal.pow_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top)
  have h1 := constL_lt_top (T := Space k) (U := ball 0 ((k : ℝ) + 1)) (isBounded_iff_ediam_ne_top.1 isBounded_ball).lt_top hc hk' hq h hβ
  have h2 : ((k : ℝ≥0∞) + 1) ^ ((bet k q : ℝ) * q) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) hq.le) (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top k, ENNReal.one_ne_top⟩)
  rw [kolC]
  exact ENNReal.mul_lt_top h1 h2
end Core

section Cell
variable {k q : ℕ}

/-- A Hölder bound along a dense set of times passes to all times. -/
theorem holder_closure {E : Type*} [PseudoEMetricSpace E] {f : Space k → E} (hf : Continuous f) {T' U : Set (Space k)}
    (hcl : U ⊆ closure T') (hT'U : T' ⊆ ball 0 ((k : ℝ) + 1)) {p b : ℝ} (hp : 0 < p) (hb : 0 < b) {S : ℝ≥0∞}
    (hS : ∀ a ∈ T', edist (f a) (f 0) ^ p / edist a 0 ^ b ≤ S) : ∀ w ∈ U, edist (f w) (f 0) ^ p ≤ S * ((k : ℝ≥0∞) + 1) ^ b := by
  intro w hw
  have hc : IsClosed {w | edist (f w) (f 0) ^ p ≤ S * ((k : ℝ≥0∞) + 1) ^ b} :=
    isClosed_le ((ENNReal.continuous_rpow_const).comp (hf.edist continuous_const)) continuous_const
  refine hc.closure_subset_iff.2 (fun w hw => ?_) (hcl hw)
  by_cases hw0 : w = 0
  · subst hw0; simp [ENNReal.zero_rpow_of_pos hp]
  have hne : edist w 0 ^ b ≠ 0 := by
    rw [Ne, ENNReal.rpow_eq_zero_iff_of_pos hb]; simpa using hw0
  have hnt : edist w 0 ^ b ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hb.le (edist_ne_top _ _)
  refine ((ENNReal.div_le_iff hne hnt).1 (hS w hw)).trans ?_
  have h1 := mem_ball.1 (hT'U hw)
  have h2 : edist w 0 ≤ (k : ℝ≥0∞) + 1 := by
    rw [edist_dist]
    refine (ENNReal.ofReal_le_ofReal h1.le).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  gcongr

/-- **The bound on the unit scale**, for a Kolmogorov process on `ℝ^k` with continuous paths. -/
theorem unit_bound (hk : 1 ≤ k) (hkq : k < q) {E Ω : Type*} [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] {P : Measure Ω} {X : Space k → Ω → E}
    {M : ℝ≥0} (hX : IsKolmogorovProcess X P (q : ℝ) (q : ℝ) M) (hc : ∀ᵐ ω ∂P, Continuous fun w => X w ω) {s : ℝ≥0} (hs : s ≠ 0) :
    P {ω | ∃ w : Space k, (∀ i, |w i| ≤ 1) ∧ (s : ℝ≥0∞) < edist (X w ω) (X 0 ω)} ≤ kolC k q * M / s ^ q := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkq' : (k : ℝ) < q := by exact_mod_cast hkq
  have hq : (0 : ℝ) < q := hk'.trans hkq'
  have hb := bet_pos hkq
  have hr : (((k + 1 : ℕ) : ℝ≥0) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hcov := hasCoveringExponent_ball hk (0 : Space k) (s := ((k + 1 : ℕ) : ℝ≥0)) (by positivity)
  rw [hr] at hcov
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Space k)
  obtain ⟨T', hT'⟩ : ∃ T' : Set (Space k), T' = insert 0 (ball 0 ((k : ℝ) + 1) ∩ D) := ⟨_, rfl⟩
  have hT'c : Countable T' := by rw [hT']; exact (hDc.mono inter_subset_right).insert 0
  have h0 : (0 : Space k) ∈ T' := by rw [hT']; exact mem_insert _ _
  have hT'U : T' ⊆ ball 0 ((k : ℝ) + 1) := by rw [hT']; exact insert_subset (mem_ball_self (by positivity)) inter_subset_left
  have hcl : ball 0 ((k : ℝ) + 1) ⊆ closure T' := by
    rw [hT']; exact (hDd.open_subset_closure_inter isOpen_ball).trans (closure_mono (subset_insert _ _))
  have hint := countable_kolmogorov_chentsov hcov hX.IsAEKolmogorovProcess hk' hkq' hb T' hT'U
  have hSm : AEMeasurable (fun ω => ⨆ (a : T') (b : T'), edist (X a ω) (X b ω) ^ (q : ℝ) / edist a b ^ ((bet k q : ℝ) * q)) P :=
    AEMeasurable.iSup fun a => AEMeasurable.iSup fun b => AEMeasurable.div (hX.IsAEKolmogorovProcess.aemeasurable_edist.pow_const _) (by fun_prop)
  obtain ⟨S, hS⟩ : ∃ S : Ω → ℝ≥0∞, S = fun ω => ⨆ (a : T') (b : T'), edist (X a ω) (X b ω) ^ (q : ℝ) / edist a b ^ ((bet k q : ℝ) * q) := ⟨_, rfl⟩
  have hSle : ∀ ω, ∀ a ∈ T', edist (X a ω) (X 0 ω) ^ (q : ℝ) / edist a 0 ^ ((bet k q : ℝ) * q) ≤ S ω := by
    intro ω a ha
    rw [hS]
    exact le_iSup₂_of_le (⟨a, ha⟩ : T') (⟨0, h0⟩ : T') le_rfl
  rw [← hS] at hSm
  replace hint : ∫⁻ ω, S ω ∂P ≤ M * constL (Space k) ((6 * (((k + 1 : ℕ) : ℝ≥0) : ℝ≥0∞)) ^ k) k q q (bet k q) (ball 0 ((k : ℝ) + 1)) := by rw [hS]; exact hint
  have hsub : ∀ᵐ ω ∂P, ω ∈ {ω | ∃ w : Space k, (∀ i, |w i| ≤ 1) ∧ (s : ℝ≥0∞) < edist (X w ω) (X 0 ω)} →
      ω ∈ {ω | (s : ℝ≥0∞) ^ q ≤ S ω * ((k : ℝ≥0∞) + 1) ^ ((bet k q : ℝ) * q)} := by
    filter_upwards [hc] with ω hω
    rintro ⟨w, hw, hlt⟩
    have hwU : w ∈ ball (0 : Space k) ((k : ℝ) + 1) := by
      rw [mem_ball_zero_iff]; exact (norm_le_of_coord hw).trans_lt (by linarith)
    have := holder_closure hω hcl hT'U hq (mul_pos (NNReal.coe_pos.2 hb) hq) (hSle ω) w hwU
    rw [ENNReal.rpow_natCast] at this
    exact (pow_le_pow_left' hlt.le q).trans this
  have hsq : (s : ℝ≥0∞) ^ q ≠ 0 := by positivity
  refine (measure_mono_ae hsub).trans ((meas_ge_le_lintegral_div (hSm.mul_const _) hsq (by finiteness)).trans ?_)
  rw [lintegral_mul_const'' _ hSm]
  refine ENNReal.div_le_div_right ((mul_le_mul_left hint _).trans (le_of_eq ?_)) _
  rw [kolC]; ring

/-- **The bound around one point**, for a process with values in any separable metric space. -/
theorem cell_bound (hk : 1 ≤ k) (hkq : k < q) {E Ω : Type*} [PseudoEMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] {P : Measure Ω} {F : Space k → Ω → E} {M : ℝ≥0}
    (hm : ∀ v ∈ cube (d := k) 1, Measurable (F v)) (hc : ∀ᵐ ω ∂P, ContinuousOn (fun v => F v ω) (cube (d := k) 1))
    (hF : ∀ v ∈ cube (d := k) 1, ∀ v' ∈ cube (d := k) 1, ∫⁻ ω, edist (F v ω) (F v' ω) ^ q ∂P ≤ M * edist v v' ^ q)
    {v₀ : Space k} (hv₀ : v₀ ∈ cube (d := k) 1) {h : ℝ≥0} (hh : h ≠ 0) {s : ℝ≥0} (hs : s ≠ 0) :
    P {ω | ∃ v ∈ cube (d := k) 1, (∀ i, |v i - v₀ i| ≤ h) ∧ (s : ℝ≥0∞) < edist (F v ω) (F v₀ ω)} ≤ kolC k q * (M * h ^ q) / s ^ q := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (Nat.zero_le k).trans_lt hkq
  have hh' : (0 : ℝ) < h := by positivity
  obtain ⟨g, hg⟩ : ∃ g : Space k → Space k, ∀ w, g w = proj (v₀ + (h : ℝ) • w) := ⟨_, fun _ => rfl⟩
  have hgc : Continuous g := by
    rw [show g = fun w => proj (v₀ + (h : ℝ) • w) from funext hg]
    exact continuous_proj.comp (by fun_prop)
  have hgm : ∀ w, g w ∈ cube (d := k) 1 := fun w => by rw [hg]; exact proj_mem _
  have hg0 : g 0 = v₀ := by rw [hg, smul_zero, add_zero, proj_eq hv₀]
  have hgd : ∀ w w', edist (g w) (g w') ≤ h * edist w w' := by
    intro w w'
    have : dist (g w) (g w') ≤ h * dist w w' := by
      rw [hg, hg]
      refine (dist_proj_le _ _).trans (le_of_eq ?_)
      rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg hh'.le]
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hh'.le]
    exact ENNReal.ofReal_le_ofReal this
  have hKol : IsKolmogorovProcess (fun w => F (g w)) P (q : ℝ) (q : ℝ) (M * h ^ q) := by
    refine IsKolmogorovProcess.mk_of_secondCountableTopology (fun w => hm _ (hgm w)) (fun w w' => ?_) hq hq
    simp only [ENNReal.rpow_natCast]
    refine (hF _ (hgm w) _ (hgm w')).trans ?_
    rw [ENNReal.coe_mul, ENNReal.coe_pow, mul_assoc, ← mul_pow]
    gcongr
    exact hgd w w'
  have hb := unit_bound hk hkq hKol (hc.mono fun ω hω => hω.comp_continuous hgc hgm) hs
  rw [ENNReal.coe_mul, ENNReal.coe_pow] at hb
  refine (measure_mono ?_).trans hb
  rintro ω ⟨v, hv, hvh, hlt⟩
  refine ⟨(h : ℝ)⁻¹ • (v - v₀), fun i => ?_, ?_⟩
  · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hh']
    rw [inv_mul_le_iff₀ hh', mul_one]; exact hvh i
  · have hgv : g ((h : ℝ)⁻¹ • (v - v₀)) = v := by
      rw [hg, smul_inv_smul₀ hh'.ne', add_sub_cancel, proj_eq hv]
    simpa only [hgv, hg0] using hlt
end Cell

end ThickPoints.Mg.Kol
