import AlmostSureLFPP.NogMed
import AlmostSureLFPP.FstExit
import AlmostSureLFPP.SkelB3

/-!
# Step C8, second file: the ratio of the units at every level is bounded, from B6 and the package

For one world `W`:
* `few`: for `v` and `m` large fewer than `m/10` of the levels of `[m/4,m]` have `κ_v(j) ≤ 1/C₂`, and fewer than `m/10` have `κ_v(j) ≥ C₂`. (As `StB6r`, but from `StB6` alone; the constants may depend on `W`. A `D`-crossing of a wider shell has a `T`-partner which crosses `A_1(0)`, whose cost is `≥ 1/Λ` by the package; and conversely.)
* `kap_le_all`: `κ_v(b) ≤ C₂²` and `κ_v(b)⁻¹ ≤ C₂²` for EVERY level `b`, for `v ≥ v₀(b)`. (`κ_v(i+b) = κ_v(b) κ_{v-b}(i)`, and some level `i` is good for `v-b` and `i+b` is good for `v`.)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open HigherDimLQGMetric (IsNormalizedLGF)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Cpt
variable {d : ℕ}

/-! ### Crossings and arms -/

theorem eucCont {F : ExtMetric (Space d)} (hF : IsLocallyRegular F) : EucCont F := fun _ _ _ hP _ => hF.continuous_val.comp_continuousOn hP.2

/-- the crossing cost inside the closed shell is at most the crossing cost -/
theorem shl_le_cross {F : ExtMetric (Space d)} (hF : IsLocallyRegular F) : intSetDist F (shl 0 1) (lsph 0 1) (lsph 0 2) ≤ crossT F 1 2 := by
  rcases eq_or_ne (crossT F 1 2) ∞ with h | h
  · rw [h]; exact le_top
  obtain ⟨P, s, t, hP, -, hs, ht, hl⟩ := Nog.exists_cross_geod hF one_pos one_lt_two h.lt_top
  obtain ⟨u, v, h1, h2, h3, h4, -⟩ := Fst.last_arm (z := 0) (r := 1) (eucCont hF) hP (by rw [hl]; exact h) one_pos ⟨le_rfl, hP.1⟩ hs (by rw [mul_one]; exact ht.2)
  have h5 : intSetDist F (shl 0 1) (lsph 0 1) (lsph 0 2) ≤ F.len P u v :=
    (iInf₂_le_of_le (P u) h4.left (iInf₂_le (P v) (by simpa using h4.right))).trans (NonposCharge.Proofs.intDist_le_len h4.curve h4.mapsTo)
  exact h5.trans ((NonposCharge.Proofs.Bind.len_mono F P h1 h3).trans hl.le)

theorem cross_le_shl {F : ExtMetric (Space d)} (hF : IsLocallyRegular F) : crossT F 1 2 ≤ intSetDist F (shl 0 1) (lsph 0 1) (lsph 0 2) := by
  refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => (iInf₂_le_of_le x hx.1 (iInf₂_le y hy)).trans ?_
  rw [← NonposCharge.Proofs.Glo12.intDist_univ hF]
  exact NonposCharge.Proofs.Bind.intDist_anti F (subset_univ _) _ _

theorem cross_pos (D : LSCMetric (Space d)) {a b : ℝ} (hab : a < b) : 0 < crossT D a b := by
  have h := NonposCharge.Proofs.iInf_compact_pos D ((isCompact_cbox (0 : Space d) a).prod (isCompact_lsph (0 : Space d) b)) fun p hp he => hp.2.2 fun i => by
    rw [← he]; exact (hp.1 i).trans_lt hab
  rwa [← setDist_eq_iInf_prod] at h

variable [NeZero d]

theorem ae_cross_fin {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → Distribution d} (hD : IsLQGMetric ψ q D) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, crossT (D (h ω)) (3 / 4) (9 / 4) < ∞ := by
  set z : Space d := (3 : ℝ) • EuclideanSpace.single (0 : Fin d) (1 : ℝ) with hz
  have hz0 : z 0 = 3 := by simp [hz]
  have co : ∀ (x y : Space d) (i : Fin d), |x i - y i| ≤ dist x y := fun x y i => by
    rw [dist_eq_norm]; exact PiLp.norm_apply_le (x - y) i
  have hdis : Disjoint (Metric.closedBall (0 : Space d) (1 / 2)) (Metric.closedBall z (1 / 2)) := disjoint_left.2 fun x h1 h2 => by
    have e1 := abs_le.1 ((co x 0 0).trans h1)
    have e2 := abs_le.1 ((co x z 0).trans h2)
    rw [hz0] at e2
    have e3 : (0 : Space d) 0 = 0 := rfl
    rw [e3] at e1
    linarith [e1.2, e2.1]
  filter_upwards [Nzr.ae_exists_balls P h hD hh (U := ⊤) (by simpa using isConnected_univ) (z₁ := 0) (z₂ := z) (r₁ := 1 / 2) (r₂ := 1 / 2) (by norm_num) (by norm_num) (subset_univ _) (subset_univ _) hdis,
    Nog.ae_regular P hD hh] with ω h1 hr
  obtain ⟨x, hx, y, hy, hxy⟩ := h1
  refine (NonposCharge.Proofs.crossT_le_of_length hr.isLength hr.continuous_val (by norm_num) (by norm_num) (x := x) (y := y) (fun i => ((co x 0 i).trans hx).trans (by norm_num)) fun hc => ?_).trans_lt ?_
  · have e1 := abs_le.1 (hc 0)
    have e2 := abs_le.1 ((co y z 0).trans hy)
    rw [hz0] at e2
    have e3 : (0 : Space d) 0 = 0 := rfl
    rw [e3] at e1
    linarith [e1.2, e2.1]
  · rw [← NonposCharge.Proofs.Glo12.intDist_univ hr]; exact hxy

/-- decreasing events with empty intersection -/
theorem exists_small {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n)) (hm : Antitone A) (h : ∀ᵐ ω ∂P, ∃ n, ω ∉ A n) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ n, P (A n) < ε := by
  have h1 := tendsto_measure_iInter_atTop (μ := P) (fun n => (hA n).nullMeasurableSet) hm ⟨0, measure_ne_top _ _⟩
  have h2 : P (⋂ n, A n) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h] with ω hω hc
    obtain ⟨n, hn⟩ := hω
    exact hn (mem_iInter.1 hc n)
  rw [h2] at h1
  exact (h1.eventually (gt_mem_nhds hε)).exists

/-! ### Few bad levels -/

/-- the conclusion of B6 for one world and `R = 4` -/
def Six {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (W : World (d := d) P) (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)) (Λ p₀ C₀ γ : ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ (C v₁ : ℝ) (m₀ : ℕ), 0 < C ∧ 1 ≤ v₁ ∧ ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ) (a : Scale → ℝ) (v : ℝ), W.Fam o ψ a D ρ₀ Λ p₀ v → v₁ * vk ρ₀ ≤ v →
    ∀ (m : ℕ) (J : Finset ℕ) (K : ℝ), m₀ ≤ m → 8 * (m : ℝ) ≤ v → J ⊆ band m → m ≤ 10 * J.card → 0 < K →
      ((∀ j ∈ J, kap ψ q a v j ≤ K) → P {ω | ¬ AllPart (W.M D ω) (W.T o ψ a v ω) 4 M (C₀ * K) ((2 : ℝ) ^ (-((m : ℝ) / 8)))} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(γ * m)))) ∧
      ((∀ j ∈ J, (kap ψ q a v j)⁻¹ ≤ K) → P {ω | ¬ AllPart (W.T o ψ a v ω) (W.M D ω) 4 M (C₀ * K) ((2 : ℝ) ^ (-((m : ℝ) / 8)))} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(γ * m))))

theorem four_sets {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A B C N : Set Ω} (hA : P A ≤ 1 / 4) (hB : P B ≤ 1 / 4) (hC : P C ≤ 1 / 4) (hN : P N = 0) : ∃ ω, ω ∉ A ∧ ω ∉ B ∧ ω ∉ C ∧ ω ∉ N := by
  by_contra h
  push Not at h
  have h1 : (univ : Set Ω) ⊆ A ∪ B ∪ C ∪ N := fun ω _ => by
    by_contra h2
    simp only [mem_union, not_or] at h2
    exact h2.2 (h ω h2.1.1.1 h2.1.1.2 h2.1.2)
  have h2 := (measure_mono h1).trans ((measure_union_le (μ := P) _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add hA hB)) hC)) hN.le))
  rw [measure_univ, add_zero] at h2
  have h3 : (1 / 4 + 1 / 4 + 1 / 4 : ℝ≥0∞) < 1 := by
    have : (1 / 4 + 1 / 4 + 1 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) := by
      rw [show (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp, ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    rw [this]; exact ENNReal.ofReal_lt_one.2 (by norm_num)
  exact absurd h2 (not_le.2 h3)

theorem few {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (W : World (d := d) P) {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) {Λ p₀ C₀ γ : ℝ}
    (hΛ : 1 ≤ Λ) (hp₀ : p₀ ≤ 1 / 4) (hC₀ : 1 ≤ C₀) (hγ : 0 < γ) (H : Six W ψ q D Λ p₀ C₀ γ) :
    ∃ (C₂ v₁ : ℝ) (m₀ : ℕ), 1 ≤ C₂ ∧ 1 ≤ v₁ ∧ ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ) (a : Scale → ℝ) (v : ℝ), W.Fam o ψ a D ρ₀ Λ p₀ v → v₁ * vk ρ₀ ≤ v → ∀ m : ℕ, m₀ ≤ m → 8 * (m : ℝ) ≤ v →
      10 * ((band m).filter fun j => kap ψ q a v j ≤ C₂⁻¹).card < m ∧ 10 * ((band m).filter fun j => C₂ ≤ kap ψ q a v j).card < m := by
  have hh := W.isNormalizedLGF
  have hreg := Nog.ae_regular P hD hh
  have hq : (0 : ℝ≥0∞) < 1 / 4 := by simp
  -- the crossing costs of `D`
  obtain ⟨n₁, hn₁⟩ : ∃ n : ℕ, P {ω | ENNReal.ofReal ((n : ℝ) + 1) < crossT (D (W.h ω)) (3 / 4) (9 / 4)} < 1 / 4 := by
    refine exists_small (fun n => measurableSet_lt measurable_const (Nog.measurable_cross P hD hh _ _)) (fun n n' hn ω hω => ?_) ?_ hq
    · exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by gcongr)) hω
    · filter_upwards [ae_cross_fin P hD hh] with ω hω
      obtain ⟨n, hn⟩ := exists_nat_ge (crossT (D (W.h ω)) (3 / 4) (9 / 4)).toReal
      refine ⟨n, not_lt.2 ?_⟩
      rw [← ENNReal.ofReal_toReal hω.ne]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨n₂, hn₂⟩ : ∃ n : ℕ, P {ω | crossT (D (W.h ω)) (9 / 8) (15 / 8) < ENNReal.ofReal ((n : ℝ) + 1)⁻¹} < 1 / 4 := by
    refine exists_small (fun n => measurableSet_lt (Nog.measurable_cross P hD hh _ _) measurable_const) (fun n n' hn ω hω => ?_) (Eventually.of_forall fun ω => ?_) hq
    · exact lt_of_lt_of_le hω (ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity) (by gcongr)))
    · have h0 := cross_pos (D (W.h ω)) (a := 9 / 8) (b := 15 / 8) (by norm_num)
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt h0.ne'
      refine ⟨n, not_lt.2 (le_trans ?_ hn.le)⟩
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.inv_le_inv, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  set M : ℝ := max (n₁ + 1) Λ with hM
  have hM0 : 0 < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  obtain ⟨C, v₁, m₁, hC, hv₁, H⟩ := H M hM0
  have ht : Tendsto (fun m : ℕ => ENNReal.ofReal (C * (2 : ℝ) ^ (-(γ * m)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => γ * (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hγ
    have h2 := ((tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp (tendsto_neg_atTop_atBot.comp h1)).const_mul C
    rw [mul_zero] at h2
    simpa using ENNReal.tendsto_ofReal h2
  obtain ⟨m₂, hm₂⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hq))
  set N : ℝ := (n₂ : ℝ) + 1 with hN
  have hN1 : 1 ≤ N := by rw [hN]; have : (0 : ℝ) ≤ n₂ := n₂.cast_nonneg; linarith
  have hM1 : 1 ≤ M := hΛ.trans (le_max_right _ _)
  set C₂ : ℝ := 2 * C₀ * M * Λ * N with hC₂
  have hC₂1 : 1 ≤ C₂ := by
    have h1 : 1 ≤ C₀ * M := one_le_mul_of_one_le_of_one_le hC₀ hM1
    have h2 : 1 ≤ C₀ * M * Λ := one_le_mul_of_one_le_of_one_le h1 hΛ
    have h3 : 1 ≤ C₀ * M * Λ * N := one_le_mul_of_one_le_of_one_le h2 hN1
    rw [hC₂]; linarith
  have hC₂0 : 0 < C₂ := by linarith
  refine ⟨C₂, v₁, max (max m₁ m₂) 32, hC₂1, hv₁, fun o ρ₀ a v hF hv m hm hmv => ?_⟩
  have hvk := four_le_vk ρ₀
  have hpk : P {ω | ¬ PkgEv (W.M D ω) (W.T o ψ a v ω) Λ (gap v)} ≤ 1 / 4 := by
    refine (hF.pkg v ⟨by nlinarith, le_rfl⟩).trans ((ENNReal.ofReal_le_ofReal hp₀).trans ?_)
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have hT : ∀ ω, IsLocallyRegular (W.T o ψ a v ω) := fun ω => NonposCharge.Proofs.pathMet_isLocallyRegular ψ _
  have hδ : (2 : ℝ) ^ (-((m : ℝ) / 8)) < 1 / 8 := by
    have h1 : (32 : ℝ) ≤ m := by exact_mod_cast (le_max_right _ _).trans hm
    calc (2 : ℝ) ^ (-((m : ℝ) / 8)) ≤ (2 : ℝ) ^ (-(4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ < 1 / 8 := by rw [Real.rpow_neg zero_le_two]; norm_num
  have hbad := (hm₂ m (((le_max_right _ _).trans (le_max_left _ _)).trans hm)).le
  have key : C₀ * C₂⁻¹ * M ≤ (2 * Λ * N)⁻¹ := by
    rw [hC₂]
    have : 0 < C₀ := by linarith
    have : 0 < Λ := by linarith
    have : 0 < N := by linarith
    refine le_of_eq ?_
    field_simp
  have hKC : 0 ≤ C₀ * C₂⁻¹ := by positivity
  have hsm1 : (2 * Λ * N)⁻¹ < Λ⁻¹ := inv_strictAnti₀ (by linarith) (by nlinarith)
  have hsm2 : (2 * Λ * N)⁻¹ < N⁻¹ := inv_strictAnti₀ (by linarith) (by nlinarith)
  constructor
  · by_contra hcon
    push Not at hcon
    have h1 := (H o ρ₀ a v hF hv m _ C₂⁻¹ (((le_max_left _ _).trans (le_max_left _ _)).trans hm) hmv (Finset.filter_subset _ _) hcon (inv_pos.2 hC₂0)).1 fun j hj => (Finset.mem_filter.1 hj).2
    obtain ⟨ω, g1, g2, g3, g4⟩ := four_sets (h1.trans hbad) hpk hn₁.le (ae_iff.1 hreg)
    have g1 : AllPart _ _ _ _ _ _ := not_not.1 g1
    have g2 : PkgEv _ _ _ _ := not_not.1 g2
    have g3 : crossT (W.M D ω) (3 / 4) (9 / 4) ≤ ENNReal.ofReal ((n₁ : ℝ) + 1) := not_lt.1 g3
    have g4 : IsLocallyRegular (W.M D ω) := not_not.1 g4
    have g3' := g3.trans (ENNReal.ofReal_le_ofReal (le_max_left _ Λ))
    have h2 := Nog.gain g4 (hT ω) g1.geo (a := 3 / 4) (b := 9 / 4) (δ' := 1 / 4) (by norm_num) (by norm_num) g3' (by linarith) (by norm_num) (by norm_num)
    norm_num at h2
    have h3 := g2.half_T.cross_lower.trans ((shl_le_cross (hT ω)).trans (h2.trans (mul_le_mul_right g3' _)))
    rw [← ENNReal.ofReal_mul (by simpa using hKC)] at h3
    have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
    linarith
  · by_contra hcon
    push Not at hcon
    have h1 := (H o ρ₀ a v hF hv m _ C₂⁻¹ (((le_max_left _ _).trans (le_max_left _ _)).trans hm) hmv (Finset.filter_subset _ _) hcon (inv_pos.2 hC₂0)).2 fun j hj => inv_anti₀ hC₂0 (Finset.mem_filter.1 hj).2
    obtain ⟨ω, g1, g2, g3, g4⟩ := four_sets (h1.trans hbad) hpk hn₂.le (ae_iff.1 hreg)
    have g1 : AllPart _ _ _ _ _ _ := not_not.1 g1
    have g2 : PkgEv _ _ _ _ := not_not.1 g2
    have g3 : ENNReal.ofReal N⁻¹ ≤ crossT (W.M D ω) (9 / 8) (15 / 8) := not_lt.1 g3
    have g4 : IsLocallyRegular (W.M D ω) := not_not.1 g4
    have g5 : crossT (W.T o ψ a v ω) 1 2 ≤ ENNReal.ofReal M := (cross_le_shl (hT ω)).trans (g2.half_T.cross_upper.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
    have h2 := Nog.gain (hT ω) g4 g1.geo (a := 1) (b := 2) (δ' := 1 / 8) (by norm_num) (by norm_num) g5 hδ (by norm_num) (by norm_num)
    norm_num at h2
    have h3 := g3.trans (h2.trans (mul_le_mul_right g5 _))
    rw [← ENNReal.ofReal_mul (by simpa using hKC)] at h3
    have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
    linarith

/-! ### Every level -/

omit [NeZero d] in
theorem kap_add {ψ q v : ℝ} {a : Scale → ℝ} (ha : ∀ ε, 0 < a ε) (b i : ℕ) : kap ψ q a v (i + b) = kap ψ q a v b * kap ψ q a (v - b) i := by
  have h1 := (ha (dep v)).ne'
  have h2 := (ha (dep (v - b))).ne'
  have h3 : (rad (i + b) : ℝ) = rad b * rad i := by rw [rad_eq, rad_eq, rad_eq, one_mul, one_mul, one_mul, pow_add, mul_comm]
  have h4 : v - ((i + b : ℕ) : ℝ) = v - b - i := by push_cast; ring
  rw [kap, kap, kap, h3, h4, Real.mul_rpow (rad b).2.le (rad i).2.le]
  field_simp

theorem exists_good {b m : ℕ} (hb : 40 * b + 40 ≤ m) {A A' B B' : ℕ → Prop} [DecidablePred A] [DecidablePred A'] [DecidablePred B] [DecidablePred B']
    (h1 : 10 * ((band m).filter A).card < m) (h2 : 10 * ((band m).filter A').card < m) (h3 : 10 * ((band m).filter B).card < m) (h4 : 10 * ((band m).filter B').card < m) :
    ∃ i, i ∈ band m ∧ i + b ∈ band m ∧ ¬ A i ∧ ¬ A' i ∧ ¬ B (i + b) ∧ ¬ B' (i + b) := by
  by_contra hcon
  push Not at hcon
  have hsub : band m ⊆ (((band m).filter A ∪ (band m).filter A') ∪ ((band m).filter B ∪ (band m).filter B').image fun j => j - b) ∪ (Finset.range (m + 1)).filter fun i => m < i + b := fun i hi => by
    by_contra h
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, not_or, not_and, not_exists, not_lt] at h
    obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := h
    have hi' := hi
    simp only [band, Finset.mem_filter, Finset.mem_range] at hi'
    have e5 := e4 (Finset.mem_range.2 hi'.1)
    have hib : i + b ∈ band m := by simp only [band, Finset.mem_filter, Finset.mem_range]; omega
    exact e3 (i + b) (by
      by_cases hB : B (i + b)
      · exact Or.inl ⟨hib, hB⟩
      · exact Or.inr ⟨hib, hcon i hi hib (e1 hi) (e2 hi) hB⟩) (by omega)
  have hlast : ((Finset.range (m + 1)).filter fun i => m < i + b).card ≤ b := by
    have : ((Finset.range (m + 1)).filter fun i => m < i + b) ⊆ Finset.Ico (m + 1 - b) (m + 1) := fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      rw [Finset.mem_Ico]; omega
    refine (Finset.card_le_card this).trans ?_
    rw [Nat.card_Ico]; omega
  have c1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (add_le_add ((Finset.card_union_le _ _).trans (add_le_add (Finset.card_union_le _ _) (Finset.card_image_le.trans (Finset.card_union_le _ _)))) hlast))
  have c2 := card_band m (by omega)
  omega

/-- **All ratios are bounded**, at depths `v ≥ v₀(b)`. -/
theorem kap_le_all {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (W : World (d := d) P) {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) {Λ p₀ C₀ γ : ℝ}
    (hΛ : 1 ≤ Λ) (hp₀ : p₀ ≤ 1 / 4) (hC₀ : 1 ≤ C₀) (hγ : 0 < γ) (H : Six W ψ q D Λ p₀ C₀ γ) :
    ∃ C₃ v₁ : ℝ, 1 ≤ C₃ ∧ 1 ≤ v₁ ∧ ∀ b : ℕ, ∃ v₂ : ℝ, ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ) (a : Scale → ℝ) (v : ℝ), W.Fam o ψ a D ρ₀ Λ p₀ v → v₁ * vk ρ₀ ≤ v - b → v₂ ≤ v →
      kap ψ q a v b ≤ C₃ ∧ (kap ψ q a v b)⁻¹ ≤ C₃ := by
  obtain ⟨C₂, v₁, m₀, hC₂, hv₁, h⟩ := few W hD hΛ hp₀ hC₀ hγ H
  refine ⟨C₂ * C₂, v₁, one_le_mul_of_one_le_of_one_le hC₂ hC₂, hv₁, fun b => ⟨8 * ((max m₀ (40 * b + 40) : ℕ) : ℝ) + b, fun o ρ₀ a v hF hv hv2 => ?_⟩⟩
  have hb0 : (0 : ℝ) ≤ b := b.cast_nonneg
  set m := max m₀ (40 * b + 40)
  have h1 := h o ρ₀ a v hF (by linarith) m (le_max_left _ _) (by linarith)
  have h2 := h o ρ₀ a (v - b) (hF.mono (by linarith) le_rfl le_rfl (by linarith)) hv m (le_max_left _ _) (by linarith)
  obtain ⟨i, -, -, g1, g2, g3, g4⟩ := exists_good (b := b) (le_max_right _ _) h2.1 h2.2 h1.1 h1.2
  have ha := hF.nrm
  rw [kap_add ha] at g3 g4
  have p1 := kap_pos (ψ := ψ) (q := q) (v := v) ha b
  have p2 := kap_pos (ψ := ψ) (q := q) (v := v - b) ha i
  rw [not_le] at g1 g2 g3 g4
  have hC0 : 0 < C₂ := by linarith
  set x := kap ψ q a v b
  set y := kap ψ q a (v - b) i
  have e1 : 1 < C₂ * y := by rwa [inv_lt_iff_one_lt_mul₀' hC0] at g1
  have e3 : 1 < C₂ * (x * y) := by rwa [inv_lt_iff_one_lt_mul₀' hC0] at g3
  constructor
  · by_contra hc
    push Not at hc
    nlinarith [mul_lt_mul_of_pos_right hc p2]
  · rw [inv_le_iff_one_le_mul₀' p1]
    nlinarith [mul_lt_mul_of_pos_left g2 (mul_pos hC0 p1)]

end AlmostSureLFPP.Cpt
