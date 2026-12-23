import NonposCharge.Proofs.S08OccRes
import NonposCharge.Proofs.S08OccSca
import NonposCharge.Proofs.S05Mta
import NonposCharge.Proofs.S05CorM
import NonposCharge.Proofs.S04EdgLoc
import NonposCharge.Defs.S09Cert

/-!
# Proposition 8.2 (`prop:occupation`), part 9: the bad event of one scale

`badEv` is the event `𝓑_j^ε` of the text: the good depth of the scaled field is large, or one of its first levels is large, or the band `H_{j-b,j+b₀}` is large. Off it the annulus of size
`2^{-j}` at `z` is good (`annGood_of_not_bad`); its probability is small (`exists_bad_prob`); it is determined by the noise near the annulus, the uniform variables and the band
(`measurableSet_bad`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal Pointwise

namespace NonposCharge.Proofs.Occ

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

omit [NeZero d] in
theorem AnnGood.mono {f : Space d → ℝ} {z : Space d} {w ρ ρ' : ℝ} (h : AnnGood ξ f z w ρ) (hρ : ρ ≤ ρ') : AnnGood ξ f z w ρ' := by
  obtain ⟨G₀, h1, h2, h3, h4⟩ := h
  refine ⟨G₀, h1, h2, h3, fun Q q q' a b c e => ?_⟩
  obtain ⟨h5, A, h6, h7, h8, h9, h10, h11⟩ := h4 Q q q' a b c e
  exact ⟨h5.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hρ) _), A, h6, h7, h8, h9, h10, h11.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hρ) _)⟩

/-- The first two parts of the bad event, for the scaled field `S'`. -/
def badA {S' : Setup K P} (X : MeshPoints S' ξ) (D : DepthParam d) (W : ℝ) (M Λ : ℕ) (s₀ : ℝ) : Set Ω :=
  {ω | X.depth D (M : ℝ≥0) ω ≤ Λ}ᶜ ∪ {ω | ∀ l : ℕ, l ≤ Λ → ∀ v : Space d, 3 / 2 * W < supD 0 v → supD 0 v < 7 / 2 * W → |S'.H 0 l v ω| ≤ s₀}ᶜ

/-- The third part: the band `H_{j-b,j+b₀}` on the annulus. -/
def badB (T : Setup K P) (z : Space d) (j b b₀ : ℕ) (Λ₁ : ℝ) : Set Ω :=
  {ω | ∀ x : Space d, 1 ≤ supD 0 x → supD 0 x ≤ 4 → |T.H ((j - b : ℕ) : ℝ) ((j : ℕ) + (b₀ : ℝ)) (z + (2 : ℝ) ^ (-(j : ℝ)) • x) ω| ≤ Λ₁}ᶜ

/-- **Off the bad event the annulus is good.** -/
theorem annGood_of_not_bad (hd : 3 ≤ d) (hξ : 0 < ξ) {b₀ : ℕ} {W : ℝ} (hWb : W = (2 : ℝ) ^ (b₀ : ℝ)) {D : DepthParam d} {Λ : ℕ} {s₀ ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) {η : ℝ}
    (T S' : Setup K P) (X : MeshPoints S' ξ) (z : Space d) {j b n : ℕ} (hbj : b ≤ j) (hn : j + b₀ ≤ n)
    (hSH : ∀ s t : ℝ, s ≤ t → ∀ᵐ ω ∂P, ∀ y, T.H (((j + b₀ : ℕ) : ℝ) + s) (((j + b₀ : ℕ) : ℝ) + t) (aff z ((2 : ℝ) ^ (-((j + b₀ : ℕ) : ℝ))) y) ω = S'.H s t y ω)
    (hcore : ∀ᵐ ω ∂P, X.depth D ((n - (j + b₀) : ℕ) : ℝ≥0) ω ≤ Λ →
          (∀ l : ℕ, l ≤ Λ → ∀ x : Space d, 3 / 2 * W < supD 0 x → supD 0 x < 7 / 2 * W → |S'.H 0 l x ω| ≤ s₀) →
          AnnGood ξ (fun x => S'.H 0 ((n - (j + b₀) : ℕ) : ℝ) x ω) 0 W (ρ₀ * S'.envR ξ η (n - (j + b₀)))) {ε Λ₁ : ℝ} (hε : 0 ≤ ε) :
    ∀ᵐ ω ∂P, ω ∉ badA X D W (n - (j + b₀)) Λ s₀ → ω ∉ badB T z j b b₀ Λ₁ → starNorm (T.coarseIncr b z j ω) ≤ ENNReal.ofReal ε →
      AnnGood ξ (fun x => T.H 0 (n : ℝ) x ω) z ((2 : ℝ) ^ (-(j : ℝ))) (Real.exp (2 * ξ * (ε + Λ₁)) * (ρ₀ * T.envR ξ η n)) := by
  have h2 : ∀ x : ℝ, 0 < (2 : ℝ) ^ x := fun x => Real.rpow_pos_of_pos two_pos x
  have hW0 : 0 < W := hWb ▸ h2 _
  have hM : ((n - (j + b₀) : ℕ) : ℝ) = n - ((j + b₀ : ℕ) : ℝ) := Nat.cast_sub hn
  have hn' : ((j + b₀ : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  have hjb : ((j - b : ℕ) : ℝ) ≤ ((j + b₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : j - b ≤ j + b₀)
  have hR : S'.envR ξ η (n - (j + b₀)) ≤ T.envR ξ η n := by
    have e : S'.envR ξ η (n - (j + b₀)) = T.envR ξ η (n - (j + b₀)) := by
      simp only [Setup.envR, Setup.envC, S'.a_eq T, Setup_A_eq hd hξ S' T]
    rw [e]
    exact envR_mono T ξ η (Nat.sub_le _ _)
  filter_upwards [hSH 0 ((n - (j + b₀) : ℕ) : ℝ) (Nat.cast_nonneg _), hcore, ae_band_add T (r := 0) (Nat.cast_nonneg _) hjb,
    ae_band_add T (r := 0) (Nat.cast_nonneg _) hn'] with ω h1 h3 h4 h5 hA hB hs
  rw [badA, mem_union, not_or, notMem_compl_iff, notMem_compl_iff] at hA
  rw [badB, notMem_compl_iff] at hB
  have hr : (2 : ℝ) ^ (-((j + b₀ : ℕ) : ℝ)) * W = (2 : ℝ) ^ (-(j : ℝ)) := by
    rw [hWb, ← Real.rpow_add two_pos]; congr 1; push_cast; ring
  have h6 := annGood_scale hξ (F := fun x => T.H 0 (n : ℝ) x ω) z (Λ := ε + Λ₁) (c := T.H 0 ((j - b : ℕ) : ℝ) z ω) (h2 (-((j + b₀ : ℕ) : ℝ))) hW0 (h3 hA.1 hA.2) ?_
  · rw [hr] at h6
    exact h6.mono (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR hρ₀) (Real.exp_pos _).le)
  intro v hv1 hv2
  set y := aff z ((2 : ℝ) ^ (-((j + b₀ : ℕ) : ℝ))) v with hy
  have hy' : y = z + (2 : ℝ) ^ (-(j : ℝ)) • (W⁻¹ • v) := by
    rw [hy, aff, ← hr, smul_smul, mul_assoc, mul_inv_cancel₀ hW0.ne', mul_one]
  have hsv : supD 0 (W⁻¹ • v) = W⁻¹ * supD 0 v := by rw [supD_smul, abs_of_pos (inv_pos.2 hW0)]
  have hs1 : 1 ≤ supD 0 (W⁻¹ • v) := by rw [hsv, inv_mul_eq_div, le_div_iff₀ hW0]; linarith
  have hs2 : supD 0 (W⁻¹ • v) ≤ 4 := by rw [hsv, inv_mul_le_iff₀ hW0]; linarith
  have e1 := h1 v
  rw [add_zero, hM, add_sub_cancel, ← hy] at e1
  have e2 : T.H 0 (n : ℝ) y ω = T.H 0 ((j - b : ℕ) : ℝ) y ω + T.H ((j - b : ℕ) : ℝ) ((j + b₀ : ℕ) : ℝ) y ω + T.H ((j + b₀ : ℕ) : ℝ) n y ω := by rw [h5 y, h4 y]
  have e3 : |T.H 0 ((j - b : ℕ) : ℝ) y ω - T.H 0 ((j - b : ℕ) : ℝ) z ω| ≤ ε := by
    have h7 : ENNReal.ofReal |T.coarseIncr b z j ω (W⁻¹ • v)| ≤ ENNReal.ofReal ε :=
      ((le_max_left _ _).trans (le_iSup₂_of_le (f := fun x (_ : x ∈ cbox (0 : Space d) 17) => max (ENNReal.ofReal |T.coarseIncr b z j ω x|) (ENNReal.ofReal ‖fderiv ℝ (T.coarseIncr b z j ω) x‖))
        (W⁻¹ • v) ((supD_le_iff (by norm_num)).1 (by linarith)) le_rfl)).trans hs
    rw [ENNReal.ofReal_le_ofReal_iff hε, Setup.coarseIncr, ← hy'] at h7
    exact h7
  have e4 := hB (W⁻¹ • v) hs1 hs2
  rw [← hy'] at e4
  have e5 : ((j + b₀ : ℕ) : ℝ) = (j : ℝ) + b₀ := by push_cast; ring
  change |T.H 0 (n : ℝ) y ω - S'.H 0 ((n - (j + b₀) : ℕ) : ℝ) v ω - _| ≤ _
  rw [hM, ← e1, e2, e5]
  rw [abs_le] at e3 e4 ⊢
  constructor <;> linarith [e3.1, e3.2, e4.1, e4.2]

/-- The tail of `sup |H_m|` on a cube. -/
theorem exists_sup_tail (K : NoiseKernel d) {R : ℝ} (hR : 0 ≤ R) : ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (m : ℕ) (s : ℝ),
    P {ω | ∃ x : Space d, supD 0 x ≤ R ∧ s < |S.H 0 m x ω|} ≤ ENNReal.ofReal (Real.exp (C * (m + 1) - s)) := by
  obtain ⟨C, hC, h⟩ := S05Cor.supBox_moment K hR one_pos
  refine ⟨C, hC, fun {Ω _ P} S m s => ?_⟩
  obtain ⟨h1, h2⟩ := h S m
  have hsub : {ω | ∃ x : Space d, supD 0 x ≤ R ∧ s < |S.H 0 m x ω|} ⊆ {ω | ENNReal.ofReal (Real.exp s) ≤ ENNReal.ofReal (Real.exp (1 * S05Cor.supBox S R m ω))} := by
    rintro ω ⟨x, hx, hs⟩
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h3 := S05Cor.supOn_le_supBox S (A := {x}) (singleton_nonempty x) (R := R) (fun y hy i => by
      rw [mem_singleton_iff.1 hy]
      simpa using (supD_le_iff hR).1 hx i) m ω
    rw [supOn, image_singleton, csSup_singleton] at h3
    linarith
  refine (measure_mono hsub).trans ?_
  have h4 := meas_ge_le_lintegral_div h1 (ENNReal.ofReal_pos.2 (Real.exp_pos s)).ne' ENNReal.ofReal_ne_top
  refine h4.trans ((ENNReal.div_le_div_right h2 _).trans_eq ?_)
  rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos s), ← Real.exp_sub]

/-- **The bad event has small probability.** -/
theorem exists_bad_prob {W : ℝ} (hW : 0 < W) (K : NoiseKernel d) (D₀ : (ℝ≥0 → ℝ) → DepthParam d) {c C : ℝ} (hc : 0 < c) (m₀ : ℕ) (b b₀ : ℕ) {p : ℝ} (hp : 0 < p) :
    ∃ (Λ : ℕ) (s₀ Λ₁ : ℝ), m₀ ≤ Λ ∧ 0 ≤ s₀ ∧ 0 ≤ Λ₁ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (T S' : Setup K P) (X : MeshPoints S' ξ) (B : ℝ≥0 → ℝ) (M : ℕ),
      (∀ m : ℕ, m₀ ≤ m → m ≤ M → P {ω | ¬ X.depth (D₀ B) (M : ℝ≥0) ω ≤ m} ≤ ENNReal.ofReal (C * Real.exp (-c * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2)))) → Λ ≤ M →
      ∀ (z : Space d) (j : ℕ), b ≤ j → P (badA X (D₀ B) W M Λ s₀ ∪ badB T z j b b₀ Λ₁) ≤ ENNReal.ofReal p := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_sup_tail K (show 0 ≤ 7 / 2 * W by positivity)
  obtain ⟨C₂, hC₂, h2⟩ := exists_sup_tail K (show (0 : ℝ) ≤ 4 by norm_num)
  -- `Λ`
  have hlim : Tendsto (fun m : ℕ => C * Real.exp (-c * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2))) atTop (𝓝 0) := by
    have h3 : Tendsto (fun m : ℕ => |C| * Real.exp (c - c * m)) atTop (𝓝 0) := by
      rw [← mul_zero |C|]
      refine (Real.tendsto_exp_atBot.comp ?_).const_mul _
      exact tendsto_atBot_add_const_left _ c (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)) |>.congr fun m => by simp [sub_eq_add_neg]
    refine squeeze_zero_norm (fun m => ?_) h3
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg _)
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    have h4 : 0 < Real.log ((m : ℝ) + 2) := Real.log_pos (by linarith)
    have h5 := Real.log_le_sub_one_of_pos (show 0 < (m : ℝ) + 2 by linarith)
    rw [div_le_iff₀ h4]
    rcases le_or_gt 1 (m : ℝ) with h6 | h6
    · nlinarith [mul_nonneg hc.le (mul_nonneg (sub_nonneg.2 h6) (sub_nonneg.2 h5))]
    · nlinarith [mul_nonneg hc.le (mul_nonneg (sub_nonneg.2 h6.le) h4.le), mul_nonneg hc.le (sq_nonneg (m : ℝ))]
  obtain ⟨Λ, hΛ1, hΛ2⟩ := ((hlim.eventually_lt_const (show 0 < p / 3 by positivity)).and (eventually_ge_atTop m₀)).exists
  have hex : ∀ A q : ℝ, 0 < q → ∃ s : ℝ, 0 ≤ s ∧ Real.exp (A - s) ≤ q := fun A q hq => by
    refine ⟨max 0 (A - Real.log q), le_max_left _ _, ?_⟩
    rw [← Real.exp_log hq, Real.exp_le_exp, Real.exp_log hq]
    linarith [le_max_right 0 (A - Real.log q)]
  obtain ⟨s₀, hs₀, hs⟩ := hex (C₁ * (Λ + 1)) (p / 3 / (Λ + 1)) (by positivity)
  obtain ⟨Λ₁, hΛ₁, hL⟩ := hex (C₂ * ((b + b₀ : ℕ) + 1)) (p / 3) (by positivity)
  refine ⟨Λ, s₀, Λ₁, hΛ2, hs₀, hΛ₁, fun {Ω _ P} T S' X B M hdep hM z j hbj => ?_⟩
  have e1 : P {ω | X.depth (D₀ B) (M : ℝ≥0) ω ≤ Λ}ᶜ ≤ ENNReal.ofReal (p / 3) := (hdep Λ hΛ2 hM).trans (ENNReal.ofReal_le_ofReal hΛ1.le)
  have e2 : P {ω | ∀ l : ℕ, l ≤ Λ → ∀ v : Space d, 3 / 2 * W < supD 0 v → supD 0 v < 7 / 2 * W → |S'.H 0 l v ω| ≤ s₀}ᶜ ≤ ENNReal.ofReal (p / 3) := by
    have hsub : {ω | ∀ l : ℕ, l ≤ Λ → ∀ v : Space d, 3 / 2 * W < supD 0 v → supD 0 v < 7 / 2 * W → |S'.H 0 l v ω| ≤ s₀}ᶜ ⊆
        ⋃ l ∈ Finset.range (Λ + 1), {ω | ∃ x : Space d, supD 0 x ≤ 7 / 2 * W ∧ s₀ < |S'.H 0 l x ω|} := by
      intro ω hω
      rw [mem_compl_iff, mem_ofPred_eq] at hω
      push Not at hω
      obtain ⟨l, hl, v, -, hv, hs⟩ := hω
      exact mem_iUnion₂.2 ⟨l, Finset.mem_range.2 (by omega), v, hv.le, hs⟩
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    calc _ ≤ ∑ _l ∈ Finset.range (Λ + 1), ENNReal.ofReal (p / 3 / (Λ + 1)) := Finset.sum_le_sum fun l hl => by
          refine (h1 S' l s₀).trans (ENNReal.ofReal_le_ofReal (le_trans (Real.exp_le_exp.2 ?_) hs))
          have : (l : ℝ) ≤ Λ := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
          nlinarith
      _ = ENNReal.ofReal (p / 3) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; push_cast; field_simp
  have e3 : P (badB T z j b b₀ Λ₁) ≤ ENNReal.ofReal (p / 3) := by
    obtain ⟨S'', -, hS''⟩ := exists_scaled T (j - b) z
    have h3 := hS'' 0 (b + b₀ : ℕ) (Nat.cast_nonneg _)
    refine le_trans (measure_mono_ae ?_) ((h2 S'' (b + b₀) Λ₁).trans (ENNReal.ofReal_le_ofReal hL))
    filter_upwards [h3] with ω h3 hω
    change ω ∈ badB T z j b b₀ Λ₁ at hω
    rw [badB, mem_compl_iff, mem_ofPred_eq] at hω
    push Not at hω
    obtain ⟨x, -, hx, hs⟩ := hω
    have h2' : (0 : ℝ) < (2 : ℝ) ^ (-(b : ℝ)) := Real.rpow_pos_of_pos two_pos _
    have hj : ((j - b : ℕ) : ℝ) = j - b := Nat.cast_sub hbj
    refine ⟨(2 : ℝ) ^ (-(b : ℝ)) • x, ?_, ?_⟩
    · rw [supD_smul, abs_of_pos h2']
      have h4 : (2 : ℝ) ^ (-(b : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 b.cast_nonneg)
      have h5 : 0 ≤ supD 0 x := norm_nonneg _
      nlinarith
    · have h6 := h3 ((2 : ℝ) ^ (-(b : ℝ)) • x)
      rw [aff, smul_smul, ← Real.rpow_add two_pos, add_zero, show -((j - b : ℕ) : ℝ) + -(b : ℝ) = -(j : ℝ) by rw [hj]; ring,
        show ((j - b : ℕ) : ℝ) + ((b + b₀ : ℕ) : ℝ) = (j : ℝ) + b₀ by rw [hj]; push_cast; ring] at h6
      rw [← h6]; exact hs
  refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans (add_le_add e1 e2)) e3).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

end NonposCharge.Proofs.Occ
