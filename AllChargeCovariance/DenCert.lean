import AllChargeCovariance.DenLab
import AllChargeCovariance.SkeCert

/-!
# The certificates seen from a label

`cert_seen`: seen from the label `(z, j)`, `z = centerAt j y`, outside an event of small probability, for all `J ≥ J₀` at most `J/4` of the labels in `[J, 2J]` at points of `cbox 0 20` are not certified for
the pair `(M, D̄)`. From `Cer.CertifiedWindows` and `Ske.LowerWindows` with `i = j`, `R = 20`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric HigherDimLQGMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace AllChargeCovariance.Den

/-- A sum of the bounds for the windows `J ≥ J₀`. -/
theorem tail_union {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℕ → Set Ω} {C : ℝ} {Js : ℕ} (h : ∀ J, Js ≤ J → P (B J) ≤ ENNReal.ofReal (C * (1 / 2) ^ J)) {J₀ : ℕ} (hJ : Js ≤ J₀) :
    P (⋃ J ∈ Ici J₀, B J) ≤ ENNReal.ofReal (2 * |C| * (1 / 2) ^ J₀) := by
  have hs : HasSum (fun n : ℕ => |C| * (1 / 2) ^ J₀ * (1 / 2 : ℝ) ^ n) (|C| * (1 / 2) ^ J₀ * 2) := hasSum_geometric_two.mul_left _
  calc P (⋃ J ∈ Ici J₀, B J) ≤ P (⋃ n : ℕ, B (J₀ + n)) := measure_mono (iUnion₂_subset fun J hJ' => by
        obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (mem_Ici.1 hJ')
        exact subset_iUnion (fun n => B (J₀ + n)) n)
    _ ≤ ∑' n : ℕ, P (B (J₀ + n)) := measure_iUnion_le _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (|C| * (1 / 2) ^ J₀ * (1 / 2 : ℝ) ^ n) := ENNReal.tsum_le_tsum fun n => (h _ (by omega)).trans (ENNReal.ofReal_le_ofReal (by
        rw [pow_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) (by positivity)))
    _ = ENNReal.ofReal (|C| * (1 / 2) ^ J₀ * 2) := by rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable, hs.tsum_eq]
    _ = _ := by congr 1; ring

/-- The labels `(l)` seen from depth `j` are the labels `j + l`. -/
theorem count_shift {j J : ℕ} {θ : ℝ} {R : ℕ → Prop} (h : (Set.ncard {n : ℕ | j + J ≤ n ∧ n ≤ j + 2 * J ∧ R n} : ℝ) ≤ θ) : (Set.ncard {l : ℕ | J ≤ l ∧ l ≤ 2 * J ∧ R (j + l)} : ℝ) ≤ θ := by
  refine le_trans ?_ h
  rw [← Set.ncard_image_of_injective _ (add_right_injective j)]
  refine Nat.cast_le.2 (Set.ncard_le_ncard ?_ ((finite_Icc (j + J) (j + 2 * J)).subset fun n hn => ⟨hn.1, hn.2.1⟩))
  rintro _ ⟨l, ⟨h1, h2, h3⟩, rfl⟩
  exact ⟨Nat.add_le_add_left h1 _, Nat.add_le_add_left h2 _, h3⟩

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {X : Distribution d → LSCMetric (Space d)}

theorem cert_seen (hE : Cer.CertifiedWindows K ξ X) {R₀ : ℝ} (hL : Ske.LowerWindows K ξ X R₀) : ∃ L : ℕ, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {p : Space d} (hp : p ≠ 0), R₀ ≤ ‖p‖ →
    ∀ M : Ω → ExtMetric (Space d), Ske.IsChartMet X (charge K ξ) hp P S.Hfine M → (∀ᵐ ω ∂P, Ske.Off (Ske.win d) (M ω)) → ∀ ε₀ : ℝ≥0∞, 0 < ε₀ → ∃ J₀ : ℕ, ∀ (y : Space d) (j : ℕ) (b : Ω → ℝ),
      P {ω | ¬ ∀ J : ℕ, J₀ ≤ J → ∀ x ∈ cbox (0 : Space d) 20, (Set.ncard {l : ℕ | J ≤ l ∧ l ≤ 2 * J ∧ ¬ LabelCertified ξ (charge K ξ) (Cer.kapX K ξ) (Cer.kapX K ξ)
        (lev (S.levels ω) (centerAt j y) j (b ω)) (zm ξ (Cer.kapX K ξ) (b ω) (M ω) (centerAt j y) j) (zm ξ (Cer.kapX K ξ) (b ω) (S.barMet X ω) (centerAt j y) j) L ⊤ (centerAt l x) l} : ℝ) ≤ 1 / 4 * J} ≤ ε₀ := by
  obtain ⟨L₁, J₁, C₁, h₁⟩ := hE (1 / 8) (by norm_num) 1
  obtain ⟨L₂, J₂, C₂, hL₂, h₂⟩ := hL (1 / 8) (by norm_num) 1
  refine ⟨max L₁ L₂, fun {Ω _ P} S {p} hp hpR M hM hoff ε₀ hε => ?_⟩
  set C : ℝ := |C₁ * (20 : ℕ) ^ d| + |C₂ * (20 : ℕ) ^ d| with hC
  have ht : Tendsto (fun J : ℕ => ENNReal.ofReal (2 * |C| * (1 / 2) ^ J)) atTop (𝓝 0) := by
    have h1 := ENNReal.tendsto_ofReal ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul (2 * |C|))
    simpa using h1
  obtain ⟨J₀, hJ₀, hJt⟩ := ((eventually_ge_atTop (max (max J₁ J₂) 8)).and (ht.eventually (gt_mem_nhds hε))).exists
  have hJ1 : J₁ ≤ J₀ := (le_max_left _ _).trans ((le_max_left _ _).trans hJ₀)
  have hJ2 : J₂ ≤ J₀ := (le_max_right _ _).trans ((le_max_left _ _).trans hJ₀)
  have hJ8 : 8 ≤ J₀ := (le_max_right _ _).trans hJ₀
  refine ⟨J₀, fun y j b => ?_⟩
  set z := centerAt (j : ℤ) y with hz
  let B : ℕ → Set Ω := fun J => {ω | ¬ ∀ x ∈ cbox z ((2 : ℝ) ^ (-(j : ℝ)) * (20 : ℕ)), (Set.ncard {n : ℕ | j + J ≤ n ∧ n ≤ j + 2 * J ∧
      ¬ LabelCertified ξ (charge K ξ) (Cer.kapX K ξ) (Cer.kapX K ξ) (S.levels ω) (S.barMet X ω) (S.barMet X ω) L₁ ⊤ (centerAt n x) n} : ℝ) ≤ 1 / 8 * J} ∪
    {ω | ¬ ∀ x ∈ cbox z ((2 : ℝ) ^ (-(j : ℝ)) * (20 : ℕ)), x ∈ cbox 0 2 → (Set.ncard {n : ℕ | j + J ≤ n ∧ n ≤ j + 2 * J ∧
      ¬ Ske.LabelLower ξ (charge K ξ) (Cer.kapX K ξ) (S.levels ω) (M ω) L₂ (centerAt n x) n} : ℝ) ≤ 1 / 8 * J}
  have hB : ∀ J, max J₁ J₂ ≤ J → P (B J) ≤ ENNReal.ofReal (C * (1 / 2) ^ J) := fun J hJ => by
    have k1 := h₁ S z j 20 J (by norm_num) ((le_max_left _ _).trans hJ)
    have k2 := h₂ S hp hpR M hM z j 20 J (by norm_num) ((le_max_right _ _).trans hJ)
    have e : (2 : ℝ) ^ (-((1 : ℝ) * J)) = (1 / 2) ^ J := by rw [one_mul, Real.rpow_neg two_pos.le, Real.rpow_natCast, one_div, inv_pow]
    rw [e] at k1 k2
    refine (measure_union_le _ _).trans ((add_le_add (k1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))))
      (k2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))))).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
  have hU := (tail_union hB (max_le hJ1 hJ2)).trans hJt.le
  refine (measure_mono_ae ?_).trans hU
  filter_upwards [hoff] with ω ho hω
  by_contra hno
  have hno' : ∀ J, J₀ ≤ J → ω ∉ B J := fun J hJ h => hno (mem_iUnion₂.2 ⟨J, hJ, h⟩)
  refine hω fun J hJ x hx => ?_
  have h3 := hno' J hJ
  simp only [B, mem_union, mem_ofPred_eq, not_or, not_not] at h3
  obtain ⟨g1, g2⟩ := h3
  set x' := z + (2 : ℝ) ^ (-(j : ℝ)) • x with hx'
  have hx'z : x' ∈ cbox z ((2 : ℝ) ^ (-(j : ℝ)) * (20 : ℕ)) := fun i => by
    have := hx i
    simp only [PiLp.zero_apply, sub_zero] at this
    simp only [hx', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left, abs_mul, abs_of_pos (tpos (-(j : ℝ)))]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast this) (tpos _).le
  have a1 := count_shift (g1 x' hx'z)
  have a2 : (Set.ncard {l : ℕ | J ≤ l ∧ l ≤ 2 * J ∧ ¬ Ske.LabelLower ξ (charge K ξ) (Cer.kapX K ξ) (S.levels ω) (M ω) L₂ (centerAt (j + l : ℕ) x') (j + l)} : ℝ) ≤ 1 / 8 * J := by
    by_cases hx2 : x' ∈ cbox 0 2
    · exact count_shift (R := fun n => ¬ Ske.LabelLower ξ (charge K ξ) (Cer.kapX K ξ) (S.levels ω) (M ω) L₂ (centerAt n x') n) (g2 x' hx'z hx2)
    · have h0 : {l : ℕ | J ≤ l ∧ l ≤ 2 * J ∧ ¬ Ske.LabelLower ξ (charge K ξ) (Cer.kapX K ξ) (S.levels ω) (M ω) L₂ (centerAt (j + l : ℕ) x') (j + l)} = ∅ :=
        eq_empty_of_forall_notMem fun l hl => hl.2.2 (Ske.labelLower_off ho hx2 (by have := hl.1; omega) L₂)
      rw [h0, ncard_empty, Nat.cast_zero]; positivity
  refine (Ske.count_and a1 a2 fun l _ h h' => ?_).trans (le_of_eq (by ring))
  rw [certified_comp (kap_add K ξ), hz, centerAt_comp, ← hz, ← hx']
  exact Ske.cert_pair h h' hL₂

end AllChargeCovariance.Den
