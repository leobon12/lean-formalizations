import PositiveQMetric.S03.SourceLabels

/-!
# SV-03.8: the source good-mesh event and uniform probability constants

This module applies the already proved fine-label locality and finite-range
Peierls estimate to the actual modified labels of paper (3.3). It constructs
one event for the fixed terminal cutoff, with the exact tail (3.4), and
includes the common probability-one regular-split event.
Source: Proposition 3.3, text lines 794–827.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal
namespace PositiveQMetric

/-- A fixed sufficiently high quantile supplies all numerical Peierls
premises, uniformly in the field, coupling parameter, and cutoffs. -/
theorem high_quantile_peierls_constants (d R : ℕ) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ < 1 ∧ ∃ ε θ : ℝ≥0∞, θ ≤ 1 ∧
      ε ≤ θ ^ ((R + 1) ^ d) ∧ (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹ ∧
      ∀ q : ℝ, q₀ < q → q < 1 →
        (1 + (13 : ℝ≥0∞) ^ d) * (2 * d * (1 - ENNReal.ofReal q)) ≤ ε := by
  let t : ℝ := (2 * (3 : ℝ) ^ d)⁻¹
  let e : ℝ := t ^ ((R + 1) ^ d)
  let A : ℝ := (1 + (13 : ℝ) ^ d) * (2 * d)
  let δ : ℝ := e / (2 * (A + 1))
  have htpos : 0 < t := by dsimp [t]; positivity
  have htone : t ≤ 1 := by
    have hp : (1 : ℝ) ≤ (3 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    dsimp [t]
    apply (inv_le_one₀ (by positivity : (0 : ℝ) < 2 * 3 ^ d)).mpr
    nlinarith
  have hepos : 0 < e := pow_pos htpos _
  have heone : e ≤ 1 := pow_le_one₀ htpos.le htone
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hden : 0 < 2 * (A + 1) := by positivity
  have hδpos : 0 < δ := div_pos hepos hden
  have hδhalf : δ ≤ 1 / 2 := by
    apply (div_le_iff₀ hden).mpr
    nlinarith
  refine ⟨1 - δ, by linarith, by linarith, ENNReal.ofReal e, ENNReal.ofReal t,
    ENNReal.ofReal_le_one.mpr htone, ?_, ?_, ?_⟩
  · rw [← ENNReal.ofReal_pow htpos.le]
  · have heq : (3 : ℝ) ^ d * t = 2⁻¹ := by
      dsimp [t]
      field_simp
    calc
      (3 : ℝ≥0∞) ^ d * ENNReal.ofReal t = ENNReal.ofReal ((3 : ℝ) ^ d * t) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
        norm_num
      _ = 2⁻¹ := by
        rw [heq, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
      _ ≤ 2⁻¹ := le_rfl
  · intro q hq hq1
    have hq0 : 0 ≤ q := by linarith
    have hAdelta : A * δ ≤ e := by
      dsimp [δ]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hden).mpr
      nlinarith [mul_nonneg hepos.le hA]
    have hfail : A * (1 - q) ≤ e :=
      (mul_le_mul_of_nonneg_left (show 1 - q ≤ δ by linarith) hA).trans hAdelta
    have hpbad : (1 + (13 : ℝ≥0∞) ^ d) * (2 * d * (1 - ENNReal.ofReal q)) =
        ENNReal.ofReal (A * (1 - q)) := by
      dsimp [A]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_add (by norm_num) (by positivity),
        ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_sub 1 hq0]
      norm_num
      ring
    rw [hpbad]
    exact ENNReal.ofReal_le_ofReal hfail

/-- On valid successive cutoffs the routing array is exactly the source
nice label, formed after the exterior modifications. -/
theorem cutoffNiceLabels_eq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℝ≥0 → Ω → C(Space d, ℝ))
    (F : CutoffPair → Ω → C(Space d, ℝ)) (ξ q : ℝ) (Wplus : Set (Space d))
    {m n : ℕ} (hmn : m < n) :
    cutoffNiceLabels P X F ξ q Wplus n m = fineNiceLabel P X F ξ q Wplus m n hmn := by
  unfold cutoffNiceLabels fineNiceLabel
  rw [cutoffGoodLabels_eq P X F ξ q Wplus hmn.le,
    cutoffGoodLabels_eq P X F ξ q Wplus hmn]

private theorem peierls_properties_univ {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (R N m : ℕ) (ε : ℝ≥0∞) :
    (∀ v : Zd d, MeasurableSet (univ : Set Ω)) ∧
      (∀ v : Zd d, P (univ : Set Ω)ᶜ ≤ ε) ∧
      ProductBound P (fun _ : Zd d => (univ : Set Ω)ᶜ) R ∧
      ∀ ω, {v : Zd d | ω ∉ (univ : Set Ω)} ⊆
        (↑(boxF (0 : Zd d) (N * 2 ^ m)) : Set (Zd d)) := by
  refine ⟨fun _ => MeasurableSet.univ, fun _ => by simp, ?_, fun _ _ h => False.elim (h (mem_univ _))⟩
  intro S _
  by_cases hS : S = ∅
  · subst S
    simp
  · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have he : (⋂ a ∈ S, (univ : Set Ω)ᶜ) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ω hω
      exact (mem_iInter.mp (mem_iInter.mp hω v) hv) (mem_univ ω)
    rw [he, measure_empty]
    exact bot_le

/-- SV-03.8, the actual event of (3.4): one high-quantile threshold and
constants work uniformly in the coupling parameter, cutoffs and endpoints.
The event is fixed in `n`; only its displayed finite range of levels is
intersected. Its probability-one regular component retains every split. -/
theorem good_mesh_event {d : ℕ} (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) {ρ : Mollifier d}
    {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F)
    (hsym : ConvolutionSymmetryInput P X) (hX : ∀ t, Measurable (X t))
    {R_K Rρ : ℝ} (hloc : FineRestrictionInput P W F R_K Rρ)
    (z : Space d) (R : ℝ) :
    ∃ q₀ c C : ℝ, ∃ B : ℕ, 0 < q₀ ∧ q₀ < 1 ∧ 0 < c ∧ 0 < C ∧ 1 ≤ B ∧
      ∀ ξ q : ℝ, q₀ < q → q < 1 → ∀ M n : ℕ, M ≤ n →
        MeasurableSet (sourceGoodMeshEvent P ρ H X F ξ q (DGZ.cbox z R) M n) ∧
        (P (sourceGoodMeshEvent P ρ H X F ξ q (DGZ.cbox z R) M n)ᶜ).toReal ≤
          C * (∑' m : ℕ, if M - 1 ≤ m then
            (2 : ℝ) ^ (d * m) * Real.exp (-c * (1 + (m : ℝ)) ^ 2) else 0) ∧
        ∀ ω ∈ sourceGoodMeshEvent P ρ H X F ξ q (DGZ.cbox z R) M n,
          ω ∈ regularSplitEvent P ρ H X F ∧ ∀ m ∈ Finset.Ico (M - 1) n,
            SmallClusters {v | ω ∈ cutoffGoodLabels P X F ξ q (DGZ.cbox z R) n m v}
              (B * (1 + m) ^ 2) ∧
            SmallClusters {v | ω ∈ cutoffNiceLabels P X F ξ q (DGZ.cbox z R) n m v}
              (B * (1 + m) ^ 2) := by
  obtain ⟨Rstar, N, hprops⟩ := fine_mesh_label_properties hd P hW h210 hsym hX hloc z R
  obtain ⟨q₀, hq₀pos, hq₀one, ε, θ, hθ, hεθ, h3, hqε⟩ :=
    high_quantile_peierls_constants d Rstar
  refine ⟨q₀, Real.log 2, 2 * (2 * (N : ℝ) + 1) ^ d, 2,
    hq₀pos, hq₀one, Real.log_pos (by norm_num), by positivity, by omega, ?_⟩
  intro ξ q hq hq1 M n _hMn
  have hq0 : 0 < q := hq₀pos.trans hq
  have hpbad := hqε q hq hq1
  obtain ⟨hg, hn⟩ := hprops ξ q hq0 hq1 n
  let Good : ℕ → Zd d → Set Ω := fun m v =>
    if m < n then cutoffGoodLabels P X F ξ q (DGZ.cbox z R) n m v else univ
  let Nice : ℕ → Zd d → Set Ω := fun m v =>
    if m < n then cutoffNiceLabels P X F ξ q (DGZ.cbox z R) n m v else univ
  let Props := fun (Label : Zd d → Set Ω) (m : ℕ) =>
    (∀ v, MeasurableSet (Label v)) ∧ (∀ v, P (Label v)ᶜ ≤ ε) ∧
      ProductBound P (fun v => (Label v)ᶜ) Rstar ∧
      ∀ ω, {v | ω ∉ Label v} ⊆ (↑(boxF (0 : Zd d) (N * 2 ^ m)) : Set (Zd d))
  have hG : ∀ m, Props (Good m) m := by
    intro m
    by_cases hm : m < n
    · have hgm := hg m hm.le
      have hge : Good m = fineGoodLabel P X F ξ q (DGZ.cbox z R) m n hm.le := by
        funext v
        simp only [Good, if_pos hm, cutoffGoodLabels_eq P X F ξ q (DGZ.cbox z R) hm.le]
      rw [hge]
      exact ⟨hgm.1, fun v => (hgm.2.1 v).trans hpbad, hgm.2.2.1, hgm.2.2.2⟩
    · simpa only [Props, Good, if_neg hm] using peierls_properties_univ P Rstar N m ε
  have hN : ∀ m, Props (Nice m) m := by
    intro m
    by_cases hm : m < n
    · have hnm := hn m hm
      have hne : Nice m = fineNiceLabel P X F ξ q (DGZ.cbox z R) m n hm := by
        funext v
        simp only [Nice, if_pos hm, cutoffNiceLabels_eq P X F ξ q (DGZ.cbox z R) hm]
      rw [hne]
      exact ⟨hnm.1, fun v => (hnm.2.1 v).trans hpbad, hnm.2.2.1, hnm.2.2.2⟩
    · simpa only [Props, Nice, if_neg hm] using peierls_properties_univ P Rstar N m ε
  have hprob := good_mesh_event_of_peierls P (regularSplitEvent P ρ H X F)
    (measurableSet_regularSplitEvent P ρ H X F) (regularSplitEvent_compl_null h210)
    Good Nice (fun m => (hG m).1) (fun m => (hN m).1) Rstar N ε θ hθ hεθ h3
    (fun m => (hG m).2.1) (fun m => (hN m).2.1)
    (fun m => (hG m).2.2.1) (fun m => (hN m).2.2.1)
    (fun m v ω hv => mem_boxF.mp ((hG m).2.2.2 ω hv))
    (fun m v ω hv => mem_boxF.mp ((hN m).2.2.2 ω hv)) M n
  have hevent : goodMeshEvent (regularSplitEvent P ρ H X F) Good Nice M n =
      sourceGoodMeshEvent P ρ H X F ξ q (DGZ.cbox z R) M n := by
    ext ω
    simp only [sourceGoodMeshEvent, goodMeshEvent, mem_inter_iff, mem_setOf_eq]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro m
    apply forall_congr'
    intro hm
    have hmn := (Finset.mem_Ico.mp hm).2
    simp only [Good, Nice, if_pos hmn]
  rw [hevent] at hprob
  refine ⟨hprob.1, ?_, ?_⟩
  · simpa only [meshTailWeight] using hprob.2
  · intro ω hω
    exact hω

end PositiveQMetric
