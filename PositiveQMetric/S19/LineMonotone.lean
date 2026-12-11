import PositiveQMetric.S01.Scaling
import PositiveQMetric.S05.PathCosts
import PositiveQMetric.Metric.LowerSemicontinuous
import Mathlib.Topology.MetricSpace.Sequences

/-!
# SV-19.7: strictly increasing, continuous Gaussian-line distances

Lemma 13.34, paper p. 86, text lines 4557–4566: "Choose a nonnegative smooth
Cameron–Martin direction `f` supported in the Euclidean ball of radius `1/2`
about `0`, and bounded below by `c > 0` on a closed annular band separating `0`
from `e₁`. ... For `X(t) = E_{h+tf}(0,e₁;B₂)` the Weyl rule gives finiteness,
continuity and, for `t₂ > t₁`,
`X(t₂) ≥ X(t₁) + (e^{ξc(t₂−t₁)} − 1) E_{h+t₁f}(across the band) > X(t₁)`.
The same lower crossing shows `X(t) → ∞` as `t → ∞`."

Blueprint `SV-19.7`. This module is the deterministic metric part, for an
arbitrary separating extended metric `D` on `ℝ^d` whose identity to the
Euclidean carrier is continuous, and the actual weighted path infimum
`X(t) = weightedDistOn D (exp(ξ t F)) U (0,y)` (which is the actual internal
distance of `D_{h+tF}` in `U` by the Weyl rule, `ExtMetric.internal_weighted`).

The source's band `{a ≤ |x| ≤ b}` is replaced by the closed ball `{|x| ≤ ρ}`
around the starting point `0`; every path from `0` to a point outside it
spends its initial piece in that ball (first hitting of `{ρ ≤ |x|}`), so the
crossing is "from `0` across the band `|x| = ρ`". This is the same argument with
the band's inner radius equal to zero; it needs no separate band-crossing
compactness (`s19_line_band_inequality`). The positive crossing constant is
`Y = inf {D(0,z) : ρ ≤ |z|}` (`s19_iInf_far_pos` proves `Y > 0` from Euclidean
boundedness of metric-bounded sets and lower semicontinuity). Continuity is
`s19_lineDist_le_mul`: `X(t) ≤ e^{ξ|t−s|} X(s)` for `0 ≤ F ≤ 1`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- The Gaussian-line distance `t ↦ (e^{ξ t F}·D)(x,y;U)` of SV-19.7. -/
def s19LineDist (D : ExtMetric (Space d)) (ξ : ℝ) (F : Space d → ℝ)
    (U : Set (Space d)) (x y : Space d) (t : ℝ) : ℝ≥0∞ :=
  D.weightedDistOn (fun z => Real.exp (ξ * (t * F z))) U (x, y)

/-- Positive constant weights factor out of the weighted path length. -/
theorem s19_weightedLen_const_mul {α : Type*} (D : ExtMetric α) (w : α → ℝ)
    {c : ℝ} (hc : 0 < c) (P : ℝ → α) (a b : ℝ) :
    D.weightedLen (fun z => c * w z) P a b = ENNReal.ofReal c * D.weightedLen w P a b :=
  weightedLength_mul_positive (w ∘ D.val) (D.pt ∘ P) hc a b

/-- Positive constant weights factor out of the weighted path infimum,
including empty families and infinite values. -/
theorem s19_weightedDistOn_const_mul {α : Type*} (D : ExtMetric α) (w : α → ℝ)
    (U : Set α) {c : ℝ} (hc : 0 < c) (x y : α) :
    D.weightedDistOn (fun z => c * w z) U (x, y) =
      ENNReal.ofReal c * D.weightedDistOn w U (x, y) := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  rw [D.weightedDistOn_eq_iInf_weightedLen, D.weightedDistOn_eq_iInf_weightedLen]
  simp only [ENNReal.mul_iInf_of_ne hc0 ENNReal.ofReal_ne_top,
    s19_weightedLen_const_mul D w hc]

/-- SV-19.7, continuity: `X(t) ≤ e^{ξ|t−s|} X(s)` when `0 ≤ F ≤ 1`. -/
theorem s19_lineDist_le_mul (D : ExtMetric (Space d)) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (F : Space d → ℝ) (hF0 : ∀ z, 0 ≤ F z) (hF1 : ∀ z, F z ≤ 1)
    (U : Set (Space d)) (x y : Space d) (s t : ℝ) :
    s19LineDist D ξ F U x y t ≤
      ENNReal.ofReal (Real.exp (ξ * |t - s|)) * s19LineDist D ξ F U x y s := by
  unfold s19LineDist
  rw [← s19_weightedDistOn_const_mul D _ U (Real.exp_pos _)]
  apply D.weightedDistOn_mono_weight U
  intro z _
  rw [← Real.exp_add, Real.exp_le_exp]
  have h1 : (t - s) * F z ≤ |t - s| := by
    calc (t - s) * F z ≤ |t - s| * F z :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (hF0 z)
      _ ≤ |t - s| * 1 := mul_le_mul_of_nonneg_left (hF1 z) (abs_nonneg _)
      _ = |t - s| := mul_one _
  nlinarith [mul_le_mul_of_nonneg_left h1 hξ]

/-- SV-19.7, the quantitative crossing inequality
`X(t₁) + (e^{ξt₂} − e^{ξt₁})·Y ≤ X(t₂)` for `t₁ ≤ t₂`, where
`Y = inf {D(0,z) : ρ ≤ |z|}` and `F = 1` on the closed ball of radius `ρ`.
It holds first for each admissible path, then for the infimum. -/
theorem s19_line_band_inequality (D : ExtMetric (Space d)) (hval : Continuous D.val)
    {ξ : ℝ} (hξ : 0 < ξ) (F : Space d → ℝ) (hF0 : ∀ z, 0 ≤ F z)
    {ρ : ℝ} (hρ : 0 < ρ) (hF1 : ∀ z, ‖z‖ ≤ ρ → F z = 1)
    (U : Set (Space d)) {y : Space d} (hy : ρ < ‖y‖) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    s19LineDist D ξ F U 0 y t₁ +
        ENNReal.ofReal (Real.exp (ξ * t₂) - Real.exp (ξ * t₁)) *
          (⨅ z ∈ {z : Space d | ρ ≤ ‖z‖}, D (0, z)) ≤
      s19LineDist D ξ F U 0 y t₂ := by
  unfold s19LineDist
  conv_rhs => rw [D.weightedDistOn_eq_iInf_weightedLen]
  refine le_iInf fun P => le_iInf fun hc => le_iInf fun h0 => le_iInf fun h1 =>
    le_iInf fun hU => ?_
  set w₁ : Space d → ℝ := fun z => Real.exp (ξ * (t₁ * F z))
  set w₂ : Space d → ℝ := fun z => Real.exp (ξ * (t₂ * F z))
  have hPc : ContinuousOn P (Icc 0 1) := hval.comp_continuousOn hc
  -- first hitting time of `{ρ ≤ |z|}`
  set S : Set ℝ := Icc (0 : ℝ) 1 ∩ P ⁻¹' {z | ρ ≤ ‖z‖}
  have hSc : IsClosed S :=
    hPc.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_le continuous_const continuous_norm)
  have h1S : (1 : ℝ) ∈ S := ⟨⟨zero_le_one, le_rfl⟩, by
    simp only [mem_preimage, mem_setOf_eq, h1]; exact hy.le⟩
  have hSbdd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
  set τ := sInf S
  have hτS : τ ∈ S := hSc.csInf_mem ⟨1, h1S⟩ hSbdd
  have hτ0 : 0 < τ := by
    rcases (hτS.1.1).lt_or_eq with h | h
    · exact h
    · exfalso
      have := hτS.2
      rw [← h] at this
      simp only [mem_preimage, mem_setOf_eq, h0, norm_zero] at this
      linarith
  have hτ1 : τ ≤ 1 := hτS.1.2
  have hbefore : ∀ s ∈ Ico 0 τ, ‖P s‖ ≤ ρ := by
    intro s hs
    have hsS : s ∉ S := notMem_of_lt_csInf hs.2 hSbdd
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, (hs.2.le.trans hτ1)⟩
    by_contra hcon
    exact hsS ⟨hsI, le_of_lt (not_le.mp hcon)⟩
  set T : Set ℝ := Icc (0 : ℝ) 1 ∩ P ⁻¹' {z | ‖z‖ ≤ ρ}
  have hTc : IsClosed T :=
    hPc.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_le continuous_norm continuous_const)
  have hIcoT : Ico 0 τ ⊆ T := fun s hs =>
    ⟨⟨hs.1, hs.2.le.trans hτ1⟩, hbefore s hs⟩
  have hIccT : Icc 0 τ ⊆ T := by
    rw [← closure_Ico hτ0.ne]
    exact hTc.closure_subset_iff.mpr hIcoT
  have hFone : ∀ s ∈ Icc 0 τ, F (P s) = 1 := fun s hs => hF1 _ (hIccT hs).2
  -- weights on the initial piece and after it
  have hw₂ : ∀ s ∈ Icc 0 τ, Real.exp (ξ * t₂) ≤ w₂ (P s) := by
    intro s hs; simp only [w₂, hFone s hs, mul_one, le_refl]
  have hw₁ : ∀ s ∈ Icc 0 τ, w₁ (P s) ≤ Real.exp (ξ * t₁) := by
    intro s hs; simp only [w₁, hFone s hs, mul_one, le_refl]
  have hw₁₂ : ∀ s ∈ Icc τ 1, w₁ (P s) ≤ w₂ (P s) := by
    intro s _
    simp only [w₁, w₂, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_right ht (hF0 (P s))
    nlinarith
  have hlen₂ : ENNReal.ofReal (Real.exp (ξ * t₂)) * D.len P 0 τ ≤ D.weightedLen w₂ P 0 τ :=
    HigherDimLQGMetric.ofReal_mul_curveLength_le_weightedLength hτ0.le hw₂
  have hlen₁ : D.weightedLen w₁ P 0 τ ≤ ENNReal.ofReal (Real.exp (ξ * t₁)) * D.len P 0 τ :=
    HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength hw₁
  have htail : D.weightedLen w₁ P τ 1 ≤ D.weightedLen w₂ P τ 1 :=
    HigherDimLQGMetric.weightedLength_mono_weight hw₁₂
  have hsplit₁ : D.weightedLen w₁ P 0 τ + D.weightedLen w₁ P τ 1 = D.weightedLen w₁ P 0 1 :=
    HigherDimLQGMetric.weightedLength_add hτ0.le hτ1
  have hsplit₂ : D.weightedLen w₂ P 0 τ + D.weightedLen w₂ P τ 1 = D.weightedLen w₂ P 0 1 :=
    HigherDimLQGMetric.weightedLength_add hτ0.le hτ1
  -- the crossing lower bound on the initial piece
  have hY : (⨅ z ∈ {z : Space d | ρ ≤ ‖z‖}, D (0, z)) ≤ D.len P 0 τ := by
    calc (⨅ z ∈ {z : Space d | ρ ≤ ‖z‖}, D (0, z)) ≤ D (0, P τ) :=
          iInf₂_le (P τ) hτS.2
      _ = D (P 0, P τ) := by rw [h0]
      _ ≤ D.len P 0 τ := D.le_len P hτ0.le
  -- the base path is admissible for `t₁`
  have hcurve : D.IsCurve P 0 1 := ⟨zero_le_one, hc⟩
  have hadm : D.weightedDistOn w₁ U (0, y) ≤ D.weightedLen w₁ P 0 1 := by
    have := D.weightedDistOn_le_weightedLen w₁ U hcurve hU
    rwa [h0, h1] at this
  have hexp : Real.exp (ξ * t₁) ≤ Real.exp (ξ * t₂) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hξ.le)
  have hsplitexp : ENNReal.ofReal (Real.exp (ξ * t₂)) =
      ENNReal.ofReal (Real.exp (ξ * t₁)) +
        ENNReal.ofReal (Real.exp (ξ * t₂) - Real.exp (ξ * t₁)) := by
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (sub_nonneg.mpr hexp)]
    congr 1; ring
  calc D.weightedDistOn w₁ U (0, y) +
        ENNReal.ofReal (Real.exp (ξ * t₂) - Real.exp (ξ * t₁)) *
          (⨅ z ∈ {z : Space d | ρ ≤ ‖z‖}, D (0, z))
      ≤ (D.weightedLen w₁ P 0 τ + D.weightedLen w₁ P τ 1) +
          ENNReal.ofReal (Real.exp (ξ * t₂) - Real.exp (ξ * t₁)) * D.len P 0 τ := by
        rw [hsplit₁]; gcongr
    _ ≤ (ENNReal.ofReal (Real.exp (ξ * t₁)) * D.len P 0 τ + D.weightedLen w₂ P τ 1) +
          ENNReal.ofReal (Real.exp (ξ * t₂) - Real.exp (ξ * t₁)) * D.len P 0 τ := by
        gcongr
    _ = ENNReal.ofReal (Real.exp (ξ * t₂)) * D.len P 0 τ + D.weightedLen w₂ P τ 1 := by
        rw [hsplitexp, add_mul]; ring
    _ ≤ D.weightedLen w₂ P 0 τ + D.weightedLen w₂ P τ 1 := by gcongr
    _ = D.weightedLen w₂ P 0 1 := hsplit₂

/-- The crossing constant is positive: a separating lsc metric whose
metric-bounded sets are Euclidean bounded keeps `0` at positive distance from
`{ρ ≤ |z|}`. -/
theorem s19_iInf_far_pos (D : LSCMetric (Space d))
    (hB : ∀ A : Set (Space d), (∃ R : NNReal, ∀ x ∈ A, ∀ y ∈ A, D (x, y) ≤ R) →
      Bornology.IsBounded A)
    {ρ : ℝ} (hρ : 0 < ρ) :
    0 < ⨅ z ∈ {z : Space d | ρ ≤ ‖z‖}, D (0, z) := by
  by_contra hcon
  have hzero : (⨅ z ∈ {z : Space d | ρ ≤ ‖z‖}, D (0, z)) = 0 := by
    simpa [pos_iff_ne_zero] using hcon
  have hseq : ∀ n : ℕ, ∃ z : Space d, ρ ≤ ‖z‖ ∧ D (0, z) < ((n : ℝ≥0∞) + 1)⁻¹ := by
    intro n
    have hlt : (⨅ z ∈ {z : Space d | ρ ≤ ‖z‖}, D (0, z)) < ((n : ℝ≥0∞) + 1)⁻¹ := by
      rw [hzero]; exact ENNReal.inv_pos.mpr (by simp)
    obtain ⟨z, hz⟩ := iInf_lt_iff.mp hlt
    obtain ⟨hzm, hz⟩ := iInf_lt_iff.mp hz
    exact ⟨z, hzm, hz⟩
  choose z hzρ hzD using hseq
  have hle1 : ∀ n, D (0, z n) ≤ 1 := fun n =>
    (hzD n).le.trans (ENNReal.inv_le_one.mpr (by simp))
  have hbdd : Bornology.IsBounded (range z) := by
    apply hB
    refine ⟨2, ?_⟩
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    calc D (z m, z n) ≤ D (z m, 0) + D (0, z n) := D.toExtMetric.triangle _ _ _
      _ = D (0, z m) + D (0, z n) := by
        have hcm : D (z m, 0) = D (0, z m) := D.toExtMetric.comm (z m) 0
        rw [hcm]
      _ ≤ 1 + 1 := add_le_add (hle1 m) (hle1 n)
      _ = ((2 : NNReal) : ℝ≥0∞) := by norm_num
  obtain ⟨zs, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded hbdd (fun n => mem_range_self n)
  have hρzs : ρ ≤ ‖zs‖ :=
    ge_of_tendsto (continuous_norm.tendsto zs |>.comp hlim) (Eventually.of_forall fun n => hzρ _)
  have hD0 : Tendsto (fun n => D (0, z (φ n))) atTop (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := ENNReal.exists_inv_nat_lt hε.ne'
    filter_upwards [eventually_ge_atTop N] with n hn
    calc D (0, z (φ n)) ≤ ((φ n : ℝ≥0∞) + 1)⁻¹ := (hzD _).le
      _ ≤ (N : ℝ≥0∞)⁻¹ := by
        apply ENNReal.inv_le_inv.mpr
        have : (N : ℝ≥0∞) ≤ φ n := by exact_mod_cast hn.trans (hφ.id_le n)
        exact this.trans le_self_add
      _ ≤ ε := hN.le
  have hpos : 0 < D (0, zs) := by
    apply pos_iff_ne_zero.mpr
    intro h0
    have := (D.toExtMetric.eq_zero_iff 0 zs).mp h0
    rw [← this, norm_zero] at hρzs
    linarith
  obtain ⟨y, hy0, hyz⟩ := exists_between hpos
  have hev : ∀ᶠ n in atTop, y < D (0, z (φ n)) :=
    (D.lowerSemicontinuous (0, zs) y hyz).filter_mono
      (tendsto_const_nhds.prodMk_nhds hlim) |>.mono fun n hn => hn
  have hev2 : ∀ᶠ n in atTop, D (0, z (φ n)) < y := hD0 (gt_mem_nhds hy0)
  obtain ⟨n, h1, h2⟩ := (hev.and hev2).exists
  exact lt_asymm h1 h2

end PositiveQMetric

#print axioms PositiveQMetric.s19_weightedDistOn_const_mul
#print axioms PositiveQMetric.s19_lineDist_le_mul
#print axioms PositiveQMetric.s19_line_band_inequality
#print axioms PositiveQMetric.s19_iInf_far_pos
