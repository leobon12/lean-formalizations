import PositiveQMetric.S18.C7Rev
import PositiveQMetric.S18.T18PDc3cRatio
import PositiveQMetric.S15.T13ACM

/-!
# O0-Prof: field 4's D/E profile bridge (`T18F4ProfileBridgeC7`, QAUDIT-9 §K′3 item 1)

**Target** (`S18/C7Rev.lean:354`): under `0 < Q p`, for a canonical `PreStrong` pair `D, E` and a
rescaling profile `c` of `E` (the record's), `D` has a rescaling profile `cD` with
`cD r ≤ Kc·c r` and `c r ≤ Kc·cD r` at every radius `r > 0`, for one deterministic `Kc ≥ 1`.

**Route** (`c7r_profileBridge_holds`):
* `cD` from `i11_exists_rescalingProfile` (Theorem 11.1's normalizer ratios,
  `s09_uniformEstimates_holds`);
* Corollary 13.9's two-sided comparison for the canonical pair from the **A-form** bundle,
  `S15.t13acm_pairCor139A` (`c₀ D ≤ E ≤ C₀ D` a.s. on all pairs), with the bundle
  `s21sq_xferA_of_pos` (so the non-A `s18_cor139_of_density` is not used: §K′'s check item);
* one deterministic radius at a time (`c7pb_profile_le_of_comparison`): if `F ≤ M·G` a.s. on all
  pairs, then Lemma 13.2's point-pair lower quantile for `F` in the unit `c^F_R e^{ξ h_R(0)}`
  (`s21sq_canonical_annulus_of_profileA` at radii `R, 2R`) and the uniform point upper tail of `G`
  in the unit `c^G_R e^{ξ h_R(0)}` (`t18pdcr_upper_c` at `(R x₁, R x₂)`) hold together with the
  comparison on a common sample (`t18pdcr_exists_good`, each failure `≤ 1/4`). The common factor
  `e^{ξ h_R(0)}` cancels: `ℓ c^F_R ≤ M m c^G_R`, with `ℓ, m` independent of `R`.

Applied to `E ≤ C₀ D` (`c ≤ K₁ cD`) and `D ≤ c₀⁻¹ E` (`cD ≤ K₂ c`); `Kc := max 1 (max K₁ K₂)`.

Report: `planning/reports/O0-Prof.md`.
-/

set_option autoImplicit false
noncomputable section

namespace PositiveQMetric

open Set MeasureTheory
open scoped _root_.ENNReal
open Assembly Interfaces

/-- `R x₁` has cubical radius `1·R`. -/
theorem c7pb_rad_X1 (p : Parameters) {R : ℝ} (hR : 0 < R) :
    cubicalRadius (R • t18pdcrX1 p) = 1 * R := by
  rw [i11_cubicalRadius_smul, t18pdcr_cubicalRadius_X1, abs_of_pos hR]; ring

/-- `R x₂` has cubical radius `2·R`. -/
theorem c7pb_rad_X2 (p : Parameters) {R : ℝ} (hR : 0 < R) :
    cubicalRadius (R • t18pdcrX2 p) = 2 * R := by
  rw [i11_cubicalRadius_smul, t18pdcr_cubicalRadius_X2, abs_of_pos hR]; ring

/-- **One direction of the bridge.** If `F ≤ M·G` almost surely on all pairs, then the rescaling
profiles satisfy `c^F_R ≤ K·c^G_R` at every radius, with `K` deterministic and independent of `R`.
At each `R`: Lemma 13.2's quantile for `F` at `(R x₁, R x₂)` in the `c^F` unit, the uniform point
upper tail for `G` there in the `c^G` unit, and the comparison meet on one sample; the field factor
`e^{ξ h_R(0)}` cancels. -/
theorem c7pb_profile_le_of_comparison {p : Parameters} (hQ : 0 < Q p) {F G : Rule p}
    {cF cG : ℝ → ℝ} (hcF : I11RescalingProfile p F cF) (hcG : I11RescalingProfile p G cG)
    {M : ℝ} (hM : 0 ≤ M)
    (hcomp : ∀ᵐ h ∂i11Law p, ∀ x y : Space p.d,
      i11Metric F h (x, y) ≤ ENNReal.ofReal M * i11Metric G h (x, y)) :
    ∃ K : ℝ, ∀ R : ℝ, 0 < R → cF R ≤ K * cG R := by
  have H : XferS11InputsA p := s21sq_xferA_of_pos p hQ
  obtain ⟨ℓ, hℓ, hlo⟩ :=
    s21sq_canonical_annulus_of_profileA H hcF one_pos one_lt_two (1 / 4) (by norm_num)
  obtain ⟨m, hm, hup⟩ := t18pdcr_upper_c (S15.canonicalPointUpperTail_of_xferA15 H) hcG
    (t18pdcrX1 p) (t18pdcrX2 p) (1 / 4) (by norm_num)
  refine ⟨M * m / ℓ, fun R hR => ?_⟩
  set A : Set (Distribution p.d) := {h | ¬ ∀ x y : Space p.d, cubicalRadius x = 1 * R →
    cubicalRadius y = 2 * R → ENNReal.ofReal (ℓ * i11RawUnit p cF R 0 h) ≤ i11Metric F h (x, y)}
    with hAdef
  set B : Set (Distribution p.d) := {h | ENNReal.ofReal (m * i11RawUnit p cG R 0 h) <
    G h (R • t18pdcrX1 p, R • t18pdcrX2 p)} with hBdef
  set N : Set (Distribution p.d) := {h | ¬ ∀ x y : Space p.d,
    i11Metric F h (x, y) ≤ ENNReal.ofReal M * i11Metric G h (x, y)} with hNdef
  have hA : i11Law p A ≤ 1 / 4 := (hlo R hR).trans_eq t18pdcr_quarter
  have hB : i11Law p B ≤ 1 / 4 := (hup R hR).trans_eq t18pdcr_quarter
  have hN : i11Law p N = 0 := ae_iff.mp hcomp
  obtain ⟨h, hhA, hhB, hhN⟩ := t18pdcr_exists_good (i11Law p) hA hB hN
  simp only [hAdef, hBdef, hNdef, mem_ofPred_eq, not_lt, not_not] at hhA hhB hhN
  have hx1 := c7pb_rad_X1 p hR
  have hx2 := c7pb_rad_X2 p hR
  have hcFR : 0 < cF R := (hcF R hR).1
  have hcGR : 0 < cG R := (hcG R hR).1
  set e : ℝ := Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h R 0) with he
  have he0 : 0 < e := Real.exp_pos _
  have hchain : ENNReal.ofReal (ℓ * i11RawUnit p cF R 0 h) ≤
      ENNReal.ofReal (M * (m * i11RawUnit p cG R 0 h)) := by
    calc ENNReal.ofReal (ℓ * i11RawUnit p cF R 0 h)
        ≤ i11Metric F h (R • t18pdcrX1 p, R • t18pdcrX2 p) := hhA _ _ hx1 hx2
      _ ≤ ENNReal.ofReal M * i11Metric G h (R • t18pdcrX1 p, R • t18pdcrX2 p) := hhN _ _
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal (m * i11RawUnit p cG R 0 h) := by
          gcongr
          exact hhB
      _ = ENNReal.ofReal (M * (m * i11RawUnit p cG R 0 h)) := (ENNReal.ofReal_mul hM).symm
  have hreal : ℓ * i11RawUnit p cF R 0 h ≤ M * (m * i11RawUnit p cG R 0 h) :=
    (ENNReal.ofReal_le_ofReal_iff (by unfold i11RawUnit; positivity)).mp hchain
  have hreal' : (ℓ * cF R) * e ≤ (M * m * cG R) * e := by
    unfold i11RawUnit at hreal
    rw [← he] at hreal
    linarith
  have hkey : ℓ * cF R ≤ M * m * cG R := le_of_mul_le_mul_right hreal' he0
  rw [div_mul_eq_mul_div, le_div_iff₀ hℓ]
  linarith

/-- **O0-Prof: the D/E profile bridge** (`T18F4ProfileBridgeC7`) holds. For a canonical `PreStrong`
pair and a rescaling profile `c` of `E`, the profile `cD` of `D` from `i11_exists_rescalingProfile`
is within the deterministic factor `Kc ≥ 1` of `c` at every radius, by Corollary 13.9
(`S15.t13acm_pairCor139A`, A-form bundle) and `c7pb_profile_le_of_comparison` in both orders. -/
theorem c7r_profileBridge_holds (p : Parameters) : T18F4ProfileBridgeC7 p := by
  intro hQ D E hD hDpre hE hEpre c hc
  have H : XferS11InputsA p := s21sq_xferA_of_pos p hQ
  have est : UniformEstimates p := s09_uniformEstimates_holds p hQ
  obtain ⟨cD, -, hcD⟩ := i11_exists_rescalingProfile p est hD hDpre
  obtain ⟨c₀, C₀, hc₀, hlow, hup, -⟩ := S15.t13acm_pairCor139A p H est D E hD hDpre hE hEpre
  -- `E ≤ C₀·D` gives `c ≤ K₁·cD`
  obtain ⟨K₁, hK₁⟩ := c7pb_profile_le_of_comparison hQ hc hcD hup.1 hup.2
  -- `c₀·D ≤ E` gives `D ≤ c₀⁻¹·E`, hence `cD ≤ K₂·c`
  have hDE : ∀ᵐ h ∂i11Law p, ∀ x y : Space p.d,
      i11Metric D h (x, y) ≤ ENNReal.ofReal c₀⁻¹ * i11Metric E h (x, y) := by
    filter_upwards [hlow.2] with h hh x y
    have h1 : ENNReal.ofReal c₀ * i11Metric D h (x, y) ≤ i11Metric E h (x, y) := hh x y
    calc i11Metric D h (x, y)
        = ENNReal.ofReal c₀⁻¹ * (ENNReal.ofReal c₀ * i11Metric D h (x, y)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc₀.le), inv_mul_cancel₀ hc₀.ne',
            ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal c₀⁻¹ * i11Metric E h (x, y) := by gcongr
  obtain ⟨K₂, hK₂⟩ := c7pb_profile_le_of_comparison hQ hcD hc (inv_nonneg.mpr hc₀.le) hDE
  refine ⟨cD, hcD, max 1 (max K₁ K₂), le_max_left _ _, fun r hr => ⟨?_, ?_⟩⟩
  · exact (hK₂ r hr).trans (mul_le_mul_of_nonneg_right
      ((le_max_right K₁ K₂).trans (le_max_right _ _)) (hc r hr).1.le)
  · exact (hK₁ r hr).trans (mul_le_mul_of_nonneg_right
      ((le_max_left K₁ K₂).trans (le_max_right _ _)) (hcD r hr).1.le)

#print axioms c7pb_profile_le_of_comparison
#print axioms c7r_profileBridge_holds

end PositiveQMetric
