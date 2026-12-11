import ConformalDimension.Graph.BoundaryComparison
import ConformalDimension.ConfDimAPI.Quasisymmetric
import ConformalDimension.LowerBound

/-!
# Global quasisymmetry and topology of the boundary metric (blueprint A §A8.4 (P6), (P7); packet PA-5)

Standing hypotheses (SH) `D.IsLength`, `[ProperSpace D.Space]`; parameters (PA), `R₀ > 0`; `N` any net system;
`δ = N.bdryMetric hL hP hR₀ : MetricOn D.Space`.

* **(P7)** `D(x, y) ≤ r_K ⇒ δ(x, y) ≤ (2 + 4/η) η⁻¹ (1 − η)^K` and `r_K ≤ D(x, y) ⇒ δ(x, y) ≥ η⁹ η^K` (`K ∈ ℕ`); hence
  the identity `(ℝ^d, D) → (ℝ^d, δ)` is a homeomorphism (`isHomeomorph_bdryMetric_pt`), and `δ` repackages as a
  `ContMetric d` (`bdryContMetric`, blueprint A1.5 via PA-6's `MetricOn.toContMetric`);
* **(P6) global quasisymmetry**: for pairwise distinct `x, y, z`, with `t = D(x, y)/D(x, z)`,
  `δ(x, y)/δ(x, z) ≤ (2 + 4/η) η⁻¹² max(t^{a₁}, t^{a₂})`, `a₁ = log(1 − η)/log α`, `a₂ = log η/log α`
  (`bdryDist_div_le`); hence the frozen `IsQuasisymmetric δ.pt` (`isQuasisymmetric_bdryMetric`, through PD1's
  `isQuasisymmetric_of_dist_div_le` and `powDistortion`).
  Proof: with `k₁, k₂` the scales of `D(x, y)`, `D(x, z)` and `z_i = z_{k_i}(x)`, (8.10) gives
  `δ(x, y) ≤ (2 + 4/η) η⁻¹ π(z₁)` and `δ(x, z) ≥ η⁹ π(z₂)`; AC gives `η² π(z₁) ≤ max(t^{a₁}, t^{a₂}) π(z₂)` from
  `t > α^{k₁ + 1 − k₂}` (`(1 − η)^{m+1} < t^{a₁}` if `k₁ ≥ k₂`, `η^{1−m} < t^{a₂}` if `k₂ ≥ k₁`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology

namespace ConformalDimension.Graph

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open ConformalDimension.Hull

variable {d : ℕ} {D : ContMetric d} {α ζ η R₀ : ℝ}

/-- `b^s < t^{log b / log a}` whenever `a^s < t` (`0 < a < 1`, `0 < b < 1`): `a^{log b/log a} = b`. -/
theorem rpow_lt_rpow_logDiv {a b s t : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (ht : a ^ s < t) : b ^ s < t ^ (Real.log b / Real.log a) := by
  have hla : Real.log a < 0 := Real.log_neg ha0 ha1
  have hlb : Real.log b < 0 := Real.log_neg hb0 hb1
  have hc : 0 < Real.log b / Real.log a := div_pos_of_neg_of_neg hlb hla
  have hac : a ^ (Real.log b / Real.log a) = b := by
    have e : Real.log a * (Real.log b / Real.log a) = Real.log b := by
      rw [mul_comm]
      exact div_mul_cancel₀ (Real.log b) hla.ne
    rw [Real.rpow_def_of_pos ha0, e, Real.exp_log hb0]
  calc b ^ s = (a ^ (Real.log b / Real.log a)) ^ s := by rw [hac]
    _ = (a ^ s) ^ (Real.log b / Real.log a) := by
        rw [← Real.rpow_mul ha0.le, ← Real.rpow_mul ha0.le, mul_comm]
    _ < t ^ (Real.log b / Real.log a) := Real.rpow_lt_rpow (Real.rpow_nonneg ha0.le s) ht hc

namespace NetSystem

variable (N : NetSystem D α ζ η R₀)

/-- **(P7)**, upper half: `D(x, y) ≤ r_K` (`K ∈ ℕ`) ⇒ `δ(x, y) ≤ (2 + 4/η) η⁻¹ (1 − η)^K`. -/
theorem bdryDist_le_of_metric_le (hL : D.IsLength) [ProperSpace D.Space] (hP : ParamsA α ζ η) (hR₀ : 0 < R₀)
    {x y : Rd d} {K : ℕ} (h : D.1 (x, y) ≤ rScale α R₀ K) :
    N.bdryDist x y ≤ (2 + 4 / η) / η * (1 - η) ^ K := by
  have hη0 := hP.eta_pos
  have hc : 0 ≤ (2 + 4 / η) / η := by positivity
  by_cases hxy : x = y
  · subst hxy
    rw [N.bdryDist_self hP hR₀]
    exact mul_nonneg hc (pow_nonneg (by linarith [hP.eta_lt_one]) _)
  obtain ⟨k, hk1, hk2⟩ := hP.exists_scale hR₀ (D.apply_pos hxy)
  have hKk : (K : ℤ) ≤ k := hP.le_of_rScale_lt hR₀ hk1 h
  have h1 := (N.bdryDist_comparison hL hP hR₀ hk1 hk2 (z := N.near k x) rfl (N.metric_near_le k x)).2
  have h2 := Vtx.pi_le_pow_of_le hP hR₀ (v := N.near k x) (K := K) hKk
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hc)

/-- **(P7)**, lower half: `r_K ≤ D(x, y)` (`K ∈ ℕ`) ⇒ `η⁹ η^K ≤ δ(x, y)`. -/
theorem pow_le_bdryDist_of_le_metric (hL : D.IsLength) [ProperSpace D.Space] (hP : ParamsA α ζ η) (hR₀ : 0 < R₀)
    {x y : Rd d} {K : ℕ} (h : rScale α R₀ K ≤ D.1 (x, y)) : η ^ 9 * η ^ K ≤ N.bdryDist x y := by
  have hxy : x ≠ y := by
    rintro rfl
    rw [D.apply_self] at h
    linarith [hP.r_pos hR₀ K]
  obtain ⟨k, hk1, hk2⟩ := hP.exists_scale hR₀ (D.apply_pos hxy)
  have hkK : k ≤ K := hP.le_of_rScale_le hR₀ h hk2
  have h1 := (N.bdryDist_comparison hL hP hR₀ hk1 hk2 (z := N.near k x) rfl (N.metric_near_le k x)).1
  have h2 := Vtx.pow_le_pi_of_le hP hR₀ (v := N.near k x) (K := K) hkK
  exact (mul_le_mul_of_nonneg_left h2 (pow_nonneg hP.eta_pos.le 9)).trans h1

/-- **(P7) topology**: the identity `(ℝ^d, D) → (ℝ^d, δ)` is a homeomorphism. -/
theorem isHomeomorph_bdryMetric_pt (hL : D.IsLength) [ProperSpace D.Space] (hP : ParamsA α ζ η) (hR₀ : 0 < R₀) :
    IsHomeomorph (N.bdryMetric hL hP hR₀).pt := by
  have hη0 := hP.eta_pos
  have hη1 := hP.eta_lt_one
  have hcont : Continuous (N.bdryMetric hL hP hR₀).pt := by
    rw [Metric.continuous_iff]
    intro b ε hε
    have hC : 0 < (2 + 4 / η) / η := by positivity
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hε hC) (show 1 - η < 1 by linarith)
    refine ⟨rScale α R₀ K, hP.r_pos hR₀ K, fun a ha => ?_⟩
    have ha' : D.1 (a, b) < rScale α R₀ K := ha
    have h := N.bdryDist_le_of_metric_le hL hP hR₀ (x := a) (y := b) (K := K) ha'.le
    show N.bdryDist a b < ε
    rw [lt_div_iff₀ hC] at hK
    linarith
  have hinv : Continuous fun x : (N.bdryMetric hL hP hR₀).Space => D.pt x := by
    refine Metric.continuous_iff.2 fun b ε hε => ?_
    obtain ⟨K, hK⟩ := hP.exists_rScale_lt hR₀ hε
    refine ⟨η ^ 9 * η ^ K, by positivity, fun a ha => ?_⟩
    have ha' : N.bdryDist a b < η ^ 9 * η ^ K := ha
    show D.1 (a, b) < ε
    by_contra hge
    push Not at hge
    have := N.pow_le_bdryDist_of_le_metric hL hP hR₀ (x := a) (y := b) (K := K) (hK.le.trans hge)
    linarith
  exact isHomeomorph_iff_exists_inverse.2 ⟨hcont, fun x => D.pt x, fun _ => rfl, fun _ => rfl, hinv⟩

/-- **(P6)** The quasisymmetry ratio bound: for `x ≠ y`, `x ≠ z`, with `t = D(x, y)/D(x, z)`,
`δ(x, y)/δ(x, z) ≤ (2 + 4/η) η⁻¹² max(t^{log(1 − η)/log α}, t^{log η/log α})`. -/
theorem bdryDist_div_le (hL : D.IsLength) [ProperSpace D.Space] (hP : ParamsA α ζ η) (hR₀ : 0 < R₀)
    {x y z : Rd d} (hxy : x ≠ y) (hxz : x ≠ z) :
    N.bdryDist x y / N.bdryDist x z ≤ (2 + 4 / η) / η ^ 12 *
      max ((D.1 (x, y) / D.1 (x, z)) ^ (Real.log (1 - η) / Real.log α))
        ((D.1 (x, y) / D.1 (x, z)) ^ (Real.log η / Real.log α)) := by
  set t := D.1 (x, y) / D.1 (x, z) with ht
  set T := max (t ^ (Real.log (1 - η) / Real.log α)) (t ^ (Real.log η / Real.log α)) with hT
  have hη0 := hP.eta_pos
  have hη1 := hP.eta_lt_half
  have hα0 := hP.alpha_pos
  have hα1 := hP.alpha_lt_one
  have hdxy := D.apply_pos hxy
  have hdxz := D.apply_pos hxz
  have htpos : 0 < t := div_pos hdxy hdxz
  have hT0 : 0 ≤ T := le_max_of_le_left (Real.rpow_nonneg htpos.le _)
  obtain ⟨k₁, h11, h12⟩ := hP.exists_scale hR₀ hdxy
  obtain ⟨k₂, h21, h22⟩ := hP.exists_scale hR₀ hdxz
  have hA := (N.bdryDist_comparison hL hP hR₀ h11 h12 (z := N.near k₁ x) rfl (N.metric_near_le k₁ x)).2
  have hB := (N.bdryDist_comparison hL hP hR₀ h21 h22 (z := N.near k₂ x) rfl (N.metric_near_le k₂ x)).1
  have hp₁ := Vtx.pi_pos hP (N.near k₁ x)
  have hp₂ := Vtx.pi_pos hP (N.near k₂ x)
  -- `t > α^{k₁ + 1 − k₂}`
  have hratio : α ^ (((k₁ + 1 - k₂ : ℤ)) : ℝ) < t := by
    rw [ht, lt_div_iff₀ hdxz]
    have e : α ^ (((k₁ + 1 - k₂ : ℤ)) : ℝ) * rScale α R₀ k₂ = rScale α R₀ (k₁ + 1) := by
      unfold rScale
      rw [Int.cast_sub, Real.rpow_sub hα0]
      have : 0 < α ^ ((k₂ : ℤ) : ℝ) := Real.rpow_pos_of_pos hα0 _
      field_simp
    calc α ^ (((k₁ + 1 - k₂ : ℤ)) : ℝ) * D.1 (x, z) ≤ α ^ (((k₁ + 1 - k₂ : ℤ)) : ℝ) * rScale α R₀ k₂ :=
          mul_le_mul_of_nonneg_left h22 (Real.rpow_nonneg hα0.le _)
      _ = rScale α R₀ (k₁ + 1) := e
      _ < D.1 (x, y) := h11
  -- the key comparison `η² π(z₁) ≤ T π(z₂)`
  have hkey : η ^ 2 * (N.near k₁ x).pi ≤ T * (N.near k₂ x).pi := by
    rcases le_or_gt (D.1 (x, y)) (D.1 (x, z)) with hle | hlt
    · have hk : k₂ ≤ k₁ := hP.le_of_rScale_lt hR₀ h11 (hle.trans h22)
      obtain ⟨-, -, hAC⟩ := Vtx.anc_comparison hP hR₀ (x := x) hk (z' := N.near k₁ x) (z'' := N.near k₂ x) rfl
        rfl (N.metric_near_le k₁ x) (N.metric_near_le k₂ x)
      set m := (k₁ - k₂).toNat with hm
      have hmz : ((m : ℤ)) = k₁ - k₂ := Int.toNat_of_nonneg (by omega)
      have hs : (((k₁ + 1 - k₂ : ℤ)) : ℝ) = ((m + 1 : ℕ) : ℝ) := by
        rw [show k₁ + 1 - k₂ = ((m + 1 : ℕ) : ℤ) by push_cast; omega, Int.cast_natCast]
      have h1 := rpow_lt_rpow_logDiv hα0 hα1 (show 0 < 1 - η by linarith) (show 1 - η < 1 by linarith) hratio
      rw [hs, Real.rpow_natCast] at h1
      have h2 : (1 - η) ^ (m + 1) ≤ T := h1.le.trans (le_max_left _ _)
      have h3 : η ^ 2 * (N.near k₁ x).pi ≤ (1 - η) * (η * (N.near k₁ x).pi) := by
        have : 0 ≤ η * (N.near k₁ x).pi * (1 - 2 * η) := mul_nonneg (mul_nonneg hη0.le hp₁.le) (by linarith)
        nlinarith [this]
      calc η ^ 2 * (N.near k₁ x).pi ≤ (1 - η) * (η * (N.near k₁ x).pi) := h3
        _ ≤ (1 - η) * ((1 - η) ^ m * (N.near k₂ x).pi) := mul_le_mul_of_nonneg_left hAC (by linarith)
        _ = (1 - η) ^ (m + 1) * (N.near k₂ x).pi := by ring
        _ ≤ T * (N.near k₂ x).pi := mul_le_mul_of_nonneg_right h2 hp₂.le
    · have hk : k₁ ≤ k₂ := hP.le_of_rScale_lt hR₀ h21 (hlt.le.trans h12)
      obtain ⟨-, hAC, -⟩ := Vtx.anc_comparison hP hR₀ (x := x) hk (z' := N.near k₂ x) (z'' := N.near k₁ x) rfl
        rfl (N.metric_near_le k₂ x) (N.metric_near_le k₁ x)
      set m := (k₂ - k₁).toNat with hm
      have hmz : ((m : ℤ)) = k₂ - k₁ := Int.toNat_of_nonneg (by omega)
      have hs : (((k₁ + 1 - k₂ : ℤ)) : ℝ) = 1 - (m : ℝ) := by
        rw [show k₁ + 1 - k₂ = 1 - (m : ℤ) by omega]
        push_cast
        ring
      have h1 := rpow_lt_rpow_logDiv hα0 hα1 hη0 (show η < 1 by linarith) hratio
      rw [hs] at h1
      have h2 : η ^ (1 - (m : ℝ)) ≤ T := h1.le.trans (le_max_right _ _)
      have he : η ^ (1 - (m : ℝ)) * η ^ (m + 1) = η ^ 2 := by
        rw [← Real.rpow_natCast η (m + 1), ← Real.rpow_add hη0, ← Real.rpow_natCast η 2]
        congr 1
        push_cast
        ring
      have hpos : 0 ≤ η ^ (1 - (m : ℝ)) := Real.rpow_nonneg hη0.le _
      calc η ^ 2 * (N.near k₁ x).pi = η ^ (1 - (m : ℝ)) * (η ^ (m + 1) * (N.near k₁ x).pi) := by
            rw [← mul_assoc, he]
        _ ≤ η ^ (1 - (m : ℝ)) * (N.near k₂ x).pi := mul_le_mul_of_nonneg_left hAC hpos
        _ ≤ T * (N.near k₂ x).pi := mul_le_mul_of_nonneg_right h2 hp₂.le
  have hBpos : 0 < N.bdryDist x z := lt_of_lt_of_le (by positivity) hB
  rw [div_le_iff₀ hBpos]
  have hC0 : 0 ≤ (2 + 4 / η) / η ^ 12 := by positivity
  have e : (2 + 4 / η) / η = (2 + 4 / η) / η ^ 12 * η ^ 9 * η ^ 2 := by
    field_simp
  calc N.bdryDist x y ≤ (2 + 4 / η) / η * (N.near k₁ x).pi := hA
    _ = (2 + 4 / η) / η ^ 12 * η ^ 9 * (η ^ 2 * (N.near k₁ x).pi) := by rw [e]; ring
    _ ≤ (2 + 4 / η) / η ^ 12 * η ^ 9 * (T * (N.near k₂ x).pi) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = (2 + 4 / η) / η ^ 12 * T * (η ^ 9 * (N.near k₂ x).pi) := by ring
    _ ≤ (2 + 4 / η) / η ^ 12 * T * N.bdryDist x z := mul_le_mul_of_nonneg_left hB (mul_nonneg hC0 hT0)

/-- **(P6) Global quasisymmetry**: the identity `(ℝ^d, D) → (ℝ^d, δ)` is quasisymmetric (frozen
`IsQuasisymmetric`), with distortion `t ↦ (2 + 4/η) η⁻¹² max(t^{log(1−η)/log α}, t^{log η/log α})`. -/
theorem isQuasisymmetric_bdryMetric (hL : D.IsLength) [ProperSpace D.Space] (hP : ParamsA α ζ η) (hR₀ : 0 < R₀) :
    IsQuasisymmetric (N.bdryMetric hL hP hR₀).pt := by
  have hη0 := hP.eta_pos
  have hη1 := hP.eta_lt_half
  have hla : Real.log α < 0 := Real.log_neg hP.alpha_pos hP.alpha_lt_one
  have ha₁ : 0 < Real.log (1 - η) / Real.log α :=
    div_pos_of_neg_of_neg (Real.log_neg (by linarith) (by linarith)) hla
  have ha₂ : 0 < Real.log η / Real.log α := div_pos_of_neg_of_neg (Real.log_neg hη0 (by linarith)) hla
  exact isQuasisymmetric_of_dist_div_le (N.isHomeomorph_bdryMetric_pt hL hP hR₀) (by positivity) ha₁ ha₂
    fun x y z hxy hxz _ => N.bdryDist_div_le hL hP hR₀ hxy hxz

/-- **A1.5 for `δ`**: the boundary metric repackaged as a continuous metric on `ℝ^d` inducing the Euclidean topology. -/
def bdryContMetric (hL : D.IsLength) [ProperSpace D.Space] (hP : ParamsA α ζ η) (hR₀ : 0 < R₀) : ContMetric d :=
  MetricOn.toContMetric (N.bdryMetric hL hP hR₀)
    (isHomeomorph_pt_comp_of_isQuasisymmetric D _ (N.isQuasisymmetric_bdryMetric hL hP hR₀))

@[simp] theorem bdryContMetric_apply (hL : D.IsLength) [ProperSpace D.Space] (hP : ParamsA α ζ η) (hR₀ : 0 < R₀)
    (p : Rd d × Rd d) : (N.bdryContMetric hL hP hR₀).1 p = N.bdryDist p.1 p.2 := rfl

end NetSystem

end ConformalDimension.Graph
