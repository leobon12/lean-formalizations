import LFPPSmallDisorder.S1.Main
import LFPPSmallDisorder.Bridge.MedianExponent
import LFPPSmallDisorder.Lower.KappaTwo
import HigherDimLFPP.Frozen.DimensionComparison
import HigherDimLFPP.Var.Theorem11
import HigherDimLFPP.Var.PSD

/-!
# ROOT — Assembly of SD Theorem 1.1 (early-start form)

Packet ROOT of `planning/PACKETS-LS.md` (ruling LS20, early start).  The frozen anchor is still `DRAFT_SORRY` and its
provider is written only once every input is unconditional, so this file neither imports nor names the anchor.  It proves
the anchor's statement, written out verbatim, as `theorem11_main_of`, from the two not-yet-landed packet headlines taken
verbatim as hypotheses:
* `hU11` — the probe headline `P_U11_meanMaxAction_heat_le` (SD (2.20) times `m^{2/3}`);
* `hP5d` — the probe headline `P_P5d_liminf_kappa_ge` (SD §5.6, (1.9)#liminf, eventual form).
The landed inputs are used directly: `P_B4_bridge_median_exponent` and `sdB4_lfppLimit` (B4), `S1d_kappa_upper_of` /
`P_S1d_kappa_le_of_meanMaxAction` (S1d), `P_LE_kappa_two_lower` (LE), and the sealed host theorems
`HigherDimLFPP.dimension_comparison`, `HigherDimLFPP.Var.lemma23_real`, `HigherDimLFPP.Var.gCov_psdOn_Vg`.

Witness: `k := HigherDimLFPP.kappa`, `ξ₀ := 1`, `λ(ξ) := 1 − ξ Q_d(ξ)` (`Q_d = HigherDimLQGMetric.distExp d`).

Node map (graph `planning/graph/DEPGRAPH.md`):
* `SD:eq1.15`, `SD:eq1.15#psd` — `Root.eq1_15_psd` (the covariance (1.15) is PSD on every finite family of `V_{n,d}`);
* `SD:eq1.17` — `Root.eq1_17` (`0 ≤ A_{n,d}`, `A_{n,d} ≠ ⊥`, `A_{n,d} ≠ ⊤`);
* `SD:eq1.18` — `Root.eq1_18` (`A_{n,d}/(n log 2) → κ_d = inf_n A_{n,d}/(n log 2)`, `κ_d > 0`, `κ_d` is (1.7));
* `SD:eq1.19` — `Root.eq1_19` (subadditivity);
* `SD:eq3.14` and its four steps — `Root.eq3_14` (`A_{n,d} ≥ (d − 1)^{2/3} A_{n,2}`, the sealed Lemma 2.3 of [1]) and
  `Root.eq3_14_kappa` (its `κ` form, `HigherDimLFPP.dimension_comparison`);
* `SD:eq1.8-lower` — `Root.kappa_lower` (unconditional);
* `SD:eq1.8-upper` — `Root.kappa_upper_of` (on `hU11`);
* `SD:eq1.9` — `Root.kappa_limit_of` (on `hU11`, `hP5d`);
* `SD:thm1.1#witness`, `SD:thm1.1#xi0-quantifier` — `Root.witness` (for every admissible `φ`);
* `SD:thm1.1#admissible-phi` — not needed: the halves are stated about `κ_d` (G1's A8) and `Root.witness` holds for
  every admissible `φ` (plan §2, end of A-5);
* `SD:thm1.1` — `theorem11_main_of`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace LFPPSmallDisorder

open HigherDimLFPP (Rd lfppDistance A kappa Vg gCov)
open HigherDimLQGMetric (TestRd DistRd normLGFLaw testAffinePull distExp)

namespace Root

/-! ## Section 1 definitions: (1.15)–(1.19) -/

/-- **`SD:eq1.15`, `SD:eq1.15#psd`**: the covariance `C(f, g) = π ∫₀¹ (|f| + |g| − |f − g|)` of (1.15) is positive
semidefinite on every finite family of `V_{n,d}` (so the Gaussian process `G_d` exists under F1). -/
theorem eq1_15_psd (d n : ℕ) (F : Finset (Vg (Rd (d - 1)) n)) :
    LQGDimension.PSDOn F (fun f g => gCov (f : ℝ → Rd (d - 1)) g) :=
  HigherDimLFPP.Var.gCov_psdOn_Vg n F

/-- **`SD:eq1.17`**: `A_{n,d}` (the F1 supremum) is well defined, `0 ≤ A_{n,d} < ∞`. -/
theorem eq1_17 (d : ℕ) (hd : 2 ≤ d) (n : ℕ) : 0 ≤ A n d ∧ A n d ≠ ⊥ ∧ A n d ≠ ⊤ :=
  ⟨HigherDimLFPP.Var.A_nonneg n d, (sdB4_lfppLimit hd).1 n⟩

/-- **`SD:eq1.19`**: `A_{n+r,d} ≤ A_{n,d} + A_{r,d}`. -/
theorem eq1_19 (d : ℕ) (hd : 2 ≤ d) (n r : ℕ) : A (n + r) d ≤ A n d + A r d :=
  (sdB4_lfppLimit hd).2.1 n r

/-- **`SD:eq1.18`**: `A_{n,d}/(n log 2) → κ_d`, `κ_d = inf_{n ≥ 1} A_{n,d}/(n log 2)` (the definition of
`HigherDimLFPP.kappa`), `κ_d ∈ (0, ∞)`, and `κ_d` is the coefficient (1.7): `(1 − ξ Q_d(ξ))/ξ^{4/3} → κ_d`. -/
theorem eq1_18 (d : ℕ) (hd : 2 ≤ d) :
    Tendsto (fun n : ℕ => (A n d).toReal / ((n : ℝ) * Real.log 2)) atTop (𝓝 (kappa d)) ∧
    kappa d = ⨅ n : ℕ+, (A n d).toReal / ((n : ℝ) * Real.log 2) ∧
    0 < kappa d ∧
    Tendsto (fun ξ : ℝ => (1 - ξ * distExp d ξ) / ξ ^ (4 / 3 : ℝ)) (𝓝[>] 0) (𝓝 (kappa d)) :=
  ⟨(sdB4_lfppLimit hd).2.2.1, rfl, (sdB4_lfppLimit hd).2.2.2.1, (sdB4_lfppLimit hd).2.2.2.2⟩

/-! ## (3.14) and the lower half -/

/-- **`SD:eq3.14`** (with `#coordinate-domination`, `#sf-comparison`, `#separation`, `#amplitude-scaling`):
`A_{n,d} ≥ (d − 1)^{2/3} A_{n,2}` (sealed Lemma 2.3 of [1], real form). -/
theorem eq3_14 (d : ℕ) (hd : 2 ≤ d) (n : ℕ) :
    ((d : ℝ) - 1) ^ (2 / 3 : ℝ) * (A n 2).toReal ≤ (A n d).toReal :=
  (HigherDimLFPP.Var.lemma23_real hd n).1

/-- **`SD:eq3.14`**, `κ` form: `(d − 1)^{2/3} κ₂ ≤ κ_d` (sealed `HigherDimLFPP.dimension_comparison`). -/
theorem eq3_14_kappa (d : ℕ) (hd : 2 ≤ d) : ((d : ℝ) - 1) ^ (2 / 3 : ℝ) * kappa 2 ≤ kappa d :=
  (HigherDimLFPP.dimension_comparison d hd).1

/-- **`SD:eq1.8-lower`**: `0.19967021 (d − 1)^{2/3} < κ_d` (LE and (3.14)). -/
theorem kappa_lower (d : ℕ) (hd : 2 ≤ d) : (0.19967021 : ℝ) * ((d : ℝ) - 1) ^ (2 / 3 : ℝ) < kappa d := by
  have h2 := P_LE_kappa_two_lower
  have hc := eq3_14_kappa d hd
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : (0 : ℝ) < ((d : ℝ) - 1) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  calc (0.19967021 : ℝ) * ((d : ℝ) - 1) ^ (2 / 3 : ℝ)
      = ((d : ℝ) - 1) ^ (2 / 3 : ℝ) * 0.19967021 := by ring
    _ < ((d : ℝ) - 1) ^ (2 / 3 : ℝ) * kappa 2 := mul_lt_mul_of_pos_left h2 hpos
    _ ≤ kappa d := hc

/-! ## The upper half and the limit (early start: U11, P5d as hypotheses) -/

/-- **`SD:eq1.8-upper`**, early-start form: U11's probe headline as the hypothesis `hU11`. -/
theorem kappa_upper_of
    (hU11 : ∀ (m : ℕ) (_ : 1 ≤ m), ∃ c : ℝ, ∀ ε ∈ Ioo (0 : ℝ) 1,
      meanMaxAction m 1 (heatLineCov m ε) ≤
        ((((m : ℝ) ^ (2 / 3 : ℝ) * Cinf) * Real.log ε⁻¹ + c : ℝ) : EReal))
    (d : ℕ) (hd : 2 ≤ d) : kappa d ≤ Cinf * ((d : ℝ) - 1) ^ (2 / 3 : ℝ) :=
  S1d_kappa_upper_of hU11 d hd

/-- **`SD:eq1.9`**, early-start form: U11's and P5d's probe headlines as hypotheses. -/
theorem kappa_limit_of
    (hU11 : ∀ (m : ℕ) (_ : 1 ≤ m), ∃ c : ℝ, ∀ ε ∈ Ioo (0 : ℝ) 1,
      meanMaxAction m 1 (heatLineCov m ε) ≤
        ((((m : ℝ) ^ (2 / 3 : ℝ) * Cinf) * Real.log ε⁻¹ + c : ℝ) : EReal))
    (hP5d : ∀ (θ : ℝ) (_ : 0 < θ),
      ∀ᶠ d : ℕ in atTop, Cinf - θ ≤ kappa d / ((d : ℝ) - 1) ^ (2 / 3 : ℝ)) :
    Tendsto (fun d : ℕ => kappa d / ((d : ℝ) - 1) ^ (2 / 3 : ℝ)) atTop (𝓝 Cinf) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [hP5d ((Cinf - a) / 2) (by linarith)] with d hd
    linarith
  · filter_upwards [eventually_ge_atTop 2] with d hd
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hpos : (0 : ℝ) < ((d : ℝ) - 1) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have hu := kappa_upper_of hU11 d hd
    calc kappa d / ((d : ℝ) - 1) ^ (2 / 3 : ℝ) ≤ Cinf := by
          rw [div_le_iff₀ hpos]; exact hu
      _ < b := hb

/-! ## The witness (1.7) for every admissible mollifier -/

/-- **`SD:thm1.1#witness`, `SD:thm1.1#xi0-quantifier`**: for every admissible `φ`, `ξ₀ = 1` and
`λ(ξ) = 1 − ξ Q_d(ξ)` realize the iterated limit (1.5), (1.7) with value `κ_d` (B4 and [1] Theorem 1.1). -/
theorem witness (d : ℕ) (hd : 2 ≤ d) (φ : TestRd d)
    (h0 : ∀ x : Rd d, 0 ≤ φ x) (hr : ∀ x y : Rd d, ‖x‖ = ‖y‖ → φ x = φ y) (h1 : ∫ x : Rd d, φ x = 1) :
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∃ lam : ℝ → ℝ,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀,
        Tendsto
          (fun ε : ℝ => Real.log (sInf {m : ℝ | (2 : ℝ≥0∞)⁻¹ ≤ normLGFLaw d
            {h : DistRd d | lfppDistance d ξ
              (fun x : Rd d => (ε ^ d)⁻¹ * h (testAffinePull (-ε) x φ)) ≤ m}}) / Real.log ε)
          (𝓝[>] 0) (𝓝 (lam ξ))) ∧
      Tendsto (fun ξ : ℝ => lam ξ / ξ ^ (4 / 3 : ℝ)) (𝓝[>] 0) (𝓝 (kappa d)) :=
  ⟨1, one_pos, fun ξ => 1 - ξ * distExp d ξ,
    fun ξ hξ => P_B4_bridge_median_exponent d hd φ h0 hr h1 ξ hξ.1, (sdB4_lfppLimit hd).2.2.2.2⟩

end Root

/-! ## SD Theorem 1.1 -/

/-- **SD Theorem 1.1** (`SD:thm1.1`), early-start form: the frozen anchor's statement, verbatim, from U11's and P5d's
probe headlines (`hU11`, `hP5d`); every other input has landed unconditionally. -/
theorem theorem11_main_of
    (hU11 : ∀ (m : ℕ) (_ : 1 ≤ m), ∃ c : ℝ, ∀ ε ∈ Ioo (0 : ℝ) 1,
      meanMaxAction m 1 (heatLineCov m ε) ≤
        ((((m : ℝ) ^ (2 / 3 : ℝ) * Cinf) * Real.log ε⁻¹ + c : ℝ) : EReal))
    (hP5d : ∀ (θ : ℝ) (_ : 0 < θ),
      ∀ᶠ d : ℕ in atTop, Cinf - θ ≤ kappa d / ((d : ℝ) - 1) ^ (2 / 3 : ℝ)) :
    ∃ k : ℕ → ℝ,
      (∀ d : ℕ, 2 ≤ d → ∀ φ : TestRd d,
        (∀ x : Rd d, 0 ≤ φ x) → (∀ x y : Rd d, ‖x‖ = ‖y‖ → φ x = φ y) → ∫ x : Rd d, φ x = 1 →
        ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∃ lam : ℝ → ℝ,
          (∀ ξ ∈ Ioo (0 : ℝ) ξ₀,
            Tendsto
              (fun ε : ℝ => Real.log (sInf {m : ℝ | (2 : ℝ≥0∞)⁻¹ ≤ normLGFLaw d
                {h : DistRd d | lfppDistance d ξ
                  (fun x : Rd d => (ε ^ d)⁻¹ * h (testAffinePull (-ε) x φ)) ≤ m}}) / Real.log ε)
              (𝓝[>] 0) (𝓝 (lam ξ))) ∧
          Tendsto (fun ξ : ℝ => lam ξ / ξ ^ (4 / 3 : ℝ)) (𝓝[>] 0) (𝓝 (k d))) ∧
      (∀ d : ℕ, 2 ≤ d →
        (0.19967021 : ℝ) * ((d : ℝ) - 1) ^ (2 / 3 : ℝ) < k d ∧
          k d ≤ 3 * Real.pi ^ (2 / 3 : ℝ) / 2 ^ (7 / 3 : ℝ) * ((d : ℝ) - 1) ^ (2 / 3 : ℝ)) ∧
      Tendsto (fun d : ℕ => k d / ((d : ℝ) - 1) ^ (2 / 3 : ℝ)) atTop
        (𝓝 (3 * Real.pi ^ (2 / 3 : ℝ) / 2 ^ (7 / 3 : ℝ))) :=
  ⟨fun d => kappa d, fun d hd φ h0 hr h1 => Root.witness d hd φ h0 hr h1,
    fun d hd => ⟨Root.kappa_lower d hd, Root.kappa_upper_of hU11 d hd⟩, Root.kappa_limit_of hU11 hP5d⟩

end LFPPSmallDisorder
