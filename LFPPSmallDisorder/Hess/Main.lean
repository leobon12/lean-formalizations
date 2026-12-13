import LFPPSmallDisorder.Hess.Edge
import LFPPSmallDisorder.Hess.Sphere
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# H8 — Theorem HESS and SD (5.10) (packet P-LS-H8)

Packet H8 of `planning/PACKETS-LS.md`; source LS-HESS §1.3, §7.1 (`blueprint/LS-HESS.md`), §9 HF1–HF4; SD l. 983–1006.

Theorem HESS (eventual form, finite families): for `M ≥ 3`, `a, h > 0`, `ε ∈ (0, 1)`, `µ₀ ≥ 0`, `q > 0` and every
`θ > 0`, eventually in `m` there is a finite family `S` of configurations with

  `−µ₀q/2 + ∫₀^q 𝖾(4h B_ε''(2z))/(2h) dz − θ ≤ E max_S (perCov-field + perDrift) / (mMh)`.

Proof (LS-HESS §7.1):
* Steps 1–5 and the Riemann limit at fixed degree `K` are H7's headline `P_H7_ascent_poly` (the ascent for the
  polynomial model with coefficients `c = xiCoeff ε h q`, on a finite subset of the product of spheres);
* Lemma S4 (H2, `P_H2_poly_le_per`) moves from the polynomial covariance to `perCov` on that subset;
* **limit in `K`** (`H8.tendsto_integral_edgeFn_xiK`): `ξ_K''(p) ↑ ξ''(p) = 4h B_ε''(2q − 2p)` (H2,
  `H2.xi_deriv2_partial`), `𝖾` is monotone and continuous (H1), so the integrals converge by dominated convergence
  (dominated by the limit integrand itself);
* **identification** (`H8.integral_edgeFn_reflect`): `z = q − p`.

H7 has not landed: the headline is proved in the early-start form `P_H8_thmHESS_of`, with H7's probe headline
(verbatim, universally quantified) as the hypothesis `hH7`.

The finiteness Lemma F (`HESS:lemF`) is not needed in this eventual, finite-family form (no `liminf`, no `toReal`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped Interval

namespace LFPPSmallDisorder

open HigherDimLFPP (Rd)
open LQGDimension (gaussianExpectedMax)

namespace H8

/-- Reindexing `ξ_K''`: the probe form `Σ_{k ≤ n+1} c_k k (k−1) p^{k−2}` equals H2's form
`Σ_{k < n} (k+2)(k+1) c_{k+2} p^k` (the terms `k = 0, 1` vanish). -/
lemma sum_deriv2_reindex (c : ℕ → ℝ) (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n + 2), c k * k * (k - 1) * p ^ (k - 2)
      = ∑ k ∈ Finset.range n, ((k : ℝ) + 2) * ((k : ℝ) + 1) * c (k + 2) * p ^ k := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have h0 : c 0 * ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) - 1) * p ^ (0 - 2) = 0 := by simp
  have h1 : c (0 + 1) * ((0 + 1 : ℕ) : ℝ) * (((0 + 1 : ℕ) : ℝ) - 1) * p ^ (0 + 1 - 2) = 0 := by simp
  rw [h0, h1, add_zero, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : k + 1 + 1 - 2 = k := by omega
  rw [hk]
  push_cast
  ring

/-- `ξ_K''(p) ≥ 0` for `p ≥ 0`. -/
lemma partial_deriv2_nonneg {ε h q : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hh : 0 < h) {p : ℝ} (hp : 0 ≤ p)
    (n : ℕ) :
    0 ≤ ∑ k ∈ Finset.range n, ((k : ℝ) + 2) * ((k : ℝ) + 1) * xiCoeff ε h q (k + 2) * p ^ k :=
  Finset.sum_nonneg fun k _ => by have := H2.xiCoeff_pos (q := q) hε hh (k + 2); positivity

/-- `ξ_K''(p) ≤ ξ''(p) = 4h B_ε''(2q − 2p)` for `p ≥ 0`. -/
lemma partial_deriv2_le {ε h q : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hh : 0 < h) (hq : 0 ≤ q) {p : ℝ}
    (hp : 0 ≤ p) (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k : ℝ) + 2) * ((k : ℝ) + 1) * xiCoeff ε h q (k + 2) * p ^ k
      ≤ 4 * h * Bpp ε (2 * q - 2 * p) :=
  sum_le_hasSum (Finset.range n)
    (fun k _ => by have := H2.xiCoeff_pos (q := q) hε hh (k + 2); positivity)
    (H2.hasSum_xiCoeff_deriv2 hε hq p)

/-- The limit integrand `p ↦ 𝖾(4h B_ε''(2q − 2p))` is continuous on `ℝ`. -/
lemma continuous_edgeFn_Bpp (M : ℕ) (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) {ε h : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hh : 0 < h) (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous fun p => edgeFn M t (4 * h * Bpp ε (f p)) := by
  have hc : Continuous fun p => 4 * h * Bpp ε (f p) :=
    continuous_const.mul ((Bpp_continuous hε).comp hf)
  exact (edgeFn_continuousOn_Ici M hM ht).comp_continuous hc fun p =>
    mem_Ici.2 (by have := Bpp_pos hε (f p); positivity)

/-- **Limit in `K`** (`HESS:thmHESS#limit-K`): `∫₀^q 𝖾(ξ_K''(p)) dp → ∫₀^q 𝖾(4h B_ε''(2q − 2p)) dp`
(monotone convergence `ξ_K'' ↑ ξ''`, continuity and monotonicity of `𝖾`; dominated convergence with the
limit integrand as the dominating function). -/
theorem tendsto_integral_edgeFn_xiK (M : ℕ) (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) {ε h q : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hh : 0 < h) (hq : 0 ≤ q) :
    Tendsto (fun n : ℕ => ∫ p in (0 : ℝ)..q,
        edgeFn M t (∑ k ∈ Finset.range (n + 2), xiCoeff ε h q k * k * (k - 1) * p ^ (k - 2)))
      atTop (𝓝 (∫ p in (0 : ℝ)..q, edgeFn M t (4 * h * Bpp ε (2 * q - 2 * p)))) := by
  simp_rw [sum_deriv2_reindex]
  have hfc : Continuous fun p => edgeFn M t (4 * h * Bpp ε (2 * q - 2 * p)) :=
    continuous_edgeFn_Bpp M hM ht hε hh _ (by fun_prop)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun p => edgeFn M t (4 * h * Bpp ε (2 * q - 2 * p))) ?_ ?_ (hfc.intervalIntegrable 0 q) ?_
  · refine Eventually.of_forall fun n => ?_
    have hcont : ContinuousOn (fun p => edgeFn M t (∑ k ∈ Finset.range n,
        ((k : ℝ) + 2) * ((k : ℝ) + 1) * xiCoeff ε h q (k + 2) * p ^ k)) (Ι 0 q) := by
      refine (edgeFn_continuousOn_Ici M hM ht).comp (Continuous.continuousOn (by fun_prop)) ?_
      intro p hp
      rw [uIoc_of_le hq] at hp
      exact mem_Ici.2 (partial_deriv2_nonneg hε hh hp.1.le n)
    exact hcont.aestronglyMeasurable measurableSet_uIoc
  · refine Eventually.of_forall fun n => Eventually.of_forall fun p hp => ?_
    rw [uIoc_of_le hq] at hp
    have h0 := partial_deriv2_nonneg (q := q) hε hh hp.1.le n
    rw [Real.norm_of_nonneg (edgeFn_nonneg M hM ht h0)]
    exact edgeFn_monotoneOn M hM ht h0
      (mem_Ici.2 (h0.trans (partial_deriv2_le hε hh hq hp.1.le n))) (partial_deriv2_le hε hh hq hp.1.le n)
  · refine Eventually.of_forall fun p hp => ?_
    rw [uIoc_of_le hq] at hp
    have hpos : 0 < 4 * h * Bpp ε (2 * q - 2 * p) := by
      have := Bpp_pos hε (2 * q - 2 * p); positivity
    exact ((edgeFn_continuousOn M hM ht).continuousAt (Ioi_mem_nhds hpos)).tendsto.comp
      (H2.xi_deriv2_partial hε hh hq hp.1.le).2.2.2

/-- **Identification** (`HESS:thmHESS#identify`): the substitution `z = q − p`,
`∫₀^q 𝖾(4h B_ε''(2z))/(2h) dz = (2h)⁻¹ ∫₀^q 𝖾(4h B_ε''(2q − 2p)) dp`. -/
theorem integral_edgeFn_reflect (M : ℕ) (t h ε q : ℝ) :
    (∫ z in (0 : ℝ)..q, edgeFn M t (4 * h * Bpp ε (2 * z)) / (2 * h))
      = (2 * h)⁻¹ * ∫ p in (0 : ℝ)..q, edgeFn M t (4 * h * Bpp ε (2 * q - 2 * p)) := by
  rw [intervalIntegral.integral_div, div_eq_inv_mul]
  congr 1
  have := intervalIntegral.integral_comp_sub_left
    (fun z => edgeFn M t (4 * h * Bpp ε (2 * z))) (a := 0) (b := q) q
  simp only [sub_self, sub_zero, mul_sub] at this
  exact this.symm

/-- The degree-`K` truncation is within `θ` of the limit (`HESS:thmHESS#limit-K` at a fixed tolerance):
there is `n ≥ 1` with `(2h)⁻¹ ∫₀^q 𝖾(ξ_{n+1}''(p)) dp > ∫₀^q 𝖾(4h B_ε''(2z))/(2h) dz − θ`. -/
theorem exists_degree_close (M : ℕ) (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) {ε h q : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hh : 0 < h) (hq : 0 ≤ q) {θ : ℝ} (hθ : 0 < θ) :
    ∃ n : ℕ, 1 ≤ n ∧ (∫ z in (0 : ℝ)..q, edgeFn M t (4 * h * Bpp ε (2 * z)) / (2 * h)) - θ
      < (2 * h)⁻¹ * ∫ p in (0 : ℝ)..q,
          edgeFn M t (∑ k ∈ Finset.range (n + 1 + 1), xiCoeff ε h q k * k * (k - 1) * p ^ (k - 2)) := by
  have hlim := (tendsto_integral_edgeFn_xiK M hM ht hε hh hq).const_mul (2 * h)⁻¹
  rw [← integral_edgeFn_reflect] at hlim
  have hev := hlim.eventually_const_lt (sub_lt_self _ hθ)
  obtain ⟨n, hn, hn1⟩ := (hev.and (eventually_ge_atTop 1)).exists
  exact ⟨n, hn1, hn⟩

end H8

/-! ## Headline (early-start form: H7's probe headline as the hypothesis `hH7`) -/

set_option linter.unusedVariables false in
/-- **H8, Theorem HESS** (`HESS:thmHESS`, SD (5.10) in the stronger form of LS-HESS Corollary 1.4), early-start form:
the hypothesis `hH7` is H7's probe headline `P_H7_ascent_poly`, verbatim. -/
theorem P_H8_thmHESS_of
    (hH7 : ∀ (M : ℕ) (hM : 3 ≤ M) {a h μ0 q : ℝ} (ha : 0 < a) (hh : 0 < h) (hμ : 0 ≤ μ0) (hq : 0 < q)
      (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) (K : ℕ) (hc2 : 0 < c 2) (hK : 2 ≤ K) {θ : ℝ} (hθ : 0 < θ),
      ∀ᶠ m : ℕ in atTop, ∃ S : Finset (Fin M → Rd m), (∀ u ∈ S, u ∈ sphereProd m M q) ∧
        -μ0 * q / 2 + (2 * h)⁻¹ * (∫ p in (0 : ℝ)..q,
            edgeFn M (a / h) (∑ k ∈ Finset.range (K + 1), c k * k * (k - 1) * p ^ (k - 2))) - θ
          ≤ gaussianExpectedMax S (polyCov m M c K) (perDrift m M h a μ0) / (m * (M * h)))
    (M : ℕ) (hM : 3 ≤ M) {a h ε μ0 q : ℝ} (ha : 0 < a) (hh : 0 < h) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hμ : 0 ≤ μ0) (hq : 0 < q) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ m : ℕ in atTop, ∃ S : Finset (Fin M → Rd m),
      -μ0 * q / 2 + (∫ z in (0 : ℝ)..q, edgeFn M (a / h) (4 * h * Bpp ε (2 * z)) / (2 * h)) - θ
        ≤ gaussianExpectedMax S (perCov m M h (Beps ε)) (perDrift m M h a μ0) / (m * (M * h)) := by
  have hM0 : 0 < M := by omega
  have ht : 0 ≤ a / h := (div_pos ha hh).le
  -- limit in `K`: a degree `K = n + 1 ≥ 2` within `θ/2`
  obtain ⟨n, hn1, hn⟩ := H8.exists_degree_close M hM0 ht hε hh hq.le (half_pos hθ)
  -- Steps 1–5 and the Riemann limit at degree `K` (H7)
  have hc : ∀ k, 0 ≤ xiCoeff ε h q k := fun k => (H2.xiCoeff_pos hε hh k).le
  have h7 := hH7 M hM ha hh hμ hq (xiCoeff ε h q) hc (n + 1) (H2.xiCoeff_pos hε hh 2) (by omega)
    (half_pos hθ)
  filter_upwards [h7, eventually_ge_atTop 1] with m ⟨S, hS, hbound⟩ hm
  refine ⟨S, ?_⟩
  -- Lemma S4 (H2): polynomial covariance ≤ `perCov` on the product of spheres
  have h2 := P_H2_poly_le_per m M hm hε hh hq (n + 1) S hS (perDrift m M h a μ0)
  have hpos : 0 < (m : ℝ) * (M * h) := by
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM0
    positivity
  have h2' := div_le_div_of_nonneg_right h2 hpos.le
  linarith


set_option linter.unusedVariables false in
/-- **SD (5.10)** (`SD:eq5.10`; LS-HESS Corollary 1.4), eventual finite-family form, early start (`hH7` = H7's
probe headline): for `µ > 0` and `0 < d₀ < q`, with SD's integrand `I(z) = inf_{s>0} [K_h(s)/(2h) + 2s B_ε''(2z)]`
(infimum over the subtype, ruling LS7) and the mass `µ₀ = µ/2`. From Theorem HESS: `−µq/2 ≤ −µq/4` and
`∫_{d₀}^q I ≤ ∫₀^q I` (`I > 0` and continuous, H1's `integrand_edgeFn_pos`, `integrand_edgeFn_continuous`). -/
theorem sd_eq510_of
    (hH7 : ∀ (M : ℕ) (hM : 3 ≤ M) {a h μ0 q : ℝ} (ha : 0 < a) (hh : 0 < h) (hμ : 0 ≤ μ0) (hq : 0 < q)
      (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) (K : ℕ) (hc2 : 0 < c 2) (hK : 2 ≤ K) {θ : ℝ} (hθ : 0 < θ),
      ∀ᶠ m : ℕ in atTop, ∃ S : Finset (Fin M → Rd m), (∀ u ∈ S, u ∈ sphereProd m M q) ∧
        -μ0 * q / 2 + (2 * h)⁻¹ * (∫ p in (0 : ℝ)..q,
            edgeFn M (a / h) (∑ k ∈ Finset.range (K + 1), c k * k * (k - 1) * p ^ (k - 2))) - θ
          ≤ gaussianExpectedMax S (polyCov m M c K) (perDrift m M h a μ0) / (m * (M * h)))
    (M : ℕ) (hM : 3 ≤ M) {a h ε μ d₀ q : ℝ} (ha : 0 < a) (hh : 0 < h) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hμ : 0 < μ) (hd₀ : 0 < d₀) (hd₀q : d₀ < q) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ m : ℕ in atTop, ∃ S : Finset (Fin M → Rd m),
      -μ * q / 2 + (∫ z in d₀..q, ⨅ s : Ioi (0 : ℝ), Kres M (a / h) s / (2 * h) + 2 * (s : ℝ) * Bpp ε (2 * z)) - θ
        ≤ gaussianExpectedMax S (perCov m M h (Beps ε)) (perDrift m M h a (μ / 2)) / (m * (M * h)) := by
  have hq : 0 < q := hd₀.trans hd₀q
  have hI : (fun z : ℝ => ⨅ s : Ioi (0 : ℝ), Kres M (a / h) s / (2 * h) + 2 * (s : ℝ) * Bpp ε (2 * z))
      = fun z : ℝ => edgeFn M (a / h) (4 * h * Bpp ε (2 * z)) / (2 * h) :=
    funext fun z => integrand_eq_edgeFn M hM ha hh ε z
  have hcont := integrand_edgeFn_continuous M hM ha hh hε
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (hcont.intervalIntegrable 0 d₀) (hcont.intervalIntegrable d₀ q)
  have hnn : 0 ≤ ∫ z in (0 : ℝ)..d₀, edgeFn M (a / h) (4 * h * Bpp ε (2 * z)) / (2 * h) :=
    intervalIntegral.integral_nonneg hd₀.le fun z _ => (integrand_edgeFn_pos M hM ha hh hε z).le
  have hmass : -μ * q / 2 ≤ -(μ / 2) * q / 2 := by nlinarith
  filter_upwards [P_H8_thmHESS_of hH7 M hM ha hh hε (half_pos hμ).le hq hθ] with m ⟨S, hS⟩
  refine ⟨S, ?_⟩
  rw [hI]
  linarith

end LFPPSmallDisorder
