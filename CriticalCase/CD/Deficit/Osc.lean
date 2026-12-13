import CriticalCase.CD.Deficit.Tilt
import ConformalDimension.Chaos.Deficit

/-!
# Packet OSC: the column oscillation, linear in the deficit (CD (6.5), l. 899–924, 947–948; blueprint `CD-C.md` §3.3)

Notation: `H_t(x) = bandField P W t x`, `γ = √(2d)`, `V_t(x) = γ t − H_t(x)` (`Deficit.defV`).

* `Deficit.measure_col_le`: for one grid point `z`, one level `n` and one time slice `[k, k+1]` (`k ≤ n`), the tilt T1 at
  `(n, z)` and a binning of the oscillation bound the probability that the column oscillation
  `sup_{t ∈ [k,k+1], ‖x − z‖ ≤ C₀e^{−n}} |H_t(x) − H_k(z)|` exceeds `M_C + c_T + φ(V_n(z))` by
  `e^{−dn} · c · e^{−s²/(2C)}` whenever `φ ≥ s ≥ 0` and `γ y ≤ ψ(w)` for `φ(y) < w`, with `ψ` of at most quadratic growth.
* `Deficit.ae_eventually_col_le_gen`: union over the grid and the slices, Borel–Cantelli, and passage from a countable
  dense set to the whole column by continuity.
* **Headline** `Deficit.ae_eventually_oscCol_le`: `φ(y) = ε max(log n, y)` (unconditional).
* Node `cd.lem.6.1#eq6.5`: `Deficit.measure_oscR_cond_le`, the conditional tail (6.5) uniformly in `n` in integrated
  form `P(R_n(z) > u, H_n(z) ∈ B) ≤ C e^{−cu²} P(H_n(z) ∈ B)` for Borel `B ⊆ [−Mn, Mn]` (unconditional). Tools:
  `Deficit.slice_tail` (chaining + Borell–TIS for `H_t(x) − H_t(z)` on a time strip, variance `≤ A e^{2(k−n)}`) and
  `Deficit.measure_oscR_le` (summation over the strips).
* Node `cd.lem.6.1#oscillation`: `Deficit.ae_eventually_oscGrid_pow_of` (`R_n(z) ≤ V_n(z)^ρ` on the grid and
  `V_n(x) ≥ a log n` on the box), conditional on CH-GRID's headline (binder `hGRID`); its unconditional core is
  `Deficit.ae_eventually_col_le_pow`.
* Node `cd.lem.6.1#unit-time-oscillation`: `Deficit.ae_unitTimeOsc_of` (`sup_{t∈[n,n+1]} |H_t(x) − H_n(x)| ≤ δ V_n(x)`
  on the box, every `δ > 0`), conditional on CH-GRID's headline.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric ProbabilityTheory
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.CD

open ConformalDimension.Chaos (bandField bandG bandT bandL bandL_nonneg bandG_self isBandField_bandField IsBandField
  gridN card_gridN_le summable_exp_mul_sub_sq cellCoord)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-! ### Constants and two topological helpers -/

/-- The Gaussian tail constant of the buffered cell: `C = 2 (2 + 2 L C₀²)` (`Deficit.cellC_tail`). -/
def Deficit.oscVarC (d : ℕ) (C₀ : ℝ) : ℝ := 2 * (2 + 2 * bandL d * C₀ ^ 2)

/-- The tilt shift constant on a column: `c_T = γ (1 + L C₀²/2)`. -/
def Deficit.oscShiftC (d : ℕ) (C₀ : ℝ) : ℝ := Real.sqrt (2 * d) * (1 + bandL d / 2 * C₀ ^ 2)

theorem Deficit.oscVarC_pos (d : ℕ) (C₀ : ℝ) : 0 < Deficit.oscVarC d C₀ := by
  have := bandL_nonneg (d := d); unfold Deficit.oscVarC; positivity

theorem Deficit.oscShiftC_nonneg (d : ℕ) (C₀ : ℝ) : 0 ≤ Deficit.oscShiftC d C₀ := by
  have := bandL_nonneg (d := d); unfold Deficit.oscShiftC; positivity

/-- A strict exceedance of a continuous function on `S ⊆ closure U` (`U ⊆ S` open) is witnessed in `S ∩ D` for every
dense `D`. -/
theorem Deficit.exists_mem_dense_of_continuous {X : Type*} [TopologicalSpace X] {D U S : Set X}
    (hD : Dense D) (hU : IsOpen U) (hUS : U ⊆ S) (hSU : S ⊆ closure U) {g : X → ℝ} (hg : Continuous g) {c : ℝ}
    (h : ∃ p ∈ S, c < g p) : ∃ p ∈ S ∩ D, c < g p := by
  obtain ⟨p, hpS, hp⟩ := h
  have ho : IsOpen {q | c < g q} := isOpen_lt continuous_const hg
  obtain ⟨q, hqo, hqU⟩ := mem_closure_iff.1 (hSU hpS) _ ho hp
  obtain ⟨r, ⟨hro, hrU⟩, hrD⟩ := hD.inter_open_nonempty _ (ho.inter hU) ⟨q, hqo, hqU⟩
  exact ⟨r, ⟨hUS hrU, hrD⟩, hro⟩

theorem Deficit.col_subset_closure {k r : ℝ} (hr : 0 < r) (z : Rd d) :
    Icc k (k + 1) ×ˢ closedBall z r ⊆ closure (Ioo k (k + 1) ×ˢ ball z r) := by
  rw [closure_prod_eq, closure_Ioo (by linarith : k ≠ k + 1), closure_ball z hr.ne']

/-! ### One column -/

/-- **One column, one slice** (blueprint `CD-C.md` §3.3). For `k ≤ n`, a countable `D`, a measurable threshold `φ ≥ s ≥ 0`
and `ψ` monotone with `ψ(w + 1) ≤ w²/(2C) + K` and `γ y ≤ ψ(w)` whenever `φ(y) < w`:
`P(∃ (t, x) ∈ ([k, k+1] × B̄(z, C₀e^{−n})) ∩ D, M_C + c_T + φ(V_n(z)) < |H_t(x) − H_k(z)|)
  ≤ e^{−dn} · 2 e^K (Σ_j e^{−j²/(2C)}) e^{−s²/(2C)}`.
Proof: T1 at `(n, z)`; under the tilt `V_n(z)` becomes `−H_n(z)` and the column difference moves by at most `c_T`;
the weight `e^{γ(−H_n(z))}` is bounded on the `j`-th oscillation bin by `e^{ψ(s+j+1)}`; `Deficit.cellC_tail` at level `k`. -/
theorem Deficit.measure_col_le [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W)
    {C₀ : ℝ} (hC₀ : 0 < C₀) {D : Set (ℝ × Rd d)} (hDc : D.Countable) {n k : ℕ} (hkn : k ≤ n) (z : Rd d)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {s : ℝ} (hs0 : 0 ≤ s) (hsφ : ∀ y, s ≤ φ y) {ψ : ℝ → ℝ} (hψ : Monotone ψ)
    {K : ℝ} (hψK : ∀ w, 0 ≤ w → ψ (w + 1) ≤ w ^ 2 / (2 * Deficit.oscVarC d C₀) + K)
    (hφψ : ∀ y w, φ y < w → Real.sqrt (2 * d) * y ≤ ψ w) :
    P {ω | ∃ p ∈ (Icc (k : ℝ) (k + 1) ×ˢ closedBall z (C₀ * Real.exp (-n))) ∩ D,
        Deficit.cellMC d C₀ + Deficit.oscShiftC d C₀ + φ (Deficit.defV P W n z ω) <
          |bandField P W p.1 p.2 ω - bandField P W k z ω|} ≤
      ENNReal.ofReal (Real.exp (-(d * n))) *
        ENNReal.ofReal (2 * Real.exp K * (∑' j : ℕ, Real.exp (-(j : ℝ) ^ 2 / (2 * Deficit.oscVarC d C₀))) *
          Real.exp (-s ^ 2 / (2 * Deficit.oscVarC d C₀))) := by
  set γ := Real.sqrt (2 * d) with hγ
  have hγ0 : 0 ≤ γ := Real.sqrt_nonneg _
  set C := Deficit.oscVarC d C₀ with hC
  have hC0 : 0 < C := Deficit.oscVarC_pos d C₀
  set M := Deficit.cellMC d C₀ with hM
  set cT := Deficit.oscShiftC d C₀ with hcT
  have hL := bandL_nonneg (d := d)
  have hH := isBandField_bandField hW
  set S := (Icc (k : ℝ) (k + 1) ×ˢ closedBall z (C₀ * Real.exp (-n))) ∩ D with hS
  have hSc : S.Countable := hDc.mono inter_subset_right
  -- the functional `F = 1_A`
  set A : Set (ℝ × Rd d → ℝ) :=
    {f | ∃ p ∈ S, M + cT + φ (γ * n - f ((n : ℝ), z)) < |f p - f ((k : ℝ), z)|} with hA
  have hAm : MeasurableSet A := by
    have e : A = ⋃ p ∈ S, {f : ℝ × Rd d → ℝ | M + cT + φ (γ * n - f ((n : ℝ), z)) < |f p - f ((k : ℝ), z)|} := by
      ext f; simp [hA]
    rw [e]
    refine MeasurableSet.biUnion hSc fun p _ => measurableSet_lt ?_ ?_
    · exact measurable_const.add (hφ.comp (measurable_const.sub (measurable_pi_apply _)))
    · exact continuous_abs.measurable.comp ((measurable_pi_apply p).sub (measurable_pi_apply ((k : ℝ), z)))
  set F : (ℝ × Rd d → ℝ) → ℝ≥0∞ := A.indicator (fun _ => 1) with hF
  have hFm : Measurable F := measurable_const.indicator hAm
  have key := Deficit.lintegral_tilt_band_point hd hW (n := (n : ℝ)) (Nat.cast_nonneg n) z hFm
  -- left side: the probability
  have hHm : Measurable fun ω => fun p : ℝ × Rd d => bandField P W p.1 p.2 ω :=
    measurable_pi_iff.2 fun p : ℝ × Rd d => hH.measurable p.1 p.2
  have hLHS : P {ω | ∃ p ∈ S, M + cT + φ (Deficit.defV P W n z ω) <
      |bandField P W p.1 p.2 ω - bandField P W k z ω|} =
      ∫⁻ ω, F (fun p => bandField P W p.1 p.2 ω) ∂P := by
    have e : {ω | ∃ p ∈ S, M + cT + φ (Deficit.defV P W n z ω) <
        |bandField P W p.1 p.2 ω - bandField P W k z ω|} =
        (fun ω => fun p : ℝ × Rd d => bandField P W p.1 p.2 ω) ⁻¹' A := by
      ext ω; exact Iff.rfl
    rw [e, ← lintegral_indicator_one (hHm hAm)]
    refine lintegral_congr fun ω => ?_
    rfl
  -- the oscillation bins
  set T : ℕ → Set Ω := fun j =>
    {ω | ∃ p ∈ S, M + (s + j) < |bandField P W p.1 p.2 ω - bandField P W k z ω|} with hT
  have hTm : ∀ j, MeasurableSet (T j) := by
    intro j
    have e : T j = ⋃ p ∈ S, {ω | M + (s + j) < |bandField P W p.1 p.2 ω - bandField P W k z ω|} := by
      ext ω; simp [hT]
    rw [e]
    exact MeasurableSet.biUnion hSc fun p _ => measurableSet_lt measurable_const
      (continuous_abs.measurable.comp ((hH.measurable p.1 p.2).sub (hH.measurable _ _)))
  -- pointwise bound of the tilted integrand
  have hpt : ∀ ω, F (fun p => bandField P W p.1 p.2 ω + γ * bandG (min p.1 n) (p.2 - z)) *
      ENNReal.ofReal (Real.exp (-(γ * bandField P W n z ω))) ≤
      ∑' j : ℕ, ENNReal.ofReal (Real.exp (ψ (s + j + 1))) * (T j).indicator 1 ω := by
    intro ω
    by_cases hω : (fun p => bandField P W p.1 p.2 ω + γ * bandG (min p.1 n) (p.2 - z)) ∈ A
    · have hωA := hω
      obtain ⟨p, hpS, hp⟩ := hω
      have hpS' := hpS
      obtain ⟨⟨⟨ht1, ht2⟩, hx⟩, -⟩ := hpS'
      have hkn' : (k : ℝ) ≤ n := Nat.cast_le.2 hkn
      have hnz : min (n : ℝ) n = n := min_self _
      have hkz : min (k : ℝ) n = k := min_eq_left hkn'
      simp only [hnz, hkz, sub_self, bandG_self (Nat.cast_nonneg n), bandG_self (Nat.cast_nonneg k)] at hp
      -- the shift on the column
      have ht0 : 0 ≤ p.1 := le_trans (Nat.cast_nonneg k) ht1
      have hxz : ‖p.2 - z‖ ≤ C₀ * Real.exp (-n) := by rw [← dist_eq_norm]; exact hx
      have hG := Deficit.abs_min_sub_bandG_le (Nat.cast_nonneg n) ht0 hxz
      have hm1 : (k : ℝ) ≤ min p.1 n := le_min ht1 hkn'
      have hm2 : min p.1 n ≤ k + 1 := (min_le_left _ _).trans ht2
      have hGk : |bandG (min p.1 n) (p.2 - z) - k| ≤ 1 + bandL d / 2 * C₀ ^ 2 := by
        have e : bandG (min p.1 n) (p.2 - z) - k =
            -(min p.1 n - bandG (min p.1 n) (p.2 - z)) + (min p.1 n - k) := by ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_of_nonneg (sub_nonneg.2 hm1)]
        linarith
      have hshift : |bandField P W p.1 p.2 ω + γ * bandG (min p.1 n) (p.2 - z) -
          (bandField P W k z ω + γ * k)| ≤ |bandField P W p.1 p.2 ω - bandField P W k z ω| + cT := by
        have e : bandField P W p.1 p.2 ω + γ * bandG (min p.1 n) (p.2 - z) - (bandField P W k z ω + γ * k) =
            (bandField P W p.1 p.2 ω - bandField P W k z ω) + γ * (bandG (min p.1 n) (p.2 - z) - k) := by ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hγ0, hcT, Deficit.oscShiftC]
        gcongr
      have hY : γ * n - (bandField P W n z ω + γ * n) = -bandField P W n z ω := by ring
      rw [hY] at hp
      set w := |bandField P W p.1 p.2 ω - bandField P W k z ω| - M with hw
      have hwφ : φ (-bandField P W n z ω) < w := by rw [hw]; linarith
      have hws : s < w := lt_of_le_of_lt (hsφ _) hwφ
      have hγY := hφψ _ _ hwφ
      set m := ⌈w - s⌉₊ with hm
      have hm1' : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 (sub_pos.2 hws)))
      have hcast : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub hm1']; simp
      have hlt : ((m - 1 : ℕ) : ℝ) < w - s := Nat.lt_ceil.1 (by omega)
      have hle : w - s ≤ m := Nat.le_ceil _
      have hmem : ω ∈ T (m - 1) := ⟨p, hpS, by rw [hw] at hlt; linarith⟩
      refine le_trans ?_ (ENNReal.le_tsum (m - 1))
      have hF1 : F (fun p => bandField P W p.1 p.2 ω + γ * bandG (min p.1 n) (p.2 - z)) = 1 := by
        rw [hF, Set.indicator_of_mem hωA]
      rw [hF1, one_mul, Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have hψm : ψ w ≤ ψ (s + ((m - 1 : ℕ) : ℝ) + 1) := hψ (by rw [hcast]; linarith)
      linarith
    · rw [hF, Set.indicator_of_notMem hω, zero_mul]
      exact bot_le
  -- integrate the pointwise bound
  have hRHS : ∫⁻ ω, F (fun p => bandField P W p.1 p.2 ω + γ * bandG (min p.1 n) (p.2 - z)) *
      ENNReal.ofReal (Real.exp (-(γ * bandField P W n z ω))) ∂P ≤
      ∑' j : ℕ, ENNReal.ofReal (Real.exp (ψ (s + j + 1))) * P (T j) := by
    refine (lintegral_mono hpt).trans (le_of_eq ?_)
    rw [lintegral_tsum (fun j => ((measurable_one.indicator (hTm j)).const_mul _).aemeasurable)]
    congr 1
    funext j
    rw [lintegral_const_mul _ (measurable_one.indicator (hTm j)), lintegral_indicator_one (hTm j)]
  -- the bins by the buffered cell tail
  have hTle : ∀ j : ℕ, P (T j) ≤ ENNReal.ofReal (2 * Real.exp (-(s + j) ^ 2 / C)) := by
    intro j
    have hsub : T j ⊆ {ω | ∃ p ∈ Deficit.cellC C₀ k z,
        Deficit.cellMC d C₀ + (s + j) < |bandField P W p.1 p.2 ω - bandField P W k z ω|} := by
      rintro ω ⟨p, ⟨⟨ht, hx⟩, -⟩, hp⟩
      refine ⟨p, ⟨ht, closedBall_subset_closedBall ?_ hx⟩, hp⟩
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by simpa using hkn)) hC₀.le
    refine (measure_mono hsub).trans ((Deficit.cellC_tail hH hW hC₀.le k z (by positivity)).trans ?_)
    rfl
  -- summation in `j`
  have hsumm : Summable fun j : ℕ => Real.exp (-(j : ℝ) ^ 2 / (2 * C)) :=
    (summable_exp_mul_sub_sq (b := 0) (c := 1 / (2 * C)) (by positivity)).congr fun j => by
      congr 1; field_simp; ring
  set c : ℝ := 2 * Real.exp K * (∑' j : ℕ, Real.exp (-(j : ℝ) ^ 2 / (2 * C))) with hc
  have hterm : ∀ j : ℕ, ENNReal.ofReal (Real.exp (ψ (s + j + 1))) * P (T j) ≤
      ENNReal.ofReal (2 * Real.exp K * Real.exp (-s ^ 2 / (2 * C)) * Real.exp (-(j : ℝ) ^ 2 / (2 * C))) := by
    intro j
    refine (mul_le_mul_of_nonneg_left (hTle j) bot_le).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hψj := hψK (s + j) (by positivity)
    have h1 : Real.exp (ψ (s + j + 1)) * (2 * Real.exp (-(s + j) ^ 2 / C)) =
        2 * Real.exp (ψ (s + j + 1) - (s + j) ^ 2 / C) := by
      rw [sub_eq_add_neg, Real.exp_add, neg_div]; ring
    have h2 : 2 * Real.exp K * Real.exp (-s ^ 2 / (2 * C)) * Real.exp (-(j : ℝ) ^ 2 / (2 * C)) =
        2 * Real.exp (K + -s ^ 2 / (2 * C) + -(j : ℝ) ^ 2 / (2 * C)) := by
      rw [Real.exp_add, Real.exp_add]; ring
    rw [h1, h2]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    have h3 : (s ^ 2 + (j : ℝ) ^ 2) / (2 * C) ≤ (s + j) ^ 2 / (2 * C) :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have h4 : (s + j) ^ 2 / C = 2 * ((s + j) ^ 2 / (2 * C)) := by field_simp
    have h5 : (s ^ 2 + (j : ℝ) ^ 2) / (2 * C) = s ^ 2 / (2 * C) + (j : ℝ) ^ 2 / (2 * C) := add_div _ _ _
    rw [neg_div, neg_div]
    linarith
  have htsum : ∑' j : ℕ, ENNReal.ofReal (Real.exp (ψ (s + j + 1))) * P (T j) ≤
      ENNReal.ofReal (c * Real.exp (-s ^ 2 / (2 * C))) := by
    refine (ENNReal.tsum_le_tsum hterm).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
      ((hsumm.mul_left (2 * Real.exp K * Real.exp (-s ^ 2 / (2 * C)))))]
    congr 1
    rw [tsum_mul_left, hc]; ring
  rw [hLHS, key]
  exact mul_le_mul_of_nonneg_left (hRHS.trans htsum) bot_le

/-! ### All columns: Borel–Cantelli -/

/-- **Generic column oscillation bound.** With the hypotheses of `Deficit.measure_col_le` holding for all large `n`
(with level `s n`) and `s n² ≥ 6 C log(n + 1)`: almost surely, for all large `n`, every grid point `z ∈ G_n`, every
`k ≤ n` and every `(t, x) ∈ [k, k+1] × B̄(z, C₀e^{−n})`, `|H_t(x) − H_k(z)| ≤ M_C + c_T + φ_n(V_n(z))`. -/
theorem Deficit.ae_eventually_col_le_gen [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W)
    {R C₀ : ℝ} (hR : 0 ≤ R) (hC₀ : 0 < C₀) (φ : ℕ → ℝ → ℝ) (hφ : ∀ n, Measurable (φ n)) (s : ℕ → ℝ)
    {ψ : ℝ → ℝ} (hψ : Monotone ψ) {K : ℝ}
    (hψK : ∀ w, 0 ≤ w → ψ (w + 1) ≤ w ^ 2 / (2 * Deficit.oscVarC d C₀) + K)
    (hφψ : ∀ n y w, φ n y < w → Real.sqrt (2 * d) * y ≤ ψ w)
    (hs : ∀ᶠ n : ℕ in atTop, 0 ≤ s n ∧ (∀ y, s n ≤ φ n y) ∧
      6 * Deficit.oscVarC d C₀ * Real.log (n + 1) ≤ s n ^ 2) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ z ∈ gridN d R n, ∀ k : ℕ, k ≤ n →
      ∀ p ∈ Icc (k : ℝ) (k + 1) ×ˢ closedBall z (C₀ * Real.exp (-n)),
        |bandField P W p.1 p.2 ω - bandField P W k z ω| ≤
          Deficit.cellMC d C₀ + Deficit.oscShiftC d C₀ + φ n (Deficit.defV P W n z ω) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (ℝ × Rd d)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hs
  set C := Deficit.oscVarC d C₀ with hC
  have hC0 : 0 < C := Deficit.oscVarC_pos d C₀
  set c : ℝ := 2 * Real.exp K * (∑' j : ℕ, Real.exp (-(j : ℝ) ^ 2 / (2 * C))) with hc
  have hc0 : 0 ≤ c := by
    have : 0 ≤ ∑' j : ℕ, Real.exp (-(j : ℝ) ^ 2 / (2 * C)) := tsum_nonneg fun j => (Real.exp_pos _).le
    positivity
  set A : ℝ := (2 * R * √(d : ℝ) + 1) ^ d with hA
  have hA0 : 0 ≤ A := by positivity
  set E : ℕ → ℕ → Rd d → Set Ω := fun n k z =>
    {ω | ∃ p ∈ (Icc (k : ℝ) (k + 1) ×ˢ closedBall z (C₀ * Real.exp (-n))) ∩ D,
      Deficit.cellMC d C₀ + Deficit.oscShiftC d C₀ + φ n (Deficit.defV P W n z ω) <
        |bandField P W p.1 p.2 ω - bandField P W k z ω|} with hE
  set B : ℕ → Set Ω := fun n =>
    if N₀ ≤ n then ⋃ z ∈ gridN d R n, ⋃ k ∈ Finset.range (n + 1), E n k z else ∅ with hB
  have hBle : ∀ n : ℕ, P (B n) ≤ ENNReal.ofReal (A * c * (1 / ((n : ℝ) + 1) ^ 2)) := by
    intro n
    by_cases hn : N₀ ≤ n
    · obtain ⟨hs0, hsφ, hslog⟩ := hN₀ n hn
      have hone : ∀ z ∈ gridN d R n, ∀ k ∈ Finset.range (n + 1), P (E n k z) ≤
          ENNReal.ofReal (Real.exp (-(d * n)) * (c * Real.exp (-s n ^ 2 / (2 * C)))) := by
        intro z _ k hk
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact Deficit.measure_col_le hd hW hC₀ hDc (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) z (hφ n) hs0 hsφ
          hψ hψK (hφψ n)
      simp only [hB, hn, ↓reduceIte]
      refine (measure_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_sum fun z hz => (measure_biUnion_finset_le _ _).trans
        (Finset.sum_le_sum (hone z hz))).trans ?_
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hnc : ∀ (m : ℕ) (x : ℝ), (m : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal (m * x) := by
        intro m x; rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      rw [hnc, hnc]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcard := card_gridN_le (d := d) hR n
      have hn1 : (0 : ℝ) < n + 1 := by positivity
      -- `(n + 1) e^{−s²/(2C)} ≤ (n + 1)^{−2}`
      have hexp : Real.exp (-s n ^ 2 / (2 * C)) ≤ 1 / ((n : ℝ) + 1) ^ 3 := by
        have h3 : Real.exp (3 * Real.log ((n : ℝ) + 1)) = ((n : ℝ) + 1) ^ 3 := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hn1]
        rw [one_div, ← h3, ← Real.exp_neg]
        refine Real.exp_le_exp.2 ?_
        rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
        linarith
      have hnat : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by push_cast; ring
      rw [hnat]
      have hED : Real.exp (d * n) * Real.exp (-(d * n)) = 1 := by rw [← Real.exp_add]; simp
      have hE0 := Real.exp_pos (-(d * (n : ℝ)))
      have hS0 := Real.exp_pos (-s n ^ 2 / (2 * C))
      calc ((gridN d R n).card : ℝ) * (((n : ℝ) + 1) * (Real.exp (-(d * n)) * (c * Real.exp (-s n ^ 2 / (2 * C)))))
          ≤ (A * Real.exp (d * n)) * (((n : ℝ) + 1) * (Real.exp (-(d * n)) * (c * Real.exp (-s n ^ 2 / (2 * C))))) := by
            gcongr
        _ = A * c * (((n : ℝ) + 1) * Real.exp (-s n ^ 2 / (2 * C))) * (Real.exp (d * n) * Real.exp (-(d * n))) := by
            ring
        _ = A * c * (((n : ℝ) + 1) * Real.exp (-s n ^ 2 / (2 * C))) := by rw [hED, mul_one]
        _ ≤ A * c * (((n : ℝ) + 1) * (1 / ((n : ℝ) + 1) ^ 3)) := by gcongr
        _ = A * c * (1 / ((n : ℝ) + 1) ^ 2) := by field_simp
    · simp only [hB, hn, ↓reduceIte, measure_empty]
      exact bot_le
  have hsum : Summable fun n : ℕ => A * c * (1 / ((n : ℝ) + 1) ^ 2) := by
    have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    exact (h.congr fun n => by push_cast; ring).mul_left (A * c)
  have hae : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ B n := by
    refine ae_eventually_notMem (ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hBle))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [hae] with ω hω
  filter_upwards [hω, eventually_ge_atTop N₀] with n hn hnN z hz k hk p hp
  by_contra hcon
  replace hcon := not_le.1 hcon
  have hr : 0 < C₀ * Real.exp (-(n : ℝ)) := by positivity
  obtain ⟨q, hqS, hq⟩ := Deficit.exists_mem_dense_of_continuous hDd (isOpen_Ioo.prod isOpen_ball)
    (prod_mono Ioo_subset_Icc_self ball_subset_closedBall) (Deficit.col_subset_closure hr z)
    (g := fun q : ℝ × Rd d => |bandField P W q.1 q.2 ω - bandField P W k z ω|)
    (continuous_abs.comp (((isBandField_bandField hW).continuous ω).sub continuous_const)) ⟨p, hp, hcon⟩
  apply hn
  simp only [hB, hnN, ↓reduceIte]
  exact mem_iUnion₂.2 ⟨z, hz, mem_iUnion₂.2 ⟨k, Finset.mem_range.2 (by omega), ⟨q, hqS, hq⟩⟩⟩

/-! ### The headline -/

/-- **OSC headline: the column oscillation, linear in the deficit** (CD (6.5) and l. 912–924 in the linear form of
blueprint `CD-C.md` §3.3; SIMPLER S3). For `R ≥ 0`, `C₀ > 0`, `ε > 0` there is `c₀` such that almost surely, for all
large `n`, every grid point `z ∈ G_n` (mesh `e^{−n}/√d` in `[−R, R]^d`), every `k ≤ n`, `t ∈ [k, k+1]` and
`‖x − z‖ ≤ C₀ e^{−n}`: `|H_t(x) − H_k(z)| ≤ ε max(log n, V_n(z)) + c₀`. -/
theorem Deficit.ae_eventually_oscCol_le [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W)
    {R C₀ ε : ℝ} (hR : 0 ≤ R) (hC₀ : 0 < C₀) (hε : 0 < ε) :
    ∃ c₀ : ℝ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ z ∈ gridN d R n, ∀ k : ℕ, k ≤ n →
      ∀ t ∈ Icc (k : ℝ) (k + 1), ∀ x ∈ closedBall z (C₀ * Real.exp (-n)),
        |bandField P W t x ω - bandField P W k z ω| ≤ ε * max (Real.log n) (Deficit.defV P W n z ω) + c₀ := by
  set γ := Real.sqrt (2 * d) with hγ
  have hγ0 : 0 ≤ γ := Real.sqrt_nonneg _
  set C := Deficit.oscVarC d C₀ with hC
  have hC0 : 0 < C := Deficit.oscVarC_pos d C₀
  set a := γ / ε with ha
  have ha0 : 0 ≤ a := by positivity
  refine ⟨Deficit.cellMC d C₀ + Deficit.oscShiftC d C₀, ?_⟩
  have h := Deficit.ae_eventually_col_le_gen (P := P) hd hW hR hC₀ (fun n y => ε * max (Real.log n) y)
    (fun n => measurable_const.mul (measurable_const.max measurable_id)) (fun n => ε * Real.log n)
    (ψ := fun w => a * w) (fun u v huv => mul_le_mul_of_nonneg_left huv ha0) (K := a + a ^ 2 * C / 2) ?_ ?_ ?_
  · filter_upwards [h] with ω hω
    filter_upwards [hω] with n hn z hz k hk t ht x hx
    have := hn z hz k hk (t, x) (Set.mk_mem_prod ht hx)
    linarith
  · intro w _
    have h1 : a * w ≤ w ^ 2 / (2 * C) + a ^ 2 * C / 2 := by
      have e : w ^ 2 / (2 * C) + a ^ 2 * C / 2 = (w ^ 2 + a ^ 2 * C ^ 2) / (2 * C) := by field_simp
      rw [e, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (w - a * C)]
    show a * (w + 1) ≤ w ^ 2 / (2 * C) + (a + a ^ 2 * C / 2)
    linarith
  · intro n y w hyw
    have h1 : ε * y < w := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_right _ _) hε.le) hyw
    calc γ * y = a * (ε * y) := by rw [ha]; field_simp
      _ ≤ a * w := mul_le_mul_of_nonneg_left h1.le ha0
  · have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (12 * C / ε ^ 2)
    filter_upwards [hlog, eventually_ge_atTop 2] with n hn hn2
    simp only [Function.comp_apply] at hn
    have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
    have hL : 12 * C ≤ ε ^ 2 * Real.log n := by
      rw [div_le_iff₀ (by positivity)] at hn; linarith
    have hlog2 : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log n := by
      calc Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
        _ = 2 * Real.log n := by rw [Real.log_pow]; norm_num
    refine ⟨mul_nonneg hε.le hlog0, fun y => mul_le_mul_of_nonneg_left (le_max_left _ _) hε.le, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right hL hlog0]

/-! ### Node theorems conditional on CH-GRID's headline (plan rule D-6; they close no node) -/

/-- The deterministic step of the unit-time oscillation: with `m_z = max(L, V_z)`, `V_z ≤ V + Y`, `X, Y ≤ ε m_z + c`,
`aL ≤ V`, `6|c| ≤ qV`, `ε ≤ 1/4` and `8ε(1/a + 1) ≤ q`: `X + Y ≤ q V`. -/
theorem Deficit.unitTime_real {a q ε c L V Vz X Y : ℝ} (ha : 0 < a) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
    (hε2 : ε * (8 * (1 / a + 1)) ≤ q) (hL0 : 0 ≤ L) (haLV : a * L ≤ V) (hqV : 6 * |c| ≤ q * V) (hV0 : 0 < V)
    (hVz : Vz ≤ V + Y) (hX : X ≤ ε * max L Vz + c) (hY : Y ≤ ε * max L Vz + c) : X + Y ≤ q * V := by
  set mz := max L Vz with hmz
  have hmzL : L ≤ mz := le_max_left _ _
  have hmz0 : 0 ≤ mz := hL0.trans hmzL
  have hc := le_abs_self c
  have hc0 := abs_nonneg c
  have hεmz0 : 0 ≤ ε * mz := mul_nonneg hε0 hmz0
  have hmz1 : mz ≤ L + V + ε * mz + |c| := by
    rcases le_total Vz L with h | h
    · have : mz = L := max_eq_left h
      linarith
    · have : mz = Vz := max_eq_right h
      linarith
  have hLV : L ≤ V / a := by rw [le_div_iff₀ ha]; linarith
  have hεmz : ε * mz ≤ mz / 4 := by nlinarith
  have hmz2 : mz ≤ 4 / 3 * (V / a + V + |c|) := by linarith
  have e1 : ε * mz ≤ ε * (4 / 3 * (V / a + V + |c|)) := mul_le_mul_of_nonneg_left hmz2 hε0
  have e2 : ε * (V / a + V) = ε * (1 / a + 1) * V := by field_simp
  have e3 : ε * (1 / a + 1) * V ≤ q / 8 * V := by
    refine mul_le_mul_of_nonneg_right ?_ hV0.le
    linarith
  have e4 : ε * |c| ≤ |c| / 4 := by nlinarith
  have e5 : ε * mz ≤ q * V / 6 + |c| / 3 := by
    have : ε * (4 / 3 * (V / a + V + |c|)) = 4 / 3 * (ε * (V / a + V)) + 4 / 3 * (ε * |c|) := by ring
    linarith
  linarith

/-- **Node `cd.lem.6.1#unit-time-oscillation`, conditional on CH-GRID** (contract
`cd.lem.6.1#unit-time-oscillation@crit-1`; CD l. 947–948, "including `sup_{n≤t≤n+1} |H_t(x) − H_n(x)|` in the conditional
oscillation argument gives a bound `o(V_n(x))` uniformly"). Almost surely, for every `δ > 0`, for all large `n` and every
`x` in the box `J = [−R, R]^d`: `V_n(x) > 0` and `sup_{t ∈ [n, n+1]} |H_t(x) − H_n(x)| ≤ δ V_n(x)`.
The binder `hGRID` is CH-GRID's headline `CriticalCase.Chaos.ae_eventually_deficit_ge` verbatim (for this `Ω`, `d`).
Proof: the OSC headline at `k = n` with `ε = ε(δ)`, nearest grid points, and `V_n(x) ≥ a log n` from `hGRID`. -/
theorem Deficit.ae_unitTimeOsc_of [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W)
    (hGRID : ∀ {P : Measure Ω} {W : WN d → Ω → ℝ} [IsProbabilityMeasure P] (_hW : IsWhiteNoise P W) {γ : ℝ}
      (_hγ : 0 < γ) (_hγd : γ ^ 2 = 2 * d),
      ∀ᵐ ω ∂P, ∀ K : Set (Rd d), IsCompact K → ∀ a₀ : ℝ, a₀ < 1 / (2 * γ) →
        ∀ᶠ t in atTop, ∀ x ∈ K, a₀ * Real.log t ≤ γ * t - ConformalDimension.Chaos.bandField P W t x ω)
    {R : ℝ} (hR : 0 ≤ R) :
    ∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ x ∈ HigherDimLFPP.Osc.box 0 R,
      0 < Deficit.defV P W n x ω ∧ ∀ t ∈ Icc (n : ℝ) (n + 1),
        |bandField P W t x ω - bandField P W n x ω| ≤ δ * Deficit.defV P W n x ω := by
  have : NeZero d := ⟨by omega⟩
  set γ := Real.sqrt (2 * d) with hγ
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hγ0 : 0 < γ := Real.sqrt_pos.2 (by linarith)
  have hγd : γ ^ 2 = 2 * d := Deficit.sqrt_two_mul_sq d
  set a : ℝ := 1 / (4 * γ) with ha
  have ha0 : 0 < a := by positivity
  have haγ : a < 1 / (2 * γ) := by rw [ha]; exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  set εf : ℕ → ℝ := fun m => min (1 / 4) (1 / ((m : ℝ) + 1) / (8 * (1 / a + 1))) with hεf
  have hεpos : ∀ m, 0 < εf m := fun m => lt_min (by norm_num) (by positivity)
  have hosc := fun m : ℕ => Deficit.ae_eventually_oscCol_le (P := P) hd hW hR one_pos (hεpos m)
  choose c₀ hc₀ using hosc
  have hall := ae_all_iff.2 hc₀
  filter_upwards [hall, hGRID hW hγ0 hγd] with ω hωosc hωgrid δ hδ
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  set q : ℝ := 1 / ((m : ℝ) + 1) with hq
  have hq0 : 0 < q := by positivity
  have hε0 : 0 < εf m := hεpos m
  have hε1 : εf m ≤ 1 / 4 := min_le_left _ _
  have hε2 : εf m * (8 * (1 / a + 1)) ≤ q := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hgr := hωgrid (HigherDimLFPP.Osc.box 0 R) (HigherDimLFPP.Osc.isCompact_box 0 R) a haγ
  have hgr' := tendsto_natCast_atTop_atTop.eventually hgr
  have hlogbig := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (6 * |c₀ m| / (a * q) + 1)
  filter_upwards [hωosc m, hgr', hlogbig, eventually_ge_atTop 2] with n hn hng hlog hn2 x hx
  simp only [Function.comp_apply] at hlog
  obtain ⟨z, hz, hxz⟩ := ConformalDimension.Chaos.exists_gridN (R := R) n hx
  have hxb : x ∈ closedBall z (1 * Real.exp (-(n : ℝ))) := by
    rw [mem_closedBall, dist_eq_norm, one_mul]; exact hxz
  have hzb : z ∈ closedBall z (1 * Real.exp (-(n : ℝ))) := mem_closedBall_self (by positivity)
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hL0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have haLV : a * Real.log n ≤ Deficit.defV P W n x ω := hng x hx
  have hqV : 6 * |c₀ m| ≤ q * Deficit.defV P W n x ω := by
    have h1 := (div_le_iff₀ (by positivity : 0 < a * q)).1 (by linarith : 6 * |c₀ m| / (a * q) ≤ Real.log n)
    nlinarith
  have hLpos : 0 < Real.log n := by
    have : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2'
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hV0 : 0 < Deficit.defV P W n x ω := lt_of_lt_of_le (mul_pos ha0 hLpos) haLV
  refine ⟨hV0, fun t ht => ?_⟩
  have hnI : (n : ℝ) ∈ Icc (n : ℝ) (n + 1) := ⟨le_rfl, by linarith⟩
  have h1 := hn z hz n le_rfl t ht x hxb
  have h2 := hn z hz n le_rfl n hnI x hxb
  have hVz : Deficit.defV P W n z ω ≤ Deficit.defV P W n x ω +
      |bandField P W n x ω - bandField P W n z ω| := by
    have := le_abs_self (bandField P W n x ω - bandField P W n z ω)
    simp only [Deficit.defV]; linarith
  have htri : |bandField P W t x ω - bandField P W n x ω| ≤
      |bandField P W t x ω - bandField P W n z ω| + |bandField P W n x ω - bandField P W n z ω| := by
    have e : bandField P W t x ω - bandField P W n x ω =
        (bandField P W t x ω - bandField P W n z ω) - (bandField P W n x ω - bandField P W n z ω) := by ring
    rw [e]; exact abs_sub _ _
  have key := Deficit.unitTime_real ha0 hε0.le hε1 hε2 hL0 haLV hqV hV0 hVz h1 h2
  have hδq : q * Deficit.defV P W n x ω ≤ δ * Deficit.defV P W n x ω := mul_le_mul_of_nonneg_right hm.le hV0.le
  linarith

/-! ### The power form `R_n(z) ≤ V_n(z)^ρ` (node `cd.lem.6.1#oscillation`) -/

/-- `x^p ≤ x²/T + T^{p/(2−p)}` for `x ≥ 0`, `T > 0`, `0 < p < 2`. -/
theorem Deficit.rpow_le_sq_div_add {x T p : ℝ} (hx : 0 ≤ x) (hT : 0 < T) (hp0 : 0 < p) (hp2 : p < 2) :
    x ^ p ≤ x ^ 2 / T + T ^ (p / (2 - p)) := by
  have h2p : 0 < 2 - p := by linarith
  by_cases h : T ≤ x ^ (2 - p)
  · have hxpos : 0 < x := by
      rcases hx.lt_or_eq with hx' | hx'
      · exact hx'
      · rw [← hx', Real.zero_rpow h2p.ne'] at h; linarith
    have e : x ^ p * x ^ (2 - p) = x ^ 2 := by
      rw [← Real.rpow_add hxpos]; norm_num
    have hpos : 0 < x ^ (2 - p) := Real.rpow_pos_of_pos hxpos _
    have h1 : x ^ p = x ^ 2 / x ^ (2 - p) := by rw [← e]; field_simp
    have h2 : x ^ 2 / x ^ (2 - p) ≤ x ^ 2 / T := div_le_div_of_nonneg_left (by positivity) hT h
    have h3 : 0 ≤ T ^ (p / (2 - p)) := Real.rpow_nonneg hT.le _
    linarith
  · replace h := not_le.1 h
    have hx1 : x < T ^ (2 - p)⁻¹ := by
      have := Real.rpow_lt_rpow (Real.rpow_nonneg hx _) h (inv_pos.2 h2p)
      rwa [Real.rpow_rpow_inv hx h2p.ne'] at this
    have h1 : x ^ p ≤ (T ^ (2 - p)⁻¹) ^ p := Real.rpow_le_rpow hx hx1.le hp0.le
    rw [← Real.rpow_mul hT.le, show (2 - p)⁻¹ * p = p / (2 - p) by field_simp] at h1
    have h2 : 0 ≤ x ^ 2 / T := by positivity
    linarith

/-- The growth bound for the power threshold: `γ (max (2 (w + 1 + c)) 0)^{1/ρ} ≤ w²/(2C) + K` for `w ≥ 0`. -/
theorem Deficit.exists_rpow_growth {γ c C ρ : ℝ} (hγ : 0 ≤ γ) (hC : 0 < C) (hρ1 : 1 / 2 < ρ) (hρ2 : ρ < 1) :
    ∃ K : ℝ, ∀ w : ℝ, 0 ≤ w → γ * (max (2 * (w + 1 + c)) 0) ^ ρ⁻¹ ≤ w ^ 2 / (2 * C) + K := by
  have hρ0 : 0 < ρ := by linarith
  set p := ρ⁻¹ with hp
  have hp0 : 0 < p := inv_pos.2 hρ0
  have hp2 : p < 2 := by
    rw [hp, inv_lt_comm₀ hρ0 (by norm_num)]; linarith
  set T : ℝ := 16 * C * γ + 1 with hT
  have hT0 : 0 < T := by positivity
  set b : ℝ := 1 + |c| with hb
  refine ⟨γ * (8 * b ^ 2 / T + T ^ (p / (2 - p))), fun w hw => ?_⟩
  set x := max (2 * (w + 1 + c)) 0 with hx
  have hx0 : 0 ≤ x := le_max_right _ _
  have hxb : x ≤ 2 * (w + b) := max_le (by linarith [le_abs_self c]) (by positivity)
  have hx2 : x ^ 2 ≤ 8 * w ^ 2 + 8 * b ^ 2 := by nlinarith [sq_nonneg (w - b)]
  have h1 := Deficit.rpow_le_sq_div_add hx0 hT0 hp0 hp2
  have h2 : x ^ 2 / T ≤ (8 * w ^ 2 + 8 * b ^ 2) / T := div_le_div_of_nonneg_right hx2 hT0.le
  have h3 : γ * (8 * w ^ 2 / T) ≤ w ^ 2 / (2 * C) := by
    rw [mul_div_assoc', div_le_div_iff₀ hT0 (by positivity)]
    have : 0 ≤ w ^ 2 := sq_nonneg w
    nlinarith
  have e : (8 * w ^ 2 + 8 * b ^ 2) / T = 8 * w ^ 2 / T + 8 * b ^ 2 / T := add_div _ _ _
  calc γ * x ^ p ≤ γ * (x ^ 2 / T + T ^ (p / (2 - p))) := mul_le_mul_of_nonneg_left h1 hγ
    _ ≤ γ * ((8 * w ^ 2 + 8 * b ^ 2) / T + T ^ (p / (2 - p))) := by gcongr
    _ = γ * (8 * w ^ 2 / T) + γ * (8 * b ^ 2 / T + T ^ (p / (2 - p))) := by rw [e]; ring
    _ ≤ w ^ 2 / (2 * C) + γ * (8 * b ^ 2 / T + T ^ (p / (2 - p))) := by linarith

/-- The column bound in power form, unconditionally: almost surely, for all large `n`, every `z ∈ G_n`, `k ≤ n` and
`(t, x) ∈ [k, k+1] × B̄(z, C₀e^{−n})`: `|H_t(x) − H_k(z)| ≤ max(V_n(z), a₀ log n)^ρ / 2` (`a₀ > 0`, `1/2 < ρ < 1`). -/
theorem Deficit.ae_eventually_col_le_pow [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W)
    {R C₀ a₀ ρ : ℝ} (hR : 0 ≤ R) (hC₀ : 0 < C₀) (ha₀ : 0 < a₀) (hρ1 : 1 / 2 < ρ) (hρ2 : ρ < 1) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ z ∈ gridN d R n, ∀ k : ℕ, k ≤ n →
      ∀ p ∈ Icc (k : ℝ) (k + 1) ×ˢ closedBall z (C₀ * Real.exp (-n)),
        |bandField P W p.1 p.2 ω - bandField P W k z ω| ≤
          max (Deficit.defV P W n z ω) (a₀ * Real.log n) ^ ρ / 2 := by
  set γ := Real.sqrt (2 * d) with hγ
  have hγ0 : 0 ≤ γ := Real.sqrt_nonneg _
  set C := Deficit.oscVarC d C₀ with hC
  have hC0 : 0 < C := Deficit.oscVarC_pos d C₀
  set c₀ := Deficit.cellMC d C₀ + Deficit.oscShiftC d C₀ with hc₀
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨K, hK⟩ := Deficit.exists_rpow_growth (c := c₀) hγ0 hC0 hρ1 hρ2
  have hlogn : ∀ n : ℕ, 0 ≤ a₀ * Real.log n := fun n => mul_nonneg ha₀.le (Real.log_natCast_nonneg n)
  have h := Deficit.ae_eventually_col_le_gen (P := P) hd hW hR hC₀
    (fun n y => max y (a₀ * Real.log n) ^ ρ / 2 - c₀)
    (fun n => (((measurable_id.max measurable_const).pow_const ρ).div_const 2).sub_const c₀)
    (fun n => (a₀ * Real.log n) ^ ρ / 2 - c₀)
    (ψ := fun w => γ * (max (2 * (w + c₀)) 0) ^ ρ⁻¹)
    (fun u v huv => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_max_right _ _)
      (max_le_max (by linarith) le_rfl) (inv_pos.2 hρ0).le) hγ0) (K := K) ?_ ?_ ?_
  · filter_upwards [h] with ω hω
    filter_upwards [hω] with n hn z hz k hk p hp
    have := hn z hz k hk p hp
    linarith
  · intro w hw
    have := hK w hw
    show γ * (max (2 * (w + 1 + c₀)) 0) ^ ρ⁻¹ ≤ w ^ 2 / (2 * C) + K
    exact this
  · intro n y w hyw
    show γ * y ≤ γ * (max (2 * (w + c₀)) 0) ^ ρ⁻¹
    set X := max y (a₀ * Real.log n) with hX
    have hX0 : 0 ≤ X := (hlogn n).trans (le_max_right _ _)
    have hXρ : X ^ ρ ≤ 2 * (w + c₀) := by linarith
    have hB : max (2 * (w + c₀)) 0 = 2 * (w + c₀) :=
      max_eq_left ((Real.rpow_nonneg hX0 ρ).trans hXρ)
    rw [hB]
    have h1 : X ≤ (2 * (w + c₀)) ^ ρ⁻¹ := by
      have := Real.rpow_le_rpow (Real.rpow_nonneg hX0 ρ) hXρ (inv_pos.2 hρ0).le
      rwa [Real.rpow_rpow_inv hX0 hρ0.ne'] at this
    have h2 : y ≤ X := le_max_left _ _
    exact mul_le_mul_of_nonneg_left (h2.trans h1) hγ0
  · -- eventual growth of the level `s_n = (a₀ log n)^ρ/2 − c₀`
    have hu : Tendsto (fun n : ℕ => a₀ * Real.log n) atTop atTop :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop ha₀
    have h1 := (tendsto_rpow_atTop hρ0).comp hu
    have h2 := (tendsto_rpow_atTop (by linarith : 0 < 2 * ρ - 1)).comp hu
    filter_upwards [h1.eventually_ge_atTop (4 * |c₀|), h2.eventually_ge_atTop (192 * C / a₀),
      hu.eventually_ge_atTop 1, eventually_ge_atTop 2] with n hn1 hn2 hn3 hn4
    simp only [Function.comp_apply] at hn1 hn2
    set u := a₀ * Real.log n with hu'
    have hu0 : 0 < u := by linarith
    have hs0 : u ^ ρ / 4 ≤ u ^ ρ / 2 - c₀ := by linarith [le_abs_self c₀]
    have hpos : 0 ≤ u ^ ρ / 4 := by positivity
    refine ⟨hpos.trans hs0, fun y => ?_, ?_⟩
    · have : u ^ ρ ≤ max y u ^ ρ := Real.rpow_le_rpow hu0.le (le_max_right _ _) hρ0.le
      linarith
    · have hsq : (u ^ ρ / 4) ^ 2 ≤ (u ^ ρ / 2 - c₀) ^ 2 := pow_le_pow_left₀ hpos hs0 2
      have e1 : (u ^ ρ) ^ 2 = u ^ (2 * ρ - 1) * u := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le, ← Real.rpow_add_one hu0.ne']
        congr 1; push_cast; ring
      have hn4' : (2 : ℝ) ≤ n := by exact_mod_cast hn4
      have hL : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log n :=
        calc Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
          _ = 2 * Real.log n := by rw [Real.log_pow]; norm_num
      have hLu : Real.log n = u / a₀ := by rw [hu']; field_simp
      have h3 : 192 * C / a₀ * u ≤ u ^ (2 * ρ - 1) * u := mul_le_mul_of_nonneg_right hn2 hu0.le
      have h4 : 6 * C * Real.log ((n : ℝ) + 1) ≤ 12 * C * (u / a₀) := by
        rw [← hLu]; nlinarith
      have h5 : 12 * C * (u / a₀) = 192 * C / a₀ * u / 16 := by field_simp; ring
      have h6 : (u ^ ρ / 4) ^ 2 = (u ^ ρ) ^ 2 / 16 := by ring
      rw [h6, e1] at hsq
      linarith

/-- **Node `cd.lem.6.1#oscillation`, conditional on CH-GRID** (contract `cd.lem.6.1#oscillation@crit-1`; CD
l. 917–924). For `R ≥ 0`, a buffer `C_* > 0` and `1/2 < ρ < 1`: almost surely, for all large `n`, uniformly over the grid
points `z ∈ G_n` of the box, `R_n(z) = sup_{0 ≤ t ≤ n} sup_{‖x − z‖ ≤ C_* e^{−n}} |H_t(x) − H_t(z)| ≤ V_n(z)^ρ`; and for
every `a < 1/(2γ_c)`, almost surely `V_n(x) ≥ a log n` for all large `n`, uniformly in `x ∈ J = [−R, R]^d`.
The binder `hGRID` is CH-GRID's headline `CriticalCase.Chaos.ae_eventually_deficit_ge` verbatim (for this `Ω`, `d`). -/
theorem Deficit.ae_eventually_oscGrid_pow_of [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W)
    (hGRID : ∀ {P : Measure Ω} {W : WN d → Ω → ℝ} [IsProbabilityMeasure P] (_hW : IsWhiteNoise P W) {γ : ℝ}
      (_hγ : 0 < γ) (_hγd : γ ^ 2 = 2 * d),
      ∀ᵐ ω ∂P, ∀ K : Set (Rd d), IsCompact K → ∀ a₀ : ℝ, a₀ < 1 / (2 * γ) →
        ∀ᶠ t in atTop, ∀ x ∈ K, a₀ * Real.log t ≤ γ * t - ConformalDimension.Chaos.bandField P W t x ω)
    {R Cs ρ : ℝ} (hR : 0 ≤ R) (hCs : 0 < Cs) (hρ1 : 1 / 2 < ρ) (hρ2 : ρ < 1) :
    (∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ z ∈ gridN d R n, ∀ t ∈ Icc (0 : ℝ) n,
      ∀ x ∈ closedBall z (Cs * Real.exp (-n)),
        |bandField P W t x ω - bandField P W t z ω| ≤ Deficit.defV P W n z ω ^ ρ) ∧
    ∀ a : ℝ, a < 1 / (2 * Real.sqrt (2 * d)) → ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      ∀ x ∈ HigherDimLFPP.Osc.box 0 R, a * Real.log n ≤ Deficit.defV P W n x ω := by
  set γ := Real.sqrt (2 * d) with hγ
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hγ0 : 0 < γ := Real.sqrt_pos.2 (by linarith)
  have hγd : γ ^ 2 = 2 * d := Deficit.sqrt_two_mul_sq d
  have hbox : ∀ n : ℕ, ∀ z ∈ gridN d R n, z ∈ HigherDimLFPP.Osc.box (0 : Rd d) R := by
    have : NeZero d := ⟨by omega⟩
    exact fun n z hz => HigherDimLFPP.Osc.grid_subset_box 0 hR (ConformalDimension.Chaos.mesh_pos n) hz
  have hdef : ∀ a : ℝ, a < 1 / (2 * γ) → ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      ∀ x ∈ HigherDimLFPP.Osc.box 0 R, a * Real.log n ≤ Deficit.defV P W n x ω := by
    intro a ha
    filter_upwards [hGRID hW hγ0 hγd] with ω hω
    exact tendsto_natCast_atTop_atTop.eventually
      (hω (HigherDimLFPP.Osc.box 0 R) (HigherDimLFPP.Osc.isCompact_box 0 R) a ha)
  refine ⟨?_, hdef⟩
  set a₀ : ℝ := 1 / (4 * γ) with ha₀
  have ha₀0 : 0 < a₀ := by positivity
  have ha₀γ : a₀ < 1 / (2 * γ) := by rw [ha₀]; exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  filter_upwards [Deficit.ae_eventually_col_le_pow (P := P) hd hW hR hCs ha₀0 hρ1 hρ2, hdef a₀ ha₀γ]
    with ω hcol hV
  filter_upwards [hcol, hV] with n hn hVn z hz t ht x hx
  have hVz := hVn z (hbox n z hz)
  have hmax : max (Deficit.defV P W n z ω) (a₀ * Real.log n) = Deficit.defV P W n z ω := max_eq_left hVz
  set k := ⌊t⌋₊ with hk
  have ht0 : 0 ≤ t := ht.1
  have hkt : (k : ℝ) ≤ t := Nat.floor_le ht0
  have htk : t ≤ k + 1 := (Nat.lt_floor_add_one t).le
  have hkn : k ≤ n := Nat.floor_le_of_le ht.2
  have h1 := hn z hz k hkn (t, x) (Set.mk_mem_prod ⟨hkt, htk⟩ hx)
  have h2 := hn z hz k hkn (t, z) (Set.mk_mem_prod ⟨hkt, htk⟩ (mem_closedBall_self (by positivity)))
  simp only [hmax] at h1 h2
  have e : bandField P W t x ω - bandField P W t z ω =
      (bandField P W t x ω - bandField P W k z ω) - (bandField P W t z ω - bandField P W k z ω) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  linarith

/-! ### Node `cd.lem.6.1#eq6.5`: the conditional Gaussian tail of `R_n(z)`, uniformly in `n` -/

/-- `E (W f)² = ‖f‖²`. -/
theorem Deficit.integral_sq_wn (hW : IsWhiteNoise P W) (f : WN d) : ∫ ω, W f ω ^ 2 ∂P = ‖f‖ ^ 2 := by
  rw [← variance_of_integral_eq_zero (hW.measurable f).aemeasurable (hW.integral_eq_zero f), hW.variance_eq]

/-- The chaining constant of the spatial-difference slices, `M_s = 20√5 √(2 L_C² + 2) √((d + 2) a_C)` (`C₀ = C_*`). -/
def Deficit.sliceM (d : ℕ) (Cs : ℝ) : ℝ :=
  20 * √5 * √(2 * Deficit.cellLcC d Cs ^ 2 + 2) * √((((d + 1 : ℕ) : ℝ) + 1) * Deficit.cellSide Cs)

/-- The variance prefactor of the slices, `A = (L + 1)(e C_*)²`. -/
def Deficit.sliceA (d : ℕ) (Cs : ℝ) : ℝ := (bandL d + 1) * (Real.exp 1 * Cs) ^ 2

theorem Deficit.sliceA_pos (d : ℕ) {Cs : ℝ} (hCs : 0 < Cs) : 0 < Deficit.sliceA d Cs := by
  have := bandL_nonneg (d := d); unfold Deficit.sliceA; positivity

/-- **Slice tail of the spatial differences** (the time strip `[k, k+1]`, `k ≤ n`, of CD l. 909–911): the field
`(t, x) ↦ H_t(x) − H_t(z)` on `[k, k+1] × B̄(z, C_* e^{−n})` has expected supremum `≤ M_s` (chaining in the rescaled
coordinates of the level-`k` cell) and variance `≤ A e^{2(k−n)}`, so Borell–TIS gives
`P(∃ (t, x), M_s + u < |H_t(x) − H_t(z)|) ≤ 2 exp(−u²/(2 A e^{2(k−n)}))`. -/
theorem Deficit.slice_tail (hW : IsWhiteNoise P W) {Cs : ℝ} (hCs : 0 < Cs) {n k : ℕ} (hkn : k ≤ n) (z : Rd d)
    {u : ℝ} (hu : 0 ≤ u) :
    P {ω | ∃ p ∈ Icc (k : ℝ) (k + 1) ×ˢ closedBall z (Cs * Real.exp (-n)),
        Deficit.sliceM d Cs + u < |bandField P W p.1 p.2 ω - bandField P W p.1 z ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-u ^ 2 / (2 * (Deficit.sliceA d Cs * Real.exp (2 * ((k : ℝ) - n)))))) := by
  have := hW.isProbabilityMeasure
  have hH := isBandField_bandField hW
  have hL := bandL_nonneg (d := d)
  set K : Set (ℝ × Rd d) := Icc (k : ℝ) (k + 1) ×ˢ closedBall z (Cs * Real.exp (-n)) with hK
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall z _)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have : Nonempty K := ⟨⟨((k : ℝ), z), ⟨le_rfl, by linarith⟩, mem_closedBall_self (by positivity)⟩⟩
  have hKC : K ⊆ Deficit.cellC Cs k z := by
    rintro p ⟨ht, hx⟩
    refine ⟨ht, closedBall_subset_closedBall ?_ hx⟩
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by simpa using hkn)) hCs.le
  set F : K → WN d := fun p => bandT (p : ℝ × Rd d).1 (p : ℝ × Rd d).2 - bandT (p : ℝ × Rd d).1 z with hFdef
  set X : K → Ω → ℝ := fun p ω => bandField P W (p : ℝ × Rd d).1 (p : ℝ × Rd d).2 ω -
    bandField P W (p : ℝ × Rd d).1 z ω with hXdef
  have hXW : ∀ p, (fun ω => W (F p) ω) =ᵐ[P] X p := fun p => by
    filter_upwards [hW.sub_ae (bandT (p : ℝ × Rd d).1 (p : ℝ × Rd d).2) (bandT (p : ℝ × Rd d).1 z),
      hH.ae_eq (p : ℝ × Rd d).1 (p : ℝ × Rd d).2, hH.ae_eq (p : ℝ × Rd d).1 z] with ω h1 h2 h3
    simp only [hFdef, hXdef]; rw [h1, h2, h3]
  have hX : IsGaussianProcess X P := (hW.isGaussianProcess_comp F).congr hXW
  have h0 : ∀ p, ∫ ω, X p ω ∂P = 0 := fun p => by
    simp only [hXdef]
    rw [integral_sub (hH.integrable hW _ _) (hH.integrable hW _ _), hH.integral_eq_zero hW,
      hH.integral_eq_zero hW, sub_zero]
  have hc : ∀ ω, Continuous fun p => X p ω := fun ω =>
    ((hH.continuous ω).comp continuous_subtype_val).sub ((hH.continuous ω).comp
      (continuous_subtype_val.fst.prodMk continuous_const))
  have hXinc : ∀ p p' : K, ∫ ω, (X p ω - X p' ω) ^ 2 ∂P = ‖F p - F p'‖ ^ 2 := by
    intro p p'
    rw [← Deficit.integral_sq_wn hW (F p - F p')]
    refine integral_congr_ae ?_
    filter_upwards [hXW p, hXW p', hW.sub_ae (F p) (F p')] with ω h1 h2 h3
    rw [h3, h1, h2]
  -- the increment bound in the rescaled coordinates of the level-`k` cell
  have hFinc : ∀ p p' : K, ‖F p - F p'‖ ^ 2 ≤
      (2 * Deficit.cellLcC d Cs ^ 2 + 2) * ‖cellCoord k z (p : ℝ × Rd d) - cellCoord k z (p' : ℝ × Rd d)‖ := by
    intro p p'
    set q := (p : ℝ × Rd d) with hq
    set q' := (p' : ℝ × Rd d) with hq'
    have hp := hKC p.2
    have hp' := hKC p'.2
    have e : F p - F p' = (bandT q.1 q.2 - bandT q'.1 q'.2) + -(bandT q.1 z - bandT q'.1 z) := by
      simp only [hFdef]; abel
    have h1 := Deficit.norm_bandT_sub_le_cellC hp hp'
    have ht0 : 0 ≤ q.1 := le_trans (Nat.cast_nonneg k) p.2.1.1
    have ht0' : 0 ≤ q'.1 := le_trans (Nat.cast_nonneg k) p'.2.1.1
    have h2 : ‖bandT q.1 z - bandT q'.1 z‖ ^ 2 = |q.1 - q'.1| := by
      rcases le_total q'.1 q.1 with h | h
      · rw [ConformalDimension.Chaos.norm_bandT_sub_sq ht0' h, abs_of_nonneg (sub_nonneg.2 h)]
      · rw [norm_sub_rev, ConformalDimension.Chaos.norm_bandT_sub_sq ht0 h, abs_of_nonpos (sub_nonpos.2 h)]
        ring
    have h3 : |q.1 - q'.1| ≤ ‖cellCoord k z q - cellCoord k z q'‖ := by
      have := ConformalDimension.Chaos.abs_sub_zero_le (cellCoord k z q) (cellCoord k z q')
      rwa [← Pi.sub_apply, ConformalDimension.Chaos.cellCoord_sub_zero] at this
    have h4 := ConformalDimension.Chaos.norm_add_sq_le_two_mul (bandT q.1 q.2 - bandT q'.1 q'.2)
      (-(bandT q.1 z - bandT q'.1 z))
    rw [norm_neg, h2] at h4
    rw [e]
    nlinarith
  have hchain : ∀ Y : K → Ω → ℝ, IsGaussianProcess Y P → (∀ p, ∫ ω, Y p ω ∂P = 0) →
      (∀ p p' : K, ∫ ω, (Y p ω - Y p' ω) ^ 2 ∂P = ‖F p - F p'‖ ^ 2) →
      ∀ (m : ℕ) (t : Fin (m + 1) → K), ∫ ω, ⨆ i, Y (t i) ω ∂P ≤ Deficit.sliceM d Cs := by
    intro Y hY hY0 hYinc m t
    have h := LQGMetric.SupTail.integral_iSup_family_le hY hY0 (n := m + 1) (d := d + 1)
      (Nat.succ_pos m) t (fun p => cellCoord k z (p : ℝ × Rd d)) (L := √(2 * Deficit.cellLcC d Cs ^ 2 + 2))
      (a := Deficit.cellSide Cs) (Real.sqrt_nonneg _)
      (fun i j => Deficit.norm_cellCoord_sub_le_C (hKC (t i).2) (hKC (t j).2)) (fun i j => ?_)
    · simpa only [Deficit.sliceM] using h
    · rw [hYinc, Real.sq_sqrt (by positivity)]
      exact hFinc (t i) (t j)
  have hnX : IsGaussianProcess (fun p ω => -X p ω) P := LQGMetric.SupTail.isGaussianProcess_neg hX
  have hnX0 : ∀ p, ∫ ω, -X p ω ∂P = 0 := fun p => by rw [integral_neg, h0, neg_zero]
  have hnXinc : ∀ p p' : K, ∫ ω, (-X p ω - -X p' ω) ^ 2 ∂P = ‖F p - F p'‖ ^ 2 := by
    intro p p'
    have e : ∀ ω, (-X p ω - -X p' ω) ^ 2 = (X p ω - X p' ω) ^ 2 := fun ω => by ring
    simp_rw [e]
    exact hXinc p p'
  obtain ⟨hint, hM⟩ := LQGMetric.SupTail.integrable_iSup_of_continuous hX hc (hchain X hX h0 hXinc)
  obtain ⟨hint', hM'⟩ := LQGMetric.SupTail.integrable_iSup_of_continuous hnX
    (fun ω => (hc ω).neg) (hchain _ hnX hnX0 hnXinc)
  set σ2 := Deficit.sliceA d Cs * Real.exp (2 * ((k : ℝ) - n)) with hσ2
  have hσ0 : 0 ≤ σ2 := by have := Deficit.sliceA_pos d hCs; positivity
  have hvar : ∀ p : K, Var[X p; P] ≤ (√σ2) ^ 2 := fun p => by
    rw [Real.sq_sqrt hσ0]
    rw [show X p = fun ω => bandField P W (p : ℝ × Rd d).1 (p : ℝ × Rd d).2 ω -
      bandField P W (p : ℝ × Rd d).1 z ω from rfl, hH.variance_sub hW]
    refine (ConformalDimension.Chaos.norm_bandT_sub_bandT_le_space _ _ _).trans ?_
    have ht : (p : ℝ × Rd d).1 ≤ k + 1 := p.2.1.2
    have hx : ‖(p : ℝ × Rd d).2 - z‖ ≤ Cs * Real.exp (-n) := by rw [← dist_eq_norm]; exact p.2.2
    have hx2 : ‖(p : ℝ × Rd d).2 - z‖ ^ 2 ≤ (Cs * Real.exp (-n)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hx 2
    have he : Real.exp (2 * (p : ℝ × Rd d).1) ≤ Real.exp (2 * ((k : ℝ) + 1)) := Real.exp_le_exp.2 (by linarith)
    have e : Real.exp (2 * ((k : ℝ) + 1)) * (Cs * Real.exp (-(n : ℝ))) ^ 2 =
        (Real.exp 1 * Cs) ^ 2 * Real.exp (2 * ((k : ℝ) - n)) := by
      have h1 : Real.exp (2 * ((k : ℝ) + 1)) * Real.exp (-(n : ℝ)) ^ 2 =
          Real.exp 1 ^ 2 * Real.exp (2 * ((k : ℝ) - n)) := by
        rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      calc Real.exp (2 * ((k : ℝ) + 1)) * (Cs * Real.exp (-(n : ℝ))) ^ 2
          = Cs ^ 2 * (Real.exp (2 * ((k : ℝ) + 1)) * Real.exp (-(n : ℝ)) ^ 2) := by ring
        _ = Cs ^ 2 * (Real.exp 1 ^ 2 * Real.exp (2 * ((k : ℝ) - n))) := by rw [h1]
        _ = (Real.exp 1 * Cs) ^ 2 * Real.exp (2 * ((k : ℝ) - n)) := by ring
    have hE := Real.exp_pos (2 * ((k : ℝ) - n))
    calc bandL d * Real.exp (2 * (p : ℝ × Rd d).1) * ‖(p : ℝ × Rd d).2 - z‖ ^ 2
        ≤ bandL d * Real.exp (2 * ((k : ℝ) + 1)) * (Cs * Real.exp (-n)) ^ 2 := by gcongr
      _ = bandL d * ((Real.exp 1 * Cs) ^ 2 * Real.exp (2 * ((k : ℝ) - n))) := by rw [mul_assoc, e]
      _ ≤ σ2 := by
          rw [hσ2, Deficit.sliceA]
          have : 0 ≤ (Real.exp 1 * Cs) ^ 2 * Real.exp (2 * ((k : ℝ) - n)) := by positivity
          nlinarith
  have htail := LQGMetric.SupTail.tail_iSup_abs_le hX h0 hc hint hint' hM hM' hvar hu
  have hsub : {ω | ∃ p ∈ K, Deficit.sliceM d Cs + u < |bandField P W p.1 p.2 ω - bandField P W p.1 z ω|} ⊆
      {ω | Deficit.sliceM d Cs + u ≤ ⨆ p, |X p ω|} := by
    rintro ω ⟨p, hp, hlt⟩
    have hb : BddAbove (range fun p : K => |X p ω|) :=
      (isCompact_range (continuous_abs.comp (hc ω))).bddAbove
    exact hlt.le.trans (le_ciSup (f := fun p : K => |X p ω|) hb ⟨p, hp⟩)
  calc P {ω | ∃ p ∈ K, Deficit.sliceM d Cs + u < |bandField P W p.1 p.2 ω - bandField P W p.1 z ω|}
      ≤ P {ω | Deficit.sliceM d Cs + u ≤ ⨆ p, |X p ω|} := measure_mono hsub
    _ = ENNReal.ofReal (P.real {ω | Deficit.sliceM d Cs + u ≤ ⨆ p, |X p ω|}) :=
        (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (2 * Real.exp (-u ^ 2 / (2 * σ2))) := by
        refine ENNReal.ofReal_le_ofReal (htail.trans_eq ?_)
        rw [Real.sq_sqrt hσ0]

/-- **The tail of `R_n(z)`, uniformly in `n`** (CD l. 909–912: "summation in `j`"): for `u ≥ 1`,
`P(R_n(z) > M_s + u) ≤ 2 (1 − e^{−1/(2A)})^{−1} e^{−u²/(2A)}`, where
`R_n(z) = sup_{0 ≤ t ≤ n} sup_{‖x − z‖ ≤ C_* e^{−n}} |H_t(x) − H_t(z)|`. -/
theorem Deficit.measure_oscR_le (hW : IsWhiteNoise P W) {Cs : ℝ} (hCs : 0 < Cs) (n : ℕ) (z : Rd d) {u : ℝ}
    (hu : 1 ≤ u) :
    P {ω | ∃ t ∈ Icc (0 : ℝ) n, ∃ x ∈ closedBall z (Cs * Real.exp (-n)),
        Deficit.sliceM d Cs + u < |bandField P W t x ω - bandField P W t z ω|} ≤
      ENNReal.ofReal (2 / (1 - Real.exp (-(1 / (2 * Deficit.sliceA d Cs)))) *
        Real.exp (-u ^ 2 / (2 * Deficit.sliceA d Cs))) := by
  set A := Deficit.sliceA d Cs with hA
  have hA0 : 0 < A := Deficit.sliceA_pos d hCs
  set r := Real.exp (-(1 / (2 * A))) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by simp only [neg_lt_zero]; positivity)
  have hsub : {ω | ∃ t ∈ Icc (0 : ℝ) n, ∃ x ∈ closedBall z (Cs * Real.exp (-n)),
      Deficit.sliceM d Cs + u < |bandField P W t x ω - bandField P W t z ω|} ⊆
      ⋃ k ∈ Finset.range (n + 1), {ω | ∃ p ∈ Icc (k : ℝ) (k + 1) ×ˢ closedBall z (Cs * Real.exp (-n)),
        Deficit.sliceM d Cs + u < |bandField P W p.1 p.2 ω - bandField P W p.1 z ω|} := by
    rintro ω ⟨t, ht, x, hx, hlt⟩
    refine mem_iUnion₂.2 ⟨⌊t⌋₊, Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_of_le ht.2)),
      ⟨(t, x), Set.mk_mem_prod ⟨Nat.floor_le ht.1, (Nat.lt_floor_add_one t).le⟩ hx, hlt⟩⟩
  have hterm : ∀ k ∈ Finset.range (n + 1),
      2 * Real.exp (-u ^ 2 / (2 * (A * Real.exp (2 * ((k : ℝ) - n))))) ≤
        2 * Real.exp (-u ^ 2 / (2 * A)) * r ^ (n - k) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hj : ((n - k : ℕ) : ℝ) = n - k := by rw [Nat.cast_sub hkn]
    rw [hr, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    rw [hj]
    set j : ℝ := (n : ℝ) - k with hjdef
    have hj0 : 0 ≤ j := by rw [← hj]; exact Nat.cast_nonneg _
    have e1 : u ^ 2 / (2 * (A * Real.exp (2 * ((k : ℝ) - n)))) = u ^ 2 * Real.exp (2 * j) / (2 * A) := by
      rw [hjdef, show 2 * ((n : ℝ) - k) = -(2 * ((k : ℝ) - n)) by ring, Real.exp_neg]
      field_simp
    have h2 : 1 + 2 * j ≤ Real.exp (2 * j) := by linarith [Real.add_one_le_exp (2 * j)]
    have hu2 : 1 ≤ u ^ 2 := by nlinarith
    have h3 : u ^ 2 + j ≤ u ^ 2 * Real.exp (2 * j) := by nlinarith
    have h4 : (u ^ 2 + j) / (2 * A) ≤ u ^ 2 * Real.exp (2 * j) / (2 * A) :=
      div_le_div_of_nonneg_right h3 (by positivity)
    rw [neg_div, e1]
    have e2 : (u ^ 2 + j) / (2 * A) = u ^ 2 / (2 * A) + j * (1 / (2 * A)) := by field_simp
    rw [neg_div]
    linarith
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun k hk => (Deficit.slice_tail hW hCs (Nat.lt_succ_iff.1
    (Finset.mem_range.1 hk)) z (by linarith : (0 : ℝ) ≤ u)).trans (ENNReal.ofReal_le_ofReal (hterm k hk))).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Finset.mul_sum]
  have hgeo : ∑ k ∈ Finset.range (n + 1), r ^ (n - k) ≤ (1 - r)⁻¹ := by
    have e : ∑ k ∈ Finset.range (n + 1), r ^ (n - k) = ∑ j ∈ Finset.range (n + 1), r ^ j := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj => ?_
      congr 1
      have := Finset.mem_range.1 hj
      omega
    rw [e, ← tsum_geometric_of_lt_one hr0 hr1]
    exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ fun j _ => pow_nonneg hr0 j
  have hE := Real.exp_pos (-u ^ 2 / (2 * A))
  calc 2 * Real.exp (-u ^ 2 / (2 * A)) * ∑ k ∈ Finset.range (n + 1), r ^ (n - k)
      ≤ 2 * Real.exp (-u ^ 2 / (2 * A)) * (1 - r)⁻¹ := by gcongr
    _ = 2 / (1 - r) * Real.exp (-u ^ 2 / (2 * A)) := by rw [div_eq_mul_inv]; ring

/-- `[0, n] × B̄(z, r)` is the closure of the open set `(0, n) × B(z, r)` (`n, r > 0`). -/
theorem Deficit.col0_subset_closure {T r : ℝ} (hT : 0 < T) (hr : 0 < r) (z : Rd d) :
    Icc 0 T ×ˢ closedBall z r ⊆ closure (Ioo 0 T ×ˢ ball z r) := by
  rw [closure_prod_eq, closure_Ioo hT.ne, closure_ball z hr.ne']

/-- The final arithmetic of (6.5). -/
theorem Deficit.cond_tail_arith {G A Cv c C u u' v : ℝ} (hG0 : 0 ≤ G) (hA0 : 0 < A) (hCv0 : 0 < Cv)
    (hc1 : c ≤ 1 / (32 * A)) (hc2 : c ≤ 1 / (8 * Cv ^ 2)) (hu0 : 0 < u) (hu'4 : u / 4 ≤ u') (hv2 : u / 2 ≤ v)
    (hGC : G + 2 ≤ C) :
    G * Real.exp (-u' ^ 2 / (2 * A)) + 2 * Real.exp (-v ^ 2 / (2 * Cv ^ 2)) ≤ C * Real.exp (-c * u ^ 2) := by
  have hu2' : 0 ≤ u ^ 2 := sq_nonneg u
  have e1 : Real.exp (-u' ^ 2 / (2 * A)) ≤ Real.exp (-c * u ^ 2) := by
    refine Real.exp_le_exp.2 ?_
    have h1 : u ^ 2 / 16 ≤ u' ^ 2 := by nlinarith
    have h2 : c * u ^ 2 ≤ u ^ 2 / (32 * A) := by
      have := mul_le_mul_of_nonneg_right hc1 hu2'
      rwa [one_div_mul_eq_div] at this
    have h3 : u ^ 2 / (32 * A) ≤ u' ^ 2 / (2 * A) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    rw [neg_div, neg_mul]; linarith
  have e2 : Real.exp (-v ^ 2 / (2 * Cv ^ 2)) ≤ Real.exp (-c * u ^ 2) := by
    refine Real.exp_le_exp.2 ?_
    have h1 : u ^ 2 / 4 ≤ v ^ 2 := by nlinarith
    have h2 : c * u ^ 2 ≤ u ^ 2 / (8 * Cv ^ 2) := by
      have := mul_le_mul_of_nonneg_right hc2 hu2'
      rwa [one_div_mul_eq_div] at this
    have h3 : u ^ 2 / (8 * Cv ^ 2) ≤ v ^ 2 / (2 * Cv ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg Cv]
    rw [neg_div, neg_mul]; linarith
  have hE := Real.exp_pos (-c * u ^ 2)
  calc G * Real.exp (-u' ^ 2 / (2 * A)) + 2 * Real.exp (-v ^ 2 / (2 * Cv ^ 2))
      ≤ G * Real.exp (-c * u ^ 2) + 2 * Real.exp (-c * u ^ 2) := by gcongr
    _ = (G + 2) * Real.exp (-c * u ^ 2) := by ring
    _ ≤ C * Real.exp (-c * u ^ 2) := by gcongr

/-- **Node `cd.lem.6.1#eq6.5`: the conditional Gaussian tail (6.5)** (contract `cd.lem.6.1#eq6.5@crit-1`; CD l. 898–912).
For a buffer `C_* > 0` and `M ≥ 0` there are `C, c > 0` such that for every `n`, `z`, every Borel set
`B ⊆ [−M n, M n]` of values of `H_n(z)` and every `u ≥ C`:
`P(R_n(z) > u, H_n(z) ∈ B) ≤ C e^{−c u²} P(H_n(z) ∈ B)`, with
`R_n(z) = sup_{0 ≤ t ≤ n} sup_{‖x − z‖ ≤ C_* e^{−n}} |H_t(x) − H_t(z)|`.
This is `P[R_n(z) > u | H_n(z) = a] ≤ C e^{−c u²}` for (law-of-`H_n(z)`-almost) every `|a| ≤ M n`, stated without
conditioning on a null event. Proof: `H_t(x) − H_t(z) = Y_{t,x} + (β_{t,x}/n) H_n(z)` with `Y` independent of `H_n(z)`
(orthogonal white-noise vectors) and `|β| ≤ L C_*²/2` (the covariance with `H_n(z)` is `O(1)`, l. 908); the tail of `Y`
comes from the slice tails (`Deficit.measure_oscR_le`) and a Gaussian tail of `H_n(z)/n`. -/
theorem Deficit.measure_oscR_cond_le (hW : IsWhiteNoise P W) {Cs Mh : ℝ} (hCs : 0 < Cs) (hMh : 0 ≤ Mh) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (n : ℕ) (z : Rd d) (B : Set ℝ), MeasurableSet B →
      B ⊆ Icc (-(Mh * n)) (Mh * n) → ∀ u : ℝ, C ≤ u →
        P ({ω | ∃ t ∈ Icc (0 : ℝ) n, ∃ x ∈ closedBall z (Cs * Real.exp (-n)),
            u < |bandField P W t x ω - bandField P W t z ω|} ∩ {ω | bandField P W n z ω ∈ B}) ≤
          ENNReal.ofReal (C * Real.exp (-c * u ^ 2)) * P {ω | bandField P W n z ω ∈ B} := by
  have := hW.isProbabilityMeasure
  have hH := isBandField_bandField hW
  have hL := bandL_nonneg (d := d)
  set Ms := Deficit.sliceM d Cs with hMs
  have hMs0 : 0 ≤ Ms := by rw [hMs, Deficit.sliceM]; positivity
  set A := Deficit.sliceA d Cs with hA
  have hA0 : 0 < A := Deficit.sliceA_pos d hCs
  set G := 2 / (1 - Real.exp (-(1 / (2 * A)))) with hG
  have hG0 : 0 ≤ G := by
    have : Real.exp (-(1 / (2 * A))) < 1 := Real.exp_lt_one_iff.2 (by simp only [neg_lt_zero]; positivity)
    rw [hG]; exact div_nonneg (by norm_num) (by linarith)
  set Cv := (bandL d + 1) * Cs ^ 2 with hCv
  have hCv0 : 0 < Cv := by positivity
  set K₁ := Cv * Mh / 2 with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  set C := max (2 * K₁ + 4 * Ms + 4) (G + 2) with hC
  set c := min (1 / (32 * A)) (1 / (8 * Cv ^ 2)) with hc
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨C, c, lt_of_lt_of_le (by positivity) (le_max_left _ _), hc0, fun n z B hB hBsub u hu => ?_⟩
  have hu1 : 2 * K₁ + 4 * Ms + 4 ≤ u := (le_max_left _ _).trans hu
  have hu2 : G + 2 ≤ C := le_max_right _ _
  have hu0 : 0 < u := by linarith
  -- `n = 0`: the event is empty
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hempty : {ω | ∃ t ∈ Icc (0 : ℝ) ((0 : ℕ) : ℝ), ∃ x ∈ closedBall z (Cs * Real.exp (-((0 : ℕ) : ℝ))),
        u < |bandField P W t x ω - bandField P W t z ω|} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and, not_lt]
      intro t ht x _
      have ht0 : t ≤ 0 := by simpa using ht.2
      rw [ConformalDimension.Chaos.bandField_of_nonpos ht0, ConformalDimension.Chaos.bandField_of_nonpos ht0,
        sub_self, abs_zero]
      exact hu0.le
    rw [hempty, empty_inter, measure_empty]
    exact bot_le
  -- `n ≥ 1`
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (ℝ × Rd d)
  set r := Cs * Real.exp (-(n : ℝ)) with hr
  have hr0 : 0 < r := by positivity
  set S : Set (ℝ × Rd d) := (Icc 0 (n : ℝ) ×ˢ closedBall z r) ∩ D with hS
  have hSc : S.Countable := hDc.mono inter_subset_right
  have : Countable S := hSc.to_subtype
  set Z : Ω → ℝ := bandField P W n z with hZ
  set β : ℝ × Rd d → ℝ := fun p => bandG (min p.1 n) (p.2 - z) - min p.1 n with hβ
  have hβle : ∀ p ∈ S, |β p| ≤ Cv / 2 := by
    intro p hp
    have hp' := hp.1
    have ht0 : 0 ≤ p.1 := hp'.1.1
    have hxz : ‖p.2 - z‖ ≤ Cs * Real.exp (-n) := by rw [← dist_eq_norm]; exact hp'.2
    have h := Deficit.abs_min_sub_bandG_le hn0.le ht0 hxz
    rw [abs_sub_comm] at h
    calc |β p| ≤ bandL d / 2 * Cs ^ 2 := h
      _ ≤ Cv / 2 := by rw [hCv]; nlinarith [sq_nonneg Cs]
  set Y : S → Ω → ℝ := fun p ω => bandField P W (p : ℝ × Rd d).1 (p : ℝ × Rd d).2 ω -
    bandField P W (p : ℝ × Rd d).1 z ω - β p / n * Z ω with hY
  set U : S → WN d := fun p => bandT (p : ℝ × Rd d).1 (p : ℝ × Rd d).2 - bandT (p : ℝ × Rd d).1 z -
    (β p / n) • bandT n z with hU
  -- orthogonality and independence
  have horth : ∀ (p : S) (_ : Unit), inner ℝ (U p) (bandT n z) = 0 := by
    intro p _
    have ht0 : 0 ≤ (p : ℝ × Rd d).1 := p.2.1.1.1
    have hm0 : 0 ≤ min (p : ℝ × Rd d).1 n := le_min ht0 hn0.le
    simp only [hU, inner_sub_left, real_inner_smul_left, ConformalDimension.Chaos.inner_bandT, sub_self, min_self,
      bandG_self hm0, bandG_self hn0.le, hβ]
    field_simp
    ring
  have hind0 := hW.indepFun_of_inner_eq_zero U (fun _ : Unit => bandT n z) horth
  have hYW : ∀ p : S, (fun ω => W (U p) ω) =ᵐ[P] Y p := fun p => by
    filter_upwards [hW.sub_ae (bandT (p : ℝ × Rd d).1 (p : ℝ × Rd d).2 - bandT (p : ℝ × Rd d).1 z)
        ((β p / n) • bandT n z),
      hW.sub_ae (bandT (p : ℝ × Rd d).1 (p : ℝ × Rd d).2) (bandT (p : ℝ × Rd d).1 z),
      hW.smul_ae (β p / n) (bandT n z), hH.ae_eq (p : ℝ × Rd d).1 (p : ℝ × Rd d).2,
      hH.ae_eq (p : ℝ × Rd d).1 z, hH.ae_eq n z] with ω h1 h2 h3 h4 h5 h6
    simp only [hU, hY, hZ]
    rw [h1, h2, h3, h4, h5, h6]
  have hind : IndepFun (fun ω (p : S) => Y p ω) (fun ω (_ : Unit) => Z ω) P := by
    refine hind0.congr ?_ ?_
    · filter_upwards [ae_all_iff.2 hYW] with ω hω
      funext p; exact hω p
    · filter_upwards [hH.ae_eq n z] with ω hω
      funext _; exact hω.symm
  -- the events
  set v := u - K₁ with hv
  set E1 : Set (S → ℝ) := {g | ∃ p, v < |g p|} with hE1
  have hE1m : MeasurableSet E1 := by
    have e : E1 = ⋃ p : S, {g : S → ℝ | v < |g p|} := by ext g; simp [hE1]
    rw [e]
    exact MeasurableSet.iUnion fun p => measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (measurable_pi_apply p))
  set E2 : Set (Unit → ℝ) := {g | g () ∈ B} with hE2
  have hE2m : MeasurableSet E2 := measurable_pi_apply () hB
  have hmul := hind.measure_inter_preimage_eq_mul E1 E2 hE1m hE2m
  have hpre2 : (fun ω (_ : Unit) => Z ω) ⁻¹' E2 = {ω | bandField P W n z ω ∈ B} := rfl
  -- inclusion of the event
  have hincl : {ω | ∃ t ∈ Icc (0 : ℝ) n, ∃ x ∈ closedBall z (Cs * Real.exp (-n)),
      u < |bandField P W t x ω - bandField P W t z ω|} ∩ {ω | bandField P W n z ω ∈ B} ⊆
      (fun ω (p : S) => Y p ω) ⁻¹' E1 ∩ (fun ω (_ : Unit) => Z ω) ⁻¹' E2 := by
    rintro ω ⟨⟨t, ht, x, hx, hlt⟩, hZB⟩
    refine ⟨?_, hZB⟩
    obtain ⟨q, hqS, hq⟩ := Deficit.exists_mem_dense_of_continuous hDd (isOpen_Ioo.prod isOpen_ball)
      (prod_mono Ioo_subset_Icc_self ball_subset_closedBall) (Deficit.col0_subset_closure hn0 hr0 z)
      (g := fun q : ℝ × Rd d => |bandField P W q.1 q.2 ω - bandField P W q.1 z ω|)
      (continuous_abs.comp (((isBandField_bandField hW).continuous ω).sub
        ((isBandField_bandField hW).continuous ω |>.comp (continuous_fst.prodMk continuous_const))))
      ⟨(t, x), Set.mk_mem_prod ht hx, hlt⟩
    refine ⟨⟨q, hqS⟩, ?_⟩
    have hZb : |Z ω| ≤ Mh * n := abs_le.2 (hBsub hZB)
    have hβq := hβle q hqS
    have e : bandField P W q.1 q.2 ω - bandField P W q.1 z ω = Y ⟨q, hqS⟩ ω + β q / n * Z ω := by
      simp only [hY]; ring
    have h1 : |β q / n * Z ω| ≤ K₁ := by
      rw [abs_mul, abs_div, abs_of_pos hn0, hK₁]
      calc |β q| / n * |Z ω| ≤ Cv / 2 / n * (Mh * n) := by gcongr
        _ = Cv * Mh / 2 := by field_simp
    have h2 := abs_add_le (Y ⟨q, hqS⟩ ω) (β q / n * Z ω)
    change u < |bandField P W q.1 q.2 ω - bandField P W q.1 z ω| at hq
    rw [e] at hq
    show v < |Y ⟨q, hqS⟩ ω|
    linarith
  -- the tail of `Y`
  set u' := v / 2 - Ms with hu'
  have hu'1 : 1 ≤ u' := by rw [hu', hv]; linarith
  have hu'4 : u / 4 ≤ u' := by rw [hu', hv]; linarith
  have hv2 : u / 2 ≤ v := by rw [hv]; linarith
  have hT : (fun ω (p : S) => Y p ω) ⁻¹' E1 ⊆
      {ω | ∃ t ∈ Icc (0 : ℝ) n, ∃ x ∈ closedBall z (Cs * Real.exp (-n)),
        Ms + u' < |bandField P W t x ω - bandField P W t z ω|} ∪ {ω | n * v / Cv ≤ |Z ω|} := by
    rintro ω ⟨p, hp⟩
    by_cases h : v / 2 < |bandField P W (p : ℝ × Rd d).1 (p : ℝ × Rd d).2 ω - bandField P W (p : ℝ × Rd d).1 z ω|
    · left
      exact ⟨(p : ℝ × Rd d).1, p.2.1.1, (p : ℝ × Rd d).2, p.2.1.2, by rw [hu']; linarith⟩
    · right
      replace h := not_lt.1 h
      have hβp := hβle p p.2
      have e : Y p ω = (bandField P W (p : ℝ × Rd d).1 (p : ℝ × Rd d).2 ω - bandField P W (p : ℝ × Rd d).1 z ω) -
          β p / n * Z ω := rfl
      have h2 : |Y p ω| ≤ |bandField P W (p : ℝ × Rd d).1 (p : ℝ × Rd d).2 ω -
          bandField P W (p : ℝ × Rd d).1 z ω| + |β p / n * Z ω| := by rw [e]; exact abs_sub _ _
      have h3 : |β p / n * Z ω| ≤ Cv / 2 / n * |Z ω| := by
        rw [abs_mul, abs_div, abs_of_pos hn0]; gcongr
      have hp' : v < |Y p ω| := hp
      have h4 : v / 2 ≤ Cv / 2 / n * |Z ω| := by linarith
      show n * v / Cv ≤ |Z ω|
      rw [div_le_iff₀ hCv0]
      have e5 : Cv / 2 / n * |Z ω| = Cv * |Z ω| / (2 * n) := by field_simp
      rw [e5, le_div_iff₀ (by positivity)] at h4
      linarith
  have hT1 := Deficit.measure_oscR_le hW hCs n z hu'1
  have hT2 : P {ω | n * v / Cv ≤ |Z ω|} ≤ ENNReal.ofReal (2 * Real.exp (-v ^ 2 / (2 * Cv ^ 2))) := by
    have hlaw := hH.hasLaw hW (Nat.cast_nonneg n) z
    have h := LQGMetric.DZZ.tail_abs_le_of_hasLaw_le hlaw hn0
      (le_of_eq (Real.coe_toNNReal _ (Nat.cast_nonneg n)))
      (div_nonneg (mul_nonneg hn0.le (by linarith)) hCv0.le : 0 ≤ n * v / Cv)
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal (h.trans ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    have e : (n * v / Cv) ^ 2 / (2 * n) = n * (v ^ 2 / (2 * Cv ^ 2)) := by field_simp
    rw [neg_div, neg_div, neg_le_neg_iff, e]
    have : 0 ≤ v ^ 2 / (2 * Cv ^ 2) := by positivity
    exact le_mul_of_one_le_left this hn1
  have hY1 : P ((fun ω (p : S) => Y p ω) ⁻¹' E1) ≤ ENNReal.ofReal (C * Real.exp (-c * u ^ 2)) := by
    refine (measure_mono hT).trans ((measure_union_le _ _).trans ((add_le_add hT1 hT2).trans ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    exact Deficit.cond_tail_arith hG0 hA0 hCv0 (min_le_left _ _) (min_le_right _ _) hu0 hu'4 hv2 hu2
  calc P ({ω | ∃ t ∈ Icc (0 : ℝ) n, ∃ x ∈ closedBall z (Cs * Real.exp (-n)),
          u < |bandField P W t x ω - bandField P W t z ω|} ∩ {ω | bandField P W n z ω ∈ B})
      ≤ P ((fun ω (p : S) => Y p ω) ⁻¹' E1 ∩ (fun ω (_ : Unit) => Z ω) ⁻¹' E2) := measure_mono hincl
    _ = P ((fun ω (p : S) => Y p ω) ⁻¹' E1) * P {ω | bandField P W n z ω ∈ B} := by rw [hmul, hpre2]
    _ ≤ ENNReal.ofReal (C * Real.exp (-c * u ^ 2)) * P {ω | bandField P W n z ω ∈ B} := by gcongr

end CriticalCase.CD
