import PositiveQMetric.S08.Lemma81
import PositiveQMetric.S08.ChargeCancellation
import PositiveQMetric.S08.FallbackArithmetic

/-!
# SV-08.6: cancel the centre weights, then average

Proposition 8.2, proof, paper text lines 1702–1710 (PDF pp. 31–32): "Their ratio is at most
`C R_N (1+ℓ)^C e^{δℓ}`. The factor `2^{-ℓ}` supplied by Lemma 8.1 makes the resulting relative
attachment coefficient at most `C R_N 2^{-cM} ≤ C R_N 2^{-cL}`."

* `charge_ratio_nonterminal`, `charge_ratio_terminal`: the upper/lower charge formulas of
  SV-08.5 share the centre factor `2^{-ℓ} e^{ξ H_ℓ(z)}` (resp. `2^{-N} e^{ξ X_N(z)}` at the terminal
  scale), which cancels *before* a coordinate level is chosen; the ratio is at most
  `(c_U/c_l) R_N (1+ℓ)^a e^{2ε'ℓ}` because `B_{N-ℓ}/C_{N-ℓ} = R_{N-ℓ} ≤ R_N` and `R_N ≥ 1`.
  Nothing is assumed about the (random) centre value.
* `relative_coefficient_le`: `∑_{ℓ=m}^N 2^{-ℓ} · K R (1+ℓ)^a e^{θℓ} · C_J (1+ℓ)^b ≤ C K C_J R 2^{-cm}`
  for a fixed `θ < log 2`, with `c = (log 2 - θ)/(2 log 2)`, uniformly in `m, N, R, K`.
* `relative_attachment_of_cancelled_charges`: Lemma 8.1 with these budgets gives the internal
  set distance bound `C K C_J R_N 2^{-cm} len_D(P)/(b-a)` simultaneously for every arm.
-/

noncomputable section
open Set MeasureTheory Finset
open HigherDimLFPP.DGZ HigherDimLQGMetric.DGZ
open scoped ENNReal

namespace PositiveQMetric

/-- The nonterminal upper charge of SV-08.5: `c_U (1+ℓ)^a 2^{-ℓ} B_{N-ℓ} e^{ξ h + ε'ℓ}`, where `h`
is the coarse centre value `H_ℓ(z)`. -/
def s08UpperCharge (cU : ℝ) (a : ℕ) (B : ℕ → ℝ) (ξ ε : ℝ) (N ℓ : ℕ) (h : ℝ) : ℝ :=
  cU * (1 + (ℓ : ℝ)) ^ a * rscale ℓ * B (N - ℓ) * Real.exp (ξ * h + ε * ℓ)

/-- The nonterminal lower charge of SV-08.5: `c_* 2^{-ℓ} C_{N-ℓ} e^{ξ h - ε'ℓ}`. -/
def s08LowerCharge (cl : ℝ) (C : ℕ → ℝ) (ξ ε : ℝ) (N ℓ : ℕ) (h : ℝ) : ℝ :=
  cl * rscale ℓ * C (N - ℓ) * Real.exp (ξ * h - ε * ℓ)

/-- The terminal upper charge: `c_U (1+N)^a 2^{-N} e^{ξ X_N(z) + ε'N}`. -/
def s08TerminalUpperCharge (cU : ℝ) (a : ℕ) (ξ ε : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  cU * (1 + (N : ℝ)) ^ a * rscale N * Real.exp (ξ * x + ε * N)

/-- The terminal lower charge: `c_* 2^{-N} e^{ξ X_N(z) - ε'N}`. -/
def s08TerminalLowerCharge (cl : ℝ) (ξ ε : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  cl * rscale N * Real.exp (ξ * x - ε * N)

/-- SV-08.6, nonterminal scale: the common factor `2^{-ℓ} e^{ξ H_ℓ(z)}` cancels and
`U_ℓ(z) ≤ (c_U/c_l) R_N (1+ℓ)^a e^{2ε'ℓ} · l_ℓ(z)` for the §7 envelopes `B = R·C`. -/
theorem charge_ratio_nonterminal (Am Cn : ℕ → ℝ) (hC : ∀ n, 0 < Cn n)
    {cU cl : ℝ} (hcU : 0 ≤ cU) (hcl : 0 < cl) (a : ℕ) (ξ ε : ℝ) {N ℓ : ℕ} (hℓ : ℓ ≤ N)
    (h : ℝ) :
    s08UpperCharge cU a (combinedEnvelope Am Cn) ξ ε N ℓ h ≤
      (cU / cl) * recordRatio Am Cn N * (1 + (ℓ : ℝ)) ^ a * Real.exp (2 * ε * ℓ) *
        s08LowerCharge cl Cn ξ ε N ℓ h := by
  unfold s08UpperCharge s08LowerCharge combinedEnvelope
  have hR := recordRatio_monotone Am Cn (Nat.sub_le N ℓ)
  have hR0 := (recordRatio_pos Am Cn (N - ℓ)).le
  have hCpos := hC (N - ℓ)
  have hr := rscale_pos ℓ
  have hp : 0 ≤ (1 + (ℓ : ℝ)) ^ a := by positivity
  have hexp : Real.exp (ξ * h + ε * ℓ) =
      Real.exp (2 * ε * ℓ) * Real.exp (ξ * h - ε * ℓ) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  have hE1 := Real.exp_pos (2 * ε * ℓ)
  have hE2 := Real.exp_pos (ξ * h - ε * ℓ)
  have key : cU * (1 + (ℓ : ℝ)) ^ a * rscale ℓ * (recordRatio Am Cn (N - ℓ) * Cn (N - ℓ)) *
      (Real.exp (2 * ε * ℓ) * Real.exp (ξ * h - ε * ℓ)) ≤
      cU * (1 + (ℓ : ℝ)) ^ a * rscale ℓ * (recordRatio Am Cn N * Cn (N - ℓ)) *
      (Real.exp (2 * ε * ℓ) * Real.exp (ξ * h - ε * ℓ)) := by
    gcongr
  refine key.trans (le_of_eq ?_)
  field_simp

/-- SV-08.6, terminal scale: the `X_N(z)` factor cancels directly; since `R_N ≥ 1` the same
form of bound holds. -/
theorem charge_ratio_terminal (Am Cn : ℕ → ℝ) {cU cl : ℝ} (hcU : 0 ≤ cU) (hcl : 0 < cl)
    (a : ℕ) (ξ ε : ℝ) (N : ℕ) (x : ℝ) :
    s08TerminalUpperCharge cU a ξ ε N x ≤
      (cU / cl) * recordRatio Am Cn N * (1 + (N : ℝ)) ^ a * Real.exp (2 * ε * N) *
        s08TerminalLowerCharge cl ξ ε N x := by
  unfold s08TerminalUpperCharge s08TerminalLowerCharge
  have hR := one_le_recordRatio Am Cn N
  have hr := rscale_pos N
  have hexp : Real.exp (ξ * x + ε * N) =
      Real.exp (2 * ε * N) * Real.exp (ξ * x - ε * N) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  have hE1 := Real.exp_pos (2 * ε * N)
  have hE2 := Real.exp_pos (ξ * x - ε * N)
  have hp : 0 ≤ (1 + (N : ℝ)) ^ a := by positivity
  have key : cU * (1 + (N : ℝ)) ^ a * rscale N * (Real.exp (2 * ε * N) * Real.exp (ξ * x - ε * N))
      ≤ cU * (1 + (N : ℝ)) ^ a * rscale N * (Real.exp (2 * ε * N) * Real.exp (ξ * x - ε * N)) *
        recordRatio Am Cn N := by
    have h0 : 0 ≤ cU * (1 + (N : ℝ)) ^ a * rscale N *
        (Real.exp (2 * ε * N) * Real.exp (ξ * x - ε * N)) := by positivity
    nlinarith
  refine key.trans (le_of_eq ?_)
  field_simp

/-- `2^{-ℓ} e^{θℓ} = e^{-(log 2 - θ)ℓ}`. -/
theorem rscale_mul_exp (θ : ℝ) (ℓ : ℕ) :
    rscale ℓ * Real.exp (θ * ℓ) = Real.exp (-(Real.log 2 - θ) * ℓ) := by
  rw [rscale_eq_exp_log, ← Real.exp_add]
  congr 1
  ring

/-- SV-08.6, the scale sum: for fixed `θ ∈ [0, log 2)` and polynomial degrees `a, b`, there are
`C, c > 0` with `∑_{ℓ=m}^N 2^{-ℓ} (1+ℓ)^{a+b} e^{θℓ} ≤ C 2^{-cm}` uniformly in `m, N`. -/
theorem relative_coefficient_le (k : ℕ) {θ : ℝ} (hθ : θ < Real.log 2) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ m N : ℕ,
      (∑ ℓ ∈ Finset.Icc m N, rscale ℓ * ((1 + (ℓ : ℝ)) ^ k * Real.exp (θ * ℓ))) ≤
        C * Real.exp (-(c * Real.log 2) * m) := by
  have hα : 0 < Real.log 2 - θ := by linarith
  obtain ⟨C, hC, hsum⟩ := polynomial_exp_tail_le k hα
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C, (Real.log 2 - θ) / 2 / Real.log 2, hC, by positivity, fun m N => ?_⟩
  have heq : ∀ ℓ : ℕ, rscale ℓ * ((1 + (ℓ : ℝ)) ^ k * Real.exp (θ * ℓ)) =
      (1 + (ℓ : ℝ)) ^ k * Real.exp (-(Real.log 2 - θ) * ℓ) := by
    intro ℓ
    rw [← rscale_mul_exp]
    ring
  simp_rw [heq]
  refine (hsum m N).trans (le_of_eq ?_)
  congr 2
  field_simp

/-- SV-08.6, the relative coefficient in `ℝ≥0∞`: with `A_ℓ = K R (1+ℓ)^a e^{θℓ}` and supports of
multiplicity `J_ℓ ≤ C_J (1+ℓ)^b`, the coefficient `∑_{ℓ=m}^N 2^{-ℓ} A_ℓ J_ℓ` of Lemma 8.1 is at most
`C K C_J R 2^{-cm}`; the constants depend only on `a, b, θ`. -/
theorem relative_coefficient_ennreal_le (a b : ℕ) {θ : ℝ} (hθ : θ < Real.log 2) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (m N : ℕ) (K R CJ : ℝ), 0 ≤ K → 0 ≤ R → 0 ≤ CJ →
      ∀ J : ℕ → ℕ, (∀ ℓ ∈ Finset.Icc m N, (J ℓ : ℝ) ≤ CJ * (1 + (ℓ : ℝ)) ^ b) →
      (∑' ℓ : (↑(Finset.Icc m N) : Set ℕ), ENNReal.ofReal (rscale ℓ) *
          ENNReal.ofReal (K * R * (1 + (ℓ : ℝ)) ^ a * Real.exp (θ * ℓ)) * (J ℓ : ℝ≥0∞)) ≤
        ENNReal.ofReal (C * K * CJ * R * Real.exp (-(c * Real.log 2) * m)) := by
  obtain ⟨C, c, hC, hc, hsum⟩ := relative_coefficient_le (a + b) hθ
  refine ⟨C, c, hC, hc, fun m N K R CJ hK hR hCJ J hJ => ?_⟩
  rw [Finset.tsum_subtype' (Finset.Icc m N) (fun ℓ => ENNReal.ofReal (rscale ℓ) *
    ENNReal.ofReal (K * R * (1 + (ℓ : ℝ)) ^ a * Real.exp (θ * ℓ)) * (J ℓ : ℝ≥0∞))]
  have hterm : ∀ ℓ ∈ Finset.Icc m N, ENNReal.ofReal (rscale ℓ) *
      ENNReal.ofReal (K * R * (1 + (ℓ : ℝ)) ^ a * Real.exp (θ * ℓ)) * (J ℓ : ℝ≥0∞) ≤
      ENNReal.ofReal (K * CJ * R *
        (rscale ℓ * ((1 + (ℓ : ℝ)) ^ (a + b) * Real.exp (θ * ℓ)))) := by
    intro ℓ hℓ
    have hr := (rscale_pos ℓ).le
    have hp : 0 ≤ (1 + (ℓ : ℝ)) ^ a := by positivity
    have he := (Real.exp_pos (θ * ℓ)).le
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hr, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hJℓ := hJ ℓ hℓ
    rw [pow_add]
    calc rscale ℓ * (K * R * (1 + (ℓ : ℝ)) ^ a * Real.exp (θ * ℓ)) * (J ℓ : ℝ)
        ≤ rscale ℓ * (K * R * (1 + (ℓ : ℝ)) ^ a * Real.exp (θ * ℓ)) *
          (CJ * (1 + (ℓ : ℝ)) ^ b) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ ∑ ℓ ∈ Finset.Icc m N, ENNReal.ofReal (K * CJ * R *
        (rscale ℓ * ((1 + (ℓ : ℝ)) ^ (a + b) * Real.exp (θ * ℓ)))) := Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (K * CJ * R * ∑ ℓ ∈ Finset.Icc m N,
        rscale ℓ * ((1 + (ℓ : ℝ)) ^ (a + b) * Real.exp (θ * ℓ))) := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
      intro ℓ _
      have hr := (rscale_pos ℓ).le
      positivity
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have := hsum m N
      have h0 : 0 ≤ K * CJ * R := by positivity
      calc K * CJ * R * ∑ ℓ ∈ Finset.Icc m N,
            rscale ℓ * ((1 + (ℓ : ℝ)) ^ (a + b) * Real.exp (θ * ℓ))
          ≤ K * CJ * R * (C * Real.exp (-(c * Real.log 2) * m)) := by gcongr
        _ = _ := by ring

/-- **SV-08.6** (relative attachment, deterministic form). On one outcome, let the hypotheses of
Lemma 8.1 hold at the scales `ℓ ∈ [m,N]` with `U_ℓ(z) ≤ K R (1+ℓ)^a e^{θℓ} l_ℓ(z)` (the cancelled
ratio of `charge_ratio_nonterminal` / `charge_ratio_terminal`, with `R = R_N`, `θ = 2ε'`) and
shell multiplicities `J_ℓ ≤ C_J (1+ℓ)^b`. Then every such arm is within internal distance
`C K C_J R 2^{-cm} len_D(P)/(b-a)` of the core. The constants `C, c` depend only on `a, b, θ`;
the statement is simultaneous over all arms (no arm-indexed choice). -/
theorem relative_attachment_of_cancelled_charges (a b : ℕ) {θ : ℝ} (hθ : θ < Real.log 2) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {d : ℕ} (D : ExtMetric (Space d)) (V : Set (Space d)) (Kc : Set V) (P : ℝ → Space d)
      (hcurve : D.IsCurve P 0 1) (hlen : D.len P 0 1 ≠ ⊤)
      (hcont : ContinuousOn P (Icc 0 1)) (hPV : MapsTo P (Icc 0 1) V)
      (i : Fin d) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {a' b' γ : ℝ} (hab : a' < b') (hγ : 0 < γ)
      (hstart : σ * (P 0).ofLp i < a' - γ) (hend : b' + γ < σ * (P 1).ofLp i)
      (m N : ℕ) (center : ℕ → (Fin d → ℤ) → Space d) (inner outer : ℕ → ℝ)
      (hcell : ∀ ℓ ∈ Finset.Icc m N, ∀ z, armDyadicCell ℓ z ⊆ cbox (center ℓ z) (inner ℓ))
      (hio : ∀ ℓ ∈ Finset.Icc m N, inner ℓ < outer ℓ)
      (hbuf : ∀ ℓ ∈ Finset.Icc m N, outer ℓ < γ / 2)
      (U l : ℕ → (Fin d → ℤ) → ℝ≥0∞) (K R CJ : ℝ) (J : ℕ → ℕ),
      0 ≤ K → 0 ≤ R → 0 ≤ CJ →
      (∀ ℓ ∈ Finset.Icc m N, ∀ z s t, 0 ≤ s → s < t → t ≤ 1 →
        P s ∈ cbox (center ℓ z) (inner ℓ) \ obox (center ℓ z) (inner ℓ) →
        P t ∈ cbox (center ℓ z) (outer ℓ) \ obox (center ℓ z) (outer ℓ) →
        (∀ u ∈ Icc s t, P u ∈ cbox (center ℓ z) (outer ℓ) \ obox (center ℓ z) (inner ℓ)) →
        l ℓ z ≤ D.len P s t) →
      (∀ ℓ ∈ Finset.Icc m N, ∀ (F : Finset (Fin d → ℤ)) (y : Space d),
        (∑ z ∈ F, (cbox (center ℓ z) (outer ℓ)).indicator (fun _ => (1 : ℝ≥0∞)) y) ≤ J ℓ) →
      (∀ ℓ ∈ Finset.Icc m N, (J ℓ : ℝ) ≤ CJ * (1 + (ℓ : ℝ)) ^ b) →
      (∀ ℓ ∈ Finset.Icc m N, ∀ z,
        U ℓ z ≤ ENNReal.ofReal (K * R * (1 + (ℓ : ℝ)) ^ a * Real.exp (θ * ℓ)) * l ℓ z) →
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1), σ * (P s).ofLp i ∈ Icc a' b' →
        D.internalSetDist V {(⟨P s, hPV hs⟩ : V)} Kc ≤
          ∑ ℓ ∈ Finset.Icc m N, U ℓ (armCellIndex ℓ (P s))) →
      D.internalSetDist V {y : V | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = P s} Kc ≤
        ENNReal.ofReal (C * K * CJ * R * Real.exp (-(c * Real.log 2) * m)) *
          (D.len P 0 1 / ENNReal.ofReal (b' - a')) := by
  obtain ⟨C, c, hC, hc, hcoef⟩ := relative_coefficient_ennreal_le a b hθ
  refine ⟨C, c, hC, hc, ?_⟩
  intro d D V Kc P hcurve hlen hcont hPV i σ hσ a' b' γ hab hγ hstart hend m N center inner outer
    hcell hio hbuf U l K R CJ J hK hR hCJ hlower hmult hJ hupper hattach
  have hS : ∀ ℓ, ℓ ∈ ((Finset.Icc m N : Finset ℕ) : Set ℕ) ↔ ℓ ∈ Finset.Icc m N := fun ℓ =>
    Finset.mem_coe
  have hmain := coordinate_averaging_lemma D V Kc P hcurve hlen hcont hPV i hσ hab hγ hstart hend
    ((Finset.Icc m N : Finset ℕ) : Set ℕ) center inner outer
    (fun ℓ hℓ => hcell ℓ hℓ) (fun ℓ hℓ => hio ℓ hℓ) (fun ℓ hℓ => hbuf ℓ hℓ) U l
    (fun ℓ => ENNReal.ofReal (K * R * (1 + (ℓ : ℝ)) ^ a * Real.exp (θ * ℓ))) J
    (fun ℓ hℓ => hlower ℓ hℓ) (fun ℓ hℓ => hmult ℓ hℓ) (fun ℓ hℓ => hupper ℓ hℓ)
    (fun s hs hlev => by
      refine (hattach s hs hlev).trans (le_of_eq ?_)
      exact (Finset.tsum_subtype' (Finset.Icc m N) (fun ℓ => U ℓ (armCellIndex ℓ (P s)))).symm)
  refine hmain.trans ?_
  rw [mul_comm]
  exact mul_le_mul' (hcoef m N K R CJ hK hR hCJ J hJ) le_rfl


/-- **SV-08.6, point form**: the cancelled-charge coefficient bound at an arm point selected by the
coordinate averaging (`coordinate_averaging_point`). -/
theorem relative_attachment_point (a b : ℕ) {θ : ℝ} (hθ : θ < Real.log 2) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {d : ℕ} (D : ExtMetric (Space d)) (V : Set (Space d)) (P : ℝ → Space d)
      (hcurve : D.IsCurve P 0 1) (hlen : D.len P 0 1 ≠ ⊤)
      (hcont : ContinuousOn P (Icc 0 1)) (hPV : MapsTo P (Icc 0 1) V)
      (i : Fin d) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {a' b' γ : ℝ} (hab : a' < b') (hγ : 0 < γ)
      (hstart : σ * (P 0).ofLp i < a' - γ) (hend : b' + γ < σ * (P 1).ofLp i)
      (m N : ℕ) (center : ℕ → (Fin d → ℤ) → Space d) (inner outer : ℕ → ℝ)
      (hcell : ∀ ℓ ∈ Finset.Icc m N, ∀ z, armDyadicCell ℓ z ⊆ cbox (center ℓ z) (inner ℓ))
      (hio : ∀ ℓ ∈ Finset.Icc m N, inner ℓ < outer ℓ)
      (hbuf : ∀ ℓ ∈ Finset.Icc m N, outer ℓ < γ / 2)
      (U l : ℕ → (Fin d → ℤ) → ℝ≥0∞) (K R CJ : ℝ) (J : ℕ → ℕ),
      0 ≤ K → 0 ≤ R → 0 ≤ CJ →
      (∀ ℓ ∈ Finset.Icc m N, ∀ z s t, 0 ≤ s → s < t → t ≤ 1 →
        P s ∈ cbox (center ℓ z) (inner ℓ) \ obox (center ℓ z) (inner ℓ) →
        P t ∈ cbox (center ℓ z) (outer ℓ) \ obox (center ℓ z) (outer ℓ) →
        (∀ u ∈ Icc s t, P u ∈ cbox (center ℓ z) (outer ℓ) \ obox (center ℓ z) (inner ℓ)) →
        l ℓ z ≤ D.len P s t) →
      (∀ ℓ ∈ Finset.Icc m N, ∀ (F : Finset (Fin d → ℤ)) (y : Space d),
        (∑ z ∈ F, (cbox (center ℓ z) (outer ℓ)).indicator (fun _ => (1 : ℝ≥0∞)) y) ≤ J ℓ) →
      (∀ ℓ ∈ Finset.Icc m N, (J ℓ : ℝ) ≤ CJ * (1 + (ℓ : ℝ)) ^ b) →
      (∀ ℓ ∈ Finset.Icc m N, ∀ z,
        U ℓ z ≤ ENNReal.ofReal (K * R * (1 + (ℓ : ℝ)) ^ a * Real.exp (θ * ℓ)) * l ℓ z) →
      ∃ s ∈ Icc (0 : ℝ) 1, σ * (P s).ofLp i ∈ Icc a' b' ∧
        ∑ ℓ ∈ Finset.Icc m N, U ℓ (armCellIndex ℓ (P s)) ≤
          ENNReal.ofReal (C * K * CJ * R * Real.exp (-(c * Real.log 2) * m)) *
            (D.len P 0 1 / ENNReal.ofReal (b' - a')) := by
  obtain ⟨C, c, hC, hc, hcoef⟩ := relative_coefficient_ennreal_le a b hθ
  refine ⟨C, c, hC, hc, ?_⟩
  intro d D V P hcurve hlen hcont hPV i σ hσ a' b' γ hab hγ hstart hend m N center inner outer
    hcell hio hbuf U l K R CJ J hK hR hCJ hlower hmult hJ hupper
  have hS : ∀ ℓ, ℓ ∈ ((Finset.Icc m N : Finset ℕ) : Set ℕ) ↔ ℓ ∈ Finset.Icc m N := fun ℓ =>
    Finset.mem_coe
  obtain ⟨s, hs, hlev, hmain⟩ := coordinate_averaging_point D V P hcurve hlen hcont hPV i hσ hab
    hγ hstart hend ((Finset.Icc m N : Finset ℕ) : Set ℕ) center inner outer
    (fun ℓ hℓ => hcell ℓ hℓ) (fun ℓ hℓ => hio ℓ hℓ) (fun ℓ hℓ => hbuf ℓ hℓ) U l
    (fun ℓ => ENNReal.ofReal (K * R * (1 + (ℓ : ℝ)) ^ a * Real.exp (θ * ℓ))) J
    (fun ℓ hℓ => hlower ℓ hℓ) (fun ℓ hℓ => hmult ℓ hℓ) (fun ℓ hℓ => hupper ℓ hℓ)
  refine ⟨s, hs, hlev, ?_⟩
  rw [← Finset.tsum_subtype' (Finset.Icc m N) (fun ℓ => U ℓ (armCellIndex ℓ (P s)))]
  refine hmain.trans ?_
  rw [mul_comm]
  exact mul_le_mul' (hcoef m N K R CJ hK hR hCJ J hJ) le_rfl

end PositiveQMetric

#print axioms PositiveQMetric.charge_ratio_nonterminal
#print axioms PositiveQMetric.charge_ratio_terminal
#print axioms PositiveQMetric.relative_attachment_of_cancelled_charges
#print axioms PositiveQMetric.relative_attachment_point
