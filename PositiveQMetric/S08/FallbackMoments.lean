import PositiveQMetric.S08.Inputs
import PositiveQMetric.S08.FallbackArithmetic
import PositiveQMetric.S08.MomentSelection
import ConformalDimension.Field.DecoupleModulus

/-!
# SV-08.10: moments of the fallback budget and terminal-failure absorption

Proposition 8.2, proof, paper text lines 1730–1735 (PDF p. 32): "Since `B_N^{-1} ≤ C e^{CN}` and
`E e^{q sup_Ω |X_N|} ≤ e^{C_q(N+1)}`, the normalized `2q` moment of (8.4) is at most
`e^{C_q(N+L+1)}`. If `N < L` this is the desired bound. If `N ≥ L`, Cauchy–Schwarz and (8.3)
absorb the additional factor depending on `N`."

The normalized fallback budget is `F_{N,L} = C_f B_N^{-1} 2^{(d-1)J} e^{ξ S_N}` with
`J = N + ⌈bL + ξ(S_N-I_N)/log 2⌉ + J₀` (`armFallbackDepth`), `S_N, I_N` the maximum and minimum
of the terminal field on the compact buffer. The two inputs are exactly
* Lemma 2.5(1) for the terminal field (`S08AbsoluteSupMomentInput`, producer SV-02.6), and
* (7.3) at `k = N` (`S08EnvelopeRatiosInput`, producer SV-07.5), which gives
  `B_N^{-1} ≤ (K/B_0) 2^{(χ+δ)N}` with `B_0 > 0` — no §10 normalizer comparison is used.
Every positive real `q` is allowed; there is no independence of the extrema and the failure event.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

/-- The normalized fallback budget `F_{N,L}` of SV-08.10. -/
def s08FallbackBudget (Cf : ℝ) (B : ℕ → ℝ) (d N L J₀ : ℕ) (b ξ S I : ℝ) : ℝ :=
  Cf * (B N)⁻¹ * (2 : ℝ) ^ ((d - 1) * armFallbackDepth N L J₀ b ξ S I) * Real.exp (ξ * S)

/-- (7.3) at `k = N` gives an exponential lower bound on the combined envelope. -/
theorem envelope_inv_le_exp {B C : ℕ → ℝ} {χ η : ℝ} (hratio : S08EnvelopeRatiosInput B C χ η)
    (hB : ∀ n, 0 < B n) :
    ∃ K κ : ℝ, 0 < K ∧ 0 ≤ κ ∧ ∀ N : ℕ, (B N)⁻¹ ≤ K * Real.exp (κ * N) := by
  obtain ⟨K, hK, h⟩ := hratio 1 one_pos
  refine ⟨K / B 0, |χ + 1| * Real.log 2, div_pos hK (hB 0), by positivity, fun N => ?_⟩
  have h3 := (h N N le_rfl).2.2
  rw [Nat.sub_self] at h3
  have hpow : pow2 ((χ + 1) * N) ≤ Real.exp (|χ + 1| * Real.log 2 * N) := by
    rw [pow2, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hl : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    have := mul_le_mul_of_nonneg_right (le_abs_self (χ + 1)) (mul_nonneg hl hN)
    nlinarith
  have hBN := hB N
  have hB0 := hB 0
  rw [div_le_iff₀ hBN] at h3
  rw [inv_eq_one_div, div_le_iff₀ hBN]
  calc 1 = B 0 / B 0 := (div_self hB0.ne').symm
    _ ≤ K * pow2 ((χ + 1) * N) * B N / B 0 := by gcongr
    _ ≤ K * Real.exp (|χ + 1| * Real.log 2 * N) * B N / B 0 := by gcongr
    _ = K / B 0 * Real.exp (|χ + 1| * Real.log 2 * N) * B N := by ring

/-- Pointwise bound: `F_{N,L} ≤ exp(A(N+L+1) + ξ(2d-1) T)` whenever `S ≤ T`, `-I ≤ T`, `I ≤ S`. -/
theorem s08FallbackBudget_le {d : ℕ} (hd : 1 ≤ d) {Cf b ξ : ℝ} (hCf : 0 ≤ Cf) (hb : 0 ≤ b)
    (hξ : 0 ≤ ξ) {B : ℕ → ℝ} (hB : ∀ n, 0 < B n) {K κ : ℝ} (hK : 0 < K) (hκ : 0 ≤ κ)
    (hBinv : ∀ N : ℕ, (B N)⁻¹ ≤ K * Real.exp (κ * N)) (J₀ : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (N L : ℕ) (S I T : ℝ), I ≤ S → S ≤ T → -I ≤ T →
      s08FallbackBudget Cf B d N L J₀ b ξ S I ≤
        Real.exp (A * ((N : ℝ) + L + 1) + ξ * (2 * (d : ℝ) - 1) * T) := by
  set k : ℝ := ((d - 1 : ℕ) : ℝ) * Real.log 2 with hk
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk0 : 0 ≤ k := by positivity
  let A : ℝ := Real.log (Cf * K + 1) + κ + k * (1 + b + J₀ + 1)
  have hA0 : 0 ≤ Real.log (Cf * K + 1) := Real.log_nonneg (by nlinarith)
  refine ⟨A, by positivity, fun N L S I T hIS hST hIT => ?_⟩
  set J := armFallbackDepth N L J₀ b ξ S I
  have hJ := armFallbackDepth_upper N L J₀ hb hξ hIS
  have hdcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd]; simp
  -- `2^{(d-1)J} = exp(k J)`
  have h2 : (2 : ℝ) ^ ((d - 1) * J) = Real.exp (k * J) := by
    rw [hk, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    push_cast
    ring
  have hkJ : k * J ≤ k * ((N : ℝ) + b * L + J₀ + 1) + ((d : ℝ) - 1) * ξ * (S - I) := by
    have := mul_le_mul_of_nonneg_left hJ hk0
    have heq : k * (ξ * (S - I) / Real.log 2) = ((d : ℝ) - 1) * ξ * (S - I) := by
      rw [hk, hdcast]; field_simp
    nlinarith
  have hfac := fallback_extrema_factor_le hd hξ hST hIT
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  unfold s08FallbackBudget
  rw [h2]
  calc Cf * (B N)⁻¹ * Real.exp (k * J) * Real.exp (ξ * S)
      ≤ Cf * (K * Real.exp (κ * N)) * Real.exp (k * J) * Real.exp (ξ * S) := by
        gcongr
        exact hBinv N
    _ = (Cf * K) * Real.exp (κ * N + k * J + ξ * S) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ (Cf * K + 1) * Real.exp (κ * N + k * J + ξ * S) := by
        gcongr; linarith
    _ = Real.exp (Real.log (Cf * K + 1) + (κ * N + k * J + ξ * S)) := by
        rw [Real.exp_add (Real.log _), Real.exp_log (by nlinarith)]
    _ ≤ Real.exp (A * ((N : ℝ) + L + 1) + ξ * (2 * (d : ℝ) - 1) * T) := by
        apply Real.exp_le_exp.mpr
        have e1 : ξ * ((d : ℝ) * S - ((d : ℝ) - 1) * I) =
            ((d : ℝ) - 1) * ξ * (S - I) + ξ * S := by ring
        have hNL1 : (1 : ℝ) ≤ (N : ℝ) + L + 1 := by linarith
        have hb' : b * L ≤ b * ((N : ℝ) + L + 1) := by
          apply mul_le_mul_of_nonneg_left _ hb; linarith
        have hJ0 : ((J₀ : ℝ) + 1) ≤ ((J₀ : ℝ) + 1) * ((N : ℝ) + L + 1) := by
          nlinarith
        have hlogle : Real.log (Cf * K + 1) ≤ Real.log (Cf * K + 1) * ((N : ℝ) + L + 1) := by
          nlinarith
        have hκN : κ * N ≤ κ * ((N : ℝ) + L + 1) := by
          apply mul_le_mul_of_nonneg_left _ hκ; linarith
        have hk1 : k * ((N : ℝ) + b * L + J₀ + 1) ≤
            k * (1 + b + J₀ + 1) * ((N : ℝ) + L + 1) := by
          apply le_trans _ (le_of_eq (mul_assoc k _ _).symm)
          apply mul_le_mul_of_nonneg_left _ hk0
          nlinarith
        dsimp only [A]
        nlinarith

/-- The pointwise envelope: on every outcome, `F_{N,L} ≤ exp(A₀(N+L+1) + ξ(2d-1) sup_{[-R,R]^d}|X_N|)`
for the actual extrema of `X_N` on a compact nonempty buffer `Ω ⊆ [-R,R]^d`. -/
theorem fallback_budget_le_envelope {d : ℕ} (hd : 1 ≤ d) {Cf b ξ : ℝ} (hCf : 0 ≤ Cf)
    (hb : 0 ≤ b) (hξ : 0 ≤ ξ) {B : ℕ → ℝ} (hB : ∀ n, 0 < B n) {K κ : ℝ} (hK : 0 < K)
    (hκ : 0 ≤ κ) (hBinv : ∀ N : ℕ, (B N)⁻¹ ≤ K * Real.exp (κ * N)) (J₀ : ℕ)
    {buffer : Set (Space d)} (hbuf : IsCompact buffer) (hne : buffer.Nonempty) {R : ℝ}
    (hfit : buffer ⊆ HigherDimLFPP.Osc.box (0 : Space d) R) :
    ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ (N L : ℕ) (f : C(Space d, ℝ)),
      0 ≤ s08FallbackBudget Cf B d N L J₀ b ξ (sSup (f '' buffer)) (sInf (f '' buffer)) ∧
      s08FallbackBudget Cf B d N L J₀ b ξ (sSup (f '' buffer)) (sInf (f '' buffer)) ≤
        Real.exp (A₀ * ((N : ℝ) + L + 1) + ξ * (2 * (d : ℝ) - 1) *
          ConformalDimension.Field.supAbs (HigherDimLFPP.Osc.box (0 : Space d) R) f) := by
  obtain ⟨A₀, hA₀, hpt⟩ := s08FallbackBudget_le hd hCf hb hξ hB hK hκ hBinv J₀
  refine ⟨A₀, hA₀, fun N L f => ⟨?_, ?_⟩⟩
  · unfold s08FallbackBudget
    have := hB N
    positivity
  · have himg : IsCompact (f '' buffer) := hbuf.image f.continuous
    obtain ⟨x₀, hx₀⟩ := hne
    have hIS : sInf (f '' buffer) ≤ sSup (f '' buffer) :=
      (csInf_le himg.bddBelow ⟨x₀, hx₀, rfl⟩).trans (le_csSup himg.bddAbove ⟨x₀, hx₀, rfl⟩)
    have hboxc := HigherDimLFPP.Osc.isCompact_box (0 : Space d) R
    have habs : ∀ x ∈ buffer, |f x| ≤
        ConformalDimension.Field.supAbs (HigherDimLFPP.Osc.box (0 : Space d) R) f :=
      fun x hx => ConformalDimension.Field.abs_le_supAbs hboxc f (hfit hx)
    have hST : sSup (f '' buffer) ≤
        ConformalDimension.Field.supAbs (HigherDimLFPP.Osc.box (0 : Space d) R) f := by
      apply csSup_le (Set.Nonempty.image f ⟨x₀, hx₀⟩)
      rintro _ ⟨x, hx, rfl⟩
      exact (le_abs_self _).trans (habs x hx)
    have hIT : -sInf (f '' buffer) ≤
        ConformalDimension.Field.supAbs (HigherDimLFPP.Osc.box (0 : Space d) R) f := by
      obtain ⟨y, hy, hyeq⟩ := himg.sInf_mem (Set.Nonempty.image f ⟨x₀, hx₀⟩)
      rw [← hyeq]
      exact (neg_le_abs _).trans (habs y hy)
    exact hpt N L _ _ _ hIS hST hIT

/-- The `p`-th moment of the envelope `exp(A₀(N+L+1) + ξ(2d-1) sup|X_N|)` grows at most like
`e^{A(N+L+1)}`, by Lemma 2.5(1). -/
theorem fallback_envelope_moment {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → C(Space d, ℝ)) (hsup : S08AbsoluteSupMomentInput μ X)
    {ξ : ℝ} (hξ : 0 < ξ) {R : ℝ} (hR : 0 < R) {A₀ : ℝ} (hA₀ : 0 ≤ A₀) (p : ℝ) (hp : 0 < p) :
    ∃ A : ℝ, 0 < A ∧ ∀ N L : ℕ,
      (∫⁻ ω, ENNReal.ofReal (Real.exp (A₀ * ((N : ℝ) + L + 1) + ξ * (2 * (d : ℝ) - 1) *
          ConformalDimension.Field.supAbs (HigherDimLFPP.Osc.box (0 : Space d) R) (X N ω))) ^ p
          ∂μ) ≤ ENNReal.ofReal (Real.exp (A * ((N : ℝ) + L + 1))) := by
  have hd1 : (0 : ℝ) < 2 * (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨C, hC, hmom⟩ := hsup (p * (ξ * (2 * (d : ℝ) - 1))) R (by positivity) hR
  refine ⟨p * A₀ + C + 1, by positivity, fun N L => ?_⟩
  let T : Ω → ℝ := fun ω => ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) R, |X N ω z|
  have hpoint : ∀ ω, ENNReal.ofReal (Real.exp (A₀ * ((N : ℝ) + L + 1) +
      ξ * (2 * (d : ℝ) - 1) *
        ConformalDimension.Field.supAbs (HigherDimLFPP.Osc.box (0 : Space d) R) (X N ω))) ^ p =
      ENNReal.ofReal (Real.exp (p * A₀ * ((N : ℝ) + L + 1))) *
        ENNReal.ofReal (Real.exp (p * (ξ * (2 * (d : ℝ) - 1)) * T ω)) := by
    intro ω
    rw [ofReal_exp_rpow, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    simp only [T, ConformalDimension.Field.supAbs]
    ring
  simp_rw [hpoint]
  calc _ = ENNReal.ofReal (Real.exp (p * A₀ * ((N : ℝ) + L + 1))) *
        ∫⁻ ω, ENNReal.ofReal (Real.exp (p * (ξ * (2 * (d : ℝ) - 1)) * T ω)) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (p * A₀ * ((N : ℝ) + L + 1))) *
        ENNReal.ofReal (Real.exp (C * ((N : ℝ) + 1))) := mul_le_mul' le_rfl (hmom N)
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
        have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        nlinarith

/-- **SV-08.10, first bound.** For every `q > 0` there is `A_q` with
`E[F_{N,L}^{2q}] ≤ e^{A_q(N+L+1)}` uniformly in `N, L`, for the extrema `S_N = max_Ω X_N`,
`I_N = min_Ω X_N` on a compact nonempty buffer `Ω ⊆ [-R,R]^d`. -/
theorem fallback_budget_moment {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → C(Space d, ℝ)) (hsup : S08AbsoluteSupMomentInput μ X)
    {B Cn : ℕ → ℝ} {χ η : ℝ} (hratio : S08EnvelopeRatiosInput B Cn χ η) (hB : ∀ n, 0 < B n)
    {Cf b ξ : ℝ} (hCf : 0 ≤ Cf) (hb : 0 ≤ b) (hξ : 0 < ξ) (J₀ : ℕ)
    {buffer : Set (Space d)} (hbuf : IsCompact buffer) (hne : buffer.Nonempty) {R : ℝ}
    (hR : 0 < R) (hfit : buffer ⊆ HigherDimLFPP.Osc.box (0 : Space d) R)
    (q : ℝ) (hq : 0 < q) :
    ∃ A : ℝ, 0 < A ∧ ∀ N L : ℕ,
      (∫⁻ ω, ENNReal.ofReal (s08FallbackBudget Cf B d N L J₀ b ξ
          (sSup (X N ω '' buffer)) (sInf (X N ω '' buffer))) ^ (2 * q) ∂μ) ≤
        ENNReal.ofReal (Real.exp (A * ((N : ℝ) + L + 1))) := by
  obtain ⟨K, κ, hK, hκ, hBinv⟩ := envelope_inv_le_exp hratio hB
  obtain ⟨A₀, hA₀, hpt⟩ := fallback_budget_le_envelope hd hCf hb hξ.le hB hK hκ hBinv J₀
    hbuf hne hfit
  obtain ⟨A, hA, hmom⟩ := fallback_envelope_moment hd μ X hsup hξ hR hA₀ (2 * q) (by positivity)
  refine ⟨A, hA, fun N L => le_trans (lintegral_mono fun ω => ?_) (hmom N L)⟩
  obtain ⟨h0, hle⟩ := hpt N L (X N ω)
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hle) (by positivity)

/-- **SV-08.10, `N < L`.** The fallback moment is at most `e^{3 A_q L}`. -/
theorem fallback_budget_moment_of_lt {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → C(Space d, ℝ)) (hsup : S08AbsoluteSupMomentInput μ X)
    {B Cn : ℕ → ℝ} {χ η : ℝ} (hratio : S08EnvelopeRatiosInput B Cn χ η) (hB : ∀ n, 0 < B n)
    {Cf b ξ : ℝ} (hCf : 0 ≤ Cf) (hb : 0 ≤ b) (hξ : 0 < ξ) (J₀ : ℕ)
    {buffer : Set (Space d)} (hbuf : IsCompact buffer) (hne : buffer.Nonempty) {R : ℝ}
    (hR : 0 < R) (hfit : buffer ⊆ HigherDimLFPP.Osc.box (0 : Space d) R)
    (q : ℝ) (hq : 0 < q) :
    ∃ A : ℝ, 0 < A ∧ ∀ N L : ℕ, N < L →
      (∫⁻ ω, ENNReal.ofReal (s08FallbackBudget Cf B d N L J₀ b ξ
          (sSup (X N ω '' buffer)) (sInf (X N ω '' buffer))) ^ (2 * q) ∂μ) ≤
        ENNReal.ofReal (Real.exp (A * L)) := by
  obtain ⟨A, hA, h⟩ := fallback_budget_moment hd μ X hsup hratio hB hCf hb hξ J₀ hbuf hne hR
    hfit q hq
  refine ⟨3 * A, by positivity, fun N L hNL => (h N L).trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have : (N : ℝ) + 1 ≤ L := by exact_mod_cast hNL
  nlinarith

/-- **SV-08.10, terminal failure.** If an event `E` (the terminal failure `{M = N+1}`) has
probability at most `exp(D - c N²/log(N+2))` (the case `m = N` of (8.3)), then
`E[F_{N,L}^q 1_E] ≤ e^{C_q L}` uniformly in `N` and `L ≥ 1`. The Cauchy–Schwarz step is applied to
the measurable envelope of `F_{N,L}`; no independence of the extrema and the event is used. -/
theorem fallback_terminalFailure_moment {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → C(Space d, ℝ)) (hsup : S08AbsoluteSupMomentInput μ X)
    (hXm : ∀ n, Measurable (X n))
    {B Cn : ℕ → ℝ} {χ η : ℝ} (hratio : S08EnvelopeRatiosInput B Cn χ η) (hB : ∀ n, 0 < B n)
    {Cf b ξ : ℝ} (hCf : 0 ≤ Cf) (hb : 0 ≤ b) (hξ : 0 < ξ) (J₀ : ℕ)
    {buffer : Set (Space d)} (hbuf : IsCompact buffer) (hne : buffer.Nonempty) {R : ℝ}
    (hR : 0 < R) (hfit : buffer ⊆ HigherDimLFPP.Osc.box (0 : Space d) R)
    (q : ℝ) (hq : 0 < q) {D c : ℝ} (hc : 0 < c) :
    ∃ Cq : ℝ, 0 < Cq ∧ ∀ (N L : ℕ), 1 ≤ L → ∀ E : Set Ω, MeasurableSet E →
      μ E ≤ ENNReal.ofReal (Real.exp (D - c * armDepthRate N)) →
      (∫⁻ ω, E.indicator (fun ω => ENNReal.ofReal (s08FallbackBudget Cf B d N L J₀ b ξ
          (sSup (X N ω '' buffer)) (sInf (X N ω '' buffer))) ^ q) ω ∂μ) ≤
        ENNReal.ofReal (Real.exp (Cq * L)) := by
  obtain ⟨K, κ, hK, hκ, hBinv⟩ := envelope_inv_le_exp hratio hB
  obtain ⟨A₀, hA₀, hpt⟩ := fallback_budget_le_envelope hd hCf hb hξ.le hB hK hκ hBinv J₀
    hbuf hne hfit
  obtain ⟨A, hA, hmom⟩ := fallback_envelope_moment hd μ X hsup hξ hR hA₀ (2 * q) (by positivity)
  obtain ⟨Cq, hCq, habs⟩ := fallback_on_terminalFailure_moment μ (q := q) (D := D) hA.le hc
  refine ⟨Cq, hCq, fun N L hL E hE htail => ?_⟩
  let G : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (A₀ * ((N : ℝ) + L + 1) +
    ξ * (2 * (d : ℝ) - 1) *
      ConformalDimension.Field.supAbs (HigherDimLFPP.Osc.box (0 : Space d) R) (X N ω)))
  have hG : AEMeasurable G μ := by
    apply Measurable.aemeasurable
    apply ENNReal.measurable_ofReal.comp
    apply Measurable.exp
    apply measurable_const.add
    apply Measurable.const_mul
    exact (ConformalDimension.Field.measurable_supAbs
      (HigherDimLFPP.Osc.isCompact_box (0 : Space d) R)).comp (hXm N)
  refine le_trans (lintegral_mono fun ω => ?_) (habs N L hL G E hG hE (hmom N L) htail)
  by_cases hω : ω ∈ E
  · simp only [indicator_of_mem hω]
    obtain ⟨h0, hle⟩ := hpt N L (X N ω)
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hle) hq.le
  · simp only [indicator_of_notMem hω, le_refl]

end PositiveQMetric

#print axioms PositiveQMetric.fallback_budget_moment
#print axioms PositiveQMetric.fallback_budget_moment_of_lt
#print axioms PositiveQMetric.fallback_terminalFailure_moment
