import LFPPSmallDisorder.Defs.Parisi
import LFPPSmallDisorder.Cycle.Resolvent
import LFPPSmallDisorder.Profile.Mixture

/-!
# U6 (part 1) — The Parisi functional dominates the Guerra bound pointwise

Packet P-LS-U6 of `planning/PACKETS-LS.md` (§2.1, amendment A-2).  Nodes: `RU:U8#Afull-matches-BAK5`
(replaced by the pointwise inequality) and `SD:eq2.8` (the finite-level form `parisiP2`).

For a `k`-level `ζ` put `λ₀ = K(δ₀) + d₁ − µ'`, so that `W₀ := µ' + λ₀ − d₁ = K(δ₀)`, and write
`W_l = µ' + λ₀ − d_{l+1}`, `κ_l = K(δ_l)`.  Then (exact identity, `parisiP2_sub_Afull2`)

  `2 P_r(ζ) − 2 A^full_r(ζ, λ₀) = Σ_{l=1}^k (1/m_l − 1/m_{l+1}) [Γ(κ_l) + δ_l (W_l − κ_l) − Γ(W_l)]`.

Each bracket is the Bregman divergence of the concave `Γ` at `κ_l` (`Γ'(κ_l) = R(κ_l) = δ_l`), hence
`≥ 0` once `W_l > 0`; and `W_l ≥ W₀ = K(δ₀) > 0` because `c = ξ̄'` is nondecreasing (`B̃` convex).

**Proof of the identity.**  With `Ψ_l = Λ(δ_l) + Γ(W_l) − δ_l W_l` and
`T_l = −Ψ_l / m_{l+1} − m_{l+1} θ(q_l) + q_l W_l − δ_l c_l`, the `l`-th summand of the difference is
`T_l − T_{l−1}` (`term_identity`; it uses only `W_l = W_{l−1} + m_l (c_l − c_{l−1})`,
`δ_{l−1} = δ_l + m_l (q_l − q_{l−1})` and `Λ(δ_l) = δ_l κ_l − Γ(κ_l)`), and the boundary terms cancel
against `T_k − T_0` (`T_0 = −δ₀ c₀` because `Ψ₀ = 0`, `θ(q₀) = 0`, `q₀ = 0`).  The identity holds
for every `B̃`; only the sign uses the mixture class.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set

namespace LFPPSmallDisorder

namespace U6

/-! ## Index bookkeeping -/

/-- Reindexing `Σ_{l=1}^k` as `Σ_{i<k}`. -/
theorem sum_Icc_one_eq (f : ℕ → ℝ) (k : ℕ) :
    ∑ l ∈ Finset.Icc 1 k, f l = ∑ i ∈ Finset.range k, f (i + 1) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ n + 1),
      Finset.sum_insert (by simp)]
    ring

/-- `d_{k+1} = 0`. -/
theorem dLev_succ_top (k : ℕ) (c mm : ℕ → ℝ) : dLev k c mm (k + 1) = 0 := by
  simp [dLev]

/-- `d_l = m_l (c_l − c_{l−1}) + d_{l+1}` for `l ≤ k`. -/
theorem dLev_eq_add (k : ℕ) (c mm : ℕ → ℝ) {l : ℕ} (hl : l ≤ k) :
    dLev k c mm l = mm l * (c l - c (l - 1)) + dLev k c mm (l + 1) := by
  unfold dLev
  rw [Finset.Icc_eq_cons_Ioc hl, Finset.sum_cons, ← Finset.Icc_add_one_left_eq_Ioc]

/-- `δ_k = r − q_k`. -/
theorem deltaLev_top (k : ℕ) (r : ℝ) (q mm : ℕ → ℝ) : deltaLev k r q mm k = r - q k := by
  simp [deltaLev]

/-- `δ_{l−1} = δ_l + m_l (q_l − q_{l−1})` for `1 ≤ l ≤ k`. -/
theorem deltaLev_pred (k : ℕ) (r : ℝ) (q mm : ℕ → ℝ) {l : ℕ} (hl1 : 1 ≤ l) (hl : l ≤ k) :
    deltaLev k r q mm (l - 1) = deltaLev k r q mm l + mm l * (q l - q (l - 1)) := by
  unfold deltaLev
  rw [Nat.sub_add_cancel hl1, Finset.Icc_eq_cons_Ioc hl, Finset.sum_cons, ← Finset.Icc_add_one_left_eq_Ioc]
  ring

/-! ## Consequences of `IsKLevel` -/

section KLevel

variable {k : ℕ} {r : ℝ} {q mm : ℕ → ℝ}

theorem klevel_q_mono (hk : IsKLevel k r q mm) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ k) : q i ≤ q j := by
  obtain ⟨-, hq, -⟩ := hk
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ n hin ih => exact (ih (by omega)).trans (hq n (by omega)).le

theorem klevel_mm_pos (hk : IsKLevel k r q mm) {l : ℕ} (hl : 1 ≤ l) : 0 < mm l :=
  hk.2.2.2.2.1 l hl

theorem klevel_mm_mono (hk : IsKLevel k r q mm) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ k + 1) :
    mm i ≤ mm j := by
  obtain ⟨-, -, -, -, -, hmm, -⟩ := hk
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ n hin ih => exact (ih (by omega)).trans (hmm n (by omega))

theorem klevel_mm_le_one (hk : IsKLevel k r q mm) {l : ℕ} (hl : l ≤ k + 1) : mm l ≤ 1 := by
  have h := klevel_mm_mono hk hl le_rfl
  rwa [hk.2.2.2.2.2.2] at h

theorem klevel_mm_nonneg (hk : IsKLevel k r q mm) (l : ℕ) : 0 ≤ mm l := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · exact hk.2.2.2.1.ge
  · exact (klevel_mm_pos hk hl).le

/-- `δ_l ≥ r − q_k` for every `l`. -/
theorem deltaLev_ge (hk : IsKLevel k r q mm) (l : ℕ) : r - q k ≤ deltaLev k r q mm l := by
  unfold deltaLev
  have : 0 ≤ ∑ j ∈ Finset.Icc (l + 1) k, mm j * (q j - q (j - 1)) := by
    apply Finset.sum_nonneg
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact mul_nonneg (klevel_mm_pos hk (by omega)).le
      (sub_nonneg.2 (klevel_q_mono hk (by omega : j - 1 ≤ j) hj.2))
  linarith

theorem deltaLev_pos (hk : IsKLevel k r q mm) (l : ℕ) : 0 < deltaLev k r q mm l := by
  have h1 := deltaLev_ge hk l
  have h2 := hk.2.2.1
  linarith

end KLevel

/-! ## `c = ξ̄'` is nondecreasing for a compact mixture -/

/-- `Q ↦ c(Q) = −2 B̃'(2r − 2Q)` is monotone (`B̃` convex). -/
theorem cLev_mono {Bt : ℝ → ℝ} (hBt : IsCompactMixture Bt) (r : ℝ) : Monotone (cLev Bt r) := by
  have hd : Monotone (deriv Bt) := by
    apply monotone_of_deriv_nonneg
    · simpa [iteratedDeriv_one] using hBt.differentiable_iteratedDeriv 1
    · exact hBt.deriv_deriv_nonneg
  intro a b hab
  unfold cLev
  have := hd (show 2 * r - 2 * b ≤ 2 * r - 2 * a by linarith)
  linarith

/-- `d_{l+1} ≤ d_1` (all increments `m_j (c_j − c_{j−1})`, `j ≥ 1`, are nonnegative). -/
theorem dLev_le_dLev_one {Bt : ℝ → ℝ} (hBt : IsCompactMixture Bt) {k : ℕ} {r : ℝ} {q mm : ℕ → ℝ}
    (hk : IsKLevel k r q mm) (l : ℕ) :
    dLev k (fun j => cLev Bt r (q j)) mm (l + 1) ≤ dLev k (fun j => cLev Bt r (q j)) mm 1 := by
  unfold dLev
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j
    simp only [Finset.mem_Icc]
    omega
  · intro j hj _
    rw [Finset.mem_Icc] at hj
    exact mul_nonneg (klevel_mm_pos hk hj.1).le
      (sub_nonneg.2 (cLev_mono hBt r (klevel_q_mono hk (by omega) hj.2)))

/-! ## The exact identity -/

/-- One summand of `2P − 2A^full − (Bregman sum)` telescopes. -/
theorem term_identity (m1 m2 Li L1 GWi GW1 Gk κ δi δ1 Wi W1 q0 q1 c0 c1 ξ0 ξ1 ξz : ℝ)
    (hm1 : m1 ≠ 0) (hm2 : m2 ≠ 0) (hW : W1 = Wi + m1 * (c1 - c0)) (hδ : δi = δ1 + m1 * (q1 - q0))
    (hL : L1 = δ1 * κ - Gk) :
    m1⁻¹ * (Li - L1) + m1 * (ξ1 - ξ0) - m1⁻¹ * (GW1 - GWi) - (m2 - m1) * (q1 * c1 - ξ1 + ξz)
        - (m1⁻¹ - m2⁻¹) * (Gk + δ1 * (W1 - κ) - GW1)
      = (-m2⁻¹ * (L1 + GW1 - δ1 * W1) - m2 * (q1 * c1 - ξ1 + ξz) + q1 * W1 - δ1 * c1)
        - (-m1⁻¹ * (Li + GWi - δi * Wi) - m1 * (q0 * c0 - ξ0 + ξz) + q0 * Wi - δi * c0) := by
  subst hW hδ hL
  field_simp
  ring

/-- **The exact identity** (§2.1 of the plan): for a `k`-level `ζ` and any multiplier with
`µ' + λ − d₁ = K(δ₀)`,
`2P_r(ζ) − 2A^full_r(ζ, λ) = Σ_{l=1}^k (1/m_l − 1/m_{l+1}) [Γ(κ_l) + δ_l (W_l − κ_l) − Γ(W_l)]`,
`W_l = µ' + λ − d_{l+1}`, `κ_l = K(δ_l)`.  No hypothesis on `B̃`. -/
theorem parisiP2_sub_Afull2 (M : ℕ) (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) (μ' : ℝ) (Bt : ℝ → ℝ) {r : ℝ}
    {k : ℕ} {q mm : ℕ → ℝ} (hk : IsKLevel k r q mm) (lam : ℝ)
    (hlam : μ' + lam - dLev k (fun l => cLev Bt r (q l)) mm 1 = Kres M t (deltaLev k r q mm 0)) :
    parisiP2 M t μ' Bt r k q mm - Afull2 M t μ' Bt r k q mm lam
      = ∑ l ∈ Finset.Icc 1 k, ((mm l)⁻¹ - (mm (l + 1))⁻¹) *
          (GamFn M t (Kres M t (deltaLev k r q mm l))
            + deltaLev k r q mm l * (μ' + lam - dLev k (fun l => cLev Bt r (q l)) mm (l + 1)
                - Kres M t (deltaLev k r q mm l))
            - GamFn M t (μ' + lam - dLev k (fun l => cLev Bt r (q l)) mm (l + 1))) := by
  have hq0 : q 0 = 0 := hk.1
  have hm1 : mm (k + 1) = 1 := hk.2.2.2.2.2.2
  have hδ0 : 0 < deltaLev k r q mm 0 := deltaLev_pos hk 0
  unfold parisiP2 Afull2
  simp only [sum_Icc_one_eq _ k, Nat.add_sub_cancel]
  rw [Finset.sum_range_succ']
  unfold thetaLev
  set d : ℕ → ℝ := dLev k (fun l => cLev Bt r (q l)) mm with hd
  set δ : ℕ → ℝ := deltaLev k r q mm with hδ
  set w : ℝ := μ' + lam with hw
  set T : ℕ → ℝ := fun j =>
      -(mm (j + 1))⁻¹ * (LamFn M t (δ j) + GamFn M t (w - d (j + 1)) - δ j * (w - d (j + 1)))
        - mm (j + 1) * (q j * cLev Bt r (q j) - xiBar Bt r (q j) + xiBar Bt r 0)
        + q j * (w - d (j + 1)) - δ j * cLev Bt r (q j) with hT
  have hterm : ∀ i ∈ Finset.range k,
      (mm (i + 1))⁻¹ * (LamFn M t (δ i) - LamFn M t (δ (i + 1)))
        + mm (i + 1) * (xiBar Bt r (q (i + 1)) - xiBar Bt r (q i))
        - (mm (i + 1))⁻¹ * (GamFn M t (w - d (i + 1 + 1)) - GamFn M t (w - d (i + 1)))
        - (mm (i + 1 + 1) - mm (i + 1)) *
            (q (i + 1) * cLev Bt r (q (i + 1)) - xiBar Bt r (q (i + 1)) + xiBar Bt r 0)
        - ((mm (i + 1))⁻¹ - (mm (i + 1 + 1))⁻¹) * (GamFn M t (Kres M t (δ (i + 1)))
            + δ (i + 1) * (w - d (i + 1 + 1) - Kres M t (δ (i + 1))) - GamFn M t (w - d (i + 1 + 1)))
      = T (i + 1) - T i := by
    intro i hi
    have hik : i + 1 ≤ k := Finset.mem_range.1 hi
    have hdr : d (i + 1) = mm (i + 1) * (cLev Bt r (q (i + 1)) - cLev Bt r (q i)) + d (i + 1 + 1) :=
      dLev_eq_add k _ mm hik
    have hδr : δ i = δ (i + 1) + mm (i + 1) * (q (i + 1) - q i) := deltaLev_pred k r q mm (by omega) hik
    simp only [hT]
    exact term_identity _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (klevel_mm_pos hk (by omega)).ne'
      (klevel_mm_pos hk (by omega)).ne' (by rw [hdr]; ring) hδr rfl
  have hsum := (Finset.sum_congr rfl hterm).trans (Finset.sum_range_sub T k)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  have e1 : d (k + 1) = 0 := dLev_succ_top k _ mm
  have e2 : δ k = r - q k := deltaLev_top k r q mm
  have e3 : Rres M t (w - d 1) = δ 0 := by rw [hlam]; exact Rres_Kres M hM ht hδ0
  have hTk : T k = -(LamFn M t (δ k) + GamFn M t w - δ k * w)
      - (q k * cLev Bt r (q k) - xiBar Bt r (q k) + xiBar Bt r 0) + q k * w - δ k * cLev Bt r (q k) := by
    simp only [hT, hm1, e1, sub_zero, inv_one]
    ring
  have hT0 : T 0 = -δ 0 * cLev Bt r (q 0) := by
    simp only [hT, zero_add, hlam, hq0]
    unfold LamFn
    ring
  have ex1 : xiBar Bt r r = Bt 0 := by simp [xiBar]
  have ex2 : xiBar Bt r 0 = Bt (2 * r) := by simp [xiBar]
  rw [hTk, hT0] at hsum
  rw [e3, ex1, hq0]
  rw [hq0] at hsum
  rw [e2] at hsum ⊢
  simp only [ex2] at hsum ⊢
  linear_combination hsum

/-- Every Bregman bracket in `parisiP2_sub_Afull2` at `λ₀ = K(δ₀) + d₁ − µ'` is nonnegative, and so
is its weight. -/
theorem bregman_sum_nonneg (M : ℕ) (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) (μ' : ℝ) {Bt : ℝ → ℝ}
    (hBt : IsCompactMixture Bt) {r : ℝ} {k : ℕ} {q mm : ℕ → ℝ} (hk : IsKLevel k r q mm) (lam : ℝ)
    (hlam : μ' + lam - dLev k (fun l => cLev Bt r (q l)) mm 1 = Kres M t (deltaLev k r q mm 0)) :
    0 ≤ ∑ l ∈ Finset.Icc 1 k, ((mm l)⁻¹ - (mm (l + 1))⁻¹) *
          (GamFn M t (Kres M t (deltaLev k r q mm l))
            + deltaLev k r q mm l * (μ' + lam - dLev k (fun l => cLev Bt r (q l)) mm (l + 1)
                - Kres M t (deltaLev k r q mm l))
            - GamFn M t (μ' + lam - dLev k (fun l => cLev Bt r (q l)) mm (l + 1))) := by
  apply Finset.sum_nonneg
  intro l hl
  rw [Finset.mem_Icc] at hl
  have hml := klevel_mm_pos hk hl.1
  have hcoef : 0 ≤ (mm l)⁻¹ - (mm (l + 1))⁻¹ :=
    sub_nonneg.2 (inv_anti₀ hml (hk.2.2.2.2.2.1 l hl.2))
  have hδl := deltaLev_pos hk l
  have hκ := Kres_pos M hM ht hδl
  have hW : 0 < μ' + lam - dLev k (fun l => cLev Bt r (q l)) mm (l + 1) := by
    have h1 := dLev_le_dLev_one hBt hk l
    have h2 := Kres_pos M hM ht (deltaLev_pos hk 0)
    linarith
  have htan := GamFn_le_tangent M ht hκ hW
  rw [Rres_Kres M hM ht hδl] at htan
  exact mul_nonneg hcoef (by linarith)

end U6

-- `hμ` (and `hr`) are part of the plan's statement; the proof does not need them.
set_option linter.unusedVariables false in
/-- **U6** (`RU:U8#Afull-matches-BAK5`, amendment A-2): at the explicit multiplier
`λ₀ = K(δ₀) + d₁ − µ'` the Guerra bound `2A^full_r(ζ, λ₀)` is at most the Parisi functional
`2P_r(ζ)`, for every `k`-level `ζ`. -/
theorem P_U6_parisi_ge_Afull (M : ℕ) (hM : 3 ≤ M) (Bt : ℝ → ℝ) (hBt : IsCompactMixture Bt) {t μ' r : ℝ}
    (ht : 0 < t) (hμ : 0 < μ') (hr : 0 < r) (k : ℕ) (q mm : ℕ → ℝ) (hk : IsKLevel k r q mm) :
    Afull2 M t μ' Bt r k q mm
        (Kres M t (deltaLev k r q mm 0) + dLev k (fun l => cLev Bt r (q l)) mm 1 - μ')
      ≤ parisiP2 M t μ' Bt r k q mm := by
  have hM0 : 0 < M := by omega
  have hlam : μ' + (Kres M t (deltaLev k r q mm 0) + dLev k (fun l => cLev Bt r (q l)) mm 1 - μ')
      - dLev k (fun l => cLev Bt r (q l)) mm 1 = Kres M t (deltaLev k r q mm 0) := by ring
  have key := U6.parisiP2_sub_Afull2 M hM0 ht.le μ' Bt hk _ hlam
  have hnn := U6.bregman_sum_nonneg M hM0 ht.le μ' hBt hk _ hlam
  linarith

end LFPPSmallDisorder
