import LFPPSmallDisorder.Hess.AscentPath
import LFPPSmallDisorder.Hess.HessLawRestricted
import LFPPSmallDisorder.Hess.SiteBalance

/-!
# H7a — The pathwise Hessian ascent (`HESS:def-Gm`, `HESS:lemA1`, `HESS:lemA3`, `HESS:propA4`)

Packet P-LS-H7a of `planning/PACKETS-LS.md` (ruling LS18; LS-HESS §6, blueprint `blueprint/LS-HESS.md` L482–L569).

**Intermediate headline** (`H7aPathwiseAscentStmt`, fixed first; H7b takes it as its hypothesis). For the polynomial
energy `F = polyEnergy m M K c a h J`, every number of steps `N_s ≥ 1`, band width `δ > 0` and balance `β > 0` there are
events `G_m` (measurable, inside the good tensor event `Γ`, with `P(G_mᶜ) → 0`) such that on `G_m` some
`u* ∈ sphereProd m M q` has, with `Δ = q/N_s`, `p_k = kΔ`, `t = a/h`, `Λ_Q = Λ₂ + 4t`,

  `F(u*) ≥ F(0) + (mM/2) Σ_{k<N_s} Δ (𝖾_{p_k} − 2δ − 2βΛ_Q) − (MΛ₃/6) N_s Δ^{3/2} m`,
  `𝖾_p = edgeFn M t (ξ_K''(p))`.

It is proved here unconditionally, `P_H7a_pathwise_ascent`, as the early-start form `H7a.P_H7a_pathwise_ascent_of`
with the landed headlines plugged in. The early-start form takes as hypotheses H6b's headline
`P_H6_balanced_vector_whp` and H4b's headline `P_H4b_restrictedHess_law` (statements verbatim from
`planning/drafts/P-LS-H7/RepairStatements.lean`, as the `Prop`s `H7a.H6bBalancedVectorStmt` and
`H7a.H4bRestrictedHessLawStmt`, in `LFPPSmallDisorder.Hess.AscentEvent`).

**The events** (`HESS:def-Gm`, `#params`, `#nets`, `#sl-at-nets`). Parameters: `β₁ = min(β, ½)`, a relative net
mesh `η ≤ ½` with `η(6Λ_Q + Λ₃√q + 1) ≤ δ`, levels `p_k = kΔ`, `σ_k = √(ξ_K''(p_k))` (`≥ √(2c₂) > 0`), and per site a
net `N_k` of `{|x|² = p_k m}` (relative mesh `η`, `≤ (1 + 2/η)^m` points). Then
`G_m = Γ ∩ ⋂_{k < N_s} ⋂_{û ∈ N_k^M} {restrHessMat û J ∈ goodMat û t (𝖾(σ_k²) − δ) β₁}`;
`P(G_mᶜ) ≤ 2MKe^{−m} + Σ_k (1 + 2/η)^{mM} e^{−c₂(k) m²} ≤ (2MK + N_s) e^{−m}` eventually (H3b's
`goodTensorEvent_compl_le`, `prob_not_goodMat_le` = H4b + H6b at `V = W_û`, `pow_mul_exp_le`).

**Pathwise**: `ascent_of_nets` (Proposition A4 by induction with `ascent_step`); each step's error
`2(β₁ + η² + 2η)Λ_Q + Λ₃η√q ≤ δ + 2β₁Λ_Q ≤ δ + 2βΛ_Q`.

Files: `Hess/AscentStep.lean` (Lemmas A1, A3: deterministic), `Hess/AscentEvent.lean` (the inputs, the event at a
point), `Hess/AscentPath.lean` (nets, Proposition A4), this file (the events `G_m`, the probability bound, the
headline).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open HigherDimLFPP (Rd)

namespace LFPPSmallDisorder

/-- **H7a intermediate headline** (`HESS:propA4` with `HESS:def-Gm`): the pathwise Hessian ascent on the good events
`G_m`, with `P(G_mᶜ) → 0`. `Δ = q/N_s`, `p_k = kΔ`, `ξ_K''(p) = Σ_{i ≤ K} c_i i(i−1) p^{i−2}`, `t = a/h`,
`Λ_Q = Λ₂ + 4t`, `Λ_r = polyLam c K r q`, `Δ^{3/2} = Δ √Δ`. -/
def H7aPathwiseAscentStmt : Prop :=
  ∀ (M : ℕ), 3 ≤ M → ∀ {a h q : ℝ}, 0 < a → 0 < h → 0 < q →
    ∀ (c : ℕ → ℝ), (∀ k, 0 ≤ c k) → ∀ (K : ℕ), 0 < c 2 → 2 ≤ K →
    ∀ (Ns : ℕ), 1 ≤ Ns → ∀ {δ β : ℝ}, 0 < δ → 0 < β →
    ∃ G : (m : ℕ) → Set (EuclideanSpace ℝ (Fin M × polyIdx m K)),
      (∀ m, MeasurableSet (G m)) ∧ (∀ m, G m ⊆ goodTensorEvent m M K) ∧
      Tendsto (fun m => (stdGaussian (EuclideanSpace ℝ (Fin M × polyIdx m K))).real (G m)ᶜ) atTop (𝓝 0) ∧
      ∀ m, ∀ J ∈ G m, ∃ u ∈ sphereProd m M q,
        polyEnergy m M K c a h J 0
            + (m * M / 2 : ℝ) * ∑ k ∈ Finset.range Ns, q / Ns *
                (edgeFn M (a / h)
                    (∑ i ∈ Finset.range (K + 1), c i * i * (i - 1) * (k * (q / Ns)) ^ (i - 2))
                  - 2 * δ - 2 * β * (polyLam c K 2 q + 4 * (a / h)))
            - M * polyLam c K 3 q / 6 * Ns * (q / Ns * Real.sqrt (q / Ns)) * m
          ≤ polyEnergy m M K c a h J u

namespace H7a

/-- **H7a** (early-start form; `HESS:def-Gm`, `HESS:propA4`): the pathwise ascent statement, from H6b's
`P_H6_balanced_vector_whp` and H4b's `P_H4b_restrictedHess_law`. -/
theorem P_H7a_pathwise_ascent_of (hH6b : H6bBalancedVectorStmt) (hH4b : H4bRestrictedHessLawStmt) :
    H7aPathwiseAscentStmt := by
  intro M hM a h q ha hh hq c hc K hc2 hK Ns hNs δ β hδ hβ
  have hM1 : 1 ≤ M := by omega
  have hNs0 : (0 : ℝ) < Ns := by exact_mod_cast hNs
  have ht : 0 < a / h := div_pos ha hh
  -- **`HESS:def-Gm#params`**
  obtain ⟨β₁, hβ₁0, hβ₁1, hβ₁β⟩ : ∃ β₁ : ℝ, 0 < β₁ ∧ β₁ ≤ 1 / 2 ∧ β₁ ≤ β :=
    ⟨min β (1 / 2), lt_min hβ (by norm_num), min_le_right _ _, min_le_left _ _⟩
  have hΛ0 : 0 ≤ polyLam c K 2 q + 4 * (a / h) := by have := polyLam_nonneg c K 2 q; positivity
  have hΛ₃0 : 0 ≤ polyLam c K 3 q := polyLam_nonneg c K 3 q
  obtain ⟨η, hη0, hη1, hηδ⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧
      η * (6 * (polyLam c K 2 q + 4 * (a / h)) + polyLam c K 3 q * Real.sqrt q + 1) ≤ δ := by
    have hD : 0 < 6 * (polyLam c K 2 q + 4 * (a / h)) + polyLam c K 3 q * Real.sqrt q + 1 := by positivity
    refine ⟨min (1 / 2) (δ / (6 * (polyLam c K 2 q + 4 * (a / h)) + polyLam c K 3 q * Real.sqrt q + 1)),
      lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
    calc _ ≤ δ / (6 * (polyLam c K 2 q + 4 * (a / h)) + polyLam c K 3 q * Real.sqrt q + 1)
          * (6 * (polyLam c K 2 q + 4 * (a / h)) + polyLam c K 3 q * Real.sqrt q + 1) := by
          gcongr; exact min_le_right _ _
      _ = δ := div_mul_cancel₀ δ hD.ne'
  have herr : 2 * (β₁ + η ^ 2 + 2 * η) * (polyLam c K 2 q + 4 * (a / h)) + polyLam c K 3 q * η * Real.sqrt q
      ≤ δ + 2 * β * (polyLam c K 2 q + 4 * (a / h)) := by
    have h1 : η ^ 2 ≤ η / 2 := by nlinarith
    have h2 : 2 * β₁ * (polyLam c K 2 q + 4 * (a / h)) ≤ 2 * β * (polyLam c K 2 q + 4 * (a / h)) := by
      gcongr
    have h3 : 0 ≤ (η / 2 - η ^ 2) * (polyLam c K 2 q + 4 * (a / h)) := mul_nonneg (by linarith) hΛ0
    nlinarith [Real.sqrt_nonneg q]
  have hp : ∀ k : ℕ, 0 ≤ (k : ℝ) * (q / Ns) := fun k => by positivity
  have hxi : ∀ k : ℕ, 0 < hessXi2 c K (k * (q / Ns)) := fun k =>
    lt_of_lt_of_le (by linarith) (hessXi2_ge hc hK (hp k))
  have hσ : ∀ k : ℕ, 0 < Real.sqrt (hessXi2 c K (k * (q / Ns))) := fun k => Real.sqrt_pos.2 (hxi k)
  -- H6b at every level
  choose c₂ hc₂ m₀ hm₀ using fun k : ℕ => hH6b M hM (hσ k) ht hδ hβ₁0
  -- **`HESS:def-Gm#nets`**
  choose N hN1 hN2 hN3 using fun (k m : ℕ) => exists_site_net m (hp k) hη0
  -- **`HESS:def-Gm`**
  let G : (m : ℕ) → Set (EuclideanSpace ℝ (Fin M × polyIdx m K)) := fun m =>
    goodTensorEvent m M K ∩ ⋂ k ∈ Finset.range Ns, ⋂ û ∈ Fintype.piFinset (fun _ : Fin M => N k m),
      restrHessMat m M K c û ⁻¹'
        goodMat û (a / h) (edgeFn M (a / h) (Real.sqrt (hessXi2 c K (k * (q / Ns))) ^ 2) - δ) β₁
  refine ⟨G, fun m => ?_, fun m => Set.inter_subset_left, ?_, fun m J hJ => ?_⟩
  · -- measurability
    refine (measurableSet_goodTensorEvent m M K).inter
      (Finset.measurableSet_biInter _ fun k _ => Finset.measurableSet_biInter _ fun û _ => ?_)
    exact (continuous_restrHessMat K c û).measurable (isClosed_goodMat _ _ _ _).measurableSet
  · -- **`HESS:def-Gm#sl-at-nets`**: `P(G_mᶜ) → 0`
    have hU : Tendsto (fun m : ℕ => (2 * M * K + Ns : ℝ) * Real.exp (-(m : ℝ))) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul
        (2 * M * K + Ns : ℝ)
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
      (Eventually.of_forall fun m => measureReal_nonneg) ?_
    have hev : ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧ ∀ k ∈ Finset.range Ns, m₀ k ≤ m ∧
        (1 + 2 / η) ^ (m * M) * Real.exp (-c₂ k * m ^ 2) ≤ Real.exp (-m) :=
      (eventually_ge_atTop 1).and ((Filter.eventually_all_finset _).2 fun k _ =>
        (eventually_ge_atTop (m₀ k)).and (pow_mul_exp_le (by positivity) (hc₂ k) M))
    filter_upwards [hev] with m ⟨hm, hk⟩
    set μ := stdGaussian (EuclideanSpace ℝ (Fin M × polyIdx m K)) with hμ
    have hcompl : (G m)ᶜ = (goodTensorEvent m M K)ᶜ ∪ ⋃ k ∈ Finset.range Ns,
        ⋃ û ∈ Fintype.piFinset (fun _ : Fin M => N k m), restrHessMat m M K c û ⁻¹'
          (goodMat û (a / h) (edgeFn M (a / h) (Real.sqrt (hessXi2 c K (k * (q / Ns))) ^ 2) - δ) β₁)ᶜ := by
      simp only [G, Set.compl_inter, Set.compl_iInter, Set.preimage_compl]
    have hpt : ∀ k ∈ Finset.range Ns, ∀ û ∈ Fintype.piFinset (fun _ : Fin M => N k m),
        μ.real (restrHessMat m M K c û ⁻¹'
          (goodMat û (a / h) (edgeFn M (a / h) (Real.sqrt (hessXi2 c K (k * (q / Ns))) ^ 2) - δ) β₁)ᶜ)
          ≤ Real.exp (-c₂ k * m ^ 2) := fun k hkN û hû => by
      have hû' : ∀ j, ‖û j‖ ^ 2 = (k * (q / Ns)) * m := fun j =>
        hN1 k m (û j) (Fintype.mem_piFinset.1 hû j)
      exact prob_not_goodMat_le hH4b hm hc hû' rfl
        (hm₀ k m (hk k hkN).1 (perpSub û) (finrank_perpSub û))
    have hcard : ∀ k, ((Fintype.piFinset (fun _ : Fin M => N k m)).card : ℝ) ≤ (1 + 2 / η) ^ (m * M) := by
      intro k
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow,
        pow_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hN3 k m) M
    calc μ.real (G m)ᶜ
        ≤ μ.real (goodTensorEvent m M K)ᶜ + ∑ k ∈ Finset.range Ns,
            ∑ û ∈ Fintype.piFinset (fun _ : Fin M => N k m), μ.real (restrHessMat m M K c û ⁻¹'
              (goodMat û (a / h) (edgeFn M (a / h) (Real.sqrt (hessXi2 c K (k * (q / Ns))) ^ 2) - δ) β₁)ᶜ) := by
          rw [hcompl]
          refine (measureReal_union_le _ _).trans (add_le_add le_rfl ?_)
          refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          exact measureReal_biUnion_finset_le _ _
      _ ≤ 2 * M * K * Real.exp (-m) + ∑ k ∈ Finset.range Ns, Real.exp (-(m : ℝ)) := by
          refine add_le_add (goodTensorEvent_compl_le m M K) (Finset.sum_le_sum fun k hkN => ?_)
          calc ∑ û ∈ Fintype.piFinset (fun _ : Fin M => N k m), μ.real (restrHessMat m M K c û ⁻¹'
                (goodMat û (a / h) (edgeFn M (a / h) (Real.sqrt (hessXi2 c K (k * (q / Ns))) ^ 2) - δ)
                  β₁)ᶜ)
              ≤ ∑ _û ∈ Fintype.piFinset (fun _ : Fin M => N k m), Real.exp (-c₂ k * m ^ 2) :=
                Finset.sum_le_sum (hpt k hkN)
            _ = ((Fintype.piFinset (fun _ : Fin M => N k m)).card : ℝ) * Real.exp (-c₂ k * m ^ 2) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (1 + 2 / η) ^ (m * M) * Real.exp (-c₂ k * m ^ 2) := by
                gcongr; exact hcard k
            _ ≤ Real.exp (-m) := (hk k hkN).2
      _ = (2 * M * K + Ns : ℝ) * Real.exp (-(m : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  · -- **`HESS:propA4`**: pathwise
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨0, fun j => by simp, by simp⟩
    · have hgood : ∀ k < Ns, ∀ û ∈ Fintype.piFinset (fun _ : Fin M => N k m),
          restrHessMat m M K c û J ∈
            goodMat û (a / h) (edgeFn M (a / h) (Real.sqrt (hessXi2 c K (k * (q / Ns))) ^ 2) - δ) β₁ :=
        fun k hk û hû => Set.mem_iInter₂.1 (Set.mem_iInter₂.1 hJ.2 k (Finset.mem_range.2 hk)) û hû
      obtain ⟨u, hu, hF⟩ := ascent_of_nets hm hM1 hc hq J hJ.1 ha.le hh.le hNs hη0.le hη1 hβ₁0.le hβ₁1
        (fun k => edgeFn M (a / h) (Real.sqrt (hessXi2 c K (k * (q / Ns))) ^ 2) - δ) (fun k => N k m)
        (fun k => hN1 k m) (fun k => hN2 k m) hgood
      refine ⟨u, hu, le_trans ?_ hF⟩
      have hterm : ∀ k ∈ Finset.range Ns, q / Ns *
          (edgeFn M (a / h) (∑ i ∈ Finset.range (K + 1), c i * i * (i - 1) * (k * (q / Ns)) ^ (i - 2))
            - 2 * δ - 2 * β * (polyLam c K 2 q + 4 * (a / h)))
          ≤ q / Ns * ((edgeFn M (a / h) (Real.sqrt (hessXi2 c K (k * (q / Ns))) ^ 2) - δ)
            - 2 * (β₁ + η ^ 2 + 2 * η) * (polyLam c K 2 q + 4 * (a / h))
            - polyLam c K 3 q * η * Real.sqrt q) := fun k _ => by
        rw [Real.sq_sqrt (hxi k).le]
        have e : hessXi2 c K (k * (q / Ns))
            = ∑ i ∈ Finset.range (K + 1), c i * i * (i - 1) * (k * (q / Ns)) ^ (i - 2) := rfl
        rw [← e]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
      have hsum := Finset.sum_le_sum hterm
      have hmM : (0 : ℝ) ≤ m * M / 2 := by positivity
      have := mul_le_mul_of_nonneg_left hsum hmM
      linarith

end H7a

/-- **H7a intermediate headline, unconditional**: `H7a.P_H7a_pathwise_ascent_of` with the landed headlines
`P_H6_balanced_vector_whp` (H6b, `Hess/SiteBalance.lean`) and `P_H4b_restrictedHess_law` (H4b,
`Hess/HessLawRestricted.lean`) plugged in. Their statements are those of `H7a.H6bBalancedVectorStmt` and
`H7a.H4bRestrictedHessLawStmt` (the copied definitions `H7a.projBasis`, `H7a.restrHessMat`, `H7a.restrGoeMat` are
definitionally H4b's). -/
theorem P_H7a_pathwise_ascent : H7aPathwiseAscentStmt :=
  H7a.P_H7a_pathwise_ascent_of P_H6_balanced_vector_whp P_H4b_restrictedHess_law

end LFPPSmallDisorder
