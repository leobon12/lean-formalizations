import AllChargeCovariance.FewLab
import AllChargeCovariance.DenDefs
import AllChargeCovariance.PulFinal
import NonposCharge.Proofs.S10Sav

/-!
# The density of the labels which are not far

`fewFar`: if for every pole one deep label of the grid is far only with small probability (`Den.GridRare K ξ X R₀`), and `64 d ≤ R₀`, then almost surely, for all large `J`, at most half of the labels `(z_j(x), j)`,
`J ≤ j ≤ 2J`, are far, for all `x` (`Ske.FewFar K ξ X R₀`). The label events of `FewLab` are determined by the noise in the regions of the labels and the band fields; `exists_density` (`FewDen`) gives an exponential bound with
any rate `B`; the number of the different sequences of centres is at most `C · 2^{2dJ}`; Borel-Cantelli.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace AllChargeCovariance.Few

variable {d : ℕ}

/-- The centres of the labels of the points of the grid in `cbox 0 2`. -/
theorem centre_mem {m : ℕ} {v : Zd d} (hv : v ∈ Cor.idxBox d 2 m) (j : ℕ) : centerAt (j : ℤ) (Cor.gpt m v) ∈ cbox (0 : Space d) 3 := fun i => by
  have h1 := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hv i)
  have hp : (0 : ℝ) < 2 ^ (m + 10) := by positivity
  have h2 : |(Cor.gpt m v) i| ≤ 2 := by
    change |(v i : ℝ) / 2 ^ (m + 10)| ≤ 2
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_le]
    constructor
    · have := (Int.cast_le (R := ℝ)).2 h1.1; push_cast at this; linarith
    · have := (Int.cast_le (R := ℝ)).2 h1.2; push_cast at this; linarith
  have h3 := centerAt_near' j (Cor.gpt m v) i
  have h4 : (2 : ℝ) ^ (-(j : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 j.cast_nonneg)
  rw [PiLp.zero_apply, sub_zero]
  rw [abs_le] at h2 h3 ⊢
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

theorem isFar_mono {ε ε' A : ℝ} (h : ε' ≤ ε) {D E : ExtMetric (Space d)} (hf : IsFar ε A D E) : IsFar ε' A D E := by
  obtain ⟨Q, a, b, h1, h2, h3, h4, h5, h6⟩ := hf
  exact ⟨Q, a, b, h1, h2, h3, h4, h5, fun s s' e1 e2 e3 e4 => (add_le_add_right (ENNReal.ofReal_le_ofReal h) _).trans_lt (h6 s s' e1 e2 e3 e4)⟩

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {X : Distribution d → LSCMetric (Space d)}

/-- **Few labels are far**, with the theory of the pulled-back metric as an argument. -/
theorem fewFar_of (hd : 3 ≤ d) (hξ : 0 < ξ) (hX : IsStrongExpMetric ξ (charge K ξ) X) (T : Pul.PullTheory ξ (charge K ξ) X) {R₀ : ℝ} (hR₀ : 64 * (d : ℝ) ≤ R₀)
    (h4 : Den.GridRare K ξ X R₀) : Ske.FewFar K ξ X R₀ := by
  intro ε A hε hA Ω _ P S p hp hpR M hM
  have := S.isProbabilityMeasure
  obtain ⟨R, hR⟩ : ∃ R, IsKernelRadius K R := by
    obtain ⟨ρ, -, hρ⟩ := K.2.exists_radius
    exact ⟨max ρ 1, le_max_right _ _, fun v hv => hρ v ((le_max_left _ _).trans hv.le)⟩
  obtain ⟨b₀, hb₀⟩ := exists_isBaseShift K hR
  obtain ⟨ε', hε'⟩ : ∃ ε', ε' = min ε 1 := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := by rw [hε']; exact lt_min hε one_pos
  have hε'1 : ε' ≤ 1 := by rw [hε']; exact min_le_right _ _
  have hε'ε : ε' ≤ ε := by rw [hε']; exact min_le_left _ _
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁, ε₁ = ε' / (16 * ξ * (A + 2)) := ⟨_, rfl⟩
  have hA2 : 0 < A + 2 := by linarith
  have hε₁0 : 0 < ε₁ := by rw [hε₁]; positivity
  have hs : 8 * (ξ * ε₁) * (A + 2) ≤ ε' / 2 := le_of_eq (by rw [hε₁]; field_simp; ring)
  obtain ⟨b, p₀, hb, hp₀, hden⟩ := exists_density hd K hb₀ (ϑ := 1 / 2) (B := 2 * d + 1) (by norm_num) (by positivity) hε₁0
  obtain ⟨hstar, hden⟩ := hden S
  obtain ⟨j₀, hj₀⟩ := h4 (ε' / 4) (A + 2) (p₀ / 2) (by positivity) (by linarith) (by positivity) S hp hpR M hM
  let cen : ℕ → Zd d → ℕ → Space d := fun J v j => centerAt (j : ℤ) (Cor.gpt (2 * J) v)
  let bad : ℕ → Zd d → Set Ω := fun J v => {ω | 1 / 2 * (J : ℝ) < (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ J + J ∧ ω ∈ farEvent K ξ X S M ε' A (cen J v j) j} : ℝ)}
  -- one sequence of centres
  have hone : ∀ J : ℕ, b + b₀ + j₀ ≤ J → ∀ v ∈ Cor.idxBox d 2 (2 * J), P (bad J v) ≤ ENNReal.ofReal ((b + b₀ : ℕ) * (3 * (2 : ℝ) ^ (-((2 * d + 1) * J : ℝ)))) := by
    intro J hJ v hv
    have hEv : ∀ j : ℕ, J ≤ j → ∃ Ev : Set Ω, DeterminedBy P (sigN S b₀ b (cen J v j) j) Ev ∧
        (∀ᵐ ω ∂P, ω ∈ farEvent K ξ X S M ε' A (cen J v j) j → starNorm (S.coarseIncr b (cen J v j) j ω) ≤ ENNReal.ofReal ε₁ → ω ∈ Ev) ∧ P Ev ≤ ENNReal.ofReal p₀ := by
      intro j hj
      obtain ⟨Ev, e1, e2, e3⟩ := exists_label_ev hd hξ hX T hb₀ b hε₁0.le hε'1 hA hs S hp (hR₀.trans hpR) hM (centre_mem hv j) (j := j) (by omega) (by omega)
      refine ⟨Ev, e1, e2, ?_⟩
      have h1 : P Ev ≤ P (farEvent K ξ X S M (ε' / 4) (A + 2) (cen J v j) j ∪ {ω | ENNReal.ofReal ε₁ < starNorm (S.coarseIncr b (cen J v j) j ω)}) := by
        refine measure_mono_ae ?_
        filter_upwards [e3] with ω h hω
        rcases le_or_gt (starNorm (S.coarseIncr b (cen J v j) j ω)) (ENNReal.ofReal ε₁) with h' | h'
        · exact Or.inl (h hω h')
        · exact Or.inr h'
      refine h1.trans ((measure_union_le _ _).trans ((add_le_add (hj₀ _ j (by omega)) (hstar _ j (by omega))).trans_eq ?_))
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    choose! Ev hE1 hE2 hE3 using hEv
    exact hden J J (cen J v) (fun j j' h => by
      have h1 := centerAt_near_centerAt (Int.ofNat_lt.2 h) (Cor.gpt (2 * J) v)
      rwa [Int.cast_natCast] at h1) (by omega) le_rfl (fun j => farEvent K ξ X S M ε' A (cen J v j) j) Ev hE1 hE2 hE3
  -- the union
  have hall : ∀ J : ℕ, 1 ≤ J → b + b₀ + j₀ ≤ J → P (⋃ v ∈ Cor.idxBox d 2 (2 * J), bad J v) ≤
      ENNReal.ofReal (((b + b₀ : ℕ) * 3 * ((2 : ℝ) ^ (12 * d) * (2 : ℕ) ^ d)) * (J : ℝ) ^ d * (2 : ℝ) ^ (-(1 * (J : ℝ)))) := by
    intro J h1 hJ
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum (hone J hJ)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow : (2 : ℝ) ^ (d * (2 * J)) * (2 : ℝ) ^ (-((2 * d + 1) * J : ℝ)) = (2 : ℝ) ^ (-(1 * (J : ℝ))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]
      congr 1; push_cast; ring
    have hJd : (1 : ℝ) ≤ (J : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast h1)
    calc ((Cor.idxBox d 2 (2 * J)).card : ℝ) * ((b + b₀ : ℕ) * (3 * (2 : ℝ) ^ (-((2 * d + 1) * J : ℝ))))
        ≤ ((2 : ℝ) ^ (12 * d) * (2 : ℕ) ^ d * 2 ^ (d * (2 * J))) * ((b + b₀ : ℕ) * (3 * (2 : ℝ) ^ (-((2 * d + 1) * J : ℝ)))) :=
          mul_le_mul_of_nonneg_right (Cor.card_idxBox (by omega) _) (by positivity)
      _ = ((b + b₀ : ℕ) * 3 * ((2 : ℝ) ^ (12 * d) * (2 : ℕ) ^ d)) * 1 * ((2 : ℝ) ^ (d * (2 * J)) * (2 : ℝ) ^ (-((2 * d + 1) * J : ℝ))) := by ring
      _ ≤ _ := by rw [hpow]; gcongr
  filter_upwards [Sav.ae_eventually_of_bound (d := d) (P := P) hall] with ω hω
  filter_upwards [hω] with J hJ x hx
  have hv : Cor.idx (2 * J) x ∈ Cor.idxBox d 2 (2 * J) := Cor.idx_mem (by exact_mod_cast hx)
  have h0 : ω ∉ bad J (Cor.idx (2 * J) x) := fun h => hJ (mem_iUnion₂.2 ⟨_, hv, h⟩)
  have h1 : (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ J + J ∧ ω ∈ farEvent K ξ X S M ε' A (cen J (Cor.idx (2 * J) x) j) j} : ℝ) ≤ 1 / 2 * (J : ℝ) := not_lt.1 h0
  have hfin : {j : ℕ | J ≤ j ∧ j ≤ J + J ∧ ω ∈ farEvent K ξ X S M ε' A (cen J (Cor.idx (2 * J) x) j) j}.Finite := (Set.finite_Icc J (J + J)).subset fun j hj => ⟨hj.1, hj.2.1⟩
  refine le_trans (Nat.cast_le.2 (Set.ncard_le_ncard ?_ hfin)) h1
  rintro j ⟨h2, h3, h5⟩
  refine ⟨h2, by omega, ?_⟩
  change IsFar _ _ (labelMet _ _ _ _ (centerAt (j : ℤ) (Cor.gpt (2 * J) (Cor.idx (2 * J) x))) j) (labelMet _ _ _ _ (centerAt (j : ℤ) (Cor.gpt (2 * J) (Cor.idx (2 * J) x))) j)
  rw [← Cor.centerAt_gpt h3 x]
  exact isFar_mono hε'ε h5

/-- **Few labels are far**, for every strong metric. -/
theorem fewFar (hd : 3 ≤ d) (K : NoiseKernel d) (hξ : 0 < ξ) (hX : IsStrongMetric ξ (setCharge K ξ) X) {R₀ : ℝ} (hR₀ : 64 * (d : ℝ) ≤ R₀)
    (h4 : Den.GridRare K ξ X R₀) : Ske.FewFar K ξ X R₀ :=
  fewFar_of hd hξ hX.strong (Pul.pullTheory hd K hξ hX) hR₀ h4

end AllChargeCovariance.Few
