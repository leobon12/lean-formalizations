import AllChargeCovariance.CerFamily

/-!
# The certificates in a window, from the unit certificate

`certifiedWindows_of_unit`: Corollary 10.3 of `NonposCharge` for the family of `CerFamily`, for every setup (the constants do not depend on it) and with an arbitrary centre of the window.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric PositiveQMetric.S01 HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd)
open NonposCharge NonposCharge.Proofs
open scoped NNReal ENNReal

namespace AllChargeCovariance.Cer
open NonposCharge.Proofs.Sys14 S10Loc S10Lim S10Can S10Scl S10Lcl

variable {d : ℕ}

/-- The cells of the points of a cube with centre `z`. -/
theorem idx_mem_shift {R i m : ℕ} {z x : Space d} (hx : x ∈ cbox z ((2 : ℝ) ^ (-(i : ℝ)) * R)) :
    Cor.idx (i + m) x - Cor.idx (i + m) z ∈ Cor.idxBox d (R + 1) m := by
  refine Fintype.mem_piFinset.2 fun k => Finset.mem_Icc.2 ?_
  have h1 : |x k - z k| ≤ (2 : ℝ) ^ (-(i : ℝ)) * R := hx k
  have h2 : (0 : ℝ) < 2 ^ (i + m + 10) := by positivity
  have e : (2 : ℝ) ^ (i + m + 10) * ((2 : ℝ) ^ (-(i : ℝ)) * R) = R * 2 ^ (m + 10) := by
    rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, add_assoc, pow_add]; field_simp
  have h3 : |(2 : ℝ) ^ (i + m + 10) * x k - (2 : ℝ) ^ (i + m + 10) * z k| ≤ R * 2 ^ (m + 10) := by
    rw [← mul_sub, abs_mul, abs_of_pos h2, ← e]; gcongr
  have h4 := abs_le.1 h3
  have hp : (1 : ℤ) ≤ 2 ^ (m + 10) := one_le_pow₀ (by norm_num)
  have a1 := Int.le_ceil ((2 : ℝ) ^ (i + m + 10) * x k)
  have a2 := Int.ceil_lt_add_one ((2 : ℝ) ^ (i + m + 10) * x k)
  have b1 := Int.le_ceil ((2 : ℝ) ^ (i + m + 10) * z k)
  have b2 := Int.ceil_lt_add_one ((2 : ℝ) ^ (i + m + 10) * z k)
  have c1 : ((⌈(2 : ℝ) ^ (i + m + 10) * x k⌉ - ⌈(2 : ℝ) ^ (i + m + 10) * z k⌉ : ℤ) : ℝ) < ((R * 2 ^ (m + 10) + 1 : ℤ) : ℝ) := by push_cast; linarith [h4.2]
  have c2 : ((-(R * 2 ^ (m + 10)) - 1 : ℤ) : ℝ) < ((⌈(2 : ℝ) ^ (i + m + 10) * x k⌉ - ⌈(2 : ℝ) ^ (i + m + 10) * z k⌉ : ℤ) : ℝ) := by push_cast; linarith [h4.1]
  have c1' := Int.cast_lt.1 c1
  have c2' := Int.cast_lt.1 c2
  change _ ≤ ⌈(2 : ℝ) ^ (i + m + 10) * x k⌉ - ⌈(2 : ℝ) ^ (i + m + 10) * z k⌉ ∧ ⌈(2 : ℝ) ^ (i + m + 10) * x k⌉ - ⌈(2 : ℝ) ^ (i + m + 10) * z k⌉ ≤ _
  push_cast
  constructor <;> nlinarith

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {X : Distribution d → LSCMetric (Space d)}

/-- From the family of one setup to any setup. -/
theorem prob_le {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} {S₀ : Setup K P₀} {B : Noise d → ExtMetric (Space d)} (hB : IsBar S₀ X B)
    (V : Setup K ((noiseLaw S₀).map (trp B B))) (hV : V.W = fun v p => p.1 v) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P)
    (R : (ℕ → Space d → ℝ) → ExtMetric (Space d) → ExtMetric (Space d) → Prop) {ε : ℝ≥0∞}
    (h : ((noiseLaw S₀).map (trp B B)) {p | ¬ R (V.levels p) p.2.1 p.2.2} ≤ ε) :
    P {ω | ¬ R (S.levels ω) (S.barMet X ω) (S.barMet X ω)} ≤ ε := by
  have h1 : ((noiseLaw S₀).map (trp B B)) {p | ¬ R (fun i => (lev S₀ p.1 i : Space d → ℝ)) p.2.1 p.2.2} ≤ ε := by
    refine (measure_mono_ae ?_).trans h
    filter_upwards [ax_lev hB hB V hV] with p hp hpR h'
    rw [hp] at h'; exact hpR h'
  have h2 := (Measure.le_map_apply (measurable_trp hB hB).aemeasurable _).trans h1
  have hl : P.map (fun ω v => S.W v ω) = noiseLaw S₀ := noiseLaw_eq S₀ S
  rw [← hl] at h2
  refine (measure_mono_ae ?_).trans ((Measure.le_map_apply (measurable_noise S).aemeasurable _).trans h2)
  filter_upwards [hB.ae_setup S, ae_levels S (setup₀ S₀) (measurable_noise S).aemeasurable hl fun v ω => by rw [setup₀_W]] with ω a1 a2 a3 a4
  refine a3 ?_
  have e : S.levels ω = fun i => (lev S₀ (fun v => S.W v ω) i : Space d → ℝ) := by
    funext i x; exact congrArg (fun g : C(Space d, ℝ) => g x) (a2 i)
  rw [e, a1]; exact a4

/-- **The certificates in a window, from the unit certificate**, for every sign of the charge. -/
theorem certifiedWindows_of_unit (hd : 3 ≤ d) (hξ : 0 < ξ) (hX : IsStrongExpMetric ξ (charge K ξ) X) (hU : UnitCertificate K ξ X) :
    CertifiedWindows K ξ X := by
  intro ϑ hϑ B
  obtain ⟨Ω₀, _, P₀, ⟨S₀⟩⟩ := Setup.exists_probabilitySpace (d := d) (by omega) K
  obtain ⟨Bm, hB⟩ := exists_bar hd hξ hX S₀
  have hA := family_self hd hξ hX hU hB
  obtain ⟨V, hV⟩ := Setup.exists_setup (ax_noise hB hB) K
  obtain ⟨Λ, L, hL, hfix⟩ := Sys.fixed_centers hd hξ _ hA hϑ (B := max B 0 + 2 * d) (by positivity)
  refine ⟨Λ, L, L * 3 * (2 : ℝ) ^ (12 * d) * 2 ^ d, fun {Ω _ P} S z i R J hR hJ => ?_⟩
  let cen : Zd d → ℕ → Space d := fun v j => centerAt j (Cor.gpt (i + 2 * J) (v + Cor.idx (i + 2 * J) z))
  let bad : Zd d → Set Ω := fun v => {ω | ¬ ((Set.ncard {j : ℕ | i + J ≤ j ∧ j ≤ i + J + J ∧
    ¬ LabelCertified ξ (charge K ξ) (kapX K ξ) (kapX K ξ) (S.levels ω) (S.barMet X ω) (S.barMet X ω) Λ ⊤ (cen v j) j} : ℝ) ≤ ϑ * J)}
  have hsub : {ω | ¬ ∀ x ∈ cbox z ((2 : ℝ) ^ (-(i : ℝ)) * R), (Set.ncard {j : ℕ | i + J ≤ j ∧ j ≤ i + 2 * J ∧
      ¬ LabelCertified ξ (charge K ξ) (kapX K ξ) (kapX K ξ) (S.levels ω) (S.barMet X ω) (S.barMet X ω) Λ ⊤ (centerAt j x) j} : ℝ) ≤ ϑ * J} ⊆
      ⋃ v ∈ Cor.idxBox d (R + 1) (2 * J), bad v := by
    intro ω hω
    rw [mem_ofPred_eq] at hω
    push Not at hω
    obtain ⟨x, hx, hxp⟩ := hω
    refine mem_iUnion₂.2 ⟨_, idx_mem_shift hx, not_le.2 (hxp.trans_eq ?_)⟩
    congr 2
    ext j
    simp only [mem_ofPred_eq, cen, sub_add_cancel]
    rw [show i + J + J = i + 2 * J by ring]
    refine and_congr_right fun _ => and_congr_right fun h => ?_
    rw [Cor.centerAt_gpt h x]
  have hone : ∀ v ∈ Cor.idxBox d (R + 1) (2 * J), P (bad v) ≤ ENNReal.ofReal (L * (3 * (2 : ℝ) ^ (-((max B 0 + 2 * d) * J)))) := fun v _ => by
    refine prob_le hB V hV S (fun f D E => (Set.ncard {j : ℕ | i + J ≤ j ∧ j ≤ i + J + J ∧
      ¬ LabelCertified ξ (charge K ξ) (kapX K ξ) (kapX K ξ) f D E Λ ⊤ (cen v j) j} : ℝ) ≤ ϑ * J) ?_
    simp only [not_le]
    exact hfix () ⟨V, hV⟩ (i + J) J (cen v) (fun j => Sys.isDyadic_centerAt j _) (fun j j' h => by
      have h1 := centerAt_near_centerAt (Int.ofNat_lt.2 h) (Cor.gpt (i + 2 * J) (v + Cor.idx (i + 2 * J) z))
      rwa [Int.cast_natCast] at h1) hJ (Nat.le_add_left _ _)
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hone).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpow : (2 : ℝ) ^ (d * (2 * J)) * (2 : ℝ) ^ (-((max B 0 + 2 * d) * J)) ≤ (2 : ℝ) ^ (-(B * J)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have h1 : B * J ≤ max B 0 * J := mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg J)
    push_cast
    linarith
  have hR2 : ((R + 1 : ℕ) : ℝ) ^ d ≤ 2 ^ d * (R : ℝ) ^ d := by
    rw [← mul_pow]
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR
    exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) d
  calc ((Cor.idxBox d (R + 1) (2 * J)).card : ℝ) * (L * (3 * (2 : ℝ) ^ (-((max B 0 + 2 * d) * J))))
      ≤ ((2 : ℝ) ^ (12 * d) * (2 ^ d * (R : ℝ) ^ d) * 2 ^ (d * (2 * J))) * (L * (3 * (2 : ℝ) ^ (-((max B 0 + 2 * d) * J)))) := by
        refine mul_le_mul_of_nonneg_right ((Cor.card_idxBox (by omega) _).trans ?_) (by positivity)
        gcongr
    _ = L * 3 * (2 : ℝ) ^ (12 * d) * 2 ^ d * R ^ d * ((2 : ℝ) ^ (d * (2 * J)) * (2 : ℝ) ^ (-((max B 0 + 2 * d) * J))) := by ring
    _ ≤ _ := by gcongr

end AllChargeCovariance.Cer
