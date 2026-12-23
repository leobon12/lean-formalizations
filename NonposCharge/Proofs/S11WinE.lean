import NonposCharge.Proofs.S11WinD
import NonposCharge.Proofs.S10Sys

/-!
# Lemma 11.3 (`lem:windows`), part 5: (b) and (c)

By `transfer` these are (S5) and Corollary 10.3 for the labels under `P_{ω'}`, `θ^b ω' = ω`. The event in (c) is universally measurable, because it depends on finitely many certificates for each of countably many families of centers
(`um_count`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Win
open NonposCharge.Proofs.Sys

variable {d : ℕ}

theorem centerAt_scaled (b j : ℕ) (x : Space d) :
    (2 : ℝ) ^ (-(b : ℝ)) • centerAt (j : ℤ) x = centerAt ((b + j : ℕ) : ℤ) ((2 : ℝ) ^ (-(b : ℝ)) • x) := by
  ext i
  rw [PiLp.smul_apply, centerAt_apply, centerAt_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_assoc, ← Real.rpow_add two_pos,
    ← Real.rpow_add two_pos]
  have e1 : -(b : ℝ) + (-((j : ℤ) : ℝ) - 9) = -(((b + j : ℕ) : ℤ) : ℝ) - 9 := by push_cast; ring
  have e2 : (((b + j : ℕ) : ℤ) : ℝ) + 9 + -(b : ℝ) = ((j : ℤ) : ℝ) + 9 := by push_cast; ring
  rw [e1, e2]

/-- `c ≤ 2^n` for a natural number `n`. -/
theorem exists_le_two_pow (c : ℝ) : ∃ n : ℕ, c ≤ (2 : ℝ) ^ (n : ℝ) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt c (one_lt_two (α := ℝ))
  exact ⟨n, by rw [Real.rpow_natCast]; exact hn.le⟩

/-- The number of `j ∈ [J,2J]` for which the sub-label at `z_j(x)` is not certified. -/
def badS (ξ q : ℝ) (L : ℕ) (κ : ℕ → PosReal) (J : ℕ) (x : Space d) (t : TC d) : Set ℕ :=
  {j | J ≤ j ∧ j ≤ 2 * J ∧ datS ξ κ (centerAt j x) j t ∉ goodSet ξ q L}

theorem badS_finite (ξ q : ℝ) (L : ℕ) (κ : ℕ → PosReal) (J : ℕ) (x : Space d) (t : TC d) : (badS ξ q L κ J x t).Finite :=
  (Set.finite_Icc J (2 * J)).subset fun _ h => ⟨h.1, h.2.1⟩

theorem um_badS (ξ q : ℝ) (L : ℕ) (κ : ℕ → PosReal) (J : ℕ) (a : ℝ) (x : Space d) (μ : Measure (TC d)) [IsFiniteMeasure μ] :
    NullMeasurableSet {t | ((badS ξ q L κ J x t).ncard : ℝ) ≤ a} μ := by
  classical
  have h : {t | ((badS ξ q L κ J x t).ncard : ℝ) ≤ a} = ⋃ (s : Finset ℕ) (_ : (s.card : ℝ) ≤ a), ⋂ (j : ℕ) (_ : J ≤ j ∧ j ≤ 2 * J ∧ j ∉ s),
      datS ξ κ (centerAt j x) j ⁻¹' goodSet ξ q L := by
    ext t
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, mem_preimage, exists_prop]
    constructor
    · intro h
      refine ⟨(badS_finite ξ q L κ J x t).toFinset, by rwa [← Set.ncard_eq_toFinset_card _ (badS_finite ξ q L κ J x t)], fun j hj => ?_⟩
      by_contra hn
      exact hj.2.2 ((badS_finite ξ q L κ J x t).mem_toFinset.2 ⟨hj.1, hj.2.1, hn⟩)
    · rintro ⟨s, hs, h⟩
      refine le_trans (Nat.cast_le.2 ?_) hs
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun j hj => ?_) s.finite_toSet
      by_contra hn
      exact hj.2.2 (h j ⟨hj.1, hj.2.1, fun hjs => hn (Finset.mem_coe.2 hjs)⟩)
  rw [h]
  refine NullMeasurableSet.iUnion fun s => NullMeasurableSet.iUnion fun _ => NullMeasurableSet.iInter fun j => null_imp _ fun _ => ?_
  exact um_preimage (measurable_datS ξ κ _ j) (fun ν _ => null_goodSet ξ q L ν) μ

/-- The event in (c). -/
theorem um_count (ξ q : ℝ) (L : ℕ) (κ : ℕ → PosReal) (J : ℕ) (a : ℝ) (S : Set (Space d)) (μ : Measure (TC d)) [IsFiniteMeasure μ] :
    NullMeasurableSet {t | ∀ x ∈ S, ((badS ξ q L κ J x t).ncard : ℝ) ≤ a} μ := by
  have hx : ∀ x : Space d, badS ξ q L κ J x = badS ξ q L κ J (Cor.gpt (2 * J) (Cor.idx (2 * J) x)) := fun x => by
    funext t
    ext j
    refine and_congr_right fun _ => and_congr_right fun h2 => ?_
    rw [Cor.centerAt_gpt h2 x]
  have h : {t | ∀ x ∈ S, ((badS ξ q L κ J x t).ncard : ℝ) ≤ a} = ⋂ (v : Zd d) (_ : v ∈ Cor.idx (2 * J) '' S),
      {t | ((badS ξ q L κ J (Cor.gpt (2 * J) v) t).ncard : ℝ) ≤ a} := by
    ext t
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · rintro h _ ⟨x, hxS, rfl⟩
      rw [← hx]; exact h x hxS
    · intro h x hxS
      rw [hx]; exact h _ ⟨x, hxS, rfl⟩
  rw [h]
  exact NullMeasurableSet.iInter fun v => null_imp _ fun _ => um_badS ξ q L κ J a _ μ

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {O : Type*} {A : ScaleData d O}

/-- (b) -/
theorem part_b (hd : 3 ≤ d) (hξ : 0 < ξ) (hA : IsScaleFamily K ξ A) {p₀ : ℝ} (hp₀ : 0 < p₀) : ∃ L : ℕ, ∀ ω ∈ goodO A, ∀ (V : A.Field K ω) (b : ℕ),
    V.windowLaw b {p | ¬ Certified ξ (charge K ξ) L ⊤ (V.winEta p) (V.winD ξ p) (V.winE ξ p)} ≤ ENNReal.ofReal p₀ := by
  obtain ⟨L₀, hL₀⟩ := hA.certified p₀ hp₀
  refine ⟨max 10 L₀, fun ω hω V b => ?_⟩
  obtain ⟨ω', rfl⟩ := hω.2 b
  obtain ⟨V'⟩ := hA.nonempty_field ω'
  have h := transfer hd hξ.le hA b V' V (T := datC ⁻¹' goodSet ξ (charge K ξ) (max 10 L₀))
    (fun μ _ => um_preimage measurable_datC (fun ν _ => null_goodSet _ _ _ ν) μ)
    (Q := fun t => Certified ξ (charge K ξ) (max 10 L₀) ⊤ (fun l => t.1 l) t.2.1 t.2.2) fun t ht => datC_mem (by omega) (le_max_left _ _) ht
  refine h.trans_le (le_trans (measure_mono (t := {p | ¬ LabelCertified ξ (charge K ξ) (A.kD · ω') (A.kE · ω') (V'.1.levels p) p.2.1 p.2.2 L₀ ⊤ 0 b})
    fun p hp hc => hp ?_) (hL₀ ω' V' b))
  exact Certified.mono hc (le_max_right _ _)

/-- (c) -/
theorem part_c (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (hA : IsScaleFamily K ξ A) {ϑ : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (B : ℝ) :
    ∃ L Js : ℕ, ∀ ω ∈ goodO A, ∀ (V : A.Field K ω) (b J : ℕ), Js ≤ J →
      V.windowLaw b {p | ¬ ∀ x ∈ cbox (0 : Space d) 12,
        (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ V.SubCertified ξ L p (centerAt j x) j} : ℝ) ≤ ϑ * J} ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(B * J))) := by
  obtain ⟨L₀, J₀, C, hC⟩ := certified_labels_scaleFamily hd hξ hq A hA ϑ hϑ (B + 1)
  obtain ⟨n, hn⟩ := exists_le_two_pow (C * ((12 : ℕ) : ℝ) ^ d)
  refine ⟨max 10 L₀, max J₀ n, fun ω hω V b J hJ => ?_⟩
  obtain ⟨ω', rfl⟩ := hω.2 b
  obtain ⟨V'⟩ := hA.nonempty_field ω'
  let κ : ℕ → PosReal := (A.kD · (A.shift^[b] ω'))
  let Q : TC d → Prop := fun t => ∀ x ∈ cbox (0 : Space d) 12, (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ Certified ξ (charge K ξ) (max 10 L₀) ⊤
    (labelEta (fun i => t.1 i) (centerAt j x) j) (labelMet ξ κ (fun i => t.1 i) t.2.1 (centerAt j x) j) (labelMet ξ κ (fun i => t.1 i) t.2.2 (centerAt j x) j)} : ℝ) ≤ ϑ * J
  have h := transfer hd hξ.le hA b V' V (T := {t | ∀ x ∈ cbox (0 : Space d) 12, ((badS ξ (charge K ξ) (max 10 L₀) κ J x t).ncard : ℝ) ≤ ϑ * J})
    (fun μ _ => um_count _ _ _ _ _ _ _ μ) (Q := Q) fun t ht => by
      have e : ∀ x : Space d, badS ξ (charge K ξ) (max 10 L₀) κ J x t = {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ Certified ξ (charge K ξ) (max 10 L₀) ⊤
          (labelEta (fun i => t.1 i) (centerAt j x) j) (labelMet ξ κ (fun i => t.1 i) t.2.1 (centerAt j x) j) (labelMet ξ κ (fun i => t.1 i) t.2.2 (centerAt j x) j)} := fun x => by
        ext j
        exact and_congr_right fun _ => and_congr_right fun _ => not_congr (datS_mem (by omega) (le_max_left _ _) κ _ j ht)
      simp only [Q, mem_ofPred_eq, e]
  refine h.trans_le (le_trans (measure_mono (t := {p | ¬ ∀ x ∈ cbox (0 : Space d) ((2 : ℝ) ^ (-(b : ℝ)) * ((12 : ℕ) : ℝ)), (Set.ncard {j : ℕ | b + J ≤ j ∧ j ≤ b + 2 * J ∧
      ¬ LabelCertified ξ (charge K ξ) (A.kD · ω') (A.kE · ω') (V'.1.levels p) p.2.1 p.2.2 L₀ ⊤ (centerAt j x) j} : ℝ) ≤ ϑ * J})
    fun p hp hc => hp fun x hx => ?_) ((hC ω' V' b 12 J (by norm_num) ((le_max_left _ _).trans hJ)).trans (ENNReal.ofReal_le_ofReal ?_)))
  · have hx' : (2 : ℝ) ^ (-(b : ℝ)) • x ∈ cbox (0 : Space d) ((2 : ℝ) ^ (-(b : ℝ)) * ((12 : ℕ) : ℝ)) := fun i => by
      have h1 := hx i
      rw [PiLp.zero_apply, sub_zero] at h1
      rw [PiLp.zero_apply, sub_zero, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos two_pos _)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) (Real.rpow_pos_of_pos two_pos _).le
    refine le_trans (Nat.cast_le.2 ?_) (hc _ hx')
    rw [← Set.ncard_image_of_injective _ (add_right_injective b)]
    refine Set.ncard_le_ncard ?_ ((Set.finite_Icc (b + J) (b + 2 * J)).subset fun j h => ⟨h.1, h.2.1⟩)
    rintro _ ⟨j, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨by dsimp only; omega, by dsimp only; omega, fun h4 => h3 ?_⟩
    have h5 := sub_lab (ξ := ξ) hA V' b j (centerAt j x) ((hω.1 j)) p
    rw [centerAt_scaled] at h5
    have h6 : Certified ξ (charge K ξ) (max 10 L₀) ⊤ (co3 (labC V' ξ (centerAt ((b + j : ℕ) : ℤ) ((2 : ℝ) ^ (-(b : ℝ)) • x)) (b + j) p)).1
        (co3 (labC V' ξ (centerAt ((b + j : ℕ) : ℤ) ((2 : ℝ) ^ (-(b : ℝ)) • x)) (b + j) p)).2.1
        (co3 (labC V' ξ (centerAt ((b + j : ℕ) : ℤ) ((2 : ℝ) ^ (-(b : ℝ)) • x)) (b + j) p)).2.2 := Certified.mono h4 (le_max_right _ _)
    rw [← h5] at h6
    exact h6
  · have hJn : (n : ℝ) ≤ J := Nat.cast_le.2 ((le_max_right _ _).trans hJ)
    calc C * ((12 : ℕ) : ℝ) ^ d * (2 : ℝ) ^ (-((B + 1) * J)) ≤ (2 : ℝ) ^ (J : ℝ) * (2 : ℝ) ^ (-((B + 1) * J)) :=
          mul_le_mul_of_nonneg_right (hn.trans (Real.rpow_le_rpow_of_exponent_le one_le_two hJn)) (Real.rpow_pos_of_pos two_pos _).le
      _ = (2 : ℝ) ^ (-(B * J)) := by rw [← Real.rpow_add two_pos]; congr 1; ring

end NonposCharge.Proofs.Win
