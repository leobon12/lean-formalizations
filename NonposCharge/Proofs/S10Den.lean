import NonposCharge.Proofs.S10DenB
import NonposCharge.Proofs.S10Sys

/-!
# Lemma 10.10 (`lem:labeldensity`): density of label events

`fixed_centers`: Lemma 9.10 for each residue class modulo `L = b + b₀` and one sequence of centers. Then a union bound over the sequences of centers of the points of `C_R` and the Borel-Cantelli lemma.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

namespace Den
open NonposCharge.Proofs.Sys

/-- The bound of Lemma 9.10(c) for `p = 2^{-(4(d+1)L+1)/ϑ}`; `m = 4(d+1)`, `X = ε₁ ϑ 2^b`. -/
theorem num_bound {c m Cb L ϑ X : ℝ} {N J : ℕ} (hc : 0 < c) (hm : 0 ≤ m) (hCb : 0 ≤ Cb) (hL : 0 ≤ L) (hϑ : 0 < ϑ) (hcC : m ≤ c * Cb ^ 2) (hX : Cb * √L ≤ X)
    (hN : (J : ℝ) ≤ L * N) :
    (2 : ℝ) ^ N * ((2 : ℝ) ^ (-((m * L + 1) / ϑ))) ^ (ϑ * N) + 2 * Real.exp (-(c * X ^ 2 * N)) ≤ 3 * (2 : ℝ) ^ (-(m * J)) := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hmJ : m * J ≤ m * L * N := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hN hm
  have h1 : (2 : ℝ) ^ N * ((2 : ℝ) ^ (-((m * L + 1) / ϑ))) ^ (ϑ * N) ≤ (2 : ℝ) ^ (-(m * J)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have : -((m * L + 1) / ϑ) * (ϑ * N) = -((m * L + 1) * N) := by field_simp
    rw [this]; linarith
  have h2 : Real.exp (-(c * X ^ 2 * N)) ≤ (2 : ℝ) ^ (-(m * J)) := by
    rw [Real.rpow_def_of_pos two_pos]
    refine Real.exp_le_exp.2 ?_
    have h3 : Cb ^ 2 * L ≤ X ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hX 2
      rwa [mul_pow, Real.sq_sqrt hL] at this
    have h4 : m * L * N ≤ c * X ^ 2 * N := by
      refine mul_le_mul_of_nonneg_right ?_ hN0
      calc m * L ≤ c * Cb ^ 2 * L := mul_le_mul_of_nonneg_right hcC hL
        _ = c * (Cb ^ 2 * L) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 hc.le
    have h5 : Real.log 2 * (m * J) ≤ m * J := mul_le_of_le_one_left (by positivity) (by linarith [Real.log_two_lt_d9])
    linarith
  linarith

variable {d : ℕ} [NeZero d]

/-- **Lemma 10.10** for one sequence of centers; `Ex` is the set of the exceptional levels. -/
theorem fixed_centers (hd : 3 ≤ d) (K : NoiseKernel d) :
    ∃ Cb : ℝ, 0 < Cb ∧ ∀ {ξ : ℝ}, 0 < ξ → ∀ {O : Type*} (A : ScaleData d O), IsScaleFamily K ξ A →
      ∀ b₀ : ℕ, IsBaseShift K b₀ → ∀ ε₁ ∈ Ioc (0 : ℝ) 1, ∀ ϑ ∈ Ioo (0 : ℝ) (1 / 2), ∀ b : ℕ, 12 ≤ b →
      Cb * √((b : ℝ) + b₀) / (ε₁ * ϑ) ≤ (2 : ℝ) ^ b →
      ∀ T T' : Set (FamA d), IsUniversallyMeasurable T' →
      (∀ D' E' : ExtMetric (Space d), IsLocallyRegular D' → IsLocallyRegular E' → ∀ g : Space d → ℝ, ContDiff ℝ 1 g →
        annPair (weylMet D' fun x => Real.exp (ξ * g x)) (weylMet E' fun x => Real.exp (ξ * g x)) ∈ T →
        starNorm g ≤ ENNReal.ofReal ε₁ → annPair D' E' ∈ T') →
      ∀ (V : ∀ ω, A.Field K ω) (ω : O) (J : ℕ), 2 * (b + b₀) ≤ J → ∀ Ex : ℕ → Prop,
      (∀ j, J ≤ j → ¬ Ex j → A.law (A.shift^[j - b] ω) {p' | labPair A ξ (A.shift^[j - b] ω) (V (A.shift^[j - b] ω)).1 0 b p' ∈ T'} ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-((4 * ((d : ℝ) + 1) * ((b : ℝ) + b₀) + 1) / ϑ)))) →
      ∀ z : ℕ → Space d, (∀ j, IsDyadic (z j)) → (∀ j j' : ℕ, j < j' → z j' ∈ cbox (z j) ((2 : ℝ) ^ (-(8 : ℝ)) * (2 : ℝ) ^ (-(j : ℝ)))) →
        A.law ω {p | 3 * ϑ * J < (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ J + J ∧ ¬ Ex j ∧ labPair A ξ ω (V ω).1 (z j) j p ∈ T} : ℝ)} ≤
          ENNReal.ofReal ((b + b₀ : ℕ) * (3 * (2 : ℝ) ^ (-(4 * ((d : ℝ) + 1) * J)))) := by
  classical
  obtain ⟨c, C, hc, hC, hden⟩ := label_density.{0} hd K
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 4 * ((d : ℝ) + 1) := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  have hmc : 0 ≤ m / c := by positivity
  refine ⟨C + m / c + 1, by positivity, fun {ξ} hξ {O} A hA b₀ hb₀ ε₁ hε ϑ hϑ b hb hbig T T' hT h V ω J hJ Ex hEx z hzd hz => ?_⟩
  obtain ⟨Cb, hCbdef⟩ : ∃ Cb : ℝ, Cb = C + m / c + 1 := ⟨_, rfl⟩
  rw [← hCbdef] at hbig
  have := hA.isProbabilityMeasure ω
  obtain ⟨L, hL⟩ : ∃ L, L = b + b₀ := ⟨_, rfl⟩
  have hLb : L - b₀ = b := by omega
  have hL1 : 1 ≤ L := by omega
  have hLR : (b : ℝ) + b₀ = L := by rw [hL, Nat.cast_add]
  have hL0 : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hCb0 : 1 ≤ Cb := by linarith
  have hεϑ : 0 < ε₁ * ϑ := mul_pos hε.1 hϑ.1
  rw [hLR, div_le_iff₀ hεϑ, mul_comm ((2 : ℝ) ^ b)] at hbig
  have hcC : m ≤ c * Cb ^ 2 := by
    have h1 : m / c ≤ Cb ^ 2 := by nlinarith
    rwa [div_le_iff₀ hc, mul_comm] at h1
  have hCε : C ≤ ε₁ * ϑ * (2 : ℝ) ^ (L - b₀) := by
    rw [hLb]
    refine le_trans ?_ hbig
    have h1 : 1 ≤ √(L : ℝ) := Real.one_le_sqrt.2 hL0
    nlinarith
  rw [← hL] at hJ ⊢
  rw [hLR, ← hm] at hEx
  rw [← hm]
  obtain ⟨N, hNdef⟩ : ∃ N, N = J / L + 1 := ⟨_, rfl⟩
  have hN1 : J < L * N := by rw [hNdef]; exact Nat.lt_mul_div_succ _ hL1
  have hN2 : 2 * (L * N) ≤ 3 * J := by rw [hNdef, mul_add, mul_one]; have := Nat.mul_div_le J L; omega
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : ℝ, p₀ = (2 : ℝ) ^ (-((m * L + 1) / ϑ)) := ⟨_, rfl⟩
  have hp0 : 0 ≤ p₀ := by rw [hp₀]; positivity
  rw [← hp₀, ← hLb] at hEx
  have hres : ∀ r : ℕ, A.law ω {p | 2 * ϑ * N ≤ (Set.ncard {k : Fin N | k ∈ Finset.univ.filter (fun k : Fin N => ¬ Ex (J + r + k * L)) ∧
      labPair A ξ ω (V ω).1 (z (J + r + k * L)) (J + r + k * L) p ∈ T} : ℝ)} ≤ ENNReal.ofReal (3 * (2 : ℝ) ^ (-(m * J))) := by
    intro r
    have hz' : ∀ i i' : Fin N, i < i' → z (J + r + i' * L) ∈ cbox (z (J + r + i * L))
        ((2 : ℝ) ^ (-(8 : ℝ)) * (2 : ℝ) ^ (-((J + r + i * L : ℕ) : ℝ))) := fun i i' h =>
      hz _ _ (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (Fin.lt_def.1 h) hL1) _)
    choose Ev h1 h2 h3 using fun i : Fin N => label_pack hd hξ hA hT h V ω (b := L - b₀) (j := J + r + i * L) b₀ (by omega) (by omega) (hzd _)
    have hind := indep_labels hA ω (V ω) (b₁ := b₀) (J₁ := J + r) (N := N) hb₀ le_rfl (by omega : b₀ + 12 ≤ L) (fun i => z (J + r + i * L)) hz'
    have hD := hden b₀ hb₀ L (by omega) (J + r) N (by omega) (fun i => z (J + r + i * L)) hz' (V ω).1
      (fun i => sigY ξ (V ω).1 (z (J + r + i * L)) (J + r + i * L) b₀) (fun i => wnsComplete_le _ _) hind ε₁ hε.1
      (fun i => {p | labPair A ξ ω (V ω).1 (z (J + r + i * L)) (J + r + i * L) p ∈ T}) Ev (fun i => by rw [sup_assoc]; exact h1 i) h3
    have hE : ∀ i ∈ Finset.univ.filter (fun k : Fin N => ¬ Ex (J + r + k * L)), A.law ω (Ev i) ≤ ENNReal.ofReal p₀ := fun i hi => by
      have h4 := hEx _ (by omega) (Finset.mem_filter.1 hi).2
      rw [h2 i]
      exact h4
    refine ((hD.2 ϑ ⟨hϑ.1, by linarith [hϑ.2]⟩ hCε).2 _ p₀ hp0 hE).trans (ENNReal.ofReal_le_ofReal ?_)
    have h5 := num_bound (N := N) (J := J) hc hm0 (by linarith : 0 ≤ Cb) (by linarith : (0 : ℝ) ≤ L) hϑ.1 hcC hbig (by exact_mod_cast hN1.le)
    rw [hp₀]
    convert h5 using 4
    rw [hLb, pow_mul' (2 : ℝ) 2 b]; ring
  have hsub : {p | 3 * ϑ * J < (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ J + J ∧ ¬ Ex j ∧ labPair A ξ ω (V ω).1 (z j) j p ∈ T} : ℝ)} ⊆ ⋃ r ∈ Finset.range L,
      {p | 2 * ϑ * N ≤ (Set.ncard {k : Fin N | k ∈ Finset.univ.filter (fun k : Fin N => ¬ Ex (J + r + k * L)) ∧
        labPair A ξ ω (V ω).1 (z (J + r + k * L)) (J + r + k * L) p ∈ T} : ℝ)} := by
    intro p hp
    have h1 : (L : ℝ) * (2 * ϑ * N) ≤ 3 * ϑ * J := by
      have h2 : 2 * ((L : ℝ) * N) ≤ 3 * J := by exact_mod_cast hN2
      nlinarith [mul_le_mul_of_nonneg_left h2 hϑ.1.le]
    obtain ⟨r, hr, h2⟩ := exists_residue hL1 hN1 (fun j => ¬ Ex j ∧ labPair A ξ ω (V ω).1 (z j) j p ∈ T) (h1.trans_lt hp)
    refine mem_iUnion₂.2 ⟨r, Finset.mem_range.2 hr, ?_⟩
    simpa only [mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and] using h2
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun r _ => hres r).trans_eq ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end Den

variable {d : ℕ} [NeZero d]

/-- **Lemma 10.10** (`lem:labeldensity`), density of label events. -/
theorem label_event_density (hd : 3 ≤ d) (K : NoiseKernel d) :
    ∃ Cb : ℝ, 0 < Cb ∧ ∀ {ξ : ℝ}, 0 < ξ → charge K ξ ≤ 0 → ∀ {O : Type*} (A : ScaleData d O), IsScaleFamily K ξ A →
      ∀ b₀ : ℕ, IsBaseShift K b₀ → ∀ ε₁ ∈ Ioc (0 : ℝ) 1, ∀ ϑ ∈ Ioo (0 : ℝ) (1 / 2), ∀ b : ℕ, 12 ≤ b →
      Cb * √((b : ℝ) + b₀) / (ε₁ * ϑ) ≤ (2 : ℝ) ^ b →
      ∀ T T' : Set (∀ F : {F : Polycube d // (F : Set (Space d)) ⊆ annA}, LSCOn F.1.1 × LSCOn F.1.1),
      IsUniversallyMeasurable T' →
      (∀ D' E' : ExtMetric (Space d), IsLocallyRegular D' → IsLocallyRegular E' → ∀ g : Space d → ℝ, ContDiff ℝ 1 g →
        annPair (weylMet D' fun x => Real.exp (ξ * g x)) (weylMet E' fun x => Real.exp (ξ * g x)) ∈ T →
        starNorm g ≤ ENNReal.ofReal ε₁ → annPair D' E' ∈ T') →
      ∀ (V : ∀ ω, A.Field K ω) (ω : O), ∀ᵐ p ∂A.law ω, ∀ R : ℕ, ∀ᶠ J : ℕ in atTop, 2 * (b + b₀) ≤ J →
        (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧
          ENNReal.ofReal ((2 : ℝ) ^ (-((4 * ((d : ℝ) + 1) * ((b : ℝ) + b₀) + 1) / ϑ))) <
            A.law (A.shift^[j - b] ω) {p' | annPair
              (labelMet ξ (A.kD · (A.shift^[j - b] ω)) ((V (A.shift^[j - b] ω)).1.levels p') p'.2.1 0 b)
              (labelMet ξ (A.kE · (A.shift^[j - b] ω)) ((V (A.shift^[j - b] ω)).1.levels p') p'.2.2 0 b) ∈ T'}} : ℝ) ≤
          ϑ * J →
        ∀ x ∈ cbox (0 : Space d) R, (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧
          annPair (labelMet ξ (A.kD · ω) ((V ω).1.levels p) p.2.1 (centerAt j x) j)
            (labelMet ξ (A.kE · ω) ((V ω).1.levels p) p.2.2 (centerAt j x) j) ∈ T} : ℝ) ≤ 4 * ϑ * J := by
  obtain ⟨Cb, hCb, hfix⟩ := Den.fixed_centers hd K
  refine ⟨Cb, hCb, fun {ξ} hξ _ {O} A hA b₀ hb₀ ε₁ hε ϑ hϑ b hb hbig T T' hT h V ω => ?_⟩
  let Ex : ℕ → Prop := fun j => ENNReal.ofReal ((2 : ℝ) ^ (-((4 * ((d : ℝ) + 1) * ((b : ℝ) + b₀) + 1) / ϑ))) <
    A.law (A.shift^[j - b] ω) {p' | Den.labPair A ξ (A.shift^[j - b] ω) (V (A.shift^[j - b] ω)).1 0 b p' ∈ T'}
  let good : ℕ → Prop := fun J => 2 * (b + b₀) ≤ J ∧ (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ Ex j} : ℝ) ≤ ϑ * J
  refine ae_all_iff.2 fun R => ?_
  let bad : ℕ → Set (Triple d) := fun J => {p | good J ∧ ¬ ∀ x ∈ cbox (0 : Space d) R, (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧
    Den.labPair A ξ ω (V ω).1 (centerAt j x) j p ∈ T} : ℝ) ≤ 4 * ϑ * J}
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (2 : ℝ) ^ (12 * d) * ((R + 1 : ℕ) : ℝ) ^ d * ((b + b₀ : ℕ) * 3) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hbad : ∀ J, A.law ω (bad J) ≤ ENNReal.ofReal (C * (1 / 2) ^ J) := by
    intro J
    by_cases hg : good J
    swap
    · have : bad J = ∅ := eq_empty_iff_forall_notMem.2 fun p hp => hg hp.1
      rw [this, measure_empty]; exact zero_le
    have hsub : bad J ⊆ ⋃ v ∈ Cor.idxBox d (R + 1) (2 * J), {p | 3 * ϑ * J < (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ J + J ∧ ¬ Ex j ∧
        Den.labPair A ξ ω (V ω).1 (centerAt j (Cor.gpt (2 * J) v)) j p ∈ T} : ℝ)} := by
      intro p hp
      obtain ⟨x, hx, hxp⟩ : ∃ x ∈ cbox (0 : Space d) R, 4 * ϑ * J < (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧
          Den.labPair A ξ ω (V ω).1 (centerAt j x) j p ∈ T} : ℝ) := by simpa using hp.2
      refine mem_iUnion₂.2 ⟨Cor.idx (2 * J) x, Cor.idx_mem fun i => (hx i).trans (by push_cast; linarith), ?_⟩
      have hfin : ∀ q : ℕ → Prop, {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ q j}.Finite := fun q => (Set.finite_Icc J (2 * J)).subset fun j hj => ⟨hj.1, hj.2.1⟩
      have h1 : {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ Den.labPair A ξ ω (V ω).1 (centerAt j x) j p ∈ T} ⊆
          {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ Ex j} ∪ {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ Ex j ∧ Den.labPair A ξ ω (V ω).1 (centerAt j x) j p ∈ T} := by
        rintro j ⟨h1, h2, h3⟩
        by_cases h4 : Ex j
        · exact Or.inl ⟨h1, h2, h4⟩
        · exact Or.inr ⟨h1, h2, h4, h3⟩
      have h2 := (Set.ncard_le_ncard h1 ((hfin _).union (hfin _))).trans (Set.ncard_union_le _ _)
      have h3 := Nat.cast_le (α := ℝ) |>.2 h2
      rw [Nat.cast_add] at h3
      have h4 : 3 * ϑ * J < (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ Ex j ∧ Den.labPair A ξ ω (V ω).1 (centerAt j x) j p ∈ T} : ℝ) := by
        linarith [hg.2]
      refine h4.trans_eq ?_
      congr 2
      ext j
      simp only [mem_ofPred_eq]
      rw [← two_mul]
      refine and_congr_right fun _ => and_congr_right fun h5 => ?_
      rw [Cor.centerAt_gpt h5 x]
    have hone : ∀ v ∈ Cor.idxBox d (R + 1) (2 * J), A.law ω {p | 3 * ϑ * J < (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ J + J ∧ ¬ Ex j ∧
        Den.labPair A ξ ω (V ω).1 (centerAt j (Cor.gpt (2 * J) v)) j p ∈ T} : ℝ)} ≤ ENNReal.ofReal ((b + b₀ : ℕ) * (3 * (2 : ℝ) ^ (-(4 * ((d : ℝ) + 1) * J)))) := fun v _ =>
      hfix hξ A hA b₀ hb₀ ε₁ hε ϑ hϑ b hb hbig T T' hT h V ω J hg.1 Ex (fun j _ hj => not_lt.1 hj) (fun j => centerAt j (Cor.gpt (2 * J) v))
        (fun j => Sys.isDyadic_centerAt j _) (fun j j' h => by
          have h1 := centerAt_near_centerAt (Int.ofNat_lt.2 h) (Cor.gpt (2 * J) v)
          rwa [Int.cast_natCast] at h1)
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hone).trans ?_))
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow : (2 : ℝ) ^ (d * (2 * J)) * (2 : ℝ) ^ (-(4 * ((d : ℝ) + 1) * J)) ≤ (1 / 2 : ℝ) ^ J := by
      rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_natCast 2 J, ← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      push_cast
      have h1 : (0 : ℝ) ≤ d * J := by positivity
      have h2 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
      nlinarith
    calc ((Cor.idxBox d (R + 1) (2 * J)).card : ℝ) * ((b + b₀ : ℕ) * (3 * (2 : ℝ) ^ (-(4 * ((d : ℝ) + 1) * J))))
        ≤ ((2 : ℝ) ^ (12 * d) * ((R + 1 : ℕ) : ℝ) ^ d * 2 ^ (d * (2 * J))) * ((b + b₀ : ℕ) * (3 * (2 : ℝ) ^ (-(4 * ((d : ℝ) + 1) * J)))) := by
          gcongr; exact Cor.card_idxBox (Nat.succ_pos R) _
      _ = C * ((2 : ℝ) ^ (d * (2 * J)) * (2 : ℝ) ^ (-(4 * ((d : ℝ) + 1) * J))) := by rw [hC]; ring
      _ ≤ _ := by gcongr
  have hsum : ∑' J, A.law ω (bad J) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbad)
    exact ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left C).tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with p hp
  filter_upwards [hp] with J hJ h1 h2
  by_contra h3
  exact hJ ⟨⟨h1, h2⟩, h3⟩

end NonposCharge.Proofs
