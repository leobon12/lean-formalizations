import NonposCharge.Proofs.S10SysF

/-!
# Corollary 10.3 (`cor:certsystem`), part 8: a fixed sequence of centers

`fixed_centers`: Lemma 9.10 with the metrics of (S4) as `Y_j`, for each residue class modulo `L`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Sys

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {O : Type*}

/-- The event for the label `(z,j)`. -/
theorem label_pack (hd : 3 ≤ d) (hξ : 0 < ξ) {A : ScaleData d O} (hA : IsScaleFamily K ξ A) {q ε : ℝ} (hε : 0 < ε) {L b₁ : ℕ} (hL : 10 ≤ L) (hLb : L ≤ b₁)
    {p₀ : ℝ≥0∞} (h : ∀ (ω : O) (V : A.Field K ω) (b : ℕ),
      A.law ω {p | ¬ LabelCertified ξ q (A.kD · ω) (A.kE · ω) (V.1.levels p) p.2.1 p.2.2 L ⊤ 0 b} ≤ p₀)
    (ω : O) (V : A.Field K ω) {b j : ℕ} (hb : 1 ≤ b) (hbj : b ≤ j) {z : Space d} (hz : IsDyadic z) :
    ∃ Ev : Set (Triple d), DeterminedBy (A.law ω) (sigY ξ V.1 z j b₁ ⊔ Cor.sig V.1 (j - b) j z) Ev ∧ A.law ω Evᶜ ≤ p₀ ∧
      ∀ᵐ p ∂A.law ω, p ∈ Ev → starNorm (V.1.coarseIncr b z j p) ≤ ENNReal.ofReal ε →
        LabelCertified ξ q (A.kD · ω) (A.kE · ω) (V.1.levels p) p.2.1 p.2.2 (lam ξ (L * b₁ + ε) (lam ξ (L * b₁) L)) ⊤ z j := by
  obtain ⟨c, rfl⟩ : ∃ c, j = c + b := ⟨j - b, by omega⟩
  have hM : (0 : ℝ) ≤ L * b₁ := by positivity
  rw [Nat.add_sub_cancel]
  exact ⟨ev A ξ q (L * b₁) (lam ξ (L * b₁) L) ω V.1 c b b₁ z, ev_determined hA q _ _ ω V c b b₁ z, ev_prob hd hξ hA hL hLb h ω V c hb hz,
    ev_label hd hξ hA hM hε (hL.trans (le_lam hξ hM L)) ω V c b b₁ z⟩

/-- Pigeonhole: many bad levels in `[J₀, J₀+J]` give many bad levels in a residue class. -/
theorem exists_residue {L N J₀ J : ℕ} (hL : 1 ≤ L) (hN : J < L * N) (bad : ℕ → Prop) {a : ℝ}
    (h : L * a < (Set.ncard {j : ℕ | J₀ ≤ j ∧ j ≤ J₀ + J ∧ bad j} : ℝ)) :
    ∃ r < L, a ≤ (Set.ncard {k : Fin N | bad (J₀ + r + k * L)} : ℝ) := by
  classical
  by_contra hc
  push Not at hc
  have h1 : {j : ℕ | J₀ ≤ j ∧ j ≤ J₀ + J ∧ bad j} ⊆ ⋃ r ∈ Finset.range L, (fun k : Fin N => J₀ + r + k * L) '' {k : Fin N | bad (J₀ + r + k * L)} := by
    rintro j ⟨h1, h2, h3⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h1
    have e : J₀ + m % L + m / L * L = J₀ + m := by have := Nat.mod_add_div' m L; omega
    refine mem_iUnion₂.2 ⟨m % L, Finset.mem_range.2 (Nat.mod_lt _ hL), ⟨m / L, (Nat.div_lt_iff_lt_mul hL).2 ?_⟩, ?_, e⟩
    · rw [mul_comm]; omega
    · change bad (J₀ + m % L + m / L * L)
      rwa [e]
  have h2 : Set.ncard {j : ℕ | J₀ ≤ j ∧ j ≤ J₀ + J ∧ bad j} ≤ ∑ r ∈ Finset.range L, Set.ncard {k : Fin N | bad (J₀ + r + k * L)} := by
    refine (Set.ncard_le_ncard h1 ((Finset.range L).finite_toSet.biUnion fun _ _ => Set.toFinite _)).trans ?_
    refine (Finset.set_ncard_biUnion_le _ _).trans (Finset.sum_le_sum fun r _ => Set.ncard_image_le (Set.toFinite _))
  have h3 : (∑ r ∈ Finset.range L, (Set.ncard {k : Fin N | bad (J₀ + r + k * L)} : ℝ)) ≤ L * a := by
    refine (Finset.sum_le_sum fun r hr => (hc r (Finset.mem_range.1 hr)).le).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h4 := Nat.cast_le (α := ℝ) |>.2 h2
  rw [Nat.cast_sum] at h4
  linarith

/-- **Corollary 10.3** for one sequence of centers. -/
theorem fixed_centers (hd : 3 ≤ d) (hξ : 0 < ξ) (A : ScaleData d O) (hA : IsScaleFamily K ξ A) {ϑ B : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hB : 0 ≤ B) :
    ∃ (Λ L : ℕ), 1 ≤ L ∧ ∀ (ω : O) (V : A.Field K ω) (J₀ J : ℕ) (z : ℕ → Space d), (∀ j, IsDyadic (z j)) →
      (∀ j j' : ℕ, j < j' → z j' ∈ cbox (z j) ((2 : ℝ) ^ (-(8 : ℝ)) * (2 : ℝ) ^ (-(j : ℝ)))) → L ≤ J → J ≤ J₀ →
        A.law ω {p | ϑ * J < (Set.ncard {j : ℕ | J₀ ≤ j ∧ j ≤ J₀ + J ∧
          ¬ LabelCertified ξ (charge K ξ) (A.kD · ω) (A.kE · ω) (V.1.levels p) p.2.1 p.2.2 Λ ⊤ (z j) j} : ℝ)} ≤
            ENNReal.ofReal (L * (3 * (2 : ℝ) ^ (-(B * J)))) := by
  obtain ⟨R, hR⟩ := exists_isKernelRadius K
  obtain ⟨b₀, hb₀⟩ := exists_isBaseShift K hR
  obtain ⟨c, C, hc, hC, hden⟩ := label_density.{0} hd K
  obtain ⟨L, hL⟩ : ∃ L, L = b₀ + 12 := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by omega
  have hL0 : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = ϑ / 4 := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hTdef]; linarith [hϑ.1]
  have hT1 : T < 1 := by rw [hTdef]; linarith [hϑ.2]
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = 1 + C / T + 2 * L * B / (c * T ^ 2) := ⟨_, rfl⟩
  have e1 : 0 < C / T := by positivity
  have e2 : 0 ≤ 2 * L * B / (c * T ^ 2) := by positivity
  have hε1 : 1 ≤ ε := by linarith
  have hε0 : 0 < ε := by linarith
  obtain ⟨p, hpdef⟩ : ∃ p : ℝ, p = (2 : ℝ) ^ (-((1 + 2 * L * B) / T)) := ⟨_, rfl⟩
  have hp : 0 < p := by rw [hpdef]; exact Real.rpow_pos_of_pos two_pos _
  obtain ⟨L₀, hL₀⟩ := hA.certified p hp
  obtain ⟨L₂, hL₂⟩ : ∃ L₂, L₂ = max L₀ 10 := ⟨_, rfl⟩
  have hgood : ∀ (ω : O) (V : A.Field K ω) (b : ℕ), A.law ω {p | ¬ LabelCertified ξ (charge K ξ) (A.kD · ω) (A.kE · ω) (V.1.levels p) p.2.1 p.2.2 L₂ ⊤ 0 b} ≤
      ENNReal.ofReal p := fun ω V b => (measure_mono (ofPred_subset_ofPred.2 fun p hn h => hn (Certified.mono h (by rw [hL₂]; exact le_max_left _ _)))).trans (hL₀ ω V b)
  obtain ⟨b₁, hb₁⟩ : ∃ b₁, b₁ = max b₀ L₂ := ⟨_, rfl⟩
  refine ⟨lam ξ (L₂ * b₁ + ε) (lam ξ (L₂ * b₁) L₂), L, hL1, fun ω V J₀ J z hzd hz hJ hJ₀ => ?_⟩
  have := hA.isProbabilityMeasure ω
  obtain ⟨N, hNdef⟩ : ∃ N, N = J / L + 1 := ⟨_, rfl⟩
  have hN1 : J < L * N := by rw [hNdef]; exact Nat.lt_mul_div_succ _ hL1
  have hN2 : L * N ≤ 2 * J := by rw [hNdef, mul_add, mul_one]; have := Nat.mul_div_le J L; omega
  let cert : Triple d → ℕ → Prop := fun p j => LabelCertified ξ (charge K ξ) (A.kD · ω) (A.kE · ω) (V.1.levels p) p.2.1 p.2.2
    (lam ξ (L₂ * b₁ + ε) (lam ξ (L₂ * b₁) L₂)) ⊤ (z j) j
  have hres : ∀ r : ℕ, A.law ω {p | 2 * T * N ≤ (Set.ncard {k : Fin N | k ∈ (Finset.univ : Finset (Fin N)) ∧ ¬ cert p (J₀ + r + k * L)} : ℝ)} ≤
      ENNReal.ofReal (3 * (2 : ℝ) ^ (-(B * J))) := by
    intro r
    have hz' : ∀ i i' : Fin N, i < i' → z (J₀ + r + i' * L) ∈ cbox (z (J₀ + r + i * L))
        ((2 : ℝ) ^ (-(8 : ℝ)) * (2 : ℝ) ^ (-((J₀ + r + i * L : ℕ) : ℝ))) := fun i i' h =>
      hz _ _ (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (Fin.lt_def.1 h) hL1) _)
    choose Ev h1 h2 h3 using fun i : Fin N => label_pack hd hξ hA hε0 (hL₂ ▸ le_max_right _ _) (hb₁ ▸ le_max_right _ _ : L₂ ≤ b₁) hgood ω V
      (b := L - b₀) (j := J₀ + r + i * L) (by omega) (by omega) (hzd _)
    have hind := indep_labels hA ω V (b₁ := b₁) (J₁ := J₀ + r) (N := N) hb₀ (hb₁ ▸ le_max_left _ _) hL.ge (fun i => z (J₀ + r + i * L)) hz'
    have hD := hden b₀ hb₀ L hL.ge (J₀ + r) N (by omega) (fun i => z (J₀ + r + i * L)) hz' V.1
      (fun i => sigY ξ V.1 (z (J₀ + r + i * L)) (J₀ + r + i * L) b₁) (fun i => wnsComplete_le _ _) hind ε hε0
      (fun i => {p | ¬ cert p (J₀ + r + i * L)}) (fun i => (Ev i)ᶜ) (fun i => by
        obtain ⟨B', hB', hBe⟩ := h1 i
        rw [sup_assoc]
        exact ⟨B'ᶜ, @MeasurableSet.compl _ _ (_) hB', hBe.compl⟩) (fun i => by
        filter_upwards [h3 i] with p hp h4 h5 h6
        exact h4 (hp h6 h5))
    have hCε : C ≤ ε * T * (2 : ℝ) ^ (L - b₀) := by
      have h1 : C / T ≤ ε := by linarith
      have h2 : C ≤ ε * T := (div_le_iff₀ hT0).1 h1
      exact h2.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two))
    refine ((hD.2 T ⟨hT0, hT1⟩ hCε).2 Finset.univ p hp.le fun i _ => h2 i).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hpdef]
    exact Cor.num_bound hc hT0 hB (one_le_pow₀ one_le_two) hε1 (by linarith) (by rw [mul_assoc]; omega)
  have hsub : {p | ϑ * J < (Set.ncard {j : ℕ | J₀ ≤ j ∧ j ≤ J₀ + J ∧ ¬ cert p j} : ℝ)} ⊆ ⋃ r ∈ Finset.range L,
      {p | 2 * T * N ≤ (Set.ncard {k : Fin N | k ∈ (Finset.univ : Finset (Fin N)) ∧ ¬ cert p (J₀ + r + k * L)} : ℝ)} := by
    intro p hp
    have h1 : (L : ℝ) * (2 * T * N) ≤ ϑ * J := by
      have h2 : (L : ℝ) * N ≤ 2 * J := by exact_mod_cast hN2
      rw [hTdef]
      nlinarith [mul_le_mul_of_nonneg_left h2 hϑ.1.le]
    obtain ⟨r, hr, h2⟩ := exists_residue hL1 hN1 (fun j => ¬ cert p j) (h1.trans_lt hp)
    refine mem_iUnion₂.2 ⟨r, Finset.mem_range.2 hr, ?_⟩
    simpa only [mem_ofPred_eq, Finset.mem_univ, true_and] using h2
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun r _ => hres r).trans_eq ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end NonposCharge.Proofs.Sys
