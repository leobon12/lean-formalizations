import NonposCharge.Proofs.S09CorEvt
import NonposCharge.Proofs.S09Den

/-!
# Corollary 9.12 (`cor:certapprox`), part 5: a fixed sequence of centers

`fixed_centers`: Lemma 9.10 with trivial `Y_j`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Cor

universe u

/-- The choice of `p` and `ε`; `T = ϑ'`, `w = 2^{2b}`. -/
theorem num_bound {c ε T B w : ℝ} {L N J : ℕ} (hc : 0 < c) (hT : 0 < T) (hB : 0 ≤ B) (hw : 1 ≤ w) (hε1 : 1 ≤ ε)
    (hε : 2 * L * B / (c * T ^ 2) ≤ ε) (hN : J ≤ 2 * L * N) :
    (2 : ℝ) ^ N * ((2 : ℝ) ^ (-((1 + 2 * L * B) / T))) ^ (T * N) + 2 * Real.exp (-c * ε ^ 2 * T ^ 2 * w * N) ≤
      3 * (2 : ℝ) ^ (-(B * J)) := by
  have hN' : (J : ℝ) ≤ 2 * L * N := by exact_mod_cast hN
  have hBJ : B * J ≤ 2 * L * B * N := by nlinarith
  have hBJ0 : 0 ≤ B * J := by positivity
  have h1 : (2 : ℝ) ^ N * ((2 : ℝ) ^ (-((1 + 2 * L * B) / T))) ^ (T * N) ≤ (2 : ℝ) ^ (-(B * J)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have : -((1 + 2 * L * B) / T) * (T * N) = -((1 + 2 * L * B) * N) := by field_simp
    rw [this]; linarith
  have h2 : Real.exp (-c * ε ^ 2 * T ^ 2 * w * N) ≤ (2 : ℝ) ^ (-(B * J)) := by
    rw [Real.rpow_def_of_pos two_pos]
    refine Real.exp_le_exp.2 ?_
    have h3 : 2 * L * B ≤ ε * (c * T ^ 2) := (div_le_iff₀ (by positivity)).1 hε
    have h4 : ε * (c * T ^ 2) ≤ c * ε ^ 2 * T ^ 2 * w := by
      have h5 : ε ≤ ε ^ 2 * w := by nlinarith [mul_nonneg (sq_nonneg ε) (sub_nonneg.2 hw)]
      calc ε * (c * T ^ 2) ≤ (ε ^ 2 * w) * (c * T ^ 2) := by gcongr
        _ = _ := by ring
    have h6 : B * J ≤ c * ε ^ 2 * T ^ 2 * w * N :=
      hBJ.trans (mul_le_mul_of_nonneg_right (h3.trans h4) (Nat.cast_nonneg N))
    have h7 : Real.log 2 * (B * J) ≤ B * J := mul_le_of_le_one_left hBJ0 (by linarith [Real.log_two_lt_d9])
    linarith
  linarith

/-- `[J,2J] ∩ Lℤ = {La, La + L, …, La + (N-1)L}`. -/
theorem levels_ap {L J : ℕ} (hL : 1 ≤ L) (hJ : 2 * L ≤ J) : ∃ a N : ℕ, J ≤ L * a ∧ J ≤ 2 * L * N ∧ L * N ≤ 2 * J ∧
    (∀ i < N, L * a + i * L ≤ 2 * J) ∧ ∀ j, J ≤ j → j ≤ 2 * J → L ∣ j → ∃ i < N, j = L * a + i * L := by
  obtain ⟨a, ha⟩ : ∃ a, a = (J + L - 1) / L := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = 2 * J / L := ⟨_, rfl⟩
  have a1 : L * a ≤ J + L - 1 := by rw [ha]; exact Nat.mul_div_le _ _
  have a2 : J + L - 1 < L * a + L := by rw [ha]; exact Nat.lt_mul_div_succ _ hL
  have e1 : L * e ≤ 2 * J := by rw [he]; exact Nat.mul_div_le _ _
  have e2 : 2 * J < L * e + L := by rw [he]; exact Nat.lt_mul_div_succ _ hL
  have hae : a ≤ e := by
    refine Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a := L) ?_)
    rw [Nat.mul_succ]; omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hae
  rw [mul_add] at e1 e2
  refine ⟨a, m + 1, by omega, ?_, ?_, fun i hi => ?_, fun j h1 h2 h3 => ?_⟩
  · rw [mul_assoc, mul_add]; omega
  · rw [mul_add]; omega
  · have h : i * L ≤ L * m := by rw [mul_comm]; exact Nat.mul_le_mul_left L (Nat.lt_succ_iff.1 hi)
    omega
  · obtain ⟨k, rfl⟩ := h3
    have h4 : a ≤ k := by
      refine Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a := L) ?_)
      rw [Nat.mul_succ]; omega
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h4
    rw [mul_add] at h2
    refine ⟨i, Nat.lt_of_mul_lt_mul_left (a := L) ?_, by ring⟩
    rw [mul_add]; omega

/-- The sets `N_j` are pairwise disjoint. -/
theorem disjoint_labelRegions {d b₀ L J₁ N : ℕ} {z : Fin N → Space d} (hL : b₀ + 12 ≤ L)
    (hz : ∀ i i' : Fin N, i < i' → z i' ∈ cbox (z i) ((2 : ℝ) ^ (-(8 : ℝ)) * (2 : ℝ) ^ (-((J₁ + i * L : ℕ) : ℝ))))
    {i i' : Fin N} (h : i < i') : Disjoint (labelRegion b₀ (z i) (J₁ + i * L)) (labelRegion b₀ (z i') (J₁ + i' * L)) := by
  refine Set.disjoint_left.2 fun p hp hp' => hp.2.2 fun k => ?_
  have h1 : |p.2 k - z i' k| < _ := hp'.2.1 k
  have h2 : |z i' k - z i k| ≤ _ := hz i i' h k
  have h3 := abs_sub_le (p.2 k) (z i' k) (z i k)
  set a := (2 : ℝ) ^ (-((J₁ + i * L : ℕ) : ℝ)) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos two_pos _
  have e1 : (2 : ℝ) ^ (-((J₁ + i' * L : ℕ) : ℝ)) ≤ a * (1 / 4096) := by
    have h4 : (i + 1 : ℕ) * L ≤ i' * L := Nat.mul_le_mul_right _ (Fin.lt_def.1 h)
    rw [add_mul, one_mul] at h4
    have h5 : J₁ + i * L + 12 ≤ J₁ + i' * L := by omega
    have h6 : ((J₁ + i * L : ℕ) : ℝ) + 12 ≤ ((J₁ + i' * L : ℕ) : ℝ) := by exact_mod_cast h5
    calc (2 : ℝ) ^ (-((J₁ + i' * L : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-((J₁ + i * L : ℕ) : ℝ) - (12 : ℕ)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast at h6 ⊢; linarith)
      _ = _ := by rw [two_rpow_add_nat]; norm_num [ha]
  have n8 : (2 : ℝ) ^ (-(8 : ℝ)) = 1 / 256 := by
    rw [Real.rpow_neg two_pos.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have n5 : (2 : ℝ) ^ (-(5 : ℝ)) = 1 / 32 := by
    rw [Real.rpow_neg two_pos.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  rw [n8] at h2
  rw [n5]
  linarith

variable {d : ℕ} [NeZero d]

/-- **Corollary 9.12** for one sequence of centers. -/
theorem fixed_centers (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) :
    ∃ Ls : ℕ, 1 ≤ Ls ∧ ∀ L : ℕ, Ls ≤ L → ∀ ϑ ∈ Ioo (0 : ℝ) 1, ∀ B : ℝ, 0 ≤ B → ∃ Λ : ℕ,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (J : ℕ) (t : ℝ≥0) (z : ℕ → Space d),
        (∀ j j' : ℕ, j < j' → z j' ∈ cbox (z j) ((2 : ℝ) ^ (-(8 : ℝ)) * (2 : ℝ) ^ (-(j : ℝ)))) → 2 * L ≤ J →
        ((2 * J + Λ : ℕ) : ℝ≥0) ≤ t →
        P {ω | ϑ * J < (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ L ∣ j ∧
          ¬ LabelCertified ξ (charge K ξ) (S.kap ξ t) (S.kap ξ t) (S.levels ω) (S.dMet ξ t ω) (S.dMet ξ t ω) Λ
            ((⌊t⌋₊ - j : ℕ) : ℕ∞) (z j) j} : ℝ)} ≤ ENNReal.ofReal (3 * (2 : ℝ) ^ (-(B * J))) := by
  obtain ⟨R, hR⟩ := exists_isKernelRadius K
  obtain ⟨b₀, hb₀⟩ := exists_isBaseShift K hR
  obtain ⟨c, C, hc, hC, hden⟩ := label_density.{u} hd K
  refine ⟨b₀ + 12, by omega, fun L hL ϑ hϑ B hB => ?_⟩
  have hL1 : 1 ≤ L := by omega
  have hL0 : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = min (1 / 2) (ϑ * L / 4) := ⟨_, rfl⟩
  have hϑL : 0 < ϑ * L / 4 := by have := hϑ.1; positivity
  have hT0 : 0 < T := by rw [hTdef]; exact lt_min (by norm_num) hϑL
  have hT1 : T < 1 := by rw [hTdef]; exact (min_le_left _ _).trans_lt (by norm_num)
  have hTϑ : T ≤ ϑ * L / 4 := by rw [hTdef]; exact min_le_right _ _
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = 1 + C / T + 2 * L * B / (c * T ^ 2) := ⟨_, rfl⟩
  have e1 : 0 < C / T := by positivity
  have e2 : 0 ≤ 2 * L * B / (c * T ^ 2) := by positivity
  have hε1 : 1 ≤ ε := by linarith
  obtain ⟨p, hpdef⟩ : ∃ p : ℝ, p = (2 : ℝ) ^ (-((1 + 2 * L * B) / T)) := ⟨_, rfl⟩
  have hp : p ∈ Ioo (0 : ℝ) 1 := by
    rw [hpdef]
    exact ⟨Real.rpow_pos_of_pos two_pos _, Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 (by positivity))⟩
  obtain ⟨L₀, hgood⟩ := good_prob.{u} hd K hξ hq hp
  refine ⟨lam' ξ ε L₀, fun {Ω mΩ P} S J t z hz hJ ht => ?_⟩
  have := S.isProbabilityMeasure
  have hL₀ := le_lam' hξ (by linarith : 0 < ε) L₀
  obtain ⟨a, N, hJa, hN1, hN2, hle, hex⟩ := levels_ap hL1 hJ
  have hjt : ∀ i : Fin N, ((L * a + i * L + L₀ : ℕ) : ℝ≥0) ≤ t := fun i =>
    (Nat.cast_le.2 (add_le_add (hle i i.2) hL₀)).trans ht
  have hjt' : ∀ i : Fin N, ((L * a + i * L : ℕ) : ℝ≥0) ≤ t := fun i => (Nat.cast_le.2 (Nat.le_add_right _ _)).trans (hjt i)
  choose A hAm hAg hA using fun i : Fin N => exists_event S ξ (Nat.sub_le (L * a + i * L) (L - b₀)) (z (L * a + i * L)) t L₀
  have hz' : ∀ i i' : Fin N, i < i' → z (L * a + i' * L) ∈ cbox (z (L * a + i * L))
      ((2 : ℝ) ^ (-(8 : ℝ)) * (2 : ℝ) ^ (-((L * a + i * L : ℕ) : ℝ))) := fun i i' h =>
    hz _ _ (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (Fin.lt_def.1 h) hL1) _)
  let Bd : Fin N → Set Ω := fun i => {ω | ¬ LabelCertified ξ (charge K ξ) (S.kap ξ t) (S.kap ξ t) (S.levels ω) (S.dMet ξ t ω)
    (S.dMet ξ t ω) (lam' ξ ε L₀) ((⌊t⌋₊ - (L * a + i * L) : ℕ) : ℕ∞) (z (L * a + i * L)) (L * a + i * L)}
  have hind : iIndep (fun o : Option (Fin N) => o.elim
      (noiseBlockSigma P S.W ((Ioi (0 : ℝ) ×ˢ univ) \ ⋃ i : Fin N, labelRegion b₀ (z (L * a + i * L)) (L * a + i * L)))
      fun i => noiseBlockSigma P S.W (labelRegion b₀ (z (L * a + i * L)) (L * a + i * L)) ⊔ (⊥ : MeasurableSpace Ω)) P := by
    have h := iIndep_noiseBlockSigma S.whiteNoise (fun o : Option (Fin N) => o.elim
      ((Ioi (0 : ℝ) ×ˢ univ) \ ⋃ i : Fin N, labelRegion b₀ (z (L * a + i * L)) (L * a + i * L))
      fun i => labelRegion b₀ (z (L * a + i * L)) (L * a + i * L)) ?_
    · convert h using 2 with o
      cases o with
      | none => rfl
      | some i => simp only [Option.elim, sup_bot_eq]
    · have hU : ∀ i : Fin N, Disjoint ((Ioi (0 : ℝ) ×ˢ (univ : Set (Space d))) \ ⋃ i : Fin N, labelRegion b₀ (z (L * a + i * L)) (L * a + i * L))
          (labelRegion b₀ (z (L * a + i * L)) (L * a + i * L)) := fun i =>
        Set.disjoint_left.2 fun x hx hx' => hx.2 (mem_iUnion.2 ⟨i, hx'⟩)
      rintro (_ | i) (_ | i') hne
      · exact absurd rfl hne
      · exact hU i'
      · exact (hU i).symm
      · have hii : i ≠ i' := fun h => hne (by rw [h])
        rcases lt_or_gt_of_ne hii with h | h
        · exact disjoint_labelRegions hL hz' h
        · exact (disjoint_labelRegions hL hz' h).symm
  have hD := hden b₀ hb₀ L hL (L * a) N (by omega) (fun i => z (L * a + i * L)) hz' S (fun _ => ⊥) (fun _ => bot_le) hind ε (by linarith)
    Bd (fun i => (A i)ᶜ) (fun i => ⟨(A i)ᶜ, by
      rw [bot_sup_eq]
      exact @MeasurableSet.compl _ _ (sig S _ _ _) (hAm i), EventuallyEq.rfl⟩)
    (fun i => by
      filter_upwards [label_certified hd S hξ (by linarith : 0 < ε) (L - b₀) (L * a + i * L) (z (L * a + i * L)) t L₀ (hjt' i) (hA i)] with ω hω h1 h2 h3
      exact h1 (hω h3 h2))
  have hCε : C ≤ ε * T * (2 : ℝ) ^ (L - b₀) := by
    have h1 : C / T ≤ ε := by linarith
    have h2 : C ≤ ε * T := (div_le_iff₀ hT0).1 h1
    exact h2.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two))
  have hfin := (hD.2 T ⟨hT0, hT1⟩ hCε).2 Finset.univ p hp.1.le fun i _ =>
    (measure_mono (compl_subset_compl.2 (hAg i))).trans (hgood S (b := L - b₀) (Nat.sub_le _ _) (by omega) (z (L * a + i * L)) t (hjt i))
  refine (measure_mono fun ω hω => ?_).trans (hfin.trans (ENNReal.ofReal_le_ofReal ?_))
  · rw [mem_ofPred_eq] at hω ⊢
    have h1 : 2 * T * N ≤ ϑ * J := by
      have h2 : (L : ℝ) * N ≤ 2 * J := by exact_mod_cast hN2
      have h3 : 2 * T * N ≤ 2 * (ϑ * L / 4) * N := by gcongr
      nlinarith [mul_le_mul_of_nonneg_left h2 hϑ.1.le]
    refine h1.trans (hω.le.trans (Nat.cast_le.2 ?_))
    refine le_trans (Set.ncard_le_ncard (t := (fun i : Fin N => L * a + i * L) '' {i : Fin N | i ∈ Finset.univ ∧ ω ∈ Bd i}) ?_ (Set.toFinite _))
      (Set.ncard_image_le (Set.toFinite _))
    rintro j ⟨h2, h3, h4, h5⟩
    obtain ⟨i, hi, rfl⟩ := hex j h2 h3 h4
    exact ⟨⟨i, hi⟩, ⟨Finset.mem_univ _, h5⟩, rfl⟩
  · rw [hpdef]
    exact num_bound hc hT0 hB (one_le_pow₀ one_le_two) hε1 (by linarith) hN1

end NonposCharge.Proofs.Cor
