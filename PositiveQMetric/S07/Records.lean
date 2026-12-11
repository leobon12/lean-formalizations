import PositiveQMetric.S07.Ratios
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Simultaneous records for literal envelopes

SV-07.13, Proposition 7.4 and (7.6), paper text lines 1613–1624.
This deterministic helper explicitly consumes the two comparisons to be
proved in SV-07.11–12. It supplies no missing probabilistic comparison.
-/

noncomputable section
open Filter Topology Set

namespace PositiveQMetric

private theorem recordRatio_attained {A C : ℕ → ℝ} {n : ℕ}
    (hn : 1 < recordRatio A C n) :
    ∃ j ≤ n, recordRatio A C j = A j / C j ∧ recordRatio A C n = recordRatio A C j := by
  have hmax : recordRatio A C n =
      (Finset.range (n + 1)).sup' (by simp) (fun j => A j / C j) :=
    max_eq_right (by
      unfold recordRatio at hn
      exact (lt_max_iff.mp hn).resolve_left (lt_irrefl 1) |>.le)
  obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup'
    (s := Finset.range (n + 1)) (by simp) (fun j => A j / C j)
  have hjn : j ≤ n := by simpa using hj
  have heq : recordRatio A C n = A j / C j := hmax.trans hjeq
  have hrec : recordRatio A C j = A j / C j := le_antisymm
    ((recordRatio_monotone A C hjn).trans_eq heq) (ratio_le_recordRatio A C (le_refl j))
  exact ⟨j, hjn, hrec, heq.trans hrec.symm⟩

/-- Records arbitrarily far out follow from unboundedness of the running maximum. -/
private theorem exists_actual_record {A C : ℕ → ℝ}
    (hunbdd : ¬ BddAbove (range (recordRatio A C))) (N : ℕ) :
    ∃ n > N, recordRatio A C n = A n / C n ∧ 1 < recordRatio A C n := by
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := not_bddAbove_iff.mp hunbdd (recordRatio A C N)
  have hk1 : 1 < recordRatio A C k := (one_le_recordRatio A C N).trans_lt hk
  obtain ⟨n, _, hn, hkn⟩ := recordRatio_attained hk1
  have hNn : N < n := by
    by_contra h
    have hle := recordRatio_monotone A C (show n ≤ N by omega)
    rw [hkn] at hk
    exact (not_lt_of_ge hle) hk
  exact ⟨n, hNn, hn, by rw [← hkn]; exact hk1⟩

/-- A record lies a bounded number of cutoffs after any minimizing contact. -/
private theorem record_contact_gap {A c : ℕ → ℝ} (hc : ∀ n, 0 < c n)
    {a γ K : ℝ} (hγ : 0 < γ) (hK : 0 < K)
    (hupper : ∀ j m : ℕ, A (j + m) ≤
      K * combinedEnvelope A (crossingEnvelope c a) j * pow2 (-(a + γ) * m)) :
    ∃ M : ℕ, ∀ {n j : ℕ},
      recordRatio A (crossingEnvelope c a) n = A n / crossingEnvelope c a n →
      j ≤ n → crossingEnvelope c a n = c j * pow2 (-a * (n - j : ℕ)) → n - j ≤ M := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.log K / (γ * Real.log 2))
  refine ⟨M, fun {n j} hrec hj hmin => ?_⟩
  let C := crossingEnvelope c a
  let R := recordRatio A C
  have hCj : 0 < C j := crossingEnvelope_pos hc a j
  have hCn : 0 < C n := crossingEnvelope_pos hc a n
  have hRn : 0 < R n := recordRatio_pos A C n
  have hcontact := minimizing_index_is_contact hj hmin
  have hfactor : C n = C j * pow2 (-a * (n - j : ℕ)) :=
    minimizing_index_factorization hj hmin
  have hAr : A n = R n * C n := ((eq_div_iff hCn.ne').mp hrec).symm
  have hup := hupper j (n - j)
  rw [Nat.add_sub_of_le hj] at hup
  have hp : pow2 (-(a + γ) * (n - j : ℕ)) =
      pow2 (-a * (n - j : ℕ)) * pow2 (-γ * (n - j : ℕ)) := by
    rw [← pow2_add]
    congr 1
    ring
  have hrecineq : R n ≤ K * R j * pow2 (-γ * (n - j : ℕ)) := by
    apply (mul_le_mul_iff_left₀ hCn).mp
    calc
      R n * C n = A n := hAr.symm
      _ ≤ K * combinedEnvelope A C j * pow2 (-(a + γ) * (n - j : ℕ)) := hup
      _ = (K * R j * pow2 (-γ * (n - j : ℕ))) * C n := by
        rw [hfactor, hp]
        unfold combinedEnvelope
        dsimp [R]
        ring
  have hRjn : R j ≤ R n := recordRatio_monotone A C hj
  have hrecineq' : R n ≤ (K * pow2 (-γ * (n - j : ℕ))) * R n := by
    calc
      R n ≤ K * R j * pow2 (-γ * (n - j : ℕ)) := hrecineq
      _ ≤ (K * pow2 (-γ * (n - j : ℕ))) * R n := by
        nlinarith [mul_le_mul_of_nonneg_left hRjn
          (mul_pos hK (pow2_pos (-γ * (n - j : ℕ)))).le]
  have hfactor1 : 1 ≤ K * pow2 (-γ * (n - j : ℕ)) := by nlinarith
  have hlog := Real.log_le_log zero_lt_one hfactor1
  rw [Real.log_one, Real.log_mul hK.ne' (pow2_pos _).ne', pow2,
    Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
  have hM' : Real.log K < (M : ℝ) * (γ * Real.log 2) :=
    (div_lt_iff₀ (mul_pos hγ hlog2)).mp hM
  have hd : ((n - j : ℕ) : ℝ) < M := by
    by_contra h
    have hh := mul_le_mul_of_nonneg_right (le_of_not_gt h) (mul_pos hγ hlog2).le
    nlinarith
  exact (Nat.cast_lt.mp hd).le

/-- The purely deterministic simultaneous-record theorem. Its comparison
premises are precisely the outputs of SV-07.11 and SV-07.12, rather than
standing assumptions on a random metric. -/
theorem simultaneous_records_of_comparisons {A c : ℕ → ℝ}
    (hA : ∀ n, 0 < A n) (hc : ∀ n, 0 < c n) {a γ K : ℝ}
    (hγ : 0 < γ) (hK : 0 < K)
    (hupper : ∀ j m : ℕ, A (j + m) ≤
      K * combinedEnvelope A (crossingEnvelope c a) j * pow2 (-(a + γ) * m))
    (hbounded : ∀ M : ℕ, ∃ H : ℝ, 1 ≤ H ∧
      ∀ j m : ℕ, m ≤ M → A (j + m) ≤ H * A j)
    (hunbdd : ¬ BddAbove (range (recordRatio A (crossingEnvelope c a)))) :
    ∃ cstar : ℝ, 0 < cstar ∧ ∃ ns : ℕ → ℕ, StrictMono ns ∧
      Tendsto (fun i => recordRatio A (crossingEnvelope c a) (ns i)) atTop atTop ∧
      ∀ i, crossingEnvelope c a (ns i) = c (ns i) ∧
        cstar ≤ A (ns i) / combinedEnvelope A (crossingEnvelope c a) (ns i) ∧
        A (ns i) / combinedEnvelope A (crossingEnvelope c a) (ns i) ≤ 1 := by
  let C := crossingEnvelope c a
  let R := recordRatio A C
  let B := combinedEnvelope A C
  have hC : ∀ n, 0 < C n := crossingEnvelope_pos hc a
  have hR : ∀ n, 0 < R n := recordRatio_pos A C
  have hB : ∀ n, 0 < B n := combinedEnvelope_pos hC
  obtain ⟨M, hM⟩ := record_contact_gap hc hγ hK hupper
  obtain ⟨H, hH, hboundedH⟩ := hbounded M
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  let cstar := pow2 (-|a| * M) / H
  have hstar : 0 < cstar := div_pos (pow2_pos _) hH0
  have hgood : ∀ N : ℕ, ∃ j > N, C j = c j ∧ cstar ≤ A j / B j ∧ A j / B j ≤ 1 := by
    intro N
    obtain ⟨n, hn, hrec, _⟩ := exists_actual_record hunbdd (N + M)
    obtain ⟨j, hj, hmin⟩ := crossingEnvelope_attained c a n
    have hdM := hM hrec hj hmin
    have hjN : N < j := by omega
    have hcontact : C j = c j := minimizing_index_is_contact hj hmin
    have hfactor : C n = C j * pow2 (-a * (n - j : ℕ)) :=
      minimizing_index_factorization hj hmin
    have hAr : A n = R n * C n := ((eq_div_iff (hC n).ne').mp hrec).symm
    have hba : A n ≤ H * A j := by
      simpa only [Nat.add_sub_of_le hj] using hboundedH j (n - j) hdM
    have hp : pow2 (-|a| * M) ≤ pow2 (-a * (n - j : ℕ)) := by
      apply pow2_mono
      have hd : ((n - j : ℕ) : ℝ) ≤ M := Nat.cast_le.mpr hdM
      have hd0 : (0 : ℝ) ≤ (n - j : ℕ) := Nat.cast_nonneg _
      nlinarith [le_abs_self a, neg_le_abs a,
        mul_le_mul_of_nonneg_left hd (abs_nonneg a),
        mul_le_mul_of_nonneg_right (le_abs_self a) hd0]
    have hBAn : cstar * B j ≤ A j := by
      have hRjn : R j ≤ R n := recordRatio_monotone A C hj
      have h1 : R j * C j * pow2 (-|a| * M) ≤ R n * C n := by
        rw [hfactor]
        calc
          R j * C j * pow2 (-|a| * M) ≤ R n * C j * pow2 (-a * (n - j : ℕ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hRjn (hC j).le) hp
              (pow2_pos _).le (mul_nonneg (hR n).le (hC j).le)
          _ = _ := by ring
      rw [← hAr] at h1
      have h2 : R j * C j * pow2 (-|a| * M) ≤ H * A j := h1.trans hba
      have hquot : (R j * C j * pow2 (-|a| * M)) / H ≤ A j :=
        (div_le_iff₀ hH0).mpr (by simpa [mul_comm] using h2)
      convert hquot using 1
      dsimp [cstar, B, combinedEnvelope, R]
      ring
    refine ⟨j, hjN, hcontact, (le_div_iff₀ (hB j)).mpr hBAn, ?_⟩
    exact (div_le_one (hB j)).mpr (pointMoment_le_combinedEnvelope hC j)
  obtain ⟨ns, hns, hnsprop⟩ := Nat.exists_strictMono_subsequence hgood
  refine ⟨cstar, hstar, ns, hns, ?_, hnsprop⟩
  exact (tendsto_atTop_atTop_of_monotone' (recordRatio_monotone A C) hunbdd).comp
    hns.tendsto_atTop

end PositiveQMetric
