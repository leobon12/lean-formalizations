import NonposCharge.Defs.S16
import NonposCharge.Proofs.S09LocB

/-!
# Lemma 16.26 (`lem:escdet`): from the chain to a curve

The paths `P_n` are taken with speed at most 1 on `[0, l_n]` and run through one after the other on `[0, L)`, `L = ∑ l_n < ∞`. The curve is
1-Lipschitz for `D`, so continuity and the bound for the length need no gluing of continuous functions.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- Countably many unit speed paths `P n` on `[0, l n]` from `y n` to `y (n+1)`, `∑ l n = L < ∞`, give one 1-Lipschitz path on `[0, L)`;
from the time `∑_{i<k} l i` on it is in the images of the `P n`, `n ≥ k`. -/
theorem exists_concat (D : ExtMetric (Space d)) {y : ℕ → Space d} {P : ℕ → ℝ → Space d} {l : ℕ → ℝ} (hl : ∀ n, 0 ≤ l n) (hs : Summable l)
    (h0 : ∀ n, P n 0 = y n) (h1 : ∀ n, P n (l n) = y (n + 1))
    (hP : ∀ n, ∀ s ∈ Icc 0 (l n), ∀ s' ∈ Icc 0 (l n), D (P n s, P n s') ≤ ENNReal.ofReal |s - s'|) :
    ∃ Γ : ℝ → Space d, (∀ s ∈ Ico 0 (∑' n, l n), ∀ s' ∈ Ico 0 (∑' n, l n), D (Γ s, Γ s') ≤ ENNReal.ofReal |s - s'|) ∧
      ∀ k, ∀ s ∈ Ico 0 (∑' n, l n), ∑ i ∈ Finset.range k, l i ≤ s → ∃ n ≥ k, Γ s ∈ P n '' Icc 0 (l n) := by
  set S : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, l i with hS
  have hS1 : ∀ n, S (n + 1) = S n + l n := fun n => Finset.sum_range_succ _ _
  have hSm : Monotone S := monotone_nat_of_le_succ fun n => by rw [hS1]; linarith [hl n]
  have hSt : Tendsto S atTop (𝓝 (∑' n, l n)) := hs.hasSum.tendsto_sum_nat
  have hex : ∀ s : ℝ, ∃ n, s ∈ Ico 0 (∑' n, l n) → S n ≤ s ∧ s < S (n + 1) := by
    intro s
    by_cases h : s ∈ Ico 0 (∑' n, l n)
    · have h2 : ∃ n, s < S n := (hSt.eventually (lt_mem_nhds h.2)).exists
      classical
      have h3 := Nat.find_spec h2
      obtain ⟨m, hm⟩ : ∃ m, Nat.find h2 = m + 1 := Nat.exists_eq_succ_of_ne_zero fun h4 => by
        rw [h4] at h3; simp only [hS, Finset.range_zero, Finset.sum_empty] at h3; exact absurd h.1 (not_le.2 h3)
      exact ⟨m, fun _ => ⟨not_lt.1 (Nat.find_min h2 (by omega)), hm ▸ h3⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose N hN using hex
  have hmem : ∀ s ∈ Ico 0 (∑' n, l n), s - S (N s) ∈ Icc 0 (l (N s)) := fun s h => by
    have h2 := hN s h; rw [hS1] at h2; constructor <;> linarith [h2.1, h2.2]
  have hy : ∀ m n, m ≤ n → D (y m, y n) ≤ ENNReal.ofReal (S n - S m) := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => rw [D.self]; exact zero_le
    | succ n hmn ih =>
      have h2 := hP n 0 ⟨le_rfl, hl n⟩ (l n) ⟨hl n, le_rfl⟩
      rw [h0, h1, zero_sub, abs_neg, abs_of_nonneg (hl n)] at h2
      calc D (y m, y (n + 1)) ≤ D (y m, y n) + D (y n, y (n + 1)) := edist_triangle (D.pt (y m)) (D.pt (y n)) (D.pt (y (n + 1)))
        _ ≤ ENNReal.ofReal (S n - S m) + ENNReal.ofReal (l n) := add_le_add ih h2
        _ = _ := by rw [← ENNReal.ofReal_add (sub_nonneg.2 (hSm hmn)) (hl n), hS1]; congr 1; ring
  have key : ∀ s ∈ Ico 0 (∑' n, l n), ∀ s' ∈ Ico 0 (∑' n, l n), s ≤ s' →
      D (P (N s) (s - S (N s)), P (N s') (s' - S (N s'))) ≤ ENNReal.ofReal (s' - s) := by
    intro s hs s' hs' hss
    have a1 := hN s hs
    have a2 := hN s' hs'
    have m1 := hmem s hs
    have m2 := hmem s' hs'
    rcases lt_trichotomy (N s) (N s') with h | h | h
    · have b1 := hP (N s) _ m1 (l (N s)) ⟨hl _, le_rfl⟩
      have b2 := hP (N s') 0 ⟨le_rfl, hl _⟩ _ m2
      rw [h1, abs_of_nonpos (by linarith [m1.2])] at b1
      rw [h0, zero_sub, abs_neg, abs_of_nonneg m2.1] at b2
      have b3 := hy (N s + 1) (N s') h
      have h4 := hSm (show N s + 1 ≤ N s' from h)
      calc _ ≤ D (P (N s) (s - S (N s)), y (N s + 1)) + D (y (N s + 1), y (N s')) + D (y (N s'), P (N s') (s' - S (N s'))) :=
            edist_triangle4 (D.pt _) (D.pt _) (D.pt _) (D.pt _)
        _ ≤ _ := add_le_add (add_le_add b1 b3) b2
        _ = _ := by
          rw [← ENNReal.ofReal_add (by linarith [m1.2]) (sub_nonneg.2 h4), ← ENNReal.ofReal_add (by linarith [m1.2]) m2.1, hS1]
          congr 1; ring
    · rw [← h] at m2 ⊢
      refine (hP (N s) _ m1 _ m2).trans_eq ?_
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; congr 1; ring
    · exact absurd (a2.2.trans_le (hSm (show N s' + 1 ≤ N s from h))) (not_lt.2 (a1.1.trans hss))
  refine ⟨fun s => P (N s) (s - S (N s)), fun s hs s' hs' => ?_, fun k s hs hk => ⟨N s, ?_, _, hmem s hs, rfl⟩⟩
  · rcases le_total s s' with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]; exact key s hs s' hs' h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      exact (edist_comm (D.pt _) (D.pt _)).trans_le (key s' hs' s hs h)
  · by_contra h
    exact absurd ((hN s hs).2.trans_le (hSm (show N s + 1 ≤ k by omega))) (not_lt.2 hk)

theorem le_norm_of_mem_escF [NeZero d] {n : ℕ} {z : Space d} (h : z ∈ escF (n + 1)) : (2 : ℝ) ^ n ≤ ‖z‖ := by
  have h1 := h.1
  have h2 := PiLp.norm_apply_le z 0
  rw [Real.norm_eq_abs] at h2
  rw [pow_succ] at h1
  linarith [le_abs_self (z 0)]

theorem escQ_subset_escF [NeZero d] (k : ℕ) : (escQ k : Set (Space d)) ⊆ escF k := fun z h => by
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  exact ⟨by linarith [h.1], by linarith [h.2.1], fun i hi => (h.2.2 i hi).trans (by linarith)⟩

set_option linter.unusedVariables false in
/-- **Lemma 16.26** (`lem:escdet`), from the chain to a curve. The assumption `3 ≤ d` is not used. -/
theorem escape_curve [NeZero d] (hd : 3 ≤ d) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {x : ℕ → Space d} (hx : ∀ k, 1 ≤ k → x k ∈ escQ k)
    (hsum : ∑' k : ℕ, intDist D (escF (k + 1)) (x (k + 1)) (x (k + 2)) < ∞) :
    HasEscapingCurve D ∧ (∀ k, 1 ≤ k → x k ∈ nonsing D) ∧ CauchySeq (fun k => D.pt (x (k + 1))) ∧
      (∀ y, ¬ Tendsto (fun k => D.pt (x (k + 1))) atTop (𝓝 (D.pt y))) ∧ ¬ ComponentComplete D := by
  have hpos : ∀ k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) ≠ 0 := fun k => (ENNReal.ofReal_pos.2 (by positivity)).ne'
  choose l P hl hPF h0 h1 hlc hP using fun k : ℕ => exists_unit_path (ENNReal.lt_add_right (ENNReal.ne_top_of_tsum_ne_top hsum.ne k) (hpos k))
  have hsl' : ∑' k, ENNReal.ofReal (l k) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun k => (hlc k).le)
    rw [ENNReal.tsum_add]
    refine ENNReal.add_ne_top.2 ⟨hsum.ne, ?_⟩
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) summable_geometric_two]
    exact ENNReal.ofReal_ne_top
  have hsl : Summable l := (ENNReal.summable_toReal hsl').congr fun k => ENNReal.toReal_ofReal (hl k)
  have hstep : ∀ k, D (x (k + 1), x (k + 2)) ≤ ENNReal.ofReal (l k) := fun k => by
    have h := hP k 0 ⟨le_rfl, hl k⟩ (l k) ⟨hl k, le_rfl⟩
    rwa [h0, h1, zero_sub, abs_neg, abs_of_nonneg (hl k)] at h
  have hne : ∀ k, x (k + 2) ≠ x (k + 1) := fun k h => by
    have a1 := (hx (k + 1) (by omega)).2.1
    have a2 := (hx (k + 2) (by omega)).1
    have a3 : (0 : ℝ) < 2 ^ (k + 1) := by positivity
    rw [h, show k + 2 = (k + 1) + 1 from rfl, pow_succ] at a2
    linarith
  have hlpos : ∀ k, 0 < l k := fun k => (hl k).lt_of_ne fun h => hne k <| by
    have h2 := hstep k
    rw [← h, ENNReal.ofReal_zero, nonpos_iff_eq_zero, D.eq_zero_iff] at h2
    exact h2.symm
  have hns : ∀ k, 1 ≤ k → x k ∈ nonsing D := fun k hk => by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact mem_nonsing_iff.2 ⟨x (m + 2), hne m, (hstep m).trans_lt ENNReal.ofReal_lt_top⟩
  have hC : CauchySeq fun k => D.pt (x (k + 1)) := cauchySeq_of_edist_le_of_tsum_ne_top _ hstep hsl'
  have hlim : ∀ y, ¬ Tendsto (fun k => D.pt (x (k + 1))) atTop (𝓝 (D.pt y)) := fun y h => by
    have h2 : Tendsto (fun k => ‖x (k + 1)‖) atTop (𝓝 ‖y‖) := ((hD.continuous_val.tendsto (D.pt y)).comp h).norm
    refine not_tendsto_nhds_of_tendsto_atTop ?_ _ h2
    exact tendsto_atTop_mono (fun k => le_norm_of_mem_escF (escQ_subset_escF _ (hx (k + 1) (by omega))))
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  refine ⟨?_, hns, hC, hlim, fun hcomp => ?_⟩
  · obtain ⟨Γ, hΓ, hΓF⟩ := exists_concat D (y := fun k => x (k + 1)) hl hsl h0 h1 hP
    set L := ∑' n, l n with hL
    have hSL : ∀ k, ∑ i ∈ Finset.range k, l i < L := fun k => by
      have h2 := hsl.sum_le_tsum (Finset.range (k + 1)) fun i _ => hl i
      rw [Finset.sum_range_succ] at h2
      linarith [hlpos k]
    have hL0 : 0 < L := by simpa using hSL 0
    have hmem : ∀ t ∈ Ico (0 : ℝ) 1, L * t ∈ Ico 0 L := fun t ht => ⟨mul_nonneg hL0.le ht.1, by nlinarith [ht.2]⟩
    have hlip : LipschitzOnWith ⟨L, hL0.le⟩ (D.pt ∘ fun t => Γ (L * t)) (Ico 0 1) := fun s hs t ht => by
      refine (hΓ _ (hmem s hs) _ (hmem t ht)).trans_eq ?_
      rw [← mul_sub, abs_mul, abs_of_pos hL0, ENNReal.ofReal_mul hL0.le, edist_dist, Real.dist_eq]
      congr 1
      exact ENNReal.ofReal_eq_coe_nnreal hL0.le
    have hsub : ∀ b ∈ Ico (0 : ℝ) 1, Icc 0 b ⊆ Ico (0 : ℝ) 1 := fun b hb t ht => ⟨ht.1, ht.2.trans_lt hb.2⟩
    refine ⟨fun t => Γ (L * t), hD.continuous_val.comp_continuousOn hlip.continuousOn,
      fun b hb => ⟨hb.1, hlip.continuousOn.mono (hsub b hb)⟩, ?_, ?_⟩
    · refine lt_of_le_of_lt (iSup₂_le fun b hb => ?_) (ENNReal.ofReal_lt_top (r := L))
      have h2 := (hlip.mono (hsub b hb)).comp_eVariationOn_le (g := id) (s := Icc 0 b) (mapsTo_id _)
      rw [eVariationOn_id_Icc, sub_zero] at h2
      refine h2.trans ?_
      rw [ENNReal.ofReal_eq_coe_nnreal hL0.le]
      exact (mul_le_mul' le_rfl (ENNReal.ofReal_le_one.2 hb.2.le)).trans_eq (mul_one _)
    · refine tendsto_atTop.2 fun M => ?_
      obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).eventually_ge_atTop M).exists
      have e1 : ∀ᶠ t in 𝓝[<] (1 : ℝ), (∑ i ∈ Finset.range k, l i) / L < t :=
        mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ((div_lt_one hL0).2 (hSL k)))
      have e2 : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 < t := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds one_pos)
      filter_upwards [e1, e2, self_mem_nhdsWithin] with t t1 t2 t3
      obtain ⟨n, hn, s, hs, hΓs⟩ := hΓF k (L * t) (hmem t ⟨t2.le, t3⟩) (by rw [mul_comm]; exact ((div_lt_iff₀ hL0).1 t1).le)
      calc M ≤ (2 : ℝ) ^ k := hk
        _ ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hn
        _ ≤ _ := le_norm_of_mem_escF (hΓs ▸ hPF n hs)
  · obtain ⟨z, -, hz⟩ := cauchySeq_tendsto_of_isComplete hcomp (fun k => mem_image_of_mem _ (hns (k + 1) (by omega))) hC
    exact hlim (D.val z) hz

end NonposCharge.Proofs
