import PositiveQMetric.Prelim.E24CoarseFirst
import PositiveQMetric.Prelim.E24PrescribedLemma

/-!
# INDEP-1, repair F2: Lemma 2.9 on a countable (rational) grid

E-24's every-point lemma `e24_many_good_annuli_every_point_coarse_first` places
the candidate centers on the grid `Osc.grid 0 D (2^{-2s}/C)` with the real
constant `C = (√d + 1)/κ`, and asks for its label hypotheses (independence,
failure bound, transfer) at **every** real center. An enhanced (Skorokhod)
extraction retains only countably many fine blocks, so the independence of
fine labels can only be produced on a fixed countable family of annuli.

`e24_every_point_rational_grid` is the same lemma with the grid constant
replaced by the natural number `N = ⌈(√d + 1)/κ⌉₊` (still `√d/N ≤ κ`), so every
candidate center has rational coordinates (`ratCenter_of_mem_grid`), and with
all label hypotheses required **only at rational centers** (`RatCenter`). Radii
are the dyadic `e24StageRadius L s i = 2^{-(s+Li)}`. The proof reuses E-24's
finite lemma `e24_annular_density_coarse_first` and Borel–Cantelli step
`e24_every_point_all_boxes_frac`; off the rational centers the full events are
replaced by `univ`, which makes the tail hypothesis trivial there.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Classical
open scoped ENNReal

namespace PositiveQMetric.Bridges

open HigherDimLFPP

/-- A center with rational coordinates. The rational centers form a countable set. -/
def RatCenter {d : ℕ} (z : Rd d) : Prop := ∀ i, ∃ q : ℚ, z i = q

theorem countable_ratCenter (d : ℕ) : {z : Rd d | RatCenter z}.Countable := by
  have h : {z : Rd d | RatCenter z} ⊆
      range (fun q : Fin d → ℚ => (WithLp.toLp 2 (fun i => (q i : ℝ)) : Rd d)) := by
    intro z hz
    choose q hq using hz
    refine ⟨q, ?_⟩
    ext i
    simp [hq i]
  exact (countable_range _).mono h

/-- Points of the grid of mesh `2^{-2s}/N` (`N` natural) in an integer box are
rational. -/
theorem ratCenter_of_mem_grid {d : ℕ} {D N s : ℕ} {z : Rd d}
    (hz : z ∈ Osc.grid (0 : Rd d) D ((1 / 2 : ℝ) ^ (2 * s) / N)) : RatCenter z := by
  unfold Osc.grid at hz
  rw [Finset.mem_image] at hz
  obtain ⟨k, -, rfl⟩ := hz
  intro i
  refine ⟨-(D : ℚ) + (1 / 2 : ℚ) ^ (2 * s) / N * ((k i : ℕ) : ℚ), ?_⟩
  rw [Osc.gridPt_apply]
  push_cast
  simp

/-- **Lemma 2.9, every-point form, on the rational grid (repair F2).** As
`e24_many_good_annuli_every_point_coarse_first`, but with a natural grid
constant `N`, so all candidate centers are rational, and with every label
hypothesis required only at rational centers. -/
theorem e24_every_point_rational_grid {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : WN d → Ω → ℝ)
    (hW : HigherDimLFPP.IsWhiteNoise P W) (K : NoiseKernel d) (γ : Scale)
    {R a b δ : ℝ} (hR : 0 ≤ R) (ha : 0 < a) (hab : a < b) (hδ : 0 ≤ δ) (hsmall : δ < a/8)
    (U : Set (Rd d)) (hU : ∀ u ∈ U, a < ‖WithLp.ofLp u‖ ∧ ‖WithLp.ofLp u‖ < b) :
    ∃ (L : ℕ) (κ : ℝ) (N : ℕ), 1 ≤ L ∧ 0 < κ ∧ κ < a/8 ∧ 0 < N ∧
      ∀ q : ℝ, 0 < q → ∃ M p : ℝ, 0 < M ∧ 0 < p ∧
      ∀ (μ : ∀ s (_z : Rd d) (_i : Fin (s/L+1)), ProbabilityMeasure (Rd d))
        (G : ∀ s (_z : Rd d) (_i : Fin (s/L+1)), Rd d → Ω → ℝ)
        (bad full : ∀ s (_z : Rd d) (_i : Fin (s/L+1)), Set Ω),
        (∀ s z i, RatCenter z → E24IsCoarseIncrement P W K
          (e24SplitScale γ (e24StageRadius L s i)) (μ s z i) z (G s z i)) →
        (∀ s z, RatCenter z →
          Pairwise (fun i j => Disjoint (e24Footprint U δ z (e24StageRadius L s i))
            (e24Footprint U δ z (e24StageRadius L s j))) →
          iIndepSet (bad s z) P) →
        (∀ s z i, RatCenter z → P.real (bad s z i) ≤ p) →
        (∀ s z i ω, RatCenter z → ω ∉ bad s z i →
          (∀ u v : Osc.box (0 : Rd d) R,
            |G s z i (z + (e24StageRadius L s i).1 • (u : Rd d)) ω -
              G s z i (z + (e24StageRadius L s i).1 • (v : Rd d)) ω| ≤ M) →
          ω ∈ full s z i) →
        ∀ᵐ ω ∂P, ∀ D : ℕ, ∀ᶠ s in atTop, ∀ x ∈ Osc.box (0 : Rd d) D,
          ∃ z ∈ Osc.grid 0 D ((1/2:ℝ)^(2*s)/N), RatCenter z ∧
            (∀ i : Fin (s/L+1), ‖WithLp.ofLp (z - x)‖ ≤ κ * (e24StageRadius L s i).1 ∧
              ‖WithLp.ofLp (x - z)‖ < a * (e24StageRadius L s i).1) ∧
            Pairwise (fun i j => Disjoint (e24Footprint U δ z (e24StageRadius L s i))
              (e24Footprint U δ z (e24StageRadius L s j))) ∧
            (1 - q) * ((s/L+1 : ℕ) : ℝ) ≤
              ((Finset.univ.filter (fun i => ω ∈ full s z i)).card : ℝ) := by
  classical
  obtain ⟨κ, hκ, hκa, L, hL, -, -, hdensity⟩ :=
    e24_annular_density_coarse_first P W hW K γ hR ha hab hδ hsmall U hU
  set N : ℕ := ⌈(Real.sqrt d + 1) / κ⌉₊ with hNdef
  have hN0 : (0 : ℝ) < (Real.sqrt d + 1) / κ := by positivity
  have hNge : (Real.sqrt d + 1) / κ ≤ (N : ℝ) := Nat.le_ceil _
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := hN0.trans_le hNge
    exact_mod_cast this
  have hC : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hprox : Real.sqrt d / (N : ℝ) ≤ κ := by
    rw [div_le_iff₀ hC]
    have h1 : Real.sqrt d + 1 ≤ κ * N := by
      have := mul_le_mul_of_nonneg_left hNge hκ.le
      rwa [mul_div_cancel₀ _ hκ.ne'] at this
    linarith
  set B : ℝ := (2 * d * Real.log 2 + 1) * L with hBdef
  have hB : 0 ≤ B := by rw [hBdef]; positivity
  have hgap : 2 * d * Real.log 2 < B * (1 / (L : ℝ)) := by
    have hLr : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
    rw [hBdef]
    field_simp
    nlinarith
  refine ⟨L, κ, N, hL, hκ, hκa, hNpos, fun q hq => ?_⟩
  obtain ⟨M, p, hM, hp, ht⟩ := hdensity q hq B
  refine ⟨M, p, hM, hp, fun μ G bad full hG hperm hbad htr => ?_⟩
  have hclose0 (s : ℕ) (z : Rd d) (i : Fin (s/L+1)) :
      ‖WithLp.ofLp (z - z)‖ ≤ κ * (e24StageRadius L s i).1 := by
    simpa using mul_nonneg hκ.le (e24StageRadius L s i).2.le
  let full' : ∀ s (_z : Rd d) (_i : Fin (s/L+1)), Set Ω := fun s z i =>
    if RatCenter z then full s z i else univ
  have htail (s : ℕ) (z : Rd d) :
      P.real {ω | ((Finset.univ.filter (fun i => ω ∈ full' s z i)).card : ℝ) <
        (1 - q) * ((s/L+1 : ℕ) : ℝ)} ≤ 2 * Real.exp (-B * (s/L+1 : ℕ)) := by
    by_cases hz : RatCenter z
    · obtain ⟨hS, hb⟩ := ht (e24StageRadius L s) (fun _ => z) z
        (fun i j hij => e24_candidate_radius_gap s hij) (hclose0 s z)
      have hfull' : full' s z = full s z := by
        funext i; simp only [full', hz, ite_true]
      rw [hfull']
      exact hb (μ s z) (G s z) (bad s z) (full s z) (fun i => hG s z i hz)
        (hperm s z hz hS) (fun i => hbad s z i hz) (fun i ω => htr s z i ω hz)
    · have hempty : {ω | ((Finset.univ.filter (fun i => ω ∈ full' s z i)).card : ℝ) <
          (1 - q) * ((s/L+1 : ℕ) : ℝ)} = ∅ := by
        ext ω
        simp only [full', hz, ite_false, mem_univ, Finset.filter_true, Finset.card_univ,
          Fintype.card_fin, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        have h1 : (1 - q) * ((s/L+1 : ℕ) : ℝ) ≤ 1 * ((s/L+1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
        simpa using h1
      rw [hempty, measureReal_empty]
      positivity
  have hae := e24_every_point_all_boxes_frac P (by omega : 0 < L) hC hB hgap full' htail
  filter_upwards [hae] with ω hω
  intro D
  filter_upwards [hω D] with s hs
  intro x hx
  obtain ⟨z, hz, hclose, hcount⟩ := hs x hx
  have hzr : RatCenter z := ratCenter_of_mem_grid hz
  have hpz (i : Fin (s/L+1)) : ‖WithLp.ofLp (z - x)‖ ≤ κ * (e24StageRadius L s i).1 := by
    have hn := Osc.norm_ofLp_sub_le z x
    rw [norm_sub_rev z x] at hn
    exact hn.trans ((hclose i).trans (mul_le_mul_of_nonneg_right hprox
      (e24StageRadius L s i).2.le))
  have hfulleq : full' s z = full s z := by funext i; simp only [full', hzr, ite_true]
  rw [hfulleq] at hcount
  refine ⟨z, hz, hzr, fun i => ⟨hpz i, ?_⟩, ?_, hcount⟩
  · have he : ‖WithLp.ofLp (x - z)‖ = ‖WithLp.ofLp (z - x)‖ := by
      rw [WithLp.ofLp_sub, WithLp.ofLp_sub, norm_sub_rev]
    rw [he]
    exact (hpz i).trans_lt (mul_lt_mul_of_pos_right (by linarith) (e24StageRadius L s i).2)
  · exact (ht (e24StageRadius L s) (fun _ => z) x
      (fun i j hij => e24_candidate_radius_gap s hij) hpz).1

end PositiveQMetric.Bridges

#print axioms PositiveQMetric.Bridges.countable_ratCenter
#print axioms PositiveQMetric.Bridges.ratCenter_of_mem_grid
#print axioms PositiveQMetric.Bridges.e24_every_point_rational_grid
