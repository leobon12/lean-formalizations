import AlmostSureLFPP.SkelB3
import AlmostSureLFPP.JonMain

/-!
# Steps B4r, B4j, the probabilistic part: finitely many shells with contact around every mesh point

`levels`: from `StMANY` for the test `pkg Λ` on the even levels in `[2j₀, m]`: off probability `p` there are, around every point `z` of the mesh `(2^{-m}/100)ℤ^d` in `Q_R`, `N` levels in `[j₀, m]` with mutual distance `≥ 2` on which `A_{2^{-j}}(z)` has contact for `D` and for `T_v/a_v`.
The constant `C = Λe^b` is chosen before `R, p, j₀, N`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Rot
open Skel
variable {d : ℕ}

theorem psi_pos {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) : 0 < ψ := by
  cases hD with
  | plane h _ => exact h
  | higher h _ _ => exact h

/-- the package at a level gives contact in the shell of that level, for both metrics -/
theorem contact_of_at {Λ ψ q v : ℝ} {a : Scale → ℝ} {D T : ExtMetric (Space d)} {z : Space d} {j : ℕ} (h : (Tst.pkg Λ).At ψ q a v D T z j) :
    Contact D z (rad j) Λ ∧ Contact T z (rad j) Λ := by
  obtain ⟨c, h⟩ := h
  have h1 := contact_aff.1 h.half_D.contact
  have h2 := contact_aff.1 h.half_T.contact
  have e : Proofs.affE (rad j) z (0 : Space d) = z := by ext i; simp [Proofs.affE_coord]
  rw [e, mul_one] at h1 h2
  exact ⟨h1, h2⟩

/-- `N` elements of a finite set of even numbers have mutual distance `≥ 2` -/
theorem spread {G : Finset ℕ} {N : ℕ} (hN : N ≤ G.card) (he : ∀ j ∈ G, Even j) : ∃ w : Fin N → ℕ, (∀ i, w i ∈ G) ∧ Pairwise fun i k => w i + 2 ≤ w k ∨ w k + 2 ≤ w i := by
  obtain ⟨G', h1, h2⟩ := Finset.exists_subset_card_eq hN
  refine ⟨G'.orderEmbOfFin h2, fun i => h1 (Finset.orderEmbOfFin_mem _ _ _), fun i k hik => ?_⟩
  have h3 : G'.orderEmbOfFin h2 i ≠ G'.orderEmbOfFin h2 k := fun h => hik ((G'.orderEmbOfFin h2).injective h)
  obtain ⟨x, hx⟩ := he _ (h1 (Finset.orderEmbOfFin_mem G' h2 i))
  obtain ⟨y, hy⟩ := he _ (h1 (Finset.orderEmbOfFin_mem G' h2 k))
  omega

/-- around every mesh point in `Q_R` there are `N` levels in `[j₀,m]`, not neighbours, with contact for both metrics -/
def Lev (D T : ExtMetric (Space d)) (C R : ℝ) (j₀ m N : ℕ) : Prop :=
  ∀ z ∈ mesh d m ∩ cbox 0 R, ∃ w : Fin N → ℕ, (∀ i, j₀ ≤ w i ∧ w i ≤ m ∧ Contact D z (rad (w i)) C ∧ Contact T z (rad (w i)) C) ∧ Pairwise fun i k => w i + 2 ≤ w k ∨ w k + 2 ≤ w i

theorem levels [NeZero d] (h : StMANY d) (hd : 2 ≤ d) (k : Option (NoiseKernel d)) : ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsLQGMetric ψ q D → ∀ Λ : ℝ, 1 ≤ Λ → ∃ C : ℝ, 0 < C ∧
    ∀ (R p : ℝ) (j₀ N : ℕ), 1 ≤ R → 0 < p → ∃ (m : ℕ) (v₁ : ℝ), j₀ ≤ m ∧ 1 ≤ v₁ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ) (a : Scale → ℝ) (v : ℝ), W.Fam o ψ a D ρ₀ Λ p₀ v → v₁ * vk ρ₀ ≤ v →
        P {ω | ¬ Lev (W.M D ω) (W.T o ψ a v ω) C R j₀ m N} ≤ ENNReal.ofReal p := by
  classical
  obtain ⟨p₀, hp₀, h⟩ := h hd k (1 / 2) (1 / 4) 1 (by norm_num) (by norm_num)
  refine ⟨p₀, hp₀, fun ψ q D hD Λ hΛ => ?_⟩
  obtain ⟨B, b, _, _, h⟩ := h ψ (Rot.psi_pos hD)
  obtain ⟨v₀, C, hv₀, hC, h⟩ := h (.pkg Λ) hΛ
  refine ⟨Λ * Real.exp b, by positivity, fun R p j₀ N hR hp => ?_⟩
  have ht : Tendsto (fun M : ℕ => C * R ^ d * (2 : ℝ) ^ (-(1 * ((2 * M : ℕ) : ℝ)))) atTop (𝓝 (C * R ^ d * 0)) := by
    refine tendsto_const_nhds.mul ((tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp (tendsto_neg_atTop_atBot.comp ?_))
    simp only [one_mul]
    exact tendsto_natCast_atTop_atTop.comp (tendsto_id.const_mul_atTop' two_pos)
  rw [mul_zero] at ht
  obtain ⟨M, hM, hM2⟩ := ((ht.eventually (Iio_mem_nhds hp)).and (eventually_ge_atTop (2 * j₀ + 2 * N))).exists
  set J : Finset ℕ := (Finset.Icc j₀ M).image (2 * ·) with hJ
  have hcard : J.card = M + 1 - j₀ := by rw [hJ, Finset.card_image_of_injective _ fun x y h => by simpa using h, Nat.card_Icc]
  have hmem : ∀ j ∈ J, j₀ ≤ j ∧ j ≤ 2 * M ∧ Even j := fun j hj => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    rw [Finset.mem_Icc] at hi
    exact ⟨by omega, by omega, even_two_mul i⟩
  refine ⟨2 * M, v₀ + (2 * M : ℕ), by omega, by have : (0 : ℝ) ≤ (2 * M : ℕ) := Nat.cast_nonneg _; linarith, ?_⟩
  intro Ω _ P _ W hW o ρ₀ a v hF hv
  have h4 := four_le_vk ρ₀
  have hlev : ∀ j ∈ J, v₀ * vk ρ₀ ≤ v - j := fun j hj => by
    have h5 : (j : ℝ) ≤ (2 * M : ℕ) := Nat.cast_le.2 (hmem j hj).2.1
    have h6 : (0 : ℝ) ≤ (2 * M : ℕ) := Nat.cast_nonneg _
    nlinarith
  refine (measure_mono fun ω hω => ?_).trans ((h q D hD P W hW o ρ₀ hF.adm a hF.nrm v R (2 * M) J hR (fun j hj => ⟨(hmem j hj).2.1, hlev j hj, ?_⟩) ?_).trans (ENNReal.ofReal_le_ofReal hM.le))
  · by_contra hω'
    refine hω fun z hz => ?_
    have h7 : ¬ ((1 / 2 : ℝ) * J.card < ({j | j ∈ J ∧ ¬ (Tst.pkg (Λ * Real.exp b)).At ψ q a v (W.M D ω) (W.T o ψ a v ω) z j}.ncard : ℝ)) := fun h' => hω' ⟨z, hz, h'⟩
    have e : {j | j ∈ J ∧ ¬ (Tst.pkg (Λ * Real.exp b)).At ψ q a v (W.M D ω) (W.T o ψ a v ω) z j} = ((J.filter fun j => ¬ (Tst.pkg (Λ * Real.exp b)).At ψ q a v (W.M D ω) (W.T o ψ a v ω) z j : Finset ℕ) : Set ℕ) := by
      ext j; simp
    rw [e, ncard_coe_finset, not_lt] at h7
    have h8 : 2 * (J.filter fun j => ¬ (Tst.pkg (Λ * Real.exp b)).At ψ q a v (W.M D ω) (W.T o ψ a v ω) z j).card ≤ J.card := by
      have : (2 : ℝ) * ((J.filter fun j => ¬ (Tst.pkg (Λ * Real.exp b)).At ψ q a v (W.M D ω) (W.T o ψ a v ω) z j).card : ℝ) ≤ J.card := by linarith
      exact_mod_cast this
    have h9 := Finset.card_filter_add_card_filter_not (s := J) fun j => (Tst.pkg (Λ * Real.exp b)).At ψ q a v (W.M D ω) (W.T o ψ a v ω) z j
    obtain ⟨w, hw1, hw2⟩ := spread (G := J.filter fun j => (Tst.pkg (Λ * Real.exp b)).At ψ q a v (W.M D ω) (W.T o ψ a v ω) z j) (N := N) (by omega) fun j hj => (hmem j (Finset.mem_filter.1 hj).1).2.2
    refine ⟨w, fun i => ?_, hw2⟩
    obtain ⟨h10, h11⟩ := Finset.mem_filter.1 (hw1 i)
    exact ⟨(hmem _ h10).1, (hmem _ h10).2.1, contact_of_at h11⟩
  · have h5 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    exact hF.pkg (v - j) ⟨le_trans (by nlinarith) (hlev j hj), by linarith⟩
  · have h5 : 2 * M ≤ 4 * J.card := by omega
    have h6 : ((2 * M : ℕ) : ℝ) ≤ 4 * J.card := by exact_mod_cast h5
    linarith

end AlmostSureLFPP.Rot
