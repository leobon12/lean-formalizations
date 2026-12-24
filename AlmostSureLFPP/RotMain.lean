import AlmostSureLFPP.RotGeom
import AlmostSureLFPP.RotLevels
import AlmostSureLFPP.NzrMetric
import NonposCharge.Proofs.S09LocP

/-!
# Steps B4r (roots) and B4j (junctions)

* `main_a : StMANY d → StB4a d → StB5u d → StB5a d → StB4r d`. No zoom: the shell `A_32(0)` is treated at depth `v` itself, so the package up to depth `v` is enough (the statement gives it up to `v+5`).
* `main_b : StMANY d → StB4j d`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Rot
open Skel
variable {d : ℕ}

/-! ### Junctions -/

theorem rad_anti {i j : ℕ} (h : i ≤ j) : (rad j : ℝ) ≤ rad i := Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (Nat.cast_le.2 h))

theorem rad_add_two {i j : ℕ} (h : i + 2 ≤ j) : 3 * (rad j : ℝ) ≤ rad i := by
  have h1 := rad_anti h
  have h2 : (0 : ℝ) < rad i := (rad i).2
  have h3 : (rad (i + 2) : ℝ) = rad i / 4 := by rw [rad_eq, rad_eq, one_mul, one_mul, pow_add]; norm_num; ring
  linarith

theorem junc_of {F : ExtMetric (Space d)} {C : ℝ} {m N : ℕ}
    (h : ∀ z ∈ mesh d m ∩ cbox 0 3, ∃ w : Fin N → ℕ, (∀ i, 7 ≤ w i ∧ w i ≤ m ∧ Contact F z (rad (w i)) C) ∧ Pairwise fun i k => w i + 2 ≤ w k ∨ w k + 2 ≤ w i) : JuncOK F (rad m / 3) C N := by
  intro x hx
  have h1 := ((mem_shl_iff one_pos).1 hx).2
  obtain ⟨z, hz, hz1, hz2⟩ := exists_mesh m x
  obtain ⟨w, hw, hw'⟩ := h z ⟨hz, (mem_cbox_iff (by norm_num)).2 (by linarith)⟩
  obtain ⟨kz, hkz⟩ := id hz
  refine ⟨fun _ => z, fun i => rad (w i), fun i => ⟨?_, ?_, fun y hy => ?_, (hw i).2.2⟩, fun i k hik => ?_,
    fun i => ⟨fun k => ⟨kz k * (((2 : ℚ) ^ m)⁻¹ / 100), ?_⟩, ⟨((2 : ℚ) ^ w i)⁻¹, ?_⟩⟩⟩
  · have := rad_anti (hw i).2.1
    linarith
  · have h2 := rad_anti (hw i).2.1
    have h3 : (0 : ℝ) < rad m := (rad m).2
    exact (mem_cbox_iff (by linarith)).2 (by linarith)
  · have h2 := rad_anti (hw i).2.1
    have h3 := rad_anti (hw i).1
    have h4 : (rad 7 : ℝ) = 1 / 128 := by rw [rad_eq]; norm_num
    have h5 := ((mem_buf_iff (rad (w i)).2).1 hy).2
    have h6 := sup_triangle y z x
    rw [sup_comm x z] at h6
    exact (mem_cbox_iff (by norm_num)).2 (by linarith)
  · rcases hw' hik with h2 | h2
    · exact (disjoint_buf z (rad_add_two h2)).symm
    · exact disjoint_buf z (rad_add_two h2)
  · rw [hkz k, Real.rpow_neg two_pos.le, Real.rpow_natCast]
    push_cast
    ring
  · change (2 : ℝ) ^ (-(w i : ℝ)) = _
    rw [Real.rpow_neg two_pos.le, Real.rpow_natCast]
    push_cast
    ring

/-- **Step B4j.** -/
theorem main_b (d : ℕ) [NeZero d] (h : StMANY d) : StB4j d := by
  intro hd k
  obtain ⟨p₀, hp₀, h⟩ := levels h hd k
  refine ⟨p₀, hp₀, fun ψ q D hD Λ hΛ => ?_⟩
  obtain ⟨C, hC, h⟩ := h ψ q D hD Λ hΛ
  refine ⟨C, hC, fun N p hp => ?_⟩
  obtain ⟨m, v₁, _, hv₁, h⟩ := h 3 p 7 N (by norm_num) hp
  refine ⟨rad m / 3, v₁, div_pos (rad m).2 (by norm_num), hv₁, ?_⟩
  intro Ω _ P _ W hW o ρ₀ a v hF hv
  refine le_trans (measure_mono fun ω hω => ?_) (h P W hW o ρ₀ a v hF hv)
  intro h'
  refine hω ⟨junc_of fun z hz => ?_, junc_of fun z hz => ?_⟩
  · obtain ⟨w, h1, h2⟩ := h' z hz
    exact ⟨w, fun i => ⟨(h1 i).1, (h1 i).2.1, (h1 i).2.2.1⟩, h2⟩
  · obtain ⟨w, h1, h2⟩ := h' z hz
    exact ⟨w, fun i => ⟨(h1 i).1, (h1 i).2.1, (h1 i).2.2.2⟩, h2⟩

/-! ### Roots -/

theorem root_of {F : ExtMetric (Space d)} (hF : EucCont F) {C X H τ m₁ : ℝ} (hC : 0 < C) (hX : 0 ≤ X) {K j₀ m : ℕ} (hK : 1 ≤ K) (hj₀ : 3 * (rad j₀ : ℝ) ≤ 8 / K) (hm₁ : 0 < m₁)
    (hτ : C / K ≤ τ) (hH : m₁⁻¹ ≤ H) (hH' : (2 * C + 1) * (X + 1) ≤ H) (hl : LongGE F 4 (1 / 4) m₁)
    (hgood : ∀ z ∈ mesh d m ∩ cbox 0 65, ∃ j : ℕ, j₀ ≤ j ∧ j ≤ m ∧ Contact F z (rad j) C)
    (hsol : ∀ x ∈ cbox (0 : Space d) 65 \ obox 0 31, ∀ y ∈ cbox (0 : Space d) 65 \ obox 0 31, intSetDist F (buf 0 32) (cbox x (rad m)) (cbox y (rad m)) ≤ ENNReal.ofReal X) :
    RootOK F H τ := by
  refine ⟨fun P a b hP => ?_, fun P a b A a' b' hP hA => ?_⟩
  · refine (ENNReal.ofReal_le_ofReal (inv_le_of_inv_le₀ hm₁ hH)).trans (hl P a b ⟨hP.curve, hP.finite, fun t ht => ?_⟩ ⟨a, left_mem_Icc.2 hP.curve.1, b, right_mem_Icc.2 hP.curve.1, fun h => ?_⟩)
    · exact (mem_cbox_iff (by norm_num)).2 (by have := ((mem_shl_iff one_pos).1 (hP.mapsTo ht)).2; linarith)
    · have h1 := (mem_lsph_iff one_pos).1 hP.left
      have h2 := (mem_lsph_iff (by norm_num)).1 hP.right
      have h3 := (mem_obox_iff (by norm_num)).1 h
      have h4 := sup_triangle (P b) (P a) 0
      linarith
  · have h := join_arms hF hX hK hj₀ hgood hsol hP hA
    rw [max_eq_left hC.le] at h
    exact h.trans (add_le_add (ENNReal.ofReal_le_ofReal hH') (by gcongr))

/-- **Step B4r**, already from the package up to depth `v`. -/
theorem roots (d : ℕ) [NeZero d] (hM : StMANY d) (h4 : StB4a d) (h5u : StB5u d) (h5 : StB5a d) : 2 ≤ d → ∀ k : Option (NoiseKernel d), ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsLQGMetric ψ q D →
    ∀ Λ τ p : ℝ, 1 ≤ Λ → 0 < τ → 0 < p → ∃ H v₁ : ℝ, 0 < H ∧ 1 ≤ v₁ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ) (a : Scale → ℝ) (v : ℝ), W.Fam o ψ a D ρ₀ Λ p₀ v → v₁ * vk ρ₀ ≤ v →
        P (W.badHyp o ψ a D (.root H τ) 0 v) ≤ ENNReal.ofReal p := by
  intro hd k
  obtain ⟨p₁, hp₁, hM⟩ := levels hM hd k
  obtain ⟨p₂, hp₂, h4⟩ := h4 hd k
  obtain ⟨p₃, hp₃, h5u⟩ := h5u hd k
  obtain ⟨p₄, hp₄, h5⟩ := h5 hd k
  refine ⟨min (min p₁ p₂) (min p₃ p₄), lt_min (lt_min hp₁ hp₂) (lt_min hp₃ hp₄), fun ψ q D hD Λ τ p hΛ hτ hp => ?_⟩
  have hp4 : 0 < p / 4 := by linarith
  obtain ⟨C, hC, hM⟩ := hM ψ q D hD Λ hΛ
  obtain ⟨A₁, v₃, hA₁, hv₃, h5u⟩ := h5u ψ q D hD Λ hΛ
  obtain ⟨m₁, v₄, hm₁, hv₄, h5⟩ := h5 ψ q D hD Λ (p / 4) hΛ hp4
  obtain ⟨K, hK⟩ := exists_nat_gt (C / τ)
  have hK0 : (0 : ℝ) < K := (by positivity : 0 < C / τ).trans hK
  have hKτ : C / K ≤ τ := by rw [div_le_iff₀ hK0]; rw [div_lt_iff₀ hτ] at hK; linarith
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ℕ, 3 * (rad j₀ : ℝ) ≤ 8 / K := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 8 / K / 3 by positivity) (show (2⁻¹ : ℝ) < 1 by norm_num)
    exact ⟨n, by rw [rad_eq]; linarith⟩
  obtain ⟨m, v₁, _, hv₁, hM⟩ := hM 65 (p / 4) j₀ 1 (by norm_num) hp4
  obtain ⟨n, H₀, v₂, _, hH₀, hv₂, h4⟩ := h4 ψ q D hD Λ (rad m) (p / 4) 0 (buf 0 32) (cbox 0 65 \ obox 0 31) hΛ (rad m).2 hp4 (isOpen_buf _ _) (isConnected_buf hd)
    ((isCompact_cbox _ _).diff (HigherDimLFPP.DGZ.isOpen_obox _ _)) fun x hx => (mem_buf_iff (by norm_num)).2
      ⟨by have := not_lt.1 fun h => hx.2 ((mem_obox_iff (by norm_num)).2 h); linarith, by have := (mem_cbox_iff (by norm_num)).1 hx.1; linarith⟩
  set s : ℝ := (n + 1) * (A₁ * (2 : ℝ) ^ (A₁ * n)) with hs
  have hs0 : 0 ≤ s := by positivity
  set X : ℝ := H₀ * (1 + s) with hXd
  have hX : 0 ≤ X := by positivity
  refine ⟨max m₁⁻¹ ((2 * C + 1) * (X + 1)), max (max v₁ v₂) (max v₃ v₄) + 2 * n, lt_max_of_lt_left (inv_pos.2 hm₁), ?_, ?_⟩
  · have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith [hv₁.trans ((le_max_left v₁ v₂).trans (le_max_left _ (max v₃ v₄)))]
  intro Ω _ P _ W hW o ρ₀ a v hF hv
  have hvk := four_le_vk ρ₀
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hV : ∀ {u : ℝ}, u ≤ max (max v₁ v₂) (max v₃ v₄) → u * vk ρ₀ ≤ v := fun {u} hu => by nlinarith
  have hnv : 2 * (n : ℝ) ≤ v := by
    have h0 : 0 ≤ max (max v₁ v₂) (max v₃ v₄) := by linarith [hv₁.trans ((le_max_left v₁ v₂).trans (le_max_left _ (max v₃ v₄)))]
    nlinarith [mul_nonneg h0 (by linarith : 0 ≤ vk ρ₀)]
  have hF' : ∀ {u : ℝ}, min (min p₁ p₂) (min p₃ p₄) ≤ u → W.Fam o ψ a D ρ₀ Λ u v := fun hu => hF.mono (by linarith) le_rfl hu le_rfl
  have k1 := hM P W hW o ρ₀ a v (hF' ((min_le_left _ _).trans (min_le_left _ _))) (hV ((le_max_left _ _).trans (le_max_left _ _)))
  have k2 := h4 P W hW o ρ₀ a v (hF' ((min_le_left _ _).trans (min_le_right _ _))) (hV ((le_max_right _ _).trans (le_max_left _ _)))
  have k3 := h5u P W hW o ρ₀ a v (hF' ((min_le_right _ _).trans (min_le_left _ _))) (hV ((le_max_left _ _).trans (le_max_right _ _)))
  have k4 := h5 P W hW o ρ₀ a v (hF' ((min_le_right _ _).trans (min_le_right _ _))) (hV ((le_max_right _ _).trans (le_max_right _ _)))
  have hsum : H₀ * ∑ j ∈ Finset.Icc 0 n, sT a v j ≤ X := by
    have h1 : ∑ j ∈ Finset.Icc 0 n, sT a v j ≤ s := by
      refine (Finset.sum_le_card_nsmul _ _ (A₁ * (2 : ℝ) ^ (A₁ * n)) fun j hj => ?_).trans (by rw [Nat.card_Icc, nsmul_eq_mul, hs]; push_cast; simp)
      have h2 : (j : ℝ) ≤ n := Nat.cast_le.2 (Finset.mem_Icc.1 hj).2
      refine (k3 j (by linarith)).2.trans ?_
      gcongr
      exact one_le_two
    rw [hXd]; nlinarith
  have hsum' : H₀ ≤ X := by rw [hXd]; nlinarith
  have hc := Nzr.ae_continuous_val P W.h hD W.isNormalizedLGF
  rw [ae_iff] at hc
  refine (measure_mono (t := ({ω | ¬ Continuous (D (W.h ω)).toExtMetric.val} ∪ _) ∪ (_ ∪ _)) fun ω hω => ?_).trans ((measure_union_le _ _).trans
    ((add_le_add ((measure_union_le _ _).trans (add_le_add hc.le k1)) ((measure_union_le _ _).trans (add_le_add k2 k4))).trans ?_))
  · by_contra h'
    simp only [mem_union, not_or, mem_ofPred_eq, not_not] at h'
    obtain ⟨⟨h1, h2⟩, h3, h6⟩ := h'
    refine hω ⟨?_, ?_⟩
    · refine root_of (fun _ _ _ hP _ => h1.comp_continuousOn hP.2) hC hX (Nat.cast_pos.1 hK0) hj₀ hm₁ hKτ (le_max_left _ _) (le_max_right _ _) h6.1 (fun z hz => ?_)
        fun x hx y hy => (h3 x hx y hy).1.trans (ENNReal.ofReal_le_ofReal hsum')
      obtain ⟨w, hw, _⟩ := h2 z hz
      exact ⟨w 0, (hw 0).1, (hw 0).2.1, (hw 0).2.2.1⟩
    · refine root_of (F := W.T o ψ a v ω) (fun _ _ _ hP _ => (Proofs.pathMet_isLocallyRegular ψ _).continuous_val.comp_continuousOn hP.2) hC hX (Nat.cast_pos.1 hK0) hj₀ hm₁ hKτ (le_max_left _ _) (le_max_right _ _) h6.2 (fun z hz => ?_)
        fun x hx y hy => (h3 x hx y hy).2.trans (ENNReal.ofReal_le_ofReal hsum)
      obtain ⟨w, hw, _⟩ := h2 z hz
      exact ⟨w 0, (hw 0).1, (hw 0).2.1, (hw 0).2.2.2⟩
  · rw [zero_add, ← ENNReal.ofReal_add hp4.le hp4.le, ← ENNReal.ofReal_add hp4.le (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Step B4r.** -/
theorem main_a (d : ℕ) [NeZero d] (hM : StMANY d) (h4 : StB4a d) (h5u : StB5u d) (h5 : StB5a d) : StB4r d := by
  intro hd k
  obtain ⟨p₀, hp₀, h⟩ := roots d hM h4 h5u h5 hd k
  refine ⟨p₀, hp₀, fun ψ q D hD Λ τ p hΛ hτ hp => ?_⟩
  obtain ⟨H, v₁, hH, hv₁, h⟩ := h ψ q D hD Λ τ p hΛ hτ hp
  exact ⟨H, v₁, hH, hv₁, fun P _ W hW o ρ₀ a v hF hv => h P W hW o ρ₀ a v (hF.mono (by linarith) le_rfl le_rfl (by linarith)) hv⟩

end AlmostSureLFPP.Rot
