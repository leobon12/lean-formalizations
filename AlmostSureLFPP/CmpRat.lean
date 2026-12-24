import AlmostSureLFPP.CmpLevel

/-!
# Step B6r: most ratios are in a fixed interval

`main_b : StB6 d → StB5a d → StB6r d`. If the ratio is `≤ 1/C₂` on `m/10` levels, then a crossing of `A_1(0)` of `D`-length `≤ 2Λ` (it exists by the package at depth `v`) has a `T`-partner of diameter `≥ 1/4` and length `≤ 2ΛC₀/C₂ < m_*`, against B5a. The other direction is the same with `D`, `T` exchanged.
All three exceptional events have probability `≤ 1/4`, so one realization outside them exists.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal

namespace AlmostSureLFPP.Cmp
variable {d : ℕ}

/-- a curve of almost the crossing cost -/
theorem exists_cross {F : ExtMetric (Space d)} {Λ : ℝ} (hΛ : 0 < Λ) (h : intSetDist F (shl 0 1) (lsph 0 1) (lsph 0 2) ≤ ENNReal.ofReal Λ) :
    ∃ (P : ℝ → Space d) (a b : ℝ), FinCurve F (cbox 0 2) P a b ∧ P a ∈ lsph 0 1 ∧ P b ∈ lsph 0 2 ∧ F.len P a b ≤ ENNReal.ofReal (2 * Λ) := by
  have h1 : intSetDist F (shl 0 1) (lsph 0 1) (lsph 0 2) < ENNReal.ofReal (2 * Λ) := h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
  obtain ⟨x, h1⟩ := iInf_lt_iff.1 h1
  obtain ⟨hx, h1⟩ := iInf_lt_iff.1 h1
  obtain ⟨y, h1⟩ := iInf_lt_iff.1 h1
  obtain ⟨hy, h1⟩ := iInf_lt_iff.1 h1
  obtain ⟨γ, hγ⟩ := iInf_lt_iff.1 h1
  have hγ' : F.len (F.val ∘ γ.1.extend) 0 1 < ENNReal.ofReal (2 * Λ) := hγ
  refine ⟨F.val ∘ γ.1.extend, 0, 1, ⟨⟨zero_le_one, γ.1.continuous_extend.continuousOn⟩, (hγ'.trans_le le_top).ne, fun t ht => ?_⟩, ?_, ?_, hγ'.le⟩
  · obtain ⟨z, hz, he⟩ := γ.2 ⟨t, ht⟩
    have h2 : (F.val ∘ γ.1.extend) t = z := by
      change F.val (γ.1.extend t) = z
      rw [γ.1.extend_apply ht]; exact he.symm
    rw [h2]
    simpa using hz.1
  · have h2 : (F.val ∘ γ.1.extend) 0 = x := congrArg F.val γ.1.extend_zero
    rw [h2]; exact hx
  · have h2 : (F.val ∘ γ.1.extend) 1 = y := congrArg F.val γ.1.extend_one
    rw [h2]; exact hy

/-- a partner of a crossing is long: so its factor is not small -/
theorem contra {F G : ExtMetric (Space d)} {Λ C δ s : ℝ} (hΛ : 0 < Λ) (hC : 0 ≤ C) (hδ : δ ≤ 1 / 8) (h1 : intSetDist F (shl 0 1) (lsph 0 1) (lsph 0 2) ≤ ENNReal.ofReal Λ)
    (h2 : AllPart F G 2 (2 * Λ) C δ) (h3 : LongGE G 4 (1 / 4) s) (hs : C * (2 * Λ) < s) : False := by
  obtain ⟨P, a, b, hP, ha, hb, hl⟩ := exists_cross hΛ h1
  obtain ⟨Q, a', b', g1, g2, g3, g4, g5⟩ := h2 P a b hP hl
  have g6 : G.len Q a' b' ≤ ENNReal.ofReal (C * (2 * Λ)) := g5.trans (by rw [ENNReal.ofReal_mul hC]; gcongr)
  have hs0 : 0 < s := lt_of_le_of_lt (by positivity) hs
  refine absurd ((h3 Q a' b' ⟨g1, (g6.trans_lt ENNReal.ofReal_lt_top).ne, fun t ht i => ?_⟩ ?_).trans g6) (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff hs0).2 hs))
  · obtain ⟨_, ⟨u, hu, rfl⟩, hx⟩ := g4 (mem_image_of_mem Q ht)
    have e1 := hP.mapsTo hu i
    have e2 := abs_add_le (Q t i - P u i) (P u i - (0 : Space d) i)
    rw [sub_add_sub_cancel] at e2
    linarith [hx i]
  · refine ⟨a', left_mem_Icc.2 g1.1, b', right_mem_Icc.2 g1.1, fun hw => hb.2 fun i => ?_⟩
    -- `|P b| ≤ |P b - Q b'| + |Q b' - Q a'| + |Q a' - P a| + |P a| < 2`
    have k1 := abs_le.1 (g3 i)
    have k2 := abs_lt.1 (hw i)
    have k3 := abs_le.1 (g2 i)
    have k4 := abs_le.1 (ha.1 i)
    exact abs_lt.2 ⟨by linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2], by linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2]⟩

/-- three events of probability `≤ 1/4` do not cover the space -/
theorem exists_good {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A B C : Set Ω} (hA : P A ≤ ENNReal.ofReal (1 / 4)) (hB : P B ≤ ENNReal.ofReal (1 / 4)) (hC : P C ≤ ENNReal.ofReal (1 / 4)) :
    ∃ ω, ω ∉ A ∧ ω ∉ B ∧ ω ∉ C := by
  by_contra! h
  have h1 : (univ : Set Ω) ⊆ A ∪ B ∪ C := fun ω _ => by
    by_cases h1 : ω ∈ A
    · exact .inl (.inl h1)
    · by_cases h2 : ω ∈ B
      · exact .inl (.inr h2)
      · exact .inr (h ω h1 h2)
  have h2 := (measure_mono h1).trans ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add hA hB)) hC))
  rw [measure_univ, ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h2
  norm_num at h2

/-- **Step B6r** from B6 and B5a. -/
theorem main_b (d : ℕ) [NeZero d] (hB6 : Skel.StB6 d) (hB5a : Skel.StB5a d) : Skel.StB6r d := by
  intro hd k
  obtain ⟨p₁, hp₁, hB6⟩ := hB6 hd k
  obtain ⟨p₂, hp₂, hB5a⟩ := hB5a hd k
  refine ⟨min (1 / 4) (min p₁ p₂), by positivity, fun ψ q D hD Λ hΛ => ?_⟩
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨C₀, γ, hC₀, hγ, hB6⟩ := hB6 ψ q D hD Λ hΛ
  obtain ⟨s, v₂, hs, hv₂, hB5a⟩ := hB5a ψ q D hD Λ (1 / 4) hΛ (by norm_num)
  obtain ⟨C, v₁, m₁, hC, hv₁, hB6⟩ := hB6 2 (2 * Λ) (by norm_num) (by linarith)
  have ht : Tendsto (fun m : ℕ => C * (2 : ℝ) ^ (-(γ * m))) atTop (𝓝 (C * 0)) := by
    refine tendsto_const_nhds.mul ?_
    have h1 : Tendsto (fun m : ℕ => γ * (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hγ
    exact (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp (tendsto_neg_atTop_atBot.comp h1)
  rw [mul_zero] at ht
  obtain ⟨m₂, hm₂⟩ := eventually_atTop.1 (ht.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)))
  set C₂ : ℝ := 2 * Λ * C₀ / s + 1 with hC₂
  have hC₂1 : 1 ≤ C₂ := by rw [hC₂]; have : 0 ≤ 2 * Λ * C₀ / s := by positivity
                           linarith
  have hC₂0 : 0 < C₂ := by linarith
  have hlt : C₀ * C₂⁻¹ * (2 * Λ) < s := by
    have h1 : 2 * Λ * C₀ < s * C₂ := by rw [hC₂, mul_add, mul_div_cancel₀ _ hs.ne']; linarith
    calc C₀ * C₂⁻¹ * (2 * Λ) = 2 * Λ * C₀ / C₂ := by rw [div_eq_mul_inv]; ring
      _ < s := (div_lt_iff₀ hC₂0).2 h1
  refine ⟨C₂, max v₁ v₂, max 24 (max m₁ m₂), hC₂1, hv₁.trans (le_max_left _ _), ?_⟩
  intro Ω _ P _ W hW o ρ₀ a v hF hv m hm hmv
  have hvk := four_le_vk ρ₀
  have hv1 : v₁ * vk ρ₀ ≤ v := le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) hv
  have hv2 : v₂ * vk ρ₀ ≤ v := le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)) hv
  have hvv : vk ρ₀ ≤ v := le_trans (by nlinarith) hv1
  have hm24 : (24 : ℝ) ≤ m := by exact_mod_cast (le_max_left _ _).trans hm
  have hmm : m₁ ≤ m ∧ m₂ ≤ m := ⟨((le_max_left _ _).trans (le_max_right _ _)).trans hm, ((le_max_right _ _).trans (le_max_right _ _)).trans hm⟩
  have hδ : (2 : ℝ) ^ (-((m : ℝ) / 8)) ≤ 1 / 8 := by
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two (show -((m : ℝ) / 8) ≤ -(3 : ℝ) by linarith)).trans_eq ?_
    rw [Real.rpow_neg two_pos.le]; norm_num
  have e1 : P {ω | ¬ PkgEv (W.M D ω) (W.T o ψ a v ω) Λ (gap v)} ≤ ENNReal.ofReal (1 / 4) := (hF.pkg v ⟨hvv, le_rfl⟩).mono hΛ0 le_rfl (min_le_left _ _)
  have e2 := hB5a P W hW o ρ₀ a v (hF.mono hΛ0 le_rfl ((min_le_right _ _).trans (min_le_right _ _)) le_rfl) hv2
  have key := hB6 P W hW o ρ₀ a v (hF.mono hΛ0 le_rfl ((min_le_right _ _).trans (min_le_left _ _)) le_rfl) hv1 m
  have hsmall : ENNReal.ofReal (C * (2 : ℝ) ^ (-(γ * m))) ≤ ENNReal.ofReal (1 / 4) := ENNReal.ofReal_le_ofReal (le_of_lt (hm₂ m hmm.2))
  have hCC : 0 ≤ C₀ * C₂⁻¹ := by positivity
  constructor
  · by_contra! hcon
    have e3 := ((key _ C₂⁻¹ hmm.1 hmv (Finset.filter_subset _ _) hcon (by positivity)).1 fun j hj => (Finset.mem_filter.1 hj).2).trans hsmall
    obtain ⟨ω, h1, h2, h3⟩ := exists_good e1 e2 e3
    exact contra hΛ0 hCC hδ (not_not.1 h1).half_D.cross_upper (not_not.1 h3) (not_not.1 h2).2 hlt
  · by_contra! hcon
    have e3 := ((key _ C₂⁻¹ hmm.1 hmv (Finset.filter_subset _ _) hcon (by positivity)).2 fun j hj => inv_anti₀ hC₂0 (Finset.mem_filter.1 hj).2).trans hsmall
    obtain ⟨ω, h1, h2, h3⟩ := exists_good e1 e2 e3
    exact contra hΛ0 hCC hδ (not_not.1 h1).half_T.cross_upper (not_not.1 h3) (not_not.1 h2).1 hlt

end AlmostSureLFPP.Cmp
