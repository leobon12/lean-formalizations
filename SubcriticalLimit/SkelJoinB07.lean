import SubcriticalLimit.SkelJoinB06

/-!
# From the rational to all real parameters ((1.3) and (1.4))

`StA16 d → StB01 d → StB04 d → StB06 d → StB07 d`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge
open HigherDimLQGMetric (IsNormalizedLGF normLGFLaw ContMetric)
open scoped ENNReal

namespace SubcriticalLimit.Skel

variable {d : ℕ}

/-- A bound for the rational numbers in an open interval holds at each point of continuity in it. -/
theorem le_of_rat {f : ℝ → ℝ} {u v ζ C : ℝ} (hζ : ζ ∈ Ioo u v) (hf : ContinuousAt f ζ) (h : ∀ q : ℚ, (q : ℝ) ∈ Ioo u v → f q ≤ C) : f ζ ≤ C := by
  by_contra hn
  have h1 : ∀ᶠ t in 𝓝 ζ, C < f t ∧ t ∈ Ioo u v := (hf.eventually (lt_mem_nhds (not_le.1 hn))).and (Ioo_mem_nhds hζ.1 hζ.2)
  obtain ⟨q, hq⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open isOpen_interior ⟨ζ, mem_interior_iff_mem_nhds.2 h1⟩
  have h2 := interior_subset hq
  exact (h q h2.2).not_gt h2.1

/-- continuity of the family for `supDiff` gives continuity of each distance -/
theorem continuousAt_dist {M : ℝ → ContMetric d} {ζ : ℝ} (h : ∀ K : Set (Space d), IsCompact K → Tendsto (fun t => supDiff K (M t) (M ζ)) (𝓝 ζ) (𝓝 0)) (x y : Space d) :
    ContinuousAt (fun t => (M t).1 (x, y)) ζ :=
  ((ST.tendsto_supDiff_iff _ _ _).1 (h {x, y} (toFinite _).isCompact)).tendsto_at (show (x, y) ∈ ({x, y} : Set (Space d)) ×ˢ {x, y} by simp)

/-- **`StB07`** from `StA16`, `StB01`, `StB04`, `StB06` -/
theorem join_B07 [NeZero d] (hd : 3 ≤ d) (h16 : ∀ [NeZero d], StA16 d) (h01 : StB01 d) (h04 : StB04 d) (h06 : StB06 d) : StB07 d := by
  intro Dhat hm hcont
  obtain ⟨D, hD⟩ := h01
  have := ST.isProbabilityMeasure_law (d := d) (by omega)
  have hc : zetaC d ∈ Ioc 0 (zetaC d) := ⟨ST.zetaC_pos (by omega), le_rfl⟩
  obtain ⟨m0, mlim, meq, hlim⟩ := h06 D hD Dhat hm
  set m : ℝ → ℝ := fun ζ => (Cn2.med (D ζ)).toReal
  have m0' : 0 < m (zetaC d) := m0
  -- `m ≥ m(c)/2` on the rational numbers of an interval `(c - a₁, c)`
  obtain ⟨u, hu, hmu⟩ : ∃ u < zetaC d, ∀ ζ ∈ ratBelow d, u < ζ → m (zetaC d) / 2 < m ζ := by
    have h1 := mlim.eventually (lt_mem_nhds (half_lt_self m0'))
    rw [eventually_nhdsWithin_iff] at h1
    obtain ⟨u, v, h2, h3⟩ := mem_nhds_iff_exists_Ioo_subset.1 h1
    exact ⟨u, h2.1, fun ζ hζ h => h3 ⟨h, (show ζ < _ from hζ.2).trans h2.2⟩ hζ⟩
  -- the widths of `StB04` for rational exponents
  have h2 : ∀ q : ℚ, ∃ a : ℝ, (q : ℝ) ∈ Ioo 0 (zetaC d / (2 * √(2 * d))) → 0 < a ∧ a < zetaC d ∧ ∀ᵐ g ∂normLGFLaw d, ∀ R : ℕ, ∃ C : ℝ, ∀ ζ ∈ ratIn d a, ∀ x y : Space d,
      ‖x‖ ≤ R → ‖y‖ ≤ R → 0 < ‖x - y‖ → ‖x - y‖ ≤ 1 / 2 → D ζ g (x, y) ≤ ENNReal.ofReal (C * Real.log (1 / ‖x - y‖) ^ (-(q : ℝ))) := fun q => by
    by_cases hq : (q : ℝ) ∈ Ioo 0 (zetaC d / (2 * √(2 * d)))
    · obtain ⟨a, ha⟩ := h04 D hD q hq
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose a ha using h2
  have h3 : ∀ θ : ℝ, ∃ q : ℚ, θ ∈ Ioo 0 (zetaC d / (2 * √(2 * d))) → θ < q ∧ (q : ℝ) ∈ Ioo 0 (zetaC d / (2 * √(2 * d))) := fun θ => by
    by_cases hθ : θ ∈ Ioo 0 (zetaC d / (2 * √(2 * d)))
    · obtain ⟨q, h4, h5⟩ := exists_rat_btwn hθ.2
      exact ⟨q, fun _ => ⟨h4, hθ.1.trans h4, h5⟩⟩
    · exact ⟨0, fun h => absurd h hθ⟩
  choose r hr using h3
  refine ⟨fun θ => min (a (r θ)) (zetaC d - u) / 2, fun θ hθ => ?_, ?_⟩
  · have h4 := ha (r θ) (hr θ hθ).2
    have h5 := lt_min h4.1 (sub_pos.2 hu)
    exact ⟨half_pos h5, (half_lt_self h5).trans ((min_le_left _ _).trans_lt h4.2.1)⟩
  have h7 : ∀ᵐ g ∂normLGFLaw d, ∀ q : ℚ, (q : ℝ) ∈ Ioo 0 (zetaC d / (2 * √(2 * d))) → ∀ R : ℕ, ∃ C : ℝ, ∀ ζ ∈ ratIn d (a q), ∀ x y : Space d,
      ‖x‖ ≤ R → ‖y‖ ≤ R → 0 < ‖x - y‖ → ‖x - y‖ ≤ 1 / 2 → D ζ g (x, y) ≤ ENNReal.ofReal (C * Real.log (1 / ‖x - y‖) ^ (-(q : ℝ))) :=
    ae_all_iff.2 fun q => by
      by_cases hq : (q : ℝ) ∈ Ioo 0 (zetaC d / (2 * √(2 * d)))
      · filter_upwards [(ha q hq).2.2] with g hg _ using hg
      · exact Eventually.of_forall fun _ h => absurd h hq
  have h8 : ∀ᵐ g ∂normLGFLaw d, ∀ ζ ∈ ratBelow d ∩ Ioc 0 (zetaC d), ∀ x y : Space d, D ζ g (x, y) = ENNReal.ofReal (m ζ * (Dhat ζ g).1 (x, y)) :=
    (ae_ball_iff ((countable_ratBelow d).mono inter_subset_left)).2 fun ζ hζ => (meq ζ hζ.2).2
  filter_upwards [hcont, hlim, h7, h8, (meq _ hc).2, critical_topology_of hd h16 (hD.strong _ hc) (normLGFLaw d) id (ST.isNormalizedLGF_law (by omega))] with g c1 c2 c3 c4 c5 c6
  have cont : ∀ ζ ∈ Ioo 0 (zetaC d), ∀ x y : Space d, ContinuousAt (fun t => (Dhat t g).1 (x, y)) ζ := fun ζ hζ => continuousAt_dist (c1 ζ hζ)
  refine ⟨fun K hK => ?_, fun θ hθ K hK => ?_⟩
  · rw [ENNReal.tendsto_nhds_zero]
    intro e he
    obtain ⟨e', h0, h9⟩ := ENNReal.lt_iff_exists_real_btwn.1 he |> fun ⟨e', _, h1, h2⟩ => (⟨e', ENNReal.ofReal_pos.1 h1, h2.le⟩ : ∃ e' : ℝ, 0 < e' ∧ ENNReal.ofReal e' ≤ e)
    have h10 := ENNReal.tendsto_nhds_zero.1 (c2 K hK) _ (ENNReal.ofReal_pos.2 h0)
    rw [eventually_nhdsWithin_iff] at h10
    obtain ⟨p, v, h11, h12⟩ := mem_nhds_iff_exists_Ioo_subset.1 h10
    filter_upwards [Ioo_mem_nhdsLT (max_lt h11.1 hc.1)] with ζ hζ
    refine (iSup₂_le fun x hx => iSup₂_le fun y hy => ENNReal.ofReal_le_ofReal ?_).trans h9
    have hζ0 : ζ ∈ Ioo 0 (zetaC d) := ⟨(le_max_right _ _).trans_lt hζ.1, hζ.2⟩
    refine le_of_rat (f := fun t => |(Dhat t g).1 (x, y) - (Dhat (zetaC d) g).1 (x, y)|) hζ ((cont ζ hζ0 x y).sub continuousAt_const).abs fun q hq => ?_
    have h13 : supDiff K (Dhat q g) (Dhat (zetaC d) g) ≤ ENNReal.ofReal e' := h12 ⟨(le_max_left _ _).trans_lt hq.1, hq.2.trans h11.2⟩ ⟨⟨q, rfl⟩, hq.2⟩
    exact (ENNReal.ofReal_le_ofReal_iff h0.le).1 (((le_iSup₂ (f := fun y (_ : y ∈ K) => ENNReal.ofReal |(Dhat q g).1 (x, y) - (Dhat (zetaC d) g).1 (x, y)|) y hy).trans
      (le_iSup₂ (f := fun x (_ : x ∈ K) => ⨆ y ∈ K, ENNReal.ofReal |(Dhat q g).1 (x, y) - (Dhat (zetaC d) g).1 (x, y)|) x hx)).trans h13)
  · obtain ⟨hr1, hr2⟩ := hr θ hθ
    have ha1 := ha _ hr2
    obtain ⟨R, hR⟩ := exists_nat_ball hK
    obtain ⟨C, hC⟩ := c3 _ hr2 R
    obtain ⟨C', hC'⟩ := c6.modulus K hK θ hθ
    obtain ⟨c, hcpos, hw⟩ := log_weaken hr1.le
    refine ⟨max (2 / m (zetaC d) * (max C 0 * c)) ((m (zetaC d))⁻¹ * max C' 0), fun ζ hζ x hx y hy h0 h1 => ?_⟩
    have hL : 0 ≤ Real.log (1 / ‖x - y‖) ^ (-θ) := Real.rpow_nonneg (Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)) _
    have hpos : 0 < min (a (r θ)) (zetaC d - u) := lt_min ha1.1 (sub_pos.2 hu)
    have hl1 := min_le_left (a (r θ)) (zetaC d - u)
    have hl2 := min_le_right (a (r θ)) (zetaC d - u)
    rcases hζ.2.lt_or_eq with hlt | rfl
    · have hζ1 : ζ ∈ Ioo (zetaC d - min (a (r θ)) (zetaC d - u)) (zetaC d) := ⟨by have := hζ.1; linarith, hlt⟩
      have hζ0 : ζ ∈ Ioo 0 (zetaC d) := ⟨by have := hζ1.1; linarith [ha1.2.1], hlt⟩
      refine (le_of_rat hζ1 (cont ζ hζ0 x y) fun q hq => ?_).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL)
      have hq0 : (q : ℝ) ∈ ratBelow d := ⟨⟨q, rfl⟩, hq.2⟩
      have hq1 := hmu q hq0 (by linarith [hq.1])
      have hmq : 0 < m q := (half_pos m0').trans hq1
      have h14 := hC q ⟨⟨q, rfl⟩, by linarith [hq.1], hq.2⟩ x y (hR x hx) (hR y hy) h0 h1
      rw [c4 q ⟨hq0, by linarith [hq.1, ha1.2.1], hq.2.le⟩] at h14
      have h15 := h14.trans (ENNReal.ofReal_le_ofReal (hw _ h0 h1 C))
      have hB : 0 ≤ max C 0 * c * Real.log (1 / ‖x - y‖) ^ (-θ) := mul_nonneg (mul_nonneg (le_max_right _ _) hcpos.le) hL
      have h16 := (ENNReal.ofReal_le_ofReal_iff hB).1 h15
      calc (Dhat q g).1 (x, y) ≤ (max C 0 * c * Real.log (1 / ‖x - y‖) ^ (-θ)) / m q := by rw [le_div_iff₀ hmq]; linarith
        _ ≤ (max C 0 * c * Real.log (1 / ‖x - y‖) ^ (-θ)) / (m (zetaC d) / 2) := div_le_div_of_nonneg_left hB (half_pos m0') hq1.le
        _ = _ := by field_simp
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hL)
      have h14 := hC' x hx y hy h0 h1
      rw [id, c5 x y] at h14
      have h15 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (le_max_right C' 0) hL)).1 (h14.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left C' 0) hL)))
      calc (Dhat (zetaC d) g).1 (x, y) = (m (zetaC d))⁻¹ * (m (zetaC d) * (Dhat (zetaC d) g).1 (x, y)) := by field_simp
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h15 (inv_pos.2 m0').le

end SubcriticalLimit.Skel
