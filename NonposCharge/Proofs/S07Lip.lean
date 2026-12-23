import NonposCharge.Proofs.S07LipLim

/-!
# Lemma 7.5 (`lem:marklip`), part 6: measurability of `F` and the assembly

For a fixed graph `𝒥(G)` is a continuous function of the sequence of fields (locally uniform convergence), hence measurable in `ω`; `F` is an infimum over
the countable set of graphs with rational endpoints.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs

variable {d : ℕ}

theorem countable_ratSegGraphs : (ratSegGraphs d).Countable := by
  classical
  set g : (Fin d → ℚ) × (Fin d → ℚ) → Space d × Space d :=
    fun q => (WithLp.toLp 2 fun i => (q.1 i : ℝ), WithLp.toLp 2 fun i => (q.2 i : ℝ)) with hg
  refine (countable_range fun F : Finset ((Fin d → ℚ) × (Fin d → ℚ)) => ⋃ e ∈ F.image g, segment ℝ e.1 e.2).mono ?_
  rintro G ⟨-, -, F, hF, rfl⟩
  have h : (F : Set (Space d × Space d)) ⊆ g '' univ := by
    intro e he
    choose q₁ h₁ using fun i => (hF e he i).1
    choose q₂ h₂ using fun i => (hF e he i).2
    exact ⟨(q₁, q₂), mem_univ _, Prod.ext (by ext i; exact (h₁ i).symm) (by ext i; exact (h₂ i).symm)⟩
  obtain ⟨F', -, rfl⟩ := Finset.subset_set_image_iff.1 h
  exact ⟨F', rfl⟩

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Comparison of `𝒥(G)` at two sequences of fields at uniform distance `δ` on a set which contains `G` and the two centers. -/
theorem markJ_le_of_uniform (S : Setup K P) {ξ : ℝ} (hξ : 0 < ξ) (η : ℝ) (a : ℕ) (M : MarkData d) (hM : 0 ≤ M.lam) (hmn : M.m ≤ M.n)
    {f f' : ℕ → Space d → ℝ} {G : Set (Space d)} (hG : MeasurableSet G) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ j ≤ M.n, ∀ x ∈ insert M.w₀.center (insert M.w₁.center G), |f j x - f' j x| ≤ δ) :
    S.markJ ξ η a M f G ≤ ENNReal.ofReal (Real.exp ((ξ + 2 * M.lam) * δ)) * S.markJ ξ η a M f' G := by
  have hκ := kHat_nonneg S ξ η M
  have hw : ∀ w : Target d M.m, w.center ∈ insert M.w₀.center (insert M.w₁.center G) →
      M.lam * w.mark (alphaPar K ξ) (S.kHat ξ η M) f M.n G ≤ M.lam * w.mark (alphaPar K ξ) (S.kHat ξ η M) f' M.n G + (ξ + 2 * M.lam) * δ := by
    intro w hw
    have h1 : w.mark (alphaPar K ξ) (S.kHat ξ η M) f M.n G ≤ w.mark (alphaPar K ξ) (S.kHat ξ η M) f' M.n G + 2 * δ := by
      refine Target.mark_le_add w hκ (by positivity) (S := fun _ => ENNReal.ofReal (2 * δ)) measurable_const (fun τ x hx _ l hl => ?_) ?_
      · refine ENNReal.ofReal_le_ofReal ?_
        have h2 := abs_le.1 (h (M.m + l) (by omega) x (mem_insert_of_mem _ (mem_insert_of_mem _ hx.1)))
        have h3 := abs_le.1 (h M.m hmn _ hw)
        rw [abs_le]; constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
      · rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
    have h2 := mul_le_mul_of_nonneg_left h1 hM
    have h3 : 0 ≤ ξ * δ := by positivity
    linarith
  refine markJ_le_of_le S hξ η a M ?_ (hw _ (mem_insert _ _)) (hw _ (mem_insert_of_mem _ (mem_insert _ _)))
  refine (graphLen_le_of_abs_le hξ.le a hG fun x hx => h M.n le_rfl x (mem_insert_of_mem _ (mem_insert_of_mem _ hx))).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _)
  have : 0 ≤ 2 * M.lam * δ := by positivity
  linarith

/-- `𝒥(G)` is a continuous function of the sequence of fields. -/
theorem continuous_markJ (S : Setup K P) {ξ : ℝ} (hξ : 0 < ξ) (η : ℝ) (a : ℕ) (M : MarkData d) (hM : 0 ≤ M.lam) (hmn : M.m ≤ M.n)
    {G : Set (Space d)} (hG : G ∈ segGraphs d) : Continuous fun f : ℕ → C(Space d, ℝ) => S.markJ ξ η a M (fun j => f j) G := by
  have hGc : IsCompact G := by
    obtain ⟨-, -, F, rfl⟩ := hG
    exact F.isCompact_biUnion fun _ _ => isCompact_segment' _ _
  have hK : IsCompact (insert M.w₀.center (insert M.w₁.center G)) := (hGc.insert _).insert _
  refine continuous_iff_continuousAt.2 fun f₀ => ?_
  set J₀ := S.markJ ξ η a M (fun j => f₀ j) G with hJ₀
  have hfin : J₀ ≠ ∞ := (markJ_lt_top S ξ η a M (graphLen_lt_top ξ a (f₀ M.n).continuous hG)).ne
  have hnear : ∀ δ : ℝ, 0 < δ → ∀ᶠ f : ℕ → C(Space d, ℝ) in 𝓝 f₀, ∀ j ≤ M.n, ∀ x ∈ insert M.w₀.center (insert M.w₁.center G), |f₀ j x - f j x| ≤ δ := by
    intro δ hδ
    have h : ∀ j ∈ Finset.range (M.n + 1), ∀ᶠ f : ℕ → C(Space d, ℝ) in 𝓝 f₀, ∀ x ∈ insert M.w₀.center (insert M.w₁.center G), |f₀ j x - f j x| ≤ δ := by
      intro j _
      have h1 := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 ((continuous_apply j).tendsto f₀) _ hK
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 h1 δ hδ] with f hf x hx
      exact (hf x hx).le
    filter_upwards [(Finset.eventually_all _).2 h] with f hf j hj
    exact hf j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  have hc : ∀ s : ℝ, Tendsto (fun δ : ℝ => ENNReal.ofReal (Real.exp (s * δ)) * J₀) (𝓝[>] 0) (𝓝 J₀) := by
    intro s
    have h1 : Continuous fun δ : ℝ => ENNReal.ofReal (Real.exp (s * δ)) * J₀ :=
      (ENNReal.continuous_mul_const hfin).comp (ENNReal.continuous_ofReal.comp (by fun_prop))
    have h2 := h1.tendsto 0
    simp only [mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  set L := ξ + 2 * M.lam with hL
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨δ, h1, h2⟩ := (((hc (-L)).eventually_const_lt hb).and self_mem_nhdsWithin).exists
    filter_upwards [hnear δ h2] with f hf
    refine h1.trans_le ?_
    have h3 := markJ_le_of_uniform S hξ η a M hM hmn (f := fun j => f₀ j) (f' := fun j => f j) hGc.measurableSet (le_of_lt h2) hf
    calc ENNReal.ofReal (Real.exp (-L * δ)) * J₀ ≤ ENNReal.ofReal (Real.exp (-L * δ)) * (ENNReal.ofReal (Real.exp (L * δ)) * _) :=
          mul_le_mul_right h3 _
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero,
            ENNReal.ofReal_one, one_mul]
  · obtain ⟨δ, h1, h2⟩ := (((hc L).eventually_lt_const hb).and self_mem_nhdsWithin).exists
    filter_upwards [hnear δ h2] with f hf
    exact (markJ_le_of_uniform S hξ η a M hM hmn (f := fun j => f j) (f' := fun j => f₀ j) hGc.measurableSet (le_of_lt h2)
      fun j hj x hx => by rw [abs_sub_comm]; exact hf j hj x hx).trans_lt h1

theorem continuous_levels (S : Setup K P) (ω : Ω) (j : ℕ) : Continuous (S.levels ω j) := S.continuous_H (Nat.cast_nonneg j) ω

theorem measurable_markJ (S : Setup K P) {ξ : ℝ} (hξ : 0 < ξ) (η : ℝ) (a : ℕ) (M : MarkData d) (hM : 0 ≤ M.lam) (hmn : M.m ≤ M.n)
    {G : Set (Space d)} (hG : G ∈ segGraphs d) : Measurable fun ω => S.markJ ξ η a M (S.levels ω) G := by
  have h1 : Measurable fun ω (j : ℕ) => S.bandC 0 j ω := measurable_pi_iff.2 fun j => S.measurable_bandC 0 j
  have h2 := (continuous_markJ S hξ η a M hM hmn hG).measurable.comp h1
  have h3 : ∀ ω, (fun j : ℕ => (S.bandC 0 j ω : Space d → ℝ)) = S.levels ω := fun ω => by
    funext j x; exact S.bandC_apply (Nat.cast_nonneg j) ω x
  simpa only [Function.comp_def, h3] using h2

/-- `U^𝗐(G)` is Lipschitz, for every outcome and every set `G`. -/
theorem exists_mark_lipschitz (K : NoiseKernel d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {m : ℕ} (w : Target d m) (α : ℝ) {κ : ℝ}, 0 ≤ κ →
      ∀ (n : ℕ) (G : Set (Space d)) (ω : Ω) (v v' : WhiteNoiseIndex d),
        w.mark α κ (S.shiftedLevels v ω) n G ≤ w.mark α κ (S.shiftedLevels v' ω) n G + C * ‖v - v'‖ := by
  obtain ⟨C, hC, h⟩ := exists_sliceBound K
  refine ⟨C, hC, fun {Ω _ P} S {m} w α κ hκ n G ω v v' => ?_⟩
  obtain ⟨B, hB, h1, h2⟩ := h w (n - m) (v - v')
  refine Target.mark_le_add w hκ (by positivity) hB (fun τ x hx hxτ l hl => ?_) h2
  convert h1 τ x hx.2 hxτ l hl using 3
  simp only [Setup.shiftedLevels, Setup.shifted, windowKer, inner_sub_left, inner_sub_right]
  ring

/-- **Lemma 7.5** (`lem:marklip`). -/
theorem marked_functional_lipschitz (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0)
    {Cpp : ℝ} (hC : IsFloorConst K Cpp) :
    ∃ C : ℝ, 0 < C ∧ ∀ η ∈ Ioc (0 : ℝ) (1 / 200), ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P)
      (M : MarkData d), M.Valid →
      ((∀ ω, S.markF ξ η (expA ξ Cpp) M (S.levels ω) =
            ⨅ G ∈ ratSegGraphs d, S.markJ ξ η (expA ξ Cpp) M (S.levels ω) G) ∧
        (Measurable fun ω => S.markF ξ η (expA ξ Cpp) M (S.levels ω)) ∧
        ∀ ω, ENNReal.ofReal (2 * S.envC ξ η M.n) ≤ S.markF ξ η (expA ξ Cpp) M (S.levels ω) ∧
          S.markF ξ η (expA ξ Cpp) M (S.levels ω) < ∞) ∧
      (∀ G ∈ segGraphs d, (∀ w : Target d M.m, w = M.w₀ ∨ w = M.w₁ →
          LipschitzInNoise P (fun v ω => w.mark (alphaPar K ξ) (S.kHat ξ η M) (S.shiftedLevels v ω) M.n G) C) ∧
        LipschitzInNoise P (fun v ω => Real.log (S.markJ ξ η (expA ξ Cpp) M (S.shiftedLevels v ω) G).toReal)
          (C * (√M.n + M.lam))) ∧
      LipschitzInNoise P (fun v ω => Real.log (S.markF ξ η (expA ξ Cpp) M (S.shiftedLevels v ω)).toReal)
        (C * (√M.n + M.lam)) := by
  obtain ⟨C, hC0, hU⟩ := exists_mark_lipschitz K
  refine ⟨max C ξ, lt_max_of_lt_left hC0, fun η _ {Ω _ P} S M hM => ?_⟩
  set a := expA ξ Cpp
  have hl : 0 ≤ M.lam := zero_le_one.trans hM.one_le
  have hκ := kHat_nonneg S ξ η M
  have hpos : 0 < ENNReal.ofReal (2 * S.envC ξ η M.n) := ENNReal.ofReal_pos.2 (mul_pos two_pos (S.envC_pos hξ η M.n))
  have hrat : ∀ ω, S.markF ξ η a M (S.levels ω) = ⨅ G ∈ ratSegGraphs d, S.markJ ξ η a M (S.levels ω) G := fun ω =>
    markF_eq_rat S hξ η a M hl (continuous_levels S ω)
  have hall : ∀ {F : WhiteNoiseIndex d → Ω → ℝ} {Λ : ℝ}, (∀ ω v v', |F v ω - F v' ω| ≤ Λ * ‖v - v'‖) → LipschitzInNoise P F Λ :=
    fun h => ⟨univ, .univ, by simp, fun ω _ => h ω⟩
  -- the comparison of `𝒥(G)` at two shifts
  have hJ : ∀ G ∈ segGraphs d, ∀ ω v v', S.markJ ξ η a M (S.shiftedLevels v ω) G ≤
      ENNReal.ofReal (Real.exp (max C ξ * (√M.n + M.lam) * ‖v - v'‖)) * S.markJ ξ η a M (S.shiftedLevels v' ω) G := by
    intro G hG ω v v'
    have hGm : MeasurableSet G := by
      obtain ⟨-, -, F, rfl⟩ := hG
      exact (F.isCompact_biUnion fun _ _ => isCompact_segment' _ _).measurableSet
    have hn := norm_nonneg (v - v')
    have hs := Real.sqrt_nonneg (M.n : ℝ)
    have hw : ∀ w : Target d M.m, M.lam * w.mark (alphaPar K ξ) (S.kHat ξ η M) (S.shiftedLevels v ω) M.n G ≤
        M.lam * w.mark (alphaPar K ξ) (S.kHat ξ η M) (S.shiftedLevels v' ω) M.n G + max C ξ * (√M.n + M.lam) * ‖v - v'‖ := by
      intro w
      have h1 := mul_le_mul_of_nonneg_left (hU S w (alphaPar K ξ) hκ M.n G ω v v') hl
      have h2 : C * (M.lam * ‖v - v'‖) ≤ max C ξ * ((√M.n + M.lam) * ‖v - v'‖) :=
        mul_le_mul (le_max_left _ _) (mul_le_mul_of_nonneg_right (by linarith) hn) (by positivity) (by positivity)
      linarith
    refine markJ_le_of_le S hξ η a M ?_ (hw _) (hw _)
    refine (graphLen_le_of_abs_le hξ.le a hGm (M := √M.n * ‖v - v'‖) fun x _ => ?_).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _)
    · refine (abs_shifted_sub_shifted_le S (Nat.cast_nonneg M.n) v v' ω x).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) hn)
      rw [sub_zero]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.log_two_lt_d9.le.trans (by norm_num))
    · rw [mul_assoc]
      exact mul_le_mul (le_max_right _ _) (mul_le_mul_of_nonneg_right (by linarith) hn) (by positivity) (by positivity)
  have hcont : ∀ v ω j, Continuous (S.shiftedLevels v ω j) := fun v ω j => S.continuous_shifted v (Nat.cast_nonneg j) ω
  refine ⟨⟨hrat, ?_, fun ω => ⟨le_markF S hξ η a M hl _, markF_lt_top S ξ η a M _⟩⟩, fun G hG => ⟨fun w _ => hall fun ω v v' => ?_, hall fun ω v v' => ?_⟩,
    hall fun ω v v' => ?_⟩
  · simp only [hrat]
    exact Measurable.biInf _ countable_ratSegGraphs fun G hG => measurable_markJ S hξ η a M hl hM.le (ratSegGraphs_subset hG)
  · have h1 := hU S w (alphaPar K ξ) hκ M.n G ω v v'
    have h2 := hU S w (alphaPar K ξ) hκ M.n G ω v' v
    rw [norm_sub_rev] at h2
    have h3 := mul_le_mul_of_nonneg_right (le_max_left C ξ) (norm_nonneg (v - v'))
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · refine abs_log_toReal_sub_le (hpos.trans_le (le_markJ S hξ η a M hl _ G)) (markJ_lt_top S ξ η a M (graphLen_lt_top ξ a (hcont _ _ _) hG))
      (hpos.trans_le (le_markJ S hξ η a M hl _ G)) (markJ_lt_top S ξ η a M (graphLen_lt_top ξ a (hcont _ _ _) hG)) (hJ G hG ω v v') ?_
    rw [norm_sub_rev]; exact hJ G hG ω v' v
  · refine abs_log_toReal_sub_le (hpos.trans_le (le_markF S hξ η a M hl _)) (markF_lt_top S ξ η a M _)
      (hpos.trans_le (le_markF S hξ η a M hl _)) (markF_lt_top S ξ η a M _) (markF_le_of_le S fun G hG => hJ G hG ω v v') ?_
    rw [norm_sub_rev]; exact markF_le_of_le S fun G hG => hJ G hG ω v' v

end NonposCharge.Proofs
