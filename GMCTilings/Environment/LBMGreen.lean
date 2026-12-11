import GMCTilings.Clock.Revuz

/-!
# The Brownian Green kernel (the density of the unkilled occupation measure, `d ≥ 3`)

`greenK v = ∫_0^∞ p_s(v) ds` for the heat kernel `p_s = heatK s` of `W` (generator `½Δ`). It is the density, with respect to the speed
measure, of the occupation measure of the LBM from `0` without killing (`LBMOccupation.lean`): the λ = 0 case of T5 (6.2), (6.M). It does
not depend on the measure, so the properties T5 Lemma 6.1 lists for `r[ν]` are elementary here:

* `measurable_greenK`, `greenK_neg` (symmetry), `greenK_smul` (degree `2 - d`), `greenK_pos`, `greenK_lt_top` (`d ≥ 3`, `v ≠ 0`);
* `iSup_heatInt_eq_greenK`: `heatInt n ↑ greenK`;
* `greenK_le`: `greenK v ≤ C |v|^{2-d}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace GMCTilings.Environment

open GMCTilings BouRabeeGwynne

variable {d : ℕ}

/-- The Green kernel `∫_0^∞ p_s(v) ds` of `W`. -/
noncomputable def greenK (v : Euc d) : ℝ≥0∞ := ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (heatK s v)

theorem measurable_greenK : Measurable (greenK : Euc d → ℝ≥0∞) := by
  have h : Measurable fun p : Euc d × ℝ => ENNReal.ofReal (heatK p.2 p.1) :=
    ENNReal.measurable_ofReal.comp (measurable_heatK_uncurry.comp (measurable_snd.prodMk measurable_fst))
  exact h.lintegral_prod_right'

theorem heatK_neg (s : ℝ) (v : Euc d) : heatK s (-v) = heatK s v := by
  simp only [heatK, norm_neg]

theorem greenK_neg (v : Euc d) : greenK (-v) = greenK v := by
  simp only [greenK, heatK_neg]

theorem heatK_pos {s : ℝ} (hs : 0 < s) (v : Euc d) : 0 < heatK s v := by
  unfold heatK
  have : 0 < 2 * Real.pi * s := by positivity
  positivity

/-- Substitution `s = a u` in a lower integral over `(0, ∞)`. -/
theorem lintegral_Ioi_comp_mul {a : ℝ} (ha : 0 < a) (F : ℝ → ℝ≥0∞) :
    ∫⁻ u in Ioi (0 : ℝ), F (a * u) = ENNReal.ofReal a⁻¹ * ∫⁻ s in Ioi (0 : ℝ), F s := by
  set e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ a ha.ne').toMeasurableEquiv with he
  have he' : ∀ u, e u = a * u := fun u => rfl
  have h1 : ∫⁻ u in Ioi (0 : ℝ), F (a * u) = ∫⁻ u, (Ioi (0 : ℝ)).indicator F (e u) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun u => ?_
    rw [he']
    by_cases hu : 0 < u
    · rw [indicator_of_mem (show u ∈ Ioi (0 : ℝ) from hu), indicator_of_mem (show a * u ∈ Ioi (0 : ℝ) from mul_pos ha hu)]
    · rw [indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from hu),
        indicator_of_notMem (show a * u ∉ Ioi (0 : ℝ) from fun h => hu (pos_of_mul_pos_right h ha.le))]
  rw [h1, ← lintegral_map_equiv, show (Measure.map e volume : Measure ℝ) = Measure.map (a * ·) volume from rfl,
    Real.map_volume_mul_left ha.ne', lintegral_smul_measure, lintegral_indicator measurableSet_Ioi,
    abs_of_pos (inv_pos.2 ha), smul_eq_mul]

/-- `p_{a² s}(a v) = a^{-d} p_s(v)`. -/
theorem heatK_scale {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (v : Euc d) :
    heatK (a ^ 2 * s) (a • v) = (a ^ 2) ^ (-(d : ℝ) / 2) * heatK s v := by
  unfold heatK
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  have e1 : (2 * Real.pi * (a ^ 2 * s)) = a ^ 2 * (2 * Real.pi * s) := by ring
  have e2 : -(a * ‖v‖) ^ 2 / (2 * (a ^ 2 * s)) = -‖v‖ ^ 2 / (2 * s) := by
    have : a ^ 2 ≠ 0 := by positivity
    field_simp
  rw [e1, e2, Real.mul_rpow (by positivity) (by positivity)]
  ring

/-- **Degree `2 - d`**: `g(a v) = a^{2-d} g(v)`. -/
theorem greenK_smul {a : ℝ} (ha : 0 < a) (v : Euc d) :
    greenK (a • v) = ENNReal.ofReal (a ^ (2 - (d : ℝ))) * greenK v := by
  have ha2 : 0 < a ^ 2 := by positivity
  have h := lintegral_Ioi_comp_mul ha2 (fun s => ENNReal.ofReal (heatK s (a • v)))
  have hinv : ENNReal.ofReal (a ^ 2) * ENNReal.ofReal (a ^ 2)⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul ha2.le, mul_inv_cancel₀ ha2.ne', ENNReal.ofReal_one]
  have e1 : greenK (a • v) = ENNReal.ofReal (a ^ 2) * ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (heatK (a ^ 2 * u) (a • v)) := by
    rw [h, ← mul_assoc, hinv, one_mul]; rfl
  have e2 : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (heatK (a ^ 2 * u) (a • v)) =
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal ((a ^ 2) ^ (-(d : ℝ) / 2)) * ENNReal.ofReal (heatK u v) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [heatK_scale ha hu, ENNReal.ofReal_mul (by positivity)]
  have hm : Measurable fun u : ℝ => ENNReal.ofReal (heatK u v) :=
    ENNReal.measurable_ofReal.comp (measurable_heatK_uncurry.comp (measurable_id.prodMk measurable_const))
  rw [e1, e2, lintegral_const_mul _ hm, ← mul_assoc, ← ENNReal.ofReal_mul ha2.le]
  congr 2
  rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le, ← Real.rpow_add ha]
  congr 1
  push_cast
  ring

theorem greenK_pos (v : Euc d) : 0 < greenK v := by
  unfold greenK
  rw [pos_iff_ne_zero]
  intro h0
  have hm : Measurable fun u : ℝ => ENNReal.ofReal (heatK u v) :=
    ENNReal.measurable_ofReal.comp (measurable_heatK_uncurry.comp (measurable_id.prodMk measurable_const))
  rw [lintegral_eq_zero_iff hm] at h0
  have hae : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), u ∈ Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
  have hfalse : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), False := by
    filter_upwards [h0, hae] with u hu hpos
    have := ENNReal.ofReal_pos.2 (heatK_pos (show (0 : ℝ) < u from hpos) v)
    rw [Pi.zero_apply] at hu
    rw [hu] at this
    exact lt_irrefl _ this
  have hz : volume.restrict (Ioi (0 : ℝ)) = 0 := ae_eq_bot.1 (eventually_false_iff_eq_bot.1 hfalse)
  have : volume (Ioi (0 : ℝ)) = 0 := Measure.restrict_eq_zero.1 hz
  simp at this

/-- The heat kernel is at most `(2π)^{-d/2} s^{-d/2}`. -/
theorem heatK_le_rpow {s : ℝ} (hs : 0 < s) (v : Euc d) :
    heatK s v ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) := by
  unfold heatK
  rw [Real.mul_rpow (by positivity) hs.le]
  have h1 : Real.exp (-‖v‖ ^ 2 / (2 * s)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ ‖v‖ ^ 2 / (2 * s) := by positivity
    rw [neg_div]; linarith
  have h2 : 0 ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) := by positivity
  calc (2 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / (2 * s))
      ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) * 1 := mul_le_mul_of_nonneg_left h1 h2
    _ = _ := mul_one _

/-- **Finiteness off the diagonal** (`d ≥ 3`). -/
theorem greenK_lt_top (hd : 3 ≤ d) {v : Euc d} (hv : v ≠ 0) : greenK v < ⊤ := by
  have hd2 : 2 ≤ d := by omega
  have hdr : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  unfold greenK
  rw [hsplit]
  refine (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
  · have h1 : ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (heatK s v) = heatInt 1 v := by
      unfold heatInt; simp
    rw [h1]
    refine (heatInt_le hd2 1 v).trans_lt ?_
    rw [rzE_of_ne hv]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 (halfInt_ne_top 1)))
      ENNReal.ofReal_lt_top
  · have hint : IntegrableOn (fun s : ℝ => (2 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi fun s hs => ENNReal.ofReal_le_ofReal
      (heatK_le_rpow (lt_trans one_pos hs) v)) ?_
    exact hint.lintegral_lt_top

/-- **`heatInt n ↑ greenK`.** -/
theorem iSup_heatInt_eq_greenK (v : Euc d) : ⨆ n : ℕ, heatInt (n : ℝ≥0) v = greenK v := by
  have hU : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc (0 : ℝ) n := by
    ext s
    simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    constructor
    · intro hs
      obtain ⟨n, hn⟩ := exists_nat_ge s
      exact ⟨n, hs, hn⟩
    · rintro ⟨n, hs, -⟩; exact hs
  have hdir : Directed (· ⊆ ·) fun n : ℕ => Ioc (0 : ℝ) n := by
    refine Monotone.directed_le fun m n hmn => Ioc_subset_Ioc le_rfl ?_
    exact_mod_cast hmn
  unfold greenK heatInt
  rw [hU, setLIntegral_iUnion_of_directed _ hdir]
  simp

theorem greenK_congr_norm {v w : Euc d} (h : ‖v‖ = ‖w‖) : greenK v = greenK w := by
  simp only [greenK, heatK, h]

/-- **The Green bound** `g(v) ≤ C |v|^{2-d}` (`d ≥ 3`). -/
theorem exists_greenK_le (hd : 3 ≤ d) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ v : Euc d, greenK v ≤ C * rzE ((d : ℝ) - 2) v := by
  have hd1 : 1 ≤ d := by omega
  have hdr : (3 : ℝ) ≤ d := by exact_mod_cast hd
  set u₀ : Euc d := EuclideanSpace.single (⟨0, hd1⟩ : Fin d) (1 : ℝ) with hu₀
  have hu₀n : ‖u₀‖ = 1 := by simp [hu₀]
  have hu₀0 : u₀ ≠ 0 := by intro h; rw [h, norm_zero] at hu₀n; exact zero_ne_one hu₀n
  refine ⟨greenK u₀, (greenK_lt_top hd hu₀0).ne, fun v => ?_⟩
  by_cases hv : v = 0
  · subst hv
    rw [rzE_zero (by linarith), ENNReal.mul_top (greenK_pos u₀).ne']
    exact le_top
  · have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hvu : v = ‖v‖ • (‖v‖⁻¹ • v) := by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    have hnu : ‖‖v‖⁻¹ • v‖ = ‖u₀‖ := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne', hu₀n]
    rw [hvu, greenK_smul hn, greenK_congr_norm hnu, ← hvu, rzE_of_ne hv, mul_comm]
    refine le_of_eq ?_
    congr 2
    ring_nf

/-- **The Green potential of `0` is locally integrable** for a measure with the decay condition. -/
theorem lintegral_ball_greenK_lt_top (hd : 3 ≤ d) {δ : ℝ} {ν : Measure (Euc d)} (hν : IsLocallyDecaying δ ν)
    [IsLocallyFiniteMeasure ν] (R : ℝ) : ∫⁻ y in ball (0 : Euc d) R, greenK y ∂ν < ⊤ := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨C, hdc⟩ := hν R
  obtain ⟨hδ0, hδ1, hC, hb⟩ := hdc
  have hdcμ : ParameterizedWalk.DecayCondition (ball (0 : Euc d) R) (ν.restrict (ball 0 R)) δ C :=
    ⟨hδ0, hδ1, hC, fun z hz r hr0 hr1 => (Measure.restrict_apply_le _ _).trans (hb z hz r hr0 hr1)⟩
  have hzero : ν.restrict (ball (0 : Euc d) R) (ball 0 R)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_ball.compl, compl_inter_self, measure_empty]
  obtain ⟨A, hA, hg⟩ := hdcμ.globalDecay hd1 isBounded_ball hzero
  have hfin : IsFiniteMeasure (ν.restrict (ball (0 : Euc d) R)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top
  have hdr : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨B, hBT, hB⟩ := exists_forall_lintegral_rzE_le (μ := ν.restrict (ball (0 : Euc d) R)) hA hg (κ := (d : ℝ) - 2)
    (by linarith) (by linarith)
  obtain ⟨K, hKT, hK⟩ := exists_greenK_le hd
  calc ∫⁻ y in ball (0 : Euc d) R, greenK y ∂ν ≤ ∫⁻ y in ball (0 : Euc d) R, K * rzE ((d : ℝ) - 2) (y - 0) ∂ν :=
        lintegral_mono fun y => by rw [sub_zero]; exact hK y
    _ = K * ∫⁻ y in ball (0 : Euc d) R, rzE ((d : ℝ) - 2) (y - 0) ∂ν :=
        lintegral_const_mul _ ((measurable_rzE _).comp (measurable_id.sub measurable_const))
    _ ≤ K * B := by gcongr; exact hB 0
    _ < ⊤ := ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hKT) (lt_top_iff_ne_top.2 hBT)

end GMCTilings.Environment
