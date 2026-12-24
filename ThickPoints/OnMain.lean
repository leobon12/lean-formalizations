import ThickPoints.OnPath
import ThickPoints.OnLaw
import ThickPoints.StatementCheckMeas
import ThickPoints.SkelRT2
import HigherDimLFPP.Field.WhiteNoise

/-! # Annular crossings of linear height, and `a > 0` (steps G11, G12) -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open scoped ENNReal

namespace ThickPoints.On

variable {d : ℕ} {K : Space d → ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}

/-- For a random continuous function, the modulus of continuity on `Q_3` is good with probability close to one. -/
theorem exists_modulus [IsProbabilityMeasure P] {H : Space d → Ω → ℝ} (hc : ∀ ω, Continuous fun x => H x ω) {q : ℝ≥0∞} (hq : q < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ q < P {ω | ∀ x ∈ cube 3, ∀ y ∈ cube 3, ‖y - x‖ ≤ ρ → |H y ω - H x ω| ≤ 1} := by
  let G : ℕ → Set Ω := fun m => {ω | ∀ x ∈ cube 3, ∀ y ∈ cube 3, ‖y - x‖ ≤ 1 / ((m : ℝ) + 1) → |H y ω - H x ω| ≤ 1}
  have hG : Monotone G := fun m n h ω hω x hx y hy hxy => hω x hx y hy (hxy.trans (Nat.one_div_le_one_div h))
  have hU : ⋃ m, G m = univ := by
    refine eq_univ_of_forall fun ω => mem_iUnion.2 ?_
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 ((ST.isCompact_cube (d := d) 3).uniformContinuousOn_of_continuous (hc ω).continuousOn) 1 one_pos
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    refine ⟨m, fun x hx y hy hxy => ?_⟩
    have := h y hy x hx (by rw [dist_eq_norm]; exact hxy.trans_lt hm)
    rw [Real.dist_eq] at this; exact this.le
  have hT := tendsto_measure_iUnion_atTop (μ := P) hG
  rw [hU, measure_univ] at hT
  obtain ⟨m, hm⟩ := (hT.eventually (lt_mem_nhds hq)).exists
  exact ⟨1 / ((m : ℝ) + 1), by positivity, by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m], hm⟩

/-- An event which depends only on the set of the high coordinates is measurable. -/
theorem measurableSet_high {ι : Type*} [Finite ι] (a : ℝ) (A : Set (ι → Prop)) : MeasurableSet {h : EuclideanSpace ℝ ι | (fun x => a ≤ h x) ∈ A} := by
  have hm : Measurable fun h : EuclideanSpace ℝ ι => fun x => a ≤ h x :=
    measurable_pi_iff.2 fun x => measurable_to_prop (by
      have : (fun h : EuclideanSpace ℝ ι => a ≤ h x) ⁻¹' {True} = {h | a ≤ h x} := by ext; simp
      rw [this]; exact measurableSet_le measurable_const (by fun_prop))
  exact hm (Set.toFinite A).measurableSet

/-- **G11 from G10**, for one band, on a probability space in any universe. -/
theorem annular_of_G10 (h10 : RT2.StG10) (hd : 3 ≤ d) (hK : IsBandKernel K) : ∃ (c p : ℝ) (N₀ : ℕ), 0 < c ∧ 0 < p ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}, IsWhiteNoise P W → ∀ N ≥ N₀, ∀ H : Space d → Ω → ℝ, IsBand P W K 0 N H →
      ENNReal.ofReal p ≤ P {ω | c * N ≤ annularHeight (fun x => H x ω)} := by
  obtain ⟨c, p, N₀, hc, hp, h⟩ := h10 d K hd hK
  refine ⟨c / 2, p / 2, max N₀ ⌈2 / c⌉₊, by positivity, by positivity, fun {Ω _ P W} hW N hN H hH => ?_⟩
  have := hW.isProbabilityMeasure
  have hN1 : 1 ≤ c / 2 * N := by
    have h1 : 2 / c ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
    rw [div_le_iff₀ hc] at h1; linarith
  have hq : 1 - ENNReal.ofReal (p / 2) < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (by simpa using hp)
  obtain ⟨ρ, hρ, hρ1, hG⟩ := exists_modulus (P := P) hH.continuous hq
  obtain ⟨X, hX⟩ := h N ((le_max_left _ _).trans hN) ρ hρ
  let A : Set (X → Prop) := {s | ∃ (r : ℕ) (γ : ℕ → X), (γ 0 : Space d) ∈ cube 1 ∧ (γ r : Space d) ∉ cube 2 ∧ (∀ i < r, ‖(γ (i + 1) : Space d) - γ i‖ ≤ ρ) ∧ ∀ i ≤ r, s (γ i)}
  have hm : Measurable fun ω => (WithLp.toLp 2 fun x : X => H x ω : EuclideanSpace ℝ X) := (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun x => hH.measurable x)
  have hA : MeasurableSet {h : EuclideanSpace ℝ X | (fun x => c * (N : ℝ) ≤ h x) ∈ A} := measurableSet_high _ A
  rw [← map_isBand hK hW hH (fun x : X => (x : Space d))] at hX
  change _ ≤ (P.map _) {h : EuclideanSpace ℝ X | (fun x => c * (N : ℝ) ≤ h x) ∈ A} at hX
  rw [Measure.map_apply hm hA] at hX
  set E : Set Ω := (fun ω => (WithLp.toLp 2 fun x : X => H x ω : EuclideanSpace ℝ X)) ⁻¹' {h : EuclideanSpace ℝ X | (fun x => c * (N : ℝ) ≤ h x) ∈ A} with hE
  set G : Set Ω := {ω | ∀ x ∈ cube 3, ∀ y ∈ cube 3, ‖y - x‖ ≤ ρ → |H y ω - H x ω| ≤ 1} with hGdef
  have hEm : MeasurableSet E := hm hA
  have hsub : G ∩ E ⊆ {ω | c / 2 * N ≤ annularHeight (fun x => H x ω)} := by
    rintro ω ⟨hω, r, γ, h0, hr, hs, hh⟩
    have := le_annularHeight_of_chain (hH.continuous ω) hρ1 hω (γ := fun i => (γ i : Space d)) h0 hr hs hh
    change c / 2 * N ≤ _; linarith
  refine le_trans ?_ (measure_mono hsub)
  have h1 : P G ≤ P (G ∩ E) + P Eᶜ := (measure_le_inter_add_sdiff P G E).trans (add_le_add le_rfl (measure_mono fun _ h => h.2))
  have h2 : P Eᶜ ≤ 1 - ENNReal.ofReal p := by rw [prob_compl_eq_one_sub hEm]; exact tsub_le_tsub_left hX _
  have hp1 : ENNReal.ofReal p ≤ 1 := hX.trans prob_le_one
  have h3 : 1 - ENNReal.ofReal (p / 2) ≤ P (G ∩ E) + (1 - ENNReal.ofReal p) := hG.le.trans (h1.trans (add_le_add le_rfl h2))
  have hp1' : p ≤ 1 := by rwa [ENNReal.ofReal_le_one] at hp1
  have hfin : P (G ∩ E) ≠ ∞ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity), ← ENNReal.ofReal_sub _ hp.le, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by linarith),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg (by linarith))] at h3
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- If the heights are at least `c N` with probability at least `p`, for all large `N`, then the almost sure limit of `A_n/t_n` is at least `c/log 2`. -/
theorem slope_ge [IsProbabilityMeasure P] {A : ℕ → Ω → ℝ} (hA : ∀ n, Measurable (A n)) {c p a : ℝ} {N₀ : ℕ} (hp : 0 < p)
    (h : ∀ N ≥ N₀, ENNReal.ofReal p ≤ P {ω | c * N ≤ A N ω}) (hlim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => A n ω / (n * Real.log 2)) atTop (𝓝 a)) : c / Real.log 2 ≤ a := by
  by_contra hlt
  rw [not_le] at hlt
  let B : ℕ → Set Ω := fun m => {ω | ∀ n ≥ m, A n ω < c * n}
  have hB : Monotone B := fun m n hmn ω hω k hk => hω k (hmn.trans hk)
  have hU : P (⋃ m, B m) = 1 := by
    refine (measure_eq_measure_of_null_sdiff (subset_univ _) ?_).trans measure_univ
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hlim)
    intro hT
    refine hω.2 (mem_iUnion.2 ?_)
    obtain ⟨m, hm⟩ := eventually_atTop.1 (hT.eventually (gt_mem_nhds hlt))
    refine ⟨max m 1, fun n hn => ?_⟩
    have h1 := hm n ((le_max_left _ _).trans hn)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (le_max_right _ _).trans hn
    have hl := Real.log_pos one_lt_two
    rw [div_lt_div_iff₀ (by positivity) hl] at h1
    exact lt_of_mul_lt_mul_right (h1.trans_eq (by ring)) hl.le
  have hT := tendsto_measure_iUnion_atTop (μ := P) hB
  rw [hU] at hT
  have hle : ∀ᶠ m in atTop, P (B m) ≤ 1 - ENNReal.ofReal p := by
    filter_upwards [eventually_ge_atTop N₀] with m hm
    have h1 : B m ⊆ {ω | c * m ≤ A m ω}ᶜ := fun ω hω => not_le.2 (hω m le_rfl)
    refine (measure_mono h1).trans ?_
    rw [prob_compl_eq_one_sub (measurableSet_le measurable_const (hA m))]
    exact tsub_le_tsub_left (h m hm) _
  exact absurd (le_of_tendsto hT hle) (not_le.2 (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (by simpa using hp)))

/-- **G11.** -/
theorem main_G11 (h10 : RT2.StG10) : RT2.StG11 := by
  intro d K hd hK
  obtain ⟨c, p, N₀, hc, hp, h⟩ := annular_of_G10 h10 hd hK
  exact ⟨c, p, N₀, hc, hp, fun P W H hW hH N hN => h hW N hN (H N) (hH N)⟩

/-- The slope is at least `c/log 2`, for one white noise and one band sequence, `c` depending on `d` and `K` only. -/
theorem exists_slope_ge (h11 : RT2.StG11) (hd : 3 ≤ d) (hK : IsBandKernel K) : ∃ c : ℝ, 0 < c ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {H : ℕ → Space d → Ω → ℝ} {a : ℝ}, IsWhiteNoise P W → IsBandSequence P W K H →
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => annularHeight (fun x => H n x ω) / (n * Real.log 2)) atTop (𝓝 a)) → c ≤ a := by
  obtain ⟨c, p, N₀, hc, hp, h⟩ := h11 d K hd hK
  refine ⟨c / Real.log 2, div_pos hc (Real.log_pos one_lt_two), fun {Ω _ P W H a} hW hH hlim => ?_⟩
  have := hW.isProbabilityMeasure
  exact slope_ge (fun n => ST.measurable_annularHeight (by omega) (hH n).continuous (hH n).measurable) hp (h P W H hW hH) hlim

/-- **G12 from G11.** -/
theorem G12_of_G11 (h11 : RT2.StG11) : RT2.StG12 := by
  intro d K a hd hK hlim
  obtain ⟨c, hc, h⟩ := exists_slope_ge h11 hd hK
  obtain ⟨W, hW⟩ := HigherDimLFPP.exists_isWhiteNoise d
  obtain ⟨H, hH⟩ := ST.exists_isBandSequence hK hW
  exact hc.trans_le (h hW hH (hlim _ W H hW hH))

/-- **G12.** -/
theorem main_G12 (h10 : RT2.StG10) : RT2.StG12 := G12_of_G11 (main_G11 h10)

end ThickPoints.On
