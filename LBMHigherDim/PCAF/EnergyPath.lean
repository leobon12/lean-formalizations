import Mathlib

/-!
# Pathwise telescoping for the energy inequality (blueprint L2, proof of Lemma L2.8)

For a nondecreasing `a : ℝ≥0 → ℝ≥0∞` with `a 0 = 0` and finite total mass `a∞ = ⨆ₙ a n`, and the grid `t_k = k h`:
* `mul_eq_tsum_grid`: `a∞ b∞ = ∑_k (Δa_k (b∞ − b_{t_{k+1}}) + Δb_k (a∞ − a_{t_{k+1}}) + Δa_k Δb_k)` (telescoping of `S_k S'_k`);
* `tendsto_tsum_sq_grid`: for continuous `a`, `∑_k Δa_k² → 0` along `h = 2^{-m}` (uniform continuity).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim.PCAF

/-- The total mass `a∞ = ⨆ₙ a n`. -/
noncomputable def totalMass (a : ℝ≥0 → ℝ≥0∞) : ℝ≥0∞ := ⨆ n : ℕ, a n

/-- The increment of `a` over the `k`-th cell of the grid of mesh `h`. -/
noncomputable def gridInc (a : ℝ≥0 → ℝ≥0∞) (h : ℝ≥0) (k : ℕ) : ℝ≥0∞ := a (((k + 1 : ℕ) : ℝ≥0) * h) - a ((k : ℝ≥0) * h)

/-- The remaining mass after the `k`-th grid point. -/
noncomputable def gridRem (a : ℝ≥0 → ℝ≥0∞) (h : ℝ≥0) (k : ℕ) : ℝ≥0∞ := totalMass a - a ((k : ℝ≥0) * h)

variable {a b : ℝ≥0 → ℝ≥0∞}

theorem le_totalMass (ha : Monotone a) (t : ℝ≥0) : a t ≤ totalMass a := by
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact (ha hn).trans (le_iSup (fun n : ℕ => a n) n)

theorem totalMass_le_iff {c : ℝ≥0∞} : totalMass a ≤ c ↔ ∀ n : ℕ, a n ≤ c := iSup_le_iff

theorem gridRem_eq_add (ha : Monotone a) (h : ℝ≥0) (k : ℕ) :
    gridRem a h k = gridRem a h (k + 1) + gridInc a h k := by
  unfold gridRem gridInc
  have h1 : a ((k : ℝ≥0) * h) ≤ a (((k + 1 : ℕ) : ℝ≥0) * h) := ha (by gcongr; exact_mod_cast Nat.le_succ k)
  have h2 := le_totalMass ha (((k + 1 : ℕ) : ℝ≥0) * h)
  rw [tsub_add_tsub_cancel h2 h1]

/-- `a(t_N) → a∞` as `N → ∞` (`h > 0`). -/
theorem tendsto_grid_totalMass (ha : Monotone a) {h : ℝ≥0} (hh : 0 < h) :
    Tendsto (fun N : ℕ => a ((N : ℝ≥0) * h)) atTop (𝓝 (totalMass a)) := by
  have hmono : Monotone fun N : ℕ => a ((N : ℝ≥0) * h) := fun i j hij => ha (by gcongr)
  have hsup : ⨆ N : ℕ, a ((N : ℝ≥0) * h) = totalMass a := by
    apply le_antisymm
    · exact iSup_le fun N => le_totalMass ha _
    · refine iSup_le fun n => ?_
      obtain ⟨N, hN⟩ := exists_nat_ge ((n : ℝ≥0) / h)
      refine le_trans (ha ?_) (le_iSup (fun N : ℕ => a ((N : ℝ≥0) * h)) N)
      rw [div_le_iff₀ hh] at hN
      exact hN
  rw [← hsup]
  exact tendsto_atTop_iSup hmono

theorem tendsto_gridRem (ha : Monotone a) (hfin : totalMass a ≠ ⊤) {h : ℝ≥0} (hh : 0 < h) :
    Tendsto (fun N : ℕ => gridRem a h N) atTop (𝓝 0) := by
  have h1 := tendsto_grid_totalMass ha hh
  have h2 : Tendsto (fun N : ℕ => totalMass a - a ((N : ℝ≥0) * h)) atTop (𝓝 (totalMass a - totalMass a)) :=
    ENNReal.Tendsto.sub tendsto_const_nhds h1 (Or.inl hfin)
  simpa [gridRem] using h2

/-- **Telescoping of the product** `S_0 S'_0 = ∑_k (Δa_k S'_{k+1} + Δb_k S_{k+1} + Δa_k Δb_k)`. -/
theorem mul_eq_tsum_grid (ha : Monotone a) (hb : Monotone b) (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (hfa : totalMass a ≠ ⊤) (hfb : totalMass b ≠ ⊤) {h : ℝ≥0} (hh : 0 < h) :
    totalMass a * totalMass b =
      ∑' k, (gridInc a h k * gridRem b h (k + 1) + gridInc b h k * gridRem a h (k + 1) + gridInc a h k * gridInc b h k) := by
  set T : ℕ → ℝ≥0∞ := fun k =>
    gridInc a h k * gridRem b h (k + 1) + gridInc b h k * gridRem a h (k + 1) + gridInc a h k * gridInc b h k
  have hstep : ∀ N : ℕ, (∑ k ∈ Finset.range N, T k) + gridRem a h N * gridRem b h N = totalMass a * totalMass b := by
    intro N
    induction N with
    | zero => simp [gridRem, ha0, hb0]
    | succ N ih =>
      rw [← ih, Finset.sum_range_succ, gridRem_eq_add ha h N, gridRem_eq_add hb h N]
      simp only [T]
      ring
  have hrem : Tendsto (fun N : ℕ => gridRem a h N * gridRem b h N) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.mul (tendsto_gridRem ha hfa hh) (Or.inr ENNReal.zero_ne_top)
      (tendsto_gridRem hb hfb hh) (Or.inr ENNReal.zero_ne_top)
    simpa using this
  have hsum := (ENNReal.tendsto_nat_tsum T).add hrem
  rw [add_zero] at hsum
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun N => (hstep N).symm) hsum

/-- The square: `a∞² = ∑_k (2 Δa_k S_{k+1} + Δa_k²)`. -/
theorem sq_eq_tsum_grid (ha : Monotone a) (ha0 : a 0 = 0) (hfa : totalMass a ≠ ⊤) {h : ℝ≥0} (hh : 0 < h) :
    totalMass a ^ 2 = ∑' k, (2 * (gridInc a h k * gridRem a h (k + 1)) + gridInc a h k ^ 2) := by
  rw [sq, mul_eq_tsum_grid ha ha ha0 ha0 hfa hfa hh]
  congr 1
  funext k
  ring

/-- The sum of increments is the total mass. -/
theorem tsum_gridInc (ha : Monotone a) (ha0 : a 0 = 0) (hfa : totalMass a ≠ ⊤) {h : ℝ≥0} (hh : 0 < h) :
    ∑' k, gridInc a h k = totalMass a := by
  have hstep : ∀ N : ℕ, (∑ k ∈ Finset.range N, gridInc a h k) + gridRem a h N = totalMass a := by
    intro N
    induction N with
    | zero => simp [gridRem, ha0]
    | succ N ih =>
      rw [← ih, Finset.sum_range_succ, gridRem_eq_add ha h N]
      ring
  have hsum := (ENNReal.tendsto_nat_tsum (gridInc a h)).add (tendsto_gridRem ha hfa hh)
  rw [add_zero] at hsum
  exact tendsto_nhds_unique hsum (tendsto_const_nhds.congr fun N => (hstep N).symm)

theorem iSup_eq_totalMass (ha : Monotone a) : ⨆ t, a t = totalMass a :=
  le_antisymm (iSup_le fun t => le_totalMass ha t) (iSup_le fun n => le_iSup a (n : ℝ≥0))

theorem gridInc_le_sup (ha : Monotone a) (h : ℝ≥0) (k : ℕ) : gridInc a h k ≤ totalMass a :=
  tsub_le_self.trans (le_totalMass ha _)

/-- Increments over cells of small mesh are uniformly small (uniform continuity of a bounded monotone continuous path). -/
theorem exists_gridInc_le (ha : Monotone a) (hc : Continuous a) (hfa : totalMass a ≠ ⊤) {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0 : ℝ≥0), ∀ h ≤ δ, ∀ k, gridInc a h k ≤ ENNReal.ofReal η := by
  have hfin : ∀ t, a t ≠ ⊤ := fun t => ne_top_of_le_ne_top hfa (le_totalMass ha t)
  set f : ℝ≥0 → ℝ := fun t => (a t).toReal with hf
  have hfc : Continuous f := ENNReal.continuousOn_toReal.comp_continuous hc hfin
  have hlim : Tendsto f atTop (𝓝 (totalMass a).toReal) := by
    have h1 : Tendsto a atTop (𝓝 (totalMass a)) := by
      rw [← iSup_eq_totalMass ha]
      exact tendsto_atTop_iSup ha
    exact (ENNReal.tendsto_toReal hfa).comp h1
  have hu : UniformContinuous f := hfc.uniformContinuous_of_tendsto_cocompact (by rwa [cocompact_eq_atTop])
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuous_iff.mp hu η hη
  refine ⟨(δ / 2).toNNReal, by simp [hδ], fun h hh k => ?_⟩
  have hd : dist (((k + 1 : ℕ) : ℝ≥0) * h) ((k : ℝ≥0) * h) < δ := by
    rw [NNReal.dist_eq]
    push_cast
    have : ((k : ℝ) + 1) * h - k * h = h := by ring
    rw [this, abs_of_nonneg h.coe_nonneg]
    have : (h : ℝ) ≤ δ / 2 := by
      have := (NNReal.coe_le_coe.mpr hh)
      rwa [Real.coe_toNNReal _ (by positivity)] at this
    linarith
  have h2 := hδf hd
  rw [Real.dist_eq] at h2
  unfold gridInc
  have hle : a ((k : ℝ≥0) * h) ≤ a (((k + 1 : ℕ) : ℝ≥0) * h) := ha (by gcongr; exact_mod_cast Nat.le_succ k)
  rw [← ENNReal.ofReal_toReal (hfin (((k + 1 : ℕ) : ℝ≥0) * h)), ← ENNReal.ofReal_toReal (hfin ((k : ℝ≥0) * h)),
    ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have := (abs_lt.mp h2).2
  simp only [hf] at this
  linarith

/-- `∑_k Δa_k² → 0` along the dyadic meshes `2^{-m}`. -/
theorem tendsto_tsum_sq_gridInc (ha : Monotone a) (hc : Continuous a) (ha0 : a 0 = 0) (hfa : totalMass a ≠ ⊤) :
    Tendsto (fun m : ℕ => ∑' k, gridInc a ((1 / 2 : ℝ≥0) ^ m) k ^ 2) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  -- choose `η` with `η · a∞ ≤ ε`
  obtain ⟨η, hη0, hηε⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η * totalMass a ≤ ε := by
    by_cases hz : totalMass a = 0
    · exact ⟨1, one_pos, by simp [hz]⟩
    by_cases hεt : ε = ⊤
    · exact ⟨1, one_pos, by simp [hεt]⟩
    refine ⟨(ε / totalMass a).toReal / 2, ?_, ?_⟩
    · have : 0 < (ε / totalMass a).toReal := ENNReal.toReal_pos (ENNReal.div_pos_iff.mpr ⟨hε.ne', hfa⟩).ne'
          (ENNReal.div_ne_top hεt hz)
      positivity
    · calc ENNReal.ofReal ((ε / totalMass a).toReal / 2) * totalMass a ≤ (ε / totalMass a) * totalMass a := by
            gcongr
            rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.div_ne_top hεt hz)]
            have := (ε / totalMass a).toReal_nonneg
            linarith
        _ = ε := ENNReal.div_mul_cancel hz hfa
  obtain ⟨δ, hδ, hδk⟩ := exists_gridInc_le ha hc hfa hη0
  have hev : ∀ᶠ m : ℕ in atTop, (1 / 2 : ℝ≥0) ^ m ≤ δ := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ≥0) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ≥0) < 1))
    exact this.eventually (ge_mem_nhds hδ)
  filter_upwards [hev] with m hm
  have hpos : (0 : ℝ≥0) < (1 / 2) ^ m := by positivity
  calc ∑' k, gridInc a ((1 / 2 : ℝ≥0) ^ m) k ^ 2 ≤ ∑' k, ENNReal.ofReal η * gridInc a ((1 / 2 : ℝ≥0) ^ m) k := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        rw [sq]
        gcongr
        exact hδk _ hm k
    _ = ENNReal.ofReal η * totalMass a := by rw [ENNReal.tsum_mul_left, tsum_gridInc ha ha0 hfa hpos]
    _ ≤ ε := hηε

end LBMHigherDim.PCAF
