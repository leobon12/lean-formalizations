import ConformalDimension.Radial.Interfaces

/-!
# Proposition B9.1 (a): deterministic tools (packet PB10)

Blueprint B §B9 (a), the pathwise parts of the proof of the simultaneous envelope bound (4.8):

* `envRg ξ g u = ξ ∫_{−∞}^u e^{−ξ(u−w)} g(w) dw` (the envelope of an arbitrary `g : ℝ → [0, ∞]`; `envR` is the case
  `g = M(t(·))`), its **past/now decomposition** `R(v₀ + s) = e^{−ξ s} R(v₀) + ξ ∫_{v₀}^{v₀+s} e^{−ξ(v₀+s−w)} g`
  (`envRg_add`), and the split of the now part over the cells `I_k = (v₀ + kℓ, v₀ + (k+1)ℓ]`;
* the **witness lemma** (`exists_witness`): if the now part at `v₀ + jℓ` exceeds `e^{εℓ}/2`, then some cell `k < j`
  contains a point with `g > e^{εℓ/2 + (ξ/2)(j−1−k)ℓ}` (for `ℓ` large: `ξℓe^{εℓ/2}/(1 − e^{−ξℓ/2}) ≤ e^{εℓ}/2`);
* the **lattice count** `#{j : |v₀ + jℓ − x| ≤ ρ} ≤ 2ρ/ℓ + 1` and the **Vitali selection** (`exists_vitali_count`):
  a pairwise separated subfamily `U` of the witness balls with `#T ≤ Σ_{j∈U} (8 r_j/ℓ + 1)` (Mathlib's Vitali covering
  lemma for closed balls, enlargement `4`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ConformalDimension.Radial.PB10

/-! ### The envelope of a general function -/

/-- The envelope `ξ ∫_{−∞}^u e^{−ξ(u−w)} g(w) dw` of `g : ℝ → [0, ∞]`. -/
def envRg (ξ : ℝ) (g : ℝ → ℝ≥0∞) (u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ξ * ∫⁻ w in Iic u, ENNReal.ofReal (Real.exp (-(ξ * (u - w)))) * g w

theorem envR_eq_envRg {d : ℕ} [NeZero d] (L : HigherDimLQGMetric.DistRd d → HigherDimLQGMetric.ContMetric d)
    (a γ ξ : ℝ) (ω : envSpace d) (u : ℝ) :
    envR L a γ ξ ω u = envRg ξ (fun w => Marks.envMark L a γ ξ (tClock ξ a ω w) ω) u := rfl

/-- The now part `ξ ∫_{v₀}^{u} e^{−ξ(u−w)} g(w) dw`. -/
def nowPart (ξ : ℝ) (g : ℝ → ℝ≥0∞) (v₀ u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ξ * ∫⁻ w in Ioc v₀ u, ENNReal.ofReal (Real.exp (-(ξ * (u - w)))) * g w

/-- **Past/now decomposition**: `R(v₀ + s) = e^{−ξs} R(v₀) + now(v₀, v₀ + s)` for `s ≥ 0`. -/
theorem envRg_add (ξ : ℝ) (g : ℝ → ℝ≥0∞) (v₀ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    envRg ξ g (v₀ + s) = ENNReal.ofReal (Real.exp (-(ξ * s))) * envRg ξ g v₀ + nowPart ξ g v₀ (v₀ + s) := by
  have e : ∫⁻ w in Iic v₀, ENNReal.ofReal (Real.exp (-(ξ * (v₀ + s - w)))) * g w =
      ENNReal.ofReal (Real.exp (-(ξ * s))) * ∫⁻ w in Iic v₀, ENNReal.ofReal (Real.exp (-(ξ * (v₀ - w)))) * g w := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun w => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3
    ring
  rw [envRg, nowPart, ← Iic_union_Ioc_eq_Iic (show v₀ ≤ v₀ + s by linarith),
    lintegral_union measurableSet_Ioc (Iic_disjoint_Ioc le_rfl), mul_add, e, envRg]
  ring

/-- The now part over `(v₀, v₀ + jℓ]` is the sum over the cells `(v₀ + kℓ, v₀ + (k+1)ℓ]`, `k < j`. -/
theorem lintegral_Ioc_eq_sum_cells (F : ℝ → ℝ≥0∞) (v₀ : ℝ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (j : ℕ) :
    ∫⁻ w in Ioc v₀ (v₀ + j * ℓ), F w =
      ∑ k ∈ Finset.range j, ∫⁻ w in Ioc (v₀ + k * ℓ) (v₀ + (k + 1) * ℓ), F w := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ← ih, ← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
    push_cast
    rw [Ioc_union_Ioc_eq_Ioc (by nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) (by nlinarith)]

/-! ### The witness lemma -/

/-- **Witness lemma** (blueprint B §B9 (a), now part): if `ξℓe^{εℓ/2}/(1 − e^{−ξℓ/2}) ≤ e^{εℓ}/2` and the now part at
`v₀ + jℓ` exceeds `e^{εℓ}/2`, then some cell `k < j` contains `w` with `g(w) > e^{εℓ/2 + (ξ/2)(j−1−k)ℓ}`. -/
theorem exists_witness {ξ ε ℓ : ℝ} (hξ : 0 < ξ) (hℓ : 0 < ℓ)
    (hsize : ξ * ℓ * Real.exp (ε * ℓ / 2) / (1 - Real.exp (-(ξ / 2 * ℓ))) ≤ Real.exp (ε * ℓ) / 2)
    (g : ℝ → ℝ≥0∞) (v₀ : ℝ) {j : ℕ}
    (h : ENNReal.ofReal (Real.exp (ε * ℓ) / 2) < nowPart ξ g v₀ (v₀ + j * ℓ)) :
    ∃ k < j, ∃ w ∈ Ioc (v₀ + k * ℓ) (v₀ + (k + 1) * ℓ),
      ENNReal.ofReal (Real.exp (ε * ℓ / 2 + ξ / 2 * ((j - 1 - k : ℕ) : ℝ) * ℓ)) < g w := by
  by_contra hcon
  push Not at hcon
  refine absurd h (not_lt.2 ?_)
  set r := Real.exp (-(ξ / 2 * ℓ)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  -- cell bound
  have hcell : ∀ k ∈ Finset.range j, ∫⁻ w in Ioc (v₀ + k * ℓ) (v₀ + (k + 1) * ℓ),
      ENNReal.ofReal (Real.exp (-(ξ * (v₀ + j * ℓ - w)))) * g w ≤
        ENNReal.ofReal (Real.exp (ε * ℓ / 2) * r ^ (j - 1 - k) * ℓ) := by
    intro k hk
    have hkj : k < j := Finset.mem_range.1 hk
    have hjk : ((j - 1 - k : ℕ) : ℝ) = (j : ℝ) - 1 - k := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have hpt : ∀ w ∈ Ioc (v₀ + k * ℓ) (v₀ + (k + 1) * ℓ),
        ENNReal.ofReal (Real.exp (-(ξ * (v₀ + j * ℓ - w)))) * g w ≤
          ENNReal.ofReal (Real.exp (ε * ℓ / 2) * r ^ (j - 1 - k)) := by
      intro w hw
      have h1 := hcon k hkj w hw
      calc ENNReal.ofReal (Real.exp (-(ξ * (v₀ + j * ℓ - w)))) * g w
          ≤ ENNReal.ofReal (Real.exp (-(ξ * (v₀ + j * ℓ - w)))) *
              ENNReal.ofReal (Real.exp (ε * ℓ / 2 + ξ / 2 * ((j - 1 - k : ℕ) : ℝ) * ℓ)) := by gcongr
        _ = ENNReal.ofReal (Real.exp (-(ξ * (v₀ + j * ℓ - w)) +
              (ε * ℓ / 2 + ξ / 2 * ((j - 1 - k : ℕ) : ℝ) * ℓ))) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        _ ≤ ENNReal.ofReal (Real.exp (ε * ℓ / 2) * r ^ (j - 1 - k)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hr, ← Real.exp_nat_mul, ← Real.exp_add, hjk]
            refine Real.exp_le_exp.2 ?_
            have hw2 := hw.2
            nlinarith
    calc ∫⁻ w in Ioc (v₀ + k * ℓ) (v₀ + (k + 1) * ℓ),
          ENNReal.ofReal (Real.exp (-(ξ * (v₀ + j * ℓ - w)))) * g w
        ≤ ∫⁻ _ in Ioc (v₀ + k * ℓ) (v₀ + (k + 1) * ℓ), ENNReal.ofReal (Real.exp (ε * ℓ / 2) * r ^ (j - 1 - k)) :=
          setLIntegral_mono' measurableSet_Ioc hpt
      _ = ENNReal.ofReal (Real.exp (ε * ℓ / 2) * r ^ (j - 1 - k) * ℓ) := by
          rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
  have hgeom : ∑ k ∈ Finset.range j, r ^ (j - 1 - k) ≤ 1 / (1 - r) := by
    rw [Finset.sum_range_reflect (fun i => r ^ i) j, Finset.range_eq_Ico]
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := j) hr0 hr1
    simpa using this
  rw [nowPart, lintegral_Ioc_eq_sum_cells _ v₀ hℓ.le j]
  calc ENNReal.ofReal ξ * ∑ k ∈ Finset.range j, ∫⁻ w in Ioc (v₀ + k * ℓ) (v₀ + (k + 1) * ℓ),
        ENNReal.ofReal (Real.exp (-(ξ * (v₀ + j * ℓ - w)))) * g w
      ≤ ENNReal.ofReal ξ * ∑ k ∈ Finset.range j, ENNReal.ofReal (Real.exp (ε * ℓ / 2) * r ^ (j - 1 - k) * ℓ) :=
        by gcongr with k hk; exact hcell k hk
    _ = ENNReal.ofReal (ξ * ℓ * Real.exp (ε * ℓ / 2) * ∑ k ∈ Finset.range j, r ^ (j - 1 - k)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity), ← ENNReal.ofReal_mul hξ.le,
          Finset.mul_sum, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ ENNReal.ofReal (Real.exp (ε * ℓ) / 2) := by
        refine ENNReal.ofReal_le_ofReal (le_trans ?_ hsize)
        rw [div_eq_mul_one_div (ξ * ℓ * Real.exp (ε * ℓ / 2))]
        exact mul_le_mul_of_nonneg_left hgeom (by positivity)

/-! ### Counting lattice points and the Vitali selection -/

/-- `#{j ∈ T : |v₀ + jℓ − x| ≤ ρ} ≤ 2ρ/ℓ + 1`. -/
theorem card_filter_abs_le (T : Finset ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) (v₀ x : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ((T.filter fun j : ℕ => |v₀ + j * ℓ - x| ≤ ρ).card : ℝ) ≤ 2 * ρ / ℓ + 1 := by
  set F := T.filter fun j : ℕ => |v₀ + j * ℓ - x| ≤ ρ with hF
  rcases F.eq_empty_or_nonempty with hE | hne
  · rw [hE, Finset.card_empty, Nat.cast_zero]; positivity
  set j₀ := F.min' hne with hj₀
  have hj₀F : j₀ ∈ F := F.min'_mem hne
  have hsub : F ⊆ Finset.Icc j₀ (j₀ + ⌊2 * ρ / ℓ⌋₊) := by
    intro j hj
    have hle : j₀ ≤ j := F.min'_le j hj
    refine Finset.mem_Icc.2 ⟨hle, ?_⟩
    have h1 := (Finset.mem_filter.1 hj).2
    have h2 := (Finset.mem_filter.1 hj₀F).2
    have hdiff : ((j - j₀ : ℕ) : ℝ) ≤ 2 * ρ / ℓ := by
      rw [Nat.cast_sub hle, le_div_iff₀ hℓ]
      have := abs_le.1 h1
      have := abs_le.1 h2
      nlinarith
    have := Nat.le_floor hdiff
    omega
  calc (F.card : ℝ) ≤ ((Finset.Icc j₀ (j₀ + ⌊2 * ρ / ℓ⌋₊)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ = (⌊2 * ρ / ℓ⌋₊ : ℝ) + 1 := by
        rw [Nat.card_Icc, show j₀ + ⌊2 * ρ / ℓ⌋₊ + 1 - j₀ = ⌊2 * ρ / ℓ⌋₊ + 1 by omega]; push_cast; ring
    _ ≤ 2 * ρ / ℓ + 1 := by gcongr; exact Nat.floor_le (by positivity)

/-- **Vitali selection with counting** (blueprint B §B9 (a), greedy selection): for a finite set `T` of indices
with balls `B_j = [x_j − r_j, x_j + r_j]` (`r_j ≥ 0`) containing the points `v₀ + jℓ`, there is `U ⊆ T` whose balls
are pairwise strictly separated (`r_i + r_j < |x_i − x_j|`) with `#T ≤ Σ_{j ∈ U} (8 r_j/ℓ + 1)`. -/
theorem exists_vitali_count (T : Finset ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) (v₀ : ℝ) (x r : ℕ → ℝ)
    (hr : ∀ j ∈ T, 0 ≤ r j) (hpt : ∀ j ∈ T, |v₀ + j * ℓ - x j| ≤ r j) :
    ∃ U ⊆ T, (∀ i ∈ U, ∀ j ∈ U, i ≠ j → r i + r j < |x i - x j|) ∧
      (T.card : ℝ) ≤ ∑ j ∈ U, (8 * r j / ℓ + 1) := by
  classical
  obtain ⟨u, hu, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    (↑T : Set ℕ) x r (∑ j ∈ T, r j)
    (fun j hj => Finset.single_le_sum (fun i hi => hr i hi) (Finset.mem_coe.1 hj)) 4 (by norm_num)
  set U := T.filter (· ∈ u) with hU
  have hUu : ∀ j, j ∈ U ↔ j ∈ u := fun j => by
    rw [hU, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_coe.1 (hu h), h⟩⟩
  refine ⟨U, Finset.filter_subset _ _, fun i hi j hj hij => ?_, ?_⟩
  · have hd := hdisj ((hUu i).1 hi) ((hUu j).1 hj) hij
    have hri := hr i (Finset.mem_filter.1 hi).1
    have hrj := hr j (Finset.mem_filter.1 hj).1
    rw [Function.onFun, disjoint_closedBall_closedBall_iff hri hrj, Real.dist_eq] at hd
    exact hd
  · have hsub : T ⊆ U.biUnion fun j' => T.filter fun j : ℕ => |v₀ + j * ℓ - x j'| ≤ 4 * r j' := by
      intro j hj
      obtain ⟨j', hj'u, hball⟩ := hcov j (Finset.mem_coe.2 hj)
      refine Finset.mem_biUnion.2 ⟨j', (hUu j').2 hj'u, Finset.mem_filter.2 ⟨hj, ?_⟩⟩
      have hmem : v₀ + j * ℓ ∈ Metric.closedBall (x j) (r j) := by
        rw [Metric.mem_closedBall, Real.dist_eq]; exact hpt j hj
      have := hball hmem
      rwa [Metric.mem_closedBall, Real.dist_eq] at this
    calc (T.card : ℝ) ≤ ((U.biUnion fun j' => T.filter fun j : ℕ => |v₀ + j * ℓ - x j'| ≤ 4 * r j').card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ j' ∈ U, ((T.filter fun j : ℕ => |v₀ + j * ℓ - x j'| ≤ 4 * r j').card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ j' ∈ U, (8 * r j' / ℓ + 1) := by
          refine Finset.sum_le_sum fun j' hj' => ?_
          have := card_filter_abs_le T hℓ v₀ (x j')
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (hr j' (Finset.mem_filter.1 hj').1))
          calc _ ≤ 2 * (4 * r j') / ℓ + 1 := this
            _ = 8 * r j' / ℓ + 1 := by ring

end ConformalDimension.Radial.PB10
