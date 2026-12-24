import ThickPoints.McNum
import ThickPoints.McWalk

/-! Step H9, part 3: H7 at the limit point and over the grid, H6 and H8 for the net. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open scoped RealInnerProductSpace NNReal ENNReal

namespace ThickPoints.Mc
open RT7

/-! ### One point, at the limit -/

/-- The bound of H7 passes to the limit of the walk. -/
lemma lim_bound {d m : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {j : Space m →ₗᵢ[ℝ] Space d} {J : ℕ} {ℓ₀ θ : ℝ}
    {g : ℕ → Space d → Ω → Space m} {Z : ℕ → Space d → Ω → ℝ} (hZ : ∀ i ω, Continuous fun x => Z i x ω) (hJ : 1 ≤ J) (hℓ : 0 < ℓ₀) (hθ : 0 < θ)
    (x : Space d) (n : ℕ) (s : ℝ) (ε : ℝ≥0∞) (h : ∀ N, n ≤ N → P {ω | ∑ i ∈ Finset.range n, Z i (walk j J ℓ₀ θ g x ω N) ω ≤ s} ≤ ε) :
    P {ω | ∑ i ∈ Finset.range n, Z i (lim j J ℓ₀ θ g x ω) ω < s} ≤ ε := by
  let A : ℕ → Set Ω := fun L => {ω | ∀ N ≥ L, ∑ i ∈ Finset.range n, Z i (walk j J ℓ₀ θ g x ω N) ω ≤ s}
  have hA : Monotone A := fun L L' hL ω hω N hN => hω N (hL.trans hN)
  have hsub : {ω | ∑ i ∈ Finset.range n, Z i (lim j J ℓ₀ θ g x ω) ω < s} ⊆ ⋃ L, A L := by
    intro ω hω
    have hc : Continuous fun y => ∑ i ∈ Finset.range n, Z i y ω := continuous_finsetSum _ fun i _ => hZ i ω
    have ht := (hc.tendsto _).comp (tendsto_walk (j := j) (g := g) x ω hJ hℓ hθ)
    obtain ⟨L, hL⟩ := eventually_atTop.1 (ht.eventually_lt_const hω)
    exact mem_iUnion.2 ⟨L, fun N hN => (hL N hN).le⟩
  refine (measure_mono hsub).trans ?_
  rw [hA.measure_iUnion]
  refine iSup_le fun L => le_trans (measure_mono ?_) (h (max L n) (le_max_right _ _))
  exact fun ω hω => hω (max L n) (le_max_left _ _)

/-! ### The step -/

/-- **H9**, from the steps H4, H6, H7, H8. -/
theorem main_H9 (h4 : StH4) (h6 : StH6) (h7 : StH7) (h8 : StH8) : StH9 := by
  intro σ₀ σ₁ M hσ₀ hσ₁ hM
  obtain ⟨J, θ, η, a, m₀, hJ, hθ, hθ', hη, ha, hm₀, hgood⟩ := h4 σ₀ σ₁ M hσ₀ hσ₁ hM
  set Λ : ℝ := 4 * θ ^ 2 * M ^ 2 + 1 / 2 with hΛ
  obtain ⟨Q, hQ⟩ := exists_nat_ge (2 * (Real.exp Λ * 2 ^ J))
  have hE1 : 1 ≤ Real.exp Λ * 2 ^ J := one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) (one_le_pow₀ (by norm_num))
  have hQ2 : (2 : ℝ) ≤ Q := by linarith
  have hQ1 : (1 : ℝ) ≤ Q := by linarith
  have hL : 0 < Real.log ((Q : ℝ) ^ 2) := Real.log_pos (by nlinarith)
  have hb : 0 < a * η := mul_pos ha hη
  have hm₀' : (0 : ℝ) < m₀ := by exact_mod_cast hm₀
  refine ⟨J, η, min (1 / 4) (min (3 / (4 * m₀)) (3 * (a * η) / (8 * Real.log ((Q : ℝ) ^ 2)))), hJ, hη, by positivity, min_le_left _ _, ?_⟩
  intro d k hk hkd Ω _ P _ hor ver ℓ₀ σ Z g hℓ hσ hS c
  obtain ⟨hd1, hd2, hd3⟩ := number_dim hk hb.le hL hm₀ (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) hkd
  have hm1 : 1 ≤ d - k := by omega
  have hσ' : 0 < σ := hσ₀.trans_le hσ.1
  let x₀ : Space k → Space d := fun v => c + ℓ₀ • hor v
  have hx₀ : Continuous x₀ := by fun_prop
  have hxd : ∀ v v', ‖x₀ v - x₀ v'‖ = ℓ₀ * ‖v - v'‖ := fun v v' => by
    simp only [x₀, add_sub_add_left_eq_sub, ← smul_sub, ← map_sub, norm_smul, hor.norm_map, Real.norm_of_nonneg hℓ.le]
  let ν : ℕ → ℕ := fun n => (Q ^ 2) ^ n
  have hν : ∀ n, 1 ≤ ν n := fun n => Nat.one_le_pow _ _ (pow_pos (by exact_mod_cast (by linarith : (0 : ℝ) < Q)) 2)
  have hνc : ∀ n, ((ν n : ℕ) : ℝ) = ((Q : ℝ) ^ 2) ^ n := fun n => by simp [ν]
  -- the values at the points of the grid
  have hA : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ {ω | ∃ v ∈ grid k (ν n), ω ∈ {ω | ∑ i ∈ Finset.range n, Z i (lim ver J ℓ₀ θ g (x₀ v) ω) ω < η * n * √(d - k : ℕ)}} := by
    have hr : Real.exp (-(a * η * (d - k : ℕ) / 2)) < 1 := by
      have h0 : (0 : ℝ) < (d - k : ℕ) := by exact_mod_cast hm1
      have h1 := mul_pos hb h0
      rw [← Real.exp_zero, Real.exp_lt_exp]
      linarith
    refine borel_cantelli _ (2 ^ k) _ (Real.exp_pos _).le hr fun n => ?_
    · refine (grid_union _ (Real.exp (-(a * η * (d - k : ℕ) * n))) fun v => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
      · exact lim_bound hS.contZ hJ hℓ hθ _ n _ _ fun N hN =>
          h7 d (d - k) hm1 Ω P ver J ℓ₀ σ M θ η a Z g hJ hℓ hσ' hM hθ hθ' hη ha hS (hgood _ hd2 σ hσ) (x₀ v) n N hN
      · rw [hνc]; exact number_grid hQ1 hd3 n
  -- the net
  obtain ⟨C, hC, h6'⟩ := h6 k (d - k) hk (by omega)
  have hB : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ {ω | ¬ ∀ v ∈ box k, ∃ v₀ ∈ grid k (ν n), (∀ i, |v i - v₀ i| ≤ 2 / (ν n : ℕ)) ∧
      ‖walk ver J ℓ₀ θ g (x₀ v) ω n - walk ver J ℓ₀ θ g (x₀ v₀) ω n‖ ≤ ell J ℓ₀ n} := by
    refine borel_cantelli _ C (1 / 2) (by norm_num) (by norm_num) fun n => ?_
    refine (h6' d Ω P (fun v ω => walk ver J ℓ₀ θ g (x₀ v) ω n) (Real.exp (Λ * (d - k : ℕ) * n) * ℓ₀ ^ (d - k)) (by positivity)
      (fun v => measurable_walk hS.contG hS.measG _ n) (fun ω => ((continuous_walk hS.contG ω n).comp hx₀).continuousOn) (fun v _ v' _ => ?_)
      (ν n) (ell J ℓ₀ n) (hν n) (ell_pos hℓ n)).trans (ENNReal.ofReal_le_ofReal ?_)
    · refine (h8 d (d - k) hm1 Ω P ver J ℓ₀ σ M θ Z g hℓ hσ' hM hθ hS (x₀ v) (x₀ v') n).trans (le_of_eq ?_)
      rw [hxd, mul_pow, ← mul_assoc (Real.exp _)]
    · rw [hνc]; exact number_net hC hℓ hm1 (by omega) hQ hQ1 n
  filter_upwards [hA, hB] with ω hωA hωB
  refine ⟨fun v => disp ver J ℓ₀ θ g (x₀ v) ω, ((continuous_disp hS.contG hJ hℓ hθ ω).comp hx₀).continuousOn, fun v _ => norm_disp_le hJ hℓ hθ hθ' _ _, ?_⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hωA.and hωB)
  refine ⟨n₀, fun n hn v hv => ?_⟩
  obtain ⟨h1, h2⟩ := hn₀ n hn
  simp only [not_not, not_exists, not_and, not_lt] at h1 h2
  obtain ⟨v₀, hv₀, -, h3⟩ := h2 v hv
  refine ⟨v₀, grid_subset_box (hν n) hv₀, ?_, h1 v₀ hv₀⟩
  have e1 := norm_walk_sub_lim_le (j := ver) (g := g) hJ hℓ hθ hθ' (x₀ v) ω n
  have e2 := norm_walk_sub_lim_le (j := ver) (g := g) hJ hℓ hθ hθ' (x₀ v₀) ω n
  change ‖lim ver J ℓ₀ θ g (x₀ v) ω - lim ver J ℓ₀ θ g (x₀ v₀) ω‖ ≤ _
  have e3 : lim ver J ℓ₀ θ g (x₀ v) ω - lim ver J ℓ₀ θ g (x₀ v₀) ω = -(walk ver J ℓ₀ θ g (x₀ v) ω n - lim ver J ℓ₀ θ g (x₀ v) ω)
      + (walk ver J ℓ₀ θ g (x₀ v) ω n - walk ver J ℓ₀ θ g (x₀ v₀) ω n) + (walk ver J ℓ₀ θ g (x₀ v₀) ω n - lim ver J ℓ₀ θ g (x₀ v₀) ω) := by abel
  rw [e3]
  refine (norm_add₃_le).trans ?_
  rw [norm_neg]
  linarith

end ThickPoints.Mc
