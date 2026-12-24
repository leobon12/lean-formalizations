import SubcriticalLimit.BrBridge

/-!
# The witness estimate in the proof of Proposition 4.2

For a Gaussian walk `S` with deficit `V k = q k - S k`: the probability that `V ≥ a log N` on `[N, n]`, `V n ≤ b log N` and `V k ≤ b log N`
for at least `s` times in `[N, n]` is at most `C exp (-c₁ s / (log N)²) * exp (-q² n / 2 + q b log N)`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace SubcriticalLimit.Br

universe u

/-- The witness event for one walk and one end time. -/
def Witness (q a b s : ℝ) (N n : ℕ) (S : ℕ → ℝ) : Prop :=
  (∀ k ∈ Icc N n, a * Real.log N ≤ q * k - S k) ∧ q * n - S n ≤ b * Real.log N ∧
    s ≤ #{k ∈ Icc N n | q * k - S k ≤ b * Real.log N}

/-- Lemma 4.1 for the bridge `S k - (k / n) S n` of a Gaussian walk. -/
theorem walk_bridge_visits {a b : ℝ} (ha : 0 < a) (hab : a < b) : ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 < C ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {S : ℕ → Ω → ℝ} {N n : ℕ}, 2 ≤ N → N ≤ n → IsWalk μ S →
      ∀ v : ℝ, a * Real.log N ≤ v → v ≤ b * Real.log N → ∀ s : ℝ,
        μ {ω | (∀ k ∈ Icc N n, S k ω - k / n * S n ω ≤ k * v / n - a * Real.log N) ∧
            s ≤ #{k ∈ Icc N n | k * v / n - b * Real.log N ≤ S k ω - k / n * S n ω}} ≤
          ENNReal.ofReal (C * Real.exp (-(c₁ * (s / Real.log N ^ 2)))) := by
  obtain ⟨c₁, C, hc, hC, h⟩ := bridge_visits.{u} ha hab
  exact ⟨c₁, C, hc, hC, fun hN hNn hS v hv hv' s => h hN hNn (hS.isBridge (by omega)) v hv hv' s⟩

/-- Chernoff bound for the endpoint. -/
theorem endpoint_le {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {S : ℕ → Ω → ℝ} (hS : IsWalk μ S) {q : ℝ}
    (hq : 0 ≤ q) (n : ℕ) (r : ℝ) : μ {ω | q * n - S n ω ≤ r} ≤ ENNReal.ofReal (Real.exp (-(q ^ 2 * n / 2) + q * r)) := by
  have hm := memLp_of_gauss hS.gauss n
  have hae := hm.aestronglyMeasurable.aemeasurable
  have hlaw : HasLaw (S n) (gaussianReal 0 n) μ := by
    refine ⟨hae, ?_⟩
    rw [(hS.gauss.hasGaussianLaw_eval n).map_eq_gaussianReal, hS.mean, ← covariance_self hae, hS.cov n n le_rfl]
    simp
  have hmgf := mgf_gaussianReal hlaw q
  have hint : Integrable (fun ω => Real.exp (q * S n ω)) μ := by
    rw [← mgf_pos_iff, hmgf]; exact Real.exp_pos _
  have h := measure_ge_le_exp_mul_mgf (μ := μ) (X := S n) (q * n - r) hq hint
  rw [hmgf] at h
  have h2 : {ω | q * n - S n ω ≤ r} = {ω | q * n - r ≤ S n ω} := by
    ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro <;> linarith
  rw [h2, ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (h.trans (le_of_eq ?_))
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

/-- **The witness estimate.** -/
theorem witness_le {a b : ℝ} (ha : 0 < a) (hab : a < b) : ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 < C ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {S : ℕ → Ω → ℝ} {N n : ℕ}, 2 ≤ N → N ≤ n → IsWalk μ S →
      ∀ q s : ℝ, 0 ≤ q → μ {ω | Witness q a b s N n fun k => S k ω} ≤
        ENNReal.ofReal (C * Real.exp (-(c₁ * (s / Real.log N ^ 2))) * Real.exp (-(q ^ 2 * n / 2) + q * (b * Real.log N))) := by
  obtain ⟨c₁, C, hc, hC, h⟩ := walk_bridge_visits.{u} ha hab
  refine ⟨c₁, C, hc, hC, ?_⟩
  intro Ω _ μ _ S N n hN hNn hS q s hq
  classical
  have hn : 1 ≤ n := by omega
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  set l := Real.log N
  have hm := fun k => (memLp_of_gauss hS.gauss k).aestronglyMeasurable.aemeasurable
  -- the pair (endpoint, bridge)
  let F := Set.Iic n → ℝ
  let Z : Ω → F := fun ω k => S k ω - (k : ℕ) / n * S n ω
  have hZ : AEMeasurable Z μ := AEMeasurable.of_eval fun k => (hm k).sub ((hm n).const_mul _)
  let A : Set ℝ := {y | a * l ≤ q * n - y ∧ q * n - y ≤ b * l}
  have hA : MeasurableSet A := by
    have h1 : Measurable fun y : ℝ => q * n - y := by fun_prop
    exact (measurableSet_le measurable_const h1).inter (measurableSet_le h1 measurable_const)
  let ev : ℕ → F → ℝ := fun k z => if hk : k ≤ n then z ⟨k, hk⟩ else 0
  have hev : ∀ k, Measurable (ev k) := fun k => by
    dsimp only [ev]; split_ifs with hk
    · exact measurable_pi_apply _
    · exact measurable_const
  let D : Set (ℝ × F) := {p | (∀ k ∈ Icc N n, ev k p.2 ≤ k * (q * n - p.1) / n - a * l) ∧
    s ≤ ∑ k ∈ Icc N n, if k * (q * n - p.1) / n - b * l ≤ ev k p.2 then (1 : ℝ) else 0}
  have hD : MeasurableSet D := by
    have h2 : ∀ k, Measurable fun p : ℝ × F => ev k p.2 := fun k => (hev k).comp measurable_snd
    have e : D = (⋂ k ∈ Icc N n, {p : ℝ × F | ev k p.2 ≤ k * (q * n - p.1) / n - a * l}) ∩
        {p : ℝ × F | s ≤ ∑ k ∈ Icc N n, if k * (q * n - p.1) / n - b * l ≤ ev k p.2 then (1 : ℝ) else 0} := by
      ext p; simp [D]
    rw [e]
    refine MeasurableSet.inter (Finset.measurableSet_biInter _ fun k _ => measurableSet_le (h2 k) (by fun_prop)) ?_
    refine measurableSet_le measurable_const (Finset.measurable_sum _ fun k _ => ?_)
    exact Measurable.ite (measurableSet_le (by fun_prop) (h2 k)) measurable_const measurable_const
  have hevZ : ∀ k ∈ Icc N n, ∀ ω, ev k (Z ω) = S k ω - k / n * S n ω := fun k hk ω => by
    simp [ev, Z, (mem_Icc.1 hk).2]
  have main := indep_bound (hm n) hZ (hS.indep_endpoint hn) hA hD
    (g := ENNReal.ofReal (C * Real.exp (-(c₁ * (s / l ^ 2))))) fun y hy => by
      refine (measure_mono fun ω hω => ?_).trans (h hN hNn hS (q * n - y) hy.1 hy.2 s)
      obtain ⟨h1, h2⟩ := hω
      refine ⟨fun k hk => ?_, ?_⟩
      · rw [← hevZ k hk]; exact h1 k hk
      · refine h2.trans (le_of_eq ?_)
        rw [sum_boole]
        congr 2
        exact filter_congr fun k hk => by rw [hevZ k hk]
  refine (measure_mono fun ω hω => ?_).trans (main.trans ?_)
  · obtain ⟨h1, h2, h3⟩ := hω
    have hk : ∀ k : ℕ, (k : ℝ) * (q * n - S n ω) / n = q * k - k / n * S n ω := fun k => by field_simp
    refine ⟨⟨h1 n (mem_Icc.2 ⟨hNn, le_rfl⟩), h2⟩, fun k hk' => ?_, h3.trans (le_of_eq ?_)⟩
    · have := h1 k hk'
      rw [hevZ k hk']; simp only [hk]; linarith
    · rw [sum_boole]
      congr 2
      refine filter_congr fun k hk' => ?_
      rw [hevZ k hk']; simp only [hk]
      constructor <;> intro <;> linarith
  · rw [ENNReal.ofReal_mul (p := C * Real.exp (-(c₁ * (s / l ^ 2)))) (by positivity)]
    refine mul_le_mul_right ((measure_mono fun ω hω => ?_).trans (endpoint_le hS hq n (b * l))) _
    exact hω.2

end SubcriticalLimit.Br
