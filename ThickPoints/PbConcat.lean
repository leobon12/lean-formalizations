import ThickPoints.SkelRT4

/-! Infinite concatenation of paths (step P2b), in every topological space. -/

set_option autoImplicit false
noncomputable section
open Filter Topology Set
open PositiveQMetric
open scoped unitInterval NNReal

namespace ThickPoints.Pb

variable {X : Type*} [TopologicalSpace X]

/-- The value at time `t ≥ 0` of the concatenation: the piece number `⌊t⌋` at time `t - ⌊t⌋`. -/
def concatFun {z : ℕ → X} (β : ∀ n, Path (z n) (z (n + 1))) (t : ℝ≥0) : X := (β ⌊t⌋₊).extend ((t : ℝ) - ⌊t⌋₊)

theorem concatFun_eq {z : ℕ → X} (β : ∀ n, Path (z n) (z (n + 1))) (n : ℕ) {t : ℝ≥0} (h1 : (n : ℝ≥0) ≤ t) (h2 : t ≤ n + 1) :
    concatFun β t = (β n).extend ((t : ℝ) - n) := by
  rcases h2.lt_or_eq with h | h
  · have : ⌊t⌋₊ = n := (Nat.floor_eq_iff zero_le).2 ⟨h1, h⟩
    unfold concatFun
    generalize ⌊t⌋₊ = m at this ⊢
    subst this
    rfl
  · have hf : ⌊t⌋₊ = n + 1 := by
      rw [h]; exact_mod_cast Nat.floor_natCast (R := ℝ≥0) (n + 1)
    have ht : (t : ℝ) = n + 1 := by rw [h]; push_cast; rfl
    unfold concatFun
    generalize ⌊t⌋₊ = m at hf ⊢
    subst hf
    rw [ht]
    simp

theorem continuous_concatFun {z : ℕ → X} (β : ∀ n, Path (z n) (z (n + 1))) : Continuous (concatFun β) := by
  have hf : LocallyFinite (fun n : ℕ => Icc (n : ℝ≥0) (n + 1)) := by
    intro t
    refine ⟨Iio ((⌊t⌋₊ : ℝ≥0) + 1), Iio_mem_nhds (Nat.lt_floor_add_one t), (Set.finite_Iio (⌊t⌋₊ + 1)).subset ?_⟩
    rintro n ⟨s, hs, hs'⟩
    have : (n : ℝ≥0) < (⌊t⌋₊ : ℝ≥0) + 1 := lt_of_le_of_lt hs.1 hs'
    exact_mod_cast this
  refine hf.continuous (iUnion_eq_univ_iff.2 fun t => ⟨⌊t⌋₊, Nat.floor_le zero_le, (Nat.lt_floor_add_one t).le⟩) (fun n => isClosed_Icc) fun n => ?_
  have hc : Continuous fun t : ℝ≥0 => (β n).extend ((t : ℝ) - n) := (β n).continuous_extend.comp (by fun_prop)
  exact hc.continuousOn.congr fun t ht => concatFun_eq β n ht.1 ht.2

/-- **Infinite concatenation**, exact form: at time `n + s` the curve is at `β n s`. -/
theorem exists_concat {z : ℕ → X} (β : ∀ n, Path (z n) (z (n + 1))) :
    ∃ R : C(ℝ≥0, X), (∀ n : ℕ, R n = z n) ∧ ∀ n : ℕ, ∀ t : ℝ≥0, (n : ℝ≥0) ≤ t → t ≤ n + 1 → ∃ s : I, (s : ℝ) = t - n ∧ R t = β n s := by
  refine ⟨⟨concatFun β, continuous_concatFun β⟩, fun n => ?_, fun n t h1 h2 => ?_⟩
  · show concatFun β n = z n
    rw [concatFun_eq β n le_rfl (by simp)]; simp
  · have h1' : (n : ℝ) ≤ t := by exact_mod_cast h1
    have h2' : (t : ℝ) ≤ n + 1 := by exact_mod_cast h2
    have hs : (t : ℝ) - n ∈ I := ⟨by linarith, by linarith⟩
    exact ⟨⟨_, hs⟩, rfl, (concatFun_eq β n h1 h2).trans (Path.extend_apply _ hs)⟩

/-- **Concatenation of pieces which shrink to a point `x`**, run backwards on `[0,1]`: from `x` to `z 0`; at time `u ≠ 0` on the piece number `n` if `n ≤ 1/u - 1 ≤ n + 1`. -/
theorem exists_concat_limit {z : ℕ → X} (β : ∀ n, Path (z n) (z (n + 1))) (x : X) (hx : ∀ U ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ t, β n t ∈ U) :
    ∃ Γ : C(I, X), Γ 0 = x ∧ Γ 1 = z 0 ∧ ∀ u : I, u ≠ 0 → ∀ n : ℕ, (n : ℝ) ≤ 1 / (u : ℝ) - 1 → 1 / (u : ℝ) - 1 ≤ n + 1 → Γ u ∈ range (β n) := by
  classical
  obtain ⟨R, hR, hR'⟩ := exists_concat β
  let r : I → ℝ≥0 := fun u => Real.toNNReal (1 / (u : ℝ) - 1)
  have hr : ∀ u : I, u ≠ 0 → (r u : ℝ) = 1 / (u : ℝ) - 1 := fun u hu => by
    have hu0 : (0 : ℝ) < u := unitInterval.pos_iff_ne_zero.2 hu
    exact Real.coe_toNNReal _ (sub_nonneg.2 ((one_le_div hu0).2 u.2.2))
  let g : I → X := fun u => if u = 0 then x else R (r u)
  have hg : Continuous g := by
    refine continuous_iff_continuousAt.2 fun u => ?_
    by_cases hu : u = 0
    · subst hu
      show Tendsto g (𝓝 0) (𝓝 (g 0))
      rw [show g 0 = x from ite_eq_left rfl]
      intro U hU
      obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hx U hU)
      have hpos : (0 : ℝ) < 1 / (n₀ + 1) := by positivity
      have hev : ∀ᶠ v : I in 𝓝 0, (v : ℝ) < 1 / (n₀ + 1) := continuous_subtype_val.continuousAt.eventually_lt continuousAt_const (by simpa using hpos)
      show ∀ᶠ v in 𝓝 0, g v ∈ U
      filter_upwards [hev] with v hv
      by_cases hv0 : v = 0
      · simpa [g, hv0] using mem_of_mem_nhds hU
      · have hvp : (0 : ℝ) < v := unitInterval.pos_iff_ne_zero.2 hv0
        have h1 : (n₀ : ℝ) + 1 < 1 / v := by
          rw [lt_div_iff₀ (by positivity)] at hv ⊢; linarith
        have h2 : (n₀ : ℝ) ≤ r v := by rw [hr v hv0]; linarith
        obtain ⟨s, -, hs⟩ := hR' ⌊r v⌋₊ (r v) (Nat.floor_le zero_le) (Nat.lt_floor_add_one _).le
        show g v ∈ U
        rw [show g v = R (r v) from ite_eq_right hv0, hs]
        exact hn₀ _ (Nat.le_floor (by exact_mod_cast h2)) s
    · have hc : ContinuousAt (fun v : I => R (r v)) u := by
        refine R.continuous.continuousAt.comp (continuous_real_toNNReal.continuousAt.comp ?_)
        have : (u : ℝ) ≠ 0 := fun h => hu (Subtype.ext h)
        exact (continuousAt_const.div continuous_subtype_val.continuousAt this).sub continuousAt_const
      refine hc.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hu] with v hv
      exact (ite_eq_right hv).symm
  refine ⟨⟨g, hg⟩, ite_eq_left rfl, ?_, fun u hu n h1 h2 => ?_⟩
  · show g 1 = z 0
    have : r 1 = ((0 : ℕ) : ℝ≥0) := by simp [r]
    rw [show g 1 = R (r 1) from ite_eq_right one_ne_zero, this, hR 0]
  · obtain ⟨s, -, hs⟩ := hR' n (r u) (by rw [← NNReal.coe_le_coe, hr u hu]; exact_mod_cast h1) (by rw [← NNReal.coe_le_coe, hr u hu]; exact_mod_cast h2)
    exact ⟨s, by rw [← hs]; exact (ite_eq_right hu).symm⟩

/-- **Step P2b**: infinite concatenation. -/
theorem main_P2b : RT4.StP2b := by
  intro d z β
  constructor
  · obtain ⟨R, hR, hR'⟩ := exists_concat β
    have h : ∀ n : ℕ, ∀ t : ℝ≥0, (n : ℝ≥0) ≤ t → t ≤ n + 1 → R t ∈ range (β n) := fun n t h1 h2 => by
      obtain ⟨s, -, hs⟩ := hR' n t h1 h2
      exact ⟨s, hs.symm⟩
    exact ⟨R, by simpa using hR 0, h, fun t => ⟨⌊t⌋₊, h _ t (Nat.floor_le zero_le) (Nat.lt_floor_add_one t).le⟩⟩
  · intro x hx
    obtain ⟨Γ, h0, h1, h⟩ := exists_concat_limit β x fun U hU => by
      obtain ⟨δ, hδ, hU⟩ := Metric.mem_nhds_iff.1 hU
      obtain ⟨n₀, hn₀⟩ := hx δ hδ
      exact eventually_atTop.2 ⟨n₀, fun n hn t => hU (by rw [Metric.mem_ball, dist_eq_norm]; exact hn₀ n hn t)⟩
    refine ⟨Γ, h0, h1, fun u hu => ⟨⌊1 / (u : ℝ) - 1⌋₊, h u hu _ (Nat.floor_le ?_) (Nat.lt_floor_add_one _).le⟩⟩
    exact sub_nonneg.2 ((one_le_div (unitInterval.pos_iff_ne_zero.2 hu)).2 u.2.2)

end ThickPoints.Pb
