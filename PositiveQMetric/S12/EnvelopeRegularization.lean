import Mathlib

/-!
# Extended-valued Lipschitz regularizers

SV-12.19, Proposition 12.18, paper text lines 2696–2708. This generic metric
lemma applies to the Euclidean rational-pair embedding. Infima keep infinity;
truncation alone makes every regularizer finite.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace PositiveQMetric
namespace S12
variable {I X : Type*} [MetricSpace X]

/-- The literal truncated infimum of cones, including its harmless zeroth term. -/
def lipschitzEnvelope (q : I → X) (a : I → ℝ≥0∞) (k : ℕ) (z : X) : ℝ≥0∞ :=
  min (k : ℝ≥0∞) (⨅ i, a i + (k : ℝ≥0∞) * edist z (q i))

/-- Lower envelope of an array in the ambient topology. -/
def arrayLowerEnvelope (q : I → X) (a : I → ℝ≥0∞) (z : X) : ℝ≥0∞ :=
  ⨆ r : ℝ, ⨆ (_ : 0 < r), ⨅ i, ⨅ (_ : dist z (q i) < r), a i

theorem lipschitzEnvelope_le_nat (q : I → X) (a : I → ℝ≥0∞) (k : ℕ) (z : X) :
    lipschitzEnvelope q a k z ≤ k := min_le_left _ _

theorem lipschitzEnvelope_lt_top (q : I → X) (a : I → ℝ≥0∞) (k : ℕ) (z : X) :
    lipschitzEnvelope q a k z < ⊤ :=
  (lipschitzEnvelope_le_nat q a k z).trans_lt (by simp)

theorem lipschitzEnvelope_le_cone (q : I → X) (a : I → ℝ≥0∞) (k : ℕ) (z : X) (i : I) :
    lipschitzEnvelope q a k z ≤ a i + k * edist z (q i) :=
  (min_le_right _ _).trans (iInf_le _ i)

theorem lipschitzEnvelope_le_add_edist (q : I → X) (a : I → ℝ≥0∞) (k : ℕ) (x y : X) :
    lipschitzEnvelope q a k x ≤ lipschitzEnvelope q a k y + k * edist x y := by
  unfold lipschitzEnvelope
  rw [min_add]
  apply le_min
  · exact (min_le_left _ _).trans (le_add_right le_rfl)
  · rw [ENNReal.iInf_add]
    apply le_iInf
    intro i
    calc
      min (k : ℝ≥0∞) (⨅ j, a j + k * edist x (q j)) ≤ a i + k * edist x (q i) :=
        (min_le_right _ _).trans (iInf_le _ i)
      _ ≤ a i + k * (edist x y + edist y (q i)) := by gcongr; exact edist_triangle _ _ _
      _ = a i + k * edist y (q i) + k * edist x y := by rw [mul_add]; ac_rfl

/-- The finite regularizer has its asserted real-valued Lipschitz bound. -/
theorem lipschitzWith_lipschitzEnvelope (q : I → X) (a : I → ℝ≥0∞) (k : ℕ) :
    LipschitzWith (k : ℝ≥0) (fun z => (lipschitzEnvelope q a k z).toReal) := by
  apply LipschitzWith.of_le_add_mul
  intro x y
  have h := ENNReal.toReal_le_add (lipschitzEnvelope_le_add_edist q a k x y)
    (ne_of_lt (lipschitzEnvelope_lt_top q a k y))
    (ENNReal.mul_ne_top (by simp) (edist_ne_top _ _))
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, edist_dist, ENNReal.toReal_ofReal (dist_nonneg : 0 ≤ dist x y),
    NNReal.coe_natCast] using h

theorem continuous_lipschitzEnvelope (q : I → X) (a : I → ℝ≥0∞) (k : ℕ) :
    Continuous (lipschitzEnvelope q a k) :=
  continuous_of_le_add_edist k (by simp)
    (lipschitzEnvelope_le_add_edist q a k)

theorem monotone_lipschitzEnvelope (q : I → X) (a : I → ℝ≥0∞) (z : X) :
    Monotone (fun k => lipschitzEnvelope q a k z) := by
  intro k l h
  apply min_le_min (by exact_mod_cast h)
  apply iInf_mono
  intro i
  gcongr

theorem measurable_lipschitzEnvelope [Countable I] (q : I → X) (k : ℕ) (z : X) :
    Measurable (fun a : I → ℝ≥0∞ => lipschitzEnvelope q a k z) := by
  apply Measurable.min measurable_const
  exact Measurable.iInf fun i => (measurable_pi_apply i).add_const _

theorem lipschitzEnvelope_le_lower_add (q : I → X) (a : I → ℝ≥0∞)
    (k : ℕ) (z : X) {r : ℝ} (hr : 0 < r) :
    lipschitzEnvelope q a k z ≤ arrayLowerEnvelope q a z + k * ENNReal.ofReal r := by
  have hlocal : lipschitzEnvelope q a k z ≤
      (⨅ i, ⨅ (_ : dist z (q i) < r), a i) + k * ENNReal.ofReal r := by
    rw [ENNReal.iInf_add]
    apply le_iInf
    intro i
    rw [ENNReal.iInf_add]
    apply le_iInf
    intro hi
    apply (lipschitzEnvelope_le_cone q a k z i).trans
    gcongr
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal hi.le
  apply hlocal.trans
  gcongr
  exact le_iSup₂_of_le r hr le_rfl

theorem lipschitzEnvelope_le_arrayLowerEnvelope (q : I → X) (a : I → ℝ≥0∞)
    (k : ℕ) (z : X) : lipschitzEnvelope q a k z ≤ arrayLowerEnvelope q a z := by
  have ht : Tendsto (fun r : ℝ => arrayLowerEnvelope q a z + k * ENNReal.ofReal r)
      (𝓝[>] 0) (𝓝 (arrayLowerEnvelope q a z)) := by
    have hmul := (ENNReal.continuous_const_mul (a := (k : ℝ≥0∞)) (by simp)).tendsto 0
    have hof : Tendsto ENNReal.ofReal (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0∞)) := by
      simpa only [ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using tendsto_const_nhds.add (hmul.comp hof)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact lipschitzEnvelope_le_lower_add q a k z hr

theorem arrayLowerEnvelope_eq_iSup_lipschitzEnvelope
    (q : I → X) (a : I → ℝ≥0∞) (z : X) :
    arrayLowerEnvelope q a z = ⨆ k, lipschitzEnvelope q a k z := by
  apply le_antisymm
  · apply iSup₂_le
    intro r hr
    apply le_of_forall_lt_imp_le_of_dense
    intro b hb
    have hbtop : b ≠ ⊤ := ne_top_of_lt hb
    obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hbtop
    obtain ⟨l, hl⟩ := ENNReal.exists_nat_mul_gt
      (show ENNReal.ofReal r ≠ 0 by simpa using hr) hbtop
    let n := max k l
    apply le_iSup_of_le n
    apply le_min
    · exact hk.le.trans (by exact_mod_cast (le_max_left k l))
    · apply le_iInf
      intro i
      by_cases hi : dist z (q i) < r
      · exact (hb.le.trans (iInf_le_of_le i (iInf_le _ hi))).trans (le_add_right le_rfl)
      · apply (hl.le.trans ?_).trans (le_add_left le_rfl)
        gcongr
        · exact_mod_cast (le_max_right k l)
        · rw [edist_dist]
          exact ENNReal.ofReal_le_ofReal (le_of_not_gt hi)
  · exact iSup_le fun k => lipschitzEnvelope_le_arrayLowerEnvelope q a k z

theorem lowerSemicontinuous_arrayLowerEnvelope (q : I → X) (a : I → ℝ≥0∞) :
    LowerSemicontinuous (arrayLowerEnvelope q a) := by
  have heq : arrayLowerEnvelope q a = fun z => ⨆ k, lipschitzEnvelope q a k z := by
    funext z; exact arrayLowerEnvelope_eq_iSup_lipschitzEnvelope q a z
  rw [heq]
  exact lowerSemicontinuous_iSup fun k => (continuous_lipschitzEnvelope q a k).lowerSemicontinuous

/-- The same lower envelope using exactly the dyadic radii in (12.6). -/
theorem arrayLowerEnvelope_eq_dyadic
    (q : I → X) (a : I → ℝ≥0∞) (z : X) :
    arrayLowerEnvelope q a z =
      ⨆ m : ℕ, ⨅ i, ⨅ (_ : dist z (q i) < (2⁻¹ : ℝ) ^ m), a i := by
  apply le_antisymm
  · apply iSup₂_le
    intro r hr
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (2⁻¹ : ℝ) < 1)
    apply le_iSup_of_le m
    apply le_iInf₂
    intro i hi
    exact iInf_le_of_le i (iInf_le _ (hi.trans hm))
  · apply iSup_le
    intro m
    exact le_iSup₂_of_le ((2⁻¹ : ℝ) ^ m) (pow_pos (by norm_num) m) le_rfl

theorem lipschitzEnvelope_at_index_le (q : I → X) (a : I → ℝ≥0∞)
    (k : ℕ) (i : I) : lipschitzEnvelope q a k (q i) ≤ a i := by
  simpa using lipschitzEnvelope_le_cone q a k (q i) i

/-- Symmetry, or any isometric index relabeling, is preserved before taking
limits. This is used with the swap of the rational pair coordinates. -/
theorem lipschitzEnvelope_isometry
    (q : I → X) (a : I → ℝ≥0∞) (e : X ≃ᵢ X) (σ : I ≃ I)
    (hq : ∀ i, q (σ i) = e (q i)) (ha : ∀ i, a (σ i) = a i)
    (k : ℕ) (z : X) : lipschitzEnvelope q a k (e z) = lipschitzEnvelope q a k z := by
  unfold lipschitzEnvelope
  congr 1
  rw [← Equiv.iInf_comp σ]
  congr 1
  funext i
  rw [ha, hq, e.edist_eq]

theorem arrayLowerEnvelope_isometry
    (q : I → X) (a : I → ℝ≥0∞) (e : X ≃ᵢ X) (σ : I ≃ I)
    (hq : ∀ i, q (σ i) = e (q i)) (ha : ∀ i, a (σ i) = a i)
    (z : X) : arrayLowerEnvelope q a (e z) = arrayLowerEnvelope q a z := by
  simp only [arrayLowerEnvelope_eq_iSup_lipschitzEnvelope,
    lipschitzEnvelope_isometry q a e σ hq ha]

/-- Diagonal zero passes to the envelope by rational diagonal approximation;
this does not assume continuity of the array on the rational points. -/
theorem arrayLowerEnvelope_eq_zero_of_tendsto_zero_indices
    (q : I → X) (a : I → ℝ≥0∞) {z : X} (i : ℕ → I)
    (hi : Tendsto (q ∘ i) atTop (𝓝 z)) (ha : ∀ n, a (i n) = 0) :
    arrayLowerEnvelope q a z = 0 := by
  rw [arrayLowerEnvelope_eq_iSup_lipschitzEnvelope]
  apply le_antisymm ?_ bot_le
  apply iSup_le
  intro k
  have hzero : ∀ n, lipschitzEnvelope q a k (q (i n)) = 0 := fun n =>
    le_antisymm ((lipschitzEnvelope_at_index_le q a k (i n)).trans_eq (ha n)) bot_le
  have ht := (continuous_lipschitzEnvelope q a k).continuousAt.tendsto.comp hi
  simp only [Function.comp_def, hzero] at ht
  exact (tendsto_nhds_unique ht tendsto_const_nhds).le

/-- Evaluation of the lower envelope is Borel, including infinity. -/
theorem measurable_arrayLowerEnvelope [Countable I] (q : I → X) (z : X) :
    Measurable (fun a : I → ℝ≥0∞ => arrayLowerEnvelope q a z) := by
  simp_rw [arrayLowerEnvelope_eq_iSup_lipschitzEnvelope]
  exact Measurable.iSup fun k => measurable_lipschitzEnvelope q k z

end S12
end PositiveQMetric

#print axioms PositiveQMetric.S12.arrayLowerEnvelope_eq_iSup_lipschitzEnvelope
#print axioms PositiveQMetric.S12.lipschitzWith_lipschitzEnvelope
