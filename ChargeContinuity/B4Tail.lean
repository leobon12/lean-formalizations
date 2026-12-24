import StrongConfluence.UsaCount
import StrongConfluence.LatObservation

/-!
# `StB4`, part 4: the tail of the bad clusters, for abstract labelings of finite range

* `thr d r > 0`: the admissible probability of a failure, a function of the dimension and the range only.
* `clusterBound_tail`: if the labeling `F` has range `r` and every site fails with probability `≤ thr d r`, then all bad `∗`-clusters have at most `n` sites, off probability `|A| e^{-(n+1)}`; the exterior of the finite set `A` is declared good.
* `nullMeasurableSet_of_inter`: events which depend only on the labels of finitely many sites are null-measurable.
-/

set_option autoImplicit false
open MeasureTheory Relation HigherDimLFPP.Perc StrongConfluence
open scoped ENNReal

namespace ChargeContinuity.B4

variable {d : ℕ}

/-- the weight per site -/
noncomputable def wgt (d : ℕ) : ℝ≥0∞ := min 1 (ENNReal.ofReal (Real.exp (-1)) / (2 * 9 ^ d))

/-- **the admissible failure probability** `p(d,r)` -/
noncomputable def thr (d r : ℕ) : ℝ≥0∞ := (wgt d ^ 2) ^ ((r + 1) ^ d)

theorem wgt_le_one (d : ℕ) : wgt d ≤ 1 := min_le_left _ _

theorem wgt_pos (d : ℕ) : 0 < wgt d :=
  lt_min one_pos (ENNReal.div_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (by norm_num))))

theorem thr_pos (d r : ℕ) : 0 < thr d r := ENNReal.pow_pos (ENNReal.pow_pos (wgt_pos d) _) _

theorem thr_le_one (d r : ℕ) : thr d r ≤ 1 := pow_le_one₀ zero_le (pow_le_one₀ zero_le (wgt_le_one d))

theorem wgt_mul_le (d : ℕ) : 2 * 9 ^ d * wgt d ≤ ENNReal.ofReal (Real.exp (-1)) :=
  (mul_le_mul_right (min_le_right _ _) _).trans (ENNReal.mul_div_cancel (by positivity) (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (by norm_num)))).le

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- a labeling of range `r` has every larger range -/
theorem productBound_mono {B : Zd d → Set Ω} {r r' : ℤ} (h : ProductBound P B r) (hr : r ≤ r') : ProductBound P B r' :=
  fun S hS => h S fun x hx y hy hxy h' => hS x hx y hy hxy (h'.mono hr)

/-- one site -/
theorem site_tail [IsProbabilityMeasure P] {F : Ω → Set (Zd d)} {r : ℕ} (hF : ProductBound P (fun z => {ω | z ∉ F ω}) r) (hp : ∀ z, P {ω | z ∉ F ω} ≤ thr d r) (x : Zd d) (m : ℕ) :
    P {ω | ∃ C : Set (Zd d), x ∈ C ∧ ConnIn C SAdj ∧ (m : ℕ∞) ≤ C.encard ∧ C ⊆ (F ω)ᶜ} ≤ ENNReal.ofReal (Real.exp (-m)) := by
  refine (measure_mono fun ω hω => ?_).trans ((Usa.measure_conn_le (wgt_le_one d) hp hp hF hF x m).trans ((pow_le_pow_left' (wgt_mul_le d) m).trans_eq ?_))
  · obtain ⟨C, h1, h2, h3, h4⟩ := hω
    exact ⟨C, h1, h2, h3, fun y hy => Or.inl (h4 hy)⟩
  · rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]; congr 2; ring

/-- a cluster which is too large, the exterior of `A` declared good -/
theorem exists_large_cluster {O : Set (Zd d)} {A : Finset (Zd d)} {n : ℕ} (h : ¬ Lat.ClusterBound (O ∪ (A : Set (Zd d))ᶜ) n) : ∃ x ∈ A, ∃ C : Set (Zd d), x ∈ C ∧ ConnIn C SAdj ∧ ((n + 1 : ℕ) : ℕ∞) ≤ C.encard ∧ C ⊆ Oᶜ := by
  simp only [Lat.ClusterBound, not_forall, not_le] at h
  obtain ⟨C, ⟨⟨x, hx⟩, h2, h3, -⟩, h4⟩ := h
  rw [Set.compl_union, compl_compl] at h2
  refine ⟨x, (h2 hx).2, C, hx, h3, ?_, fun z hz => (h2 hz).1⟩
  rw [← (A.finite_toSet.subset fun z hz => (h2 hz).2).cast_ncard_eq]
  exact_mod_cast h4

/-- **The tail of the bad clusters.** -/
theorem clusterBound_tail [IsProbabilityMeasure P] {F : Ω → Set (Zd d)} {r : ℕ} (hF : ProductBound P (fun z => {ω | z ∉ F ω}) r) (hp : ∀ z, P {ω | z ∉ F ω} ≤ thr d r) (A : Finset (Zd d)) (n : ℕ) :
    P {ω | ¬ Lat.ClusterBound (F ω ∪ (A : Set (Zd d))ᶜ) n} ≤ ENNReal.ofReal (A.card * Real.exp (-((n : ℝ) + 1))) := by
  refine (measure_mono fun ω hω => ?_).trans ((measure_biUnion_finset_le A fun x => {ω | ∃ C : Set (Zd d), x ∈ C ∧ ConnIn C SAdj ∧ ((n + 1 : ℕ) : ℕ∞) ≤ C.encard ∧ C ⊆ (F ω)ᶜ}).trans ((Finset.sum_le_card_nsmul _ _ _ fun x _ => site_tail hF hp x (n + 1)).trans_eq ?_))
  · obtain ⟨x, hx, h⟩ := exists_large_cluster hω
    exact Set.mem_iUnion₂.2 ⟨x, hx, h⟩
  · rw [nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]; push_cast; rfl

/-! ### Null-measurability -/

/-- **Events which depend only on the labels of finitely many sites.** -/
theorem nullMeasurableSet_of_inter {F : Ω → Set (Zd d)} (hF : ∀ z, NullMeasurableSet {ω | z ∈ F ω} P) (A : Finset (Zd d)) (Φ : Set (Zd d) → Prop) (hΦ : ∀ S, Φ S ↔ Φ (S ∩ A)) : NullMeasurableSet {ω | Φ (F ω)} P := by
  classical
  have h1 : {ω | Φ (F ω)} = ⋃ T ∈ A.powerset.filter (fun T : Finset (Zd d) => Φ (T : Set (Zd d))), ⋂ z ∈ A, {ω | z ∈ F ω ↔ z ∈ T} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_powerset, exists_prop]
    constructor
    · intro h
      have h2 : ((A.filter fun z => z ∈ F ω : Finset (Zd d)) : Set (Zd d)) = F ω ∩ A := by ext z; simp [and_comm]
      exact ⟨A.filter fun z => z ∈ F ω, ⟨Finset.filter_subset _ _, by rw [h2]; exact (hΦ _).1 h⟩, fun z hz => by simp [hz]⟩
    · rintro ⟨T, ⟨hT, h⟩, h2⟩
      have h3 : F ω ∩ A = T := by
        ext z
        exact ⟨fun hz => Finset.mem_coe.2 ((h2 z hz.2).1 hz.1), fun hz => ⟨(h2 z (hT hz)).2 hz, hT hz⟩⟩
      rw [hΦ, h3]; exact h
  rw [h1]
  refine Finset.nullMeasurableSet_biUnion _ fun T _ => Finset.nullMeasurableSet_biInter _ fun z _ => ?_
  by_cases hz : z ∈ T
  · simpa only [hz, iff_true] using hF z
  · simp only [hz, iff_false]; exact (hF z).compl

end ChargeContinuity.B4
