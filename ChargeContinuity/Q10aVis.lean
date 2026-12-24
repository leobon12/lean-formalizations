import ChargeContinuity.Q10aMeas

/-!
# `StQ10a`, part 4: "visiting path" is a Borel condition on record and code

The condition `lip` needs only a countable dense set of times (`mem_closure_dense`), because the distances are lsc.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace PositiveQMetric NonposCharge
open ChargeContinuity.Skel
open scoped ENNReal unitInterval

namespace ChargeContinuity.Q10a

variable {d : ℕ} {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

/-! ### Visiting paths -/

/-- pairs of times in a dense sequence are dense in the pairs `x < y`, from inside -/
theorem mem_closure_dense {x y : I} (hxy : x < y) : (x, y) ∈ closure {p : I × I | x ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ y ∧ p.1 ∈ range (denseSeq I) ∧ p.2 ∈ range (denseSeq I)} := by
  obtain ⟨m, hm, hm'⟩ := exists_between hxy
  have hd : Dense (range (denseSeq I)) := denseRange_denseSeq I
  have h1 : x ∈ closure (Ioo x m ∩ range (denseSeq I)) := by
    refine closure_minimal (hd.open_subset_closure_inter isOpen_Ioo) isClosed_closure ?_
    rw [closure_Ioo hm.ne]; exact ⟨le_rfl, hm.le⟩
  have h2 : y ∈ closure (Ioo m y ∩ range (denseSeq I)) := by
    refine closure_minimal (hd.open_subset_closure_inter isOpen_Ioo) isClosed_closure ?_
    rw [closure_Ioo hm'.ne]; exact ⟨hm'.le, le_rfl⟩
  have h3 : (x, y) ∈ closure ((Ioo x m ∩ range (denseSeq I)) ×ˢ (Ioo m y ∩ range (denseSeq I))) := by rw [closure_prod_eq]; exact ⟨h1, h2⟩
  refine closure_mono ?_ h3
  rintro p ⟨⟨a1, a2⟩, a3, a4⟩
  exact ⟨a1.1.le, a1.2.trans a3.1, a3.2.le, a2, a4⟩

theorem meas_vis {g : ℕ → Y × (Space d × Space d) → ℝ≥0∞} (hg : ∀ n, LowerSemicontinuous (g n)) {F : ℕ → Set (Space d)} (hF : ∀ n, IsClosed (F n)) :
    MeasurableSet {q : Y × Cd d | VisC (fun n p => g n (q.1, p)) F q.2.1 q.2.2} := by
  have hev : ∀ x : I, Continuous fun q : Y × Cd d => q.2.1 x := fun x => (continuous_eval_const x).comp (by fun_prop)
  have hl : Measurable fun q : Y × Cd d => q.2.2 := by fun_prop
  have c1 : MeasurableSet {q : Y × Cd d | q.2.2 = 0 → ∀ x, q.2.1 x = q.2.1 0} := by
    have h1 : IsClosed {q : Y × Cd d | ∀ x, q.2.1 x = q.2.1 0} := by
      simp only [ofPred_forall]; exact isClosed_iInter fun x => isClosed_eq (hev x) (hev 0)
    convert (measurableSet_eq_fun hl (measurable_const (a := (0 : ℝ)))).compl.union h1.measurableSet using 1
    ext q; exact imp_iff_not_or
  have c2 : ∀ n, MeasurableSet {q : Y × Cd d | ∀ x y : I, x ≤ y → q.2.1 x ∈ F n → q.2.1 y ∈ F n → ENNReal.ofReal (q.2.2 * (y - x)) ≤ g n (q.1, (q.2.1 x, q.2.1 y))} := fun n => by
    convert A5.measurableSet_forall_ge (Y := Y) (X := Space d) (ι := Unit) (G := fun _ => g n) (fun _ => hg n) (K := 1) ENNReal.one_ne_top (hF n) using 1
    ext q; simp only [mem_ofPred_eq, one_mul, forall_const]
  have c3 : ∀ n, MeasurableSet {q : Y × Cd d | 0 < q.2.2 → ∀ x y : I, x < y → (∀ r, x ≤ r → r ≤ y → q.2.1 r ∈ F n) → g n (q.1, (q.2.1 x, q.2.1 y)) ≤ ENNReal.ofReal (q.2.2 * (y - x))} := fun n => by
    have h1 : ∀ x y : I, MeasurableSet {q : Y × Cd d | (∀ r, x ≤ r → r ≤ y → q.2.1 r ∈ F n) → g n (q.1, (q.2.1 x, q.2.1 y)) ≤ ENNReal.ofReal (q.2.2 * (y - x))} := fun x y => by
      have h2 : IsClosed {q : Y × Cd d | ∀ r, x ≤ r → r ≤ y → q.2.1 r ∈ F n} := by
        simp only [ofPred_forall]; exact isClosed_iInter fun r => isClosed_iInter fun _ => isClosed_iInter fun _ => (hF n).preimage (hev r)
      have h3 : IsClosed {q : Y × Cd d | g n (q.1, (q.2.1 x, q.2.1 y)) ≤ ENNReal.ofReal (q.2.2 * (y - x))} :=
        A5.isClosed_le_lsc ((hg n).comp (continuous_fst.prodMk ((hev x).prodMk (hev y)))) (ENNReal.continuous_ofReal.comp (by fun_prop))
      convert h2.measurableSet.compl.union h3.measurableSet using 1
      ext q; exact imp_iff_not_or
    have h4 : MeasurableSet {q : Y × Cd d | ∀ i j : ℕ, denseSeq I i < denseSeq I j → (∀ r, denseSeq I i ≤ r → r ≤ denseSeq I j → q.2.1 r ∈ F n) →
        g n (q.1, (q.2.1 (denseSeq I i), q.2.1 (denseSeq I j))) ≤ ENNReal.ofReal (q.2.2 * (denseSeq I j - denseSeq I i))} := by
      simp only [ofPred_forall]
      exact .iInter fun i => .iInter fun j => .iInter fun _ => h1 _ _
    convert (measurableSet_lt (measurable_const (a := (0 : ℝ))) hl).compl.union h4 using 1
    ext q
    refine imp_iff_not_or.trans (or_congr Iff.rfl ⟨fun H i j => H _ _, fun H x y hxy hm => ?_⟩)
    have h5 : IsClosed {p : I × I | g n (q.1, (q.2.1 p.1, q.2.1 p.2)) ≤ ENNReal.ofReal (q.2.2 * (p.2 - p.1))} :=
      A5.isClosed_le_lsc ((hg n).comp (g := fun p : I × I => (q.1, (q.2.1 p.1, q.2.1 p.2))) (by fun_prop)) (ENNReal.continuous_ofReal.comp (by fun_prop))
    refine h5.closure_subset_iff.2 ?_ (mem_closure_dense hxy)
    rintro ⟨a, b⟩ ⟨a1, a2, a3, ⟨i, rfl⟩, ⟨j, rfl⟩⟩
    exact H i j a2 fun r hr hr' => hm r (a1.trans hr) (hr'.trans a3)
  have h := (measurableSet_le (measurable_const (a := (0 : ℝ))) hl).inter (c1.inter ((isClosed_le (f := fun _ : Y × Cd d => (5 : ℝ)) continuous_const (hev 0).norm).measurableSet.inter
    ((isClosed_le (f := fun _ : Y × Cd d => (5 : ℝ)) continuous_const (hev 1).norm).measurableSet.inter ((MeasurableSet.iInter c3).inter (.iInter c2)))))
  convert h using 1
  ext q
  simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
  exact ⟨fun H => ⟨H.nonneg, H.const, H.left, H.right, fun n h0 => H.lip h0 n, H.geo⟩, fun H => ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, fun h0 n => H.2.2.2.2.1 n h0, H.2.2.2.2.2⟩⟩

end ChargeContinuity.Q10a
