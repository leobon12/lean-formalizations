import NonposCharge.Proofs.S10SysA
import PositiveQMetric.Appendix.A78

/-!
# Corollary 10.3 (`cor:certsystem`), part 2: the certified data form a universally measurable set

`Dat d` is the space of the restrictions of the levels `η_i` to `𝐀` and of two families `(D(·,·;F))_F`, `F ⊂ 𝐔`. `goodSet` is the set of the data which satisfy (C1)-(C5), with `outD` for the internal
metrics. Every condition with a quantifier over points is the complement of the projection of a Borel set.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Sys

variable {d : ℕ}

abbrev CA (d : ℕ) := C((annA : Set (Space d)), ℝ)

abbrev Dat (d : ℕ) := (ℕ → CA d) × FamU d × FamU d

instance : PolishSpace (annA : Set (Space d)) := (Cor.isCompact_annA (d := d)).isClosed.polishSpace
instance : PolishSpace (FamU d) := inferInstance
instance : PolishSpace (CA d) := inferInstance
instance : BorelSpace (FamU d) := inferInstance
instance : PolishSpace (Dat d) := inferInstance
instance : BorelSpace (Dat d) := inferInstance

open Classical in
/-- The levels as functions on `ℝ^d`, `0` off `𝐀`. -/
def lv (e : ℕ → CA d) (i : ℕ) (x : Space d) : ℝ := if h : x ∈ (annA : Set (Space d)) then e i ⟨x, h⟩ else 0

@[simp] theorem lv_coe (e : ℕ → CA d) (i : ℕ) (x : (annA : Set (Space d))) : lv e i x = e i x := by
  rw [lv, dite_eq_left x.2]

theorem continuous_lv {T : Type*} [TopologicalSpace T] {e : T → ℕ → CA d} {x : T → (annA : Set (Space d))} (he : Continuous e)
    (hx : Continuous x) (i : ℕ) : Continuous fun t => lv (e t) i (x t) := by
  simp only [lv_coe]
  exact ((continuous_apply i).comp he).eval hx

theorem measurable_uFun {T : Type*} [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T] (ξ q : ℝ) (l : ℕ) {e : T → ℕ → CA d}
    {x : T → (annA : Set (Space d))} (he : Continuous e) (hx : Continuous x) : Measurable fun t => uFun ξ q (lv (e t)) l (x t) := by
  have h := continuous_lv he hx l
  unfold uFun
  exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul h))).measurable

theorem measurable_gFun {T : Type*} [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T] (ξ q : ℝ) (l : ℕ) {e : T → ℕ → CA d}
    {x : T → (annA : Set (Space d))} (he : Continuous e) (hx : Continuous x) : Measurable fun t => gFun ξ q (lv (e t)) ⊤ l (x t) := by
  unfold gFun
  refine Measurable.tsum fun i => ?_
  split_ifs
  · have h := continuous_lv he hx i
    exact (ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul h)))).measurable
  · exact measurable_const

/-- "For all `t`" gives a universally measurable set. -/
theorem null_forall {S T : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [TopologicalSpace T] [PolishSpace T]
    [MeasurableSpace T] [BorelSpace T] {R : Set (S × T)} (hR : MeasurableSet R) (μ : Measure S) [IsFiniteMeasure μ] :
    NullMeasurableSet {s | ∀ t, (s, t) ∈ R} μ := by
  have h := ((Appendix.lemmaA8_borel_projection hR.compl).2 μ inferInstance).2
  convert h using 1
  ext s
  simp

theorem null_imp {S : Type*} [MeasurableSpace S] {μ : Measure S} (p : Prop) {A : Set S} (h : p → NullMeasurableSet A μ) :
    NullMeasurableSet (⋂ _ : p, A) μ := NullMeasurableSet.iInter fun hp => h hp

theorem measurable_outD_const {T : Type*} [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T] {m : T → FamU d} {x y : T → Space d}
    (V : Set (Space d)) (hm : Continuous m) (hx : Continuous x) (hy : Continuous y) : Measurable fun t => outD (m t) V (x t) (y t) :=
  (lsc_outD hm (fun _ _ => isOpen_const) hx hy).measurable

/-- `𝐀` as a type -/
abbrev TA (d : ℕ) := ↥(annA : Set (Space d))

abbrev AA (d : ℕ) := TA d × TA d

theorem isClosed_mem_cbox {T : Type*} [TopologicalSpace T] {v w : T → Space d} {r : T → ℝ} (hv : Continuous v) (hw : Continuous w) (hr : Continuous r) :
    IsClosed {t | w t ∈ cbox (v t) (r t)} := by
  have h : {t | w t ∈ cbox (v t) (r t)} = ⋂ i, {t | |w t i - v t i| ≤ r t} := by ext t; simp [cbox]
  rw [h]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) hr

theorem isClosed_notMem_obox {T : Type*} [TopologicalSpace T] {v w : T → Space d} {r : T → ℝ} (hv : Continuous v) (hw : Continuous w) (hr : Continuous r) :
    IsClosed {t | w t ∉ obox (v t) (r t)} := by
  have h : {t | w t ∉ obox (v t) (r t)} = ⋃ i, {t | r t ≤ |w t i - v t i|} := by ext t; simp [obox]
  rw [h]
  exact isClosed_iUnion_of_finite fun i => isClosed_le hr (by fun_prop)

/-! ### The conditions -/

/-- (C2) -/
def G2 (ξ q : ℝ) (L l : ℕ) : Set (Dat d) := {e | ∀ t : AA d, (t.2 : Space d) ∉ obox (t.1 : Space d) ((2 : ℝ) ^ (2 - (l : ℝ))) →
  ENNReal.ofReal ((L : ℝ)⁻¹ * uFun ξ q (lv e.1) l t.1) ≤ outD e.2.1 annA t.1 t.2 ∧
  ENNReal.ofReal ((L : ℝ)⁻¹ * uFun ξ q (lv e.1) l t.1) ≤ outD e.2.2 annA t.1 t.2}

theorem null_G2 (ξ q : ℝ) (L l : ℕ) (μ : Measure (Dat d)) [IsFiniteMeasure μ] : NullMeasurableSet (G2 ξ q L l) μ := by
  have hu : Measurable fun p : Dat d × AA d => ENNReal.ofReal ((L : ℝ)⁻¹ * uFun ξ q (lv p.1.1) l p.2.1) :=
    ((measurable_uFun ξ q l (e := fun p : Dat d × AA d => p.1.1) (x := fun p => p.2.1) (by fun_prop) (by fun_prop)).const_mul _).ennreal_ofReal
  have h1 : Measurable fun p : Dat d × AA d => outD p.1.2.1 annA p.2.1 p.2.2 := measurable_outD_const _ (by fun_prop) (by fun_prop) (by fun_prop)
  have h2 : Measurable fun p : Dat d × AA d => outD p.1.2.2 annA p.2.1 p.2.2 := measurable_outD_const _ (by fun_prop) (by fun_prop) (by fun_prop)
  have h3 : MeasurableSet {p : Dat d × AA d | (p.2.2 : Space d) ∉ obox (p.2.1 : Space d) ((2 : ℝ) ^ (2 - (l : ℝ)))} :=
    (isClosed_notMem_obox (by fun_prop) (by fun_prop) continuous_const).measurableSet
  refine null_forall (R := {p : Dat d × AA d | (p.2.2 : Space d) ∉ obox (p.2.1 : Space d) ((2 : ℝ) ^ (2 - (l : ℝ))) →
    ENNReal.ofReal ((L : ℝ)⁻¹ * uFun ξ q (lv p.1.1) l p.2.1) ≤ outD p.1.2.1 annA p.2.1 p.2.2 ∧
    ENNReal.ofReal ((L : ℝ)⁻¹ * uFun ξ q (lv p.1.1) l p.2.1) ≤ outD p.1.2.2 annA p.2.1 p.2.2}) ?_ μ
  exact h3.imp ((measurableSet_le hu h1).inter (measurableSet_le hu h2))

/-- the bound in (C3) and (C4) -/
def bd (ξ q : ℝ) (L l : ℕ) (e : ℕ → CA d) (t : AA d) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l)) + L * (gFun ξ q (lv e) ⊤ l t.1 + gFun ξ q (lv e) ⊤ l t.2)

theorem measurable_bd {T : Type*} [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T] (ξ q : ℝ) (L l : ℕ) {e : T → ℕ → CA d} {t : T → AA d}
    (he : Continuous e) (ht : Continuous t) : Measurable fun s => bd ξ q L l (e s) (t s) := by
  unfold bd
  exact measurable_const.add (((measurable_gFun ξ q l he (continuous_fst.comp ht)).add (measurable_gFun ξ q l he (continuous_snd.comp ht))).const_mul _)

/-- (C3) for a fixed closed set `T`. -/
def G3 (ξ q : ℝ) (L l : ℕ) (T : Set (Space d)) : Set (Dat d) := {e | ∀ t : AA d, (t.1 : Space d) ∈ T → (t.2 : Space d) ∈ T →
  outD e.2.2 (supNhd T ((2 : ℝ) ^ (-(l : ℝ) / 2))) t.1 t.2 ≤ bd ξ q L l e.1 t}

theorem null_G3 (ξ q : ℝ) (L l : ℕ) {T : Set (Space d)} (hT : IsClosed T) (μ : Measure (Dat d)) [IsFiniteMeasure μ] :
    NullMeasurableSet (G3 ξ q L l T) μ := by
  have h1 : MeasurableSet {p : Dat d × AA d | (p.2.1 : Space d) ∈ T} := (hT.preimage (by fun_prop)).measurableSet
  have h2 : MeasurableSet {p : Dat d × AA d | (p.2.2 : Space d) ∈ T} := (hT.preimage (by fun_prop)).measurableSet
  have h3 : Measurable fun p : Dat d × AA d => outD p.1.2.2 (supNhd T ((2 : ℝ) ^ (-(l : ℝ) / 2))) p.2.1 p.2.2 :=
    measurable_outD_const _ (by fun_prop) (by fun_prop) (by fun_prop)
  have h4 : Measurable fun p : Dat d × AA d => bd ξ q L l p.1.1 p.2 := measurable_bd ξ q L l (by fun_prop) (by fun_prop)
  exact null_forall (R := {p : Dat d × AA d | (p.2.1 : Space d) ∈ T → (p.2.2 : Space d) ∈ T →
    outD p.1.2.2 (supNhd T ((2 : ℝ) ^ (-(l : ℝ) / 2))) p.2.1 p.2.2 ≤ bd ξ q L l p.1.1 p.2}) (h1.imp (h2.imp (measurableSet_le h3 h4))) μ

open Classical in
/-- `E(C_ρ(x), C_ρ(y); V)` for `V ⊂ 𝐀` -/
def outSet (m : FamU d) (V : Set (Space d)) (ρ : ℝ) (t : AA d) : ℝ≥0∞ :=
  ⨅ w : AA d, if (w.1 : Space d) ∈ cbox (t.1 : Space d) ρ ∧ (w.2 : Space d) ∈ cbox (t.2 : Space d) ρ then outD m V w.1 w.2 else ∞

/-- (C5) for a fixed closed set `T`. -/
def G5 (L l : ℕ) (T : Set (Space d)) : Set (Dat d) := {e | ∀ t : AA d, (t.1 : Space d) ∈ T → (t.2 : Space d) ∈ T →
  outSet e.2.2 (supNhd T ((2 : ℝ) ^ (-(l : ℝ) / 2))) ((2 : ℝ) ^ (-(l : ℝ) / 2)) t ≤ ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l))}

theorem null_G5 (L l : ℕ) {T : Set (Space d)} (hT : IsClosed T) (μ : Measure (Dat d)) [IsFiniteMeasure μ] : NullMeasurableSet (G5 L l T) μ := by
  classical
  have h1 : MeasurableSet {p : Dat d × AA d | (p.2.1 : Space d) ∈ T} := (hT.preimage (by fun_prop)).measurableSet
  have h2 : MeasurableSet {p : Dat d × AA d | (p.2.2 : Space d) ∈ T} := (hT.preimage (by fun_prop)).measurableSet
  have h3 : LowerSemicontinuous fun p : Dat d × AA d =>
      outSet p.1.2.2 (supNhd T ((2 : ℝ) ^ (-(l : ℝ) / 2))) ((2 : ℝ) ^ (-(l : ℝ) / 2)) p.2 := by
    refine Appendix.lowerSemicontinuous_iInf_compact_parameter (f := fun p : (Dat d × AA d) × AA d =>
      if (p.2.1 : Space d) ∈ cbox (p.1.2.1 : Space d) ((2 : ℝ) ^ (-(l : ℝ) / 2)) ∧ (p.2.2 : Space d) ∈ cbox (p.1.2.2 : Space d) ((2 : ℝ) ^ (-(l : ℝ) / 2))
        then outD p.1.1.2.2 (supNhd T ((2 : ℝ) ^ (-(l : ℝ) / 2))) p.2.1 p.2.2 else ∞) ?_
    refine lsc_ite (C := {p : (Dat d × AA d) × AA d | (p.2.1 : Space d) ∈ cbox (p.1.2.1 : Space d) ((2 : ℝ) ^ (-(l : ℝ) / 2)) ∧
      (p.2.2 : Space d) ∈ cbox (p.1.2.2 : Space d) ((2 : ℝ) ^ (-(l : ℝ) / 2))}) ?_ ?_
    · exact (isClosed_mem_cbox (by fun_prop) (by fun_prop) continuous_const).inter (isClosed_mem_cbox (by fun_prop) (by fun_prop) continuous_const)
    · exact lsc_outD (by fun_prop) (fun _ _ => isOpen_const) (by fun_prop) (by fun_prop)
  exact null_forall (R := {p : Dat d × AA d | (p.2.1 : Space d) ∈ T → (p.2.2 : Space d) ∈ T →
    outSet p.1.2.2 (supNhd T ((2 : ℝ) ^ (-(l : ℝ) / 2))) ((2 : ℝ) ^ (-(l : ℝ) / 2)) p.2 ≤ ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l))})
    (h1.imp (h2.imp (measurableSet_le h3.measurable measurable_const))) μ

/-! ### (C4) -/

/-- The parameters `((r,v),(x,y))` of (C4). -/
abbrev PC (d : ℕ) := (ℝ × Space d) × AA d

/-- There are `x', y' ∈ C_r(v)` with bounds `s₁, s₂, s₃` for the three distances in (C4). -/
def C4 (j : ℕ) (m : FamU d) (t : PC d) (s : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞) : Prop :=
  ∃ w : AA d, (w.1 : Space d) ∈ cbox t.1.2 t.1.1 ∧ (w.2 : Space d) ∈ cbox t.1.2 t.1.1 ∧
    outD m (cbox (t.2.1 : Space d) ((2 : ℝ) ^ (-(j : ℝ) / 2))) t.2.1 w.1 ≤ s.1 ∧
    outD m (cbox (t.2.2 : Space d) ((2 : ℝ) ^ (-(j : ℝ) / 2))) t.2.2 w.2 ≤ s.2.1 ∧
    outD m (cbox t.1.2 (t.1.1 - (2 : ℝ) ^ (5 - (j : ℝ)))) w.1 w.2 ≤ s.2.2

theorem isClosed_lsc_le {T : Type*} [TopologicalSpace T] {f g : T → ℝ≥0∞} (hf : LowerSemicontinuous f) (hg : Continuous g) : IsClosed {t | f t ≤ g t} :=
  hf.isClosed_epigraph.preimage (continuous_id.prodMk hg)

theorem isClosed_C4 (j : ℕ) : IsClosed {p : (FamU d × PC d) × (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞) | C4 j p.1.1 p.1.2 p.2} := by
  let C : Set (((FamU d × PC d) × (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞)) × AA d) := {p | (p.2.1 : Space d) ∈ cbox p.1.1.2.1.2 p.1.1.2.1.1 ∧
    (p.2.2 : Space d) ∈ cbox p.1.1.2.1.2 p.1.1.2.1.1 ∧
    outD p.1.1.1 (cbox (p.1.1.2.2.1 : Space d) ((2 : ℝ) ^ (-(j : ℝ) / 2))) p.1.1.2.2.1 p.2.1 ≤ p.1.2.1 ∧
    outD p.1.1.1 (cbox (p.1.1.2.2.2 : Space d) ((2 : ℝ) ^ (-(j : ℝ) / 2))) p.1.1.2.2.2 p.2.2 ≤ p.1.2.2.1 ∧
    outD p.1.1.1 (cbox p.1.1.2.1.2 (p.1.1.2.1.1 - (2 : ℝ) ^ (5 - (j : ℝ)))) p.2.1 p.2.2 ≤ p.1.2.2.2}
  have hC : IsClosed C := by
    refine (isClosed_mem_cbox (by fun_prop) (by fun_prop) (by fun_prop)).inter ((isClosed_mem_cbox (by fun_prop) (by fun_prop) (by fun_prop)).inter
      ((isClosed_lsc_le (lsc_outD (by fun_prop) (fun O hO => isOpen_cbox_sub (by fun_prop) continuous_const hO) (by fun_prop) (by fun_prop)) (by fun_prop)).inter
      ((isClosed_lsc_le (lsc_outD (by fun_prop) (fun O hO => isOpen_cbox_sub (by fun_prop) continuous_const hO) (by fun_prop) (by fun_prop)) (by fun_prop)).inter
      (isClosed_lsc_le (lsc_outD (by fun_prop) (fun O hO => isOpen_cbox_sub (by fun_prop) (by fun_prop) hO) (by fun_prop) (by fun_prop)) (by fun_prop)))))
  convert isClosedMap_fst_of_compactSpace _ hC using 1
  ext p
  simp only [mem_ofPred_eq, C4, mem_image, Prod.exists, exists_and_right, exists_eq_right, C]

theorem measurableSet_cbox_sub {T : Type*} [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T] {v : T → Space d} {r : T → ℝ} (hv : Continuous v)
    (hr : Continuous r) : MeasurableSet {t | cbox (v t) (r t) ⊆ (annA : Set (Space d))} := by
  have h : (annA : Set (Space d)) = ⋂ n : ℕ, Metric.thickening (1 / ((n : ℝ) + 1)) annA := by
    refine Subset.antisymm (subset_iInter fun n => Metric.self_subset_thickening (by positivity) _) fun w hw => ?_
    rw [← Cor.isCompact_annA.isClosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨z, hz, h1⟩ := Metric.mem_thickening_iff.1 (mem_iInter.1 hw n)
    exact ⟨z, hz, h1.trans hn⟩
  have h2 : {t | cbox (v t) (r t) ⊆ (annA : Set (Space d))} = ⋂ n : ℕ, {t | cbox (v t) (r t) ⊆ Metric.thickening (1 / ((n : ℝ) + 1)) annA} := by
    ext t
    rw [mem_ofPred_eq, h, subset_iInter_iff, ← h, mem_iInter]
    rfl
  rw [h2]
  exact MeasurableSet.iInter fun n => (isOpen_cbox_sub hv hr Metric.isOpen_thickening).measurableSet

/-- (C4) -/
def G4 (ξ q : ℝ) (L l j : ℕ) : Set (Dat d) := {e | ∀ t : PC d, (2 : ℝ) ^ (-(l : ℝ) / 2) ≤ t.1.1 →
  cbox t.1.2 (t.1.1 + (2 : ℝ) ^ (-(l : ℝ) / 2)) ⊆ (annA : Set (Space d)) → (t.2.1 : Space d) ∈ cbox t.1.2 t.1.1 → (t.2.2 : Space d) ∈ cbox t.1.2 t.1.1 →
  C4 j e.2.2 t (L * gFun ξ q (lv e.1) ⊤ j t.2.1, L * gFun ξ q (lv e.1) ⊤ j t.2.2, bd ξ q L l e.1 t.2)}

theorem null_G4 (ξ q : ℝ) (L l j : ℕ) (μ : Measure (Dat d)) [IsFiniteMeasure μ] : NullMeasurableSet (G4 ξ q L l j) μ := by
  have h1 : MeasurableSet {p : Dat d × PC d | (2 : ℝ) ^ (-(l : ℝ) / 2) ≤ p.2.1.1} := measurableSet_le measurable_const (by fun_prop)
  have h2 : MeasurableSet {p : Dat d × PC d | cbox p.2.1.2 (p.2.1.1 + (2 : ℝ) ^ (-(l : ℝ) / 2)) ⊆ (annA : Set (Space d))} :=
    measurableSet_cbox_sub (by fun_prop) (by fun_prop)
  have h3 : MeasurableSet {p : Dat d × PC d | (p.2.2.1 : Space d) ∈ cbox p.2.1.2 p.2.1.1} :=
    (isClosed_mem_cbox (by fun_prop) (by fun_prop) (by fun_prop)).measurableSet
  have h4 : MeasurableSet {p : Dat d × PC d | (p.2.2.2 : Space d) ∈ cbox p.2.1.2 p.2.1.1} :=
    (isClosed_mem_cbox (by fun_prop) (by fun_prop) (by fun_prop)).measurableSet
  have h5 : Measurable fun p : Dat d × PC d => (((p.1.2.2, p.2), ((L : ℝ≥0∞) * gFun ξ q (lv p.1.1) ⊤ j p.2.2.1, (L : ℝ≥0∞) * gFun ξ q (lv p.1.1) ⊤ j p.2.2.2,
      bd ξ q L l p.1.1 p.2.2)) : (FamU d × PC d) × (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞)) := by
    refine Measurable.prodMk (by fun_prop) (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_))
    · exact (measurable_gFun ξ q j (e := fun p : Dat d × PC d => p.1.1) (x := fun p => p.2.2.1) (by fun_prop) (by fun_prop)).const_mul _
    · exact (measurable_gFun ξ q j (e := fun p : Dat d × PC d => p.1.1) (x := fun p => p.2.2.2) (by fun_prop) (by fun_prop)).const_mul _
    · exact measurable_bd ξ q L l (by fun_prop) (by fun_prop)
  have h6 := h5 (isClosed_C4 (d := d) j).measurableSet
  exact null_forall (R := {p : Dat d × PC d | (2 : ℝ) ^ (-(l : ℝ) / 2) ≤ p.2.1.1 →
    cbox p.2.1.2 (p.2.1.1 + (2 : ℝ) ^ (-(l : ℝ) / 2)) ⊆ (annA : Set (Space d)) → (p.2.2.1 : Space d) ∈ cbox p.2.1.2 p.2.1.1 →
    (p.2.2.2 : Space d) ∈ cbox p.2.1.2 p.2.1.1 →
    C4 j p.1.2.2 p.2 (L * gFun ξ q (lv p.1.1) ⊤ j p.2.2.1, L * gFun ξ q (lv p.1.1) ⊤ j p.2.2.2, bd ξ q L l p.1.1 p.2.2)})
    (h1.imp (h2.imp (h3.imp (h4.imp h6)))) μ

/-! ### All conditions together -/

/-- `⋃_{v ∈ F} (v + [0,2^{-l}]^d)` -/
def cu (l : ℕ) (F : Finset (Zd d)) : Set (Space d) := ⋃ v ∈ F, gridCube (l : ℝ) v

theorem isClosed_cu (l : ℕ) (F : Finset (Zd d)) : IsClosed (cu l F) := F.finite_toSet.isClosed_biUnion fun _ _ => isClosed_gridCube _ _

/-- The condition that (C3) and (C5) concern the set `T`. -/
def Adm (l : ℕ) (T : Set (Space d)) : Prop := IsConnected T ∧ supNhd T ((2 : ℝ) ^ (-(l : ℝ) / 2)) ⊆ annA

/-- The data which are certified. -/
def goodSet (ξ q : ℝ) (L : ℕ) : Set (Dat d) :=
  {e | (∀ i : ℕ, L ≤ i → e.1 i ∈ Metric.closedBall (0 : CA d) (L * i)) ∧ (∀ l : ℕ, L ≤ l → e ∈ G2 ξ q L l) ∧
    (∀ (l : ℕ) (F : Finset (Zd d)), L ≤ l ∧ Adm l (cu l F) → e ∈ G3 ξ q L l (cu l F)) ∧
    (∀ l j : ℕ, L ≤ l ∧ l ≤ j → e ∈ G4 ξ q L l j) ∧ ∀ (l : ℕ) (F : Finset (Zd d)), L ≤ l ∧ Adm l (cu l F) → e ∈ G5 L l (cu l F)}

theorem null_goodSet (ξ q : ℝ) (L : ℕ) (μ : Measure (Dat d)) [IsFiniteMeasure μ] : NullMeasurableSet (goodSet ξ q L) μ := by
  have h1 : NullMeasurableSet {e : Dat d | ∀ i : ℕ, L ≤ i → e.1 i ∈ Metric.closedBall (0 : CA d) (L * i)} μ := by
    simp only [ofPred_forall]
    refine NullMeasurableSet.iInter fun i => null_imp (L ≤ i) (A := {e : Dat d | e.1 i ∈ Metric.closedBall (0 : CA d) (L * i)}) fun _ => ?_
    exact (Metric.isClosed_closedBall.preimage (by fun_prop : Continuous fun e : Dat d => e.1 i)).measurableSet.nullMeasurableSet
  have h2 : NullMeasurableSet {e : Dat d | ∀ l : ℕ, L ≤ l → e ∈ G2 ξ q L l} μ := by
    simp only [ofPred_forall]
    exact NullMeasurableSet.iInter fun l => null_imp _ fun _ => null_G2 ξ q L l μ
  have h3 : NullMeasurableSet {e : Dat d | ∀ (l : ℕ) (F : Finset (Zd d)), L ≤ l ∧ Adm l (cu l F) → e ∈ G3 ξ q L l (cu l F)} μ := by
    simp only [ofPred_forall]
    exact NullMeasurableSet.iInter fun l => NullMeasurableSet.iInter fun F => null_imp _ fun _ => null_G3 ξ q L l (isClosed_cu l F) μ
  have h4 : NullMeasurableSet {e : Dat d | ∀ l j : ℕ, L ≤ l ∧ l ≤ j → e ∈ G4 ξ q L l j} μ := by
    simp only [ofPred_forall]
    exact NullMeasurableSet.iInter fun l => NullMeasurableSet.iInter fun j => null_imp _ fun _ => null_G4 ξ q L l j μ
  have h5 : NullMeasurableSet {e : Dat d | ∀ (l : ℕ) (F : Finset (Zd d)), L ≤ l ∧ Adm l (cu l F) → e ∈ G5 L l (cu l F)} μ := by
    simp only [ofPred_forall]
    exact NullMeasurableSet.iInter fun l => NullMeasurableSet.iInter fun F => null_imp _ fun _ => null_G5 L l (isClosed_cu l F) μ
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

end NonposCharge.Proofs.Sys
