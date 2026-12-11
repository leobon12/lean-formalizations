import PositiveQMetric.S20.S20cSupBorelGeom
import PositiveQMetric.S20.S20CoreConnect

/-!
# S20c-SupBorel: the Borel joint relation of Lemma 13.39's cost supremum

Paper: Lemma 13.39's proof, text 4770–4775 ("each connector cost is the infimum of actual intrinsic
distances over countably many pairs of disjoint rational tubes satisfying the strict avoidance
tests … the existence of an obstacle whose cost exceeds a threshold is then an analytic
projection"). Target: `S20cSupBorelInput` (`S20/S20CoreMeas.lean`), PR-SV-20's open item "the Borel
joint graph of the certified cost in the actual field/metric code".

**Proved** (`s20cSupBorelInput_holds`), with no further input. The bad relation is, for almost
every field, the section of the Borel set `S ∩ {¬ s20sbGoodF …}` built from

* the Borel version `S` of the window fibre (`S20cFrameLocal`);
* the Borel versions of the mark slots (`S20cMarksLocal`), read at rational times
  (`s20sb_markClear_iff`, `s20sb_disjoint_iff`);
* the clearance tests, relatively open in the code class by the frame's `trace_usc`,
  `forbm_usc`, `forbp_usc` (`s20sb_measurableSet_clear'`, `s20sb_measurableSet_ptClear`);
* countably many tubes (`s20sb_certCost_le_iff`: near-optimal connectors lie in finite unions of
  basis sets);
* internal distances with moving endpoints, jointly Borel through an exhaustion by finite unions of
  closed balls and Lemma A.2 (`s20sb_internal_eq_intF`, `s20sb_measurable_intF`), and mark lengths
  through uniform grids (`s20sb_len_eq`, `s20sb_measurable_gridLen`).

Consequences: piece 5 of the core holds (`s20cSupMeasurableInput_holds`), and Lemma 13.39's core
rests on pieces 1 and 2 only (`s20L1339ACore_of_two_residuals`, in `S20cSupBorelCore.lean`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

variable {p : Parameters}

/-! ### The Borel formula -/

/-- The point clearance set at level `δ`: points of the routing region and codes of the class whose
trace keeps a clearance `> δ` from the point. -/
def s20sbBset {Ecan : Rule p} (Fr : S20cFrame p Ecan) (δ : ℝ) : Set (Space p.d × Fr.Ob) :=
  {w | w.1 ∈ Fr.Ω ∧ w.2 ∈ Fr.Env ∧ ∃ δ' > δ, ∀ y ∈ Fr.Tr w.2, δ' ≤ dist w.1 y}

/-- The rational-time form of "the mark `M` keeps a positive clearance from the trace of `o`". -/
def s20sbMarkClear {Ecan : Rule p} (Fr : S20cFrame p Ecan) (M : ℝ → Space p.d) (o : Fr.Ob) :
    Prop :=
  ∃ δ : {δ : ℚ // 0 < (δ : ℝ) ∧ (δ : ℝ) < Fr.margin}, ∀ q : ℚ, (q : ℝ) ∈ Ioo 0 1 →
    (M q, o) ∈ s20sbBset Fr ((δ : ℚ) : ℝ)

/-- The countable form of the admissibility of the certificate `(j, tube s₁, tube s₂)`, written
with mark data `ok m u v` (to be instantiated with the Borel versions). -/
def s20sbAdmF {Ecan : Rule p} (Fr : S20cFrame p Ecan) {ι : Type} (ok : Distribution p.d → ι → Prop)
    (m : Distribution p.d → ι → ℝ → Space p.d) (u v : Distribution p.d → ι → ℝ) (j : ι)
    (s₁ s₂ : S20sbTubeIx (Space p.d)) (z : Distribution p.d × Fr.Ob) : Prop :=
  (IsOpen (s20sbTube s₁) ∧ IsOpen (s20sbTube s₂) ∧ s20sbTube s₁ ⊆ Fr.Ω ∧ s20sbTube s₂ ⊆ Fr.Ω ∧
    Disjoint (s20sbTube s₁) (s20sbTube s₂)) ∧
  ok z.1 j ∧
  (∀ q : ℚ, (q : ℝ) ∈ Ioo (u z.1 j) 1 → m z.1 j q ∉ s20sbTube s₁) ∧
  (∀ q : ℚ, (q : ℝ) ∈ Ioo 0 (v z.1 j) → m z.1 j q ∉ s20sbTube s₂) ∧
  (s20sbTube s₁ ⊆ Fr.Ω ∧ z.2 ∈ Fr.Env ∧
    ∃ δ > 0, ∀ x ∈ s20sbTube s₁, ∀ y ∈ Fr.Tr z.2 \ Fr.Wm z.2, δ ≤ dist x y) ∧
  (s20sbTube s₂ ⊆ Fr.Ω ∧ z.2 ∈ Fr.Env ∧
    ∃ δ > 0, ∀ x ∈ s20sbTube s₂, ∀ y ∈ Fr.Tr z.2 \ Fr.Wp z.2, δ ≤ dist x y) ∧
  s20sbMarkClear Fr (m z.1 j) z.2 ∧
  Fr.am z.2 ∈ s20sbTube s₁ ∧ Fr.ap z.2 ∈ s20sbTube s₂ ∧
  m z.1 j 0 ∈ s20sbTube s₁ ∧ m z.1 j 1 ∈ s20sbTube s₂ ∧
  s20sbIntF Ecan (s20sbTube s₁) (z.1, Fr.am z.2, m z.1 j 0) < ∞ ∧
  s20sbIntF Ecan (s20sbTube s₂) (z.1, m z.1 j 1, Fr.ap z.2) < ∞

/-- The cost of the certificate `(j, tube s₁, tube s₂)` in the Borel formula. -/
def s20sbCostF {Ecan : Rule p} (Fr : S20cFrame p Ecan) {ι : Type}
    (m : Distribution p.d → ι → ℝ → Space p.d) (j : ι) (s₁ s₂ : S20sbTubeIx (Space p.d))
    (z : Distribution p.d × Fr.Ob) : ℝ :=
  (s20sbIntF Ecan (s20sbTube s₁) (z.1, Fr.am z.2, m z.1 j 0)).toReal +
    (s20sbGridLen (Ecan z.1).toExtMetric (m z.1 j)).toReal +
    (s20sbIntF Ecan (s20sbTube s₂) (z.1, m z.1 j 1, Fr.ap z.2)).toReal

/-- **The good relation**: the code misses a filled mark, and for every `n` some certificate of
the countable family is admissible with cost `< K + 1/(n+1)`. -/
def s20sbGoodF {Ecan : Rule p} (Fr : S20cFrame p Ecan) {ι : Type}
    (ok : Distribution p.d → ι → Prop) (m : Distribution p.d → ι → ℝ → Space p.d)
    (u v : Distribution p.d → ι → ℝ) (K : ℝ) (z : Distribution p.d × Fr.Ob) : Prop :=
  (∃ j, ok z.1 j ∧ s20sbMarkClear Fr (m z.1 j) z.2) ∧
  ∀ n : ℕ, ∃ (j : ι) (s₁ s₂ : S20sbTubeIx (Space p.d)),
    s20sbAdmF Fr ok m u v j s₁ s₂ z ∧ s20sbCostF Fr m j s₁ s₂ z < K + 1 / ((n : ℝ) + 1)

/-! ### Measurability of the formula -/

/-- **The good relation is Borel** for Borel mark data, a Borel rule and a frame with Polish Borel
codes, measurable anchors and a compact class. -/
theorem s20sb_measurable_goodF {Ecan : Rule p} (hD : BorelRule Ecan) (Fr : S20cFrame p Ecan)
    [BorelSpace Fr.Ob] [PolishSpace Fr.Ob] (hΩ : IsOpen Fr.Ω) (hEnv : MeasurableSet Fr.Env)
    (ham : Measurable Fr.am) (hap : Measurable Fr.ap) {ι : Type} [Countable ι]
    {ok : Distribution p.d → ι → Prop} {m : Distribution p.d → ι → ℝ → Space p.d}
    {u v : Distribution p.d → ι → ℝ} (hok : ∀ j, MeasurableSet {h | ok h j})
    (hm : ∀ j, Measurable (fun q : Distribution p.d × ℝ => m q.1 j q.2))
    (hu : ∀ j, Measurable (fun h => u h j)) (hv : ∀ j, Measurable (fun h => v h j)) (K : ℝ) :
    Measurable (s20sbGoodF Fr ok m u v K) := by
  have hmq : ∀ j (t : ℝ), Measurable (fun z : Distribution p.d × Fr.Ob => m z.1 j t) :=
    fun j t => (hm j).comp (measurable_fst.prodMk measurable_const)
  have hokz : ∀ j, Measurable (fun z : Distribution p.d × Fr.Ob => ok z.1 j) :=
    fun j => (measurableSet_setOfPred.mp (hok j)).comp measurable_fst
  have hBset : ∀ δ : {δ : ℚ // 0 < (δ : ℝ) ∧ (δ : ℝ) < Fr.margin},
      MeasurableSet (s20sbBset Fr ((δ : ℚ) : ℝ)) := fun δ =>
    s20sb_measurableSet_ptClear hEnv hΩ Fr.trace_usc δ.2.2
  have hMC : ∀ j, Measurable (fun z : Distribution p.d × Fr.Ob =>
      s20sbMarkClear Fr (m z.1 j) z.2) := fun j =>
    Measurable.exists fun δ => Measurable.forall fun q => Measurable.imp measurable_const
      ((measurable_mem.mpr (hBset δ)).comp ((hmq j q).prodMk measurable_snd))
  have hmemT : ∀ (s : S20sbTubeIx (Space p.d)) {f : Distribution p.d × Fr.Ob → Space p.d},
      Measurable f → Measurable (fun z => f z ∈ s20sbTube s) := fun s f hf =>
    (measurable_mem.mpr (s20sb_isOpen_tube s).measurableSet).comp hf
  have hcl₁ : ∀ s : S20sbTubeIx (Space p.d), Measurable (fun z : Distribution p.d × Fr.Ob =>
      s20sbTube s ⊆ Fr.Ω ∧ z.2 ∈ Fr.Env ∧
        ∃ δ > 0, ∀ x ∈ s20sbTube s, ∀ y ∈ Fr.Tr z.2 \ Fr.Wm z.2, δ ≤ dist x y) := fun s =>
    (measurableSet_setOfPred.mp (s20sb_measurableSet_clear' (F := fun o => Fr.Tr o \ Fr.Wm o)
      hEnv Fr.margin_pos Fr.forbm_usc (s20sbTube s))).comp measurable_snd
  have hcl₂ : ∀ s : S20sbTubeIx (Space p.d), Measurable (fun z : Distribution p.d × Fr.Ob =>
      s20sbTube s ⊆ Fr.Ω ∧ z.2 ∈ Fr.Env ∧
        ∃ δ > 0, ∀ x ∈ s20sbTube s, ∀ y ∈ Fr.Tr z.2 \ Fr.Wp z.2, δ ≤ dist x y) := fun s =>
    (measurableSet_setOfPred.mp (s20sb_measurableSet_clear' (F := fun o => Fr.Tr o \ Fr.Wp o)
      hEnv Fr.margin_pos Fr.forbp_usc (s20sbTube s))).comp measurable_snd
  have hI₁ : ∀ j (s : S20sbTubeIx (Space p.d)), Measurable (fun z : Distribution p.d × Fr.Ob =>
      s20sbIntF Ecan (s20sbTube s) (z.1, Fr.am z.2, m z.1 j 0)) := fun j s =>
    (s20sb_measurable_intF hD _).comp
      (measurable_fst.prodMk ((ham.comp measurable_snd).prodMk (hmq j 0)))
  have hI₂ : ∀ j (s : S20sbTubeIx (Space p.d)), Measurable (fun z : Distribution p.d × Fr.Ob =>
      s20sbIntF Ecan (s20sbTube s) (z.1, m z.1 j 1, Fr.ap z.2)) := fun j s =>
    (s20sb_measurable_intF hD _).comp
      (measurable_fst.prodMk ((hmq j 1).prodMk (hap.comp measurable_snd)))
  have hAdm : ∀ j s₁ s₂, Measurable (s20sbAdmF Fr ok m u v j s₁ s₂) := by
    intro j s₁ s₂
    refine Measurable.and measurable_const (Measurable.and (hokz j) (Measurable.and ?_
      (Measurable.and ?_ (Measurable.and (hcl₁ s₁) (Measurable.and (hcl₂ s₂)
      (Measurable.and (hMC j) (Measurable.and (hmemT s₁ (ham.comp measurable_snd))
      (Measurable.and (hmemT s₂ (hap.comp measurable_snd))
      (Measurable.and (hmemT s₁ (hmq j 0)) (Measurable.and (hmemT s₂ (hmq j 1))
      (Measurable.and ?_ ?_)))))))))))
    · refine Measurable.forall fun q => Measurable.imp ?_ (hmemT s₁ (hmq j q)).not
      exact Measurable.and (measurableSet_setOfPred.mp
        (measurableSet_lt ((hu j).comp measurable_fst) measurable_const)) measurable_const
    · refine Measurable.forall fun q => Measurable.imp ?_ (hmemT s₂ (hmq j q)).not
      exact Measurable.and measurable_const (measurableSet_setOfPred.mp
        (measurableSet_lt measurable_const ((hv j).comp measurable_fst)))
    · exact measurableSet_setOfPred.mp (measurableSet_lt (hI₁ j s₁) measurable_const)
    · exact measurableSet_setOfPred.mp (measurableSet_lt (hI₂ j s₂) measurable_const)
  have hCost : ∀ j s₁ s₂, Measurable (s20sbCostF Fr m j s₁ s₂) := by
    intro j s₁ s₂
    have hL := (s20sb_measurable_gridLen (M := fun g => m g j) hD (hm j)).comp
      (measurable_fst : Measurable (Prod.fst : Distribution p.d × Fr.Ob → Distribution p.d))
    exact ((ENNReal.measurable_toReal.comp (hI₁ j s₁)).add
      (ENNReal.measurable_toReal.comp hL)).add (ENNReal.measurable_toReal.comp (hI₂ j s₂))
  refine Measurable.and (Measurable.exists fun j => (hokz j).and (hMC j)) ?_
  refine Measurable.forall fun n => Measurable.exists fun j => Measurable.exists fun s₁ =>
    Measurable.exists fun s₂ => (hAdm j s₁ s₂).and ?_
  exact measurableSet_setOfPred.mp (measurableSet_lt (hCost j s₁ s₂) measurable_const)

/-! ### The formula at a good sample -/

/-- The formula only reads the mark data at the sample itself. -/
theorem s20sb_goodF_congr {Ecan : Rule p} (Fr : S20cFrame p Ecan) {ι : Type}
    {ok ok' : Distribution p.d → ι → Prop} {m m' : Distribution p.d → ι → ℝ → Space p.d}
    {u u' v v' : Distribution p.d → ι → ℝ} (K : ℝ) {g : Distribution p.d}
    (hok : ∀ j, ok' g j ↔ ok g j) (hm : ∀ j, m' g j = m g j) (hu : ∀ j, u' g j = u g j)
    (hv : ∀ j, v' g j = v g j) (o : Fr.Ob) :
    s20sbGoodF Fr ok' m' u' v' K (g, o) ↔ s20sbGoodF Fr ok m u v K (g, o) := by
  simp only [s20sbGoodF, s20sbAdmF, s20sbCostF, hok, hm, hu, hv]

/-- The explicit form of an admissible certificate of a filled slot. -/
theorem s20sb_adm_iff {Ecan Dcomp : Rule p} {c₀ : ℝ} (Fr : S20cFrame p Ecan)
    (Mk : S20cMarkSys p Ecan Dcomp c₀ Fr.Ω) (g : Distribution p.d) {j : Mk.ι} (hj : Mk.ok g j)
    (T₁ T₂ : Set (Space p.d)) (o : Fr.Ob) :
    (S20cFam Fr Mk g).Adm (Mk.cat Fr g) (⟨j, hj⟩, T₁, T₂) o ↔
      (IsOpen T₁ ∧ IsOpen T₂ ∧ T₁ ⊆ Fr.Ω ∧ T₂ ⊆ Fr.Ω ∧ Disjoint T₁ T₂ ∧
        Disjoint T₁ (Mk.m g j '' Icc (Mk.u g j) 1) ∧
        Disjoint T₂ (Mk.m g j '' Icc 0 (Mk.v g j)) ∧
        (∃ δ > 0, ∀ x ∈ T₁, ∀ y ∈ Fr.Tr o \ Fr.Wm o, δ ≤ dist x y) ∧
        (∃ δ > 0, ∀ x ∈ T₂, ∀ y ∈ Fr.Tr o \ Fr.Wp o, δ ≤ dist x y) ∧
        (∃ δ > 0, ∀ x ∈ Mk.m g j '' Icc 0 1, ∀ y ∈ Fr.Tr o, δ ≤ dist x y) ∧
        ∃ (h₁ : Fr.am o ∈ T₁) (h₂ : Fr.ap o ∈ T₂) (h₃ : Mk.m g j 0 ∈ T₁)
          (h₄ : Mk.m g j 1 ∈ T₂),
          (Ecan g).toExtMetric.internal T₁ (⟨Fr.am o, h₁⟩, ⟨Mk.m g j 0, h₃⟩) < ∞ ∧
          (Ecan g).toExtMetric.internal T₂ (⟨Mk.m g j 1, h₄⟩, ⟨Fr.ap o, h₂⟩) < ∞) :=
  Iff.rfl

/-- The explicit form of the cost of a certificate of a filled slot. -/
theorem s20sb_cost_eq {Ecan Dcomp : Rule p} {c₀ : ℝ} (Fr : S20cFrame p Ecan)
    (Mk : S20cMarkSys p Ecan Dcomp c₀ Fr.Ω) (g : Distribution p.d) {j : Mk.ι} (hj : Mk.ok g j)
    (T₁ T₂ : Set (Space p.d)) (o : Fr.Ob) (h₁ : Fr.am o ∈ T₁) (h₂ : Fr.ap o ∈ T₂)
    (h₃ : Mk.m g j 0 ∈ T₁) (h₄ : Mk.m g j 1 ∈ T₂) :
    (S20cFam Fr Mk g).cost (Mk.cat Fr g) (⟨j, hj⟩, T₁, T₂) o =
      ((Ecan g).toExtMetric.internal T₁ (⟨Fr.am o, h₁⟩, ⟨Mk.m g j 0, h₃⟩)).toReal +
        ((Ecan g).toExtMetric.len (Mk.m g j) 0 1).toReal +
        ((Ecan g).toExtMetric.internal T₂ (⟨Mk.m g j 1, h₄⟩, ⟨Fr.ap o, h₂⟩)).toReal :=
  S20ObstacleFamily.cost_eq (S20cFam Fr Mk g) (Mk.cat Fr g) (⟨j, hj⟩, T₁, T₂) o h₁ h₂ h₃ h₄

/-- The rational-time mark clearance agrees with the clearance of a continuous mark in the routing
region, for a code of the class. -/
theorem s20sb_markClear_iff_frame {Ecan : Rule p} (Fr : S20cFrame p Ecan) {M : ℝ → Space p.d}
    (hM : ContinuousOn M (Icc 0 1)) (hMΩ : M '' Icc 0 1 ⊆ Fr.Ω) {o : Fr.Ob} (ho : o ∈ Fr.Env) :
    s20sbMarkClear Fr M o ↔ ∃ δ > 0, ∀ x ∈ M '' Icc 0 1, ∀ y ∈ Fr.Tr o, δ ≤ dist x y := by
  rw [s20sb_markClear_iff hM hMΩ Fr.margin_pos]
  unfold s20sbMarkClear s20sbBset
  simp only [mem_ofPred_eq, ho, true_and]

/-- **The admissibility formula at a good sample**, with the actual mark data. -/
theorem s20sb_admF_iff {Ecan Dcomp : Rule p} {c₀ : ℝ} (Fr : S20cFrame p Ecan)
    (Mk : S20cMarkSys p Ecan Dcomp c₀ Fr.Ω) {g : Distribution p.d}
    (hcont : Continuous (Ecan g).toExtMetric.val) {o : Fr.Ob} (ho : o ∈ Fr.Env) (j : Mk.ι)
    (s₁ s₂ : S20sbTubeIx (Space p.d)) :
    s20sbAdmF Fr Mk.ok Mk.m Mk.u Mk.v j s₁ s₂ (g, o) ↔
      ∃ hj : Mk.ok g j, (S20cFam Fr Mk g).Adm (Mk.cat Fr g)
        (⟨j, hj⟩, s20sbTube s₁, s20sbTube s₂) o := by
  have hval : ∀ hj : Mk.ok g j, ContinuousOn (Mk.m g j) (Icc 0 1) ∧ 0 < Mk.u g j ∧
      Mk.u g j < Mk.v g j ∧ Mk.v g j < 1 ∧ Mk.m g j '' Icc 0 1 ⊆ Fr.Ω := by
    intro hj
    obtain ⟨hcurve, -, -, hu0, huv, hv1, hmΩ, -⟩ := Mk.valid g j hj
    exact ⟨hcont.comp_continuousOn hcurve.2, hu0, huv, hv1, hmΩ⟩
  constructor
  · rintro ⟨⟨hT₁, hT₂, hT₁Ω, hT₂Ω, hT₁₂⟩, hj, hd₁, hd₂, ⟨-, -, hc₁⟩, ⟨-, -, hc₂⟩, hmc, h₁, h₂,
      h₃, h₄, hf₁, hf₂⟩
    obtain ⟨hcm, hu0, huv, hv1, hmΩ⟩ := hval hj
    refine ⟨hj, (s20sb_adm_iff Fr Mk g hj _ _ o).mpr ⟨hT₁, hT₂, hT₁Ω, hT₂Ω, hT₁₂, ?_, ?_, hc₁, hc₂,
      (s20sb_markClear_iff_frame Fr hcm hmΩ ho).mp hmc, h₁, h₂, h₃, h₄, ?_, ?_⟩⟩
    · exact (s20sb_disjoint_iff (s20sb_isOpen_tube s₁) (huv.trans hv1)
        (hcm.mono (Icc_subset_Icc hu0.le le_rfl))).mpr hd₁
    · exact (s20sb_disjoint_iff (s20sb_isOpen_tube s₂) (hu0.trans huv)
        (hcm.mono (Icc_subset_Icc le_rfl hv1.le))).mpr hd₂
    · rw [s20sb_internal_eq_intF Ecan hcont (s20sb_isOpen_tube s₁) h₁ h₃]
      exact hf₁
    · rw [s20sb_internal_eq_intF Ecan hcont (s20sb_isOpen_tube s₂) h₄ h₂]
      exact hf₂
  · rintro ⟨hj, hadm⟩
    obtain ⟨hT₁, hT₂, hT₁Ω, hT₂Ω, hT₁₂, hd₁, hd₂, hc₁, hc₂, hc₃, h₁, h₂, h₃, h₄, hf₁, hf₂⟩ :=
      (s20sb_adm_iff Fr Mk g hj _ _ o).mp hadm
    obtain ⟨hcm, hu0, huv, hv1, hmΩ⟩ := hval hj
    refine ⟨⟨hT₁, hT₂, hT₁Ω, hT₂Ω, hT₁₂⟩, hj, ?_, ?_, ⟨hT₁Ω, ho, hc₁⟩, ⟨hT₂Ω, ho, hc₂⟩,
      (s20sb_markClear_iff_frame Fr hcm hmΩ ho).mpr hc₃, h₁, h₂, h₃, h₄, ?_, ?_⟩
    · exact (s20sb_disjoint_iff (s20sb_isOpen_tube s₁) (huv.trans hv1)
        (hcm.mono (Icc_subset_Icc hu0.le le_rfl))).mp hd₁
    · exact (s20sb_disjoint_iff (s20sb_isOpen_tube s₂) (hu0.trans huv)
        (hcm.mono (Icc_subset_Icc le_rfl hv1.le))).mp hd₂
    · rw [← s20sb_internal_eq_intF Ecan hcont (s20sb_isOpen_tube s₁) h₁ h₃]
      exact hf₁
    · rw [← s20sb_internal_eq_intF Ecan hcont (s20sb_isOpen_tube s₂) h₄ h₂]
      exact hf₂

/-- **The cost formula at a good sample**, for an admissible certificate. -/
theorem s20sb_costF_eq {Ecan Dcomp : Rule p} {c₀ : ℝ} (Fr : S20cFrame p Ecan)
    (Mk : S20cMarkSys p Ecan Dcomp c₀ Fr.Ω) {g : Distribution p.d}
    (hcont : Continuous (Ecan g).toExtMetric.val) {o : Fr.Ob} {j : Mk.ι} (hj : Mk.ok g j)
    {s₁ s₂ : S20sbTubeIx (Space p.d)}
    (hadm : (S20cFam Fr Mk g).Adm (Mk.cat Fr g) (⟨j, hj⟩, s20sbTube s₁, s20sbTube s₂) o) :
    s20sbCostF Fr Mk.m j s₁ s₂ (g, o) =
      (S20cFam Fr Mk g).cost (Mk.cat Fr g) (⟨j, hj⟩, s20sbTube s₁, s20sbTube s₂) o := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h₁, h₂, h₃, h₄, -, -⟩ :=
    (s20sb_adm_iff Fr Mk g hj _ _ o).mp hadm
  rw [s20sb_cost_eq Fr Mk g hj _ _ o h₁ h₂ h₃ h₄,
    s20sb_internal_eq_intF Ecan hcont (s20sb_isOpen_tube s₁) h₁ h₃,
    s20sb_internal_eq_intF Ecan hcont (s20sb_isOpen_tube s₂) h₄ h₂,
    s20sb_len_eq _ (Mk.valid g j hj).1]
  rfl

/-- **The good formula at a good sample**: for a code of the window fibre, it says exactly that
the code misses a filled mark, has an admissible certificate and has certified cost `≤ K`. -/
theorem s20sb_goodF_iff {Ecan Dcomp : Rule p} {c₀ : ℝ} (Fr : S20cFrame p Ecan)
    (Mk : S20cMarkSys p Ecan Dcomp c₀ Fr.Ω) {g : Distribution p.d}
    (hcont : Continuous (Ecan g).toExtMetric.val) (K : ℝ) {o : Fr.Ob} (ho : o ∈ Fr.Fib g) :
    s20sbGoodF Fr Mk.ok Mk.m Mk.u Mk.v K (g, o) ↔
      (o ∈ S20cFibM Fr Mk g ∧ S20cAdmExists Fr Mk g o ∧ S20cCertCost Fr Mk g o ≤ K) := by
  have hoE : o ∈ Fr.Env := Fr.Fib_sub g ho
  have hmiss : (∃ j, Mk.ok g j ∧ s20sbMarkClear Fr (Mk.m g j) o) ↔ S20cMissed Fr.Tr Mk g o := by
    constructor
    · rintro ⟨j, hj, hc⟩
      obtain ⟨hcurve, -, -, -, -, -, hmΩ, -⟩ := Mk.valid g j hj
      exact ⟨j, hj, (s20sb_markClear_iff_frame Fr (hcont.comp_continuousOn hcurve.2) hmΩ hoE).mp hc⟩
    · rintro ⟨j, hj, hc⟩
      obtain ⟨hcurve, -, -, -, -, -, hmΩ, -⟩ := Mk.valid g j hj
      exact ⟨j, hj, (s20sb_markClear_iff_frame Fr (hcont.comp_continuousOn hcurve.2) hmΩ hoE).mpr hc⟩
  have hcert := s20sb_certCost_le_iff hcont (S20cFam Fr Mk g) (Mk.cat Fr g) o K
  have hcount : (∀ n : ℕ, ∃ (j : Mk.ι) (s₁ s₂ : S20sbTubeIx (Space p.d)),
      s20sbAdmF Fr Mk.ok Mk.m Mk.u Mk.v j s₁ s₂ (g, o) ∧
        s20sbCostF Fr Mk.m j s₁ s₂ (g, o) < K + 1 / ((n : ℝ) + 1)) ↔
      ∀ n : ℕ, ∃ (j : {j // Mk.ok g j}) (s₁ s₂ : S20sbTubeIx (Space p.d)),
        (S20cFam Fr Mk g).Adm (Mk.cat Fr g) (j, s20sbTube s₁, s20sbTube s₂) o ∧
        (S20cFam Fr Mk g).cost (Mk.cat Fr g) (j, s20sbTube s₁, s20sbTube s₂) o <
          K + 1 / ((n : ℝ) + 1) := by
    refine forall_congr' fun n => ⟨?_, ?_⟩
    · rintro ⟨j, s₁, s₂, hA, hC⟩
      obtain ⟨hj, hadm⟩ := (s20sb_admF_iff Fr Mk hcont hoE j s₁ s₂).mp hA
      exact ⟨⟨j, hj⟩, s₁, s₂, hadm, (s20sb_costF_eq Fr Mk hcont hj hadm) ▸ hC⟩
    · rintro ⟨⟨j, hj⟩, s₁, s₂, hadm, hC⟩
      exact ⟨j, s₁, s₂, (s20sb_admF_iff Fr Mk hcont hoE j s₁ s₂).mpr ⟨hj, hadm⟩,
        (s20sb_costF_eq Fr Mk hcont hj hadm).symm ▸ hC⟩
  unfold s20sbGoodF
  refine (and_congr hmiss (hcount.trans hcert.symm)).trans ?_
  exact ⟨fun h => ⟨⟨ho, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩

/-! ### The target -/

/-- **`S20cSupBorelInput` holds** (PR-SV-20's "Borel joint graph" item; Lemma 13.39's proof, text
4770–4775). For every threshold `K`, the bad relation — `o` lies in the window fibre of `g` but
misses no filled mark, has no admissible certificate, or has certified cost `> K` — agrees in
almost every `g`-section with the Borel set `S ∩ {¬ s20sbGoodF …}`. -/
theorem s20cSupBorelInput_holds (p : Parameters) : S20cSupBorelInput p := by
  intro Ecan hCan hE _hN Dcomp _hD c₀ a b Fr Mk hval hFr hMk K
  obtain ⟨-, hB, hP, ⟨S, hSm, hSae⟩, -, -, -, ham, hap⟩ := hFr
  obtain ⟨-, ok', m', u', v', a', hok', hm', hu', hv', -, hMkae⟩ := hMk
  have := hB
  have := hP
  obtain ⟨hΩo, -, -, hEnvc⟩ := hval
  have hEnvm : MeasurableSet Fr.Env := hEnvc.isClosed.measurableSet
  have hgood := s20sb_measurable_goodF hE.2.1.borel Fr hΩo hEnvm ham hap hok' hm' hu' hv' K
  refine ⟨S ∩ {z | ¬ s20sbGoodF Fr ok' m' u' v' K z}, hSm.inter
    (measurableSet_setOfPred.mpr hgood.not), ?_⟩
  filter_upwards [hSae, hMkae, s20c_ae_sample p hCan hE] with g hS hMg hsample
  intro o
  have hcongr := s20sb_goodF_congr Fr K (ok := Mk.ok) (m := Mk.m) (u := Mk.u) (v := Mk.v)
    (g := g) (fun j => ((hMg j).1).symm) (fun j => ((hMg j).2.1).symm)
    (fun j => ((hMg j).2.2.1).symm) (fun j => ((hMg j).2.2.2.1).symm) o
  rw [mem_inter_iff, mem_ofPred_eq, ← hS o, hcongr]
  constructor
  · rintro ⟨ho, hbad⟩
    exact ⟨ho, fun h => hbad ((s20sb_goodF_iff Fr Mk hsample.1 K ho).mpr h)⟩
  · rintro ⟨ho, hbad⟩
    exact ⟨ho, fun h => hbad ((s20sb_goodF_iff Fr Mk hsample.1 K ho).mp h)⟩

/-- **Piece 5 of Lemma 13.39's core holds**: every sublevel event of the cost supremum is
completed-local. -/
theorem s20cSupMeasurableInput_holds (p : Parameters) : S20cSupMeasurableInput p :=
  s20cSupMeasurableInput_of_borel (s20cSupBorelInput_holds p)

/-- The null-measurability residual of piece 5 holds. -/
theorem s20cSupNullMeasInput_holds (p : Parameters) : S20cSupNullMeasInput p :=
  s20cSupNullMeasInput_of_borel (s20cSupBorelInput_holds p)

end PositiveQMetric
