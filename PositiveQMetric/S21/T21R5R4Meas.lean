import PositiveQMetric.S21.T21R5R4
import PositiveQMetric.S21.T21R5Sb

/-!
# T4b2-hEvR4 (field 3): null-measurability of the R4 bundle's output events (R3c + R5)

Target: the clause
`∀ ε e b Z, NullMeasurableSet ((X ε e b).N ∪ (X ε e b).event' C c₁ b₀ (2⁻¹ ^ b.1) κ cR εA qR Hr
  (fun _ k => 64^{b.2}·Rsh k) (fun _ => 64^{b.2}) P.ρ₁' P.ρ₂' aD Z) ((normLGFLaw p.d).map id)`
of `T21R5cFieldInputsR4` (`S21/T21R5R4.lean:333`; the same clause, with `eventN'`, in
`T21R5R4FieldInputsN`, `S21/T21R5R4Steps.lean`), for the canonical rule and every strong
competitor (SV-21.17's measurability of the output events, paper p. 97, text 5108–5124; Lemma A.8,
text 5412–5465). Main result: `t21r5r4_hEv_holds`.

**Structure of the event** (`t21r5r4_event'_eq`): `event' = Mono ∩ E1 ∩ E2 ∩ Shell ∩ Charge ∩ Path`
— `Mono` is deterministic; `E1` (13.38) and `E2` (the gain) are Borel (T4b,
`t21r5sb_measurableSet_E1/E2`).

* **Charge** (`S21BOwnCharge`, R5): for each label a sup over two points of the own region at given
  sup-distances of a compactly exhausted internal distance; Borel through projections along compact
  factors (`t21r5r4_chargeEv_nullMeasurable`).
* **Shell** (`S21BShellContract`, R3c): each shell excess is a supremum over pairs of arm *curve
  codes* (`E24Curve d = C([0,1], Space d)`, Polish) of a Borel function of (codes, arms), so its
  superlevel sets are analytic and the excess is measurable for the σ-algebra of universally
  measurable sets (`UMT`); the contract (a series bound) is then universally measurable — QAUDIT-9
  §F2.2's "co-analytic" (`t21r5r4_shellEv_nullMeasurable`).
* **Path** (minimizing original paths visit every support and have `≥ κ|Z|` active labels): original
  paths are coded by `(T, Q) ∈ ℝ × E24Curve d` (`pathEv_eq_codes`); the activity of a label uses the
  discounted internal distance of the canonical metric in the label's region, which almost surely
  (Weyl scaling + Lemma A.2, `ae_weighted_eq_iInf_csiC`) is the exhausted constrained internal
  distance of the A.4 code of `Ecan(G − f_i)`; at the level of codes the bad set is Borel
  (`measurableSet_badC`; activity is an Fσ projection along `[0,1]⁴`, `measurableSet_actC`), its
  projection is analytic, and the clause agrees a.s. with the preimage of its complement
  (`t21r5r4_pathEv_nullMeasurable`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open HigherDimLQGMetric.DGZ (linfDist)

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S19 LQGMetric.MetricGeometry

attribute [local instance] epigraphBorel

namespace T21R5R4Meas

open T21R5Sb

variable {d : ℕ}

/-! ### Compact exhaustions of bounded open sets -/

/-- `K` exhausts `W`: compact pieces inside `W`, and every compact subset of `W` lies in one. -/
def IsExh (W : Set (Space d)) (K : ℕ → Set (Space d)) : Prop :=
  (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ W) ∧ ∀ C, IsCompact C → C ⊆ W → ∃ n, C ⊆ K n

/-- The band pieces `{a + 1/(n+1) ≤ φ ≤ b − 1/(n+1)}`. -/
def bandK (φ : Space d → ℝ) (a b : ℝ) (n : ℕ) : Set (Space d) :=
  {x | a + 1 / ((n : ℝ) + 1) ≤ φ x ∧ φ x ≤ b - 1 / ((n : ℝ) + 1)}

theorem isExh_band {φ : Space d → ℝ} (hφ : Continuous φ) {a b : ℝ}
    (hcpt : IsCompact {x | φ x ≤ b}) :
    IsExh {x | a < φ x ∧ φ x < b} (bandK φ a b) := by
  refine ⟨fun n => ?_, fun n x hx => ?_, fun C hC hCW => ?_⟩
  · have h0 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    refine hcpt.of_isClosed_subset ?_ (fun x hx => ?_)
    · exact (isClosed_le continuous_const hφ).inter (isClosed_le hφ continuous_const)
    · show φ x ≤ b
      linarith [hx.2]
  · have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · rcases C.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, empty_subset _⟩
    have hg : Continuous (fun x => min (φ x - a) (b - φ x)) :=
      (hφ.sub continuous_const).min (continuous_const.sub hφ)
    obtain ⟨x₀, hx₀, hmin⟩ := hC.exists_isMinOn hne hg.continuousOn
    have hpos : 0 < min (φ x₀ - a) (b - φ x₀) := by
      have := hCW hx₀
      exact lt_min (by linarith [this.1]) (by linarith [this.2])
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    refine ⟨n, fun x hx => ?_⟩
    have hm := hmin hx
    simp only [mem_ofPred_eq] at hm
    have h1 := min_le_left (φ x - a) (b - φ x)
    have h2 := min_le_right (φ x - a) (b - φ x)
    exact ⟨by linarith, by linarith⟩

/-- The empty set is exhausted by empty pieces. -/
theorem isExh_empty : IsExh (∅ : Set (Space d)) (fun _ => ∅) :=
  ⟨fun _ => isCompact_empty, fun _ => empty_subset _, fun _ _ hC => ⟨0, hC⟩⟩

/-! ### Internal distances in bounded open sets through compact pieces -/

/-- **Lemma A.2 on a bounded open set**: the internal distance is the infimum over the compact
pieces of an exhaustion (metric-continuous paths in a bounded set are Euclidean continuous). -/
theorem internalEDist_eq_iInf_exh (D : ExtMetric (Space d))
    (hD : LowerSemicontinuous (fun p : Space d × Space d => D p))
    {W : Set (Space d)} {K : ℕ → Set (Space d)} (hK : IsExh W K) {B : Set (Space d)}
    (hB : IsCompact B) (hWB : W ⊆ B) (x y : Space d) :
    internalEDist (D.pt '' W) (D.pt x) (D.pt y) =
      ⨅ n, internalEDist (D.pt '' K n) (D.pt x) (D.pt y) := by
  refine le_antisymm (le_iInf fun n => internalEDist_anti (image_mono (hK.2.1 n)) _ _) ?_
  refine le_iInf fun γ => ?_
  let m : EMetricSpace (Space d) := (inferInstance : EMetricSpace D.Space)
  have hm : LowerSemicontinuous (fun p : Space d × Space d => Appendix.testedDistance m p.1 p.2) :=
    hD
  have hγB : ∀ t, Appendix.ambientPoint (m := m) (γ.1 t) ∈ B := by
    intro t
    obtain ⟨u, hu, hequ⟩ := γ.2 t
    have : Appendix.ambientPoint (m := m) (γ.1 t) = u := hequ.symm
    rw [this]
    exact hWB hu
  have hc : Continuous (fun t => Appendix.ambientPoint (m := m) (γ.1 t)) :=
    Appendix.continuous_ambient_of_compact_range m hm hB hγB γ.1.continuous
  have hW : range (fun t => Appendix.ambientPoint (m := m) (γ.1 t)) ⊆ W := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨u, hu, hequ⟩ := γ.2 t
    have : Appendix.ambientPoint (m := m) (γ.1 t) = u := hequ.symm
    show Appendix.ambientPoint (m := m) (γ.1 t) ∈ W
    rw [this]
    exact hu
  obtain ⟨n, hn⟩ := hK.2.2 _ (isCompact_range hc) hW
  refine (iInf_le _ n).trans (internalEDist_le_pathLength γ.1 fun t => ?_)
  exact ⟨_, hn ⟨t, rfl⟩, rfl⟩

/-- A code-level compactly constrained distance is `⊤` from a point outside the constraint. -/
theorem csiC_eq_top_left {c : EF d} {K : Set (Space d)} {x : Space d} (hx : x ∉ K)
    (y : Space d) : csiC c K x y = ⊤ := by
  unfold csiC Appendix.constrainedSpeedInf
  refine top_unique (le_iInf fun _ => le_iInf fun P => le_iInf fun h0 => ?_)
  exact absurd (h0 ▸ (P 0).2) hx

theorem csiC_eq_top_right {c : EF d} {K : Set (Space d)} (x : Space d) {y : Space d}
    (hy : y ∉ K) : csiC c K x y = ⊤ := by
  unfold csiC Appendix.constrainedSpeedInf
  refine top_unique (le_iInf fun _ => le_iInf fun P => le_iInf fun _ => le_iInf fun h1 => ?_)
  exact absurd (h1 ▸ (P 1).2) hy

/-- The weighted distance in `U` is `⊤` from a point outside `U`. -/
theorem weightedDistOn_eq_top_left {α : Type*} (D : ExtMetric α) (w : α → ℝ) {U : Set α}
    {x : α} (hx : x ∉ U) (y : α) : D.weightedDistOn w U (x, y) = ⊤ := by
  unfold ExtMetric.weightedDistOn weylDistOn
  refine top_unique (le_iInf fun P => le_iInf fun _ => le_iInf fun h0 => le_iInf fun _ =>
    le_iInf fun hS => ?_)
  obtain ⟨u, hu, hequ⟩ := hS (left_mem_Icc.mpr zero_le_one)
  have : u = x := hequ.trans h0
  exact absurd (this ▸ hu) hx

theorem weightedDistOn_eq_top_right {α : Type*} (D : ExtMetric α) (w : α → ℝ) {U : Set α}
    (x : α) {y : α} (hy : y ∉ U) : D.weightedDistOn w U (x, y) = ⊤ := by
  unfold ExtMetric.weightedDistOn weylDistOn
  refine top_unique (le_iInf fun P => le_iInf fun _ => le_iInf fun _ => le_iInf fun h1 =>
    le_iInf fun hS => ?_)
  obtain ⟨u, hu, hequ⟩ := hS (right_mem_Icc.mpr zero_le_one)
  have : u = y := hequ.trans h1
  exact absurd (this ▸ hu) hy

variable {p : Parameters}

/-- **The unit-weight distance in a bounded open set at the code level.** -/
theorem weightedDistOn_one_eq_iInf_csiC (D : MetricValue p) {W : Set (Space p.d)}
    {K : ℕ → Set (Space p.d)} (hK : IsExh W K) {B : Set (Space p.d)} (hB : IsCompact B)
    (hWB : W ⊆ B) (x y : Space p.d) :
    D.toExtMetric.weightedDistOn (fun _ => 1) W (x, y) = ⨅ n, csiC (epi D) (K n) x y := by
  by_cases hx : x ∈ W
  · by_cases hy : y ∈ W
    · have h1 := D.toExtMetric.weightedDistOn_const W one_pos ⟨x, hx⟩ ⟨y, hy⟩
      rw [ENNReal.ofReal_one, one_mul] at h1
      rw [h1]
      unfold ExtMetric.internal
      rw [internalEDist_eq_iInf_exh D.toExtMetric D.lowerSemicontinuous hK hB hWB x y]
      exact iInf_congr fun n => internal_eq_csiC D (K n) x y
    · rw [weightedDistOn_eq_top_right _ _ x hy]
      exact (top_unique (le_iInf fun n => (csiC_eq_top_right x
        (fun h => hy (hK.2.1 n h))).ge)).symm
  · rw [weightedDistOn_eq_top_left _ _ hx y]
    exact (top_unique (le_iInf fun n => (csiC_eq_top_left
      (fun h => hx (hK.2.1 n h)) y).ge)).symm

/-! ### Cubes -/

theorem isCompact_cubeLe (z : Space d) (r : ℝ) :
    IsCompact {x : Space d | cubicalRadius (x - z) ≤ r} := by
  have hc : Continuous (fun x : Space d => cubicalRadius (x - z)) :=
    Interfaces.i11_cubicalRadius_continuous.comp (continuous_id.sub continuous_const)
  refine (isCompact_closedBall z (Real.sqrt d * |r|)).of_isClosed_subset
    (isClosed_le hc continuous_const) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (norm_le_sqrt_mul_cubicalRadius _).trans
    (mul_le_mul_of_nonneg_left ((show cubicalRadius (x - z) ≤ r from hx).trans (le_abs_self _))
      (Real.sqrt_nonneg _))

theorem cubicalRadius_nonneg' (x : Space d) : 0 ≤ cubicalRadius x := norm_nonneg _

/-- An open cube, its exhaustion and a compact superset. -/
theorem exh_cube (z : Space d) (r : ℝ) :
    ∃ (K : ℕ → Set (Space d)) (B : Set (Space d)),
      IsExh {y | cubicalRadius (y - z) < r} K ∧ IsCompact B ∧
        {y | cubicalRadius (y - z) < r} ⊆ B := by
  have hc : Continuous (fun x : Space d => cubicalRadius (x - z)) :=
    Interfaces.i11_cubicalRadius_continuous.comp (continuous_id.sub continuous_const)
  have heq : {y : Space d | cubicalRadius (y - z) < r} =
      {y | (-1 : ℝ) < cubicalRadius (y - z) ∧ cubicalRadius (y - z) < r} := by
    ext y
    simp only [mem_ofPred_eq]
    exact ⟨fun h => ⟨by linarith [cubicalRadius_nonneg' (y - z)], h⟩, fun h => h.2⟩
  refine ⟨bandK (fun x => cubicalRadius (x - z)) (-1) r, {x | cubicalRadius (x - z) ≤ r}, ?_,
    isCompact_cubeLe z r, fun y (hy : cubicalRadius (y - z) < r) => (le_of_lt hy : cubicalRadius (y - z) ≤ r)⟩
  rw [heq]
  exact isExh_band hc (isCompact_cubeLe z r)

theorem exh_empty' :
    ∃ (K : ℕ → Set (Space d)) (B : Set (Space d)),
      IsExh (∅ : Set (Space d)) K ∧ IsCompact B ∧ (∅ : Set (Space d)) ⊆ B :=
  ⟨fun _ => ∅, ∅, isExh_empty, isCompact_empty, empty_subset _⟩

/-! ### The own-region charge (R5) at the code level -/

/-- The own-region charge at the code level, for an exhaustion `K` of the region. -/
def ocSet (K : ℕ → Set (Space d)) (z : Space d) (rad ρ₁ ρ₂ a : ℝ) : Set (EF d × ℝ) :=
  {w | ∀ n x y, cubicalRadius (x - z) ≤ ρ₁ * rad → ρ₂ * rad ≤ cubicalRadius (y - z) →
    ENNReal.ofReal (a * w.2) ≤ csiC w.1 (K n) x y}

theorem ownCharge_iff (D : MetricValue p) {W : Set (Space p.d)} {K : ℕ → Set (Space p.d)}
    (hK : IsExh W K) {B : Set (Space p.d)} (hB : IsCompact B) (hWB : W ⊆ B) (z : Space p.d)
    (rad ρ₁ ρ₂ a S : ℝ) :
    S21BOwnCharge D.toExtMetric z rad ρ₁ ρ₂ (a * S) W ↔ (epi D, S) ∈ ocSet K z rad ρ₁ ρ₂ a := by
  simp only [S21BOwnCharge, ocSet, mem_ofPred_eq, weightedDistOn_one_eq_iInf_csiC D hK hB hWB,
    le_iInf_iff]
  exact ⟨fun h n x y hx hy => h x y hx hy n, fun h x y hx hy n => h n x y hx hy⟩

/-- **The code-level charge set is universally measurable** (its complement is a countable union
of analytic projections of Borel sets; Lemma A.8). -/
theorem um_ocSet {K : ℕ → Set (Space d)} (hK : ∀ n, IsCompact (K n)) (z : Space d)
    (rad ρ₁ ρ₂ a : ℝ) : UM (ocSet K z rad ρ₁ ρ₂ a) := by
  have hrad : Continuous (fun x : Space d => cubicalRadius (x - z)) :=
    Interfaces.i11_cubicalRadius_continuous.comp (continuous_id.sub continuous_const)
  let A : ℕ → Set ((EF d × ℝ) × (Space d × Space d)) := fun n =>
    {v | cubicalRadius (v.2.1 - z) ≤ ρ₁ * rad ∧ ρ₂ * rad ≤ cubicalRadius (v.2.2 - z) ∧
      csiC v.1.1 (K n) v.2.1 v.2.2 < ENNReal.ofReal (a * v.1.2)}
  have hA : ∀ n, MeasurableSet (A n) := by
    intro n
    have h1 : MeasurableSet {v : (EF d × ℝ) × (Space d × Space d) |
        cubicalRadius (v.2.1 - z) ≤ ρ₁ * rad} :=
      (isClosed_le (hrad.comp (continuous_fst.comp continuous_snd)) continuous_const).measurableSet
    have h2 : MeasurableSet {v : (EF d × ℝ) × (Space d × Space d) |
        ρ₂ * rad ≤ cubicalRadius (v.2.2 - z)} :=
      (isClosed_le continuous_const (hrad.comp (continuous_snd.comp continuous_snd))).measurableSet
    have hcs : Measurable (fun v : (EF d × ℝ) × (Space d × Space d) =>
        csiC v.1.1 (K n) v.2.1 v.2.2) := by
      have h0 := (lsc_csiC (d := d) (hK n)).comp
        (show Continuous (fun v : (EF d × ℝ) × (Space d × Space d) => (v.1.1, v.2)) by fun_prop)
      exact h0.measurable
    have hr : Measurable (fun v : (EF d × ℝ) × (Space d × Space d) =>
        ENNReal.ofReal (a * v.1.2)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_snd.comp measurable_fst))
    exact h1.inter (h2.inter (measurableSet_lt hcs hr))
  have hcompl : (ocSet K z rad ρ₁ ρ₂ a)ᶜ = ⋃ n, Prod.fst '' A n := by
    ext w
    simp only [ocSet, mem_compl_iff, mem_ofPred_eq, not_forall, not_le, mem_iUnion, mem_image,
      A, Prod.exists]
    constructor
    · rintro ⟨n, x, y, hx, hy, h⟩
      exact ⟨n, w.1, w.2, x, y, ⟨hx, hy, h⟩, rfl⟩
    · rintro ⟨n, c, S, x, y, ⟨hx, hy, h⟩, rfl⟩
      exact ⟨n, x, y, hx, hy, h⟩
  have hum : UM (ocSet K z rad ρ₁ ρ₂ a)ᶜ := by
    rw [hcompl]
    exact UM.iUnion fun n => UM.of_analyticSet
      ((hA n).analyticSet.image_of_continuous continuous_fst)
  simpa only [compl_compl] using hum.compl

/-! ### The retyped output event, clause by clause -/

/-- R3c's shell clause of the output event: every label's thin-shell contract. -/
def t21r5r4ShellEv (X : T21R5cFieldData d) (εA qR Hr : ℝ) (Rsh : Space d → ℕ → ℝ)
    (Z : Finset (Space d)) : Set (DistRd d) :=
  {G | ∀ j ∈ Z, S21BShellContract (X.Dz Z G) (X.Em G) j (Rsh j) εA (X.sf j G) qR Hr}

/-- R5's charge clause of the output event: every label's own-region crossing charge. -/
def t21r5r4ChargeEv (X : T21R5cFieldData d) (q aD : ℝ) (rad : Space d → ℝ) (ρ₁ ρ₂ : ℝ)
    (Z : Finset (Space d)) : Set (DistRd d) :=
  {G | ∀ j ∈ Z, S21BOwnCharge (X.Dz Z G) j (rad j) ρ₁ ρ₂ (aD * q * X.Sf G) (X.R j)}

/-- The path clause of the retyped event (no restoration conjunct): every minimizing unit-speed
original path of `D_{G−f_Z}` in `K` between the endpoint sets visits every support and has at
least `κ|Z|` active labels. -/
def t21r5r4PathEv (X : T21R5cFieldData d) (c₁ b₀ q κ : ℝ) (Z : Finset (Space d)) :
    Set (DistRd d) :=
  {G | ∀ O : OriginalPath (X.Dz Z G),
    O.duration = (s21SetDist (X.Dz Z G) X.K (X.K₁f G) (X.K₂f G)).toReal →
    (∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ X.K) → O.curve 0 ∈ X.K₁f G →
    O.curve O.duration ∈ X.K₂f G →
    (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) O.duration, 0 < X.f i (O.curve t)) ∧
    κ * Z.card ≤ (s21BActiveSet (X.Em G) X.ξ c₁ (b₀ * q * X.Sf G) X.f X.R Z O.curve
      O.duration).card}

/-- **The retyped coloured output event, clause by clause.** -/
theorem t21r5r4_event'_eq (X : T21R5cFieldData d) (C c₁ b₀ q κ cR εA qR Hr : ℝ)
    (Rsh : Space d → ℕ → ℝ) (rad : Space d → ℝ) (ρ₁ ρ₂ aD : ℝ) (Z : Finset (Space d)) :
    X.event' C c₁ b₀ q κ cR εA qR Hr Rsh rad ρ₁ ρ₂ aD Z =
      {_G | ∃ c, ∀ x ∈ Z, X.col x = c} ∩ (t21r5sbE1 X C ∩ (t21r5sbE2 X q Z ∩
        (t21r5r4ShellEv X εA qR Hr Rsh Z ∩ (t21r5r4ChargeEv X q aD rad ρ₁ ρ₂ Z ∩
          t21r5r4PathEv X c₁ b₀ q κ Z)))) := by
  ext G
  simp only [T21R5cFieldData.event', s21BOutputEvent', S21BOutputPred', mem_ofPred_eq,
    mem_inter_iff, t21r5sbE1, t21r5sbE2, t21r5r4ShellEv, t21r5r4ChargeEv, t21r5r4PathEv, id]

/-- **The charge clause is null-measurable** for data tied to the rules, when every label's
region is a bounded open set with a compact exhaustion. -/
theorem t21r5r4_chargeEv_nullMeasurable (Ecan Dcomp : Rule p) (hDs : Strong p Dcomp)
    {V₁ V₂ U₁ U₂ : Set (Space p.d)} (e : (Fin p.d → ℚ) × (Fin p.d → ℚ)) (η : ℝ)
    (X : T21R5cFieldData p.d) (hX : T21R5SbTied p Ecan Dcomp V₁ V₂ U₁ U₂ e η X)
    (q aD : ℝ) (rad : Space p.d → ℝ) (ρ₁ ρ₂ : ℝ) (Z : Finset (Space p.d))
    (hR : ∀ j ∈ Z, ∃ (K : ℕ → Set (Space p.d)) (B : Set (Space p.d)),
      IsExh (X.R j) K ∧ IsCompact B ∧ X.R j ⊆ B)
    (μ : Measure (DistRd p.d)) [IsFiniteMeasure μ] :
    NullMeasurableSet (t21r5r4ChargeEv X q aD rad ρ₁ ρ₂ Z) μ := by
  obtain ⟨-, -, -, -, -, hSf, hDz⟩ := hX
  have hσ : Measurable (fun G : DistRd p.d =>
      (epi (Dcomp (addFun G (-X.Fz Z))), s21Unit p 1 0 G)) :=
    (hDs.2.1.borel.comp (measurable_addFun_left (-X.Fz Z))).prodMk (s21Unit_measurable p 1 0)
  have heq : t21r5r4ChargeEv X q aD rad ρ₁ ρ₂ Z = ⋂ j ∈ (Z : Set (Space p.d)),
      {G | S21BOwnCharge (X.Dz Z G) j (rad j) ρ₁ ρ₂ (aD * q * X.Sf G) (X.R j)} := by
    ext G
    simp only [t21r5r4ChargeEv, mem_ofPred_eq, mem_iInter, Finset.mem_coe]
  rw [heq]
  refine NullMeasurableSet.biInter Z.countable_toSet fun j hj => ?_
  obtain ⟨K, B, hK, hB, hRB⟩ := hR j hj
  have hpre : {G | S21BOwnCharge (X.Dz Z G) j (rad j) ρ₁ ρ₂ (aD * q * X.Sf G) (X.R j)} =
      (fun G : DistRd p.d => (epi (Dcomp (addFun G (-X.Fz Z))), s21Unit p 1 0 G)) ⁻¹'
        ocSet K j (rad j) ρ₁ ρ₂ (aD * q) := by
    ext G
    simp only [mem_ofPred_eq, mem_preimage, hDz Z G, hSf G]
    exact ownCharge_iff _ hK hB hRB j (rad j) ρ₁ ρ₂ (aD * q) _
  rw [hpre]
  exact UM.preimage (um_ocSet hK.1 j (rad j) ρ₁ ρ₂ (aD * q)) μ hσ

/-- **CONDITIONAL skeleton: the step part's event `N ∪ event'` is null-measurable** once the
shell and path clauses are (for monochromatic `Z`). -/
theorem t21r5r4_eventN'_nullMeasurable_of (Ecan Dcomp : Rule p) (hEs : Strong p Ecan)
    (hDs : Strong p Dcomp) {V₁ V₂ U₁ U₂ : Set (Space p.d)} (hV₁ : IsCompact V₁)
    (hV₂ : IsCompact V₂) (hU₁ : IsCompact U₁) (hU₂ : IsCompact U₂)
    (e : (Fin p.d → ℚ) × (Fin p.d → ℚ)) (η : ℝ) (X : T21R5cFieldData p.d)
    (hX : T21R5SbTied p Ecan Dcomp V₁ V₂ U₁ U₂ e η X) (C c₁ b₀ q κ cR εA qR Hr : ℝ)
    (Rsh : Space p.d → ℕ → ℝ) (rad : Space p.d → ℝ) (ρ₁ ρ₂ aD : ℝ) (Z : Finset (Space p.d))
    (μ : Measure (DistRd p.d)) [IsFiniteMeasure μ] (hN : μ X.N = 0)
    (hR : ∀ j ∈ Z, ∃ (K : ℕ → Set (Space p.d)) (B : Set (Space p.d)),
      IsExh (X.R j) K ∧ IsCompact B ∧ X.R j ⊆ B)
    (hshell : (∃ c, ∀ x ∈ Z, X.col x = c) →
      NullMeasurableSet (t21r5r4ShellEv X εA qR Hr Rsh Z) μ)
    (hpath : (∃ c, ∀ x ∈ Z, X.col x = c) →
      NullMeasurableSet (t21r5r4PathEv X c₁ b₀ q κ Z) μ) :
    NullMeasurableSet (X.N ∪ X.event' C c₁ b₀ q κ cR εA qR Hr Rsh rad ρ₁ ρ₂ aD Z) μ := by
  refine (NullMeasurableSet.of_null hN).union ?_
  rw [t21r5r4_event'_eq]
  by_cases hm : ∃ c, ∀ x ∈ Z, X.col x = c
  · refine NullMeasurableSet.inter (MeasurableSet.const _).nullMeasurableSet ?_
    refine (t21r5sb_measurableSet_E1 Ecan Dcomp hEs hDs hV₁ hV₂ hU₁ hU₂ e η X hX C
      ).nullMeasurableSet.inter ?_
    refine (t21r5sb_measurableSet_E2 Ecan Dcomp hEs hDs hV₁ hV₂ hU₁ hU₂ e η X hX q Z
      ).nullMeasurableSet.inter ?_
    exact (hshell hm).inter ((t21r5r4_chargeEv_nullMeasurable Ecan Dcomp hDs e η X hX q aD rad
      ρ₁ ρ₂ Z hR μ).inter (hpath hm))
  · have hempty : {_G : DistRd p.d | ∃ c, ∀ x ∈ Z, X.col x = c} = ∅ := by
      ext G
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact hm
    rw [hempty, empty_inter]
    exact MeasurableSet.empty.nullMeasurableSet

/-! ### R3c's shell clause: arms as curve codes -/

section Shell

local instance t21r5r4CurveMeas : MeasurableSpace (E24Curve d) := borel _
local instance t21r5r4CurveBorel : BorelSpace (E24Curve d) := ⟨rfl⟩

/-- The affine reparametrization of a curve on `[a, b]` as a curve code on `[0, 1]`. -/
def reparam (A : ℝ → Space d) (a b : ℝ) (hab : a ≤ b) (hA : ContinuousOn A (Icc a b)) :
    E24Curve d :=
  ⟨fun τ => A (a + (b - a) * (τ : ℝ)), hA.comp_continuous (by fun_prop) (fun τ =>
    ⟨by nlinarith [τ.2.1, τ.2.2], by nlinarith [τ.2.1, τ.2.2]⟩)⟩

theorem reparam_ext {A : ℝ → Space d} {a b : ℝ} (hab : a ≤ b) (hA : ContinuousOn A (Icc a b))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IccExtend zero_le_one (reparam A a b hab hA) t = A (a + (b - a) * t) := by
  rw [IccExtend_of_mem zero_le_one _ ht]
  rfl

theorem reparam_mem {a b t : ℝ} (hab : a ≤ b) (ht : t ∈ Icc (0 : ℝ) 1) :
    a + (b - a) * t ∈ Icc a b :=
  ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩

theorem reparam_image {A : ℝ → Space d} {a b : ℝ} (hab : a < b) (hA : ContinuousOn A (Icc a b)) :
    IccExtend zero_le_one (reparam A a b hab.le hA) '' Icc 0 1 = A '' Icc a b := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [reparam_ext hab.le hA ht]
    exact ⟨_, reparam_mem hab.le ht, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    have hba : 0 < b - a := by linarith
    have hmem : (s - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [hs.1]) hba.le, (div_le_one hba).2 (by linarith [hs.2])⟩
    refine ⟨(s - a) / (b - a), hmem, ?_⟩
    rw [reparam_ext hab.le hA hmem]
    congr 1
    field_simp
    ring

theorem reparam_len (D : ExtMetric (Space d)) {A : ℝ → Space d} {a b : ℝ} (hab : a ≤ b)
    (hA : ContinuousOn A (Icc a b)) :
    D.len (IccExtend zero_le_one (reparam A a b hab hA)) 0 1 = D.len A a b := by
  unfold ExtMetric.len
  have he : curveLength (D.pt ∘ IccExtend zero_le_one (reparam A a b hab hA)) 0 1 =
      curveLength ((D.pt ∘ A) ∘ fun t => a + (b - a) * t) 0 1 :=
    curveLength_congr fun t ht => by
      simp only [Function.comp_apply, reparam_ext hab hA ht]
  rw [he, curveLength_comp_of_continuousOn_monotoneOn _ zero_le_one (by fun_prop)
    (fun x _ y _ hxy => by nlinarith)]
  rw [show a + (b - a) * 0 = a by ring, show a + (b - a) * 1 = b by ring]

theorem reparam_isCurve (D : ExtMetric (Space d)) {A : ℝ → Space d} {a b : ℝ} (hab : a ≤ b)
    (hA : ContinuousOn A (Icc a b)) (h : D.IsCurve A a b) :
    D.IsCurve (IccExtend zero_le_one (reparam A a b hab hA)) 0 1 := by
  refine ⟨zero_le_one, ?_⟩
  have h1 : ContinuousOn ((D.pt ∘ A) ∘ fun t => a + (b - a) * t) (Icc 0 1) :=
    h.2.comp (by fun_prop : Continuous fun t : ℝ => a + (b - a) * t).continuousOn
      (fun t ht => reparam_mem hab ht)
  exact h1.congr fun t ht => by simp only [Function.comp_apply, reparam_ext hab hA ht]

theorem reparam_arm {z : Space d} {R : ℕ → ℝ} {k : ℕ} {A : ℝ → Space d} {a b : ℝ}
    (h : b2ShellArm z R k A a b) :
    b2ShellArm z R k (IccExtend zero_le_one (reparam A a b h.1.le h.2.1)) 0 1 := by
  obtain ⟨hab, hA, hsh, hend⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have e0 : IccExtend zero_le_one (reparam A a b hab.le hA) 0 = A a := by
    rw [reparam_ext hab.le hA h0, mul_zero, add_zero]
  have e1 : IccExtend zero_le_one (reparam A a b hab.le hA) 1 = A b := by
    rw [reparam_ext hab.le hA h1, mul_one, add_sub_cancel]
  refine ⟨zero_lt_one, (reparam A a b hab.le hA).continuous.Icc_extend'.continuousOn,
    fun t ht => ?_, ?_⟩
  · rw [reparam_ext hab.le hA ht]
    exact hsh _ (reparam_mem hab.le ht)
  · rw [e0, e1]
    exact hend

/-- A shell arm given by a curve code (metric level). -/
def ArmM (D : ExtMetric (Space d)) (z : Space d) (R : ℕ → ℝ) (k : ℕ) (Q : E24Curve d) : Prop :=
  b2ShellArm z R k (IccExtend zero_le_one Q) 0 1 ∧ D.IsCurve (IccExtend zero_le_one Q) 0 1 ∧
    D.len (IccExtend zero_le_one Q) 0 1 < ⊤

/-- The excess term of two arm codes (metric level). -/
def termM (D E : ExtMetric (Space d)) (z : Space d) (R : ℕ → ℝ) (ε s : ℝ) (k : ℕ)
    (Qm Qp : E24Curve d) : ℝ≥0∞ :=
  (E.internalSetDist (b2Shell z R k) (Subtype.val ⁻¹' (IccExtend zero_le_one Qm '' Icc 0 1))
      (Subtype.val ⁻¹' (IccExtend zero_le_one Qp '' Icc 0 1)) -
    ENNReal.ofReal ε * (D.len (IccExtend zero_le_one Qm) 0 1 +
      D.len (IccExtend zero_le_one Qp) 0 1)) / ENNReal.ofReal s

/-- **The shell excess is a supremum over pairs of arm codes.** -/
theorem shellExcess_eq_codes (D E : ExtMetric (Space d)) (z : Space d) (R : ℕ → ℝ) (ε s : ℝ)
    (k : ℕ) :
    s21BShellExcess D E z R ε s k = ⨆ (Qm : E24Curve d) (Qp : E24Curve d)
      (_ : ArmM D z R k Qm) (_ : ArmM D z R k Qp), termM D E z R ε s k Qm Qp := by
  apply le_antisymm
  · unfold s21BShellExcess
    refine iSup_le fun Am => iSup_le fun am => iSup_le fun bm => iSup_le fun hAm =>
      iSup_le fun hDm => iSup_le fun hlm => iSup_le fun Ap => iSup_le fun ap =>
      iSup_le fun bp => iSup_le fun hAp => iSup_le fun hDp => iSup_le fun hlp => ?_
    refine le_iSup_of_le (reparam Am am bm hAm.1.le hAm.2.1) <|
      le_iSup_of_le (reparam Ap ap bp hAp.1.le hAp.2.1) <|
      le_iSup_of_le ⟨reparam_arm hAm, reparam_isCurve D hAm.1.le hAm.2.1 hDm,
        by rw [reparam_len]; exact hlm⟩ <|
      le_iSup_of_le ⟨reparam_arm hAp, reparam_isCurve D hAp.1.le hAp.2.1 hDp,
        by rw [reparam_len]; exact hlp⟩ (le_of_eq ?_)
    unfold termM
    rw [reparam_image hAm.1 hAm.2.1, reparam_image hAp.1 hAp.2.1, reparam_len, reparam_len]
  · refine iSup_le fun Qm => iSup_le fun Qp => iSup_le fun hm => iSup_le fun hp => ?_
    unfold s21BShellExcess termM
    exact le_iSup_of_le (IccExtend zero_le_one Qm) <| le_iSup_of_le 0 <| le_iSup_of_le 1 <|
      le_iSup_of_le hm.1 <| le_iSup_of_le hm.2.1 <| le_iSup_of_le hm.2.2 <|
      le_iSup_of_le (IccExtend zero_le_one Qp) <| le_iSup_of_le 0 <| le_iSup_of_le 1 <|
      le_iSup_of_le hp.1 <| le_iSup_of_le hp.2.1 <| le_iSup_of_le hp.2.2 le_rfl

/-! ### Arms at the code level (A.4 codes, Lemmas A.2 and A.9) -/

/-- The `c`-length of a curve code. -/
def lenC (c : EF d) (Q : E24Curve d) : ℝ≥0∞ :=
  HigherDimLQGMetric.curveLengthWith (fun u v => c (u, v)) (IccExtend zero_le_one Q) 0 1

/-- Uniform `c`-continuity of a curve code (countable form). -/
def UcC (c : EF d) (Q : E24Curve d) : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, ∀ τ τ' : Icc (0 : ℝ) 1, edist τ τ' < ((m : ℝ≥0∞) + 1)⁻¹ →
    c (Q τ, Q τ') ≤ ((n : ℝ≥0∞) + 1)⁻¹

/-- A shell arm at the code level. -/
def ArmC (c : EF d) (z : Space d) (R : ℕ → ℝ) (k : ℕ) (Q : E24Curve d) : Prop :=
  (∀ τ : Icc (0 : ℝ) 1, R k ≤ linfDist z (Q τ) ∧ linfDist z (Q τ) ≤ R (k + 1)) ∧
  ((linfDist z (Q (e24p01 0)) = R (k + 1) ∧ linfDist z (Q (e24p01 1)) = R k) ∨
    (linfDist z (Q (e24p01 0)) = R k ∧ linfDist z (Q (e24p01 1)) = R (k + 1))) ∧
  UcC c Q ∧ lenC c Q < ⊤

/-- The internal set distance between two arm codes in the pieces of an exhaustion. -/
def isC (c : EF d) (K : ℕ → Set (Space d)) (Qm Qp : E24Curve d) : ℝ≥0∞ :=
  ⨅ n, ⨅ τ : Icc (0 : ℝ) 1, ⨅ τ' : Icc (0 : ℝ) 1, csiC c (K n) (Qm τ) (Qp τ')

/-- The excess term at the code level. -/
def termC (w : EF d × EF d × ℝ) (K : ℕ → Set (Space d)) (ε : ℝ) (Qm Qp : E24Curve d) :
    ℝ≥0∞ :=
  (isC w.2.1 K Qm Qp - ENNReal.ofReal ε * (lenC w.1 Qm + lenC w.1 Qp)) / ENNReal.ofReal w.2.2

theorem two_inv_le {n : ℕ} : ((n : ℝ≥0∞) + 1)⁻¹ ≤ (n : ℝ≥0∞)⁻¹ :=
  ENNReal.inv_le_inv.2 le_self_add

theorem succ_inv_pos (n : ℕ) : 0 < ((n : ℝ≥0∞) + 1)⁻¹ :=
  ENNReal.inv_pos.2 (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)

theorem ucC_iff (D : MetricValue p) (Q : E24Curve p.d) :
    UcC (epi D) Q ↔ D.toExtMetric.IsCurve (IccExtend zero_le_one Q) 0 1 := by
  have hval : ∀ τ τ' : Icc (0 : ℝ) 1, (epi D) (Q τ, Q τ') =
      edist (D.toExtMetric.pt (IccExtend zero_le_one Q τ))
        (D.toExtMetric.pt (IccExtend zero_le_one Q τ')) := by
    intro τ τ'
    rw [IccExtend_val, IccExtend_val]
    rfl
  constructor
  · intro h
    refine ⟨zero_le_one, ?_⟩
    rw [EMetric.continuousOn_iff]
    intro b hb ε hε
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hε.ne'
    obtain ⟨m, hm⟩ := h n
    refine ⟨((m : ℝ≥0∞) + 1)⁻¹, succ_inv_pos m, fun a ha hab => ?_⟩
    have h1 := hm ⟨a, ha⟩ ⟨b, hb⟩ (by rw [Subtype.edist_eq]; exact hab)
    rw [hval] at h1
    exact lt_of_le_of_lt h1 (lt_of_le_of_lt two_inv_le hn)
  · intro h n
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous h.2
    rw [EMetric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ, hδ'⟩ := huc _ (succ_inv_pos n)
    obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt hδ.ne'
    refine ⟨m, fun τ τ' hττ' => ?_⟩
    rw [hval]
    have h1 : edist (τ : ℝ) (τ' : ℝ) < δ := by
      rw [← Subtype.edist_eq]
      exact lt_trans (lt_of_lt_of_le hττ' two_inv_le) hm
    exact (hδ' τ.2 τ'.2 h1).le

theorem lenC_epi (D : MetricValue p) (Q : E24Curve p.d) :
    lenC (epi D) Q = D.toExtMetric.len (IccExtend zero_le_one Q) 0 1 :=
  e24_curveLengthWith_eq_len D.toExtMetric (IccExtend zero_le_one Q) 0 1

theorem armM_iff (D : MetricValue p) (z : Space p.d) (R : ℕ → ℝ) (k : ℕ) (Q : E24Curve p.d) :
    ArmM D.toExtMetric z R k Q ↔ ArmC (epi D) z R k Q := by
  unfold ArmM ArmC b2ShellArm
  rw [ucC_iff, lenC_epi]
  have hsh : (∀ t ∈ Icc (0 : ℝ) 1, R k ≤ linfDist z (IccExtend zero_le_one Q t) ∧
      linfDist z (IccExtend zero_le_one Q t) ≤ R (k + 1)) ↔
      (∀ τ : Icc (0 : ℝ) 1, R k ≤ linfDist z (Q τ) ∧ linfDist z (Q τ) ≤ R (k + 1)) := by
    constructor
    · intro h τ
      have := h τ.1 τ.2
      rwa [IccExtend_val] at this
    · intro h t ht
      rw [IccExtend_of_mem zero_le_one Q ht]
      exact h _
  rw [hsh]
  have hc : ContinuousOn (IccExtend zero_le_one Q) (Icc 0 1) :=
    Q.continuous.Icc_extend'.continuousOn
  constructor
  · rintro ⟨⟨-, -, h1, h2⟩, h3, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨zero_lt_one, hc, h1, h2⟩, h3, h4⟩

/-- The unit-weight internal set distance between two arm images in a bounded open set, at the
code level. -/
theorem internalSetDist_eq_isC (E : MetricValue p) {U : Set (Space p.d)}
    {K : ℕ → Set (Space p.d)} (hK : IsExh U K) {B : Set (Space p.d)} (hB : IsCompact B)
    (hUB : U ⊆ B) (Qm Qp : E24Curve p.d) :
    E.toExtMetric.internalSetDist U (Subtype.val ⁻¹' (IccExtend zero_le_one Qm '' Icc 0 1))
      (Subtype.val ⁻¹' (IccExtend zero_le_one Qp '' Icc 0 1)) = isC (epi E) K Qm Qp := by
  set g : Space p.d → Space p.d → ℝ≥0∞ := fun a b => ⨅ n, csiC (epi E) (K n) a b with hgdef
  have hg : ∀ x y : U, E.toExtMetric.internal U (x, y) = g x y := by
    intro x y
    unfold ExtMetric.internal
    rw [internalEDist_eq_iInf_exh _ E.lowerSemicontinuous hK hB hUB]
    exact iInf_congr fun n => internal_eq_csiC E (K n) x y
  have hgtop : ∀ a b, (a ∉ U ∨ b ∉ U) → g a b = ⊤ := by
    intro a b h
    refine top_unique (le_iInf fun n => ?_)
    rcases h with ha | hb
    · exact (csiC_eq_top_left (fun h => ha (hK.2.1 n h)) b).ge
    · exact (csiC_eq_top_right a (fun h => hb (hK.2.1 n h))).ge
  have hisC : isC (epi E) K Qm Qp = ⨅ τ : Icc (0 : ℝ) 1, ⨅ τ' : Icc (0 : ℝ) 1, g (Qm τ) (Qp τ') := by
    unfold isC
    rw [hgdef]
    simp only
    rw [iInf_comm]
    exact iInf_congr fun τ => iInf_comm
  rw [hisC]
  unfold ExtMetric.internalSetDist
  apply le_antisymm
  · refine le_iInf fun τ => le_iInf fun τ' => ?_
    by_cases hm : Qm τ ∈ U
    · by_cases hp : Qp τ' ∈ U
      · have hx : (⟨Qm τ, hm⟩ : U) ∈ Subtype.val ⁻¹' (IccExtend zero_le_one Qm '' Icc 0 1) :=
          ⟨τ.1, τ.2, IccExtend_val _ _ _⟩
        have hy : (⟨Qp τ', hp⟩ : U) ∈ Subtype.val ⁻¹' (IccExtend zero_le_one Qp '' Icc 0 1) :=
          ⟨τ'.1, τ'.2, IccExtend_val _ _ _⟩
        exact iInf₂_le_of_le _ hx (iInf₂_le_of_le _ hy (le_of_eq (hg _ _)))
      · rw [hgtop _ _ (Or.inr hp)]
        exact le_top
    · rw [hgtop _ _ (Or.inl hm)]
      exact le_top
  · refine le_iInf fun x => le_iInf fun hx => le_iInf fun y => le_iInf fun hy => ?_
    obtain ⟨t, ht, htx⟩ := hx
    obtain ⟨t', ht', hty⟩ := hy
    rw [hg]
    refine iInf_le_of_le ⟨t, ht⟩ (iInf_le_of_le ⟨t', ht'⟩ (le_of_eq ?_))
    rw [← IccExtend_of_mem zero_le_one Qm ht, ← IccExtend_of_mem zero_le_one Qp ht', htx, hty]

theorem termM_eq (D E : MetricValue p) (z : Space p.d) (R : ℕ → ℝ) (ε s : ℝ) (k : ℕ)
    {K : ℕ → Set (Space p.d)} (hK : IsExh (b2Shell z R k) K) {B : Set (Space p.d)}
    (hB : IsCompact B) (hUB : b2Shell z R k ⊆ B) (Qm Qp : E24Curve p.d) :
    termM D.toExtMetric E.toExtMetric z R ε s k Qm Qp = termC (epi D, epi E, s) K ε Qm Qp := by
  unfold termM termC
  rw [internalSetDist_eq_isC E hK hB hUB, lenC_epi, lenC_epi]

/-- The shell excess at the code level, for exhaustions `K k` of the shells. -/
def excC (K : ℕ → ℕ → Set (Space d)) (z : Space d) (R : ℕ → ℝ) (ε : ℝ) (k : ℕ)
    (w : EF d × EF d × ℝ) : ℝ≥0∞ :=
  ⨆ (Qm : E24Curve d) (Qp : E24Curve d) (_ : ArmC w.1 z R k Qm) (_ : ArmC w.1 z R k Qp),
    termC w (K k) ε Qm Qp

theorem shellExcess_eq_excC (D E : MetricValue p) (z : Space p.d) (R : ℕ → ℝ) (ε s : ℝ)
    {K : ℕ → ℕ → Set (Space p.d)} (hK : ∀ k, IsExh (b2Shell z R k) (K k))
    {B : ℕ → Set (Space p.d)} (hB : ∀ k, IsCompact (B k)) (hUB : ∀ k, b2Shell z R k ⊆ B k)
    (k : ℕ) :
    s21BShellExcess D.toExtMetric E.toExtMetric z R ε s k = excC K z R ε k (epi D, epi E, s) := by
  rw [shellExcess_eq_codes]
  unfold excC
  refine iSup_congr fun Qm => iSup_congr fun Qp => ?_
  rw [iSup_congr_Prop (armM_iff D z R k Qm) fun _ => rfl]
  refine iSup_congr fun _ => ?_
  rw [iSup_congr_Prop (armM_iff D z R k Qp) fun _ => rfl]
  refine iSup_congr fun _ => ?_
  exact termM_eq D E z R ε s k (hK k) (hB k) (hUB k) Qm Qp

/-! ### The code-level shell clause is universally measurable -/

theorem measurable_lenC {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] {cf : Z → EF d} {Qf : Z → E24Curve d} (hc : Continuous cf)
    (hQ : Continuous Qf) : Measurable (fun z => lenC (cf z) (Qf z)) := by
  have hev : LowerSemicontinuous (fun q : Z × (Space d × Space d) => cf q.1 (q.2.1, q.2.2)) :=
    Appendix.EpigraphFun.lowerSemicontinuous_eval.comp
      ((hc.comp continuous_fst).prodMk continuous_snd)
  have hDm : Appendix.DistanceEvaluationMeasurable (fun z : Z => fun u v => cf z (u, v)) :=
    hev.measurable
  exact Appendix.measurable_curveCode_length zero_le_one (fun z u v => cf z (u, v)) Qf
    (fun z => Appendix.EpigraphFun.lowerSemicontinuous_eval.comp
      (continuous_const.prodMk continuous_id)) hDm
    (fun t => ((continuous_eval_const t).comp hQ).measurable)

theorem isClosed_ucStep {Z : Type*} [TopologicalSpace Z] {cf : Z → EF d} {Qf : Z → E24Curve d}
    (hc : Continuous cf) (hQ : Continuous Qf) (δ r : ℝ≥0∞) :
    IsClosed {z | ∀ τ τ' : Icc (0 : ℝ) 1, edist τ τ' < δ → cf z (Qf z τ, Qf z τ') ≤ r} := by
  rw [ofPred_forall]
  refine isClosed_iInter fun τ => ?_
  rw [ofPred_forall]
  refine isClosed_iInter fun τ' => ?_
  by_cases h : edist τ τ' < δ
  · simp only [h, forall_const]
    exact e24_isClosed_lsc_le (Appendix.EpigraphFun.lowerSemicontinuous_eval.comp
      (hc.prodMk (((continuous_eval_const τ).comp hQ).prodMk
        ((continuous_eval_const τ').comp hQ)))) continuous_const
  · simp only [h, false_implies, ofPred_true]
    exact isClosed_univ

theorem measurableSet_ucC {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] {cf : Z → EF d} {Qf : Z → E24Curve d} (hc : Continuous cf)
    (hQ : Continuous Qf) : MeasurableSet {z | UcC (cf z) (Qf z)} := by
  have heq : {z | UcC (cf z) (Qf z)} = ⋂ n : ℕ, ⋃ m : ℕ, {z | ∀ τ τ' : Icc (0 : ℝ) 1,
      edist τ τ' < ((m : ℝ≥0∞) + 1)⁻¹ → cf z (Qf z τ, Qf z τ') ≤ ((n : ℝ≥0∞) + 1)⁻¹} := by
    ext z
    simp only [UcC, mem_ofPred_eq, mem_iInter, mem_iUnion]
  rw [heq]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m =>
    (isClosed_ucStep hc hQ _ _).measurableSet

/-- The pairs (codes, arm codes) of the shell excess: a Polish space. -/
abbrev ShV (d : ℕ) := (EF d × EF d × ℝ) × (E24Curve d × E24Curve d)

instance instPolishShV : PolishSpace (ShV d) := @PolishSpace.mk _ _ inferInstance inferInstance

theorem measurableSet_armC (z : Space d) (R : ℕ → ℝ) (k : ℕ) {Qf : ShV d → E24Curve d}
    (hQ : Continuous Qf) : MeasurableSet {v : ShV d | ArmC v.1.1 z R k (Qf v)} := by
  have hrad : Continuous (fun x : Space d => linfDist z x) :=
    Interfaces.i11_cubicalRadius_continuous.comp (continuous_id.sub continuous_const)
  have hc : Continuous (fun v : ShV d => v.1.1) := by fun_prop
  have hsh : IsClosed {v : ShV d | ∀ τ : Icc (0 : ℝ) 1,
      R k ≤ linfDist z (Qf v τ) ∧ linfDist z (Qf v τ) ≤ R (k + 1)} := by
    rw [ofPred_forall]
    refine isClosed_iInter fun τ => ?_
    have h1 : Continuous (fun v : ShV d => linfDist z (Qf v τ)) :=
      hrad.comp ((continuous_eval_const τ).comp hQ)
    exact (isClosed_le continuous_const h1).inter (isClosed_le h1 continuous_const)
  have h0 : Continuous (fun v : ShV d => linfDist z (Qf v (e24p01 0))) :=
    hrad.comp ((continuous_eval_const _).comp hQ)
  have h1 : Continuous (fun v : ShV d => linfDist z (Qf v (e24p01 1))) :=
    hrad.comp ((continuous_eval_const _).comp hQ)
  have hend : IsClosed {v : ShV d |
      (linfDist z (Qf v (e24p01 0)) = R (k + 1) ∧ linfDist z (Qf v (e24p01 1)) = R k) ∨
      (linfDist z (Qf v (e24p01 0)) = R k ∧ linfDist z (Qf v (e24p01 1)) = R (k + 1))} :=
    ((isClosed_eq h0 continuous_const).inter (isClosed_eq h1 continuous_const)).union
      ((isClosed_eq h0 continuous_const).inter (isClosed_eq h1 continuous_const))
  have huc := measurableSet_ucC hc hQ
  have hlen : MeasurableSet {v : ShV d | lenC v.1.1 (Qf v) < ⊤} :=
    measurableSet_lt (measurable_lenC hc hQ) measurable_const
  have heq : {v : ShV d | ArmC v.1.1 z R k (Qf v)} =
      {v : ShV d | ∀ τ : Icc (0 : ℝ) 1,
        R k ≤ linfDist z (Qf v τ) ∧ linfDist z (Qf v τ) ≤ R (k + 1)} ∩
      ({v : ShV d |
        (linfDist z (Qf v (e24p01 0)) = R (k + 1) ∧ linfDist z (Qf v (e24p01 1)) = R k) ∨
        (linfDist z (Qf v (e24p01 0)) = R k ∧ linfDist z (Qf v (e24p01 1)) = R (k + 1))} ∩
      ({v : ShV d | UcC v.1.1 (Qf v)} ∩ {v : ShV d | lenC v.1.1 (Qf v) < ⊤})) := by
    ext v
    simp only [ArmC, mem_ofPred_eq, mem_inter_iff]
  rw [heq]
  exact hsh.measurableSet.inter (hend.measurableSet.inter (huc.inter hlen))

theorem measurable_termC {K : ℕ → Set (Space d)} (hK : ∀ n, IsCompact (K n)) (ε : ℝ) :
    Measurable (fun v : ShV d => termC v.1 K ε v.2.1 v.2.2) := by
  have hisC : Measurable (fun v : ShV d => isC v.1.2.1 K v.2.1 v.2.2) := by
    unfold isC
    refine Measurable.iInf fun n => ?_
    have hc : Continuous (fun q : ShV d × (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) =>
        (q.1.1.2.1, (q.1.2.1 q.2.1, q.1.2.2 q.2.2))) := by
      refine (by fun_prop : Continuous fun q : ShV d × (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) =>
        q.1.1.2.1).prodMk (Continuous.prodMk ?_ ?_)
      · exact Continuous.eval (by fun_prop) (by fun_prop)
      · exact Continuous.eval (by fun_prop) (by fun_prop)
    have h0 := (lsc_csiC (d := d) (hK n)).comp hc
    have h2 := Appendix.lowerSemicontinuous_iInf_compact_parameter h0
    convert h2.measurable using 1
    funext v
    simp only [Function.comp_apply]
    rw [iInf_prod]
  have hc : Continuous (fun v : ShV d => v.1.1) := by fun_prop
  have hl1 := measurable_lenC hc (show Continuous (fun v : ShV d => v.2.1) by fun_prop)
  have hl2 := measurable_lenC hc (show Continuous (fun v : ShV d => v.2.2) by fun_prop)
  have hs : Measurable (fun v : ShV d => ENNReal.ofReal v.1.2.2) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  unfold termC
  exact (hisC.sub ((hl1.add hl2).const_mul _)).div hs

/-- **Each superlevel set of the code-level shell excess is analytic** (projection of a Borel set
of codes × arm codes). -/
theorem analytic_excC {K : ℕ → ℕ → Set (Space d)} (hK : ∀ k n, IsCompact (K k n)) (z : Space d)
    (R : ℕ → ℝ) (ε : ℝ) (k : ℕ) (r : ℝ≥0∞) :
    AnalyticSet {w : EF d × EF d × ℝ | r < excC K z R ε k w} := by
  let A : Set (ShV d) := {v | ArmC v.1.1 z R k v.2.1 ∧ ArmC v.1.1 z R k v.2.2 ∧
    r < termC v.1 (K k) ε v.2.1 v.2.2}
  have hA : MeasurableSet A :=
    (measurableSet_armC z R k (by fun_prop)).inter ((measurableSet_armC z R k (by fun_prop)).inter
      (measurableSet_lt measurable_const (measurable_termC (hK k) ε)))
  have heq : {w : EF d × EF d × ℝ | r < excC K z R ε k w} = Prod.fst '' A := by
    ext w
    simp only [excC, mem_ofPred_eq, lt_iSup_iff, mem_image, A, Prod.exists]
    constructor
    · rintro ⟨Qm, Qp, hm, hp, h⟩
      exact ⟨w.1, w.2.1, w.2.2, Qm, Qp, ⟨hm, hp, h⟩, rfl⟩
    · rintro ⟨a, b, c, Qm, Qp, ⟨hm, hp, h⟩, rfl⟩
      exact ⟨Qm, Qp, hm, hp, h⟩
  rw [heq]
  exact hA.analyticSet.image_of_continuous continuous_fst

/-- A type synonym carrying the σ-algebra of universally measurable sets. -/
def UMT (S : Type*) : Type _ := S

instance instMeasurableSpaceUMT (S : Type*) [MeasurableSpace S] : MeasurableSpace (UMT S) where
  MeasurableSet' A := UM (S := S) A
  measurableSet_empty := UM.of_measurableSet (S := S) MeasurableSet.empty
  measurableSet_compl _ h := UM.compl (S := S) h
  measurableSet_iUnion _ h := UM.iUnion (S := S) h

/-- **The code-level shell contract is universally measurable** (Lemma A.8's complement clause:
each excess has analytic superlevel sets; the series is a measurable function of them). -/
theorem um_contractC {K : ℕ → ℕ → Set (Space d)} (hK : ∀ k n, IsCompact (K k n)) (z : Space d)
    (R : ℕ → ℝ) (ε qR Hr : ℝ) :
    UM {w : EF d × EF d × ℝ |
      ∑' k, ENNReal.ofReal (qR ^ k) * (excC K z R ε k w + 1) ≤ ENNReal.ofReal Hr} := by
  have hm : ∀ k, Measurable (fun w : UMT (EF d × EF d × ℝ) => excC K z R ε k w) := by
    intro k
    refine measurable_of_Ioi fun r => ?_
    exact UM.of_analyticSet (analytic_excC hK z R ε k r)
  have hsum : Measurable (fun w : UMT (EF d × EF d × ℝ) =>
      ∑' k, ENNReal.ofReal (qR ^ k) * (excC K z R ε k w + 1)) :=
    Measurable.tsum fun k => ((hm k).add_const 1).const_mul _
  exact measurableSet_le hsum measurable_const

/-- The exhaustion of the `k`-th open shell. -/
def shK (z : Space d) (R : ℕ → ℝ) (k : ℕ) : ℕ → Set (Space d) :=
  bandK (fun x => linfDist z x) (R k) (R (k + 1))

theorem shell_exh (z : Space d) (R : ℕ → ℝ) (k : ℕ) :
    IsExh (b2Shell z R k) (shK z R k) ∧ IsCompact {x : Space d | linfDist z x ≤ R (k + 1)} ∧
      b2Shell z R k ⊆ {x : Space d | linfDist z x ≤ R (k + 1)} := by
  have hc : Continuous (fun x : Space d => linfDist z x) :=
    Interfaces.i11_cubicalRadius_continuous.comp (continuous_id.sub continuous_const)
  have hcpt : IsCompact {x : Space d | linfDist z x ≤ R (k + 1)} := isCompact_cubeLe z (R (k + 1))
  exact ⟨isExh_band hc hcpt, hcpt, fun x hx => le_of_lt hx.2⟩

theorem contract_iff (D E : MetricValue p) (z : Space p.d) (R : ℕ → ℝ) (ε s qR Hr : ℝ) :
    S21BShellContract D.toExtMetric E.toExtMetric z R ε s qR Hr ↔
      ∑' k, ENNReal.ofReal (qR ^ k) * (excC (shK z R) z R ε k (epi D, epi E, s) + 1) ≤
        ENNReal.ofReal Hr := by
  unfold S21BShellContract
  rw [show (fun k => ENNReal.ofReal (qR ^ k) *
      (s21BShellExcess D.toExtMetric E.toExtMetric z R ε s k + 1)) =
      fun k => ENNReal.ofReal (qR ^ k) * (excC (shK z R) z R ε k (epi D, epi E, s) + 1) from
    funext fun k => by
      rw [shellExcess_eq_excC D E z R ε s (fun k => (shell_exh z R k).1)
        (fun k => (shell_exh z R k).2.1) (fun k => (shell_exh z R k).2.2) k]]

/-- **R3c's shell clause is null-measurable** for data tied to the rules, when the label units
are Borel. -/
theorem t21r5r4_shellEv_nullMeasurable (Ecan Dcomp : Rule p) (hEs : Strong p Ecan)
    (hDs : Strong p Dcomp) {V₁ V₂ U₁ U₂ : Set (Space p.d)} (e : (Fin p.d → ℚ) × (Fin p.d → ℚ))
    (η : ℝ) (X : T21R5cFieldData p.d) (hX : T21R5SbTied p Ecan Dcomp V₁ V₂ U₁ U₂ e η X)
    (εA qR Hr : ℝ) (Rsh : Space p.d → ℕ → ℝ) (Z : Finset (Space p.d))
    (hsf : ∀ j ∈ Z, Measurable (X.sf j)) (μ : Measure (DistRd p.d)) [IsFiniteMeasure μ] :
    NullMeasurableSet (t21r5r4ShellEv X εA qR Hr Rsh Z) μ := by
  obtain ⟨-, hEm, -, -, -, -, hDz⟩ := hX
  have heq : t21r5r4ShellEv X εA qR Hr Rsh Z = ⋂ j ∈ (Z : Set (Space p.d)),
      {G | S21BShellContract (X.Dz Z G) (X.Em G) j (Rsh j) εA (X.sf j G) qR Hr} := by
    ext G
    simp only [t21r5r4ShellEv, mem_ofPred_eq, mem_iInter, Finset.mem_coe]
  rw [heq]
  refine NullMeasurableSet.biInter Z.countable_toSet fun j hj => ?_
  have hσ : Measurable (fun G : DistRd p.d =>
      (epi (Dcomp (addFun G (-X.Fz Z))), epi (Ecan G), X.sf j G)) :=
    (hDs.2.1.borel.comp (measurable_addFun_left (-X.Fz Z))).prodMk
      (hEs.2.1.borel.prodMk (hsf j hj))
  have hpre : {G | S21BShellContract (X.Dz Z G) (X.Em G) j (Rsh j) εA (X.sf j G) qR Hr} =
      (fun G : DistRd p.d => (epi (Dcomp (addFun G (-X.Fz Z))), epi (Ecan G), X.sf j G)) ⁻¹'
        {w : EF p.d × EF p.d × ℝ | ∑' k, ENNReal.ofReal (qR ^ k) *
          (excC (shK j (Rsh j)) j (Rsh j) εA k w + 1) ≤ ENNReal.ofReal Hr} := by
    ext G
    simp only [mem_ofPred_eq, mem_preimage, hDz Z G, hEm G]
    exact contract_iff _ _ j (Rsh j) εA (X.sf j G) qR Hr
  rw [hpre]
  exact UM.preimage (um_contractC (fun k n => (shell_exh j (Rsh j) k).1.1 n) j (Rsh j) εA qR Hr)
    μ hσ

/-! ### The path clause: original paths as curve codes -/

/-- The code conditions of an original path of duration `T`: `T ≥ 0`, a `T`-Lipschitz code of
total length `T`. -/
def OPC (D : ExtMetric (Space d)) (T : ℝ) (Q : E24Curve d) : Prop :=
  0 ≤ T ∧ (∀ τ τ' : Icc (0 : ℝ) 1, D (Q τ, Q τ') ≤ ENNReal.ofReal (T * dist τ τ')) ∧
    D.len (IccExtend zero_le_one Q) 0 1 = ENNReal.ofReal T

/-- The curve code of an original path (time rescaled to `[0,1]`). -/
def pathCode {D : ExtMetric (Space d)} (O : OriginalPath D) : E24Curve d :=
  ⟨fun τ => O.curve (O.duration * τ), O.continuous.comp_continuous (by fun_prop)
    (fun τ => ⟨mul_nonneg O.duration_nonneg τ.2.1,
      by nlinarith [τ.2.2, O.duration_nonneg]⟩)⟩

theorem pathCode_eqOn {D : ExtMetric (Space d)} (O : OriginalPath D) :
    EqOn (fun τ => O.curve (O.duration * τ)) (IccExtend zero_le_one (pathCode O)) (Icc 0 1) := by
  intro τ hτ
  rw [IccExtend_of_mem zero_le_one _ hτ]
  rfl

theorem opc_pathCode {D : ExtMetric (Space d)} (O : OriginalPath D) :
    OPC D O.duration (pathCode O) := by
  have hT := O.duration_nonneg
  have key : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ O.duration →
      D (O.curve s, O.curve t) ≤ ENNReal.ofReal (t - s) := by
    intro s t hs hst ht
    rw [← O.arclength s t hs hst ht]
    exact edist_le_curveLength (D.pt ∘ O.curve) hst
  refine ⟨hT, fun τ τ' => ?_, ?_⟩
  · show D (O.curve (O.duration * τ), O.curve (O.duration * τ')) ≤ _
    have h1 := τ.2
    have h2 := τ'.2
    rcases le_total (τ : ℝ) τ' with h | h
    · refine (key _ _ (mul_nonneg hT h1.1) (mul_le_mul_of_nonneg_left h hT)
        (by nlinarith [h2.2])).trans (le_of_eq ?_)
      congr 1
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith)]
      ring
    · rw [D.comm]
      refine (key _ _ (mul_nonneg hT h2.1) (mul_le_mul_of_nonneg_left h hT)
        (by nlinarith [h1.2])).trans (le_of_eq ?_)
      congr 1
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith)]
      ring
  · unfold ExtMetric.len
    have he : curveLength (D.pt ∘ IccExtend zero_le_one (pathCode O)) 0 1 =
        curveLength ((D.pt ∘ O.curve) ∘ fun t => O.duration * t) 0 1 :=
      curveLength_congr fun t ht => by
        simp only [Function.comp_apply]
        rw [IccExtend_of_mem zero_le_one _ ht]
        rfl
    rw [he, curveLength_comp_of_continuousOn_monotoneOn _ zero_le_one (by fun_prop)
      (fun x _ y _ hxy => by nlinarith)]
    simp only [mul_zero, mul_one]
    have := O.arclength 0 O.duration le_rfl hT le_rfl
    rw [sub_zero] at this
    exact this

/-- **Every code satisfying `OPC` is an original path** (Lipschitz reparametrization, A.9). -/
theorem exists_originalPath_of_code {D : ExtMetric (Space d)} {T : ℝ} {Q : E24Curve d}
    (h : OPC D T Q) :
    ∃ O : OriginalPath D, O.duration = T ∧
      EqOn (fun τ => O.curve (T * τ)) (IccExtend zero_le_one Q) (Icc 0 1) := by
  obtain ⟨hT, hlip, hlen⟩ := h
  set c : ℝ → Space d := fun t => IccExtend zero_le_one Q (t / T) with hcdef
  have hcont : Continuous c := Q.continuous.Icc_extend'.comp (continuous_id.div_const T)
  have hL : LipschitzWith 1 (D.pt ∘ c) := by
    refine LipschitzWith.of_edist_le fun s t => ?_
    show D (IccExtend zero_le_one Q (s / T), IccExtend zero_le_one Q (t / T)) ≤ edist s t
    refine (hlip _ _).trans ?_
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have hp : dist (projIcc 0 1 zero_le_one (s / T)) (projIcc 0 1 zero_le_one (t / T)) ≤
        |s / T - t / T| := by
      rw [Subtype.dist_eq, Real.dist_eq]
      exact abs_projIcc_sub_projIcc zero_le_one
    rcases hT.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
      exact dist_nonneg
    · calc T * dist (projIcc 0 1 zero_le_one (s / T)) (projIcc 0 1 zero_le_one (t / T))
          ≤ T * |s / T - t / T| := mul_le_mul_of_nonneg_left hp hT
        _ = dist s t := by
          rw [Real.dist_eq, ← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos]
          congr 1
          field_simp
  have htot : curveLength (D.pt ∘ c) 0 T = ENNReal.ofReal T := by
    rcases hT.eq_or_lt with h0 | hpos
    · rw [← h0, curveLength_self, ENNReal.ofReal_zero]
    · have hmono : MonotoneOn (fun t : ℝ => t / T) (Icc 0 T) :=
        fun x _ y _ hxy => div_le_div_of_nonneg_right hxy hpos.le
      have := curveLength_comp_of_continuousOn_monotoneOn (D.pt ∘ IccExtend zero_le_one Q)
        (φ := fun t : ℝ => t / T) hT (continuous_id.div_const T).continuousOn hmono
      have hcc : (D.pt ∘ IccExtend zero_le_one Q) ∘ (fun t : ℝ => t / T) = D.pt ∘ c := rfl
      rw [hcc] at this
      rw [this, zero_div, div_self hpos.ne']
      exact hlen
  have hunit := e24_unitSpeed_of_lip (hL.lipschitzOnWith (s := Icc 0 T)) htot
  refine ⟨⟨T, hT, c, ⟨hT, hL.continuous.continuousOn⟩, hcont.continuousOn,
    fun u v hu huv hv => e24_unitSpeed_len D hunit hu huv hv⟩, rfl, fun τ hτ => ?_⟩
  show IccExtend zero_le_one Q (T * τ / T) = IccExtend zero_le_one Q τ
  rcases hT.eq_or_lt with h0 | hpos
  · subst h0
    rw [zero_mul, zero_div, IccExtend_of_mem zero_le_one Q hτ]
    have hz := hlip (projIcc 0 1 zero_le_one 0) ⟨τ, hτ⟩
    rw [zero_mul, ENNReal.ofReal_zero, nonpos_iff_eq_zero, D.eq_zero_iff] at hz
    exact hz
  · rw [mul_div_cancel_left₀ _ hpos.ne']

open Classical in
/-- The path predicate on the `[0,1]`-parametrized curve `P` of duration `T`. -/
def psiP (X : T21R5cFieldData d) (c₁ b₀ q κ : ℝ) (Z : Finset (Space d)) (G : DistRd d) (T : ℝ)
    (P : ℝ → Space d) : Prop :=
  (∀ τ ∈ Icc (0 : ℝ) 1, P τ ∈ X.K) → P 0 ∈ X.K₁f G → P 1 ∈ X.K₂f G →
    (∀ i ∈ Z, ∃ τ ∈ Icc (0 : ℝ) 1, 0 < X.f i (P τ)) ∧
    κ * Z.card ≤ (Z.filter fun i => S20.ActiveWithOwnCharge (X.Em G) (S20.discount X.ξ (X.f i))
      (X.R i) c₁ (b₀ * q * X.Sf G) P (s21BChrono T)).card

theorem active_congr {E : ExtMetric (Space d)} {w : Space d → ℝ} {W : Set (Space d)} {c b : ℝ}
    {P P' : ℝ → Space d} {μ : Measure ℝ} (h : EqOn P P' (Icc 0 1)) :
    S20.ActiveWithOwnCharge E w W c b P μ ↔ S20.ActiveWithOwnCharge E w W c b P' μ := by
  have key : ∀ {P P' : ℝ → Space d}, EqOn P P' (Icc 0 1) →
      S20.ActiveWithOwnCharge E w W c b P μ → S20.ActiveWithOwnCharge E w W c b P' μ := by
    intro P P' h ⟨a, t, ha, hat, ht, hPa, hPt, hb, hd, u, v, hau, huv, hvt, hmap, hb'⟩
    have hamem : a ∈ Icc (0 : ℝ) 1 := ⟨ha, hat.le.trans ht⟩
    have htmem : t ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hat.le, ht⟩
    refine ⟨a, t, ha, hat, ht, h hamem ▸ hPa, h htmem ▸ hPt, hb, ?_, u, v, hau, huv, hvt, ?_,
      hb'⟩
    · rw [← h hamem, ← h htmem]
      exact hd
    · intro s hs
      have hsmem : s ∈ Icc (0 : ℝ) 1 := ⟨ha.trans (hau.trans hs.1), hs.2.trans (hvt.trans ht)⟩
      rw [← h hsmem]
      exact hmap hs
  exact ⟨key h, key h.symm⟩

open Classical in
theorem psiP_congr (X : T21R5cFieldData d) (c₁ b₀ q κ : ℝ) (Z : Finset (Space d))
    (G : DistRd d) (T : ℝ) {P P' : ℝ → Space d} (h : EqOn P P' (Icc 0 1)) :
    psiP X c₁ b₀ q κ Z G T P ↔ psiP X c₁ b₀ q κ Z G T P' := by
  have h0 : P 0 = P' 0 := h (left_mem_Icc.2 zero_le_one)
  have h1 : P 1 = P' 1 := h (right_mem_Icc.2 zero_le_one)
  have hfil : (Z.filter fun i => S20.ActiveWithOwnCharge (X.Em G) (S20.discount X.ξ (X.f i))
      (X.R i) c₁ (b₀ * q * X.Sf G) P (s21BChrono T)) =
      (Z.filter fun i => S20.ActiveWithOwnCharge (X.Em G) (S20.discount X.ξ (X.f i))
      (X.R i) c₁ (b₀ * q * X.Sf G) P' (s21BChrono T)) :=
    Finset.filter_congr fun i _ => active_congr h
  unfold psiP
  rw [h0, h1, hfil]
  have hK : (∀ τ ∈ Icc (0 : ℝ) 1, P τ ∈ X.K) ↔ (∀ τ ∈ Icc (0 : ℝ) 1, P' τ ∈ X.K) :=
    ⟨fun hh τ hτ => h hτ ▸ hh τ hτ, fun hh τ hτ => (h hτ).symm ▸ hh τ hτ⟩
  have hv : (∀ i ∈ Z, ∃ τ ∈ Icc (0 : ℝ) 1, 0 < X.f i (P τ)) ↔
      (∀ i ∈ Z, ∃ τ ∈ Icc (0 : ℝ) 1, 0 < X.f i (P' τ)) :=
    ⟨fun hh i hi => let ⟨τ, hτ, hp⟩ := hh i hi; ⟨τ, hτ, h hτ ▸ hp⟩,
      fun hh i hi => let ⟨τ, hτ, hp⟩ := hh i hi; ⟨τ, hτ, (h hτ).symm ▸ hp⟩⟩
  rw [hK, hv]

theorem psiP_of_inner (X : T21R5cFieldData d) (c₁ b₀ q κ : ℝ) (Z : Finset (Space d))
    (G : DistRd d) (O : OriginalPath (X.Dz Z G)) :
    ((∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ X.K) → O.curve 0 ∈ X.K₁f G →
      O.curve O.duration ∈ X.K₂f G →
      (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) O.duration, 0 < X.f i (O.curve t)) ∧
      κ * Z.card ≤ (s21BActiveSet (X.Em G) X.ξ c₁ (b₀ * q * X.Sf G) X.f X.R Z O.curve
        O.duration).card) ↔
    psiP X c₁ b₀ q κ Z G O.duration (fun τ => O.curve (O.duration * τ)) := by
  have hT := O.duration_nonneg
  have himg : ∀ t ∈ Icc (0 : ℝ) O.duration, ∃ τ ∈ Icc (0 : ℝ) 1, O.duration * τ = t := by
    intro t ht
    rcases hT.eq_or_lt with h0 | hpos
    · refine ⟨0, left_mem_Icc.2 zero_le_one, ?_⟩
      have : t = 0 := le_antisymm (h0 ▸ ht.2) ht.1
      rw [this, mul_zero]
    · refine ⟨t / O.duration, ⟨div_nonneg ht.1 hT, (div_le_one hpos).2 ht.2⟩, ?_⟩
      field_simp
  have hmem : ∀ τ ∈ Icc (0 : ℝ) 1, O.duration * τ ∈ Icc (0 : ℝ) O.duration :=
    fun τ hτ => ⟨mul_nonneg hT hτ.1, by nlinarith [hτ.2]⟩
  have hK : (∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ X.K) ↔
      (∀ τ ∈ Icc (0 : ℝ) 1, O.curve (O.duration * τ) ∈ X.K) := by
    constructor
    · intro h τ hτ
      exact h _ (hmem τ hτ)
    · intro h t ht
      obtain ⟨τ, hτ, rfl⟩ := himg t ht
      exact h τ hτ
  have hv : (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) O.duration, 0 < X.f i (O.curve t)) ↔
      (∀ i ∈ Z, ∃ τ ∈ Icc (0 : ℝ) 1, 0 < X.f i (O.curve (O.duration * τ))) := by
    constructor
    · intro h i hi
      obtain ⟨t, ht, hp⟩ := h i hi
      obtain ⟨τ, hτ, rfl⟩ := himg t ht
      exact ⟨τ, hτ, hp⟩
    · intro h i hi
      obtain ⟨τ, hτ, hp⟩ := h i hi
      exact ⟨_, hmem τ hτ, hp⟩
  unfold psiP
  beta_reduce
  rw [mul_zero, mul_one, ← hK, ← hv]
  rfl

/-- **The path clause through path codes.** -/
theorem pathEv_eq_codes (X : T21R5cFieldData d) (c₁ b₀ q κ : ℝ) (Z : Finset (Space d)) :
    t21r5r4PathEv X c₁ b₀ q κ Z = {G | ∀ (T : ℝ) (Q : E24Curve d), OPC (X.Dz Z G) T Q →
      T = (s21SetDist (X.Dz Z G) X.K (X.K₁f G) (X.K₂f G)).toReal →
      psiP X c₁ b₀ q κ Z G T (IccExtend zero_le_one Q)} := by
  ext G
  simp only [t21r5r4PathEv, mem_ofPred_eq]
  constructor
  · intro h T Q hQ hdur
    obtain ⟨O, hOT, heq⟩ := exists_originalPath_of_code hQ
    have h1 := (psiP_of_inner X c₁ b₀ q κ Z G O).1 (h O (hOT.trans hdur))
    rw [hOT] at h1
    exact (psiP_congr X c₁ b₀ q κ Z G T heq).1 h1
  · intro h O hdur
    refine (psiP_of_inner X c₁ b₀ q κ Z G O).2 ?_
    exact (psiP_congr X c₁ b₀ q κ Z G O.duration (pathCode_eqOn O)).2
      (h O.duration (pathCode O) (opc_pathCode O) hdur)

/-! ### The active alternative at the code level is Borel (projection along a compact cube) -/

/-- The code-level active alternative of one label with region `W` exhausted by `K`. -/
def ActC (W : Set (Space d)) (K : ℕ → Set (Space d)) (c b : ℝ) (cw : EF d) (T : ℝ)
    (Q : E24Curve d) : Prop :=
  ∃ a t : ℝ, 0 ≤ a ∧ a < t ∧ t ≤ 1 ∧ IccExtend zero_le_one Q a ∈ W ∧
    IccExtend zero_le_one Q t ∈ W ∧ ENNReal.ofReal b < ENNReal.ofReal (T * (t - a)) ∧
    (⨅ n, csiC cw (K n) (IccExtend zero_le_one Q a) (IccExtend zero_le_one Q t)) <
      ENNReal.ofReal c * ENNReal.ofReal (T * (t - a)) ∧
    ∃ u v : ℝ, a ≤ u ∧ u ≤ v ∧ v ≤ t ∧ MapsTo (IccExtend zero_le_one Q) (Icc u v) W ∧
      ENNReal.ofReal b < ENNReal.ofReal (T * (v - u))

theorem active_iff_actC {E : ExtMetric (Space d)} {w : Space d → ℝ} {W : Set (Space d)}
    {K : ℕ → Set (Space d)} {c b : ℝ} {cw : EF d} {T : ℝ} (hT : 0 ≤ T) {Q : E24Curve d}
    (hid : ∀ x ∈ W, ∀ y ∈ W, E.weightedDistOn w W (x, y) = ⨅ n, csiC cw (K n) x y) :
    S20.ActiveWithOwnCharge E w W c b (IccExtend zero_le_one Q) (s21BChrono T) ↔
      ActC W K c b cw T Q := by
  constructor
  · rintro ⟨a, t, ha, hat, ht, hPa, hPt, hb, hd, u, v, hau, huv, hvt, hmap, hb'⟩
    rw [s21BChrono_Icc hT ha hat.le ht] at hb hd
    rw [s21BChrono_Icc hT (ha.trans hau) huv (hvt.trans ht)] at hb'
    rw [hid _ hPa _ hPt] at hd
    exact ⟨a, t, ha, hat, ht, hPa, hPt, hb, hd, u, v, hau, huv, hvt, hmap, hb'⟩
  · rintro ⟨a, t, ha, hat, ht, hPa, hPt, hb, hd, u, v, hau, huv, hvt, hmap, hb'⟩
    refine ⟨a, t, ha, hat, ht, hPa, hPt, ?_, ?_, u, v, hau, huv, hvt, hmap, ?_⟩
    · rw [s21BChrono_Icc hT ha hat.le ht]; exact hb
    · rw [s21BChrono_Icc hT ha hat.le ht, hid _ hPa _ hPt]; exact hd
    · rw [s21BChrono_Icc hT (ha.trans hau) huv (hvt.trans ht)]; exact hb'

theorem exists_add_inv_le {x y : ℝ≥0∞} (h : x < y) : ∃ N : ℕ, x + ((N : ℝ≥0∞) + 1)⁻¹ ≤ y := by
  have hx : x ≠ ⊤ := ne_top_of_lt h
  have hpos : 0 < y - x := tsub_pos_of_lt h
  obtain ⟨N, hN⟩ := ENNReal.exists_inv_nat_lt hpos.ne'
  refine ⟨N, ?_⟩
  have h1 : ((N : ℝ≥0∞) + 1)⁻¹ ≤ y - x := (two_inv_le).trans hN.le
  calc x + ((N : ℝ≥0∞) + 1)⁻¹ ≤ x + (y - x) := add_le_add le_rfl h1
    _ = y := add_tsub_cancel_of_le h.le

theorem inv_succ_anti {N M : ℕ} (h : N ≤ M) : ((M : ℝ≥0∞) + 1)⁻¹ ≤ ((N : ℝ≥0∞) + 1)⁻¹ :=
  ENNReal.inv_le_inv.2 (add_le_add (Nat.cast_le.2 h) le_rfl)

theorem lt_of_add_inv_le {x y : ℝ≥0∞} {N : ℕ} (hx : x ≠ ⊤) (h : x + ((N : ℝ≥0∞) + 1)⁻¹ ≤ y) :
    x < y :=
  lt_of_lt_of_le (ENNReal.lt_add_right hx (succ_inv_pos N).ne') h

/-- The compact parameter cube of `(a, t, u, v)`. -/
abbrev Cube4 := Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1

theorem measurableSet_actC {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {W : Set (Space d)} {K : ℕ → Set (Space d)} (hK : IsExh W K)
    (c : ℝ) {bf : Y → ℝ} {cwf : Y → EF d} {Tf : Y → ℝ} {Qf : Y → E24Curve d}
    (hbf : Continuous bf) (hcw : Continuous cwf) (hTf : Continuous Tf) (hQf : Continuous Qf) :
    MeasurableSet {y | ActC W K c (bf y) (cwf y) (Tf y) (Qf y)} := by
  -- the closed pieces
  let F : ℕ → ℕ → ℕ → Set (Y × Cube4) := fun n m N =>
    {z | (z.2.1 : ℝ) + 1 / ((N : ℝ) + 1) ≤ z.2.2.1 ∧ (z.2.1 : ℝ) ≤ z.2.2.2.1 ∧
      (z.2.2.2.1 : ℝ) ≤ z.2.2.2.2 ∧ (z.2.2.2.2 : ℝ) ≤ z.2.2.1 ∧
      ENNReal.ofReal (bf z.1) + ((N : ℝ≥0∞) + 1)⁻¹ ≤
        ENNReal.ofReal (Tf z.1 * ((z.2.2.1 : ℝ) - z.2.1)) ∧
      csiC (cwf z.1) (K n) (Qf z.1 z.2.1) (Qf z.1 z.2.2.1) + ((N : ℝ≥0∞) + 1)⁻¹ ≤
        ENNReal.ofReal c * ENNReal.ofReal (Tf z.1 * ((z.2.2.1 : ℝ) - z.2.1)) ∧
      (∀ σ : Icc (0 : ℝ) 1, Qf z.1 (e24p01 ((z.2.2.2.1 : ℝ) + σ * ((z.2.2.2.2 : ℝ) - z.2.2.2.1)))
        ∈ K m) ∧
      ENNReal.ofReal (bf z.1) + ((N : ℝ≥0∞) + 1)⁻¹ ≤
        ENNReal.ofReal (Tf z.1 * ((z.2.2.2.2 : ℝ) - z.2.2.2.1))}
  have hp01 : Continuous e24p01 := continuous_projIcc (h := zero_le_one)
  have ha : Continuous (fun z : Y × Cube4 => (z.2.1 : ℝ)) := by fun_prop
  have ht : Continuous (fun z : Y × Cube4 => (z.2.2.1 : ℝ)) := by fun_prop
  have hu : Continuous (fun z : Y × Cube4 => (z.2.2.2.1 : ℝ)) := by fun_prop
  have hv : Continuous (fun z : Y × Cube4 => (z.2.2.2.2 : ℝ)) := by fun_prop
  have hT1 : Continuous (fun z : Y × Cube4 => Tf z.1) := hTf.comp continuous_fst
  have hQ1 : Continuous (fun z : Y × Cube4 => Qf z.1) := hQf.comp continuous_fst
  have hF : ∀ n m N, IsClosed (F n m N) := by
    intro n m N
    have hb1 : Continuous (fun z : Y × Cube4 => ENNReal.ofReal (bf z.1) + ((N : ℝ≥0∞) + 1)⁻¹) :=
      (ENNReal.continuous_ofReal.comp (hbf.comp continuous_fst)).add continuous_const
    have h1 : IsClosed {z : Y × Cube4 | (z.2.1 : ℝ) + 1 / ((N : ℝ) + 1) ≤ z.2.2.1} :=
      isClosed_le (ha.add continuous_const) ht
    have h2 : IsClosed {z : Y × Cube4 | (z.2.1 : ℝ) ≤ z.2.2.2.1} := isClosed_le ha hu
    have h3 : IsClosed {z : Y × Cube4 | (z.2.2.2.1 : ℝ) ≤ z.2.2.2.2} := isClosed_le hu hv
    have h4 : IsClosed {z : Y × Cube4 | (z.2.2.2.2 : ℝ) ≤ z.2.2.1} := isClosed_le hv ht
    have h5 : IsClosed {z : Y × Cube4 | ENNReal.ofReal (bf z.1) + ((N : ℝ≥0∞) + 1)⁻¹ ≤
        ENNReal.ofReal (Tf z.1 * ((z.2.2.1 : ℝ) - z.2.1))} :=
      isClosed_le hb1 (ENNReal.continuous_ofReal.comp (hT1.mul (ht.sub ha)))
    have h6 : IsClosed {z : Y × Cube4 |
        csiC (cwf z.1) (K n) (Qf z.1 z.2.1) (Qf z.1 z.2.2.1) + ((N : ℝ≥0∞) + 1)⁻¹ ≤
          ENNReal.ofReal c * ENNReal.ofReal (Tf z.1 * ((z.2.2.1 : ℝ) - z.2.1))} := by
      have hc : Continuous (fun z : Y × Cube4 => (cwf z.1, (Qf z.1 z.2.1, Qf z.1 z.2.2.1))) :=
        (hcw.comp continuous_fst).prodMk ((hQ1.eval (by fun_prop)).prodMk
          (hQ1.eval (by fun_prop)))
      have h0 := (lsc_csiC (d := d) (hK.1 n)).comp hc
      have h0' := h0.add (lowerSemicontinuous_const (z := ((N : ℝ≥0∞) + 1)⁻¹))
      exact e24_isClosed_lsc_le h0' ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
        (ENNReal.continuous_ofReal.comp (hT1.mul (ht.sub ha))))
    have h7 : IsClosed {z : Y × Cube4 | ∀ σ : Icc (0 : ℝ) 1,
        Qf z.1 (e24p01 ((z.2.2.2.1 : ℝ) + σ * ((z.2.2.2.2 : ℝ) - z.2.2.2.1))) ∈ K m} := by
      rw [ofPred_forall]
      refine isClosed_iInter fun σ => ?_
      exact (hK.1 m).isClosed.preimage (hQ1.eval (hp01.comp (hu.add
        (continuous_const.mul (hv.sub hu)))))
    have h8 : IsClosed {z : Y × Cube4 | ENNReal.ofReal (bf z.1) + ((N : ℝ≥0∞) + 1)⁻¹ ≤
        ENNReal.ofReal (Tf z.1 * ((z.2.2.2.2 : ℝ) - z.2.2.2.1))} :=
      isClosed_le hb1 (ENNReal.continuous_ofReal.comp (hT1.mul (hv.sub hu)))
    exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter (h7.inter h8))))))
  have heq : {y | ActC W K c (bf y) (cwf y) (Tf y) (Qf y)} = ⋃ n, ⋃ m, ⋃ N, Prod.fst '' F n m N := by
    ext y
    simp only [mem_ofPred_eq, mem_iUnion, mem_image, Prod.exists]
    constructor
    · rintro ⟨a, t, ha0, hat, ht1, hPa, hPt, hb, hd, u, v, hau, huv, hvt, hmap, hb'⟩
      obtain ⟨n, hn⟩ := iInf_lt_iff.mp hd
      obtain ⟨N₁, hN₁⟩ := exists_add_inv_le hn
      obtain ⟨N₂, hN₂⟩ := exists_add_inv_le hb
      obtain ⟨N₃, hN₃⟩ := exists_add_inv_le hb'
      obtain ⟨N₄, hN₄⟩ := exists_nat_one_div_lt (sub_pos.2 hat)
      have himg : IsCompact (IccExtend zero_le_one (Qf y) '' Icc u v) :=
        isCompact_Icc.image (Qf y).continuous.Icc_extend'
      obtain ⟨m, hm⟩ := hK.2.2 _ himg (mapsTo_iff_image_subset.mp hmap)
      set N := N₁ + N₂ + N₃ + N₄ with hNdef
      have hamem : a ∈ Icc (0 : ℝ) 1 := ⟨ha0, hat.le.trans ht1⟩
      have htmem : t ∈ Icc (0 : ℝ) 1 := ⟨ha0.trans hat.le, ht1⟩
      have humem : u ∈ Icc (0 : ℝ) 1 := ⟨ha0.trans hau, huv.trans (hvt.trans ht1)⟩
      have hvmem : v ∈ Icc (0 : ℝ) 1 := ⟨ha0.trans (hau.trans huv), hvt.trans ht1⟩
      have hQa : IccExtend zero_le_one (Qf y) a = Qf y ⟨a, hamem⟩ := IccExtend_of_mem _ _ hamem
      have hQt : IccExtend zero_le_one (Qf y) t = Qf y ⟨t, htmem⟩ := IccExtend_of_mem _ _ htmem
      refine ⟨n, m, N, y, ⟨a, hamem⟩, ⟨t, htmem⟩, ⟨u, humem⟩, ⟨v, hvmem⟩, ⟨?_, hau, huv, hvt,
        ?_, ?_, ?_, ?_⟩, rfl⟩
      · have : 1 / ((N : ℝ) + 1) ≤ 1 / ((N₄ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by simp only [hNdef]; push_cast; linarith)
        show a + 1 / ((N : ℝ) + 1) ≤ t
        linarith
      · exact (add_le_add le_rfl (inv_succ_anti (by omega))).trans hN₂
      · rw [← hQa, ← hQt]
        exact (add_le_add le_rfl (inv_succ_anti (by omega))).trans hN₁
      · intro σ
        have hs : (u : ℝ) + σ * (v - u) ∈ Icc u v :=
          ⟨by nlinarith [σ.2.1], by nlinarith [σ.2.2]⟩
        exact hm ⟨_, hs, rfl⟩
      · exact (add_le_add le_rfl (inv_succ_anti (by omega))).trans hN₃
    · rintro ⟨n, m, N, y', ⟨a, ha⟩, ⟨t, ht⟩, ⟨u, hu'⟩, ⟨v, hv'⟩,
        ⟨hat, hau, huv, hvt, hb, hd, hmap, hb'⟩, rfl⟩
      simp only at hat hau huv hvt hb hd hmap hb'
      have hQa : IccExtend zero_le_one (Qf y') a = Qf y' ⟨a, ha⟩ := IccExtend_of_mem _ _ ha
      have hQt : IccExtend zero_le_one (Qf y') t = Qf y' ⟨t, ht⟩ := IccExtend_of_mem _ _ ht
      have hfin : csiC (cwf y') (K n) (Qf y' ⟨a, ha⟩) (Qf y' ⟨t, ht⟩) ≠ ⊤ := by
        intro htop
        rw [htop, top_add, top_le_iff] at hd
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hd
      have hKa : Qf y' ⟨a, ha⟩ ∈ K n := by
        by_contra h
        exact hfin (csiC_eq_top_left h _)
      have hKt : Qf y' ⟨t, ht⟩ ∈ K n := by
        by_contra h
        exact hfin (csiC_eq_top_right _ h)
      have hδ : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
      refine ⟨a, t, ha.1, by linarith, ht.2, ?_, ?_, lt_of_add_inv_le ENNReal.ofReal_ne_top hb,
        ?_, u, v, hau, huv, hvt, ?_, lt_of_add_inv_le ENNReal.ofReal_ne_top hb'⟩
      · rw [hQa]; exact hK.2.1 n hKa
      · rw [hQt]; exact hK.2.1 n hKt
      · rw [hQa, hQt]
        exact lt_of_le_of_lt (iInf_le _ n) (lt_of_add_inv_le hfin hd)
      · intro s hs
        rcases (hs.1.trans hs.2).eq_or_lt with hequ | hlt
        · have hsu : s = u := le_antisymm (hequ ▸ hs.2) hs.1
          have := hmap ⟨0, le_refl _, zero_le_one⟩
          simp only [zero_mul, add_zero] at this
          rw [hsu]
          exact hK.2.1 m this
        · have hσ : (s - u) / (v - u) ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (by linarith [hs.1]) (by linarith),
              (div_le_one (by linarith)).2 (by linarith [hs.2])⟩
          have := hmap ⟨_, hσ⟩
          have he : (u : ℝ) + (s - u) / (v - u) * (v - u) = s := by field_simp; ring
          simp only [he] at this
          exact hK.2.1 m this
  rw [heq]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun N =>
    (isClosedMap_fst_of_compactSpace _ (hF n m N)).measurableSet

/-! ### The almost sure Weyl identification of the discounted internal distance -/

/-- Almost surely, for every label region with a compact exhaustion, the discounted internal
distance of the canonical metric is the internal distance of the canonical metric of the shifted
field, written through the A.4 code of that metric (Weyl scaling plus Lemma A.2). -/
theorem ae_weighted_eq_iInf_csiC (E : Rule p) (hE : Strong p E) (f : C(Space p.d, ℝ))
    {W : Set (Space p.d)} {K : ℕ → Set (Space p.d)} (hK : IsExh W K) {B : Set (Space p.d)}
    (hB : IsCompact B) (hWB : W ⊆ B) :
    ∀ᵐ G ∂normLGFLaw p.d, ∀ x ∈ W, ∀ y ∈ W,
      (E G).toExtMetric.weightedDistOn (S20.discount p.ξ.1 f) W (x, y) =
        ⨅ n, csiC (epi (E (addFun G (-f)))) (K n) x y := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, hplus⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  filter_upwards [hE.2.1.weyl (normLGFLaw p.d) id hplus, s21_ae_continuous_val p E hE] with G hW hc
  intro x hx y hy
  have hwc : Continuous (S20.discount p.ξ.1 f) := by
    unfold S20.discount
    fun_prop
  have hw : Continuous (S20.discount p.ξ.1 f ∘ (E G).toExtMetric.val) := hwc.comp hc
  have hpos : ∀ z, 0 < S20.discount p.ξ.1 f z := fun z => Real.exp_pos _
  have hfun : (fun z => Real.exp (p.ξ.1 * (-f) z)) = S20.discount p.ξ.1 f := by
    funext z
    simp only [S20.discount, ContinuousMap.neg_apply, neg_mul, mul_neg]
  have hext : (E (addFun G (-f))).toExtMetric = (E G).toExtMetric.weighted _ hw hpos := by
    ext q
    rw [ExtMetric.weighted_apply]
    have h := hW (-f) q.1 q.2
    simp only [id] at h
    rw [hfun] at h
    exact h
  have h1 := ExtMetric.internal_weighted (E G).toExtMetric _ hw hpos W ⟨x, hx⟩ ⟨y, hy⟩
  rw [← hext] at h1
  rw [← h1]
  unfold ExtMetric.internal
  rw [internalEDist_eq_iInf_exh _ (E (addFun G (-f))).lowerSemicontinuous hK hB hWB x y]
  exact iInf_congr fun n => internal_eq_csiC _ (K n) x y

/-! ### The path clause in code space -/

/-- Code space of the path clause: (discounted competitor, canonical metric, unit, set
distance) and one canonical code per label. -/
abbrev PY (d : ℕ) (Z : Finset (Space d)) := (EF d × EF d × ℝ × ℝ) × (Z → EF d)

/-- Code space with the duration and the curve code. -/
abbrev PV (d : ℕ) (Z : Finset (Space d)) := PY d Z × (ℝ × E24Curve d)

instance instPolishPY (Z : Finset (Space d)) : PolishSpace (PY d Z) :=
  @PolishSpace.mk _ _ inferInstance inferInstance

instance instPolishPV (Z : Finset (Space d)) : PolishSpace (PV d Z) :=
  @PolishSpace.mk _ _ inferInstance inferInstance

/-- The label code at a point (the canonical code off `Z`). -/
def cwAt {Z : Finset (Space d)} (y : PY d Z) (i : Space d) : EF d :=
  if h : i ∈ Z then y.2 ⟨i, h⟩ else y.1.2.1

theorem continuous_cwAt {Z : Finset (Space d)} (i : Space d) :
    Continuous (fun y : PY d Z => cwAt y i) := by
  unfold cwAt
  split_ifs with h
  · exact (continuous_apply _).comp continuous_snd
  · fun_prop

theorem continuous_iccExtend_eval (t : ℝ) :
    Continuous (fun Q : E24Curve d => IccExtend zero_le_one Q t) := by
  show Continuous (fun Q : E24Curve d => Q (projIcc 0 1 zero_le_one t))
  exact continuous_eval_const _

/-- Original-path codes at the level of A.4 codes. -/
def OPCC (c : EF d) (T : ℝ) (Q : E24Curve d) : Prop :=
  0 ≤ T ∧ (∀ τ τ' : Icc (0 : ℝ) 1, c (Q τ, Q τ') ≤ ENNReal.ofReal (T * dist τ τ')) ∧
    lenC c Q = ENNReal.ofReal T

theorem opc_iff (D : MetricValue p) (T : ℝ) (Q : E24Curve p.d) :
    OPC D.toExtMetric T Q ↔ OPCC (epi D) T Q := by
  unfold OPC OPCC
  rw [lenC_epi]
  rfl

open Classical in
/-- The path clause's conclusion for one code path, at the level of codes. -/
def psiC (X : T21R5cFieldData d) (V₁ V₂ U₁ U₂ : Set (Space d)) (q₁ q₂ : Space d) (η : ℝ)
    (Kx : Space d → ℕ → Set (Space d)) (c₁ b₀ q κ : ℝ) (Z : Finset (Space d)) (y : PY d Z)
    (T : ℝ) (Q : E24Curve d) : Prop :=
  (∀ τ ∈ Icc (0 : ℝ) 1, IccExtend zero_le_one Q τ ∈ X.K) →
    IccExtend zero_le_one Q 0 ∈ epC y.1.2.1 V₁ U₁ q₁ (η * y.1.2.2.1) →
    IccExtend zero_le_one Q 1 ∈ epC y.1.2.1 V₂ U₂ q₂ (η * y.1.2.2.1) →
    (∀ i ∈ Z, ∃ τ ∈ Icc (0 : ℝ) 1, 0 < X.f i (IccExtend zero_le_one Q τ)) ∧
    κ * Z.card ≤ (Z.filter fun i =>
      ActC (X.R i) (Kx i) c₁ (b₀ * q * y.1.2.2.1) (cwAt y i) T Q).card

/-- The bad set of the path clause in code space. -/
def badC (X : T21R5cFieldData d) (V₁ V₂ U₁ U₂ : Set (Space d)) (q₁ q₂ : Space d) (η : ℝ)
    (Kx : Space d → ℕ → Set (Space d)) (c₁ b₀ q κ : ℝ) (Z : Finset (Space d)) : Set (PV d Z) :=
  {z | OPCC z.1.1.1 z.2.1 z.2.2 ∧ z.2.1 = z.1.1.2.2.2 ∧
    ¬ psiC X V₁ V₂ U₁ U₂ q₁ q₂ η Kx c₁ b₀ q κ Z z.1 z.2.1 z.2.2}

theorem measurableSet_opcc (Z : Finset (Space d)) :
    MeasurableSet {z : PV d Z | OPCC z.1.1.1 z.2.1 z.2.2} := by
  have hc : Continuous (fun z : PV d Z => z.1.1.1) := by fun_prop
  have hT : Continuous (fun z : PV d Z => z.2.1) := by fun_prop
  have hQ : Continuous (fun z : PV d Z => z.2.2) := by fun_prop
  have h1 : MeasurableSet {z : PV d Z | 0 ≤ z.2.1} :=
    (isClosed_le continuous_const hT).measurableSet
  have hev : LowerSemicontinuous (fun w : EF d × (Space d × Space d) => w.1 (w.2.1, w.2.2)) :=
    Appendix.EpigraphFun.lowerSemicontinuous_eval
  have h2 : MeasurableSet {z : PV d Z | ∀ τ τ' : Icc (0 : ℝ) 1,
      z.1.1.1 (z.2.2 τ, z.2.2 τ') ≤ ENNReal.ofReal (z.2.1 * dist τ τ')} := by
    have heq : {z : PV d Z | ∀ τ τ' : Icc (0 : ℝ) 1,
        z.1.1.1 (z.2.2 τ, z.2.2 τ') ≤ ENNReal.ofReal (z.2.1 * dist τ τ')} =
        ⋂ τ : Icc (0 : ℝ) 1, ⋂ τ' : Icc (0 : ℝ) 1, {z : PV d Z |
          z.1.1.1 (z.2.2 τ, z.2.2 τ') ≤ ENNReal.ofReal (z.2.1 * dist τ τ')} := by
      ext z
      simp only [mem_ofPred_eq, mem_iInter]
    rw [heq]
    refine (isClosed_iInter fun τ => isClosed_iInter fun τ' => ?_).measurableSet
    have hcont : Continuous (fun z : PV d Z => (z.1.1.1, (z.2.2 τ, z.2.2 τ'))) :=
      hc.prodMk ((hQ.eval continuous_const).prodMk (hQ.eval continuous_const))
    exact e24_isClosed_lsc_le (hev.comp hcont)
      (ENNReal.continuous_ofReal.comp (hT.mul continuous_const))
  have hl : Measurable (fun z : PV d Z => lenC z.1.1.1 z.2.2) := measurable_lenC hc hQ
  have hr : Measurable (fun z : PV d Z => ENNReal.ofReal z.2.1) :=
    (ENNReal.continuous_ofReal.comp hT).measurable
  have h3 : MeasurableSet {z : PV d Z | lenC z.1.1.1 z.2.2 = ENNReal.ofReal z.2.1} := by
    have heq : {z : PV d Z | lenC z.1.1.1 z.2.2 = ENNReal.ofReal z.2.1} =
        {z | lenC z.1.1.1 z.2.2 ≤ ENNReal.ofReal z.2.1} ∩
          {z | ENNReal.ofReal z.2.1 ≤ lenC z.1.1.1 z.2.2} := by
      ext z
      simp only [mem_ofPred_eq, mem_inter_iff, le_antisymm_iff]
    rw [heq]
    exact (measurableSet_le hl hr).inter (measurableSet_le hr hl)
  have heq : {z : PV d Z | OPCC z.1.1.1 z.2.1 z.2.2} = {z : PV d Z | 0 ≤ z.2.1} ∩
      ({z : PV d Z | ∀ τ τ' : Icc (0 : ℝ) 1,
        z.1.1.1 (z.2.2 τ, z.2.2 τ') ≤ ENNReal.ofReal (z.2.1 * dist τ τ')} ∩
        {z : PV d Z | lenC z.1.1.1 z.2.2 = ENNReal.ofReal z.2.1}) := by
    ext z
    simp only [OPCC, mem_ofPred_eq, mem_inter_iff]
  rw [heq]
  exact h1.inter (h2.inter h3)

theorem measurableSet_psiC (X : T21R5cFieldData d) {V₁ V₂ U₁ U₂ : Set (Space d)}
    (hV₁ : IsCompact V₁) (hV₂ : IsCompact V₂) (hU₁ : IsCompact U₁) (hU₂ : IsCompact U₂)
    (hKc : IsClosed X.K) (q₁ q₂ : Space d) (η : ℝ) {Kx : Space d → ℕ → Set (Space d)}
    (c₁ b₀ q κ : ℝ) (Z : Finset (Space d)) (hf : ∀ i ∈ Z, Continuous (X.f i))
    (hKx : ∀ i ∈ Z, IsExh (X.R i) (Kx i)) :
    MeasurableSet {z : PV d Z | psiC X V₁ V₂ U₁ U₂ q₁ q₂ η Kx c₁ b₀ q κ Z z.1 z.2.1 z.2.2} := by
  classical
  have hE : Continuous (fun z : PV d Z => z.1.1.2.1) := by fun_prop
  have hs : Continuous (fun z : PV d Z => z.1.1.2.2.1) := by fun_prop
  have hT : Continuous (fun z : PV d Z => z.2.1) := by fun_prop
  have hQ : Continuous (fun z : PV d Z => z.2.2) := by fun_prop
  have hP : ∀ t : ℝ, Continuous (fun z : PV d Z => IccExtend zero_le_one z.2.2 t) :=
    fun t => (continuous_iccExtend_eval t).comp hQ
  -- the hypotheses
  have hA : MeasurableSet {z : PV d Z | ∀ τ ∈ Icc (0 : ℝ) 1,
      IccExtend zero_le_one z.2.2 τ ∈ X.K} := by
    have heq : {z : PV d Z | ∀ τ ∈ Icc (0 : ℝ) 1, IccExtend zero_le_one z.2.2 τ ∈ X.K} =
        ⋂ τ ∈ Icc (0 : ℝ) 1, (fun z : PV d Z => IccExtend zero_le_one z.2.2 τ) ⁻¹' X.K := by
      ext z
      simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
    rw [heq]
    exact (isClosed_biInter fun τ _ => hKc.preimage (hP τ)).measurableSet
  have hunit : Continuous (fun z : PV d Z => ENNReal.ofReal (η * z.1.1.2.2.1)) :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul hs)
  have hB : ∀ {V U : Set (Space d)}, IsCompact V → IsCompact U → ∀ (t : ℝ) (qq : Space d),
      MeasurableSet {z : PV d Z | IccExtend zero_le_one z.2.2 t ∈
        epC z.1.1.2.1 V U qq (η * z.1.1.2.2.1)} := by
    intro V U hV hU t qq
    have heq : {z : PV d Z | IccExtend zero_le_one z.2.2 t ∈
        epC z.1.1.2.1 V U qq (η * z.1.1.2.2.1)} =
        (fun z : PV d Z => IccExtend zero_le_one z.2.2 t) ⁻¹' V ∩
          {z | csiC z.1.1.2.1 U (IccExtend zero_le_one z.2.2 t) qq ≤
            ENNReal.ofReal (η * z.1.1.2.2.1)} := by
      ext z
      simp only [epC, mem_ofPred_eq, mem_inter_iff, mem_preimage]
    rw [heq]
    exact ((hV.isClosed.preimage (hP t)).inter
      (isClosed_csiC_le hU _ _ (fun _ => qq) _ hE (hP t) continuous_const hunit)).measurableSet
  -- the conclusion
  have hvis : MeasurableSet {z : PV d Z | ∀ i ∈ Z, ∃ τ ∈ Icc (0 : ℝ) 1,
      0 < X.f i (IccExtend zero_le_one z.2.2 τ)} := by
    have heq : {z : PV d Z | ∀ i ∈ Z, ∃ τ ∈ Icc (0 : ℝ) 1,
        0 < X.f i (IccExtend zero_le_one z.2.2 τ)} =
        ⋂ i ∈ (Z : Set (Space d)), ⋃ τ ∈ Icc (0 : ℝ) 1,
          {z : PV d Z | 0 < X.f i (IccExtend zero_le_one z.2.2 τ)} := by
      ext z
      simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, Finset.mem_coe, exists_prop]
    rw [heq]
    refine MeasurableSet.biInter Z.countable_toSet fun i hi => ?_
    exact (isOpen_biUnion fun τ _ =>
      isOpen_lt continuous_const ((hf i hi).comp (hP τ))).measurableSet
  have hact : ∀ i ∈ Z, MeasurableSet {z : PV d Z |
      ActC (X.R i) (Kx i) c₁ (b₀ * q * z.1.1.2.2.1) (cwAt z.1 i) z.2.1 z.2.2} := by
    intro i hi
    exact measurableSet_actC (hKx i hi) c₁ (continuous_const.mul hs)
      ((continuous_cwAt i).comp continuous_fst) hT hQ
  have hcount : MeasurableSet {z : PV d Z | κ * Z.card ≤ ((Z.filter fun i =>
      ActC (X.R i) (Kx i) c₁ (b₀ * q * z.1.1.2.2.1) (cwAt z.1 i) z.2.1 z.2.2).card : ℝ)} := by
    have hfun : (fun z : PV d Z => ((Z.filter fun i =>
        ActC (X.R i) (Kx i) c₁ (b₀ * q * z.1.1.2.2.1) (cwAt z.1 i) z.2.1 z.2.2).card : ℝ)) =
        fun z => ∑ i ∈ Z, ({z : PV d Z |
          ActC (X.R i) (Kx i) c₁ (b₀ * q * z.1.1.2.2.1) (cwAt z.1 i) z.2.1 z.2.2}).indicator
            (fun _ => (1 : ℝ)) z := by
      funext z
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [indicator, mem_ofPred_eq]
    have hm : Measurable (fun z : PV d Z => ((Z.filter fun i =>
        ActC (X.R i) (Kx i) c₁ (b₀ * q * z.1.1.2.2.1) (cwAt z.1 i) z.2.1 z.2.2).card : ℝ)) := by
      rw [hfun]
      exact Finset.measurable_sum Z fun i hi => measurable_const.indicator (hact i hi)
    exact measurableSet_le measurable_const hm
  have heq : {z : PV d Z | psiC X V₁ V₂ U₁ U₂ q₁ q₂ η Kx c₁ b₀ q κ Z z.1 z.2.1 z.2.2} =
      {z : PV d Z | ∀ τ ∈ Icc (0 : ℝ) 1, IccExtend zero_le_one z.2.2 τ ∈ X.K}ᶜ ∪
        ({z : PV d Z | IccExtend zero_le_one z.2.2 0 ∈
          epC z.1.1.2.1 V₁ U₁ q₁ (η * z.1.1.2.2.1)}ᶜ ∪
        ({z : PV d Z | IccExtend zero_le_one z.2.2 1 ∈
          epC z.1.1.2.1 V₂ U₂ q₂ (η * z.1.1.2.2.1)}ᶜ ∪
        ({z : PV d Z | ∀ i ∈ Z, ∃ τ ∈ Icc (0 : ℝ) 1,
          0 < X.f i (IccExtend zero_le_one z.2.2 τ)} ∩
          {z : PV d Z | κ * Z.card ≤ ((Z.filter fun i =>
            ActC (X.R i) (Kx i) c₁ (b₀ * q * z.1.1.2.2.1) (cwAt z.1 i) z.2.1 z.2.2).card : ℝ)})))
      := by
    ext z
    simp only [psiC, mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff]
    tauto
  rw [heq]
  exact hA.compl.union ((hB hV₁ hU₁ 0 q₁).compl.union ((hB hV₂ hU₂ 1 q₂).compl.union
    (hvis.inter hcount)))

theorem measurableSet_badC (X : T21R5cFieldData d) {V₁ V₂ U₁ U₂ : Set (Space d)}
    (hV₁ : IsCompact V₁) (hV₂ : IsCompact V₂) (hU₁ : IsCompact U₁) (hU₂ : IsCompact U₂)
    (hKc : IsClosed X.K) (q₁ q₂ : Space d) (η : ℝ) {Kx : Space d → ℕ → Set (Space d)}
    (c₁ b₀ q κ : ℝ) (Z : Finset (Space d)) (hf : ∀ i ∈ Z, Continuous (X.f i))
    (hKx : ∀ i ∈ Z, IsExh (X.R i) (Kx i)) :
    MeasurableSet (badC X V₁ V₂ U₁ U₂ q₁ q₂ η Kx c₁ b₀ q κ Z) := by
  have h2 : MeasurableSet {z : PV d Z | z.2.1 = z.1.1.2.2.2} :=
    (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet
  have heq : badC X V₁ V₂ U₁ U₂ q₁ q₂ η Kx c₁ b₀ q κ Z =
      {z : PV d Z | OPCC z.1.1.1 z.2.1 z.2.2} ∩ ({z : PV d Z | z.2.1 = z.1.1.2.2.2} ∩
        {z : PV d Z | psiC X V₁ V₂ U₁ U₂ q₁ q₂ η Kx c₁ b₀ q κ Z z.1 z.2.1 z.2.2}ᶜ) := by
    ext z
    simp only [badC, mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
  rw [heq]
  exact (measurableSet_opcc Z).inter (h2.inter
    (measurableSet_psiC X hV₁ hV₂ hU₁ hU₂ hKc q₁ q₂ η c₁ b₀ q κ Z hf hKx).compl)

/-- **The path clause is null-measurable** for tied data with continuous label profiles and
label regions that are bounded with a compact exhaustion: its complement agrees almost surely
with the preimage of the projection of a Borel set of codes (Lemma A.8). -/
theorem t21r5r4_pathEv_nullMeasurable (Ecan Dcomp : Rule p) (hEs : Strong p Ecan)
    (hDs : Strong p Dcomp) {V₁ V₂ U₁ U₂ : Set (Space p.d)} (hV₁ : IsCompact V₁)
    (hV₂ : IsCompact V₂) (hU₁ : IsCompact U₁) (hU₂ : IsCompact U₂)
    (e : (Fin p.d → ℚ) × (Fin p.d → ℚ)) (η : ℝ) (X : T21R5cFieldData p.d)
    (hX : T21R5SbTied p Ecan Dcomp V₁ V₂ U₁ U₂ e η X) (hξ : X.ξ = p.ξ.1)
    (c₁ b₀ q κ : ℝ) (Z : Finset (Space p.d)) (hf : ∀ i ∈ Z, Continuous (X.f i))
    (hR : ∀ j ∈ Z, ∃ (K : ℕ → Set (Space p.d)) (B : Set (Space p.d)),
      IsExh (X.R j) K ∧ IsCompact B ∧ X.R j ⊆ B) :
    NullMeasurableSet (t21r5r4PathEv X c₁ b₀ q κ Z) (normLGFLaw p.d) := by
  classical
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  have : IsProbabilityMeasure (normLGFLaw p.d) := (s21_normLGFLaw_isLGFPlusCont hd2).1
  have hsd := (t21r5sb_measurable_setDists Ecan Dcomp hEs hDs hV₁ hV₂ hU₁ hU₂ e η X hX Z).2.2
  obtain ⟨-, hEm, hK, hK₁, hK₂, hSf, hDz⟩ := hX
  let Kx : Space p.d → ℕ → Set (Space p.d) := fun i =>
    if h : i ∈ Z then (hR i h).choose else fun _ => ∅
  have hKx : ∀ i (hi : i ∈ Z), IsExh (X.R i) (Kx i) ∧ ∃ B, IsCompact B ∧ X.R i ⊆ B := by
    intro i hi
    simp only [Kx, hi, ↓reduceDIte]
    obtain ⟨B, hB⟩ := (hR i hi).choose_spec
    exact ⟨hB.1, B, hB.2⟩
  let fC : Z → C(Space p.d, ℝ) := fun i => ⟨X.f i, hf i i.2⟩
  let σ : DistRd p.d → PY p.d Z := fun G =>
    ((epi (Dcomp (addFun G (-X.Fz Z))), epi (Ecan G), s21Unit p 1 0 G,
      (s21SetDist (X.Dz Z G) X.K (X.K₁f G) (X.K₂f G)).toReal),
      fun i => epi (Ecan (addFun G (-fC i))))
  have hσ : Measurable σ := by
    refine Measurable.prodMk ?_ ?_
    · exact (hDs.2.1.borel.comp (measurable_addFun_left (-X.Fz Z))).prodMk
        (hEs.2.1.borel.prodMk ((s21Unit_measurable p 1 0).prodMk hsd.ennreal_toReal))
    · exact measurable_pi_iff.2 fun i => hEs.2.1.borel.comp (measurable_addFun_left (-fC i))
  let q₁ := HigherDimLFPP.ratPt e.1
  let q₂ := HigherDimLFPP.ratPt e.2
  let A : Set (PY p.d Z) := Prod.fst '' badC X V₁ V₂ U₁ U₂ q₁ q₂ η Kx c₁ b₀ q κ Z
  have hKc : IsClosed X.K := hK ▸ (e24_isCompact_cappedConstraint 0 1).isClosed
  have hA : UM A := UM.of_analyticSet ((measurableSet_badC X hV₁ hV₂ hU₁ hU₂ hKc q₁ q₂ η c₁ b₀
    q κ Z hf (fun i hi => (hKx i hi).1)).analyticSet.image_of_continuous continuous_fst)
  refine (hA.compl.preimage (normLGFLaw p.d) hσ).congr ?_
  have hae : ∀ᵐ G ∂normLGFLaw p.d, ∀ i : Z, ∀ x ∈ X.R i, ∀ y ∈ X.R i,
      (Ecan G).toExtMetric.weightedDistOn (S20.discount p.ξ.1 (fC i)) (X.R i) (x, y) =
        ⨅ n, csiC (epi (Ecan (addFun G (-fC i)))) (Kx i n) x y := by
    refine ae_all_iff.2 fun i => ?_
    obtain ⟨hK', B, hB, hWB⟩ := hKx i i.2
    exact ae_weighted_eq_iInf_csiC Ecan hEs (fC i) hK' hB hWB
  filter_upwards [hae] with G hG
  have key : ∀ (T : ℝ) (Q : E24Curve p.d), 0 ≤ T →
      (psiP X c₁ b₀ q κ Z G T (IccExtend zero_le_one Q) ↔
        psiC X V₁ V₂ U₁ U₂ q₁ q₂ η Kx c₁ b₀ q κ Z (σ G) T Q) := by
    intro T Q hT
    have hfil : (Z.filter fun i => S20.ActiveWithOwnCharge (X.Em G) (S20.discount X.ξ (X.f i))
        (X.R i) c₁ (b₀ * q * X.Sf G) (IccExtend zero_le_one Q) (s21BChrono T)) =
        (Z.filter fun i => ActC (X.R i) (Kx i) c₁ (b₀ * q * (σ G).1.2.2.1) (cwAt (σ G) i) T Q) := by
      refine Finset.filter_congr fun i hi => ?_
      have hcw : cwAt (σ G) i = epi (Ecan (addFun G (-fC ⟨i, hi⟩))) := by
        simp only [cwAt, hi, ↓reduceDIte, σ]
      rw [hEm G, hξ, hSf G, hcw]
      exact active_iff_actC hT (hG ⟨i, hi⟩)
    unfold psiP psiC
    rw [hfil, hK₁ G, hK₂ G, endpointSet_eq_epC, endpointSet_eq_epC]
  apply propext
  show σ G ∈ Aᶜ ↔ G ∈ t21r5r4PathEv X c₁ b₀ q κ Z
  rw [pathEv_eq_codes, mem_compl_iff, mem_ofPred_eq]
  have hopc : ∀ T Q, OPC (X.Dz Z G) T Q ↔ OPCC (σ G).1.1 T Q := by
    intro T Q
    rw [hDz Z G]
    exact opc_iff _ T Q
  constructor
  · intro hnot T Q hO hTsd
    by_contra hneg
    apply hnot
    refine ⟨(σ G, (T, Q)), ⟨(hopc T Q).1 hO, hTsd, fun hpsi => hneg ((key T Q hO.1).2 hpsi)⟩, rfl⟩
  · rintro h ⟨⟨y, T, Q⟩, ⟨hO, hTsd, hneg⟩, hy⟩
    simp only at hy
    subst hy
    exact hneg ((key T Q hO.1).1 (h T Q ((hopc T Q).2 hO) hTsd))

end Shell

/-! ### The measurability clause of the R4 bundle -/

/-- **T4b2-hEvR4: the clause `hEv` of `T21R5cFieldInputsR4`** (`S21/T21R5R4.lean:333`; also the
clause of `T21R5R4FieldInputsN` with `eventN'`) for a strong canonical rule and a strong competitor:
for every `ε e b Z`, the exceptional set together with the retyped coloured output event `event'`
(R3c's path-free shell contract, R5's own-region charge) at the bundle's shells
`64^{b.2}·Rsh k`, radius `64^{b.2}`, annulus `(P.ρ₁', P.ρ₂')` and charge constant `aD` is
null-measurable for the field law. Hypotheses: compact endpoint regions and buffers; the bundle's
own clauses — continuous profiles (all `ε e b i`), and in range the tied data, `ξ = p.ξ`, the
regions (the working cube on the zone, `∅` off it), the local units (sphere units capped at
`2 qS`) and a null exceptional set; and `N = univ` off the range (free: the bundle does not
constrain `X` there, as in `t21r5sb_hEv`). (13.38) and the gain are Borel (T4b); the charge
clause is Borel through Lemma A.8's projection; the shell contract is co-analytic (Lemma A.8's
complement clause); the path clause agrees almost surely (Weyl scaling) with the complement of the
projection of a Borel set of codes. -/
theorem t21r5r4_hEv_holds (p : Parameters) (Ecan Dcomp : Rule p) (hEs : Strong p Ecan)
    (hDs : Strong p Dcomp) {C κ lam bexp εS c₁ b₀ cR εA qR Hr gain aD r₁ r₂ : ℝ}
    (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)) {V₁ V₂ U₁ U₂ : Set (Space p.d)} (hV₁ : IsCompact V₁)
    (hV₂ : IsCompact V₂) (hU₁ : IsCompact U₁) (hU₂ : IsCompact U₂)
    (P : T21R5ProfileShape p.d) (Rsh : ℕ → ℝ)
    (X : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → T21R5cFieldData p.d)
    (hcont : ∀ ε e b i, Continuous ((X ε e b).f i))
    (htied : ∀ ε e b, T21R5SbRange p C κ lam εS W₁ W₂ ε e b →
      T21R5SbTied p Ecan Dcomp V₁ V₂ U₁ U₂ e (ε ^ bexp / 16) (X ε e b))
    (hξ : ∀ ε e b, T21R5SbRange p C κ lam εS W₁ W₂ ε e b → (X ε e b).ξ = p.ξ.1)
    (hR : ∀ ε e b, T21R5SbRange p C κ lam εS W₁ W₂ ε e b → ∀ i,
      (X ε e b).R i = if i ∈ t21r5r4Zone p r₁ r₂ b then
        {y | cubicalRadius (y - i) < 4 * (64 : ℝ) ^ b.2} else ∅)
    (hsf : ∀ ε e b, T21R5SbRange p C κ lam εS W₁ W₂ ε e b → ∀ j G,
      (X ε e b).sf j G =
        min (s21Unit p ((64 : ℝ) ^ b.2) j G) (2 * (2 : ℝ)⁻¹ ^ b.1 * s21Unit p 1 0 G))
    (hN : ∀ ε e b, T21R5SbRange p C κ lam εS W₁ W₂ ε e b → normLGFLaw p.d (X ε e b).N = 0)
    (hNout : ∀ ε e b, ¬ T21R5SbRange p C κ lam εS W₁ W₂ ε e b → (X ε e b).N = univ) :
    ∀ ε e b Z, NullMeasurableSet ((X ε e b).N ∪ (X ε e b).event' C c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1)
      (C * gain / (4 * (1 + (1 - qR) * Hr))) cR εA qR Hr (fun _ k => (64 : ℝ) ^ b.2 * Rsh k)
      (fun _ => (64 : ℝ) ^ b.2) P.ρ₁' P.ρ₂' aD Z) ((normLGFLaw p.d).map id) := by
  intro ε e b Z
  rw [Measure.map_id]
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  have : IsProbabilityMeasure (normLGFLaw p.d) := (s21_normLGFLaw_isLGFPlusCont hd2).1
  by_cases hr : T21R5SbRange p C κ lam εS W₁ W₂ ε e b
  · have hRx : ∀ j ∈ Z, ∃ (K : ℕ → Set (Space p.d)) (B : Set (Space p.d)),
        IsExh ((X ε e b).R j) K ∧ IsCompact B ∧ (X ε e b).R j ⊆ B := by
      intro j _
      rw [hR ε e b hr j]
      split_ifs
      · exact exh_cube j _
      · exact exh_empty'
    have hsfm : ∀ j ∈ Z, Measurable ((X ε e b).sf j) := by
      intro j _
      have hfun : (X ε e b).sf j = fun G =>
          min (s21Unit p ((64 : ℝ) ^ b.2) j G) (2 * (2 : ℝ)⁻¹ ^ b.1 * s21Unit p 1 0 G) :=
        funext (hsf ε e b hr j)
      rw [hfun]
      exact (s21Unit_measurable p _ j).min (measurable_const.mul (s21Unit_measurable p 1 0))
    exact t21r5r4_eventN'_nullMeasurable_of Ecan Dcomp hEs hDs hV₁ hV₂ hU₁ hU₂ e (ε ^ bexp / 16)
      (X ε e b) (htied ε e b hr) C c₁ b₀ _ _ cR εA qR Hr _ _ _ _ aD Z _ (hN ε e b hr) hRx
      (fun _ => t21r5r4_shellEv_nullMeasurable Ecan Dcomp hEs hDs e _ _ (htied ε e b hr) εA qR Hr
        _ Z hsfm _)
      (fun _ => t21r5r4_pathEv_nullMeasurable Ecan Dcomp hEs hDs hV₁ hV₂ hU₁ hU₂ e _ _
        (htied ε e b hr) (hξ ε e b hr) c₁ b₀ _ _ Z (fun i _ => hcont ε e b i) hRx)
  · rw [hNout ε e b hr, univ_union]
    exact MeasurableSet.univ.nullMeasurableSet

end T21R5R4Meas

end PositiveQMetric
