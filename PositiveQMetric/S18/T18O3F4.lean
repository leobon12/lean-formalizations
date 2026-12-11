import PositiveQMetric.S18.T18WorkR4
import PositiveQMetric.S18.T18D1R4Meas
import PositiveQMetric.Prelim.E24CrossingLocality
import PositiveQMetric.S01.Scaling
import PositiveQMetric.S09.R7FieldOneT12
import PositiveQMetric.S08.VertexUnits
import PositiveQMetric.Prelim.E24CappedMeasurable
import PositiveQMetric.S18.T18O2F4

/-!
# O3-F4: field 4's obligation O3 — locality of the working predicate `t18WorkR5`

QAUDIT-9 §I10 O3 asks for
`T18PDbWorkingLocality p (K.a_f / 128) 128 (t18WorkR5 p D E c aH K Θ)`.

**Verdict: FALSE as typed** (two independent defects; the report `planning/reports/O3-F4.md` gives the
argument). This file contains:

* **§A** verbatim copies of QAUDIT-9 §I2–§I3's definitions under the `t18o3_` prefix (R8-F4Final's
  `S18/T18WorkR5.lean` was unbuilt and being edited when this task started). Bridge to R8's names:
  map `K : T18C5Consts ↦ ⟨K.a_f, …, K.h_wm⟩ : t18o3_C5Consts` (R8's `b_f < 1/2` weakened to
  `b_f < 1`) and forget R8's extra `T18C5Ctr` fields (`hWB`, `hother`, `hbuff`); then
  `t18WorkR5 p D E c aH K Θ = t18o3_WorkR5 p D E c aH (map K) Θ` by `rfl`, and the same for
  `T18ArmEnvC5`, `t18Rescale`, `t18CodeClassR`.
* **§B** the deterministic probe behind defect 1: the outer level of `t18WorkR5`'s crossing clause
  (`MiddleShellLowerCrossing … z (64^{j+1}) …`, the cubical sphere `ρ(· − z) = 2·64^{j+1}`) is
  disjoint from the Euclidean annulus `ann z (a·64^j) (128·64^j)` that `T18PDbWorkingLocality`
  forces the domain `V z j` into (`t18o3_outerLevel_not_mem_ann`), for every `a`.
  Defect 2 (clause (i) of `T18ArmEnvC5` quantifies over geodesics of the *global* recentred metric,
  which is not a function of the field on any bounded domain) is argued in the report.
* **§C** the repaired obligation, **proved**: with clause (i) stated for the arm metric `D[band]`
  of the label's closed band (`t18o3_ArmEnvL`, `t18o3_WorkR5L`) and the domain's outer radius
  `b := 64 (4√d + 1)` (the cubical crossing shell `[r, 2r]` reaches Euclidean radius `2√d r`),
  `t18o3_WorkR5L_locality : T18PDbWorkingLocality p (K.a_f / 128) (64 * (4 * √d + 1)) (t18o3_WorkR5L …)`
  for `PreStrong` rules with a.s. bounded metric balls; `t18o3_WorkR5L_locality_canonical` (the
  typed hypotheses plus `0 < Q p`); `t18o3_WorkR5L_imp_WorkR5` (the repair implies §I3's predicate).
* **§D** the same locality for the working predicate built on O2-F4's corrected environment
  `T18O2ArmEnvW` (`t18o3_WorkR5W_locality`, `_canonical`).
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory
open scoped _root_.ENNReal
open Assembly Interfaces HigherDimLQGMetric
open LQGMetric.MetricGeometry

/-! ## §A. Verbatim copies of QAUDIT-9 §I2–§I3 (prefix `t18o3_`) -/

/-- Copy of `T18C5Consts` (QAUDIT-9 §I2). -/
structure t18o3_C5Consts where
  a_f : ℝ
  b_f : ℝ
  ρc : ℝ
  Hm : ℝ
  αm : ℝ
  βm : ℝ
  ℓm : ℝ
  ℓp : ℝ
  a' : ℝ
  b' : ℝ
  A' : ℝ
  rI : ℝ
  rG : ℝ
  Λ' : ℝ
  wm : ℝ
  h_af : 0 < a_f
  h_band : a_f < ρc ∧ 2 * ρc < b_f ∧ b_f < 1
  h_mod : 0 < Hm ∧ 0 < αm ∧ αm ≤ 1 ∧ 0 < βm
  h_clk : 0 < ℓm ∧ ℓm ≤ ℓp
  h_thr : 0 < a' ∧ 0 < b' ∧ 0 < A' ∧ 0 < rI ∧ 0 < rG
  h_span : 2 * Λ' ≤ A'
  h_wm : 2 ≤ wm

/-- Copy of `t18Rescale` (QAUDIT-9 §I2). -/
def t18o3_Rescale {d : ℕ} (z : Space d) (r u : ℝ) (code : S17.ArmCode (Space d)) :
    S17.ArmCode (Space d) :=
  (⟨fun t => r⁻¹ • (code.1 t - z), by fun_prop⟩, code.2 / u)

/-- Copy of `t18CodeClassR` (QAUDIT-9 §I2). -/
def t18o3_CodeClassR {d : ℕ} (z : Space d) (r u ρc H α β ℓm ℓp : ℝ) :
    Set (S17.ArmCode (Space d) × S17.ArmCode (Space d)) :=
  {PQ | T18PDc3bModulus H α β (t18o3_Rescale z r u PQ.1) ∧
        T18PDc3bModulus H α β (t18o3_Rescale z r u (t18pdc3bRev PQ.2)) ∧
        PQ.1.2 / u ∈ Icc ℓm ℓp ∧ PQ.2.2 / u ∈ Icc ℓm ℓp ∧
        range PQ.1.1 ⊆ {w | ρc * r ≤ cubicalRadius (w - z)} ∧
        range PQ.2.1 ⊆ {w | ρc * r ≤ cubicalRadius (w - z)}}

/-- Copy of `T18C5Ctr` (QAUDIT-9 §I2). -/
structure t18o3_C5Ctr {d : ℕ} (ξ : ℝ) (c : ℝ → ℝ) (K : t18o3_C5Consts) (θ : T18PDc3bArmData d)
    (z : Space d) (r : ℝ) (fL : Space d → ℝ) (UL : Set (Space d)) (c₁ : ℝ) : Prop where
  adm : θ.base.Admissible
  armAdm : T18D1R4ArmAdm θ
  band : closure (θ.base.B ∪ θ.base.Bt ∪ θ.base.Ui) ⊆
    {w | K.a_f * r ≤ cubicalRadius (w - z) ∧ cubicalRadius (w - z) ≤ K.b_f * r}
  hf : θ.base.f = fL
  hU : θ.base.U = UL
  hc1 : θ.base.c1 = c₁
  hw : ∀ w, θ.base.w.toContinuousMap w = Real.exp (-ξ * fL w)
  hsupp : tsupport fL ⊆ θ.base.W ∩ θ.base.U
  hK : θ.K ⊆ θ.base.B
  hA0 : {w | cubicalRadius (w - z) = K.ρc * r} ⊆ θ.A0
  hA1 : {w | cubicalRadius (w - z) = 2 * K.ρc * r} ⊆ θ.A1
  hcollar : {w | K.ρc * r ≤ cubicalRadius (w - z) ∧ cubicalRadius (w - z) ≤ 2 * K.ρc * r} ⊆ θ.K
  hdisj : Disjoint θ.A0 θ.A1
  hEl : θ.base.El = t18o3_CodeClassR z r (c r) K.ρc K.Hm K.αm K.βm K.ℓm K.ℓp
  ha : θ.base.a = K.a' * c r
  hb : θ.base.b = K.b' * c r
  hA : θ.base.A = K.A' * c r
  hrI : θ.base.rInactive = ENNReal.ofReal (K.rI * c r)
  hrG : θ.base.rGeneral = ENNReal.ofReal (K.rG * c r)

/-- Copy of `T18ArmEnvC5` (QAUDIT-9 §I3). -/
def t18o3_ArmEnvC5 (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (K : t18o3_C5Consts)
    (Kc : Set (Space p.d)) (z : Space p.d) (r : ℝ) (h : Distribution p.d) : Prop :=
  let col := {w : Space p.d | K.ρc * r ≤ cubicalRadius (w - z) ∧
    cubicalRadius (w - z) ≤ 2 * K.ρc * r}
  (∀ (γ : C(unitInterval, Space p.d)) (L : ℝ), (∀ t, γ t ∈ col) →
      T18UnitSpeedGeodesic (D (t18wlRec r z h)).toExtMetric γ L →
      T18PDc3bModulus K.Hm K.αm K.βm (t18o3_Rescale z r (c r) (γ, L))) ∧
  (∀ a b : Space p.d, cubicalRadius (a - z) = K.ρc * r → cubicalRadius (b - z) = 2 * K.ρc * r →
      ENNReal.ofReal (K.ℓm * c r) ≤ (D (t18wlRec r z h)).toExtMetric (a, b)) ∧
  (∀ a ∈ col, ∀ b ∈ col,
      (D (t18wlRec r z h)).toExtMetric.weightedDistOn (fun _ => 1) Kc (a, b) ≤
        ENNReal.ofReal (K.ℓp * c r))

/-- Copy of `t18WorkR5` (QAUDIT-9 §I3). -/
def t18o3_WorkR5 (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (aH : ℝ) (K : t18o3_C5Consts)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (h : Distribution p.d) (z : Space p.d) (j : ℤ) :
    Prop :=
  (∃ k, h ∈ t18pdc3bEvent D E ((64 : ℝ) ^ (j + 1)) z (Θ z (j + 1) k) ∧
        t18o3_ArmEnvC5 p D c K (Θ z (j + 1) k).K z ((64 : ℝ) ^ (j + 1)) h) ∧
  MiddleShellLowerCrossing (D h).toExtMetric z ((64 : ℝ) ^ (j + 1))
    (aH * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z h)

/-- **The O3 target as typed in QAUDIT-9 §I10** (as a `Prop`, on the copies). FALSE as typed:
see §B and the report. -/
def T18O3Target (p : Parameters) : Prop :=
  ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ) (aH : ℝ) (K : t18o3_C5Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d),
      (∀ z J k, t18o3_C5Ctr p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f
        (Θ z J k).base.U (Θ z J k).base.c1) →
      T18PDbWorkingLocality p (K.a_f / 128) 128 (t18o3_WorkR5 p D E c aH K Θ)

/-! ## §B. The probe: the crossing clause's outer level lies outside every admissible domain -/

/-- **Defect 1, deterministic part.** `T18PDbWorkingLocality p a 128` forces the domain
`V z j ⊆ ann z (a·64^j) (128·64^j)` (Euclidean, open). The outer level of `t18WorkR5`'s crossing
clause at level `j` is the cubical sphere `ρ(w − z) = 2·64^{j+1} = 128·64^j`; its points have
Euclidean norm `≥ 128·64^j`, so none of them lies in that annulus. -/
theorem t18o3_outerLevel_not_mem_ann {d : ℕ} (z w : Space d) (j : ℤ) (a : ℝ)
    (hw : cubicalRadius (w - z) = 2 * (64 : ℝ) ^ (j + 1)) :
    w ∉ ann z (a * (64 : ℝ) ^ j) (128 * (64 : ℝ) ^ j) := by
  rintro ⟨-, h2⟩
  have h1 := cubicalRadius_le_norm (w - z)
  have h64 : (64 : ℝ) ^ (j + 1) = 64 * (64 : ℝ) ^ j := by
    rw [zpow_add_one₀ (by norm_num : (64 : ℝ) ≠ 0)]; ring
  rw [hw, h64] at h1
  linarith

/-- Hence every admissible domain misses the whole outer level. -/
theorem t18o3_outerLevel_disjoint {d : ℕ} (z : Space d) (j : ℤ) (a : ℝ) {V : Set (Space d)}
    (hV : V ⊆ ann z (a * (64 : ℝ) ^ j) (128 * (64 : ℝ) ^ j)) :
    Disjoint V {w | cubicalRadius (w - z) = 2 * (64 : ℝ) ^ (j + 1)} :=
  Set.disjoint_left.2 fun w hwV hw => t18o3_outerLevel_not_mem_ann z w j a hw (hV hwV)


/-! ## §C. The repaired obligation O3′ (proved)

Two repairs, both forced by locality:
* **domain**: `b := 64 (4√d + 1)` (the crossing clause reads the closed cubical shell
  `r ≤ ρ(· − z) ≤ 2r`, `r = 64^{j+1}`, which reaches Euclidean radius `2√d r`; the band
  `[a_f r, b_f r]` reaches `√d b_f r`); `a := a_f/128` is kept. The domain is
  `V z j := ann z (a_f r/2) ((4√d+1) r)`.
* **clause (i)**: the moduli are asked of the constant-speed geodesic codes of the arm metric
  `D[band]` of the label's closed band (`t18o3_ArmModClause`), a function of the recentred field on
  any open set containing the band; clauses (ii) and (iii) are §I3's verbatim. -/

section Geometry

variable {d : ℕ}

/-- The closed cubical annulus `{a ≤ ρ(· − z) ≤ b}`. -/
def t18o3_cubAnn (z : Space d) (a b : ℝ) : Set (Space d) :=
  {w | a ≤ cubicalRadius (w - z) ∧ cubicalRadius (w - z) ≤ b}

theorem t18o3_continuous_cr (z : Space d) : Continuous (fun x : Space d => cubicalRadius (x - z)) :=
  i11_cubicalRadius_continuous.comp (continuous_id.sub continuous_const)

theorem t18o3_isClosed_cubAnn (z : Space d) (a b : ℝ) : IsClosed (t18o3_cubAnn z a b) :=
  (isClosed_le continuous_const (t18o3_continuous_cr z)).inter
    (isClosed_le (t18o3_continuous_cr z) continuous_const)

theorem t18o3_isCompact_cubAnn (z : Space d) (a b : ℝ) : IsCompact (t18o3_cubAnn z a b) := by
  refine (isCompact_closedBall z (Real.sqrt d * |b|)).of_isClosed_subset
    (t18o3_isClosed_cubAnn z a b) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (norm_le_sqrt_mul_cubicalRadius _).trans
    (mul_le_mul_of_nonneg_left (hx.2.trans (le_abs_self b)) (Real.sqrt_nonneg _))

theorem t18o3_cubAnn_subset_ann (z : Space d) {a b α β : ℝ} (hα : α < a)
    (hβ : Real.sqrt d * b < β) : t18o3_cubAnn z a b ⊆ ann z α β := by
  intro x hx
  refine ⟨lt_of_lt_of_le hα (hx.1.trans (cubicalRadius_le_norm _)), ?_⟩
  calc ‖x - z‖ ≤ Real.sqrt d * cubicalRadius (x - z) := norm_le_sqrt_mul_cubicalRadius _
    _ ≤ Real.sqrt d * b := mul_le_mul_of_nonneg_left hx.2 (Real.sqrt_nonneg _)
    _ < β := hβ

/-- The compact set of point pairs on two cubical levels. -/
theorem t18o3_isCompact_levelPairs (z : Space d) (ρ₁ ρ₂ : ℝ) :
    IsCompact {k : Space d × Space d |
      cubicalRadius (k.1 - z) = ρ₁ ∧ cubicalRadius (k.2 - z) = ρ₂} := by
  refine ((t18o3_isCompact_cubAnn z ρ₁ ρ₁).prod (t18o3_isCompact_cubAnn z ρ₂ ρ₂)).of_isClosed_subset
    (((isClosed_eq ((t18o3_continuous_cr z).comp continuous_fst) continuous_const)).inter
      (isClosed_eq ((t18o3_continuous_cr z).comp continuous_snd) continuous_const)) ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  exact ⟨⟨hx.ge, hx.le⟩, ⟨hy.ge, hy.le⟩⟩

theorem t18o3_ann_mono (z : Space d) {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    ann z a b ⊆ ann z a' b' :=
  fun _ hx => ⟨lt_of_le_of_lt ha hx.1, lt_of_lt_of_le hx.2 hb⟩

/-- **The repaired domain** at the label `(z, r)`: `ann z (a_f r/2) ((4√d+1) r)`. -/
def t18o3_V (af : ℝ) (z : Space d) (r : ℝ) : TopologicalSpace.Opens (Space d) :=
  ⟨ann z (af * r / 2) ((4 * Real.sqrt d + 1) * r), isOpen_ann z _ _⟩

end Geometry

/-- The label's closed band `{a_f r ≤ ρ(· − z) ≤ b_f r}` (the set of the contract's `band`). -/
def t18o3_band {d : ℕ} (K : t18o3_C5Consts) (z : Space d) (r : ℝ) : Set (Space d) :=
  t18o3_cubAnn z (K.a_f * r) (K.b_f * r)

theorem t18o3_af_lt_one (K : t18o3_C5Consts) : K.a_f < 1 := by
  have := K.h_band; have := K.h_af; linarith

theorem t18o3_band_subset_V {d : ℕ} (K : t18o3_C5Consts) (z : Space d) {r : ℝ} (hr : 0 < r) :
    t18o3_band K z r ⊆ (t18o3_V K.a_f z r : Set (Space d)) := by
  refine t18o3_cubAnn_subset_ann z ?_ ?_
  · have := K.h_af; nlinarith
  · have hs := Real.sqrt_nonneg (d : ℝ)
    have hb := K.h_band.2.2
    have hb0 : 0 < K.b_f := by have := K.h_band; have := K.h_af; linarith
    nlinarith [mul_nonneg hs (sub_nonneg.2 hb.le), mul_pos hr hb0, mul_nonneg hs hr.le,
      mul_nonneg (mul_nonneg hs (sub_nonneg.2 hb.le)) hr.le]

theorem t18o3_shell_subset_V {d : ℕ} (K : t18o3_C5Consts) (z : Space d) {r : ℝ} (hr : 0 < r) :
    e24MiddleShell z r ⊆ (t18o3_V K.a_f z r : Set (Space d)) := by
  have h := t18o3_cubAnn_subset_ann (d := d) z (a := r) (b := 2 * r)
    (α := K.a_f * r / 2) (β := (4 * Real.sqrt d + 1) * r) ?_ ?_
  · exact h
  · have := t18o3_af_lt_one K; nlinarith
  · have hs := Real.sqrt_nonneg (d : ℝ)
    nlinarith [mul_nonneg hs hr.le]

theorem t18o3_collar_subset_band {d : ℕ} (K : t18o3_C5Consts) (z : Space d) {r : ℝ} (hr : 0 < r) :
    e24MiddleShell z (K.ρc * r) ⊆ t18o3_band K z r := by
  intro x hx
  have h1 := K.h_band.1
  have h2 := K.h_band.2.1
  refine ⟨le_trans ?_ hx.1, le_trans hx.2 ?_⟩
  · nlinarith
  · nlinarith

/-! ### Clause (i) in local form, the repaired environment and working predicate -/

/-- **Clause (i), local form (i-L).** Every constant-speed geodesic code of the arm metric `δ`
(clock `ℓ = code.2 > 0`, `δ(P s, P t) ≤ ℓ|t − s|` and `δ(P 0, P 1) ≥ ℓ`) whose curve stays in the
closed collar `{ρc r ≤ ρ(· − z) ≤ 2ρc r}` has the (13.16) moduli in the label's unit. Used with
`δ := D[band]` (`t18pdc3bArmMetric … (t18o3_band K z r)`). -/
def t18o3_ArmModClause {d : ℕ} (K : t18o3_C5Consts) (z : Space d) (r u : ℝ)
    (δ : Space d → Space d → ℝ≥0∞) : Prop :=
  ∀ code : S17.ArmCode (Space d),
    (∀ t, code.1 t ∈ t18o3_cubAnn z (K.ρc * r) (2 * K.ρc * r)) → 0 < code.2 →
    Appendix.MetricSpeedBound δ (IccExtend zero_le_one code.1) code.2.toNNReal 0 1 →
    ENNReal.ofReal code.2 ≤ δ (code.1 0) (code.1 1) →
    T18PDc3bModulus K.Hm K.αm K.βm (t18o3_Rescale z r u code)

/-- §I3's clause (ii), verbatim. -/
def t18o3_clauseII (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (K : t18o3_C5Consts)
    (z : Space p.d) (r : ℝ) (h : Distribution p.d) : Prop :=
  ∀ a b : Space p.d, cubicalRadius (a - z) = K.ρc * r → cubicalRadius (b - z) = 2 * K.ρc * r →
    ENNReal.ofReal (K.ℓm * c r) ≤ (D (t18wlRec r z h)).toExtMetric (a, b)

/-- §I3's clause (iii), verbatim. -/
def t18o3_clauseIII (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (K : t18o3_C5Consts)
    (Kc : Set (Space p.d)) (z : Space p.d) (r : ℝ) (h : Distribution p.d) : Prop :=
  ∀ a ∈ t18o3_cubAnn z (K.ρc * r) (2 * K.ρc * r), ∀ b ∈ t18o3_cubAnn z (K.ρc * r) (2 * K.ρc * r),
    (D (t18wlRec r z h)).toExtMetric.weightedDistOn (fun _ => 1) Kc (a, b) ≤
      ENNReal.ofReal (K.ℓp * c r)

/-- §I3's environment is clause (i) together with the two clauses kept verbatim. -/
theorem t18o3_ArmEnvC5_iff (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (K : t18o3_C5Consts)
    (Kc : Set (Space p.d)) (z : Space p.d) (r : ℝ) (h : Distribution p.d) :
    t18o3_ArmEnvC5 p D c K Kc z r h ↔
      (∀ (γ : C(unitInterval, Space p.d)) (L : ℝ), (∀ t, γ t ∈ t18o3_cubAnn z (K.ρc * r) (2 * K.ρc * r)) →
        T18UnitSpeedGeodesic (D (t18wlRec r z h)).toExtMetric γ L →
        T18PDc3bModulus K.Hm K.αm K.βm (t18o3_Rescale z r (c r) (γ, L))) ∧
      t18o3_clauseII p D c K z r h ∧ t18o3_clauseIII p D c K Kc z r h :=
  Iff.rfl

/-- **The repaired arm environment**: (i-L) for `D[band]`, and §I3's (ii), (iii). -/
def t18o3_ArmEnvL (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (K : t18o3_C5Consts)
    (Kc : Set (Space p.d)) (z : Space p.d) (r : ℝ) (h : Distribution p.d) : Prop :=
  t18o3_ArmModClause K z r (c r) (t18pdc3bArmMetric D r z (t18o3_band K z r) h) ∧
    t18o3_clauseII p D c K z r h ∧ t18o3_clauseIII p D c K Kc z r h

/-- **The repaired working predicate** (`t18WorkR5` with `T18ArmEnvC5` replaced by
`t18o3_ArmEnvL`). -/
def t18o3_WorkR5L (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (aH : ℝ) (K : t18o3_C5Consts)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (h : Distribution p.d) (z : Space p.d) (j : ℤ) :
    Prop :=
  (∃ k, h ∈ t18pdc3bEvent D E ((64 : ℝ) ^ (j + 1)) z (Θ z (j + 1) k) ∧
        t18o3_ArmEnvL p D c K (Θ z (j + 1) k).K z ((64 : ℝ) ^ (j + 1)) h) ∧
  MiddleShellLowerCrossing (D h).toExtMetric z ((64 : ℝ) ^ (j + 1))
    (aH * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z h)


/-! ### Deterministic helpers -/

/-- A constant scaling of a length metric is a length metric. -/
theorem t18o3_isLength_scale {α : Type*} (A : ExtMetric α) (c : ℝ) (hc : 0 < c)
    (hA : A.IsLength) : (A.scale c hc).IsLength := by
  intro x y
  have hi : ∀ B : ExtMetric α, B.pt '' univ = univ := fun B => by
    ext w; exact ⟨fun _ => mem_univ w, fun _ => ⟨B.val w, mem_univ _, rfl⟩⟩
  have h := A.internal_scale c hc univ (⟨x, mem_univ x⟩, ⟨y, mem_univ y⟩)
  simp only [ExtMetric.internal, hi] at h
  rw [h, hA x y]
  rfl

theorem t18o3_norm_rescale {d : ℕ} (z x y : Space d) (r : ℝ) :
    ‖r⁻¹ • (x - z) - r⁻¹ • (y - z)‖ = |r|⁻¹ * ‖x - y‖ := by
  rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_inv]

/-- The rescaled modulus class of one code is closed (`0 ≤ β`). -/
theorem t18o3_isClosed_modulusR {d : ℕ} (H α β : ℝ) (hβ : 0 ≤ β) (z : Space d) (r u : ℝ) :
    IsClosed {c : S17.ArmCode (Space d) | T18PDc3bModulus H α β (t18o3_Rescale z r u c)} := by
  have : {c : S17.ArmCode (Space d) | T18PDc3bModulus H α β (t18o3_Rescale z r u c)} =
      ⋂ s : unitInterval, ⋂ t : unitInterval,
        ({c : S17.ArmCode (Space d) | |r|⁻¹ * ‖c.1 t - c.1 s‖ ≤ H * |(t : ℝ) - s| ^ α} ∩
          {c : S17.ArmCode (Space d) |
            c.2 / u * |(t : ℝ) - s| ≤ H * (|r|⁻¹ * ‖c.1 t - c.1 s‖) ^ β}) := by
    ext c
    simp only [mem_ofPred_eq, mem_iInter, mem_inter_iff, T18PDc3bModulus, t18o3_Rescale,
      ContinuousMap.coe_mk, t18o3_norm_rescale]
  rw [this]
  refine isClosed_iInter fun s => isClosed_iInter fun t => IsClosed.inter ?_ ?_
  all_goals
    have h0 : Continuous fun c : S17.ArmCode (Space d) => ‖c.1 t - c.1 s‖ :=
      ((continuous_eval_const t).comp continuous_fst).sub
        ((continuous_eval_const s).comp continuous_fst) |>.norm
    have hc : Continuous fun c : S17.ArmCode (Space d) => |r|⁻¹ * ‖c.1 t - c.1 s‖ :=
      continuous_const.mul h0
  · exact isClosed_le hc continuous_const
  · exact isClosed_le ((continuous_snd.div_const u).mul continuous_const)
      (continuous_const.mul (hc.rpow_const fun _ => Or.inr hβ))

/-- Clause (ii) is a middle-shell lower crossing at radius `ρc r`. -/
theorem t18o3_clauseII_iff (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (K : t18o3_C5Consts)
    (z : Space p.d) (r : ℝ) (h : Distribution p.d) :
    t18o3_clauseII p D c K z r h ↔
      MiddleShellLowerCrossing (D (t18wlRec r z h)).toExtMetric z (K.ρc * r) (K.ℓm * c r) := by
  unfold t18o3_clauseII MiddleShellLowerCrossing
  simp only [mul_assoc]

/-- A middle-shell lower crossing is a function of the internal metric on any set containing the
closed shell (length metrics with continuous identity). -/
theorem t18o3_mslc_congr {d : ℕ} {A A' : ExtMetric (Space d)} (hL : A.IsLength)
    (hL' : A'.IsLength) (hv : Continuous A.val) (hv' : Continuous A'.val) (z : Space d) {ρ : ℝ}
    (hρ : 0 < ρ) {W : Set (Space d)} (hW : e24MiddleShell z ρ ⊆ W) (hS : E24SameInternal A A' W)
    (t : ℝ) : MiddleShellLowerCrossing A z ρ t ↔ MiddleShellLowerCrossing A' z ρ t := by
  rw [e24_crossing_iff_internal A hL hv z hρ hW t, e24_crossing_iff_internal A' hL' hv' z hρ hW t]
  refine forall_congr' fun x => forall_congr' fun y => imp_congr_right fun hx =>
    imp_congr_right fun hy => ?_
  have hxW : x ∈ W := hW ⟨hx.ge, by rw [hx]; linarith⟩
  have hyW : y ∈ W := hW ⟨by rw [hy]; linarith, hy.le⟩
  rw [hS x hxW y hyW]

/-- The crossing clause in the raw unit is the crossing of the recentred metric in the
deterministic unit (constant-shift Weyl scaling). -/
theorem t18o3_cross_iff_rec (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (z : Space p.d)
    (r m : ℝ) (h : Distribution p.d)
    (hAs : ∀ κ : ℝ, (D (addConst h κ)).toExtMetric =
      (D h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _)) :
    MiddleShellLowerCrossing (D h).toExtMetric z r (m * i11RawUnit p c r z h) ↔
      MiddleShellLowerCrossing (D (t18wlRec r z h)).toExtMetric z r (m * c r) := by
  have e := e24_crossingEvent_iff_recentered p D c z r m h hAs
  simp only [e24CrossingEvent, mem_ofPred_eq, i11Metric] at e
  exact not_iff_not.mp e

/-! ### Measurability of the clauses -/

section Meas

variable (p : Parameters)

theorem t18o3_measurable_rec (r : ℝ) (z : Space p.d) :
    Measurable (t18wlRec r z : Distribution p.d → Distribution p.d) :=
  ((i11_isNormalizedLGF_id p).1.addConst (measurable_sphereAvg_left r z).neg).measurable

/-- The recentred rule is a measurable metric-valued map. -/
theorem t18o3_measurable_recRule {D : Rule p} (hB : BorelRule D) (r : ℝ) (z : Space p.d) :
    Measurable (fun h : Distribution p.d => D (t18wlRec r z h)) := by
  have h1 := s18_measurable_rule hB
  have h2 := h1.comp (t18o3_measurable_rec p r z)
  exact h2

attribute [local instance] epigraphBorel in
/-- A two-level crossing bound for the recentred metric is a Borel event. -/
theorem t18o3_measurableSet_recLevels {D : Rule p} (hB : BorelRule D) (r : ℝ) (z : Space p.d)
    (ρ₁ ρ₂ t : ℝ) :
    MeasurableSet {h : Distribution p.d | ∀ a b : Space p.d, cubicalRadius (a - z) = ρ₁ →
      cubicalRadius (b - z) = ρ₂ → ENNReal.ofReal t ≤ (D (t18wlRec r z h)).toExtMetric (a, b)} := by
  set T := {k : Space p.d × Space p.d |
    cubicalRadius (k.1 - z) = ρ₁ ∧ cubicalRadius (k.2 - z) = ρ₂} with hT
  have hTc : IsCompact T := t18o3_isCompact_levelPairs z ρ₁ ρ₂
  have hB' : Measurable (fun h => epi (D (t18wlRec r z h))) := by
    have h1 := hB.comp (t18o3_measurable_rec p r z)
    exact h1
  have heq : {h : Distribution p.d | ∀ a b : Space p.d, cubicalRadius (a - z) = ρ₁ →
      cubicalRadius (b - z) = ρ₂ → ENNReal.ofReal t ≤ (D (t18wlRec r z h)).toExtMetric (a, b)}ᶜ =
      ⋃ q : ℚ, ((fun h => epi (D (t18wlRec r z h))) ⁻¹'
        (Appendix.EpigraphFun.miss T (ENNReal.ofReal q))ᶜ) ∩
          {_h : Distribution p.d | ENNReal.ofReal q < ENNReal.ofReal t} := by
    ext h
    simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage,
      Appendix.EpigraphFun.miss, not_forall, not_le, not_lt]
    constructor
    · rintro ⟨x, y, hx, hy, hlt⟩
      obtain ⟨q, -, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hlt
      exact ⟨q, ⟨(x, y), ⟨hx, hy⟩, hq1.le⟩, hq2⟩
    · rintro ⟨q, ⟨k, ⟨hk1, hk2⟩, hkq⟩, hq⟩
      exact ⟨k.1, k.2, hk1, hk2, lt_of_le_of_lt hkq hq⟩
  have hc : MeasurableSet {h : Distribution p.d | ∀ a b : Space p.d, cubicalRadius (a - z) = ρ₁ →
      cubicalRadius (b - z) = ρ₂ → ENNReal.ofReal t ≤ (D (t18wlRec r z h)).toExtMetric (a, b)}ᶜ := by
    rw [heq]
    exact MeasurableSet.iUnion fun q =>
      (hB' (Appendix.EpigraphFun.isOpen_miss hTc _).measurableSet).compl.inter
        (measurableSet_lt measurable_const measurable_const)
  simpa using hc.compl

/-- Clause (ii) is a Borel event. -/
theorem t18o3_measurableSet_clauseII {D : Rule p} (hB : BorelRule D) (c : ℝ → ℝ)
    (K : t18o3_C5Consts) (z : Space p.d) (r : ℝ) :
    MeasurableSet {h | t18o3_clauseII p D c K z r h} :=
  t18o3_measurableSet_recLevels p hB r z _ _ _

/-- The crossing clause of the working predicate is a Borel event. -/
theorem t18o3_measurableSet_cross {D : Rule p} (hB : BorelRule D) (c : ℝ → ℝ) (z : Space p.d)
    (r m : ℝ) :
    MeasurableSet {h : Distribution p.d |
      MiddleShellLowerCrossing (D h).toExtMetric z r (m * i11RawUnit p c r z h)} := by
  have := (e24_crossingEvent_measurable p hB c z r m).compl
  convert this using 1
  ext h
  simp only [e24CrossingEvent, mem_compl_iff, mem_ofPred_eq, not_not, i11Metric]

/-- Clause (iii) is a null-measurable event (projection of a Borel set, Lemma A.8). -/
theorem t18o3_nullMeasurable_clauseIII {D : Rule p} (hB : BorelRule D) (c : ℝ → ℝ)
    (K : t18o3_C5Consts) {Kc : Set (Space p.d)} (hKc : IsCompact Kc) (z : Space p.d) (r : ℝ) :
    NullMeasurableSet {h | t18o3_clauseIII p D c K Kc z r h} (i11Law p) := by
  set col := t18o3_cubAnn z (K.ρc * r) (2 * K.ρc * r) with hcol
  have hcolm : MeasurableSet col := (t18o3_isClosed_cubAnn z _ _).measurableSet
  have hDm : Measurable (fun h : Distribution p.d => D (t18wlRec r z h)) :=
    t18o3_measurable_recRule p hB r z
  set S := {q : Distribution p.d × (Space p.d × Space p.d) | q.2.1 ∈ col ∧ q.2.2 ∈ col ∧
    ENNReal.ofReal (K.ℓp * c r) < Appendix.constrainedSpeedInf
      (fun u v => (D (t18wlRec r z q.1)).toExtMetric (u, v)) Kc q.2.1 q.2.2} with hS
  have hSm : MeasurableSet S := by
    have hm : Measurable (fun q : Distribution p.d × (Space p.d × Space p.d) =>
        Appendix.constrainedSpeedInf (fun u v => (D (t18wlRec r z q.1)).toExtMetric (u, v))
          Kc q.2.1 q.2.2) := by
      have h1 : Measurable ((fun h : Distribution p.d => D (t18wlRec r z h)) ∘
          (Prod.fst : Distribution p.d × (Space p.d × Space p.d) → Distribution p.d)) :=
        hDm.comp measurable_fst
      have h2 := h1.prodMk measurable_snd
      have h3 := (t18d1r4_measurable_csi (d := p.d) hKc).comp h2
      exact h3
    exact (hcolm.preimage measurable_snd.fst).inter ((hcolm.preimage measurable_snd.snd).inter
      (measurableSet_lt measurable_const hm))
  have hU := LQGMetric.UMeasurableSet.setOf_exists hSm
  have heq : {h | t18o3_clauseIII p D c K Kc z r h} = {h | ∃ ab, (h, ab) ∈ S}ᶜ := by
    ext h
    simp only [t18o3_clauseIII, mem_ofPred_eq, mem_compl_iff, hS, not_exists, not_and, not_lt,
      t18d1r4_weightedDistOn_one_eq_csi, ← hcol, Prod.forall]
    exact ⟨fun H a b ha hb => H a ha b hb, fun H a ha b hb => H a b ha hb⟩
  rw [heq]
  exact hU.compl.nullMeasurableSet _

/-- Clause (i-L) for `D[band]` is a null-measurable event (projection over codes, Lemma A.8). -/
theorem t18o3_nullMeasurable_armMod {D : Rule p} (hB : BorelRule D) (K : t18o3_C5Consts)
    (z : Space p.d) (r u : ℝ) :
    NullMeasurableSet {h | t18o3_ArmModClause K z r u (t18pdc3bArmMetric D r z (t18o3_band K z r) h)}
      (i11Law p) := by
  have : PolishSpace C(unitInterval, Space p.d) :=
    LQGMetric.polishSpace_continuousMap unitInterval (Space p.d)
  set Dm : Distribution p.d → LSCMetric (Space p.d) := fun h => D (t18wlRec r z h) with hDmdef
  have hDm : Measurable Dm := t18o3_measurable_recRule p hB r z
  have hK : IsCompact (t18o3_band K z r) := t18o3_isCompact_cubAnn _ _ _
  set col := t18o3_cubAnn z (K.ρc * r) (2 * K.ρc * r) with hcol
  have hcolC : IsClosed {c : C(unitInterval, Space p.d) | ∀ t, c t ∈ col} := by
    have : {c : C(unitInterval, Space p.d) | ∀ t, c t ∈ col} = ⋂ t, {c | c t ∈ col} := by
      ext c; simp only [mem_ofPred_eq, mem_iInter]
    rw [this]
    exact isClosed_iInter fun t => (t18o3_isClosed_cubAnn z _ _).preimage (continuous_eval_const t)
  have harm := t18d1r4_measurableSet_arm Dm hDm hK MeasurableSet.univ MeasurableSet.univ
  have hcsi : Measurable (fun q : Distribution p.d × S17.ArmCode (Space p.d) =>
      t18d1r4ArmOf Dm (t18o3_band K z r) q.1 (q.2.1 0) (q.2.1 1)) := by
    have h0 : Measurable (fun q : Distribution p.d × S17.ArmCode (Space p.d) => q.2.1 0) :=
      (continuous_eval_const 0).measurable.comp measurable_snd.fst
    have h1 : Measurable (fun q : Distribution p.d × S17.ArmCode (Space p.d) => q.2.1 1) :=
      (continuous_eval_const 1).measurable.comp measurable_snd.fst
    have h2 : Measurable (Dm ∘
        (Prod.fst : Distribution p.d × S17.ArmCode (Space p.d) → Distribution p.d)) :=
      hDm.comp measurable_fst
    have h3 := h2.prodMk (h0.prodMk h1)
    have h4 := (t18d1r4_measurable_csi (d := p.d) hK).comp h3
    exact h4
  set S := {q : Distribution p.d × S17.ArmCode (Space p.d) | (∀ t, q.2.1 t ∈ col) ∧
    0 < q.2.2 ∧ T18PDc3bArm (t18d1r4ArmOf Dm (t18o3_band K z r) q.1) univ univ q.2 ∧
    ENNReal.ofReal q.2.2 ≤ t18d1r4ArmOf Dm (t18o3_band K z r) q.1 (q.2.1 0) (q.2.1 1) ∧
    ¬ T18PDc3bModulus K.Hm K.αm K.βm (t18o3_Rescale z r u q.2)} with hS
  have hSm : MeasurableSet S := by
    refine (hcolC.measurableSet.preimage measurable_snd.fst).inter
      ((measurableSet_lt measurable_const measurable_snd.snd).inter (harm.inter
        ((measurableSet_le (ENNReal.measurable_ofReal.comp measurable_snd.snd) hcsi).inter ?_)))
    exact ((t18o3_isClosed_modulusR K.Hm K.αm K.βm K.h_mod.2.2.2.le z r u).measurableSet.compl).preimage
      measurable_snd
  have hU := LQGMetric.UMeasurableSet.setOf_exists hSm
  have heq : {h | t18o3_ArmModClause K z r u (t18pdc3bArmMetric D r z (t18o3_band K z r) h)} =
      {h | ∃ code, (h, code) ∈ S}ᶜ := by
    ext h
    simp only [mem_ofPred_eq, mem_compl_iff, hS, not_exists, not_and, not_not, T18PDc3bArm,
      mem_univ, true_and, t18o3_ArmModClause, t18d1r4_armMetric_eq_csi, t18d1r4ArmOf, hDmdef,
      ← hcol]
    exact Iff.rfl
  rw [heq]
  exact hU.compl.nullMeasurableSet _

end Meas


/-! ### The locality theorem -/

/-- **O3′ (the repaired O3), proved.** For `PreStrong` rules with a.s. bounded metric balls and
contract-satisfying label data, the repaired working predicate is local on the label's domain:
`V z j = ann z (a_f 64^{j+1}/2) ((4√d+1) 64^{j+1})`, recentred on `∂B(z, 64^{j+1})`, inside
`ann z (a 64^j) (b 64^j)` with `a = a_f/128`, `b = 64 (4√d + 1)`; one conull set of good fields
for all labels. Ingredients: T18-WL's good set (`t18wl_rule_good`), R4-a's event congruence
(`t18wl_localWorkingEvent_congr`, `t18pdc3bR4_eligible_congr`), the arm/constraint metric
congruence (`t18wl_weightedDistOn_eq`), the crossing-as-internal-crossing lemma
(`e24_crossing_iff_internal`), constant-shift Weyl scaling (`s18b2_addConst_eq_scale`). -/
theorem t18o3_WorkR5L_locality (p : Parameters) {D E : Rule p} (hDpre : PreStrong p D)
    (hEpre : PreStrong p E) (hBD : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric)
    (hBE : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric)
    (c : ℝ → ℝ) (aH : ℝ) (K : t18o3_C5Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (hΘ : ∀ z J k, t18o3_C5Ctr p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f
      (Θ z J k).base.U (Θ z J k).base.c1) :
    T18PDbWorkingLocality p (K.a_f / 128) (64 * (4 * Real.sqrt p.d + 1))
      (t18o3_WorkR5L p D E c aH K Θ) := by
  obtain ⟨GD, hGD, hvD, hfD⟩ := t18wl_rule_good p D hDpre hBD
  obtain ⟨GE, hGE, hvE, hfE⟩ := t18wl_rule_good p E hEpre hBE
  have hid := (i11_isNormalizedLGF_id p).1
  have hscale : ∀ᵐ h ∂i11Law p, ∀ κ : ℝ, (D (addConst h κ)).toExtMetric =
      (D h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _) := by
    filter_upwards [hDpre.weyl (i11Law p) id hid.isLGFPlusCont,
      hDpre.length (i11Law p) id hid.isLGFPlusCont] with h hW hL κ
    exact s18b2_addConst_eq_scale (fun g => (D g).toExtMetric) h (fun f x y => hW f x y) hL κ
  let Good : Distribution p.d → Prop := fun h => GD h ∧ GE h ∧
    (∀ κ : ℝ, (D (addConst h κ)).toExtMetric =
      (D h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _)) ∧
    (D h).toExtMetric.IsLength
  have hGood : ∀ᵐ h ∂i11Law p, Good h := by
    filter_upwards [hGD, hGE, hscale, hDpre.length (i11Law p) id hid.isLGFPlusCont]
      with h h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hLrec : ∀ h, Good h → ∀ r z, (D (t18wlRec r z h)).toExtMetric.IsLength := by
    intro h hg r z
    have e : (D (t18wlRec r z h)).toExtMetric = (D h).toExtMetric.scale
        (Real.exp (p.ξ.1 * -sphereAvg h r z)) (Real.exp_pos _) := hg.2.2.1 (-sphereAvg h r z)
    rw [e]
    exact t18o3_isLength_scale _ _ _ hg.2.2.2
  have hd : 2 ≤ p.d := i11_two_le_dim p
  have hs : 0 < Real.sqrt p.d := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < p.d))
  have h64 : ∀ j : ℤ, (64 : ℝ) ^ (j + 1) = 64 * (64 : ℝ) ^ j := fun j => by
    rw [zpow_add_one₀ (by norm_num : (64 : ℝ) ≠ 0)]; ring
  have hpos : ∀ j : ℤ, 0 < (64 : ℝ) ^ j := fun j => zpow_pos (by norm_num) j
  have haf := K.h_af
  have haf1 := t18o3_af_lt_one K
  have hρc : 0 < K.ρc := by have := K.h_band.1; linarith
  refine ⟨fun z j => t18o3_V K.a_f z ((64 : ℝ) ^ (j + 1)), fun _ j => (64 : ℝ) ^ (j + 1), Good,
    hGood, ?_, fun _ j => hpos (j + 1), ?_, ?_, ?_⟩
  · -- the domain lies in the annulus
    intro z j
    refine t18o3_ann_mono z ?_ ?_
    · rw [h64 j]; nlinarith [mul_pos haf (hpos j)]
    · exact le_of_eq (by rw [h64 j]; ring)
  · -- the recentring sphere lies in the annulus
    intro z j x hx
    simp only [Metric.mem_sphere, dist_eq_norm] at hx
    refine ⟨?_, ?_⟩
    · rw [hx, h64 j]; nlinarith [hpos j]
    · rw [hx, h64 j]; nlinarith [mul_pos hs (hpos j)]
  · -- null-measurability
    intro z j
    set r : ℝ := (64 : ℝ) ^ (j + 1) with hr
    have hset : {h | t18o3_WorkR5L p D E c aH K Θ h z j} =
        (⋃ k, t18pdc3bEvent D E r z (Θ z (j + 1) k) ∩
          ({h | t18o3_ArmModClause K z r (c r) (t18pdc3bArmMetric D r z (t18o3_band K z r) h)} ∩
            ({h | t18o3_clauseII p D c K z r h} ∩
              {h | t18o3_clauseIII p D c K (Θ z (j + 1) k).K z r h}))) ∩
        {h | MiddleShellLowerCrossing (D h).toExtMetric z r (aH * i11RawUnit p c r z h)} := by
      ext h
      simp only [t18o3_WorkR5L, t18o3_ArmEnvL, mem_ofPred_eq, mem_inter_iff, mem_iUnion]
      exact Iff.rfl
    rw [hset]
    refine NullMeasurableSet.inter (NullMeasurableSet.iUnion fun k => ?_)
      (t18o3_measurableSet_cross p hDpre.borel c z r aH).nullMeasurableSet
    have hθ := hΘ z (j + 1) k
    refine NullMeasurableSet.inter ?_ (NullMeasurableSet.inter
      (t18o3_nullMeasurable_armMod p hDpre.borel K z r (c r))
      (NullMeasurableSet.inter
        (t18o3_measurableSet_clauseII p hDpre.borel c K z r).nullMeasurableSet
        (t18o3_nullMeasurable_clauseIII p hDpre.borel c K hθ.armAdm.hK z r)))
    exact t18d1r4_nullMeasurable_event p D E hDpre.borel hEpre.borel (fun h => GD h ∧ GE h)
      (hGD.and hGE) r z (fun h hh => hvD h hh.1 r z) (fun h hh => hvE h hh.2 r z)
      (Θ z (j + 1) k) hθ.adm hθ.armAdm
  · -- fibre-constancy
    rintro z j h h' hg hg' hrec
    set r : ℝ := (64 : ℝ) ^ (j + 1) with hr
    have hr0 : 0 < r := hpos (j + 1)
    have hrec' : restrictTo (t18o3_V K.a_f z r) (t18wlRec r z h) =
        restrictTo (t18o3_V K.a_f z r) (t18wlRec r z h') := hrec
    have hbandV := t18o3_band_subset_V K z hr0
    have hshellV := t18o3_shell_subset_V K z hr0
    obtain ⟨F, hKF, hFV⟩ := t18wl_exists_FU
      ((t18o3_isCompact_cubAnn z (K.a_f * r) (K.b_f * r)).union
        (t18o3_isCompact_cubAnn z r (2 * r)))
      (t18o3_V K.a_f z r).isOpen (union_subset hbandV hshellV)
    have hsD := hfD h h' hg.1 hg'.1 _ r z hrec' F hFV
    have hsE := hfE h h' hg.2.1 hg'.2.1 _ r z hrec' F hFV
    have hbandW : t18o3_band K z r ⊆ t18wlFU F := fun x hx => hKF (Or.inl hx)
    have hshellW : e24MiddleShell z r ⊆ t18wlFU F := fun x hx => hKF (Or.inr hx)
    have hvh := hvD h hg.1 r z
    have hvh' := hvD h' hg'.1 r z
    have hcross : MiddleShellLowerCrossing (D h).toExtMetric z r (aH * i11RawUnit p c r z h) ↔
        MiddleShellLowerCrossing (D h').toExtMetric z r (aH * i11RawUnit p c r z h') := by
      rw [t18o3_cross_iff_rec p D c z r aH h hg.2.2.1,
        t18o3_cross_iff_rec p D c z r aH h' hg'.2.2.1]
      exact t18o3_mslc_congr (hLrec h hg r z) (hLrec h' hg' r z) hvh hvh' z hr0 hshellW hsD _
    have hδ : t18pdc3bArmMetric D r z (t18o3_band K z r) h =
        t18pdc3bArmMetric D r z (t18o3_band K z r) h' := by
      funext x y
      exact t18wl_weightedDistOn_eq hbandW hsD hvh hvh' continuous_const (fun _ => one_pos) (x, y)
    have hII : t18o3_clauseII p D c K z r h ↔ t18o3_clauseII p D c K z r h' := by
      rw [t18o3_clauseII_iff, t18o3_clauseII_iff]
      exact t18o3_mslc_congr (hLrec h hg r z) (hLrec h' hg' r z) hvh hvh' z (mul_pos hρc hr0)
        ((t18o3_collar_subset_band K z hr0).trans hbandW) hsD _
    have hk : ∀ k, (h ∈ t18pdc3bEvent D E r z (Θ z (j + 1) k) ∧
        t18o3_ArmEnvL p D c K (Θ z (j + 1) k).K z r h) ↔
        (h' ∈ t18pdc3bEvent D E r z (Θ z (j + 1) k) ∧
          t18o3_ArmEnvL p D c K (Θ z (j + 1) k).K z r h') := by
      intro k
      have hθ := hΘ z (j + 1) k
      have hsub : (Θ z (j + 1) k).base.B ∪ (Θ z (j + 1) k).base.Bt ∪ (Θ z (j + 1) k).base.Ui ⊆
          t18wlFU F := fun x hx => hbandW (hθ.band (subset_closure hx))
      have hKW : (Θ z (j + 1) k).K ⊆ t18wlFU F := fun x hx => hsub (Or.inl (Or.inl (hθ.hK hx)))
      have hev : h ∈ t18pdc3bEvent D E r z (Θ z (j + 1) k) ↔
          h' ∈ t18pdc3bEvent D E r z (Θ z (j + 1) k) :=
        t18wl_localWorkingEvent_congr (fun g => D (t18wlRec r z g)) (fun g => E (t18wlRec r z g))
          (Θ z (j + 1) k).base.w.continuous (Θ z (j + 1) k).base.w.pos (Θ z (j + 1) k).base.f
          (fun x hx => hsub (Or.inl (Or.inl hx)))
          (fun x hx => hsub (Or.inl (Or.inl (hθ.adm.hUB hx))))
          (fun x hx => hsub (Or.inl (Or.inr hx)))
          (fun x hx => hsub (Or.inr hx)) _ _ _ _ (Θ z (j + 1) k).base.buffers
          (fun k' x hx => hsub (Or.inl (Or.inl (hθ.adm.hbufB k' hx)))) _ _ _ _ hsD hsE
          hvh hvh' (hvE h hg.2.1 r z) (hvE h' hg'.2.1 r z)
          (fun q => t18pdc3bR4_eligible_congr D r z (Θ z (j + 1) k) hKW hsD hvh hvh' q)
      have hIII : t18o3_clauseIII p D c K (Θ z (j + 1) k).K z r h ↔
          t18o3_clauseIII p D c K (Θ z (j + 1) k).K z r h' := by
        have e : ∀ q, (D (t18wlRec r z h)).toExtMetric.weightedDistOn (fun _ => 1)
              (Θ z (j + 1) k).K q =
            (D (t18wlRec r z h')).toExtMetric.weightedDistOn (fun _ => 1) (Θ z (j + 1) k).K q :=
          fun q => t18wl_weightedDistOn_eq hKW hsD hvh hvh' continuous_const (fun _ => one_pos) q
        unfold t18o3_clauseIII
        simp only [e]
      unfold t18o3_ArmEnvL
      rw [hδ]
      exact and_congr hev (and_congr Iff.rfl (and_congr hII hIII))
    exact and_congr (exists_congr hk) hcross

/-! ### O3′ for canonical rules (bounded balls from `0 < Q`) -/

/-- **O3′ with the typed hypotheses plus `0 < Q p`**: canonical `PreStrong` rules have a.s.
bounded metric balls (`I13CanonicalBoundedBallsInput_holdsA` along the chain
`s09_uniformEstimates_holds → t08vu_stdCappedInput → s09_xferS11InputsA_holds`, as in
`T21R5W2G.lean`), so `t18o3_WorkR5L_locality` applies. -/
theorem t18o3_WorkR5L_locality_canonical (p : Parameters) (hQ : 0 < Q p) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (c : ℝ → ℝ) (aH : ℝ) (K : t18o3_C5Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (hΘ : ∀ z J k, t18o3_C5Ctr p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f
      (Θ z J k).base.U (Θ z J k).base.c1) :
    T18PDbWorkingLocality p (K.a_f / 128) (64 * (4 * Real.sqrt p.d + 1))
      (t18o3_WorkR5L p D E c aH K Θ) := by
  have hs := S11.t08vu_stdCappedInput hQ (s09_uniformEstimates_holds p hQ)
  have H := S01.s09_xferS11InputsA_holds p hQ hs
  exact t18o3_WorkR5L_locality p hDpre hEpre (I13CanonicalBoundedBallsInput_holdsA H D hD)
    (I13CanonicalBoundedBallsInput_holdsA H E hE) c aH K Θ hΘ

/-! ### The repair loses nothing: (i-L) implies §I3's clause (i) -/

/-- A unit-speed geodesic code `(γ, L)` is `L`-Lipschitz in its `[0,1]` parameter. -/
theorem t18o3_unitSpeedGeodesic_le {d : ℕ} (A : ExtMetric (Space d)) {γ : C(unitInterval, Space d)}
    {L : ℝ} (hg : T18UnitSpeedGeodesic A γ L) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    A (IccExtend zero_le_one γ s, IccExtend zero_le_one γ t) ≤ ENNReal.ofReal (L * |t - s|) := by
  obtain ⟨hL, hunit, -⟩ := hg
  have hs' : s * L ∈ Icc 0 L := ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have ht' : t * L ∈ Icc 0 L := ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have h := e24_unitSpeed_le A hunit hs' ht'
  have e1 : s * L / L = s := by field_simp
  have e2 : t * L / L = t := by field_simp
  simp only [e1, e2] at h
  rw [show t * L - s * L = L * (t - s) by ring, abs_mul, abs_of_pos hL] at h
  exact h

/-- The closed collar lies in the closed band. -/
theorem t18o3_collar_subset_band' {d : ℕ} (K : t18o3_C5Consts) (z : Space d) {r : ℝ}
    (hr : 0 < r) : t18o3_cubAnn z (K.ρc * r) (2 * K.ρc * r) ⊆ t18o3_band K z r := by
  intro x hx
  refine t18o3_collar_subset_band K z hr ⟨hx.1, ?_⟩
  have := hx.2
  linarith

/-- **(i-L) ⇒ (i).** A unit-speed geodesic of the recentred metric inside the collar is a
constant-speed geodesic code of `D[band]`: the speed bound by the sub-path `τ ↦ γ(s + τ(t − s))`
(in the collar, hence in the band), the endpoint bound by `D ≤ D[band]`. -/
theorem t18o3_armModClause_imp (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (K : t18o3_C5Consts)
    (z : Space p.d) {r : ℝ} (hr : 0 < r) (h : Distribution p.d)
    (H : t18o3_ArmModClause K z r (c r) (t18pdc3bArmMetric D r z (t18o3_band K z r) h)) :
    ∀ (γ : C(unitInterval, Space p.d)) (L : ℝ),
      (∀ t, γ t ∈ t18o3_cubAnn z (K.ρc * r) (2 * K.ρc * r)) →
      T18UnitSpeedGeodesic (D (t18wlRec r z h)).toExtMetric γ L →
      T18PDc3bModulus K.Hm K.αm K.βm (t18o3_Rescale z r (c r) (γ, L)) := by
  intro γ L hcol hg
  set A := (D (t18wlRec r z h)).toExtMetric with hA
  have hL : 0 < L := hg.1
  refine H (γ, L) hcol hL ?_ ?_
  · intro s hs t ht
    rw [t18d1r4_armMetric_eq_csi]
    show Appendix.constrainedSpeedInf (fun u v => A (u, v)) (t18o3_band K z r)
      (IccExtend zero_le_one γ s) (IccExtend zero_le_one γ t) ≤ _
    rw [Real.coe_toNNReal L hL.le, Real.dist_eq, abs_sub_comm]
    have hmem : ∀ τ : unitInterval, s + (τ : ℝ) * (t - s) ∈ Icc (0 : ℝ) 1 := by
      intro τ
      have h0 := τ.2.1
      have h1 := τ.2.2
      constructor <;> nlinarith [hs.1, hs.2, ht.1, ht.2]
    let P : unitInterval → t18o3_band K z r := fun τ =>
      ⟨IccExtend zero_le_one γ (s + (τ : ℝ) * (t - s)),
        t18o3_collar_subset_band' K z hr (hcol _)⟩
    have hP0 : ((P 0 : t18o3_band K z r) : Space p.d) = IccExtend zero_le_one γ s := by
      show IccExtend zero_le_one γ (s + ((0 : unitInterval) : ℝ) * (t - s)) = _
      simp
    have hP1 : ((P 1 : t18o3_band K z r) : Space p.d) = IccExtend zero_le_one γ t := by
      show IccExtend zero_le_one γ (s + ((1 : unitInterval) : ℝ) * (t - s)) = _
      congr 1
      simp
    have hspeed : ∀ a b : unitInterval, (fun u v => A (u, v)) (P a : Space p.d) (P b : Space p.d) ≤
        ((L * |t - s|).toNNReal : ℝ≥0∞) * edist a b := by
      intro a b
      have h1 := t18o3_unitSpeedGeodesic_le A hg (hmem a) (hmem b)
      refine h1.trans (le_of_eq ?_)
      have he : edist a b = ENNReal.ofReal |(b : ℝ) - a| := by
        rw [Subtype.edist_eq, edist_dist, Real.dist_eq, abs_sub_comm]
      rw [show s + (b : ℝ) * (t - s) - (s + (a : ℝ) * (t - s)) = ((b : ℝ) - a) * (t - s) by ring,
        abs_mul, show ((L * |t - s|).toNNReal : ℝ≥0∞) = ENNReal.ofReal (L * |t - s|) from rfl, he,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    exact (iInf_le_of_le (L * |t - s|).toNNReal <| iInf_le_of_le P <| iInf_le_of_le hP0 <|
      iInf_le_of_le hP1 <| iInf_le _ hspeed)
  · have h1 := t18pdc3bR4_dist_le_armMetric D r z (t18o3_band K z r) h (γ 0) (γ 1)
    rw [hg.2.2] at h1
    exact h1

/-- **The repaired environment implies §I3's environment.** -/
theorem t18o3_ArmEnvL_imp_ArmEnvC5 (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (K : t18o3_C5Consts)
    (Kc : Set (Space p.d)) (z : Space p.d) {r : ℝ} (hr : 0 < r) (h : Distribution p.d)
    (H : t18o3_ArmEnvL p D c K Kc z r h) : t18o3_ArmEnvC5 p D c K Kc z r h :=
  (t18o3_ArmEnvC5_iff p D c K Kc z r h).2
    ⟨t18o3_armModClause_imp p D c K z hr h H.1, H.2.1, H.2.2⟩

/-- **The repaired working predicate implies §I3's** (`t18o3_WorkR5L ⊆ t18o3_WorkR5`), so every
consumer of `t18WorkR5`'s clauses (O5, `t18WorkR5_pdc3bWork`) still applies. -/
theorem t18o3_WorkR5L_imp_WorkR5 (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (aH : ℝ)
    (K : t18o3_C5Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (h : Distribution p.d)
    (z : Space p.d) (j : ℤ) (hw : t18o3_WorkR5L p D E c aH K Θ h z j) :
    t18o3_WorkR5 p D E c aH K Θ h z j := by
  obtain ⟨⟨k, hk, hL⟩, hcross⟩ := hw
  exact ⟨⟨k, hk, t18o3_ArmEnvL_imp_ArmEnvC5 p D c _ _ z (zpow_pos (by norm_num) _) h hL⟩, hcross⟩

/-! ### O3′ with O2-F4's corrected environment `T18O2ArmEnvW`

O2-F4 (`S18/T18O2F4.lean`, 2453f3065) retypes the arm environment to the two lower-bound clauses in
the collar's internal metric (`T18O2ArmEnvW`): clause (iii) and the global clause (i) cannot hold with
high probability when singular points exist. The working predicate built on it is local on the same
domain. -/

/-- The same constants as `T18O2C5Consts` (both are verbatim copies of §I2's `T18C5Consts`). -/
def t18o3_toO2 (K : t18o3_C5Consts) : T18O2C5Consts :=
  ⟨K.a_f, K.b_f, K.ρc, K.Hm, K.αm, K.βm, K.ℓm, K.ℓp, K.a', K.b', K.A', K.rI, K.rG, K.Λ', K.wm,
    K.h_af, K.h_band, K.h_mod, K.h_clk, K.h_thr, K.h_span, K.h_wm⟩

/-- **The working predicate with O2-F4's environment**: `t18WorkR5` with `T18ArmEnvC5` replaced by
`T18O2ArmEnvW`. -/
def t18o3_WorkR5W (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (aH : ℝ) (K : t18o3_C5Consts)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (h : Distribution p.d) (z : Space p.d) (j : ℤ) :
    Prop :=
  (∃ k, h ∈ t18pdc3bEvent D E ((64 : ℝ) ^ (j + 1)) z (Θ z (j + 1) k) ∧
        T18O2ArmEnvW p D c (t18o3_toO2 K) z ((64 : ℝ) ^ (j + 1)) h) ∧
  MiddleShellLowerCrossing (D h).toExtMetric z ((64 : ℝ) ^ (j + 1))
    (aH * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z h)

section MeasW

variable (p : Parameters)

/-- A lower bound on the recentred `D[Kc]` over a Borel set of pairs is a null-measurable event
(projection of a Borel set, Lemma A.8). -/
theorem t18o3_nullMeasurable_csiLower {D : Rule p} (hB : BorelRule D) (r : ℝ) (z : Space p.d)
    {Kc : Set (Space p.d)} (hKc : IsCompact Kc) {P : Set (Space p.d × Space p.d)}
    (hP : MeasurableSet P) {g : Space p.d × Space p.d → ℝ≥0∞} (hg : Measurable g) :
    NullMeasurableSet {h | ∀ q ∈ P,
      g q ≤ (D (t18wlRec r z h)).toExtMetric.weightedDistOn (fun _ => 1) Kc q} (i11Law p) := by
  have hDm : Measurable (fun h : Distribution p.d => D (t18wlRec r z h)) :=
    t18o3_measurable_recRule p hB r z
  set S := {x : Distribution p.d × (Space p.d × Space p.d) | x.2 ∈ P ∧
    Appendix.constrainedSpeedInf (fun u v => (D (t18wlRec r z x.1)).toExtMetric (u, v)) Kc
      x.2.1 x.2.2 < g x.2} with hS
  have hSm : MeasurableSet S := by
    have hm : Measurable (fun x : Distribution p.d × (Space p.d × Space p.d) =>
        Appendix.constrainedSpeedInf (fun u v => (D (t18wlRec r z x.1)).toExtMetric (u, v))
          Kc x.2.1 x.2.2) := by
      have h1 : Measurable ((fun h : Distribution p.d => D (t18wlRec r z h)) ∘
          (Prod.fst : Distribution p.d × (Space p.d × Space p.d) → Distribution p.d)) :=
        hDm.comp measurable_fst
      have h2 := h1.prodMk measurable_snd
      have h3 := (t18d1r4_measurable_csi (d := p.d) hKc).comp h2
      exact h3
    exact (hP.preimage measurable_snd).inter (measurableSet_lt hm (hg.comp measurable_snd))
  have hU := LQGMetric.UMeasurableSet.setOf_exists hSm
  have heq : {h | ∀ q ∈ P,
      g q ≤ (D (t18wlRec r z h)).toExtMetric.weightedDistOn (fun _ => 1) Kc q} =
      {h | ∃ q, (h, q) ∈ S}ᶜ := by
    ext h
    simp only [mem_ofPred_eq, mem_compl_iff, hS, not_exists, not_and, not_lt]
    exact forall_congr' fun q => imp_congr_right fun _ => by
      rw [← t18d1r4_weightedDistOn_one_eq_csi]
  rw [heq]
  exact hU.compl.nullMeasurableSet _

/-- O2-F4's environment is a null-measurable event. -/
theorem t18o3_nullMeasurable_envW {D : Rule p} (hB : BorelRule D) (c : ℝ → ℝ) (K : T18O2C5Consts)
    (z : Space p.d) (r : ℝ) :
    NullMeasurableSet {h | T18O2ArmEnvW p D c K z r h} (i11Law p) := by
  have hcolK : IsCompact (t18o2Col K.ρc z r) := t18o3_isCompact_cubAnn z (K.ρc * r) (2 * K.ρc * r)
  have hP1 : MeasurableSet (t18o2Col K.ρc z r ×ˢ t18o2Col K.ρc z r) :=
    hcolK.isClosed.measurableSet.prod hcolK.isClosed.measurableSet
  have hP2 : MeasurableSet {q : Space p.d × Space p.d | cubicalRadius (q.1 - z) = K.ρc * r ∧
      cubicalRadius (q.2 - z) = 2 * K.ρc * r} :=
    ((isClosed_eq ((t18o3_continuous_cr z).comp continuous_fst) continuous_const).inter
      (isClosed_eq ((t18o3_continuous_cr z).comp continuous_snd) continuous_const)).measurableSet
  have hg1 : Measurable (fun q : Space p.d × Space p.d =>
      ENNReal.ofReal (K.ℓp * c r * (‖q.1 - q.2‖ / (K.Hm * r)) ^ (1 / K.αm))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      (((measurable_fst.sub measurable_snd).norm.div_const _).pow_const _))
  have h1 := t18o3_nullMeasurable_csiLower p hB r z hcolK hP1 hg1
  have h2 := t18o3_nullMeasurable_csiLower p hB r z hcolK hP2
    (measurable_const (a := ENNReal.ofReal (K.ℓm * c r)))
  have heq : {h | T18O2ArmEnvW p D c K z r h} =
      {h | ∀ q ∈ t18o2Col K.ρc z r ×ˢ t18o2Col K.ρc z r,
        ENNReal.ofReal (K.ℓp * c r * (‖q.1 - q.2‖ / (K.Hm * r)) ^ (1 / K.αm)) ≤
          (D (t18wlRec r z h)).toExtMetric.weightedDistOn (fun _ => 1) (t18o2Col K.ρc z r) q} ∩
      {h | ∀ q ∈ {q : Space p.d × Space p.d | cubicalRadius (q.1 - z) = K.ρc * r ∧
          cubicalRadius (q.2 - z) = 2 * K.ρc * r},
        ENNReal.ofReal (K.ℓm * c r) ≤
          (D (t18wlRec r z h)).toExtMetric.weightedDistOn (fun _ => 1) (t18o2Col K.ρc z r) q} := by
    ext h
    simp only [T18O2ArmEnvW, mem_ofPred_eq, mem_inter_iff, mem_prod, Prod.forall, and_imp]
    exact and_congr ⟨fun H a b ha hb => H a ha b hb, fun H a ha b hb => H a b ha hb⟩ Iff.rfl
  rw [heq]
  exact h1.inter h2

end MeasW

theorem t18o3_WorkR5W_locality (p : Parameters) {D E : Rule p} (hDpre : PreStrong p D)
    (hEpre : PreStrong p E) (hBD : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric)
    (hBE : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric)
    (c : ℝ → ℝ) (aH : ℝ) (K : t18o3_C5Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (hΘ : ∀ z J k, t18o3_C5Ctr p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f
      (Θ z J k).base.U (Θ z J k).base.c1) :
    T18PDbWorkingLocality p (K.a_f / 128) (64 * (4 * Real.sqrt p.d + 1))
      (t18o3_WorkR5W p D E c aH K Θ) := by
  obtain ⟨GD, hGD, hvD, hfD⟩ := t18wl_rule_good p D hDpre hBD
  obtain ⟨GE, hGE, hvE, hfE⟩ := t18wl_rule_good p E hEpre hBE
  have hid := (i11_isNormalizedLGF_id p).1
  have hscale : ∀ᵐ h ∂i11Law p, ∀ κ : ℝ, (D (addConst h κ)).toExtMetric =
      (D h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _) := by
    filter_upwards [hDpre.weyl (i11Law p) id hid.isLGFPlusCont,
      hDpre.length (i11Law p) id hid.isLGFPlusCont] with h hW hL κ
    exact s18b2_addConst_eq_scale (fun g => (D g).toExtMetric) h (fun f x y => hW f x y) hL κ
  let Good : Distribution p.d → Prop := fun h => GD h ∧ GE h ∧
    (∀ κ : ℝ, (D (addConst h κ)).toExtMetric =
      (D h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _)) ∧
    (D h).toExtMetric.IsLength
  have hGood : ∀ᵐ h ∂i11Law p, Good h := by
    filter_upwards [hGD, hGE, hscale, hDpre.length (i11Law p) id hid.isLGFPlusCont]
      with h h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hLrec : ∀ h, Good h → ∀ r z, (D (t18wlRec r z h)).toExtMetric.IsLength := by
    intro h hg r z
    have e : (D (t18wlRec r z h)).toExtMetric = (D h).toExtMetric.scale
        (Real.exp (p.ξ.1 * -sphereAvg h r z)) (Real.exp_pos _) := hg.2.2.1 (-sphereAvg h r z)
    rw [e]
    exact t18o3_isLength_scale _ _ _ hg.2.2.2
  have hd : 2 ≤ p.d := i11_two_le_dim p
  have hs : 0 < Real.sqrt p.d := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < p.d))
  have h64 : ∀ j : ℤ, (64 : ℝ) ^ (j + 1) = 64 * (64 : ℝ) ^ j := fun j => by
    rw [zpow_add_one₀ (by norm_num : (64 : ℝ) ≠ 0)]; ring
  have hpos : ∀ j : ℤ, 0 < (64 : ℝ) ^ j := fun j => zpow_pos (by norm_num) j
  have haf := K.h_af
  have haf1 := t18o3_af_lt_one K
  have hρc : 0 < K.ρc := by have := K.h_band.1; linarith
  refine ⟨fun z j => t18o3_V K.a_f z ((64 : ℝ) ^ (j + 1)), fun _ j => (64 : ℝ) ^ (j + 1), Good,
    hGood, ?_, fun _ j => hpos (j + 1), ?_, ?_, ?_⟩
  · -- the domain lies in the annulus
    intro z j
    refine t18o3_ann_mono z ?_ ?_
    · rw [h64 j]; nlinarith [mul_pos haf (hpos j)]
    · exact le_of_eq (by rw [h64 j]; ring)
  · -- the recentring sphere lies in the annulus
    intro z j x hx
    simp only [Metric.mem_sphere, dist_eq_norm] at hx
    refine ⟨?_, ?_⟩
    · rw [hx, h64 j]; nlinarith [hpos j]
    · rw [hx, h64 j]; nlinarith [mul_pos hs (hpos j)]
  · -- null-measurability
    intro z j
    set r : ℝ := (64 : ℝ) ^ (j + 1) with hr
    have hset : {h | t18o3_WorkR5W p D E c aH K Θ h z j} =
        (⋃ k, t18pdc3bEvent D E r z (Θ z (j + 1) k) ∩
          {h | T18O2ArmEnvW p D c (t18o3_toO2 K) z r h}) ∩
        {h | MiddleShellLowerCrossing (D h).toExtMetric z r (aH * i11RawUnit p c r z h)} := by
      ext h
      simp only [t18o3_WorkR5W, mem_ofPred_eq, mem_inter_iff, mem_iUnion]
      exact Iff.rfl
    rw [hset]
    refine NullMeasurableSet.inter (NullMeasurableSet.iUnion fun k => ?_)
      (t18o3_measurableSet_cross p hDpre.borel c z r aH).nullMeasurableSet
    have hθ := hΘ z (j + 1) k
    refine NullMeasurableSet.inter ?_ (t18o3_nullMeasurable_envW p hDpre.borel c _ z r)
    exact t18d1r4_nullMeasurable_event p D E hDpre.borel hEpre.borel (fun h => GD h ∧ GE h)
      (hGD.and hGE) r z (fun h hh => hvD h hh.1 r z) (fun h hh => hvE h hh.2 r z)
      (Θ z (j + 1) k) hθ.adm hθ.armAdm
  · -- fibre-constancy
    rintro z j h h' hg hg' hrec
    set r : ℝ := (64 : ℝ) ^ (j + 1) with hr
    have hr0 : 0 < r := hpos (j + 1)
    have hrec' : restrictTo (t18o3_V K.a_f z r) (t18wlRec r z h) =
        restrictTo (t18o3_V K.a_f z r) (t18wlRec r z h') := hrec
    have hbandV := t18o3_band_subset_V K z hr0
    have hshellV := t18o3_shell_subset_V K z hr0
    obtain ⟨F, hKF, hFV⟩ := t18wl_exists_FU
      ((t18o3_isCompact_cubAnn z (K.a_f * r) (K.b_f * r)).union
        (t18o3_isCompact_cubAnn z r (2 * r)))
      (t18o3_V K.a_f z r).isOpen (union_subset hbandV hshellV)
    have hsD := hfD h h' hg.1 hg'.1 _ r z hrec' F hFV
    have hsE := hfE h h' hg.2.1 hg'.2.1 _ r z hrec' F hFV
    have hbandW : t18o3_band K z r ⊆ t18wlFU F := fun x hx => hKF (Or.inl hx)
    have hshellW : e24MiddleShell z r ⊆ t18wlFU F := fun x hx => hKF (Or.inr hx)
    have hvh := hvD h hg.1 r z
    have hvh' := hvD h' hg'.1 r z
    have hcross : MiddleShellLowerCrossing (D h).toExtMetric z r (aH * i11RawUnit p c r z h) ↔
        MiddleShellLowerCrossing (D h').toExtMetric z r (aH * i11RawUnit p c r z h') := by
      rw [t18o3_cross_iff_rec p D c z r aH h hg.2.2.1,
        t18o3_cross_iff_rec p D c z r aH h' hg'.2.2.1]
      exact t18o3_mslc_congr (hLrec h hg r z) (hLrec h' hg' r z) hvh hvh' z hr0 hshellW hsD _
    have hW : T18O2ArmEnvW p D c (t18o3_toO2 K) z r h ↔
        T18O2ArmEnvW p D c (t18o3_toO2 K) z r h' := by
      have hcolW : t18o2Col (t18o3_toO2 K).ρc z r ⊆ t18wlFU F := fun x hx =>
        hbandW (t18o3_collar_subset_band' K z hr0 hx)
      have e : ∀ q, (D (t18wlRec r z h)).toExtMetric.weightedDistOn (fun _ => 1)
            (t18o2Col (t18o3_toO2 K).ρc z r) q =
          (D (t18wlRec r z h')).toExtMetric.weightedDistOn (fun _ => 1)
            (t18o2Col (t18o3_toO2 K).ρc z r) q :=
        fun q => t18wl_weightedDistOn_eq hcolW hsD hvh hvh' continuous_const (fun _ => one_pos) q
      unfold T18O2ArmEnvW
      simp only [e]
    have hk : ∀ k, (h ∈ t18pdc3bEvent D E r z (Θ z (j + 1) k) ∧
        T18O2ArmEnvW p D c (t18o3_toO2 K) z r h) ↔
        (h' ∈ t18pdc3bEvent D E r z (Θ z (j + 1) k) ∧
          T18O2ArmEnvW p D c (t18o3_toO2 K) z r h') := by
      intro k
      have hθ := hΘ z (j + 1) k
      have hsub : (Θ z (j + 1) k).base.B ∪ (Θ z (j + 1) k).base.Bt ∪ (Θ z (j + 1) k).base.Ui ⊆
          t18wlFU F := fun x hx => hbandW (hθ.band (subset_closure hx))
      have hKW : (Θ z (j + 1) k).K ⊆ t18wlFU F := fun x hx => hsub (Or.inl (Or.inl (hθ.hK hx)))
      have hev : h ∈ t18pdc3bEvent D E r z (Θ z (j + 1) k) ↔
          h' ∈ t18pdc3bEvent D E r z (Θ z (j + 1) k) :=
        t18wl_localWorkingEvent_congr (fun g => D (t18wlRec r z g)) (fun g => E (t18wlRec r z g))
          (Θ z (j + 1) k).base.w.continuous (Θ z (j + 1) k).base.w.pos (Θ z (j + 1) k).base.f
          (fun x hx => hsub (Or.inl (Or.inl hx)))
          (fun x hx => hsub (Or.inl (Or.inl (hθ.adm.hUB hx))))
          (fun x hx => hsub (Or.inl (Or.inr hx)))
          (fun x hx => hsub (Or.inr hx)) _ _ _ _ (Θ z (j + 1) k).base.buffers
          (fun k' x hx => hsub (Or.inl (Or.inl (hθ.adm.hbufB k' hx)))) _ _ _ _ hsD hsE
          hvh hvh' (hvE h hg.2.1 r z) (hvE h' hg'.2.1 r z)
          (fun q => t18pdc3bR4_eligible_congr D r z (Θ z (j + 1) k) hKW hsD hvh hvh' q)
      exact and_congr hev hW
    exact and_congr (exists_congr hk) hcross

/-- `t18o3_WorkR5W_locality` for canonical rules (bounded balls from `0 < Q`). -/
theorem t18o3_WorkR5W_locality_canonical (p : Parameters) (hQ : 0 < Q p) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (c : ℝ → ℝ) (aH : ℝ) (K : t18o3_C5Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (hΘ : ∀ z J k, t18o3_C5Ctr p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f
      (Θ z J k).base.U (Θ z J k).base.c1) :
    T18PDbWorkingLocality p (K.a_f / 128) (64 * (4 * Real.sqrt p.d + 1))
      (t18o3_WorkR5W p D E c aH K Θ) := by
  have hs := S11.t08vu_stdCappedInput hQ (s09_uniformEstimates_holds p hQ)
  have H := S01.s09_xferS11InputsA_holds p hQ hs
  exact t18o3_WorkR5W_locality p hDpre hEpre (I13CanonicalBoundedBallsInput_holdsA H D hD)
    (I13CanonicalBoundedBallsInput_holdsA H E hE) c aH K Θ hΘ

end PositiveQMetric

end

#print axioms PositiveQMetric.t18o3_outerLevel_not_mem_ann
#print axioms PositiveQMetric.t18o3_outerLevel_disjoint
#print axioms PositiveQMetric.t18o3_isCompact_cubAnn
#print axioms PositiveQMetric.t18o3_band_subset_V
#print axioms PositiveQMetric.t18o3_shell_subset_V
#print axioms PositiveQMetric.t18o3_ArmEnvC5_iff
#print axioms PositiveQMetric.t18o3_isLength_scale
#print axioms PositiveQMetric.t18o3_isClosed_modulusR
#print axioms PositiveQMetric.t18o3_clauseII_iff
#print axioms PositiveQMetric.t18o3_mslc_congr
#print axioms PositiveQMetric.t18o3_cross_iff_rec
#print axioms PositiveQMetric.t18o3_measurableSet_recLevels
#print axioms PositiveQMetric.t18o3_measurableSet_cross
#print axioms PositiveQMetric.t18o3_nullMeasurable_clauseIII
#print axioms PositiveQMetric.t18o3_nullMeasurable_armMod
#print axioms PositiveQMetric.t18o3_WorkR5L_locality
#print axioms PositiveQMetric.t18o3_WorkR5L_locality_canonical
#print axioms PositiveQMetric.t18o3_armModClause_imp
#print axioms PositiveQMetric.t18o3_WorkR5L_imp_WorkR5
#print axioms PositiveQMetric.t18o3_nullMeasurable_envW
#print axioms PositiveQMetric.t18o3_WorkR5W_locality
#print axioms PositiveQMetric.t18o3_WorkR5W_locality_canonical
