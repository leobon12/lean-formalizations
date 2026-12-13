import CriticalCase.CD.Radial.Stationary
import CriticalCase.CD.Radial.Anchors
import CriticalCase.CD.Radial.MarkovPlug
import ConformalDimension.Radial.PB9Cause

/-!
# R8b: Lemma 4.3 at `a = 0` (marks on buffered intervals) — packet P-CD-R8b

Source: CD = `source/conformal-dimension-2026-11-23.txt`, Lemma 4.3 (statement l. 587–591, proof l. 593–613);
blueprint `blueprint/CD-R.md` §R8; plan `planning/PACKETS-CD.md`, card R8b; subcritical template ConformalDimension
`Radial/PB9Main`, `PB9Cause`, `PB9Anchors`, `PB9Decouple`.

**Verdict: BLOCKED on the plan headline** `marksBuffered_crit` (report `planning/reports/P-CD-R8b.md` §1, GCR-R8b-1):
`MarksBufferedStatementCrit` evaluates `Marks.envMark L 0 γ ξ t ω`, i.e. the covariant version `L` on the field of the
critical environment `ω` itself, whose radial part tends to `−∞` at the origin under `critLaw`. Every hypothesis on `L` is a
statement about `IsLGFPlusCont` laws, all of which give that field probability zero, so `L` may be changed there at will
and the statement fails for a suitable covariant version. Nothing here states that headline.

**What is proved here** (namespace `CriticalCase.CD.Radial.MarksB`; all at `P_* = critLaw`, `a = 0`):
* radial clock tools: `clockStop_eq_ofReal_tClock_crit` (the physical times `t(ℓ)`, `ℓ ≥ 0`, are forward stopping
  times), anchors and tuple weights with the measurable clock `Stationary.tC`;
* the forward shift (CD l. 593–594): `measure_shift_le_crit`, `measure_shift_eq_crit` (any `u`-shift-stationary mark
  process) and `lem43_forwardShift_crit` (the envelope marks, every `L`; unconditional);
* bad buffers (CD l. 594–596, R6 (4.2') on left or right buffers): `measure_badBuffers_le_crit_of` (conditional on `hR6`);
* long cores (CD l. 598–601, R5 (4.1') with Markov at `b = 1/4`): `measure_longCores_le_crit_of` (conditional on `hR5`);
* mark exceedances on short cores with good buffers (CD l. 600–610): `measure_markCause_le_crit` — radial anchors
  (R8a's landed `anchors_exp_moment_crit`) and residual decoupling at random separated scales in one expectation
  (`lintegral_mul_prod_distDilate_crit_le`; `critLaw` is the product `pathLaw ⊗ μG ⊗ Haar`), for any mark process with
  the forward window bound (4.5);
* the assembly and parameter choice (CD l. 610–613; `B' = 3B`, `L = 12B + 4`, `q = (3B + L)/v + 1`,
  `D = max T₀ (H₀ + 2)`): `measure_marks_origin_le_crit_of` (origin `0`), `marksBuffered_generic_crit_of` (every origin,
  any stationary mark process with the window bound) and `marksBuffered_crit_of_window` (the body of
  `MarksBufferedStatementCrit` for `envMark L 0 γ ξ`, given the window bound (4.5) for it). No range bound is used (the
  subcritical B3.6 is false at `a = 0`). The extra hypotheses `hR5`, `hR6` are the plan headlines of R5 and R6 verbatim
  (plan rule D-6); the window bound is not a plan headline, so none of these closes a node (see the report).

R2d's headline is not a hypothesis: it is obtained here from R2d's `map_uShift_critLaw_of` and R2c's landed
`map_yProc_shift_critLaw` (`MarkovPlug`). R8a's `anchors_exp_moment_crit` is landed and used directly.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace CriticalCase.CD.Radial

open ConformalDimension ConformalDimension.Radial HigherDimLQGMetric

variable {d : ℕ}

namespace MarksB

open ConformalDimension.Radial.PB9

variable {ξ : ℝ} {μG : Measure (DistRd d)}

/-! ### R2d's headline, unconditional (R2d's conditional theorem with R2c's landed headline) -/

/-- `Ψ_u`-invariance of `P_*` (the R2d plan headline), from `map_uShift_critLaw_of` (R2d, conditional on R2c) and R2c's
landed headline `map_yProc_shift_critLaw` (PLUG-7). -/
theorem map_uShift_critLaw' (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) (u : ℝ) :
    (critLaw d ξ μG).map (uShift ξ 0 u) = critLaw d ξ μG :=
  map_uShift_critLaw_of (fun hξ _ hG _ hc => map_yProc_shift_critLaw hξ hG hc) hξ hG u

/-! ### Clock tools at `a = 0` -/

theorem tClock_nonneg_crit (hξ : 0 < ξ) {ω : envSpace d} (hω : ω ∈ critGood d ξ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ tClock ξ 0 ω u :=
  (tClock_zero_crit hξ hω).symm.le.trans ((Stationary.strictMono_tClock hξ hω).monotone hu)

theorem tClock_mono_crit (hξ : 0 < ξ) {ω : envSpace d} (hω : ω ∈ critGood d ξ) : Monotone (tClock ξ 0 ω) :=
  (Stationary.strictMono_tClock hξ hω).monotone

/-- **The physical times are forward stopping times** (twin of CDL `clockStop_eq_ofReal_tClock` at `a = 0`): on
`critGood`, for `ℓ ≥ 0`, the forward stopping time `clockStop ξ ℓ` equals `t(ℓ)`. -/
theorem clockStop_eq_ofReal_tClock_crit (hξ : 0 < ξ) {ω : envSpace d} (hω : ω ∈ critGood d ξ) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) : clockStop ξ ℓ ω = ENNReal.ofReal (tClock ξ 0 ω ℓ) := by
  have hY : yPast ξ (pastMap ω) = yProc ξ 0 ω 0 := by
    have h1 := Stationary.yProc_zero_eq_pastMap hξ hω
    have h2 := Stationary.yProc_pos hξ hω 0
    rw [yPast, ← h1]
    simp only [h2, ↓reduceIte]
  obtain ⟨hhit, ht⟩ := Stationary.tClock_eq_fwdTau hξ hω hℓ
  rw [clockStop, hY, fwdTauE_of_hits hhit, ← ht]

theorem ae_clockStop_ne_top_crit (hξ : 0 < ξ) [IsProbabilityMeasure μG] {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ∀ᵐ ω ∂(critLaw d ξ μG), clockStop ξ ℓ ω ≠ ⊤ := by
  filter_upwards [Stationary.ae_critGood hξ] with ω hω
  rw [clockStop_eq_ofReal_tClock_crit hξ hω hℓ]
  exact ENNReal.ofReal_ne_top

theorem measurable_tC_at (hξ : 0 < ξ) (u : ℝ) : Measurable fun ω : envSpace d => Stationary.tC ξ (u, ω) :=
  (Stationary.measurable_tC hξ).comp (measurable_const.prodMk measurable_id)

/-- The clock at a fixed `u` is `P_*`-a.e. measurable (it equals `Stationary.tC` on `critGood`). -/
theorem aemeasurable_tClock_at (hξ : 0 < ξ) [IsProbabilityMeasure μG] (u : ℝ) :
    AEMeasurable (fun ω : envSpace d => tClock ξ 0 ω u) (critLaw d ξ μG) := by
  refine ⟨fun ω => Stationary.tC ξ (u, ω), measurable_tC_at hξ u, ?_⟩
  filter_upwards [Stationary.ae_critGood hξ] with ω hω
  exact (Stationary.tC_of_mem hω).symm

/-! ### Anchors of buffered cores at `a = 0` (twins of PB9Anchors with the measurable clock `tC`) -/

/-- **The anchor event**: `ω ∈ critGood`, the right buffers have physical duration `≥ D'`, `J_n ≤ t(c_{e n}) −
t(b_{e n})`, and every core starts at physical time `≥ T₀`. -/
def anchorSetC (ξ : ℝ) {N : ℕ} (e : Fin N → ℕ) (b c A : ℕ → ℝ) (c₁ D' T₀ : ℝ) (J : Fin N → ℕ) :
    Set (envSpace d) :=
  {ω | ω ∈ critGood d ξ ∧
    (∀ n, D' ≤ Stationary.tC ξ (c (e n) + c₁ * A (e n), ω) - Stationary.tC ξ (c (e n), ω)) ∧
    (∀ n, (J n : ℝ) ≤ Stationary.tC ξ (c (e n), ω) - Stationary.tC ξ (b (e n), ω)) ∧
    ∀ n, T₀ ≤ Stationary.tC ξ (b (e n), ω)}

theorem measurableSet_anchorSetC (hξ : 0 < ξ) {N : ℕ} (e : Fin N → ℕ) (b c A : ℕ → ℝ) (c₁ D' T₀ : ℝ)
    (J : Fin N → ℕ) : MeasurableSet (anchorSetC (d := d) ξ e b c A c₁ D' T₀ J) := by
  have hm := measurable_tC_at (d := d) hξ
  have h1 : MeasurableSet {ω : envSpace d | ∀ n, D' ≤ Stationary.tC ξ (c (e n) + c₁ * A (e n), ω) -
      Stationary.tC ξ (c (e n), ω)} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n => measurableSet_le measurable_const ((hm _).sub (hm _))
  have h2 : MeasurableSet {ω : envSpace d | ∀ n, (J n : ℝ) ≤ Stationary.tC ξ (c (e n), ω) -
      Stationary.tC ξ (b (e n), ω)} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n => measurableSet_le measurable_const ((hm _).sub (hm _))
  have h3 : MeasurableSet {ω : envSpace d | ∀ n, T₀ ≤ Stationary.tC ξ (b (e n), ω)} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n => measurableSet_le measurable_const (hm _)
  exact (measurableSet_critGood ξ).inter (h1.inter (h2.inter h3))

/-- **The radial weight** `φ_J = 1_{G_J} · exp(β Σ_n Ξ_{t(b_{e n}) + J_n})`. -/
def anchorWeightC (ξ β : ℝ) {N : ℕ} (e : Fin N → ℕ) (b c A : ℕ → ℝ) (c₁ D' T₀ : ℝ) (J : Fin N → ℕ)
    (ω : envSpace d) : ℝ≥0∞ :=
  (anchorSetC ξ e b c A c₁ D' T₀ J).indicator
    (fun ω => ENNReal.ofReal (Real.exp (β * ∑ n, radialXi ω.1 (Stationary.tC ξ (b (e n), ω) + J n)))) ω

theorem measurable_anchorWeightC (hξ : 0 < ξ) (β : ℝ) {N : ℕ} (e : Fin N → ℕ) (b c A : ℕ → ℝ) (c₁ D' T₀ : ℝ)
    (J : Fin N → ℕ) : Measurable (anchorWeightC (d := d) ξ β e b c A c₁ D' T₀ J) := by
  refine Measurable.indicator ?_ (measurableSet_anchorSetC hξ e b c A c₁ D' T₀ J)
  refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul ?_))
  refine Finset.measurable_sum _ fun n _ => ?_
  exact measurable_radialXi_uncurry.comp (f := fun ω : envSpace d => ((ω.1, Stationary.tC ξ (b (e n), ω) + J n) :
    C(ℝ, ℝ) × ℝ)) (measurable_fst.prodMk ((measurable_tC_at hξ _).add_const _))

/-- The anchor weight does not depend on the residual coordinate. -/
theorem anchorWeightC_mk (ξ β : ℝ) {N : ℕ} (e : Fin N → ℕ) (b c A : ℕ → ℝ) (c₁ D' T₀ : ℝ) (J : Fin N → ℕ)
    (ω : envSpace d) (g : DistRd d) :
    anchorWeightC ξ β e b c A c₁ D' T₀ J (ω.1, g, ω.2.2) = anchorWeightC ξ β e b c A c₁ D' T₀ J ω := rfl

/-- **Lemma 4.2 at the anchors of buffered cores** (twin of PB9 `lintegral_anchorWeight_le` under `critLaw`): for
`β ≥ 0` there is `K ≥ 0` with `E_* φ_J ≤ K^N` for ordered cores with `b ≥ 0`, every `D' ≥ 1` and every tuple `J`. -/
theorem lintegral_anchorWeightC_le (hξ : 0 < ξ) [IsProbabilityMeasure μG] {β : ℝ} (hβ : 0 ≤ β) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N : ℕ) (e : Fin N → ℕ) (b c A : ℕ → ℝ) (c₁ D' T₀ : ℝ) (J : Fin N → ℕ),
      (∀ n, 0 ≤ b (e n)) → (∀ n m : Fin N, n < m → c (e n) + c₁ * A (e n) ≤ b (e m)) → 1 ≤ D' →
      ∫⁻ ω, anchorWeightC ξ β e b c A c₁ D' T₀ J ω ∂(critLaw d ξ μG) ≤ ENNReal.ofReal (K ^ N) := by
  obtain ⟨K, hK0, hK⟩ := anchors_exp_moment_crit (d := d) (μG := μG) hξ hβ
  refine ⟨K, hK0, fun N e b c A c₁ D' T₀ J hb hsort hD' => ?_⟩
  set T : ℕ → envSpace d → ℝ≥0∞ := fun k ω =>
    if h : k < N then clockStop ξ (b (e ⟨k, h⟩)) ω + ((J ⟨k, h⟩ : ℝ≥0) : ℝ≥0∞) else 0 with hT
  have hTst : ∀ k, IsStoppingTime (fwdFilt d) (T k) := by
    intro k
    by_cases hk : k < N
    · have e1 : T k = fun ω => (clockStop ξ (b (e ⟨k, hk⟩)) ω + ((J ⟨k, hk⟩ : ℝ≥0) : ℝ≥0∞) : ℝ≥0∞) := by
        funext ω; simp only [hT, hk, ↓reduceDIte]
      rw [e1]
      exact isStoppingTime_add_nnreal (isStoppingTime_clockStop hξ _) _
    · have e1 : T k = fun _ => (0 : ℝ≥0∞) := by funext ω; simp only [hT, hk, ↓reduceDIte]
      rw [e1]
      exact isStoppingTime_const _ 0
  have hTfin : ∀ k, ∀ᵐ ω ∂(critLaw d ξ μG), T k ω ≠ ⊤ := by
    intro k
    by_cases hk : k < N
    · filter_upwards [ae_clockStop_ne_top_crit (μG := μG) hξ (hb ⟨k, hk⟩)] with ω hω
      simp only [hT, hk, ↓reduceDIte]
      exact ENNReal.add_ne_top.2 ⟨hω, ENNReal.coe_ne_top⟩
    · exact Filter.Eventually.of_forall fun ω => by simp only [hT, hk, ↓reduceDIte]; exact ENNReal.zero_ne_top
  set S'' := delayedSeq T with hS''
  have hmain := hK N S'' (isStoppingTime_delayedSeq hTst) (ae_delayedSeq_ne_top hTfin)
    (fun n _ ω => delayedSeq_add_one_le T n ω)
  refine le_trans (lintegral_mono fun ω => ?_) hmain
  unfold anchorWeightC
  by_cases hω : ω ∈ anchorSetC ξ e b c A c₁ D' T₀ J
  · rw [indicator_of_mem hω]
    obtain ⟨hg, hshort, hJ, -⟩ := hω
    have hmono := tClock_mono_crit hξ hg
    have hval : ∀ (k : ℕ) (hk : k < N), T k ω =
        ENNReal.ofReal (tClock ξ 0 ω (b (e ⟨k, hk⟩)) + J ⟨k, hk⟩) := by
      intro k hk
      simp only [hT, hk, ↓reduceDIte]
      rw [clockStop_eq_ofReal_tClock_crit hξ hg (hb _), ENNReal.ofReal_add (tClock_nonneg_crit hξ hg (hb _))
        (Nat.cast_nonneg _)]
      simp
    have hgap : ∀ k, k + 1 < N → T k ω + 1 ≤ T (k + 1) ω := by
      intro k hk
      rw [hval k (by omega), hval (k + 1) hk, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add (by
          have := tClock_nonneg_crit hξ hg (hb ⟨k, by omega⟩); positivity) zero_le_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := hJ ⟨k, by omega⟩
      have h2 := hshort ⟨k, by omega⟩
      rw [Stationary.tC_of_mem hg, Stationary.tC_of_mem hg] at h1 h2
      have h3 : c (e ⟨k, by omega⟩) + c₁ * A (e ⟨k, by omega⟩) ≤ b (e ⟨k + 1, hk⟩) :=
        hsort _ _ (Fin.mk_lt_mk.2 (Nat.lt_succ_self k))
      have h4 := hmono h3
      have h5 : (0 : ℝ) ≤ (J ⟨k + 1, hk⟩ : ℝ) := Nat.cast_nonneg _
      linarith
    have heq := delayedSeq_eq T hgap
    have hsum : ∑ n : Fin N, radialXi ω.1 (Stationary.tC ξ (b (e n), ω) + J n) =
        ∑ k ∈ Finset.range N, radialXi ω.1 (S'' k ω).toReal := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => radialXi ω.1 (S'' k ω).toReal) N]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hS'', heq n n.isLt, hval n n.isLt, ENNReal.toReal_ofReal (by
        have := tClock_nonneg_crit hξ hg (hb n); positivity), Stationary.tC_of_mem hg]
    rw [hsum]
  · rw [indicator_of_notMem hω]; exact bot_le

/-! ### Residual scales of a tuple -/

/-- The residual scale of a tuple: `σ_n = cellAnchor(t(b_{e n}) + J_n) + E_n`. -/
def tupleScaleC (ξ : ℝ) {N : ℕ} (e : Fin N → ℕ) (b : ℕ → ℝ) (J E : Fin N → ℕ) (n : Fin N)
    (ω : envSpace d) : ℝ :=
  Marks.cellAnchor (Stationary.tC ξ (b (e n), ω) + J n) ω + E n

theorem measurable_tupleScaleC (hξ : 0 < ξ) {N : ℕ} (e : Fin N → ℕ) (b : ℕ → ℝ) (J E : Fin N → ℕ) (n : Fin N) :
    Measurable (tupleScaleC (d := d) ξ e b J E n) :=
  (Marks.measurable_cellAnchor.comp (f := fun ω : envSpace d => ((Stationary.tC ξ (b (e n), ω) + J n, ω) :
    ℝ × envSpace d)) (((measurable_tC_at hξ _).add_const _).prodMk measurable_id)).add_const _

/-- **Separation of the residual scales on the anchor event** (`D' = H₀ + 2`). -/
theorem tupleScaleC_sep (hξ : 0 < ξ) {N : ℕ} {e : Fin N → ℕ} {b c A : ℕ → ℝ} {c₁ H₀ T₀ : ℝ}
    (hsort : ∀ n m : Fin N, n < m → c (e n) + c₁ * A (e n) ≤ b (e m)) {J E : Fin N → ℕ} (hE : ∀ n, E n ≤ 1)
    {ω : envSpace d} (hω : ω ∈ anchorSetC ξ e b c A c₁ (H₀ + 2) T₀ J) :
    ∀ n m, n ≠ m → H₀ ≤ |tupleScaleC ξ e b J E n ω - tupleScaleC ξ e b J E m ω| := by
  obtain ⟨hg, hshort, hJ, -⟩ := hω
  have hmono := tClock_mono_crit hξ hg
  have key : ∀ n m : Fin N, n < m → H₀ ≤ tupleScaleC ξ e b J E m ω - tupleScaleC ξ e b J E n ω := by
    intro n m hnm
    unfold tupleScaleC
    have h1 := Marks.le_cellAnchor (Stationary.tC ξ (b (e m), ω) + J m) ω
    have h2 := Marks.cellAnchor_lt_add_one (Stationary.tC ξ (b (e n), ω) + J n) ω
    have h3 : (E n : ℝ) ≤ 1 := by exact_mod_cast hE n
    have h4 : (0 : ℝ) ≤ E m := Nat.cast_nonneg _
    have h5 : (0 : ℝ) ≤ J m := Nat.cast_nonneg _
    have h6 := hJ n
    have h7 := hshort n
    have h8 := hmono (hsort n m hnm)
    simp only [Stationary.tC_of_mem hg] at h1 h2 h6 h7 ⊢
    linarith
  intro n m hnm
  rcases lt_or_gt_of_ne hnm with h | h
  · rw [abs_sub_comm]; exact (key n m h).trans (le_abs_self _)
  · exact (key m n h).trans (le_abs_self _)

/-- **The term of a tuple** `τ = (J, E)`: `Φ_τ = φ_J · ∏_n R(g(e^{σ_n} ·))^q`. -/
def tupleTermC (R : DistRd d → ℝ≥0∞) (q ξ β : ℝ) {N : ℕ} (e : Fin N → ℕ) (b c A : ℕ → ℝ) (c₁ D' T₀ : ℝ)
    (τ : Fin N → ℕ × ℕ) (ω : envSpace d) : ℝ≥0∞ :=
  anchorWeightC ξ β e b c A c₁ D' T₀ (fun n => (τ n).1) ω *
    ∏ n, R (distDilate (tupleScaleC ξ e b (fun n => (τ n).1) (fun n => (τ n).2) n ω) ω.2.1) ^ q

theorem measurable_tupleTermC {R : DistRd d → ℝ≥0∞} (hR : Measurable R) (q : ℝ) (hξ : 0 < ξ) (β : ℝ) {N : ℕ}
    (e : Fin N → ℕ) (b c A : ℕ → ℝ) (c₁ D' T₀ : ℝ) (τ : Fin N → ℕ × ℕ) :
    Measurable (tupleTermC R q ξ β e b c A c₁ D' T₀ τ) := by
  refine (measurable_anchorWeightC hξ β e b c A c₁ D' T₀ _).mul ?_
  refine Finset.measurable_prod _ fun n _ => ?_
  have h1 : Measurable fun ω : envSpace d =>
      ((tupleScaleC ξ e b (fun n => (τ n).1) (fun n => (τ n).2) n ω, ω.2.1) : ℝ × DistRd d) :=
    (measurable_tupleScaleC hξ e b _ _ n).prodMk (measurable_fst.comp measurable_snd)
  exact (hR.comp (measurable_distDilate_uncurry.comp h1)).pow_const q

/-! ### Residual factors at random separated scales under `critLaw` (twin of PB9's Palm version) -/

/-- **Residual factors at random scales under `P_*`.** If the scales `σ_i` and the weight `φ` do not depend on the
residual coordinate and `Sep` holds wherever `φ ≠ 0`, and `E_{μG} ∏_i F(g(e^{t_i}·)) ≤ K` for deterministic `t` with
`Sep t`, then `E_*[φ ∏_i F(g(e^{σ_i}·))] ≤ K E_* φ`. (`P_* = pathLaw ⊗ μG ⊗ Haar`, `Stationary.critLaw_eq_prod`.) -/
theorem lintegral_mul_prod_distDilate_crit_le (hξ : 0 < ξ) [IsProbabilityMeasure μG] {F : DistRd d → ℝ≥0∞}
    (hF : Measurable F) (N : ℕ) {K : ℝ≥0∞} {Sep : (Fin N → ℝ) → Prop}
    (hK : ∀ t : Fin N → ℝ, Sep t → ∫⁻ g, ∏ i, F (distDilate (t i) g) ∂μG ≤ K)
    {φ : envSpace d → ℝ≥0∞} (hφ : Measurable φ) {σ : Fin N → envSpace d → ℝ} (hσ : ∀ i, Measurable (σ i))
    (hφg : ∀ (ω : envSpace d) (g : DistRd d), φ (ω.1, g, ω.2.2) = φ ω)
    (hσg : ∀ i (ω : envSpace d) (g : DistRd d), σ i (ω.1, g, ω.2.2) = σ i ω)
    (hsep : ∀ ω, φ ω ≠ 0 → Sep fun i => σ i ω) :
    ∫⁻ ω, φ ω * ∏ i, F (distDilate (σ i ω) ω.2.1) ∂(critLaw d ξ μG) ≤ K * ∫⁻ ω, φ ω ∂(critLaw d ξ μG) := by
  have := Stationary.isProbabilityMeasure_pathLaw hξ
  set Pr : envSpace d → ℝ≥0∞ := fun ω => ∏ i, F (distDilate (σ i ω) ω.2.1) with hPr
  have hPrm : Measurable Pr := Finset.measurable_prod _ fun i _ =>
    hF.comp (measurable_distDilate_uncurry.comp ((hσ i).prodMk (measurable_fst.comp measurable_snd)))
  have hHm : Measurable fun ω => φ ω * Pr ω := hφ.mul hPrm
  change ∫⁻ ω, φ ω * Pr ω ∂(critLaw d ξ μG) ≤ K * ∫⁻ ω, φ ω ∂(critLaw d ξ μG)
  rw [Stationary.critLaw_eq_prod hξ μG, lintegral_prod _ hHm.aemeasurable, lintegral_prod _ hφ.aemeasurable,
    ← lintegral_const_mul _ (hφ.lintegral_prod_right')]
  refine lintegral_mono fun w => ?_
  have hHw : Measurable fun p : DistRd d × UnitAddCircle => φ (w, p) * Pr (w, p) := hHm.comp measurable_prodMk_left
  have hH'w : Measurable fun p : DistRd d × UnitAddCircle => φ (w, p) := hφ.comp measurable_prodMk_left
  rw [lintegral_prod_symm _ hHw.aemeasurable, lintegral_prod_symm _ hH'w.aemeasurable,
    ← lintegral_const_mul _ hH'w.lintegral_prod_left']
  refine lintegral_mono fun θ => ?_
  set ω₀ : envSpace d := (w, 0, θ) with hω₀
  have hφc : ∀ g : DistRd d, φ (w, g, θ) = φ ω₀ := fun g => hφg ω₀ g
  have hσc : ∀ i (g : DistRd d), σ i (w, g, θ) = σ i ω₀ := fun i g => hσg i ω₀ g
  have e1 : ∫⁻ g, φ (w, g, θ) * Pr (w, g, θ) ∂μG = φ ω₀ * ∫⁻ g, ∏ i, F (distDilate (σ i ω₀) g) ∂μG := by
    have hm : Measurable fun g : DistRd d => ∏ i, F (distDilate (σ i ω₀) g) :=
      Finset.measurable_prod _ fun i _ => hF.comp (measurable_distDilate (σ i ω₀))
    rw [← lintegral_const_mul _ hm]
    refine lintegral_congr fun g => ?_
    simp only [hPr, hφc g, hσc _ g]
  have e2 : ∫⁻ g, φ (w, g, θ) ∂μG = φ ω₀ := by
    simp_rw [hφc]
    rw [lintegral_const, measure_univ, mul_one]
  change ∫⁻ g, φ (w, g, θ) * Pr (w, g, θ) ∂μG ≤ K * ∫⁻ g, φ (w, g, θ) ∂μG
  rw [e1, e2]
  by_cases h0 : φ ω₀ = 0
  · rw [h0, zero_mul, mul_zero]
  · calc φ ω₀ * ∫⁻ g, ∏ i, F (distDilate (σ i ω₀) g) ∂μG ≤ φ ω₀ * K :=
          mul_le_mul' le_rfl (hK _ (hsep ω₀ h0))
      _ = K * φ ω₀ := mul_comm _ _

/-! ### The mark cause on short cores with good buffers (CD l. 598–609; PB9Cause with per-core cell counts) -/

/-- **Pointwise lower bound.** At a good `ω` with the window bound (4.5) for anchors `T ≥ T₀`, on the event "every core
starts after `T₀`, has a good right buffer (`≥ H₀ + 2`), is short (`t(c_i) − t(b_i) ≤ e^{L A_i}`) and carries a large
mark": `1 ≤ e^{−q v Σ A} Σ_τ Φ_τ(ω)`, the sum over the tuples `τ = (J, E)` with `J_n ≤ e^{L A_{e n}}`, `E_n ≤ 1`. -/
theorem one_le_sum_tupleTermC (hξ : 0 < ξ) {R : DistRd d → ℝ≥0∞} {q : ℝ} (hq : 0 < q) {c₃ T₀ H₀ L : ℝ}
    {M : ℝ → envSpace d → ℝ≥0∞} {ω : envSpace d} (hg : ω ∈ critGood d ξ)
    (hW : ∀ T : ℝ, T₀ ≤ T → ∀ t ∈ Icc T (T + 1),
      M t ω ≤ ENNReal.ofReal (Real.exp (c₃ * radialXi ω.1 T)) * R (distDilate (Marks.cellAnchor t ω) ω.2.1))
    {S : Finset ℕ} {N : ℕ} {e : Fin N → ℕ} (he : ∀ n, e n ∈ S)
    (hsumS : ∀ f : ℕ → ℝ, ∑ i ∈ S, f i = ∑ n, f (e n))
    {b c A : ℕ → ℝ} {c₁ v : ℝ}
    (hev : ∀ i ∈ S, T₀ ≤ tClock ξ 0 ω (b i) ∧ H₀ + 2 ≤ tClock ξ 0 ω (c i + c₁ * A i) - tClock ξ 0 ω (c i) ∧
        tClock ξ 0 ω (c i) - tClock ξ 0 ω (b i) ≤ Real.exp (L * A i) ∧
        ∃ u ∈ Icc (b i) (c i), ENNReal.ofReal (Real.exp (v * A i)) < M (tClock ξ 0 ω u) ω) :
    1 ≤ ENNReal.ofReal (Real.exp (-(q * v * ∑ i ∈ S, A i))) *
      ∑ τ ∈ Fintype.piFinset (fun n : Fin N => Finset.range (⌊Real.exp (L * A (e n))⌋₊ + 1) ×ˢ Finset.range 2),
        tupleTermC R q ξ (q * c₃) e b c A c₁ (H₀ + 2) T₀ τ ω := by
  classical
  set t := tClock ξ 0 ω with ht
  have hmono : Monotone t := tClock_mono_crit hξ hg
  choose u hu hlt using fun n : Fin N => (hev (e n) (he n)).2.2.2
  set j : Fin N → ℕ := fun n => ⌊t (u n) - t (b (e n))⌋₊ with hj
  set T : Fin N → ℝ := fun n => t (b (e n)) + j n with hT
  have hj1 : ∀ n, (j n : ℝ) ≤ t (u n) - t (b (e n)) := fun n => Nat.floor_le (sub_nonneg.2 (hmono (hu n).1))
  have hj2 : ∀ n, t (u n) - t (b (e n)) < j n + 1 := fun n => Nat.lt_floor_add_one _
  have hTu : ∀ n, t (u n) ∈ Icc (T n) (T n + 1) := fun n => by
    have := hj1 n; have := hj2 n
    constructor <;> simp only [hT] <;> linarith
  have hjc : ∀ n, (j n : ℝ) ≤ t (c (e n)) - t (b (e n)) := fun n => by
    have := hj1 n; have := hmono (hu n).2; linarith
  have hTT₀ : ∀ n, T₀ ≤ T n := fun n => by
    have := (hev (e n) (he n)).1
    have : (0 : ℝ) ≤ j n := Nat.cast_nonneg _
    simp only [hT]; linarith
  set E : Fin N → ℕ := fun n =>
    if Marks.cellAnchor (t (u n)) ω = Marks.cellAnchor (T n) ω then 0 else 1 with hE
  have hEσ : ∀ n, Marks.cellAnchor (t (u n)) ω = Marks.cellAnchor (T n) ω + (E n : ℝ) := fun n => by
    rcases Marks.cellAnchor_eq_or ω (hTu n) with h | h
    · simp [hE, h]
    · by_cases h' : Marks.cellAnchor (t (u n)) ω = Marks.cellAnchor (T n) ω
      · rw [h'] at h; linarith
      · simp [hE, h]
  have hE2 : ∀ n, E n < 2 := fun n => by simp only [hE]; split_ifs <;> norm_num
  set τ₀ : Fin N → ℕ × ℕ := fun n => (j n, E n) with hτ₀
  have hτ₀mem : τ₀ ∈ Fintype.piFinset (fun n : Fin N =>
      Finset.range (⌊Real.exp (L * A (e n))⌋₊ + 1) ×ˢ Finset.range 2) := by
    refine Fintype.mem_piFinset.2 fun n => Finset.mem_product.2 ⟨Finset.mem_range.2 ?_, Finset.mem_range.2 (hE2 n)⟩
    exact Nat.lt_succ_of_le (Nat.le_floor ((hjc n).trans (hev (e n) (he n)).2.2.1))
  have hkey : ∀ n, 1 ≤ ENNReal.ofReal (Real.exp (-(q * (v * A (e n))))) *
      (ENNReal.ofReal (Real.exp (q * (c₃ * radialXi ω.1 (T n)))) *
        R (distDilate (Marks.cellAnchor (T n) ω + E n) ω.2.1) ^ q) := fun n => by
    refine one_le_exp_mul_rpow hq ?_
    calc ENNReal.ofReal (Real.exp (v * A (e n))) < M (t (u n)) ω := hlt n
      _ ≤ _ := hW (T n) (hTT₀ n) (t (u n)) (hTu n)
      _ = _ := by rw [hEσ n]
  have hmemG : ω ∈ anchorSetC ξ e b c A c₁ (H₀ + 2) T₀ j := by
    refine ⟨hg, fun n => ?_, fun n => ?_, fun n => ?_⟩
    · rw [Stationary.tC_of_mem hg, Stationary.tC_of_mem hg]; exact (hev (e n) (he n)).2.1
    · rw [Stationary.tC_of_mem hg, Stationary.tC_of_mem hg]; exact hjc n
    · rw [Stationary.tC_of_mem hg]; exact (hev (e n) (he n)).1
  have hterm : tupleTermC R q ξ (q * c₃) e b c A c₁ (H₀ + 2) T₀ τ₀ ω = ∏ n, (ENNReal.ofReal (Real.exp
      (q * (c₃ * radialXi ω.1 (T n)))) * R (distDilate (Marks.cellAnchor (T n) ω + E n) ω.2.1) ^ q) := by
    rw [Finset.prod_mul_distrib]
    unfold tupleTermC anchorWeightC
    congr 1
    · rw [indicator_of_mem hmemG, Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg fun n _ => (Real.exp_pos _).le]
      refine Finset.prod_congr rfl fun n _ => ?_
      rw [Stationary.tC_of_mem hg]
      congr 2
      ring
    · refine Finset.prod_congr rfl fun n _ => ?_
      unfold tupleScaleC
      rw [Stationary.tC_of_mem hg]
  set p : Fin N → ℝ≥0∞ := fun n => ENNReal.ofReal (Real.exp (-(q * (v * A (e n))))) with hp
  set x : Fin N → ℝ≥0∞ := fun n => ENNReal.ofReal (Real.exp (q * (c₃ * radialXi ω.1 (T n)))) *
    R (distDilate (Marks.cellAnchor (T n) ω + E n) ω.2.1) ^ q with hx
  have hP : ∏ n, p n = ENNReal.ofReal (Real.exp (-(q * v * ∑ i ∈ S, A i))) := by
    simp only [hp]
    rw [← ENNReal.ofReal_prod_of_nonneg fun n _ => (Real.exp_pos _).le, ← Real.exp_sum, hsumS A]
    congr 2
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  calc (1 : ℝ≥0∞) ≤ ∏ n, (p n * x n) := Finset.one_le_prod fun n _ => hkey n
    _ = (∏ n, p n) * ∏ n, x n := Finset.prod_mul_distrib
    _ = ENNReal.ofReal (Real.exp (-(q * v * ∑ i ∈ S, A i))) *
          tupleTermC R q ξ (q * c₃) e b c A c₁ (H₀ + 2) T₀ τ₀ ω := by rw [hP, hterm]
    _ ≤ _ := by
        refine mul_le_mul' le_rfl ?_
        exact Finset.single_le_sum_of_canonicallyOrdered
          (f := fun τ => tupleTermC R q ξ (q * c₃) e b c A c₁ (H₀ + 2) T₀ τ ω) hτ₀mem

/-- `(⌊x⌋₊ + 1) · 2 ≤ 4x` for `x ≥ 1`. -/
theorem floor_add_one_mul_two_le {x : ℝ} (hx : 1 ≤ x) : ((⌊x⌋₊ + 1 : ℕ) : ℝ) * 2 ≤ 4 * x := by
  have h := Nat.floor_le (zero_le_one.trans hx)
  push_cast
  nlinarith

/-- The number of tuples: `|T| ≤ 4^N e^{L Σ A}`. -/
theorem card_tuples_le {N : ℕ} (e : Fin N → ℕ) (A : ℕ → ℝ) {L : ℝ} (hLA : ∀ n, 0 ≤ L * A (e n)) :
    ((Fintype.piFinset (fun n : Fin N =>
        Finset.range (⌊Real.exp (L * A (e n))⌋₊ + 1) ×ˢ Finset.range 2)).card : ℝ) ≤
      4 ^ N * Real.exp (L * ∑ n, A (e n)) := by
  rw [Fintype.card_piFinset]
  push_cast
  have h4 : (4 : ℝ) ^ N = ∏ _n : Fin N, (4 : ℝ) := by simp
  rw [Finset.mul_sum, Real.exp_sum, h4, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun n _ => by positivity) fun n _ => ?_
  rw [Finset.card_product, Finset.card_range, Finset.card_range]
  have := floor_add_one_mul_two_le (Real.one_le_exp (hLA n))
  push_cast at this ⊢
  linarith

/-- **The mark cause** (CD l. 598–609, the radial and the residual factor in one expectation). For `q ≥ 1`, `L ≥ 0`
there is `K ≥ 0` such that for cores `[b_i, c_i]` (`b_i ≥ 0`) with right buffers `[c_i, c_i + c₁ A_i]` (pairwise
disjoint, `A_i > 0`): `P_*(every core starts after `T₀`, has a good right buffer, is short (`≤ e^{L A_i}`) and carries a
mark `> e^{v A_i}`) ≤ K^{|S|} e^{−(q v − L) Σ A}`. The mark process `M` only needs the window bound (4.5) at anchors
`≥ T₀`, with a residual functional `R` whose products at `H₀`-separated scales have moments `K_q^N`. -/
theorem measure_markCause_le_crit (hξ : 0 < ξ) [IsProbabilityMeasure μG] {M : ℝ → envSpace d → ℝ≥0∞}
    {c₃ T₀ H₀ : ℝ} (hc₃ : 0 ≤ c₃) (hH₀ : 1 ≤ H₀) {R : DistRd d → ℝ≥0∞} (hR : Measurable R)
    (hdec : ∀ q : ℝ, 1 ≤ q → ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (N : ℕ) (t : Fin N → ℝ),
      (∀ i j, i ≠ j → H₀ ≤ |t i - t j|) → ∫⁻ g, ∏ i, R (distDilate (t i) g) ^ q ∂μG ≤ K ^ N)
    (hW : ∀ᵐ ω ∂(critLaw d ξ μG), ∀ T : ℝ, T₀ ≤ T → ∀ t ∈ Icc T (T + 1),
      M t ω ≤ ENNReal.ofReal (Real.exp (c₃ * radialXi ω.1 T)) * R (distDilate (Marks.cellAnchor t ω) ω.2.1))
    {q : ℝ} (hq : 1 ≤ q) {L : ℝ} (hL : 0 ≤ L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Finset ℕ) (b c A : ℕ → ℝ) (c₁ v : ℝ), 0 < c₁ →
      (∀ i ∈ S, b i ≤ c i) → (∀ i ∈ S, 0 < A i) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i + c₁ * A i ≤ b j ∨ c j + c₁ * A j ≤ b i) → (∀ i ∈ S, 0 ≤ b i) →
      critLaw d ξ μG {ω | ∀ i ∈ S, T₀ ≤ tClock ξ 0 ω (b i) ∧
          H₀ + 2 ≤ tClock ξ 0 ω (c i + c₁ * A i) - tClock ξ 0 ω (c i) ∧
          tClock ξ 0 ω (c i) - tClock ξ 0 ω (b i) ≤ Real.exp (L * A i) ∧
          ∃ u ∈ Icc (b i) (c i), ENNReal.ofReal (Real.exp (v * A i)) < M (tClock ξ 0 ω u) ω} ≤
        ENNReal.ofReal (K ^ S.card * Real.exp (-((q * v - L) * ∑ i ∈ S, A i))) := by
  classical
  have hq0 : 0 < q := by linarith
  obtain ⟨Kres, hKres, hdecq⟩ := hdec q hq
  obtain ⟨Kξ, hKξ0, hanch⟩ := lintegral_anchorWeightC_le (d := d) (μG := μG) hξ (β := q * c₃) (by positivity)
  refine ⟨4 * Kres.toReal * Kξ, by positivity, fun S b c A c₁ v hc₁ hbc hA hdisj hb0 => ?_⟩
  -- enumeration of `S` in increasing order of `b`
  have hinj : Set.InjOn b S := by
    intro i hi j hj hij
    by_contra hne
    have hpi := mul_pos hc₁ (hA i hi)
    have hpj := mul_pos hc₁ (hA j hj)
    rcases hdisj i hi j hj hne with h | h
    · have := hbc i hi; rw [← hij] at h; linarith
    · have := hbc j hj; rw [hij] at h; linarith
  obtain ⟨e, he, hmono, -, hsumS⟩ := exists_enum_strictMono hinj
  have hsort : ∀ n m : Fin S.card, n < m → c (e n) + c₁ * A (e n) ≤ b (e m) := by
    intro n m hnm
    have hb : b (e n) < b (e m) := hmono hnm
    have hne : e n ≠ e m := fun h => (ne_of_lt hb) (by rw [h])
    rcases hdisj (e n) (he n) (e m) (he m) hne with h | h
    · exact h
    · exfalso
      have := hbc (e m) (he m)
      have := mul_pos hc₁ (hA (e m) (he m))
      linarith
  set Tset := Fintype.piFinset (fun n : Fin S.card =>
    Finset.range (⌊Real.exp (L * A (e n))⌋₊ + 1) ×ˢ Finset.range 2) with hTset
  set Φ : (Fin S.card → ℕ × ℕ) → envSpace d → ℝ≥0∞ := fun τ =>
    tupleTermC R q ξ (q * c₃) e b c A c₁ (H₀ + 2) T₀ τ with hΦ
  have hΦm : ∀ τ, Measurable (Φ τ) := fun τ => measurable_tupleTermC hR q hξ _ e b c A c₁ _ T₀ τ
  set C₀ : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(q * v * ∑ i ∈ S, A i))) with hC₀
  set F : envSpace d → ℝ≥0∞ := fun ω => C₀ * ∑ τ ∈ Tset, Φ τ ω with hF
  have hsumm : Measurable fun ω => ∑ τ ∈ Tset, Φ τ ω := Finset.measurable_sum _ fun τ _ => hΦm τ
  have hFm : Measurable F := measurable_const.mul hsumm
  have hae : ∀ᵐ ω ∂(critLaw d ξ μG),
      ω ∈ {ω | ∀ i ∈ S, T₀ ≤ tClock ξ 0 ω (b i) ∧
          H₀ + 2 ≤ tClock ξ 0 ω (c i + c₁ * A i) - tClock ξ 0 ω (c i) ∧
          tClock ξ 0 ω (c i) - tClock ξ 0 ω (b i) ≤ Real.exp (L * A i) ∧
          ∃ u ∈ Icc (b i) (c i), ENNReal.ofReal (Real.exp (v * A i)) < M (tClock ξ 0 ω u) ω} → 1 ≤ F ω := by
    filter_upwards [Stationary.ae_critGood hξ, hW] with ω hg hWω hev
    exact one_le_sum_tupleTermC hξ hq0 hg hWω he hsumS hev
  refine (measure_le_lintegral_of_ae_one_le hFm.aemeasurable hae).trans ?_
  have hint : ∀ τ ∈ Tset, ∫⁻ ω, Φ τ ω ∂(critLaw d ξ μG) ≤ Kres ^ S.card * ENNReal.ofReal (Kξ ^ S.card) := by
    intro τ hτ
    have hE : ∀ n, (τ n).2 ≤ 1 := fun n => by
      have h := Fintype.mem_piFinset.1 hτ n
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at h
      omega
    have h1 := lintegral_mul_prod_distDilate_crit_le (d := d) (μG := μG) hξ (hR.pow_const q) S.card
      (Sep := fun t => ∀ i j, i ≠ j → H₀ ≤ |t i - t j|) (fun t ht => hdecq S.card t ht)
      (measurable_anchorWeightC hξ (q * c₃) e b c A c₁ (H₀ + 2) T₀ (fun n => (τ n).1))
      (fun n => measurable_tupleScaleC hξ e b (fun n => (τ n).1) (fun n => (τ n).2) n)
      (fun ω g => rfl) (fun n ω g => rfl) ?_
    · refine h1.trans (mul_le_mul' le_rfl ?_)
      exact hanch S.card e b c A c₁ (H₀ + 2) T₀ _ (fun n => hb0 _ (he n)) hsort (by linarith)
    · intro ω hω i j hij
      have hmem : ω ∈ anchorSetC ξ e b c A c₁ (H₀ + 2) T₀ (fun n => (τ n).1) := by
        by_contra hnot
        exact hω (indicator_of_notMem hnot _)
      exact tupleScaleC_sep hξ hsort hE hmem i j hij
  have hcard : (Tset.card : ℝ≥0∞) ≤ ENNReal.ofReal (4 ^ S.card * Real.exp (L * ∑ i ∈ S, A i)) := by
    rw [hsumS A, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (card_tuples_le e A fun n => mul_nonneg hL (hA _ (he n)).le)
  calc ∫⁻ ω, F ω ∂(critLaw d ξ μG)
      = C₀ * ∑ τ ∈ Tset, ∫⁻ ω, Φ τ ω ∂(critLaw d ξ μG) := by
        rw [lintegral_const_mul _ hsumm, lintegral_finsetSum _ fun τ _ => hΦm τ]
    _ ≤ C₀ * ∑ τ ∈ Tset, (Kres ^ S.card * ENNReal.ofReal (Kξ ^ S.card)) := by
        gcongr with τ hτ
        exact hint τ hτ
    _ = C₀ * ((Tset.card : ℝ≥0∞) * (Kres ^ S.card * ENNReal.ofReal (Kξ ^ S.card))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ C₀ * (ENNReal.ofReal (4 ^ S.card * Real.exp (L * ∑ i ∈ S, A i)) *
          (Kres ^ S.card * ENNReal.ofReal (Kξ ^ S.card))) := by gcongr
    _ = ENNReal.ofReal ((4 * Kres.toReal * Kξ) ^ S.card * Real.exp (-((q * v - L) * ∑ i ∈ S, A i))) := by
        rw [show Kres ^ S.card = ENNReal.ofReal (Kres.toReal ^ S.card) by
            rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hKres],
          ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [mul_pow, mul_pow]
        have : Real.exp (-(q * v * ∑ i ∈ S, A i)) * Real.exp (L * ∑ i ∈ S, A i) =
            Real.exp (-((q * v - L) * ∑ i ∈ S, A i)) := by rw [← Real.exp_add]; ring_nf
        rw [← this]
        ring

/-! ### Enumerations -/

/-- Products over `S` as products over `range |S|` along an enumeration. -/
theorem prod_enum_eq {S : Finset ℕ} {e : Fin S.card → ℕ} (he : ∀ n, e n ∈ S) (hinj : Function.Injective e)
    (f : ℕ → ℝ≥0∞) :
    ∏ i ∈ S, f i = ∏ k ∈ Finset.range S.card, (if h : k < S.card then f (e ⟨k, h⟩) else 1) := by
  have himg : Finset.univ.image e = S := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hx
      exact he n
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have h1 : ∏ i ∈ S, f i = ∏ n : Fin S.card, f (e n) := by
    conv_lhs => rw [← himg]
    rw [Finset.prod_image fun a _ b _ h => hinj h]
  rw [h1, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [Fin.is_lt, ↓reduceDIte, Fin.eta]

/-! ### The long-core cause (CD l. 598–601: (4.1) and Markov's inequality; R5) -/

/-- **Long cores** (CD l. 598–599, via the R5 headline (4.1') with `b = 1/4` and Markov's inequality): for `g₀ > 0` there
is `C ≥ 0` such that for cores `[b_i, c_i]` with gaps `≥ g₀` and thresholds `Λ_i ≥ 0`,
`P_*(t(c_i) − t(b_i) > Λ_i ∀ i ∈ S) ≤ ∏_i C (1 + |I_i|)^{1/2} (1 + Λ_i)^{−1/4}`. The extra hypothesis `hR5` is the R5 plan
headline `lintegral_prod_duration_rpow_le_crit`, verbatim and universally closed. -/
theorem measure_longCores_le_crit_of
    (hR5 : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ {b g₀ : ℝ}, 0 < b → b < 1 / 2 → 0 < g₀ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (bi ci : ℕ → ℝ), (∀ i < n, bi i ≤ ci i) →
        (∀ i, i + 1 < n → ci i + g₀ ≤ bi (i + 1)) →
        ∫⁻ ω, ∏ i ∈ Finset.range n, ENNReal.ofReal ((1 + (tClock ξ 0 ω (ci i) - tClock ξ 0 ω (bi i))) ^ b)
            ∂(critLaw d ξ μG) ≤
          ∏ i ∈ Finset.range n, ENNReal.ofReal (C * (1 + (ci i - bi i)) ^ (2 * b)))
    [NeZero d] (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) {g₀ : ℝ} (hg₀ : 0 < g₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset ℕ) (b c Λ : ℕ → ℝ), (∀ i ∈ S, b i ≤ c i) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i + g₀ ≤ b j ∨ c j + g₀ ≤ b i) → (∀ i ∈ S, 0 ≤ Λ i) →
      critLaw d ξ μG {ω | ∀ i ∈ S, Λ i < tClock ξ 0 ω (c i) - tClock ξ 0 ω (b i)} ≤
        ∏ i ∈ S, ENNReal.ofReal (C * (1 + (c i - b i)) ^ (2 * (1 / 4 : ℝ)) * (1 + Λ i) ^ (-(1 / 4 : ℝ))) := by
  classical
  obtain ⟨C, hC, hR⟩ := hR5 hξ hG (b := 1 / 4) (g₀ := g₀) (by norm_num) (by norm_num) hg₀
  refine ⟨C, hC, fun S b c Λ hbc hdisj hΛ => ?_⟩
  have hinj : Set.InjOn b S := by
    intro i hi j hj hij
    by_contra hne
    rcases hdisj i hi j hj hne with h | h
    · have := hbc i hi; rw [← hij] at h; linarith
    · have := hbc j hj; rw [hij] at h; linarith
  obtain ⟨e, he, hmono, heinj, -⟩ := exists_enum_strictMono hinj
  set bi : ℕ → ℝ := fun k => if h : k < S.card then b (e ⟨k, h⟩) else 0 with hbi
  set ci : ℕ → ℝ := fun k => if h : k < S.card then c (e ⟨k, h⟩) else 0 with hci
  have hbci : ∀ k < S.card, bi k ≤ ci k := fun k hk => by
    simp only [hbi, hci, hk, ↓reduceDIte]; exact hbc _ (he _)
  have hgap : ∀ k, k + 1 < S.card → ci k + g₀ ≤ bi (k + 1) := fun k hk => by
    have hk' : k < S.card := by omega
    simp only [hbi, hci, hk, hk', ↓reduceDIte]
    have hlt : b (e ⟨k, hk'⟩) < b (e ⟨k + 1, hk⟩) := hmono (Fin.mk_lt_mk.2 (Nat.lt_succ_self k))
    have hne : e ⟨k, hk'⟩ ≠ e ⟨k + 1, hk⟩ := fun h => (ne_of_lt hlt) (by rw [h])
    rcases hdisj _ (he _) _ (he _) hne with h | h
    · exact h
    · exfalso
      have := hbc _ (he ⟨k + 1, hk⟩)
      linarith
  set X : envSpace d → ℝ≥0∞ := fun ω =>
    ∏ i ∈ S, ENNReal.ofReal ((1 + (tClock ξ 0 ω (c i) - tClock ξ 0 ω (b i))) ^ (1 / 4 : ℝ)) with hX
  set W : ℝ≥0∞ := ∏ i ∈ S, ENNReal.ofReal ((1 + Λ i) ^ (-(1 / 4 : ℝ))) with hW
  have hXm : AEMeasurable X (critLaw d ξ μG) := by
    rw [hX]
    refine Finset.aemeasurable_fun_prod _ fun i _ => ENNReal.measurable_ofReal.comp_aemeasurable ?_
    exact (aemeasurable_const.add ((aemeasurable_tClock_at hξ _).sub (aemeasurable_tClock_at hξ _))).pow_const _
  have hae : ∀ᵐ ω ∂(critLaw d ξ μG),
      ω ∈ {ω | ∀ i ∈ S, Λ i < tClock ξ 0 ω (c i) - tClock ξ 0 ω (b i)} → 1 ≤ X ω * W := by
    refine Filter.Eventually.of_forall fun ω hω => ?_
    rw [hX, hW, ← Finset.prod_mul_distrib]
    refine Finset.one_le_prod fun i hi => ?_
    have h1 := hω i hi
    have h2 := hΛ i hi
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _), ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : (1 + Λ i) ^ (1 / 4 : ℝ) ≤ (1 + (tClock ξ 0 ω (c i) - tClock ξ 0 ω (b i))) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have h4 : (1 + Λ i) ^ (1 / 4 : ℝ) * (1 + Λ i) ^ (-(1 / 4 : ℝ)) = 1 := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    have h5 : 0 ≤ (1 + Λ i) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (by linarith) _
    nlinarith
  refine (measure_le_lintegral_of_ae_one_le (hXm.mul_const W) hae).trans ?_
  rw [lintegral_mul_const'' _ hXm]
  have hXeq : ∀ ω, X ω = ∏ k ∈ Finset.range S.card,
      ENNReal.ofReal ((1 + (tClock ξ 0 ω (ci k) - tClock ξ 0 ω (bi k))) ^ (1 / 4 : ℝ)) := fun ω => by
    rw [hX]
    beta_reduce
    rw [prod_enum_eq he heinj]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk' : k < S.card := Finset.mem_range.1 hk
    simp only [hbi, hci, hk', ↓reduceDIte]
  have hbound := hR S.card bi ci hbci hgap
  have hrhs : ∏ k ∈ Finset.range S.card, ENNReal.ofReal (C * (1 + (ci k - bi k)) ^ (2 * (1 / 4 : ℝ))) =
      ∏ i ∈ S, ENNReal.ofReal (C * (1 + (c i - b i)) ^ (2 * (1 / 4 : ℝ))) := by
    rw [prod_enum_eq he heinj]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk' : k < S.card := Finset.mem_range.1 hk
    simp only [hbi, hci, hk', ↓reduceDIte]
  calc (∫⁻ ω, X ω ∂(critLaw d ξ μG)) * W
      ≤ (∏ i ∈ S, ENNReal.ofReal (C * (1 + (c i - b i)) ^ (2 * (1 / 4 : ℝ)))) * W := by
        refine mul_le_mul' ?_ le_rfl
        simp_rw [hXeq]
        rw [← hrhs]
        exact hbound
    _ = _ := by
        rw [hW, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [← ENNReal.ofReal_mul (by
          have := hbc i hi
          exact mul_nonneg hC (Real.rpow_nonneg (by linarith) _))]

/-! ### The bad-buffer cause (CD l. 594–596: (4.2), applied to left and right buffers; R6) -/

/-- **Bad buffers** (CD l. 594–596, via the R6 headline (4.2') applied to the left buffer `[b_i − c₁A_i, b_i]` or the
right buffer `[c_i, c_i + c₁A_i]` of each core, `2^{|S|}` choices). The extra hypothesis `hR6` is the R6 plan headline
`measure_short_buffers_le_crit`, verbatim and universally closed. -/
theorem measure_badBuffers_le_crit_of
    (hR6 : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ {D c₁ B' : ℝ}, 1 ≤ D → 0 < c₁ → 0 < B' →
      ∃ A₀ C₁ : ℝ, 0 < A₀ ∧ 0 ≤ C₁ ∧ ∀ (S : Finset ℕ) (c A : ℕ → ℝ), (∀ i ∈ S, A₀ ≤ A i) →
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i + c₁ * A i ≤ c j ∨ c j + c₁ * A j ≤ c i) →
        critLaw d ξ μG {ω | ∀ i ∈ S, tClock ξ 0 ω (c i + c₁ * A i) - tClock ξ 0 ω (c i) < D} ≤
          ENNReal.ofReal (C₁ * Real.exp (-(B' * ∑ i ∈ S, A i))))
    [NeZero d] (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG)
    {D c₁ B' : ℝ} (hD : 1 ≤ D) (hc₁ : 0 < c₁) (hB' : 0 < B') :
    ∃ A₀ C₁ : ℝ, 0 < A₀ ∧ 0 ≤ C₁ ∧ ∀ (S : Finset ℕ) (b c A : ℕ → ℝ), (∀ i ∈ S, A₀ ≤ A i) →
      (∀ i ∈ S, b i ≤ c i) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i + c₁ * A i ≤ b j - c₁ * A j ∨ c j + c₁ * A j ≤ b i - c₁ * A i) →
      critLaw d ξ μG {ω | ∀ i ∈ S, tClock ξ 0 ω (b i) - tClock ξ 0 ω (b i - c₁ * A i) < D ∨
          tClock ξ 0 ω (c i + c₁ * A i) - tClock ξ 0 ω (c i) < D} ≤
        ENNReal.ofReal (2 ^ S.card * C₁ * Real.exp (-(B' * ∑ i ∈ S, A i))) := by
  classical
  obtain ⟨A₀, C₁, hA₀, hC₁, h6⟩ := hR6 hξ hG hD hc₁ hB'
  refine ⟨A₀, C₁, hA₀, hC₁, fun S b c A hA hbc hdisj => ?_⟩
  have hA0 : ∀ i ∈ S, 0 ≤ A i := fun i hi => hA₀.le.trans (hA i hi)
  set st : Finset ℕ → ℕ → ℝ := fun T i => if i ∈ T then b i - c₁ * A i else c i with hst
  have hcover : {ω : envSpace d | ∀ i ∈ S, tClock ξ 0 ω (b i) - tClock ξ 0 ω (b i - c₁ * A i) < D ∨
      tClock ξ 0 ω (c i + c₁ * A i) - tClock ξ 0 ω (c i) < D} ⊆
      ⋃ T ∈ S.powerset, {ω | ∀ i ∈ S, tClock ξ 0 ω (st T i + c₁ * A i) - tClock ξ 0 ω (st T i) < D} := by
    intro ω hω
    refine mem_iUnion₂.2 ⟨S.filter fun i => tClock ξ 0 ω (b i) - tClock ξ 0 ω (b i - c₁ * A i) < D,
      Finset.mem_powerset.2 (Finset.filter_subset _ _), fun i hi => ?_⟩
    by_cases hL : tClock ξ 0 ω (b i) - tClock ξ 0 ω (b i - c₁ * A i) < D
    · have hmem : i ∈ S.filter fun i => tClock ξ 0 ω (b i) - tClock ξ 0 ω (b i - c₁ * A i) < D :=
        Finset.mem_filter.2 ⟨hi, hL⟩
      simp only [hst, hmem, ↓reduceIte, sub_add_cancel]
      exact hL
    · have hmem : i ∉ S.filter fun i => tClock ξ 0 ω (b i) - tClock ξ 0 ω (b i - c₁ * A i) < D :=
        fun h => hL (Finset.mem_filter.1 h).2
      simp only [hst, hmem, ↓reduceIte]
      exact (hω i hi).resolve_left hL
  have hterm : ∀ T ∈ S.powerset, critLaw d ξ μG
      {ω | ∀ i ∈ S, tClock ξ 0 ω (st T i + c₁ * A i) - tClock ξ 0 ω (st T i) < D} ≤
        ENNReal.ofReal (C₁ * Real.exp (-(B' * ∑ i ∈ S, A i))) := by
    intro T _
    refine h6 S (st T) A hA fun i hi j hj hij => ?_
    have hup : ∀ k ∈ S, st T k + c₁ * A k ≤ c k + c₁ * A k := fun k hk => by
      simp only [hst]; split_ifs
      · have := hbc k hk; have := mul_nonneg hc₁.le (hA0 k hk); linarith
      · exact le_rfl
    have hlo : ∀ k ∈ S, b k - c₁ * A k ≤ st T k := fun k hk => by
      simp only [hst]; split_ifs
      · exact le_rfl
      · have := hbc k hk; have := mul_nonneg hc₁.le (hA0 k hk); linarith
    rcases hdisj i hi j hj hij with h | h
    · left; linarith [hup i hi, hlo j hj]
    · right; linarith [hup j hj, hlo i hi]
  calc critLaw d ξ μG _ ≤ critLaw d ξ μG
        (⋃ T ∈ S.powerset, {ω | ∀ i ∈ S, tClock ξ 0 ω (st T i + c₁ * A i) - tClock ξ 0 ω (st T i) < D}) :=
        measure_mono hcover
    _ ≤ ∑ T ∈ S.powerset, critLaw d ξ μG
          {ω | ∀ i ∈ S, tClock ξ 0 ω (st T i + c₁ * A i) - tClock ξ 0 ω (st T i) < D} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _T ∈ S.powerset, ENNReal.ofReal (C₁ * Real.exp (-(B' * ∑ i ∈ S, A i))) := Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (2 ^ S.card * C₁ * Real.exp (-(B' * ∑ i ∈ S, A i))) := by
        rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        push_cast
        ring

/-! ### Parameter choice and assembly (CD l. 590–610) -/

/-- The long-core factor (CD l. 599–600 with `L = 12B + 4`): `C (1 + |I|)^{1/2} (1 + e^{LA})^{-1/4} ≤ C(1+c₀) e^{-3BA}`
for `0 ≤ |I| ≤ c₀ A`. -/
theorem longCore_factor_le {C c₀ B A x : ℝ} (hC : 0 ≤ C) (hc₀ : 0 ≤ c₀) (hA : 0 ≤ A) (hx : 0 ≤ x)
    (hxA : x ≤ c₀ * A) :
    C * (1 + x) ^ (2 * (1 / 4 : ℝ)) * (1 + Real.exp ((12 * B + 4) * A)) ^ (-(1 / 4 : ℝ)) ≤
      C * (1 + c₀) * Real.exp (-(3 * B * A)) := by
  have h1 : (1 + x) ^ (2 * (1 / 4 : ℝ)) ≤ (1 + c₀) * Real.exp A := by
    calc (1 + x) ^ (2 * (1 / 4 : ℝ)) ≤ (1 + x) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = 1 + x := Real.rpow_one _
      _ ≤ (1 + c₀) * (A + 1) := by nlinarith
      _ ≤ (1 + c₀) * Real.exp A := mul_le_mul_of_nonneg_left (Real.add_one_le_exp A) (by linarith)
  have h2 : (1 + Real.exp ((12 * B + 4) * A)) ^ (-(1 / 4 : ℝ)) ≤ Real.exp (-((3 * B + 1) * A)) := by
    calc (1 + Real.exp ((12 * B + 4) * A)) ^ (-(1 / 4 : ℝ)) ≤ (Real.exp ((12 * B + 4) * A)) ^ (-(1 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) (by linarith) (by norm_num)
      _ = Real.exp (-((3 * B + 1) * A)) := by rw [← Real.exp_mul]; congr 1; ring
  have h3 : 0 ≤ (1 + Real.exp ((12 * B + 4) * A)) ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_nonneg (by positivity) _
  calc C * (1 + x) ^ (2 * (1 / 4 : ℝ)) * (1 + Real.exp ((12 * B + 4) * A)) ^ (-(1 / 4 : ℝ))
      ≤ C * ((1 + c₀) * Real.exp A) * Real.exp (-((3 * B + 1) * A)) := by
        gcongr
    _ = C * (1 + c₀) * Real.exp (-(3 * B * A)) := by
        rw [mul_assoc C, mul_assoc, mul_assoc, ← Real.exp_add]; congr 3; ring

/-- `γ^n · e^{-3BΣ_k} ≤ γ^m · e^{-BΣ}` when `n ≤ m`, `γ ≥ 1`, `3Σ_k ≥ Σ`. -/
theorem part_bound_le {γ B Sk St : ℝ} {n m : ℕ} (hγ : 1 ≤ γ) (hB : 0 < B) (hnm : n ≤ m) (h3 : St ≤ 3 * Sk) :
    γ ^ n * Real.exp (-(3 * B * Sk)) ≤ γ ^ m * Real.exp (-(B * St)) :=
  mul_le_mul (pow_le_pow_right₀ hγ hnm) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le
    (pow_nonneg (by linarith) _)

/-- **Lemma 4.3 at `a = 0` for the origin `u₀ = 0`** (CD l. 590–610), for an abstract mark process `M` satisfying the
forward window bound `hW` (the a = 0 form of (4.5), CD l. 563–567) with a decoupling residual `R` (`hdec`, CD l. 568–572).
Causes: a bad buffer ((4.2'), `hR6`), a long core ((4.1'), `hR5`), or a mark exceedance on a short core with good
buffers (`measure_markCause_le_crit`). The parameters are `B' = 3B`, `L = 12B + 4`, `q = (3B + L)/v + 1`,
`D = max T₀ (H₀ + 2)`. -/
theorem measure_marks_origin_le_crit_of
    (hR5 : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ {b g₀ : ℝ}, 0 < b → b < 1 / 2 → 0 < g₀ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (bi ci : ℕ → ℝ), (∀ i < n, bi i ≤ ci i) →
        (∀ i, i + 1 < n → ci i + g₀ ≤ bi (i + 1)) →
        ∫⁻ ω, ∏ i ∈ Finset.range n, ENNReal.ofReal ((1 + (tClock ξ 0 ω (ci i) - tClock ξ 0 ω (bi i))) ^ b)
            ∂(critLaw d ξ μG) ≤
          ∏ i ∈ Finset.range n, ENNReal.ofReal (C * (1 + (ci i - bi i)) ^ (2 * b)))
    (hR6 : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ {D c₁ B' : ℝ}, 1 ≤ D → 0 < c₁ → 0 < B' →
      ∃ A₀ C₁ : ℝ, 0 < A₀ ∧ 0 ≤ C₁ ∧ ∀ (S : Finset ℕ) (c A : ℕ → ℝ), (∀ i ∈ S, A₀ ≤ A i) →
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i + c₁ * A i ≤ c j ∨ c j + c₁ * A j ≤ c i) →
        critLaw d ξ μG {ω | ∀ i ∈ S, tClock ξ 0 ω (c i + c₁ * A i) - tClock ξ 0 ω (c i) < D} ≤
          ENNReal.ofReal (C₁ * Real.exp (-(B' * ∑ i ∈ S, A i))))
    [NeZero d] (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG)
    {M : ℝ → envSpace d → ℝ≥0∞} {c₃ T₀ H₀ : ℝ} (hc₃ : 0 ≤ c₃) (hH₀ : 1 ≤ H₀) {R : DistRd d → ℝ≥0∞}
    (hR : Measurable R)
    (hdec : ∀ q : ℝ, 1 ≤ q → ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (N : ℕ) (t : Fin N → ℝ),
      (∀ i j, i ≠ j → H₀ ≤ |t i - t j|) → ∫⁻ g, ∏ i, R (distDilate (t i) g) ^ q ∂μG ≤ K ^ N)
    (hW : ∀ᵐ ω ∂(critLaw d ξ μG), ∀ T : ℝ, T₀ ≤ T → ∀ t ∈ Icc T (T + 1),
      M t ω ≤ ENNReal.ofReal (Real.exp (c₃ * radialXi ω.1 T)) * R (distDilate (Marks.cellAnchor t ω) ω.2.1))
    {c₀ c₁ v B : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hv : 0 < v) (hB : 0 < B) :
    ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 ≤ C ∧ ∀ (S : Finset ℕ) (b c A : ℕ → ℝ),
      (∀ i ∈ S, b i ≤ c i) → (∀ i ∈ S, c i - b i ≤ c₀ * A i) → (∀ i ∈ S, A₀ ≤ A i) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i + c₁ * A i ≤ b j - c₁ * A j ∨ c j + c₁ * A j ≤ b i - c₁ * A i) →
      (∀ i ∈ S, 0 ≤ b i - c₁ * A i) →
      critLaw d ξ μG {ω | ∀ i ∈ S, ∃ u ∈ Icc (b i) (c i),
          ENNReal.ofReal (Real.exp (v * A i)) < M (tClock ξ 0 ω u) ω} ≤
        ENNReal.ofReal (C ^ S.card * Real.exp (-(B * ∑ i ∈ S, A i))) := by
  classical
  set L : ℝ := 12 * B + 4 with hLdef
  have hL0 : 0 ≤ L := by rw [hLdef]; linarith
  set q : ℝ := (3 * B + L) / v + 1 with hqdef
  have hq : 1 ≤ q := by rw [hqdef]; have : 0 ≤ (3 * B + L) / v := by positivity
                        linarith
  have hqv : q * v - L = 3 * B + v := by
    rw [hqdef, add_mul, div_mul_cancel₀ _ hv.ne']; ring
  obtain ⟨K₃, hK₃, hmark⟩ := measure_markCause_le_crit (d := d) (μG := μG) hξ hc₃ hH₀ hR hdec hW hq hL0
  obtain ⟨C₅, hC₅, hlong⟩ := measure_longCores_le_crit_of hR5 (d := d) (μG := μG) hξ hG hc₁
  set D : ℝ := max T₀ (H₀ + 2) with hDdef
  have hD : 1 ≤ D := le_max_of_le_right (by linarith)
  obtain ⟨A₆, C₁, hA₆, hC₁, hbad⟩ :=
    measure_badBuffers_le_crit_of hR6 (d := d) (μG := μG) hξ hG hD hc₁ (B' := 3 * B) (by positivity)
  set γ : ℝ := max (max 1 (2 * max 1 C₁)) (max (C₅ * (1 + c₀)) K₃) with hγdef
  have hγ1 : 1 ≤ γ := le_max_of_le_left (le_max_left _ _)
  have hγC₁ : 2 * max 1 C₁ ≤ γ := le_max_of_le_left (le_max_right _ _)
  have hγC₅ : C₅ * (1 + c₀) ≤ γ := le_max_of_le_right (le_max_left _ _)
  have hγK₃ : K₃ ≤ γ := le_max_of_le_right (le_max_right _ _)
  refine ⟨max A₆ 1, 4 * γ, lt_max_of_lt_right one_pos, by positivity,
    fun S b c A hbc hcore hA hdisj hu₀ => ?_⟩
  have hA1 : ∀ i ∈ S, 1 ≤ A i := fun i hi => (le_max_right _ _).trans (hA i hi)
  have hA0 : ∀ i ∈ S, 0 ≤ A i := fun i hi => zero_le_one.trans (hA1 i hi)
  have hA6 : ∀ i ∈ S, A₆ ≤ A i := fun i hi => (le_max_left _ _).trans (hA i hi)
  -- the three cause events
  set F₁ : Finset ℕ → Set (envSpace d) := fun S₁ => {ω | ∀ i ∈ S₁,
    tClock ξ 0 ω (b i) - tClock ξ 0 ω (b i - c₁ * A i) < D ∨
      tClock ξ 0 ω (c i + c₁ * A i) - tClock ξ 0 ω (c i) < D} with hF₁
  set F₂ : Finset ℕ → Set (envSpace d) := fun S₂ => {ω | ∀ i ∈ S₂,
    Real.exp (L * A i) < tClock ξ 0 ω (c i) - tClock ξ 0 ω (b i)} with hF₂
  set F₃ : Finset ℕ → Set (envSpace d) := fun S₃ => {ω | ∀ i ∈ S₃, T₀ ≤ tClock ξ 0 ω (b i) ∧
    H₀ + 2 ≤ tClock ξ 0 ω (c i + c₁ * A i) - tClock ξ 0 ω (c i) ∧
    tClock ξ 0 ω (c i) - tClock ξ 0 ω (b i) ≤ Real.exp (L * A i) ∧
    ∃ u ∈ Icc (b i) (c i), ENNReal.ofReal (Real.exp (v * A i)) < M (tClock ξ 0 ω u) ω} with hF₃
  set y : ℝ := γ ^ S.card * Real.exp (-(B * ∑ i ∈ S, A i)) with hy
  -- covering
  have hcover : {ω | ∀ i ∈ S, ∃ u ∈ Icc (b i) (c i),
      ENNReal.ofReal (Real.exp (v * A i)) < M (tClock ξ 0 ω u) ω} ≤ᵐ[critLaw d ξ μG]
      ⋃ S₁ ∈ S.powerset, ⋃ S₂ ∈ (S \ S₁).powerset, F₁ S₁ ∩ F₂ S₂ ∩ F₃ ((S \ S₁) \ S₂) := by
    filter_upwards [Stationary.ae_critGood hξ] with ω hg hω
    have hω' : ∀ i ∈ S, ∃ u ∈ Icc (b i) (c i), ENNReal.ofReal (Real.exp (v * A i)) < M (tClock ξ 0 ω u) ω := hω
    set S₁ := S.filter fun i => tClock ξ 0 ω (b i) - tClock ξ 0 ω (b i - c₁ * A i) < D ∨
      tClock ξ 0 ω (c i + c₁ * A i) - tClock ξ 0 ω (c i) < D with hS₁
    set S₂ := (S \ S₁).filter fun i => Real.exp (L * A i) < tClock ξ 0 ω (c i) - tClock ξ 0 ω (b i) with hS₂
    simp only [mem_iUnion, exists_prop]
    refine ⟨S₁, Finset.mem_powerset.2 (Finset.filter_subset _ _), S₂,
      Finset.mem_powerset.2 (Finset.filter_subset _ _), ⟨⟨fun i hi => (Finset.mem_filter.1 hi).2,
        fun i hi => (Finset.mem_filter.1 hi).2⟩, fun i hi => ?_⟩⟩
    have hi' := Finset.mem_sdiff.1 hi
    have hiS1 := Finset.mem_sdiff.1 hi'.1
    have hiS : i ∈ S := hiS1.1
    have hnbad : ¬ (tClock ξ 0 ω (b i) - tClock ξ 0 ω (b i - c₁ * A i) < D ∨
        tClock ξ 0 ω (c i + c₁ * A i) - tClock ξ 0 ω (c i) < D) :=
      fun h => hiS1.2 (Finset.mem_filter.2 ⟨hiS, h⟩)
    have hnlong : ¬ Real.exp (L * A i) < tClock ξ 0 ω (c i) - tClock ξ 0 ω (b i) :=
      fun h => hi'.2 (Finset.mem_filter.2 ⟨hi'.1, h⟩)
    push Not at hnbad hnlong
    have ht0 : 0 ≤ tClock ξ 0 ω (b i - c₁ * A i) := tClock_nonneg_crit hξ hg (hu₀ i hiS)
    refine ⟨?_, ?_, hnlong, hω' i hiS⟩
    · have : T₀ ≤ D := le_max_left _ _
      linarith [hnbad.1]
    · have : H₀ + 2 ≤ D := le_max_right _ _
      linarith [hnbad.2]
  -- the bound for each partition
  have hterm : ∀ S₁ ∈ S.powerset, ∀ S₂ ∈ (S \ S₁).powerset,
      critLaw d ξ μG (F₁ S₁ ∩ F₂ S₂ ∩ F₃ ((S \ S₁) \ S₂)) ≤ ENNReal.ofReal y := by
    intro S₁ hS₁ S₂ hS₂
    have hS₁S : S₁ ⊆ S := Finset.mem_powerset.1 hS₁
    have hS₂S : S₂ ⊆ S \ S₁ := Finset.mem_powerset.1 hS₂
    set S₃ := (S \ S₁) \ S₂ with hS₃
    have hS₃S : S₃ ⊆ S := (Finset.sdiff_subset).trans Finset.sdiff_subset
    have hS₂S' : S₂ ⊆ S := hS₂S.trans Finset.sdiff_subset
    have hsum : ∑ i ∈ S, A i = ∑ i ∈ S₁, A i + ∑ i ∈ S₂, A i + ∑ i ∈ S₃, A i := by
      rw [← Finset.sum_sdiff hS₁S, ← Finset.sum_sdiff hS₂S]; ring
    have hn0 : ∀ T ⊆ S, 0 ≤ ∑ i ∈ T, A i := fun T hT => Finset.sum_nonneg fun i hi => hA0 i (hT hi)
    -- bound on each cause
    have hP₁ : critLaw d ξ μG (F₁ S₁) ≤
        ENNReal.ofReal (γ ^ S₁.card * Real.exp (-(3 * B * ∑ i ∈ S₁, A i))) := by
      rcases S₁.eq_empty_or_nonempty with h | h
      · subst h
        simp only [Finset.card_empty, pow_zero, Finset.sum_empty, mul_zero, neg_zero, Real.exp_zero, mul_one,
          ENNReal.ofReal_one]
        have := isProbabilityMeasure_critLaw hξ μG
        exact prob_le_one
      · refine (hbad S₁ b c A (fun i hi => hA6 i (hS₁S hi)) (fun i hi => hbc i (hS₁S hi))
          (fun i hi j hj hij => hdisj i (hS₁S hi) j (hS₁S hj) hij)).trans (ENNReal.ofReal_le_ofReal ?_)
        have hn : S₁.card ≠ 0 := (Finset.card_pos.2 h).ne'
        have hm1 : 1 ≤ max 1 C₁ := le_max_left _ _
        have hC₁m : C₁ ≤ (max 1 C₁) ^ S₁.card := (le_max_right _ _).trans (le_self_pow₀ hm1 hn)
        have : (2 : ℝ) ^ S₁.card * C₁ ≤ γ ^ S₁.card := by
          calc (2 : ℝ) ^ S₁.card * C₁ ≤ 2 ^ S₁.card * (max 1 C₁) ^ S₁.card := by gcongr
            _ = (2 * max 1 C₁) ^ S₁.card := (mul_pow _ _ _).symm
            _ ≤ γ ^ S₁.card := pow_le_pow_left₀ (by positivity) hγC₁ _
        exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
    have hP₂ : critLaw d ξ μG (F₂ S₂) ≤
        ENNReal.ofReal (γ ^ S₂.card * Real.exp (-(3 * B * ∑ i ∈ S₂, A i))) := by
      have hl := hlong S₂ b c (fun i => Real.exp (L * A i)) (fun i hi => hbc i (hS₂S' hi))
        (fun i hi j hj hij => by
          rcases hdisj i (hS₂S' hi) j (hS₂S' hj) hij with h | h
          · left
            have := mul_nonneg hc₁.le (hA0 j (hS₂S' hj))
            have := hA1 i (hS₂S' hi)
            nlinarith
          · right
            have := mul_nonneg hc₁.le (hA0 i (hS₂S' hi))
            have := hA1 j (hS₂S' hj)
            nlinarith)
        (fun i _ => (Real.exp_pos _).le)
      refine hl.trans ?_
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i hi => by
        have := hbc i (hS₂S' hi)
        exact mul_nonneg (mul_nonneg hC₅ (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg (by positivity) _))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun i hi => ?_) (fun i hi => ?_)
      · have := hbc i (hS₂S' hi)
        exact mul_nonneg (mul_nonneg hC₅ (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg (by positivity) _)
      · have hle := longCore_factor_le (B := B) hC₅ hc₀.le (hA0 i (hS₂S' hi)) (by linarith [hbc i (hS₂S' hi)])
          (hcore i (hS₂S' hi))
        rw [hLdef]
        refine hle.trans ?_
        rw [show -(3 * B * A i) = -(3 * B * A i) from rfl]
        exact mul_le_mul_of_nonneg_right hγC₅ (Real.exp_pos _).le
    have hP₃ : critLaw d ξ μG (F₃ S₃) ≤
        ENNReal.ofReal (γ ^ S₃.card * Real.exp (-(3 * B * ∑ i ∈ S₃, A i))) := by
      refine (hmark S₃ b c A c₁ v hc₁ (fun i hi => hbc i (hS₃S hi))
        (fun i hi => one_pos.trans_le (hA1 i (hS₃S hi)))
        (fun i hi j hj hij => by
          rcases hdisj i (hS₃S hi) j (hS₃S hj) hij with h | h
          · left; have := mul_nonneg hc₁.le (hA0 j (hS₃S hj)); linarith
          · right; have := mul_nonneg hc₁.le (hA0 i (hS₃S hi)); linarith)
        (fun i hi => by have := hu₀ i (hS₃S hi); have := mul_nonneg hc₁.le (hA0 i (hS₃S hi)); linarith)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      rw [hqv]
      have h3 := hn0 S₃ hS₃S
      exact mul_le_mul (pow_le_pow_left₀ hK₃ hγK₃ _) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le
        (pow_nonneg (by linarith) _)
    -- the minimum of the three bounds
    have hP : ∀ (T : Finset ℕ) (F : Set (envSpace d)), T ⊆ S → ∑ i ∈ S, A i ≤ 3 * ∑ i ∈ T, A i →
        F₁ S₁ ∩ F₂ S₂ ∩ F₃ S₃ ⊆ F →
        critLaw d ξ μG F ≤ ENNReal.ofReal (γ ^ T.card * Real.exp (-(3 * B * ∑ i ∈ T, A i))) →
        critLaw d ξ μG (F₁ S₁ ∩ F₂ S₂ ∩ F₃ S₃) ≤ ENNReal.ofReal y := by
      intro T F hT h3 hF hPF
      refine (measure_mono hF).trans (hPF.trans (ENNReal.ofReal_le_ofReal ?_))
      exact part_bound_le hγ1 hB (Finset.card_le_card hT) h3
    by_cases h1 : ∑ i ∈ S, A i ≤ 3 * ∑ i ∈ S₁, A i
    · exact hP S₁ _ hS₁S h1 (fun ω hω => hω.1.1) hP₁
    by_cases h2 : ∑ i ∈ S, A i ≤ 3 * ∑ i ∈ S₂, A i
    · exact hP S₂ _ hS₂S' h2 (fun ω hω => hω.1.2) hP₂
    have h3 : ∑ i ∈ S, A i ≤ 3 * ∑ i ∈ S₃, A i := by push Not at h1 h2; linarith
    exact hP S₃ _ hS₃S h3 (fun ω hω => hω.2) hP₃
  -- summing over the partitions
  calc critLaw d ξ μG _ ≤ critLaw d ξ μG
        (⋃ S₁ ∈ S.powerset, ⋃ S₂ ∈ (S \ S₁).powerset, F₁ S₁ ∩ F₂ S₂ ∩ F₃ ((S \ S₁) \ S₂)) :=
        measure_mono_ae hcover
    _ ≤ ∑ S₁ ∈ S.powerset, critLaw d ξ μG
          (⋃ S₂ ∈ (S \ S₁).powerset, F₁ S₁ ∩ F₂ S₂ ∩ F₃ ((S \ S₁) \ S₂)) := measure_biUnion_finset_le _ _
    _ ≤ ∑ S₁ ∈ S.powerset, ∑ S₂ ∈ (S \ S₁).powerset,
          critLaw d ξ μG (F₁ S₁ ∩ F₂ S₂ ∩ F₃ ((S \ S₁) \ S₂)) :=
        Finset.sum_le_sum fun _ _ => measure_biUnion_finset_le _ _
    _ ≤ ∑ S₁ ∈ S.powerset, ∑ _S₂ ∈ (S \ S₁).powerset, ENNReal.ofReal y :=
        Finset.sum_le_sum fun S₁ hS₁ => Finset.sum_le_sum fun S₂ hS₂ => hterm S₁ hS₁ S₂ hS₂
    _ ≤ ∑ _S₁ ∈ S.powerset, (2 : ℝ≥0∞) ^ S.card * ENNReal.ofReal y := by
        refine Finset.sum_le_sum fun S₁ _ => ?_
        rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        exact mul_le_mul' (pow_le_pow_right₀ (by norm_num) (Finset.card_le_card Finset.sdiff_subset)) le_rfl
    _ = ENNReal.ofReal ((4 * γ) ^ S.card * Real.exp (-(B * ∑ i ∈ S, A i))) := by
        rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
          show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_pow (by norm_num),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hy]
        congr 1
        rw [mul_pow, show (4 : ℝ) ^ S.card = 2 ^ S.card * 2 ^ S.card by rw [← mul_pow]; norm_num]
        ring

/-! ### The forward shift (CD l. 593–594) -/

theorem aemeasurable_uShift_crit (hξ : 0 < ξ) [IsProbabilityMeasure μG] (u₀ : ℝ) :
    AEMeasurable (uShift ξ 0 u₀) (critLaw d ξ μG) :=
  (Stationary.measurable_uShiftC hξ u₀).aemeasurable.congr
    (by filter_upwards [Stationary.ae_critGood hξ] with ω hω using Stationary.uShiftC_of_mem hω)

/-- **Forward shift** (CD l. 593–594, node `cd.lem.4.3#forward-shift`): for a mark process `M` that is stationary under
the `u`-shifts `Ψ_{u₀}` (`hS`; pathwise for `envMark`, `envMark_uShift_crit`), the probability of simultaneous
exceedances on the intervals `[b_i, c_i]` is at most that on `[b_i − u₀, c_i − u₀]`. -/
theorem measure_shift_le_crit (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG)
    {M : ℝ → envSpace d → ℝ≥0∞}
    (hS : ∀ u₀ : ℝ, ∀ᵐ ω ∂(critLaw d ξ μG), ∀ v : ℝ, M (tClock ξ 0 ω u₀ + v) ω = M v (uShift ξ 0 u₀ ω))
    (S : Finset ℕ) (b c : ℕ → ℝ) (x : ℕ → ℝ≥0∞) (u₀ : ℝ) :
    critLaw d ξ μG {ω | ∀ i ∈ S, ∃ u ∈ Icc (b i) (c i), x i < M (tClock ξ 0 ω u) ω} ≤
      critLaw d ξ μG {ω | ∀ i ∈ S, ∃ u ∈ Icc (b i - u₀) (c i - u₀), x i < M (tClock ξ 0 ω u) ω} := by
  set E' : Set (envSpace d) :=
    {ω | ∀ i ∈ S, ∃ u ∈ Icc (b i - u₀) (c i - u₀), x i < M (tClock ξ 0 ω u) ω} with hE'
  have hsub : {ω | ∀ i ∈ S, ∃ u ∈ Icc (b i) (c i), x i < M (tClock ξ 0 ω u) ω} ≤ᵐ[critLaw d ξ μG]
      uShift ξ 0 u₀ ⁻¹' E' := by
    filter_upwards [Stationary.ae_critGood hξ, hS u₀] with ω hg hSω hω
    intro i hi
    obtain ⟨u, hu, hx⟩ := hω i hi
    refine ⟨u - u₀, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
    rw [Stationary.tClock_uShift hξ hg, ← hSω, add_sub_cancel, add_sub_cancel]
    exact hx
  calc _ ≤ critLaw d ξ μG (uShift ξ 0 u₀ ⁻¹' E') := measure_mono_ae hsub
    _ ≤ (critLaw d ξ μG).map (uShift ξ 0 u₀) E' := Measure.le_map_apply (aemeasurable_uShift_crit hξ u₀) E'
    _ = critLaw d ξ μG E' := by rw [map_uShift_critLaw' hξ hG u₀]

/-- The envelope marks are stationary under the `u`-shifts, pathwise (CDL `Marks.envMark_add` at `t = t(u₀)`). This is
the hypothesis `hS` of `measure_shift_le_crit` for `M = envMark L 0 γ ξ`. -/
theorem envMark_uShift_crit [NeZero d] {ξ : ℝ} (L : DistRd d → ContMetric d) (γ : ℝ) (u₀ v : ℝ) (ω : envSpace d) :
    Marks.envMark L 0 γ ξ (tClock ξ 0 ω u₀ + v) ω = Marks.envMark L 0 γ ξ v (uShift ξ 0 u₀ ω) :=
  Marks.envMark_add L 0 γ ξ _ v ω

/-- **Forward shift, equality form** (CD l. 593–594, node `cd.lem.4.3#forward-shift`, first clause): the probability
of simultaneous exceedances of a `u`-shift-stationary mark process is invariant under deterministic shifts of the
intervals. (The second clause, that `t(u)` for `u ≥ 0` is a forward radial stopping time, is
`clockStop_eq_ofReal_tClock_crit` with the landed `isStoppingTime_clockStop`.) -/
theorem measure_shift_eq_crit (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG)
    {M : ℝ → envSpace d → ℝ≥0∞}
    (hS : ∀ u₀ : ℝ, ∀ᵐ ω ∂(critLaw d ξ μG), ∀ v : ℝ, M (tClock ξ 0 ω u₀ + v) ω = M v (uShift ξ 0 u₀ ω))
    (S : Finset ℕ) (b c : ℕ → ℝ) (x : ℕ → ℝ≥0∞) (u₀ : ℝ) :
    critLaw d ξ μG {ω | ∀ i ∈ S, ∃ u ∈ Icc (b i) (c i), x i < M (tClock ξ 0 ω u) ω} =
      critLaw d ξ μG {ω | ∀ i ∈ S, ∃ u ∈ Icc (b i - u₀) (c i - u₀), x i < M (tClock ξ 0 ω u) ω} := by
  refine le_antisymm (measure_shift_le_crit hξ hG hS S b c x u₀) ?_
  have h := measure_shift_le_crit hξ hG hS S (fun i => b i - u₀) (fun i => c i - u₀) x (-u₀)
  simp only [sub_neg_eq_add, sub_add_cancel] at h
  exact h

/-- **Forward shift for the envelope marks** (node `cd.lem.4.3#forward-shift`, first clause, at `a = 0`): for every
`L` and `γ` (no metric hypothesis is used: the stationarity is pathwise, `envMark_uShift_crit`). -/
theorem lem43_forwardShift_crit [NeZero d] (hξ : 0 < ξ) (L : DistRd d → ContMetric d) (γ : ℝ)
    (S : Finset ℕ) (b c : ℕ → ℝ) (x : ℕ → ℝ≥0∞) (u₀ : ℝ) :
    critLaw d ξ (Field.residualLaw d)
        {ω | ∀ i ∈ S, ∃ u ∈ Icc (b i) (c i), x i < Marks.envMark L 0 γ ξ (tClock ξ 0 ω u) ω} =
      critLaw d ξ (Field.residualLaw d)
        {ω | ∀ i ∈ S, ∃ u ∈ Icc (b i - u₀) (c i - u₀), x i < Marks.envMark L 0 γ ξ (tClock ξ 0 ω u) ω} :=
  measure_shift_eq_crit hξ Field.isDilationInvariant_residualLaw
    (fun u₀ => Filter.Eventually.of_forall fun ω v => envMark_uShift_crit L γ u₀ v ω) S b c x u₀

/-! ### Lemma 4.3 at `a = 0` for an abstract stationary mark process with a forward window bound -/

/-- **Lemma 4.3 at `a = 0`, generic form** (CD l. 588–613): the body of the plan's `MarksBufferedStatementCrit` with the
envelope marks replaced by any mark process `M` that is (i) stationary under the `u`-shifts (`hS`) and (ii) dominated on
forward unit windows by `e^{c₃ ξ(T)}` times a decoupling residual of the cell (`hW`, `hdec`; the a = 0 form of (4.5) and
of the residual moment bounds). Conditional on the R5 and R6 plan headlines (`hR5`, `hR6`, verbatim, universally
closed). See the report: the plan's envelope marks do not satisfy (ii) for every covariant version `L` (GCR-R8b-1). -/
theorem marksBuffered_generic_crit_of
    (hR5 : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ {b g₀ : ℝ}, 0 < b → b < 1 / 2 → 0 < g₀ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (bi ci : ℕ → ℝ), (∀ i < n, bi i ≤ ci i) →
        (∀ i, i + 1 < n → ci i + g₀ ≤ bi (i + 1)) →
        ∫⁻ ω, ∏ i ∈ Finset.range n, ENNReal.ofReal ((1 + (tClock ξ 0 ω (ci i) - tClock ξ 0 ω (bi i))) ^ b)
            ∂(critLaw d ξ μG) ≤
          ∏ i ∈ Finset.range n, ENNReal.ofReal (C * (1 + (ci i - bi i)) ^ (2 * b)))
    (hR6 : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ {D c₁ B' : ℝ}, 1 ≤ D → 0 < c₁ → 0 < B' →
      ∃ A₀ C₁ : ℝ, 0 < A₀ ∧ 0 ≤ C₁ ∧ ∀ (S : Finset ℕ) (c A : ℕ → ℝ), (∀ i ∈ S, A₀ ≤ A i) →
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i + c₁ * A i ≤ c j ∨ c j + c₁ * A j ≤ c i) →
        critLaw d ξ μG {ω | ∀ i ∈ S, tClock ξ 0 ω (c i + c₁ * A i) - tClock ξ 0 ω (c i) < D} ≤
          ENNReal.ofReal (C₁ * Real.exp (-(B' * ∑ i ∈ S, A i))))
    [NeZero d] (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG)
    {M : ℝ → envSpace d → ℝ≥0∞}
    (hS : ∀ u₀ : ℝ, ∀ᵐ ω ∂(critLaw d ξ μG), ∀ v : ℝ, M (tClock ξ 0 ω u₀ + v) ω = M v (uShift ξ 0 u₀ ω))
    {c₃ T₀ H₀ : ℝ} (hc₃ : 0 ≤ c₃) (hH₀ : 1 ≤ H₀) {R : DistRd d → ℝ≥0∞} (hR : Measurable R)
    (hdec : ∀ q : ℝ, 1 ≤ q → ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (N : ℕ) (t : Fin N → ℝ),
      (∀ i j, i ≠ j → H₀ ≤ |t i - t j|) → ∫⁻ g, ∏ i, R (distDilate (t i) g) ^ q ∂μG ≤ K ^ N)
    (hW : ∀ᵐ ω ∂(critLaw d ξ μG), ∀ T : ℝ, T₀ ≤ T → ∀ t ∈ Icc T (T + 1),
      M t ω ≤ ENNReal.ofReal (Real.exp (c₃ * radialXi ω.1 T)) * R (distDilate (Marks.cellAnchor t ω) ω.2.1)) :
    ∀ c₀ c₁ v C₂ B : ℝ, 0 < c₀ → 0 < c₁ → 0 < v → 1 ≤ C₂ → 0 < B →
      ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 ≤ C ∧
        ∀ (S : Finset ℕ) (b c A : ℕ → ℝ) (u₀ U : ℝ),
          (∀ i ∈ S, b i ≤ c i) → (∀ i ∈ S, c i - b i ≤ c₀ * A i) → (∀ i ∈ S, A₀ ≤ A i) →
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
            c i + c₁ * A i ≤ b j - c₁ * A j ∨ c j + c₁ * A j ≤ b i - c₁ * A i) →
          (∀ i ∈ S, u₀ ≤ b i - c₁ * A i ∧ c i + c₁ * A i ≤ u₀ + U) →
          U ≤ C₂ * ∑ i ∈ S, A i →
          critLaw d ξ μG
              {ω | ∀ i ∈ S, ∃ u ∈ Icc (b i) (c i),
                ENNReal.ofReal (Real.exp (v * A i)) < M (tClock ξ 0 ω u) ω} ≤
            ENNReal.ofReal (C ^ S.card * Real.exp (-(B * ∑ i ∈ S, A i))) := by
  intro c₀ c₁ v C₂ B hc₀ hc₁ hv _ hB
  obtain ⟨A₀, C, hA₀, hC, h0⟩ := measure_marks_origin_le_crit_of hR5 hR6 hξ hG hc₃ hH₀ hR hdec hW hc₀ hc₁ hv hB
  refine ⟨A₀, C, hA₀, hC, fun S b c A u₀ U hbc hcore hA hdisj hwin _ => ?_⟩
  refine (measure_shift_le_crit hξ hG hS S b c (fun i => ENNReal.ofReal (Real.exp (v * A i))) u₀).trans ?_
  exact h0 S (fun i => b i - u₀) (fun i => c i - u₀) A (fun i hi => by have := hbc i hi; linarith)
    (fun i hi => by have := hcore i hi; linarith) hA
    (fun i hi j hj hij => by
      rcases hdisj i hi j hj hij with h | h
      · left; linarith
      · right; linarith)
    (fun i hi => by have := (hwin i hi).1; linarith)

/-- **Lemma 4.3 at `a = 0` for the envelope marks, window form**: the body of `MarksBufferedStatementCrit d ξ γ L`
(ProbeR.lean, unfolded verbatim) from the R5/R6 plan headlines and the a = 0 window bound (4.5) for `envMark L 0 γ ξ`
with a decoupling residual. Stationarity is pathwise (`envMark_uShift_crit`). -/
theorem marksBuffered_crit_of_window
    (hR5 : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ {b g₀ : ℝ}, 0 < b → b < 1 / 2 → 0 < g₀ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (bi ci : ℕ → ℝ), (∀ i < n, bi i ≤ ci i) →
        (∀ i, i + 1 < n → ci i + g₀ ≤ bi (i + 1)) →
        ∫⁻ ω, ∏ i ∈ Finset.range n, ENNReal.ofReal ((1 + (tClock ξ 0 ω (ci i) - tClock ξ 0 ω (bi i))) ^ b)
            ∂(critLaw d ξ μG) ≤
          ∏ i ∈ Finset.range n, ENNReal.ofReal (C * (1 + (ci i - bi i)) ^ (2 * b)))
    (hR6 : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ {D c₁ B' : ℝ}, 1 ≤ D → 0 < c₁ → 0 < B' →
      ∃ A₀ C₁ : ℝ, 0 < A₀ ∧ 0 ≤ C₁ ∧ ∀ (S : Finset ℕ) (c A : ℕ → ℝ), (∀ i ∈ S, A₀ ≤ A i) →
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i + c₁ * A i ≤ c j ∨ c j + c₁ * A j ≤ c i) →
        critLaw d ξ μG {ω | ∀ i ∈ S, tClock ξ 0 ω (c i + c₁ * A i) - tClock ξ 0 ω (c i) < D} ≤
          ENNReal.ofReal (C₁ * Real.exp (-(B' * ∑ i ∈ S, A i))))
    [NeZero d] (hξ : 0 < ξ) (L : DistRd d → ContMetric d) (γ : ℝ)
    {c₃ T₀ H₀ : ℝ} (hc₃ : 0 ≤ c₃) (hH₀ : 1 ≤ H₀) {R : DistRd d → ℝ≥0∞} (hR : Measurable R)
    (hdec : ∀ q : ℝ, 1 ≤ q → ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (N : ℕ) (t : Fin N → ℝ),
      (∀ i j, i ≠ j → H₀ ≤ |t i - t j|) → ∫⁻ g, ∏ i, R (distDilate (t i) g) ^ q ∂(Field.residualLaw d) ≤ K ^ N)
    (hW : ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∀ T : ℝ, T₀ ≤ T → ∀ t ∈ Icc T (T + 1),
      Marks.envMark L 0 γ ξ t ω ≤
        ENNReal.ofReal (Real.exp (c₃ * radialXi ω.1 T)) * R (distDilate (Marks.cellAnchor t ω) ω.2.1)) :
    ∀ c₀ c₁ v C₂ B : ℝ, 0 < c₀ → 0 < c₁ → 0 < v → 1 ≤ C₂ → 0 < B →
      ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 ≤ C ∧
        ∀ (S : Finset ℕ) (b c A : ℕ → ℝ) (u₀ U : ℝ),
          (∀ i ∈ S, b i ≤ c i) → (∀ i ∈ S, c i - b i ≤ c₀ * A i) → (∀ i ∈ S, A₀ ≤ A i) →
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
            c i + c₁ * A i ≤ b j - c₁ * A j ∨ c j + c₁ * A j ≤ b i - c₁ * A i) →
          (∀ i ∈ S, u₀ ≤ b i - c₁ * A i ∧ c i + c₁ * A i ≤ u₀ + U) →
          U ≤ C₂ * ∑ i ∈ S, A i →
          critLaw d ξ (Field.residualLaw d)
              {ω | ∀ i ∈ S, ∃ u ∈ Icc (b i) (c i),
                ENNReal.ofReal (Real.exp (v * A i)) < Marks.envMark L 0 γ ξ (tClock ξ 0 ω u) ω} ≤
            ENNReal.ofReal (C ^ S.card * Real.exp (-(B * ∑ i ∈ S, A i))) :=
  marksBuffered_generic_crit_of hR5 hR6 hξ Field.isDilationInvariant_residualLaw
    (fun u₀ => Filter.Eventually.of_forall fun ω v => envMark_uShift_crit L γ u₀ v ω) hc₃ hH₀ hR hdec hW

end MarksB

end CriticalCase.CD.Radial
