import ConformalDimension.Radial.PB9Decouple
import ConformalDimension.Radial.PB9Tools
import ConformalDimension.Radial.AnchorsClock

/-!
# Radial anchors of buffered cores (packet PB9; blueprint B §B8, Step 5)

For cores `[b_{e n}, c_{e n}]` (`n < N`, ordered: `c_{e n} + c₁A_{e n} ≤ b_{e m}` for `n < m`) and a tuple `J ∈ ℕ^N`,
the *anchor event* `G_J` (`anchorSet`) asks that `ω` be good, that the buffers `[c_{e n}, c_{e n} + c₁A_{e n}]` have
physical duration `≥ D'` (`D' ≥ 1`), and that `J_n ≤ t(c_{e n}) − t(b_{e n})`. On `G_J` the anchors
`t(b_{e n}) + J_n` are `1`-separated, so they coincide with the delayed anchors (`delayedSeq`) built from the stopping
times `clockStop(b_{e n}) + J_n` (PB48), and Lemma B7.1 (`anchors_exp_moment`) gives

  `E_*[1_{G_J} exp(β Σ_n Ξ_{t(b_{e n}) + J_n})] ≤ K_β^N`    (`lintegral_anchorWeight_le`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace ConformalDimension.Radial.PB9

open HigherDimLQGMetric

variable {d : ℕ}

theorem measurable_tClock_at {ξ a : ℝ} (hξ : 0 < ξ) (ha : 0 < a) (u : ℝ) :
    Measurable fun ω : envSpace d => tClock ξ a ω u :=
  (measurable_tClock_uncurry hξ ha).comp (measurable_const.prodMk measurable_id)

/-- **The anchor event `G_J`**: `ω` good, buffers after the cores not short (`≥ D'`), `J_n ≤ t(c_{e n}) − t(b_{e n})`. -/
def anchorSet (ξ a : ℝ) {N : ℕ} (e : Fin N → ℕ) (b c A : ℕ → ℝ) (c₁ D' : ℝ) (J : Fin N → ℕ) :
    Set (envSpace d) :=
  {ω | ω ∈ goodSet d a ∧ (∀ n, D' ≤ tClock ξ a ω (c (e n) + c₁ * A (e n)) - tClock ξ a ω (c (e n))) ∧
    ∀ n, (J n : ℝ) ≤ tClock ξ a ω (c (e n)) - tClock ξ a ω (b (e n))}

theorem measurableSet_anchorSet {ξ a : ℝ} (hξ : 0 < ξ) (ha : 0 < a) {N : ℕ} (e : Fin N → ℕ) (b c A : ℕ → ℝ)
    (c₁ D' : ℝ) (J : Fin N → ℕ) : MeasurableSet (anchorSet (d := d) ξ a e b c A c₁ D' J) := by
  have h1 : MeasurableSet {ω : envSpace d | ∀ n, D' ≤ tClock ξ a ω (c (e n) + c₁ * A (e n)) -
      tClock ξ a ω (c (e n))} := by
    rw [show {ω : envSpace d | ∀ n, D' ≤ tClock ξ a ω (c (e n) + c₁ * A (e n)) - tClock ξ a ω (c (e n))} =
      ⋂ n, {ω | D' ≤ tClock ξ a ω (c (e n) + c₁ * A (e n)) - tClock ξ a ω (c (e n))} by ext; simp]
    exact MeasurableSet.iInter fun n => measurableSet_le measurable_const
      ((measurable_tClock_at hξ ha _).sub (measurable_tClock_at hξ ha _))
  have h2 : MeasurableSet {ω : envSpace d | ∀ n, (J n : ℝ) ≤ tClock ξ a ω (c (e n)) - tClock ξ a ω (b (e n))} := by
    rw [show {ω : envSpace d | ∀ n, (J n : ℝ) ≤ tClock ξ a ω (c (e n)) - tClock ξ a ω (b (e n))} =
      ⋂ n, {ω | (J n : ℝ) ≤ tClock ξ a ω (c (e n)) - tClock ξ a ω (b (e n))} by ext; simp]
    exact MeasurableSet.iInter fun n => measurableSet_le measurable_const
      ((measurable_tClock_at hξ ha _).sub (measurable_tClock_at hξ ha _))
  exact (measurableSet_goodSet a).inter (h1.inter h2)

/-- **The radial weight** `φ_J = 1_{G_J} · exp(β Σ_n Ξ_{t(b_{e n}) + J_n})`. -/
def anchorWeight (ξ a β : ℝ) {N : ℕ} (e : Fin N → ℕ) (b c A : ℕ → ℝ) (c₁ D' : ℝ) (J : Fin N → ℕ)
    (ω : envSpace d) : ℝ≥0∞ :=
  (anchorSet ξ a e b c A c₁ D' J).indicator
    (fun ω => ENNReal.ofReal (Real.exp (β * ∑ n, radialXi ω.1 (tClock ξ a ω (b (e n)) + J n)))) ω

theorem measurable_anchorWeight {ξ a : ℝ} (hξ : 0 < ξ) (ha : 0 < a) (β : ℝ) {N : ℕ} (e : Fin N → ℕ)
    (b c A : ℕ → ℝ) (c₁ D' : ℝ) (J : Fin N → ℕ) : Measurable (anchorWeight (d := d) ξ a β e b c A c₁ D' J) := by
  refine Measurable.indicator ?_ (measurableSet_anchorSet hξ ha e b c A c₁ D' J)
  refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul ?_))
  refine Finset.measurable_sum _ fun n _ => ?_
  exact measurable_radialXi_uncurry.comp (f := fun ω : envSpace d => ((ω.1, tClock ξ a ω (b (e n)) + J n) :
    C(ℝ, ℝ) × ℝ)) (measurable_fst.prodMk ((measurable_tClock_at hξ ha _).add_const _))

/-- The anchor weight does not depend on the residual coordinate. -/
theorem anchorWeight_mk (ξ a β : ℝ) {N : ℕ} (e : Fin N → ℕ) (b c A : ℕ → ℝ) (c₁ D' : ℝ) (J : Fin N → ℕ)
    (ω : envSpace d) (g : DistRd d) :
    anchorWeight ξ a β e b c A c₁ D' J (ω.1, g, ω.2.2) = anchorWeight ξ a β e b c A c₁ D' J ω := rfl

/-- **Lemma B7.1 at the anchors of buffered cores.** For `β ≥ 0` there is `K ≥ 0` such that for all ordered cores
with `b ≥ 0`, every `D' ≥ 1` and every tuple `J`: `E_* φ_J ≤ K^N`. -/
theorem lintegral_anchorWeight_le [NeZero d] {ξ a : ℝ} (hξ : 0 < ξ) (ha : 0 < a) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N : ℕ) (e : Fin N → ℕ) (b c A : ℕ → ℝ) (c₁ D' : ℝ) (J : Fin N → ℕ),
      (∀ n, 0 ≤ b (e n)) → (∀ n m : Fin N, n < m → c (e n) + c₁ * A (e n) ≤ b (e m)) → 1 ≤ D' →
      ∫⁻ ω, anchorWeight ξ a β e b c A c₁ D' J ω ∂(palmLaw d a ξ (Field.residualLaw d)) ≤
        ENNReal.ofReal (K ^ N) := by
  obtain ⟨K, hK0, hK⟩ := anchors_exp_moment (d := d) (μG := Field.residualLaw d) hξ ha hβ
  refine ⟨K, hK0, fun N e b c A c₁ D' J hb hsort hD' => ?_⟩
  -- the stopping times `T_k = clockStop(b_{e k}) + J_k` and the delayed anchors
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
  have hTfin : ∀ k, ∀ᵐ ω ∂(palmLaw d a ξ (Field.residualLaw d)), T k ω ≠ ⊤ := by
    intro k
    by_cases hk : k < N
    · filter_upwards [ae_clockStop_ne_top (μG := Field.residualLaw d) hξ ha (hb ⟨k, hk⟩)] with ω hω
      simp only [hT, hk, ↓reduceDIte]
      exact ENNReal.add_ne_top.2 ⟨hω, ENNReal.coe_ne_top⟩
    · exact Filter.Eventually.of_forall fun ω => by simp only [hT, hk, ↓reduceDIte]; exact ENNReal.zero_ne_top
  set S'' := delayedSeq T with hS''
  have hmain := hK N S'' (isStoppingTime_delayedSeq hTst) (ae_delayedSeq_ne_top hTfin)
    (fun n _ ω => delayedSeq_add_one_le T n ω)
  refine le_trans (lintegral_mono fun ω => ?_) hmain
  -- pointwise: `φ_J ≤ exp(β Σ_k Ξ_{S''_k})`
  unfold anchorWeight
  by_cases hω : ω ∈ anchorSet ξ a e b c A c₁ D' J
  · rw [indicator_of_mem hω]
    obtain ⟨hg, hshort, hJ⟩ := hω
    have hval : ∀ (k : ℕ) (hk : k < N), T k ω = ENNReal.ofReal (tClock ξ a ω (b (e ⟨k, hk⟩)) + J ⟨k, hk⟩) := by
      intro k hk
      simp only [hT, hk, ↓reduceDIte]
      rw [clockStop_eq_ofReal_tClock hξ ha hg (hb _), ENNReal.ofReal_add (tClock_nonneg hξ ha ω (hb _))
        (Nat.cast_nonneg _)]
      simp
    have hgap : ∀ k, k + 1 < N → T k ω + 1 ≤ T (k + 1) ω := by
      intro k hk
      rw [hval k (by omega), hval (k + 1) hk, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add (by
          have := tClock_nonneg hξ ha ω (hb ⟨k, by omega⟩); positivity) zero_le_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have hmono := (strictMono_tClock hξ ha ω).monotone
      have h1 := hJ ⟨k, by omega⟩
      have h2 := hshort ⟨k, by omega⟩
      have h3 : c (e ⟨k, by omega⟩) + c₁ * A (e ⟨k, by omega⟩) ≤ b (e ⟨k + 1, hk⟩) :=
        hsort _ _ (Fin.mk_lt_mk.2 (Nat.lt_succ_self k))
      have h4 := hmono h3
      have h5 : (0 : ℝ) ≤ (J ⟨k + 1, hk⟩ : ℝ) := Nat.cast_nonneg _
      linarith
    have heq := delayedSeq_eq T hgap
    have hsum : ∑ n : Fin N, radialXi ω.1 (tClock ξ a ω (b (e n)) + J n) =
        ∑ k ∈ Finset.range N, radialXi ω.1 (S'' k ω).toReal := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => radialXi ω.1 (S'' k ω).toReal) N]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hS'', heq n n.isLt, hval n n.isLt, ENNReal.toReal_ofReal (by
        have := tClock_nonneg hξ ha ω (hb n); positivity)]
    rw [hsum]
  · rw [indicator_of_notMem hω]; exact bot_le

end ConformalDimension.Radial.PB9
