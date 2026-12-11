import LBMHigherDim.DMS.Hitting

/-!
# The downcrossing decomposition after a last exit (block DMS)

Blueprint L5B, Lemma L5B.7. For `X_u = w_u − κu` (`drPath κ w`), a level `y` and `ε > 0`: `R_0` is the first time `X ≥ y`,
`D_k` the first time after `R_k` that `X ≤ y − ε`, `R_{k+1}` the first time after `D_k` that `X ≥ y` (`upT`, `downT`; our
`D_k` is the blueprint's `D_{k+1}`). All are stopping times of the natural filtration. If `X → −∞` and `R_0 < ∞` there is
exactly one `k` with `D_k < ∞ = R_{k+1}` (deterministic: an infinite sequence of crossings would accumulate or escape), and
`R_{k+1} = ∞` iff the increments after `D_k` stay below `ε`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim
namespace DMS

/-- `X_u = w_u − κu`. -/
def drPath (κ : ℝ) (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) := ⟨fun u => w u - κ * u, by fun_prop⟩

/-- `−X_u`. -/
def ndrPath (κ : ℝ) (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) := ⟨fun u => -(w u - κ * u), by fun_prop⟩

@[simp] theorem drPath_apply (κ : ℝ) (w : C(ℝ≥0, ℝ)) (u : ℝ≥0) : drPath κ w u = w u - κ * u := rfl
@[simp] theorem ndrPath_apply (κ : ℝ) (w : C(ℝ≥0, ℝ)) (u : ℝ≥0) : ndrPath κ w u = -(w u - κ * u) := rfl

theorem measurable_drPath (κ : ℝ) : Measurable (drPath κ) :=
  ContinuousMap.measurable_iff_eval.2 fun u => (ContinuousMap.measurable_eval u).sub measurable_const

theorem isAdaptedPath_drPath (κ : ℝ) : IsAdaptedPath (drPath κ) := fun _ =>
  (measurable_eval_realFilt le_rfl).sub measurable_const

theorem isAdaptedPath_ndrPath (κ : ℝ) : IsAdaptedPath (ndrPath κ) := fun _ =>
  ((measurable_eval_realFilt le_rfl).sub measurable_const).neg

variable (κ y ε : ℝ)

/-- `R_k`: `R_0 = inf{u : X_u ≥ y}`, `R_{k+1} = inf{u ≥ D_k : X_u ≥ y}`. -/
noncomputable def upT : ℕ → C(ℝ≥0, ℝ) → ℝ≥0∞
  | 0 => hitLeAfter (ndrPath κ) (-y) fun _ => 0
  | k + 1 => hitLeAfter (ndrPath κ) (-y) (hitLeAfter (drPath κ) (y - ε) (upT k))

/-- `D_k = inf{u ≥ R_k : X_u ≤ y − ε}`. -/
noncomputable def downT (k : ℕ) : C(ℝ≥0, ℝ) → ℝ≥0∞ := hitLeAfter (drPath κ) (y - ε) (upT κ y ε k)

theorem upT_succ (k : ℕ) : upT κ y ε (k + 1) = hitLeAfter (ndrPath κ) (-y) (downT κ y ε k) := rfl

theorem isStoppingTime_upT : ∀ k, IsStoppingTime realFilt (upT κ y ε k)
  | 0 => isStoppingTime_hitLeAfter (isAdaptedPath_ndrPath κ) _ (isStoppingTime_const realFilt 0)
  | k + 1 => isStoppingTime_hitLeAfter (isAdaptedPath_ndrPath κ) _
      (isStoppingTime_hitLeAfter (isAdaptedPath_drPath κ) _ (isStoppingTime_upT k))

theorem isStoppingTime_downT (k : ℕ) : IsStoppingTime realFilt (downT κ y ε k) :=
  isStoppingTime_hitLeAfter (isAdaptedPath_drPath κ) _ (isStoppingTime_upT κ y ε k)

variable {κ y ε}

/-! ### Deterministic facts -/

section Det

variable {w : C(ℝ≥0, ℝ)}

theorem upT_le_downT (k : ℕ) : upT κ y ε k w ≤ downT κ y ε k w := le_hitLeAfter

theorem downT_le_upT_succ (k : ℕ) : downT κ y ε k w ≤ upT κ y ε (k + 1) w := le_hitLeAfter

theorem upT_mono_succ (k : ℕ) : upT κ y ε k w ≤ upT κ y ε (k + 1) w :=
  (upT_le_downT k).trans (downT_le_upT_succ k)

theorem le_drPath_upT {k : ℕ} (h : upT κ y ε k w ≠ ⊤) : y ≤ drPath κ w (upT κ y ε k w).toNNReal := by
  cases k with
  | zero =>
    have := (hitLeAfter_spec (V := ndrPath κ) h).2
    simp only [upT, ndrPath_apply, drPath_apply] at this ⊢
    linarith
  | succ k =>
    have := (hitLeAfter_spec (V := ndrPath κ) h).2
    simp only [upT, ndrPath_apply, drPath_apply] at this ⊢
    linarith

theorem drPath_downT_le {k : ℕ} (h : downT κ y ε k w ≠ ⊤) : drPath κ w (downT κ y ε k w).toNNReal ≤ y - ε :=
  (hitLeAfter_spec h).2

/-- If `X → −∞`, every finite `R_k` is followed by a finite `D_k`. -/
theorem downT_ne_top (hX : Tendsto (drPath κ w) atTop atBot) {k : ℕ} (h : upT κ y ε k w ≠ ⊤) :
    downT κ y ε k w ≠ ⊤ := by
  obtain ⟨u, hu⟩ := (hX.eventually (eventually_le_atBot (y - ε))).and
    (eventually_ge_atTop (upT κ y ε k w).toNNReal) |>.exists
  refine (hitLeAfter_lt_top_iff.2 ⟨u, ?_, hu.1⟩).ne
  rw [← ENNReal.coe_toNNReal h]; exact_mod_cast hu.2

theorem upT_mono {j k : ℕ} (hjk : j ≤ k) : upT κ y ε j w ≤ upT κ y ε k w :=
  monotone_nat_of_le_succ (fun n => upT_mono_succ (w := w) n) hjk

theorem upT_ne_top_of_downT (k : ℕ) (h : downT κ y ε k w ≠ ⊤) : upT κ y ε k w ≠ ⊤ :=
  ne_top_of_le_ne_top h (upT_le_downT k)

theorem coe_toNNReal_upT {k : ℕ} (h : upT κ y ε k w ≠ ⊤) :
    ((upT κ y ε k w).toNNReal : ℝ≥0∞) = upT κ y ε k w := ENNReal.coe_toNNReal h

theorem upT_toNNReal_lt_downT (hε : 0 < ε) {k : ℕ} (h : downT κ y ε k w ≠ ⊤) :
    (upT κ y ε k w).toNNReal < (downT κ y ε k w).toNNReal := by
  have hR := upT_ne_top_of_downT k h
  have hle : (upT κ y ε k w).toNNReal ≤ (downT κ y ε k w).toNNReal :=
    ENNReal.toNNReal_mono h (upT_le_downT k)
  refine lt_of_le_of_ne hle fun heq => ?_
  have h1 := le_drPath_upT hR
  have h2 := drPath_downT_le h
  rw [heq] at h1
  linarith

/-- At `D_k` the level `y − ε` is attained exactly. -/
theorem drPath_downT_eq (hε : 0 < ε) {k : ℕ} (h : downT κ y ε k w ≠ ⊤) :
    drPath κ w (downT κ y ε k w).toNNReal = y - ε := by
  refine le_antisymm (drPath_downT_le h) (not_lt.1 fun hlt => ?_)
  set D := (downT κ y ε k w).toNNReal with hD
  set R := (upT κ y ε k w).toNNReal with hRdef
  have hRD : R < D := upT_toNNReal_lt_downT hε h
  have hev : ∀ᶠ v in 𝓝 D, drPath κ w v < y - ε := (drPath κ w).continuous.continuousAt.eventually (gt_mem_nhds hlt)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hlt2 : max (R : ℝ) ((D : ℝ) - δ) < D := max_lt (by exact_mod_cast hRD) (by linarith)
  obtain ⟨v, hv1, hv2⟩ := exists_between hlt2
  have hv0 : 0 ≤ v := le_trans R.2 ((le_max_left _ _).trans hv1.le)
  set u : ℝ≥0 := ⟨v, hv0⟩
  have hRu : upT κ y ε k w ≤ u := by
    rw [← coe_toNNReal_upT (upT_ne_top_of_downT k h)]
    exact_mod_cast (show (R : ℝ) ≤ v from (le_max_left _ _).trans hv1.le)
  have huD : (u : ℝ≥0∞) < downT κ y ε k w := by
    rw [← ENNReal.coe_toNNReal h]; exact_mod_cast (show v < (D : ℝ) from hv2)
  have h1 := lt_of_lt_hitLeAfter (V := drPath κ) hRu huD
  have huv : ((u : ℝ≥0) : ℝ) = v := rfl
  have h2 := hball (show dist u D < δ by
    rw [NNReal.dist_eq, huv, abs_lt]; constructor <;> linarith [le_max_right (R : ℝ) ((D : ℝ) - δ)])
  linarith

theorem drPath_lt_of_upT_succ_eq_top {k : ℕ} (h : upT κ y ε (k + 1) w = ⊤) {u : ℝ≥0}
    (hu : downT κ y ε k w ≤ u) : drPath κ w u < y := by
  by_contra hc
  have : upT κ y ε (k + 1) w < ⊤ := by
    rw [upT_succ]
    refine hitLeAfter_lt_top_iff.2 ⟨u, hu, ?_⟩
    simp only [ndrPath_apply, drPath_apply] at hc ⊢
    linarith
  exact this.ne h

/-- `R_{k+1} = ∞` iff the increments of `X` after `D_k` stay below `ε`. -/
theorem upT_succ_eq_top_iff (hε : 0 < ε) {k : ℕ} (h : downT κ y ε k w ≠ ⊤) :
    upT κ y ε (k + 1) w = ⊤ ↔
      ∀ v : ℝ≥0, drPath κ (realShift (downT κ y ε k w).toNNReal w) v < ε := by
  set D := (downT κ y ε k w).toNNReal with hD
  have hXD := drPath_downT_eq hε h
  have key : ∀ v : ℝ≥0, drPath κ (realShift D w) v = drPath κ w (D + v) - drPath κ w D := by
    intro v; simp only [drPath_apply, realShift_apply, NNReal.coe_add]; ring
  constructor
  · intro htop v
    have := drPath_lt_of_upT_succ_eq_top htop (u := D + v) (by
      rw [← ENNReal.coe_toNNReal h]; exact_mod_cast le_self_add)
    rw [key, hXD]; linarith
  · intro hall
    by_contra hne
    obtain ⟨hDu, hu⟩ := hitLeAfter_spec (V := ndrPath κ) (c := -y) (S := downT κ y ε k) hne
    set u := (hitLeAfter (ndrPath κ) (-y) (downT κ y ε k) w).toNNReal
    have hDu' : D ≤ u := by
      rw [hD, ← ENNReal.coe_le_coe, ENNReal.coe_toNNReal h]; exact hDu
    have := hall (u - D)
    rw [key, hXD, add_tsub_cancel_of_le hDu'] at this
    simp only [ndrPath_apply, drPath_apply] at hu this
    linarith

/-- **Termination** (deterministic): if `X → −∞` and `R_0 < ∞`, some `D_k` is finite with `R_{k+1} = ∞`. -/
theorem exists_last (hε : 0 < ε) (hX : Tendsto (drPath κ w) atTop atBot) (h0 : upT κ y ε 0 w ≠ ⊤) :
    ∃ k, downT κ y ε k w ≠ ⊤ ∧ upT κ y ε (k + 1) w = ⊤ := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ k, upT κ y ε k w ≠ ⊤ := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih => exact hcon k (downT_ne_top hX ih)
  set r : ℕ → ℝ≥0 := fun k => (upT κ y ε k w).toNNReal with hr
  set dd : ℕ → ℝ≥0 := fun k => (downT κ y ε k w).toNNReal with hdd
  have hdne : ∀ k, downT κ y ε k w ≠ ⊤ := fun k => downT_ne_top hX (hall k)
  have hrd : ∀ k, r k ≤ dd k := fun k => (upT_toNNReal_lt_downT hε (hdne k)).le
  have hdr : ∀ k, dd k ≤ r (k + 1) := fun k => ENNReal.toNNReal_mono (hall (k + 1)) (downT_le_upT_succ k)
  have hmono : Monotone r := monotone_nat_of_le_succ fun k => (hrd k).trans (hdr k)
  have hXr : ∀ k, y ≤ drPath κ w (r k) := fun k => le_drPath_upT (hall k)
  have hXd : ∀ k, drPath κ w (dd k) = y - ε := fun k => drPath_downT_eq hε (hdne k)
  by_cases hb : BddAbove (Set.range r)
  · have hlim := tendsto_atTop_ciSup hmono hb
    set L := ⨆ k, r k
    have hlimd : Tendsto dd atTop (𝓝 L) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim (hlim.comp (tendsto_add_atTop_nat 1)) hrd ?_
      exact fun k => hdr k
    have h1 : y ≤ drPath κ w L :=
      ge_of_tendsto (((drPath κ w).continuous.tendsto L).comp hlim) (Eventually.of_forall hXr)
    have h2 : drPath κ w L = y - ε :=
      tendsto_nhds_unique (((drPath κ w).continuous.tendsto L).comp hlimd)
        (tendsto_const_nhds.congr fun k => (hXd k).symm)
    linarith
  · have htend : Tendsto r atTop atTop := tendsto_atTop_atTop_of_monotone hmono fun b => by
      by_contra hcb
      push Not at hcb
      exact hb ⟨b, fun _ ⟨k, hk⟩ => hk ▸ (hcb k).le⟩
    obtain ⟨k, hk⟩ := ((hX.comp htend).eventually (eventually_lt_atBot y)).exists
    exact absurd (hXr k) (not_le.2 hk)

/-- The index of the last downcrossing is unique. -/
theorem last_unique {j k : ℕ} (hj : downT κ y ε j w ≠ ⊤ ∧ upT κ y ε (j + 1) w = ⊤)
    (hk : downT κ y ε k w ≠ ⊤ ∧ upT κ y ε (k + 1) w = ⊤) : j = k := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (upT_ne_top_of_downT k hk.1) (top_le_iff.1 (hj.2 ▸ upT_mono hlt))
  · exact (upT_ne_top_of_downT j hj.1) (top_le_iff.1 (hk.2 ▸ upT_mono hlt))

/-- The last exit `ρ = sup{u : X_u ≥ y}` (junk `0` if the set is empty or unbounded). -/
noncomputable def lastExit (κ y : ℝ) (w : C(ℝ≥0, ℝ)) : ℝ≥0 := sSup {u : ℝ≥0 | y ≤ drPath κ w u}

/-- **The last exit on the event of the last downcrossing** (blueprint L5B, Lemma L5B.7(a)): `R_k ≤ ρ < D_k`, `X_ρ = y`,
`X < y` after `ρ`, and `X > y − ε` on `[ρ, D_k)`. -/
theorem lastExit_spec (_hε : 0 < ε) {k : ℕ} (hk : downT κ y ε k w ≠ ⊤ ∧ upT κ y ε (k + 1) w = ⊤) :
    (upT κ y ε k w).toNNReal ≤ lastExit κ y w ∧ lastExit κ y w < (downT κ y ε k w).toNNReal ∧
      drPath κ w (lastExit κ y w) = y ∧ (∀ u, lastExit κ y w < u → drPath κ w u < y) ∧
      ∀ u, lastExit κ y w ≤ u → u < (downT κ y ε k w).toNNReal → y - ε < drPath κ w u := by
  set D := (downT κ y ε k w).toNNReal with hD
  set A : Set ℝ≥0 := {u : ℝ≥0 | y ≤ drPath κ w u} with hA
  have hR := upT_ne_top_of_downT k hk.1
  have hRA : (upT κ y ε k w).toNNReal ∈ A := le_drPath_upT hR
  have hAD : ∀ u ∈ A, u < D := by
    intro u hu
    by_contra hc
    have := drPath_lt_of_upT_succ_eq_top hk.2 (u := u) (by
      rw [← ENNReal.coe_toNNReal hk.1]; exact_mod_cast not_lt.1 hc)
    exact absurd hu (not_le.2 this)
  have hbdd : BddAbove A := ⟨D, fun u hu => (hAD u hu).le⟩
  have hcl : IsClosed A := isClosed_le continuous_const (drPath κ w).continuous
  have hmem : lastExit κ y w ∈ A := hcl.csSup_mem ⟨_, hRA⟩ hbdd
  have hρD : lastExit κ y w < D := hAD _ hmem
  have hafter : ∀ u, lastExit κ y w < u → drPath κ w u < y := fun u hu =>
    not_le.1 fun h => (not_le.2 hu) (le_csSup hbdd h)
  refine ⟨le_csSup hbdd hRA, hρD, ?_, hafter, ?_⟩
  · refine le_antisymm (not_lt.1 fun hlt => ?_) hmem
    -- `X_ρ > y`: by continuity `X > y` slightly after `ρ`
    have hev : ∀ᶠ v in 𝓝 (lastExit κ y w), y < drPath κ w v :=
      (drPath κ w).continuous.continuousAt.eventually (lt_mem_nhds hlt)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    set v : ℝ≥0 := lastExit κ y w + (δ / 2).toNNReal
    have hv : lastExit κ y w < v := lt_add_of_pos_right _ (Real.toNNReal_pos.2 (by linarith))
    have hvv : (v : ℝ) - lastExit κ y w = δ / 2 := by
      simp only [v, NNReal.coe_add, Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ δ / 2)]; ring
    have := hball (show dist v (lastExit κ y w) < δ by
      rw [NNReal.dist_eq, hvv, abs_of_pos (by linarith)]; linarith)
    exact absurd this (not_lt.2 (hafter v hv).le)
  · intro u hu huD
    refine lt_of_lt_hitLeAfter (V := drPath κ) (S := upT κ y ε k) ?_ ?_
    · rw [← coe_toNNReal_upT hR]; exact_mod_cast (le_csSup hbdd hRA).trans hu
    · change (u : ℝ≥0∞) < downT κ y ε k w
      rw [← ENNReal.coe_toNNReal hk.1]; exact_mod_cast huD

end Det

end DMS
end LBMHigherDim
