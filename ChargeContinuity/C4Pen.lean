import ChargeContinuity.SkelCDef

/-!
# `StC4`, part 1: the penalty after a cut, the objective after a cut

`pen_le_add`: if `A'` contains the points of `A ∩ W_i` outside a ball of radius `ρ`, then `U_i(A') ≤ U_i(A) + m·2ρ/|J_i|`: only the sections at levels in the ball are lost. No measurability is used.
`bound_of_cut`: a cut `G'` of a near minimizer `G` which saves the mass `B` cannot have a smaller objective than `F`, so `B` is small.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge.Proofs.Mean (Fld)
open ChargeContinuity.Skel ChargeContinuity.Skel.Sec3
open scoped ENNReal NNReal

namespace ChargeContinuity.C4
variable {d : ℕ}

theorem volume_J_eq [NeZero d] (T : Tgt d) (m : ℕ) (i : Fin 2) : volume (T.J m i) = ENNReal.ofReal (msh m / (2 * d)) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  rw [Tgt.J, Real.volume_closedBall]; congr 1; field_simp; ring

/-- **Loss of sections.** -/
theorem pen_le_add [NeZero d] (α : ℝ) (m : ℕ) (T : Tgt d) (i : Fin 2) (f : Fld d) {A A' : Set (Space d)} {z : Space d} {ρ : ℝ} (hρ : 0 ≤ ρ) (h : ∀ y ∈ A ∩ T.W m i, ρ ≤ ‖y - z‖ → y ∈ A') :
    (pen α m T i f A').toReal ≤ (pen α m T i f A).toReal + m * (4 * d * ρ / msh m) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hm := msh_pos m
  obtain ⟨h0, h1⟩ := volume_J T m i
  set N : Set ℝ := Metric.closedBall (z (T.j i)) ρ with hN
  have h2 : ∀ s, secPen α m T i f A' s ≤ secPen α m T i f A s + N.indicator (fun _ => (m : ℝ≥0∞)) s := fun s => by
    by_cases hs : s ∈ N
    · rw [indicator_of_mem hs]; exact (min_le_left _ _).trans le_add_self
    · rw [indicator_of_notMem hs, add_zero]
      refine min_le_min le_rfl (le_iInf₂ fun x hx => iInf₂_le_of_le x ⟨⟨h x hx.1 ?_, hx.1.2⟩, hx.2⟩ le_rfl)
      have h3 : ρ < |s - z (T.j i)| := by rw [← Real.dist_eq]; exact not_le.1 hs
      have h4 := PiLp.norm_apply_le (x - z) (T.j i)
      rw [PiLp.sub_apply, Real.norm_eq_abs, hx.2] at h4
      exact h3.le.trans h4
  have h3 : pen α m T i f A' ≤ pen α m T i f A + ENNReal.ofReal (m * (4 * d * ρ / msh m)) := by
    unfold pen
    calc _ ≤ ((∫⁻ s in T.J m i, secPen α m T i f A s) + m * volume N) / volume (T.J m i) := by
          refine ENNReal.div_le_div_right ((lintegral_mono h2).trans ?_) _
          rw [lintegral_add_right _ (measurable_const.indicator Metric.isClosed_closedBall.measurableSet)]
          refine add_le_add le_rfl ((setLIntegral_le_lintegral _ _).trans ?_)
          rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet, setLIntegral_const]
      _ = _ := by
          rw [ENNReal.add_div]; congr 1
          rw [hN, Real.volume_closedBall, volume_J_eq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_div_of_pos (by positivity)]
          congr 1; field_simp; ring
  have hfin : pen α m T i f A ≠ ∞ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top m) (pen_le _ _ _ _ _ _)
  have h4 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩) h3
  rwa [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at h4

/-- a set which misses `W_i` outside a small ball pays almost the full penalty -/
theorem le_pen [NeZero d] (α : ℝ) (m : ℕ) (T : Tgt d) (i : Fin 2) (f : Fld d) {A : Set (Space d)} {z : Space d} {ρ : ℝ} (hρ : 0 ≤ ρ) (h : ∀ y ∈ A ∩ T.W m i, ‖y - z‖ < ρ) :
    (m : ℝ) ≤ (pen α m T i f A).toReal + m * (4 * d * ρ / msh m) := by
  have h1 := pen_le_add α m T i f (A' := ∅) hρ fun y hy hy' => absurd (h y hy) (not_lt.2 hy')
  rwa [pen_empty, ENNReal.toReal_natCast] at h1

variable {Q : Par d} {x : St d} {G : Gr d}

/-- the penalty terms of the objective -/
def pt (Q : Par d) (x : St d) (G : Gr d) : ℝ := ∑ i : Fin 2, Real.exp (Q.lam * (pen Q.al Q.m Q.T i x.2 G.im).toReal)

theorem pt_nonneg : 0 ≤ pt Q x G := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

theorem obj_eq : Q.obj x G = G.mass (Q.E x) Q.w univ + ENNReal.ofReal (pt Q x G) := by
  rw [Par.obj, pt, ENNReal.ofReal_sum_of_nonneg fun _ _ => (Real.exp_pos _).le]

theorem mass_le_obj : G.mass (Q.E x) Q.w univ ≤ Q.obj x G := le_self_add

/-- below the cap a near minimizer has small mass and small penalties -/
theorem bounds_of_obj {M : ℝ} (hM : 0 < M) (h : Q.obj x G ≤ ENNReal.ofReal M) (i : Fin 2) :
    G.mass (Q.E x) Q.w univ ≤ ENNReal.ofReal M ∧ Q.lam * (pen Q.al Q.m Q.T i x.2 G.im).toReal ≤ Real.log M := by
  refine ⟨mass_le_obj.trans h, (Real.le_log_iff_exp_le hM).2 ((ENNReal.ofReal_le_ofReal_iff hM.le).1 (le_trans ?_ h))⟩
  rw [obj_eq]
  exact (ENNReal.ofReal_le_ofReal (Finset.single_le_sum (f := fun i : Fin 2 => Real.exp (Q.lam * (pen Q.al Q.m Q.T i x.2 G.im).toReal)) (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i))).trans le_add_self

/-- **The mass which a cut saves.** -/
theorem bound_of_cut (hfin : Q.obj x G ≠ ∞) (hG : IsGr (Q.E x) (V3 d) G) {ζ κ δ : ℝ} (hζ : 0 ≤ ζ) (hκ : 0 ≤ κ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hobj : Q.obj x G ≤ ENNReal.ofReal (1 + ζ) * Q.F x) {B : ℝ≥0∞}
    (h : ∀ ε : ℝ, 0 < ε → ∃ G' : Gr d, IsGr (Q.E x) (V3 d) G' ∧ G'.mass (Q.E x) Q.w univ + B ≤ G.mass (Q.E x) Q.w univ + ENNReal.ofReal κ * Q.obj x G + ENNReal.ofReal ε ∧
      ∀ i, Q.lam * (pen Q.al Q.m Q.T i x.2 G'.im).toReal ≤ Q.lam * (pen Q.al Q.m Q.T i x.2 G.im).toReal + δ) :
    B ≤ ENNReal.ofReal (κ + 2 * δ + ζ) * Q.obj x G := by
  have hM : G.mass (Q.E x) Q.w univ ≠ ∞ := ne_top_of_le_ne_top hfin mass_le_obj
  have hFO : Q.F x ≤ Q.obj x G := iInf₂_le G hG
  have hF : Q.F x ≠ ∞ := ne_top_of_le_ne_top hfin hFO
  have hexp : Real.exp δ ≤ 1 + 2 * δ := by
    have := Real.abs_exp_sub_one_le (x := δ) (by rwa [abs_of_nonneg hδ])
    rw [abs_of_nonneg hδ] at this; linarith [le_abs_self (Real.exp δ - 1)]
  have key : ∀ ε : ℝ, 0 < ε → B ≤ ENNReal.ofReal (κ + 2 * δ + ζ) * Q.obj x G + ENNReal.ofReal ε := fun ε hε => by
    obtain ⟨G', h1, h2, h3⟩ := h ε hε
    have h4 : pt Q x G' ≤ (1 + 2 * δ) * pt Q x G := by
      rw [pt, pt, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => (Real.exp_le_exp.2 (h3 i)).trans ?_
      rw [Real.exp_add, mul_comm]; exact mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
    have hs : G'.mass (Q.E x) Q.w univ + B ≠ ∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hM, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin⟩, ENNReal.ofReal_ne_top⟩) h2
    obtain ⟨hM', hB⟩ := ENNReal.add_ne_top.1 hs
    have h5 : Q.F x ≤ G'.mass (Q.E x) Q.w univ + ENNReal.ofReal (pt Q x G') := (iInf₂_le G' h1).trans_eq obj_eq
    have r5 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hM', ENNReal.ofReal_ne_top⟩) h5
    have r2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hM, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin⟩, ENNReal.ofReal_ne_top⟩) h2
    have r1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF) hobj
    have r6 := ENNReal.toReal_mono hfin hFO
    have r0 := congrArg ENNReal.toReal (obj_eq (Q := Q) (x := x) (G := G))
    rw [ENNReal.toReal_add hM' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal pt_nonneg] at r5
    rw [ENNReal.toReal_add hM' hB, ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hM, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin⟩) ENNReal.ofReal_ne_top, ENNReal.toReal_add hM (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hκ, ENNReal.toReal_ofReal hε.le] at r2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at r1
    rw [ENNReal.toReal_add hM ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal pt_nonneg] at r0
    have hm0 : 0 ≤ (G.mass (Q.E x) Q.w univ).toReal := ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_toReal hB, ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) hε.le]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [mul_nonneg hδ hm0, mul_le_mul_of_nonneg_left r6 hζ, pt_nonneg (Q := Q) (x := x) (G := G)]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have := key ε (by exact_mod_cast hε)
  rwa [ENNReal.ofReal_coe_nnreal] at this

end ChargeContinuity.C4
