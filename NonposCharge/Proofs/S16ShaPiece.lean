import NonposCharge.Proofs.S16ShaPath
import NonposCharge.Proofs.S06InsLevel
import NonposCharge.Defs.S05
import Mathlib.Analysis.Polynomial.Basic

/-!
# The pieces of the chains (Propositions 16.19 and 5.6)

One outcome, one point `x`, one level `j`; `V = C_{P₀(j)2^{-j}}(x) ⊆ Ω`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox)
open HigherDimLFPP.Perc (Zd LAdj)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Sha

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P}

theorem two_rpow_pos (j : ℝ) : (0 : ℝ) < (2 : ℝ) ^ (-j) := Real.rpow_pos_of_pos two_pos _

theorem pt_mem (X : MeshPoints S ξ) (t : ℝ≥0) (j : ℕ) (n : Zd d) (ω : Ω) :
    X.pt t j n ω ∈ cbox (vtx j n) (rhoZero * (2 : ℝ) ^ (-(j : ℝ))) :=
  mem_cbox_of_norm_le (mem_closedBall_iff_norm.1 (X.sampler_mem j n (S.bandC j t ω) (X.unif j n ω)))

theorem one_le_rOne (d : ℕ) : 1 ≤ rOne d := by
  unfold rOne rZero; have : 0 ≤ 5 * Real.sqrt d * (512 * (d : ℝ) ^ 2) := by positivity
  linarith

omit [NeZero d] in
theorem vtx_mem_edgeDom (j : ℕ) (n : Zd d) : vtx j n ∈ cbox (vtx j n) (rOne d * (2 : ℝ) ^ (-(j : ℝ))) := fun i => by
  have := one_le_rOne d
  have := two_rpow_pos (j : ℝ)
  simp only [sub_self, abs_zero]; positivity

theorem pt_mem_edgeDom (X : MeshPoints S ξ) (t : ℝ≥0) (j : ℕ) (n : Zd d) (ω : Ω) :
    X.pt t j n ω ∈ cbox (vtx j n) (rOne d * (2 : ℝ) ^ (-(j : ℝ))) := fun i =>
  (pt_mem X t j n ω i).trans (mul_le_mul_of_nonneg_right ((by norm_num [rhoZero] : rhoZero ≤ 1).trans (one_le_rOne d)) (two_rpow_pos _).le)

variable (X : MeshPoints S ξ) {D : DepthParam d} {t : ℝ≥0} {ω : Ω} {j : ℕ} {V : Set (Space d)}

/-- Edge costs below the threshold `C₀ 2^{-j} 𝔅_{t-j}` are smaller than `2 C₀ 2^{-j} 𝔅_{t-j}`. -/
theorem thr_lt (hC₀ : 0 < D.C₀) (hB : 0 < D.B (t - j)) :
    (X.labels D t ω).thr j < ENNReal.ofReal (2 * D.C₀ * (2 : ℝ) ^ (-(j : ℝ)) * D.B (t - j)) := by
  have h : 0 < D.C₀ * (2 : ℝ) ^ (-(j : ℝ)) * D.B (t - j) := mul_pos (mul_pos hC₀ (two_rpow_pos _)) hB
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)

/-- A route of good vertices, with its edges replaced by paths. -/
theorem joined_route (hjt : (j : ℝ) ≤ t) (hC₀ : 0 < D.C₀) (hB : 0 < D.B (t - j)) (hV : V ⊆ D.geo.dom) {N : ℝ} {u v : Zd d} {γ : List (Zd d)}
    (h : (X.labels D t ω).IsRoute j N V u v γ) :
    Joined ξ (fun z => S.H j t z ω) V (X.pt t j u ω) (X.pt t j v ω)
      (ENNReal.ofReal (N * (2 * D.C₀ * (2 : ℝ) ^ (-(j : ℝ)) * D.B (t - j)))) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hf := S.continuous_H hjt ω
  have hr : 0 < rOne d * (2 : ℝ) ^ (-(j : ℝ)) := mul_pos (by linarith [one_le_rOne d]) (two_rpow_pos _)
  have hc : 0 ≤ 2 * D.C₀ * (2 : ℝ) ^ (-(j : ℝ)) * D.B (t - j) := by have := two_rpow_pos (j : ℝ); positivity
  refine (joined_chain (c := ENNReal.ofReal (2 * D.C₀ * (2 : ℝ) ^ (-(j : ℝ)) * D.B (t - j))) (g := fun n => X.pt t j n ω) hf γ u v h1 h2 h3
    (fun n hn => (h5 n hn).2 (pt_mem_edgeDom X t j n ω)) fun n hn n' _ hnn' => ?_).mono subset_rfl ?_
  · have hle : X.levelCost t j n n' ω ≤ (X.labels D t ω).thr j :=
      (h5 n hn).1 (hV ((h5 n hn).2 (vtx_mem_edgeDom j n))) n' hnn'
    exact (joined_of_dist_lt hf hr (hle.trans_lt (thr_lt X hC₀ hB))).mono (h5 n hn).2 le_rfl
  · rw [ENNReal.ofReal_mul ((Nat.cast_nonneg _).trans h4), ← ENNReal.ofReal_natCast]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal h4) le_rfl

/-- The interlevel edge at a nice vertex. -/
theorem joined_inter (hjt : (j : ℝ) ≤ t) (hC₀ : 0 < D.C₀) (hB : 0 < D.B (t - j)) (hV : V ⊆ D.geo.dom) {n : Zd d} (hj : j < ⌊t⌋₊)
    (hn : n ∈ (X.labels D t ω).nice j) (hnV : cbox (vtx j n) (rOne d * (2 : ℝ) ^ (-(j : ℝ))) ⊆ V) :
    Joined ξ (fun z => S.H j t z ω) V (X.pt t j n ω) (X.pt t (j + 1) (child n) ω)
      (ENNReal.ofReal (2 * D.C₀ * (2 : ℝ) ^ (-(j : ℝ)) * D.B (t - j))) := by
  have hr : 0 < rOne d * (2 : ℝ) ^ (-(j : ℝ)) := mul_pos (by linarith [one_le_rOne d]) (two_rpow_pos _)
  have hle : X.interCost t j n ω ≤ (X.labels D t ω).thr j := (hn.2 hj).1 (hV (hnV (vtx_mem_edgeDom j n)))
  exact (joined_of_dist_lt (S.continuous_H hjt ω) hr (hle.trans_lt (thr_lt X hC₀ hB))).mono hnV le_rfl

variable {x : Space d}

omit [NeZero d] in
/-- The edge domains at an admissible `v_j(x)` are in `C_{P₀(j)2^{-j}}(x)`. -/
theorem edgeDom_sub (hP₀ : IsRoutePoly d D.P₀) {L : LabelData d} {n : Zd d} (hn : L.IsNear j x n) :
    cbox (vtx j n) (rOne d * (2 : ℝ) ^ (-(j : ℝ))) ⊆ cbox x (D.P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ))) := fun y hy i => by
  have h1 := hP₀.near hn i
  have h2 := hy i
  have h3 := hP₀.le_eval j j.cast_nonneg
  have h4 := two_rpow_pos (j : ℝ)
  have h5 : rOne d * (2 : ℝ) ^ (-(j : ℝ)) ≤ 1 / 2 * D.P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) h4.le
  calc |y i - x i| ≤ |y i - vtx j n i| + |vtx j n i - x i| := abs_sub_le _ _ _
    _ ≤ _ := by linarith

/-- The last piece: the segment from the mesh point to `x`. -/
theorem joined_last (hξ : 0 < ξ) (hP₀ : IsRoutePoly d D.P₀) (hjt : (j : ℝ) ≤ t) {n : Zd d} (hn : (X.labels D t ω).IsNear j x n) :
    Joined ξ (fun z => S.H j t z ω) (cbox x (D.P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)))) (X.pt t j n ω) x
      (ENNReal.ofReal (Real.exp (ξ * supOn (fun z => S.H j t z ω) (cbox x (D.P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ))))) *
        (Real.sqrt d * (D.P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)))))) := by
  have hf := S.continuous_H hjt ω
  set V := cbox x (D.P₀.eval (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ))) with hV
  have h3 := hP₀.le_eval j j.cast_nonneg
  have hR := one_le_rOne d
  have hx : x ∈ V := fun i => by
    have h4 := two_rpow_pos (j : ℝ)
    have : 0 ≤ D.P₀.eval (j : ℝ) := by linarith
    simp only [sub_self, abs_zero]; positivity
  have hy : X.pt t j n ω ∈ V := edgeDom_sub hP₀ hn (pt_mem_edgeDom X t j n ω)
  have hbdd : BddAbove ((fun z => S.H j t z ω) '' V) := (HigherDimLQGMetric.DGZ.isCompact_cbox _ _).bddAbove_image hf.continuousOn
  refine (joined_seg hf (PositiveQMetric.convex_cbox' _ _) hy hx (B := Real.exp (ξ * supOn (fun z => S.H j t z ω) V)) fun z hz => ?_).mono
    subset_rfl (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le))
  · exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨z, hz, rfl⟩) hξ.le)
  · rw [norm_sub_rev]; exact norm_le_of_mem_cbox_S04Aco hy

omit [NeZero d] in
/-- `C_{P₀(j)2^{-j}}(x) ⊆ Ω` if `P₀(j)2^{-j} ≤ ϱ`. -/
theorem cbox_sub_dom (G : Geometry d) {x : Space d} (hx : x ∈ G.core) {r : ℝ} (hr : r ≤ G.rad) : cbox x r ⊆ G.dom := fun y hy => by
  by_contra h
  obtain ⟨i, hi⟩ := G.dist_core x hx y h
  have := hy i
  rw [abs_sub_comm] at this
  linarith [G.rad_pos]

/-- A polynomial is eventually smaller than `ε 2^{aj}`, `a > 0`. -/
theorem exists_poly_le (p : Polynomial ℝ) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) : ∃ m : ℕ, ∀ j : ℕ, m ≤ j → p.eval (j : ℝ) ≤ ε * (2 : ℝ) ^ (a * j) := by
  have hb : 0 < a * Real.log 2 := mul_pos ha (Real.log_pos one_lt_two)
  have h1 : (fun y : ℝ => p.eval y) =o[atTop] fun y => Real.exp (a * Real.log 2 * y) := by
    refine (Polynomial.isBigO_atTop_of_degree_le p (Polynomial.X ^ p.natDegree) (by simp)).trans_isLittleO ?_
    simpa using isLittleO_pow_exp_pos_mul_atTop (k := p.natDegree) hb
  obtain ⟨m, hm⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually (h1.bound hε))
  refine ⟨m, fun j hj => (le_abs_self _).trans ((hm j hj).trans_eq ?_)⟩
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.rpow_def_of_pos two_pos]
  congr 2; ring

end NonposCharge.Proofs.Sha
