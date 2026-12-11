import PositiveQMetric.S06.Objective

/-!
# Multiplicative bounds survive union mass, positive sums and infima

The deterministic algebraic adapters in SV-06.11, Lemma 6.1,
paper pp. 26–27, text lines 1423–1437. These lemmas isolate the exact
operations used after the kernel and penalty estimates; they do not
assume a Gaussian concentration result or an estimate on `networkF`.
-/

noncomputable section

open Set MeasureTheory

namespace PositiveQMetric

theorem networkObjective_le_exp_mul {d : ℕ} {T : NetworkGeometry d}
    (G : MarkedPolygonalNetwork T) (w w' : NetworkDensity d)
    (Z Z' : Fin 2 → NetworkBarrier d) (C : Scale) (lam : NetworkPenaltyParameter)
    {s : ℝ} (hdensity : ∀ x ∈ G.graph.trace, w'.val x ≤ Real.exp s * w.val x)
    (hpenalty : ∀ i, lam.val * (G.penalty (Z' i) i - G.penalty (Z i) i) ≤ s) :
    G.objective w' Z' C lam ≤ Real.exp s * G.objective w Z C lam := by
  have hm := G.graph.mass_le_mul (c := ENNReal.ofReal (Real.exp s))
    ENNReal.ofReal_ne_top (w := fun x => ENNReal.ofReal (w.val x))
      (w' := fun x => ENNReal.ofReal (w'.val x)) (fun x hx => by
        simpa only [ENNReal.ofReal_mul (Real.exp_nonneg s)] using
          ENNReal.ofReal_le_ofReal (hdensity x hx))
  have hmreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (G.density_mass_lt_top w).ne) hm
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg s)] at hmreal
  have hp (i : Fin 2) : C.val * Real.exp (lam.val * G.penalty (Z' i) i) ≤
      Real.exp s * (C.val * Real.exp (lam.val * G.penalty (Z i) i)) := by
    have h := Real.exp_le_exp.mpr (show lam.val * G.penalty (Z' i) i ≤
        s + lam.val * G.penalty (Z i) i by nlinarith [hpenalty i])
    rw [Real.exp_add] at h
    have hc := mul_le_mul_of_nonneg_left h C.property.le
    nlinarith
  dsimp [MarkedPolygonalNetwork.objective]
  nlinarith [hp 0, hp 1]

/-- The same actual family of admissible networks on both sides allows taking infima. -/
theorem networkF_le_exp_mul {d : ℕ} (T : NetworkGeometry d)
    (w w' : NetworkDensity d) (Z Z' : Fin 2 → NetworkBarrier d)
    (C : Scale) (lam : NetworkPenaltyParameter) {s : ℝ}
    (hdensity : ∀ x ∈ T.ambient, w'.val x ≤ Real.exp s * w.val x)
    (hpenalty : ∀ G : MarkedPolygonalNetwork T, ∀ i,
      lam.val * (G.penalty (Z' i) i - G.penalty (Z i) i) ≤ s) :
    networkF T w' Z' C lam ≤ Real.exp s * networkF T w Z C lam := by
  haveI := exists_markedPolygonalNetwork T
  have h : networkF T w' Z' C lam / Real.exp s ≤ networkF T w Z C lam := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨G, rfl⟩
    apply (div_le_iff₀ (Real.exp_pos s)).mpr
    have hG := networkObjective_le_exp_mul G w w' Z Z' C lam
      (fun x hx => hdensity x (G.graph_subset hx)) (hpenalty G)
    exact (networkF_le_objective T w' Z' C lam G).trans (by nlinarith [hG])
  simpa only [mul_comm] using (div_le_iff₀ (Real.exp_pos s)).mp h

/-- Positive multiplicative comparison is precisely additive comparison of logarithms. -/
theorem networkF_abs_log_sub_le {d : ℕ} (T : NetworkGeometry d)
    (w w' : NetworkDensity d) (Z Z' : Fin 2 → NetworkBarrier d)
    (C : Scale) (lam : NetworkPenaltyParameter) {s : ℝ}
    (hdensity : ∀ x ∈ T.ambient, w'.val x ≤ Real.exp s * w.val x)
    (hdensity' : ∀ x ∈ T.ambient, w.val x ≤ Real.exp s * w'.val x)
    (hpenalty : ∀ G : MarkedPolygonalNetwork T, ∀ i,
      lam.val * |G.penalty (Z' i) i - G.penalty (Z i) i| ≤ s) :
    |Real.log (networkF T w' Z' C lam) - Real.log (networkF T w Z C lam)| ≤ s := by
  have h1 := networkF_le_exp_mul T w w' Z Z' C lam hdensity (fun G i =>
    (mul_le_mul_of_nonneg_left (le_abs_self _) (le_trans zero_le_one lam.property)).trans
      (hpenalty G i))
  have h2 := networkF_le_exp_mul T w' w Z' Z C lam hdensity' (fun G i => by
    have h := (mul_le_mul_of_nonneg_left (neg_le_abs _) (le_trans zero_le_one lam.property)).trans
      (hpenalty G i)
    nlinarith)
  have hF := networkF_pos T w Z C lam
  have hF' := networkF_pos T w' Z' C lam
  have hl1 := Real.log_le_log hF' h1
  have hl2 := Real.log_le_log hF h2
  rw [Real.log_mul (Real.exp_pos s).ne' hF.ne', Real.log_exp] at hl1
  rw [Real.log_mul (Real.exp_pos s).ne' hF'.ne', Real.log_exp] at hl2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end PositiveQMetric

#print axioms PositiveQMetric.networkObjective_le_exp_mul
#print axioms PositiveQMetric.networkF_le_exp_mul
#print axioms PositiveQMetric.networkF_abs_log_sub_le
