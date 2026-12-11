import BouRabeeGwynne.Curve

open scoped ENNReal

/-!
# Endpoint control for curves modulo time reparametrization

This is the deterministic input used in the proof of Theorem B(b): convergence
in the paper's curve-modulo-time distance forces convergence of stopped exit
points.
-/

namespace BouRabeeGwynne

namespace TimedCurve

/-- Terminal point of a timed curve. -/
def endPoint {d : ℕ} (φ : TimedCurve d) : Euc d :=
  φ.path ⟨φ.T, le_of_lt φ.T_pos, le_rfl⟩

end TimedCurve

namespace Reparametrization

/-- An increasing homeomorphism of compact intervals sends right endpoint to right endpoint. -/
lemma map_top {d : ℕ} {φ ψ : TimedCurve d} (h : Reparametrization φ ψ) :
    h.toHomeomorph ⟨φ.T, le_of_lt φ.T_pos, le_rfl⟩ =
      ⟨ψ.T, le_of_lt ψ.T_pos, le_rfl⟩ := by
  let tφ : Set.Icc (0 : ℝ) φ.T := ⟨φ.T, le_of_lt φ.T_pos, le_rfl⟩
  let tψ : Set.Icc (0 : ℝ) ψ.T := ⟨ψ.T, le_of_lt ψ.T_pos, le_rfl⟩
  obtain ⟨s, hs⟩ := h.toHomeomorph.surjective tψ
  have hsle : s ≤ tφ := by
    exact s.property.2
  have hseq : s = tφ := by
    apply le_antisymm hsle
    by_contra hnot
    have hslt : s < tφ := lt_of_not_ge hnot
    have himage_lt : h.toHomeomorph s < h.toHomeomorph tφ := h.strictMono hslt
    have himage_le : h.toHomeomorph tφ ≤ tψ := by
      exact (h.toHomeomorph tφ).property.2
    rw [hs] at himage_lt
    exact (not_lt_of_ge himage_le) himage_lt
  change h.toHomeomorph tφ = tψ
  rw [← hseq]
  exact hs

end Reparametrization

/-- Every reparametrization cost dominates terminal-point distance. -/
lemma endpoint_edist_le_reparametrizationCost {d : ℕ}
    (φ ψ : TimedCurve d) (h : Reparametrization φ ψ) :
    ENNReal.ofReal (dist φ.endPoint ψ.endPoint) ≤
      reparametrizationCost φ ψ h := by
  let tφ : Set.Icc (0 : ℝ) φ.T := ⟨φ.T, le_of_lt φ.T_pos, le_rfl⟩
  have hsup :
      ENNReal.ofReal (dist (φ.path tφ) (ψ.path (h.toHomeomorph tφ))) ≤
        reparametrizationCost φ ψ h := by
    exact le_iSup (fun t ↦ ENNReal.ofReal (dist (φ.path t) (ψ.path (h.toHomeomorph t)))) tφ
  simpa [TimedCurve.endPoint, tφ, Reparametrization.map_top h] using hsup

/-- The curve-modulo-time distance dominates terminal-point distance. -/
theorem endpoint_edist_le_curveModTimeEDist {d : ℕ} (φ ψ : TimedCurve d) :
    ENNReal.ofReal (dist φ.endPoint ψ.endPoint) ≤ curveModTimeEDist φ ψ := by
  apply le_iInf
  intro h
  exact endpoint_edist_le_reparametrizationCost φ ψ h

end BouRabeeGwynne
