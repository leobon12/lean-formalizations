import BouRabeeGwynne.PaperObjects

open scoped ENNReal

namespace BouRabeeGwynne

/-- A continuous Euclidean curve with positive finite duration. -/
structure TimedCurve (d : ℕ) where
  T : ℝ
  T_pos : 0 < T
  path : Set.Icc (0 : ℝ) T → Euc d
  continuous_path : Continuous path

/-- An increasing homeomorphic change of time between two curve intervals. -/
structure Reparametrization {d : ℕ} (φ ψ : TimedCurve d) where
  toHomeomorph : Set.Icc (0 : ℝ) φ.T ≃ₜ Set.Icc (0 : ℝ) ψ.T
  strictMono : StrictMono toHomeomorph

/-- Supremal spatial error after a fixed time reparametrization. -/
noncomputable def reparametrizationCost {d : ℕ} (φ ψ : TimedCurve d)
    (h : Reparametrization φ ψ) : ℝ≥0∞ :=
  ⨆ t, ENNReal.ofReal (dist (φ.path t) (ψ.path (h.toHomeomorph t)))

/-- Equation (1.2), represented as an extended nonnegative-real infimum. -/
noncomputable def curveModTimeEDist {d : ℕ} (φ ψ : TimedCurve d) : ℝ≥0∞ :=
  ⨅ h : Reparametrization φ ψ, reparametrizationCost φ ψ h

end BouRabeeGwynne
