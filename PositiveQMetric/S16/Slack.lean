import PositiveQMetric.S16.Separation
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Endpoint and cut slack in SV-16.8

Proposition 13.19, (13.13), paper p. 68, text lines 3602–3608 and
3626–3640. The original endpoint lower tests are global extended distances.
The finite common cut reserve is chosen before the wall multiplier or discount.
This module proves the slack and neighborhood choices; the tree bodies and
wall slabs are separate geometric obligations.
-/

set_option autoImplicit false
noncomputable section

namespace PositiveQMetric

open Set
open scoped ENNReal

/-- The finite simultaneous endpoint and cut-slack choices in SV-16.8.
No real conversion of a possibly infinite metric distance is used. -/
theorem s16_exists_endpoint_cut_slack {X I : Type*} [TopologicalSpace X]
    [Fintype I] [Nonempty I] (D : LSCMetric X)
    (u v : I → X) (a ℓ : I → ℝ) {c₀ c₁ : ℝ}
    (hc : c₀ < c₁) (ha : ∀ i, 0 < a i) (hℓ : ∀ i, 0 ≤ ℓ i)
    (hshort : ∀ i, ℓ i < c₀ * a i)
    (hend : ∀ i, ENNReal.ofReal (a i) < D (u i, v i)) :
    ∃ (cprime ηcut : ℝ) (a' : I → ℝ) (Ou Ov : I → Set X),
      c₀ < cprime ∧ cprime < c₁ ∧ 0 < cprime ∧ 0 < ηcut ∧
      (∀ i, 0 < a' i ∧ ℓ i / cprime < a' i ∧ a' i < a i) ∧
      (∀ i, ℓ i + 2 * ηcut < cprime * a' i) ∧
      (∀ i, IsOpen (Ou i) ∧ IsOpen (Ov i) ∧ u i ∈ Ou i ∧ v i ∈ Ov i ∧
        Disjoint (Ou i) (Ov i) ∧
        ∀ x ∈ Ou i, ∀ y ∈ Ov i, ENNReal.ofReal (a' i) < D (x, y)) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hc₀ : 0 < c₀ := by
    have hprod : 0 < c₀ * a i₀ := (hℓ i₀).trans_lt (hshort i₀)
    exact (mul_pos_iff.mp hprod).resolve_right (fun h => (ha i₀).not_ge h.2.le) |>.1
  obtain ⟨cprime, hcprime₀, hcprime₁⟩ := exists_between hc
  have hcprime : 0 < cprime := hc₀.trans hcprime₀
  have hgap (i : I) : ℓ i / cprime < a i := by
    apply (div_lt_iff₀ hcprime).mpr
    calc
      ℓ i < c₀ * a i := hshort i
      _ < a i * cprime := by nlinarith [ha i]
  choose a' ha'low ha'high using fun i => exists_between (hgap i)
  have ha'pos (i : I) : 0 < a' i :=
    (div_nonneg (hℓ i) hcprime.le).trans_lt (ha'low i)
  let gap : I → ℝ := fun i => (cprime * a' i - ℓ i) / 4
  have hgappos (i : I) : 0 < gap i := by
    have hmul : ℓ i < a' i * cprime := (div_lt_iff₀ hcprime).mp (ha'low i)
    dsimp [gap]
    nlinarith
  let ηcut : ℝ := Finset.univ.inf' Finset.univ_nonempty gap
  have hηcut : 0 < ηcut :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hgappos i
  have hηcut_le (i : I) : ηcut ≤ gap i := Finset.inf'_le gap (Finset.mem_univ i)
  have hcuts (i : I) : ℓ i + 2 * ηcut < cprime * a' i := by
    have hle := hηcut_le i
    have hpos := hgappos i
    dsimp [gap] at hle hpos
    linarith
  have hneighborhoods (i : I) := s16_endpoint_lower_neighborhoods D
    (u := u i) (v := v i) (a := a' i)
    ((ENNReal.ofReal_le_ofReal (ha'high i).le).trans_lt (hend i))
  choose Ou Ov hOu hOv hu hv hdisj hdist using hneighborhoods
  exact ⟨cprime, ηcut, a', Ou, Ov, hcprime₀, hcprime₁, hcprime, hηcut,
    fun i => ⟨ha'pos i, ha'low i, ha'high i⟩, hcuts,
    fun i => ⟨hOu i, hOv i, hu i, hv i, hdisj i, hdist i⟩⟩

end PositiveQMetric
