import PositiveQMetric.S21.B_16Contract
import PositiveQMetric.S21.B_Inputs
import PositiveQMetric.Metric.Internal

/-!
# SV-21.11 → SV-21.12: from bracketing contacts to the named fresh-contact input

Theorem 13.46, paper p. 97, text lines 5094–5100 (SV-21.11 of the blueprint): "Their outer
endpoints are outside the target working region […] the gate argument gives the original canonical
connection of cost below `ϵ₀ s_i`. These contacts survive, so their current hybrid interval may be
deleted."

The forward prover's SV-21.11 (`s21_fresh_inactive_contacts`, claimed by PR-SV-21) produces two
contacts `α < β` bracketing every support visit in a closed interval and an **internal distance**
`E(P α, P β; W) < ε`. The restoration ledger of SV-21.12 (`s21B_restored_of_fresh`) consumes the
named input `S21_11FreshContactsInput`: **strict** bracketing and an **actual** Euclidean-continuous
canonical curve on `[α, β]`. This file proves the conversion:

* `s21B_reparam_interval`: affine reparametrization of a curve between two parameter intervals;
* `s21B_curve_of_internal_lt`: an actual curve on `[α, β]` below an internal distance;
* `s21B_strict_of_closed_bracket`: with an open support, a continuous path and global endpoints
  off the support, closed bracketing is strict (a contact on the open support would have visits on
  both sides);
* `s21B_freshContactsInput_of_internal`: the named input from the closed-bracket form.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

variable {X : Type*} [TopologicalSpace X]

/-- Affine reparametrization of a curve on `[a₀, b₀]` onto `[a, b]`, `a < b`. -/
theorem s21B_reparam_interval (E : ExtMetric X) (hval : Continuous E.val)
    (γ : ℝ → X) {a₀ b₀ : ℝ} (hγ : E.IsCurve γ a₀ b₀) {a b : ℝ} (hab : a < b) {W : Set X}
    (hW : MapsTo γ (Icc a₀ b₀) W) :
    ∃ γ' : ℝ → X, E.IsCurve γ' a b ∧ ContinuousOn γ' (Icc a b) ∧ γ' a = γ a₀ ∧ γ' b = γ b₀ ∧
      MapsTo γ' (Icc a b) W ∧ E.len γ' a b = E.len γ a₀ b₀ := by
  have hd : 0 < b - a := sub_pos.mpr hab
  have hd₀ : 0 ≤ b₀ - a₀ := sub_nonneg.mpr hγ.1
  set φ : ℝ → ℝ := fun s => a₀ + (s - a) * ((b₀ - a₀) / (b - a)) with hφ
  have hφa : φ a = a₀ := by simp [φ]
  have hφb : φ b = b₀ := by simp only [φ]; field_simp; ring
  have hmono : MonotoneOn φ (Icc a b) := fun x _ y _ hxy => by
    simp only [φ]
    have : 0 ≤ (b₀ - a₀) / (b - a) := div_nonneg hd₀ hd.le
    nlinarith
  have hmaps : MapsTo φ (Icc a b) (Icc a₀ b₀) := fun s hs => by
    refine ⟨?_, ?_⟩
    · have := hmono ⟨le_rfl, hab.le⟩ hs hs.1; rwa [hφa] at this
    · have := hmono hs ⟨hab.le, le_rfl⟩ hs.2; rwa [hφb] at this
  have hφc : ContinuousOn φ (Icc a b) := by fun_prop
  refine ⟨γ ∘ φ, ⟨hab.le, hγ.2.comp hφc hmaps⟩,
    (hval.comp_continuousOn hγ.2).comp hφc hmaps, by simp [hφa], by simp [hφb],
    fun s hs => hW (hmaps hs), ?_⟩
  have hrep := curveLength_comp_of_continuousOn_monotoneOn (E.pt ∘ γ) (φ := φ) hab.le hφc hmono
  change curveLength ((E.pt ∘ γ) ∘ φ) a b = curveLength (E.pt ∘ γ) a₀ b₀
  rw [hrep, hφa, hφb]

/-- An actual curve on `[α, β]` inside `W` below an internal distance. -/
theorem s21B_curve_of_internal_lt (E : ExtMetric X) (hval : Continuous E.val) {W : Set X}
    {x y : W} {B : ℝ≥0∞} (hlt : E.internal W (x, y) < B) {α β : ℝ} (hαβ : α < β) :
    ∃ γ : ℝ → X, E.IsCurve γ α β ∧ ContinuousOn γ (Icc α β) ∧ γ α = x ∧ γ β = y ∧
      MapsTo γ (Icc α β) W ∧ E.len γ α β < B := by
  rw [E.internal_eq_iInf_len] at hlt
  simp only [iInf_lt_iff] at hlt
  obtain ⟨P, a₀, b₀, hP, hW, ha, hb, hlen⟩ := hlt
  obtain ⟨γ, hc, hcont, h0, h1, hmaps, hl⟩ := s21B_reparam_interval E hval P hP hαβ hW
  exact ⟨γ, hc, hcont, h0.trans ha, h1.trans hb, hmaps, hl ▸ hlen⟩

/-- **Strict bracketing.** If the support is open, the path is continuous on `[0,T]`, and the
global endpoints are off the support, a closed bracket `[α, β]` of all visits is strict. -/
theorem s21B_strict_of_closed_bracket (P : ℝ → X) {T : ℝ} (hP : ContinuousOn P (Icc 0 T))
    {supp : Set X} (hsupp : IsOpen supp) (h0 : P 0 ∉ supp) (hT : P T ∉ supp) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : β ≤ T)
    (hbr : ∀ t ∈ Icc (0 : ℝ) T, P t ∈ supp → t ∈ Icc α β) :
    ∀ t ∈ Icc (0 : ℝ) T, P t ∈ supp → t ∈ Ioo α β := by
  intro t ht hts
  have hin := hbr t ht hts
  have hnbhd : P ⁻¹' supp ∈ 𝓝[Icc 0 T] t :=
    (hP t ht).preimage_mem_nhdsWithin (hsupp.mem_nhds hts)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hnbhd
  refine ⟨lt_of_le_of_ne hin.1 fun hαt => ?_, lt_of_le_of_ne hin.2 fun htβ => ?_⟩
  · -- a visit at the left contact: visits just before it contradict the bracket
    subst hαt
    rcases hα.eq_or_lt with h0α | h0α
    · exact h0 (h0α ▸ hts)
    · set u := max 0 (α - ε / 2) with hu
      have hu0 : 0 ≤ u := le_max_left _ _
      have huα : u < α := max_lt h0α (by linarith)
      have hdist : dist u α < ε := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        have : α - ε / 2 ≤ u := le_max_right _ _
        linarith
      have hvis : P u ∈ supp := hball ⟨Metric.mem_ball.mpr hdist, hu0, huα.le.trans ht.2⟩
      have := (hbr u ⟨hu0, huα.le.trans ht.2⟩ hvis).1
      linarith
  · subst htβ
    rcases hβ.eq_or_lt with hβT | hβT
    · exact hT (hβT ▸ hts)
    · set u := min T (t + ε / 2) with hu
      have huT : u ≤ T := min_le_left _ _
      have hβu : t < u := lt_min hβT (by linarith)
      have hdist : dist u t < ε := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        have : u ≤ t + ε / 2 := min_le_right _ _
        linarith
      have hvis : P u ∈ supp := hball ⟨Metric.mem_ball.mpr hdist, ht.1.trans hβu.le, huT⟩
      have := (hbr u ⟨ht.1.trans hβu.le, huT⟩ hvis).2
      linarith

/-- **SV-21.11 in the closed-bracket/internal-distance form → the named input of SV-21.12.** -/
theorem s21B_freshContactsInput_of_internal (E : ExtMetric X) (hval : Continuous E.val)
    (P : ℝ → X) {T ε₀ s : ℝ} (hP : ContinuousOn P (Icc 0 T)) {W supp : Set X}
    (hsupp : IsOpen supp) (h0 : P 0 ∉ supp) (hT : P T ∉ supp)
    (hcontacts : (∃ t ∈ Icc (0 : ℝ) T, P t ∈ supp) →
      ∃ α β : ℝ, 0 ≤ α ∧ α < β ∧ β ≤ T ∧ ∃ hα : P α ∈ W, ∃ hβ : P β ∈ W,
        (∀ t ∈ Icc (0 : ℝ) T, P t ∈ supp → t ∈ Icc α β) ∧
        E.internal W (⟨P α, hα⟩, ⟨P β, hβ⟩) < ENNReal.ofReal (ε₀ * s)) :
    S21_11FreshContactsInput E P T ε₀ s W supp := by
  intro hvis
  obtain ⟨α, β, hα, hαβ, hβ, hαW, hβW, hbr, hint⟩ := hcontacts hvis
  obtain ⟨γ, hc, hcont, hγα, hγβ, hmaps, hlen⟩ := s21B_curve_of_internal_lt E hval hint hαβ
  exact ⟨α, β, hα, hαβ, hβ, s21B_strict_of_closed_bracket P hP hsupp h0 hT hα hβ hbr,
    γ, hcont, hc, hγα, hγβ, hmaps, hlen⟩

end PositiveQMetric

#print axioms PositiveQMetric.s21B_reparam_interval
#print axioms PositiveQMetric.s21B_curve_of_internal_lt
#print axioms PositiveQMetric.s21B_strict_of_closed_bracket
#print axioms PositiveQMetric.s21B_freshContactsInput_of_internal
