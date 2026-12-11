import PositiveQMetric.Prelim.E24InternalTransfer
import PositiveQMetric.Interfaces.I11Close2

/-!
# E-24 round 4: the middle-shell crossing is an internal crossing

For a length metric whose metric topology is finer than the Euclidean one (`Continuous A.val`),
the lower crossing bound of the middle shell `{r ≤ ρ(·-z) ≤ 2r}` (global distances between
the two boundary components) holds iff the same bound holds for the internal distances of any
set `V` containing the closed shell. A short global path is cut at its first visit of the outer
boundary and the last earlier visit of the inner boundary; the piece in between stays in the
closed shell.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

/-- The closed middle shell of `(z, r)`. -/
def e24MiddleShell {d : ℕ} (z : Space d) (r : ℝ) : Set (Space d) :=
  {x | r ≤ cubicalRadius (x - z) ∧ cubicalRadius (x - z) ≤ 2 * r}

/-- Cutting a continuous real function between its first visit of level `2r` and the last
earlier visit of level `r`. -/
theorem e24_cut_times {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) {r : ℝ} (hr : 0 < r)
    (h0 : f 0 = r) (h1 : f 1 = 2 * r) :
    ∃ τ₁ τ₂ : ℝ, 0 ≤ τ₁ ∧ τ₁ ≤ τ₂ ∧ τ₂ ≤ 1 ∧ f τ₁ = r ∧ f τ₂ = 2 * r ∧
      ∀ τ ∈ Icc τ₁ τ₂, r ≤ f τ ∧ f τ ≤ 2 * r := by
  -- first visit of the outer level
  set S₂ := {τ ∈ Icc (0 : ℝ) 1 | 2 * r ≤ f τ} with hS₂
  have hS₂c : IsClosed S₂ := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS₂ne : S₂.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [h1]⟩
  have hS₂bdd : BddBelow S₂ := ⟨0, fun τ hτ => hτ.1.1⟩
  set τ₂ := sInf S₂ with hτ₂
  have hτ₂mem : τ₂ ∈ S₂ := hS₂c.csInf_mem hS₂ne hS₂bdd
  have hτ₂lt : ∀ τ ∈ Icc (0 : ℝ) 1, τ < τ₂ → f τ < 2 * r := by
    intro τ hτ hlt
    by_contra hge
    exact not_le.2 hlt (csInf_le hS₂bdd ⟨hτ, not_lt.1 hge⟩)
  have hτ₂pos : 0 < τ₂ := by
    rcases (hτ₂mem.1.1).lt_or_eq with h | h
    · exact h
    · have := hτ₂mem.2; rw [← h, h0] at this; linarith
  have hfτ₂ : f τ₂ = 2 * r := by
    refine le_antisymm ?_ hτ₂mem.2
    have hcl : IsClosed {τ ∈ Icc (0 : ℝ) 1 | f τ ≤ 2 * r} :=
      hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hsub : Ico 0 τ₂ ⊆ {τ ∈ Icc (0 : ℝ) 1 | f τ ≤ 2 * r} := fun τ hτ =>
      ⟨⟨hτ.1, hτ.2.le.trans hτ₂mem.1.2⟩, (hτ₂lt τ ⟨hτ.1, hτ.2.le.trans hτ₂mem.1.2⟩ hτ.2).le⟩
    have hmem : τ₂ ∈ closure (Ico 0 τ₂) := by
      rw [closure_Ico hτ₂pos.ne]; exact ⟨hτ₂pos.le, le_rfl⟩
    exact (hcl.closure_subset_iff.2 hsub hmem).2
  -- last earlier visit of the inner level
  set S₁ := {τ ∈ Icc (0 : ℝ) τ₂ | f τ ≤ r} with hS₁
  have hS₁c : IsClosed S₁ :=
    (hf.mono (Icc_subset_Icc le_rfl hτ₂mem.1.2)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Iic
  have hS₁ne : S₁.Nonempty := ⟨0, ⟨le_rfl, hτ₂pos.le⟩, by rw [h0]⟩
  have hS₁bdd : BddAbove S₁ := ⟨τ₂, fun τ hτ => hτ.1.2⟩
  set τ₁ := sSup S₁ with hτ₁
  have hτ₁mem : τ₁ ∈ S₁ := hS₁c.csSup_mem hS₁ne hS₁bdd
  have hτ₁gt : ∀ τ ∈ Icc (0 : ℝ) τ₂, τ₁ < τ → r < f τ := by
    intro τ hτ hlt
    by_contra hle
    exact not_le.2 hlt (le_csSup hS₁bdd ⟨hτ, not_lt.1 hle⟩)
  have hτ₁lt : τ₁ < τ₂ := by
    rcases (hτ₁mem.1.2).lt_or_eq with h | h
    · exact h
    · have := hτ₁mem.2; rw [h, hfτ₂] at this; linarith
  have hfτ₁ : f τ₁ = r := by
    refine le_antisymm hτ₁mem.2 ?_
    have hcl : IsClosed {τ ∈ Icc (0 : ℝ) 1 | r ≤ f τ} :=
      hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hsub : Ioc τ₁ τ₂ ⊆ {τ ∈ Icc (0 : ℝ) 1 | r ≤ f τ} := fun τ hτ =>
      ⟨⟨hτ₁mem.1.1.trans hτ.1.le, hτ.2.trans hτ₂mem.1.2⟩,
        (hτ₁gt τ ⟨hτ₁mem.1.1.trans hτ.1.le, hτ.2⟩ hτ.1).le⟩
    have hmem : τ₁ ∈ closure (Ioc τ₁ τ₂) := by
      rw [closure_Ioc hτ₁lt.ne]; exact ⟨le_rfl, hτ₁lt.le⟩
    exact (hcl.closure_subset_iff.2 hsub hmem).2
  refine ⟨τ₁, τ₂, hτ₁mem.1.1, hτ₁lt.le, hτ₂mem.1.2, hfτ₁, hfτ₂, fun τ hτ => ⟨?_, ?_⟩⟩
  · rcases hτ.1.lt_or_eq with h | h
    · exact (hτ₁gt τ ⟨hτ₁mem.1.1.trans hτ.1, hτ.2⟩ h).le
    · rw [← h, hfτ₁]
  · rcases hτ.2.lt_or_eq with h | h
    · exact (hτ₂lt τ ⟨hτ₁mem.1.1.trans hτ.1, h.le.trans hτ₂mem.1.2⟩ h).le
    · rw [h, hfτ₂]

/-- **The global middle-shell crossing equals the internal one** (length metric whose
metric topology is finer than the Euclidean one). -/
theorem e24_crossing_iff_internal {d : ℕ} (A : ExtMetric (Space d)) (hL : A.IsLength)
    (hval : Continuous A.val) (z : Space d) {r : ℝ} (hr : 0 < r) {V : Set (Space d)}
    (hV : e24MiddleShell z r ⊆ V) (t : ℝ) :
    MiddleShellLowerCrossing A z r t ↔
      ∀ x y : Space d, cubicalRadius (x - z) = r → cubicalRadius (y - z) = 2 * r →
        ENNReal.ofReal t ≤ internalEDist (A.pt '' V) (A.pt x) (A.pt y) := by
  constructor
  · intro h x y hx hy
    exact (h x y hx hy).trans (edist_le_internalEDist (A.pt '' V) (A.pt x) (A.pt y))
  · intro h x y hx hy
    by_contra hlt
    push Not at hlt
    have hlen : internalEDist univ (A.pt x) (A.pt y) < ENNReal.ofReal t := by
      rw [hL x y]; exact hlt
    obtain ⟨γγ, hγ⟩ := iInf_lt_iff.1 hlen
    set γ := γγ.1
    let F : ℝ → A.Space := γ.extend
    have hFc : Continuous F := γ.continuous_extend
    let f : ℝ → ℝ := fun τ => cubicalRadius (A.val (F τ) - z)
    have hfc : Continuous f :=
      Interfaces.i11_cubicalRadius_continuous.comp ((hval.comp hFc).sub continuous_const)
    have hf0 : f 0 = r := by
      simp only [f, F, Path.extend_zero]; exact hx
    have hf1 : f 1 = 2 * r := by
      simp only [f, F, Path.extend_one]; exact hy
    obtain ⟨τ₁, τ₂, h0τ₁, h12, hτ₂1, hfτ₁, hfτ₂, hshell⟩ := e24_cut_times hfc.continuousOn hr hf0 hf1
    have hmaps : MapsTo F (Icc τ₁ τ₂) (A.pt '' V) := fun τ hτ =>
      ⟨A.val (F τ), hV (hshell τ hτ), rfl⟩
    have hle := internalEDist_le_curveLength h12 hFc.continuousOn hmaps
    have hmono : curveLength F τ₁ τ₂ ≤ curveLength F 0 1 := curveLength_mono F h0τ₁ hτ₂1
    have hkey := h (A.val (F τ₁)) (A.val (F τ₂)) hfτ₁ hfτ₂
    have : ENNReal.ofReal t ≤ pathLength γ := hkey.trans (hle.trans hmono)
    exact absurd hγ (not_lt.2 this)

end PositiveQMetric
