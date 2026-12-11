import PositiveQMetric.S20.S20CoreDefs

/-!
# S20-CoreSplit, piece 2: the missed-box catalog (with its amplified marks)

Paper: Lemma 13.39's proof, text 4747–4750. Statement only (open); see `S20CoreAssembly.lean`
and `planning/reports/S20-CoreSplit.md`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (obox)

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- **Piece 2 of Lemma 13.39's core: the missed-box catalog, with its amplified marks**
(text 4747–4750). Given the strict local marks of the template (`S20L1339AMarks`, obtained from the
template's positive probability by `s20l_marks_of_template`) and a mark ratio `c₀ > c''`: for every
valid frame local at `ann 0 a' b'` and every `ε > 0` there are
* mark slots `Mk` (`S20cMarkSys`: finitely many deterministic slots — catalog box × amplification
  trial — filled on some samples by protected marks of ratio `c₀` in `Ω`), local and Borel at
  `ann 0 a' b'` (`S20cMarksLocal`);
* a completed-local event `G` at `ann 0 a' b'` of failure `≤ ε`,

such that almost surely on `G` every obstacle of the geometric class misses a filled mark with
positive clearance (`S20cMissed`). Paper: a trace in `K₁` is homeomorphic to a closed subset of an
interval and contains no ball (Theorem B.8), so it misses a rational box of the trial region with
positive distance; the avoidance persists near the obstacle; compactness gives a finite
deterministic catalog (PR-SV-20: `exists_finite_missed_box_catalog_for_obstacles`); local marked
configurations are amplified in every catalog box with total failure as small as desired
(Lemma 2.3; route A: `s20l_marks_catalog`). **Status: open.** -/
def S20cMissedBoxInput (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
  ∀ Dcomp : Rule p, Strong p Dcomp →
  ∀ (q₁ q₂ c : Space p.d) (c'' a ρin ρout : ℝ) (x₀ : Space p.d) (a₀ b₀ : ℝ) (L : ℕ),
    S20L1339AMarks p Ecan Dcomp q₁ q₂ c c'' a ρin ρout x₀ a₀ b₀ L →
  ∀ c₀ : ℝ, c'' < c₀ →
  ∀ (a' b' : ℝ) (Fr : S20cFrame p Ecan), S20cFrameValid Fr → S20cFrameLocal Fr a' b' →
  ∀ ε : ℝ, 0 < ε →
    ∃ Mk : S20cMarkSys p Ecan Dcomp c₀ Fr.Ω, S20cMarksLocal Mk a' b' ∧
      ∃ G : Set (Distribution p.d), S20cCL p a' b' G ∧ (normLGFLaw p.d).real Gᶜ ≤ ε ∧
        ∀ᵐ g ∂normLGFLaw p.d, g ∈ G → ∀ o ∈ Fr.Env, S20cMissed Fr.Tr Mk g o

variable {p : Parameters}

/-- **Piece 2, deterministic half (SV-20.4 for every valid frame): a finite missed-ball catalog.**
For a valid frame there are finitely many closed balls in the routing region such that every
obstacle of the (compact) geometric class has positive clearance from one of them. Proof: the trace
in `Ω` lies in an embedded interval subset (`hTrZ`, `hZ`), which has empty interior in `d ≥ 2`
(Theorem B.8, `IsEmbeddedIntervalSubset.interior_eq_empty`), so a closed ball of `Ω` misses the
trace; by upper semicontinuity of the traces (`trace_usc`) the clearance persists near the
obstacle; compactness of `Env` gives the finite catalog, chosen before the metric. -/
theorem s20c_exists_missed_ball_catalog {Ecan : Rule p} (Fr : S20cFrame p Ecan)
    (hval : S20cFrameValid Fr) :
    ∃ S : Finset (Space p.d × ℝ), (∀ q ∈ S, 0 < q.2 ∧ Metric.closedBall q.1 q.2 ⊆ Fr.Ω) ∧
      ∀ o ∈ Fr.Env, ∃ q ∈ S, ∃ δ > 0,
        ∀ y ∈ Metric.closedBall q.1 q.2, ∀ z ∈ Fr.Tr o, δ ≤ dist y z := by
  classical
  obtain ⟨hΩo, hΩc, -, hEnv⟩ := hval
  have hd : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  have hone : ∀ o ∈ Fr.Env, ∃ q : Space p.d × ℝ,
      (0 < q.2 ∧ Metric.closedBall q.1 q.2 ⊆ Fr.Ω) ∧
      ∀ᶠ o' in 𝓝[Fr.Env] o, ∃ δ > 0,
        ∀ y ∈ Metric.closedBall q.1 q.2, ∀ z ∈ Fr.Tr o', δ ≤ dist y z := by
    intro o ho
    have hint : interior (Fr.Z o) = ∅ := (Fr.hZ o ho).interior_eq_empty hd
    obtain ⟨w, hw⟩ := hΩc.nonempty
    have hx : ∃ x ∈ Fr.Ω, x ∉ Fr.Tr o := by
      by_contra hcon
      have hsub : Fr.Ω ⊆ Fr.Z o := fun x hx =>
        Fr.hTrZ o ho ⟨Classical.byContradiction fun hT => hcon ⟨x, hx, hT⟩, hx⟩
      have h' : Fr.Ω ⊆ interior (Fr.Z o) := interior_maximal hsub hΩo
      rw [hint] at h'
      exact h' hw
    obtain ⟨x, hxΩ, hxT⟩ := hx
    have hopen : IsOpen (Fr.Ω ∩ (Fr.Tr o)ᶜ) := hΩo.inter (Fr.hTr o ho).isOpen_compl
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hopen x ⟨hxΩ, hxT⟩
    have hr0 : 0 < ρ / 4 := by positivity
    have hcb : ∀ y ∈ Metric.closedBall x (ρ / 4), y ∈ Fr.Ω ∩ (Fr.Tr o)ᶜ := fun y hy =>
      hball (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (by linarith)))
    refine ⟨(x, ρ / 4), ⟨hr0, fun y hy => (hcb y hy).1⟩, ?_⟩
    filter_upwards [Fr.trace_usc o ho (ρ / 4) hr0] with o' ho'
    refine ⟨min (ρ / 4) Fr.margin, lt_min hr0 Fr.margin_pos, fun y hy z hz => ?_⟩
    have hyx : dist y x ≤ ρ / 4 := Metric.mem_closedBall.mp hy
    rcases ho' z hz with ⟨z₀, hz₀, hzz₀⟩ | hfar
    · have hxz₀ : ρ ≤ dist x z₀ := not_lt.mp fun hlt =>
        (hball (Metric.mem_ball.mpr (by rw [dist_comm]; exact hlt))).2 hz₀
      have h1 := dist_triangle x y z₀
      have h2 := dist_triangle y z z₀
      rw [dist_comm x y] at h1
      exact (min_le_left _ _).trans (by linarith)
    · have := hfar y (hcb y hy).1
      rw [dist_comm] at this
      exact (min_le_right _ _).trans this
  choose! Q hQ hQev using hone
  obtain ⟨t, htE, hcov⟩ := hEnv.elim_nhdsWithin_subcover
    (fun o => {o' | ∃ δ > 0, ∀ y ∈ Metric.closedBall (Q o).1 (Q o).2, ∀ z ∈ Fr.Tr o',
      δ ≤ dist y z}) (fun o ho => hQev o ho)
  refine ⟨t.image Q, ?_, ?_⟩
  · intro q hq
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hq
    exact hQ o (htE o ho)
  · intro o ho
    obtain ⟨o₀, ho₀, ho'⟩ := mem_iUnion₂.mp (hcov ho)
    exact ⟨Q o₀, Finset.mem_image_of_mem Q ho₀, ho'⟩

/-- **Piece 2, probabilistic half: amplified marks in finitely many prescribed balls.**
Given the strict local marks of the template and a mark ratio `c₀ > c''`, for every open region
`Ω ⊆ ann 0 a' b'`, every finite family of closed balls in `Ω` and every `ε > 0`: mark slots in `Ω`,
local and Borel at `ann 0 a' b'`, and a completed-local event of failure `≤ ε` on which, almost
surely, every ball contains the whole curve of some filled mark. Paper: "Amplify local marked
configurations in every catalog box as in Lemma 13.28, with total failure as small as desired"
(text 4749–4750); route A proves the amplification of the template events (`s20l_marks_catalog`);
what remains is to turn a template outcome into a protected mark curve (Lemma 12.6,
`s21_protectedMark_of_localTemplate`) through a local Borel selection. **Status: open.** -/
def S20cBallMarksInput (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
  ∀ Dcomp : Rule p, Strong p Dcomp →
  ∀ (q₁ q₂ c : Space p.d) (c'' a ρin ρout : ℝ) (x₀ : Space p.d) (a₀ b₀ : ℝ) (L : ℕ),
    S20L1339AMarks p Ecan Dcomp q₁ q₂ c c'' a ρin ρout x₀ a₀ b₀ L →
  ∀ c₀ : ℝ, c'' < c₀ →
  ∀ (a' b' : ℝ) (Ω : Set (Space p.d)), IsOpen Ω → Ω ⊆ ann 0 a' b' →
  ∀ S : Finset (Space p.d × ℝ), (∀ q ∈ S, 0 < q.2 ∧ Metric.closedBall q.1 q.2 ⊆ Ω) →
  ∀ ε : ℝ, 0 < ε →
    ∃ Mk : S20cMarkSys p Ecan Dcomp c₀ Ω, S20cMarksLocal Mk a' b' ∧
      ∃ G : Set (Distribution p.d), S20cCL p a' b' G ∧ (normLGFLaw p.d).real Gᶜ ≤ ε ∧
        ∀ᵐ g ∂normLGFLaw p.d, g ∈ G → ∀ q ∈ S, ∃ j, Mk.ok g j ∧
          Mk.m g j '' Icc 0 1 ⊆ Metric.closedBall q.1 q.2

/-- **Piece 2 from its probabilistic half**: the deterministic missed-ball catalog
(`s20c_exists_missed_ball_catalog`) plus marks in its balls. -/
theorem s20cMissedBoxInput_of_ballMarks (p : Parameters) (h : S20cBallMarksInput p) :
    S20cMissedBoxInput p := by
  intro Ecan hCan hE hNorm Dcomp hD q₁ q₂ c c'' a ρin ρout x₀ a₀ b₀ L hM c₀ hc₀ a' b' Fr hval
    hloc ε hε
  obtain ⟨S, hS, hcat⟩ := s20c_exists_missed_ball_catalog Fr hval
  obtain ⟨⟨V, -, hV, hΩV, -, -⟩, -⟩ := hloc
  obtain ⟨Mk, hMk, G, hG, hGP, hGae⟩ := h Ecan hCan hE hNorm Dcomp hD q₁ q₂ c c'' a ρin ρout x₀
    a₀ b₀ L hM c₀ hc₀ a' b' Fr.Ω hval.1 (hΩV.trans hV) S hS ε hε
  refine ⟨Mk, hMk, G, hG, hGP, ?_⟩
  filter_upwards [hGae] with g hg hgG o ho
  obtain ⟨q, hq, δ, hδ, hcl⟩ := hcat o ho
  obtain ⟨j, hj, hsub⟩ := hg hgG q hq
  exact ⟨j, hj, δ, hδ, fun x hx y hy => hcl x (hsub hx) y hy⟩

end PositiveQMetric
