import PositiveQMetric.S21.LabelChronoDet
import PositiveQMetric.S21.ShellQuantile

/-!
# T4-Chrono: the label certificate's chronological clause holds with high probability

Task T4-Chrono (QAUDIT-9 §G2.3, clause (c) of `T21R5LabelCert`, `S21/T21R5R4.lean`).

**Argument order.** `S20.ChronologicalContract E D w f U W c b ε` (`S20/B_Inputs.lean:66`) takes the
canonical (shortcut / restoration) metric first and the competitor (admissibility) metric second,
then the weight, the profile, the path buffer `U`, the working region `W`, the active ratio, the
threshold and the inactive budget. The certificate's clause (c) passes `Ecan` first, `Dcomp` second,
weight `1`, the label's profile, `U = {64^j < ‖·−z‖_∞ < 15/4·64^j}`, `W = {‖·−z‖_∞ < 4·64^j}`,
`c₁`, `b₀ s_j`, `ε₀ s_j`: the order agrees with the definition; nothing to fix.

**Result.** `t21r5_labelChrono_prob`: the target, for every profile supported in
`{ρ₁ ≤ ‖·‖_∞ ≤ ρ₂}` with `1 < ρ₁ < ρ₂ < r₀`, from ONE named hypothesis
`T21R5LabelShellProb p Ecan Dcomp C r₀` (clause (b)'s probability bound: Lemmas 13.36–13.37's
thin-shell contract at every label, shells in `(r₀, 15/4)` relative to `64^j`, at every failure
probability — T4's deliverable (b), not yet proved). The crossing input is X-ShellQ's
`s21_labelCert_lowerCrossing` applied to the strong competitor (proved). The per-outcome step is
`t21lc_contract_of_shell` (`S21/LabelChronoDet.lean`).

**Retype `ρ₂ < 4` → `ρ₂ < r₀ < 15/4`.** The target as briefed allows `ρ₂ < 4`. When the support
reaches `{‖·−z‖_∞ ≥ 15/4·64^j}` it leaves the path buffer `U`, where an admissible chronological
measure dominates nothing (it may vanish), so the active alternative is unavailable for paths that
never enter `U` and the contract would assert a uniform inactive restoration for arbitrary continuous
paths of unbounded competitor length. Proposition 13.42's geometry never has this (its supports lie
in `{3/2 < ‖·‖_∞ < 29/10}`, paper 4885–4886; design `ρ₂ = 12/5`, QAUDIT-9 §G3), and no part of the
paper bounds it. The instance used by the design is `t21r5_labelChrono_prob_design` (`r₀ = 3`,
the bundle's shell range `3 < Rsh k < 15/4`, `ρ₂ < 3`).

**What clause (c) does not give.** The free `ε₀` makes (c) a consequence of (b) and a crossing
quantile; Proposition 13.42's content — a prescribed small inactive budget `ε₀ < C·g/16` (paper
5070) for the label's own discount — is not encoded. See report T4-Chrono.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open HigherDimLQGMetric.DGZ (linfDist)

namespace PositiveQMetric

open Assembly HigherDimLQGMetric

/-- **Named hypothesis — clause (b)'s probability bound at every label** (Lemmas 13.36–13.37 in the
label's unit; T4's deliverable (b) to T3, QAUDIT-9 §G2.3, owed by the shell-contract task after
R3c): for every failure probability `pb > 0` there are an arm charge `εA > 0`, a shortcut ratio
`0 < cR < C`, a restoration quantile `Hr` and strictly increasing relative shell radii
`r₀ < Rsh k < 15/4` such that at every site `z` and level `j` the thin-shell contract
`S21BShellContract` of `(Dcomp, Ecan)` about `z`, shells `64^j · Rsh k`, unit `s21Unit p (64^j) z`,
`qR = εA/(cR + εA)`, fails with probability at most `pb`. -/
def T21R5LabelShellProb (p : Parameters) (Ecan Dcomp : Rule p) (C r₀ : ℝ) : Prop :=
  ∀ pb : ℝ, 0 < pb → ∃ (εA cR Hr : ℝ) (Rsh : ℕ → ℝ), 0 < εA ∧ 0 < cR ∧ cR < C ∧
    StrictMono Rsh ∧ (∀ k, r₀ < Rsh k ∧ Rsh k < 15 / 4) ∧
    ∀ (z : Space p.d) (j : ℤ), normLGFLaw p.d {g | ¬ S21BShellContract (Dcomp g).toExtMetric
      (Ecan g).toExtMetric z (fun k => (64 : ℝ) ^ j * Rsh k) εA (s21Unit p ((64 : ℝ) ^ j) z g)
      (εA / (cR + εA)) Hr} ≤ ENNReal.ofReal pb

/-- The cubical radius is homogeneous. -/
theorem t21lc_cubicalRadius_smul {d : ℕ} (c : ℝ) (x : Space d) :
    cubicalRadius (c • x) = |c| * cubicalRadius x := by
  unfold cubicalRadius
  have : (fun i : Fin d => (c • x) i) = c • (fun i : Fin d => x i) := by
    funext i; simp
  rw [this, norm_smul, Real.norm_eq_abs]

/-- The label unit is positive. -/
theorem t21lc_s21Unit_pos (p : Parameters) {R : ℝ} (hR : 0 < R) (z : Space p.d)
    (g : Distribution p.d) : 0 < s21Unit p R z g :=
  mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hR.ne') _) (Real.exp_pos _)

/-- **The per-outcome step at a label.** If at the field `g` the label's thin-shell contract holds
(shells `64^j · Rsh k`, `ρ₂ < Rsh 0`, `Rsh k < 15/4`) and the competitor's crossing from the
support's outer sphere `ρ₂ 64^j` to the first shell `Rsh 0 · 64^j` is at least `aD s_j`, then the
label's weight-one chronological contract holds with ratio `cR`, threshold `b₀ s_j` (`b₀ < aD`,
`b₀ < 1`) and budget `ε₀ s_j`, `ε₀ = εA((cR+εA)/cR + Hr/εA) + Hr + 1`. -/
theorem t21lc_labelContract_of_events (p : Parameters) (Ecan Dcomp : Rule p)
    (prof : Space p.d → ℝ) {ρ₂ : ℝ} (hρ₂ : 1 < ρ₂)
    (hsupp : ∀ y, prof y ≠ 0 → cubicalRadius y ≤ ρ₂)
    {εA cR Hr aD b₀ : ℝ} {Rsh : ℕ → ℝ} (hεA : 0 < εA) (hcR : 0 < cR) (hRsh : StrictMono Rsh)
    (hRsh15 : ∀ k, Rsh k < 15 / 4) (hρR : ρ₂ < Rsh 0) (hb₀ : 0 < b₀) (hb₀a : b₀ < aD)
    (hb₀1 : b₀ < 1) (z : Space p.d) (j : ℤ) (g : Distribution p.d)
    (hsh : S21BShellContract (Dcomp g).toExtMetric (Ecan g).toExtMetric z
      (fun k => (64 : ℝ) ^ j * Rsh k) εA (s21Unit p ((64 : ℝ) ^ j) z g) (εA / (cR + εA)) Hr)
    (hcr : ∀ x y : Space p.d, cubicalRadius (x - z) ≤ ρ₂ * (64 : ℝ) ^ j →
      Rsh 0 * (64 : ℝ) ^ j ≤ cubicalRadius (y - z) →
      ENNReal.ofReal (aD * s21Unit p ((64 : ℝ) ^ j) z g) ≤ (Dcomp g).toExtMetric (x, y)) :
    S20.ChronologicalContract (Ecan g).toExtMetric (Dcomp g).toExtMetric (fun _ => 1)
      (fun y => prof (((64 : ℝ) ^ j)⁻¹ • (y - z)))
      {y | (64 : ℝ) ^ j < cubicalRadius (y - z) ∧ cubicalRadius (y - z) < 15 / 4 * (64 : ℝ) ^ j}
      {y | cubicalRadius (y - z) < 4 * (64 : ℝ) ^ j} cR (b₀ * s21Unit p ((64 : ℝ) ^ j) z g)
      ((εA * ((cR + εA) / cR + Hr / εA) + Hr + 1) * s21Unit p ((64 : ℝ) ^ j) z g) := by
  set lam : ℝ := (64 : ℝ) ^ j with hlamdef
  have hlam : 0 < lam := zpow_pos (by norm_num) j
  set s : ℝ := s21Unit p lam z g with hsdef
  have hs : 0 < s := t21lc_s21Unit_pos p hlam z g
  refine t21lc_contract_of_shell (R := fun k => lam * Rsh k) (Rinf := 15 / 4 * lam)
    (ρ := ρ₂ * lam) (a := aD * s) (fun m n h => mul_lt_mul_of_pos_left (hRsh h) hlam)
    (fun k => by have := hRsh15 k; nlinarith) ?_ ?_ ?_ ?_ ?_ hs hcR hεA hsh ?_
    (mul_pos hb₀ hs) (mul_lt_mul_of_pos_right hb₀a hs) (by nlinarith)
  · -- outside the working ball
    intro x hx
    simp only [mem_ofPred_eq, not_lt] at hx
    rw [t21lc_linfDist_eq]
    linarith
  · -- the crossing annulus and the closed shells lie in the path buffer
    intro x h₁ h₂
    rw [t21lc_linfDist_eq] at h₁ h₂
    exact ⟨by nlinarith, h₂⟩
  · -- the path buffer lies in the working ball
    intro x hx
    exact (show cubicalRadius (x - z) < 4 * lam by linarith [hx.2])
  · -- the support of the label's profile
    intro x hx
    rw [t21lc_linfDist_eq]
    have h := hsupp _ hx.ne'
    rw [t21lc_cubicalRadius_smul, abs_of_pos (inv_pos.mpr hlam)] at h
    have := (inv_mul_le_iff₀ hlam).mp h
    linarith
  · -- the support's outer radius is below the first shell
    show ρ₂ * lam < lam * Rsh 0
    nlinarith
  · -- the competitor's crossing
    intro x y hx hy
    rw [t21lc_linfDist_eq] at hx hy
    exact hcr x y hx (by linarith)

/-- **T4-Chrono (clause (c) of the label certificate, Proposition 13.42 at a label, weight `1`).**
For the canonical rule `Ecan` and every strong competitor `Dcomp` (with `0 < Q p` and a.s.
`E ≤ C·D`, not needed by the proof), from the named hypothesis `T21R5LabelShellProb p Ecan Dcomp C r₀`,
for every profile `prof` supported in `{ρ₁ ≤ ‖·‖_∞ ≤ ρ₂}` with `1 < ρ₁ < ρ₂ < r₀` (briefed form:
`ρ₂ < 4`; retype in the module docstring): for every `pc > 0` there are `0 ≤ c₁ < C`, `b₀ > 0`,
`ε₀ ≥ 0` such that at every site `z` and level `j` the label's chronological contract fails with
probability at most `pc`. -/
theorem t21r5_labelChrono_prob (p : Parameters) (Ecan Dcomp : Rule p) (_hE : Strong p Ecan)
    (hD : Strong p Dcomp) (_hQ : 0 < Q p) {C : ℝ}
    (_hEC : ∀ᵐ g ∂(normLGFLaw p.d), ∀ x y : Space p.d,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y))
    {r₀ : ℝ} (hshell : T21R5LabelShellProb p Ecan Dcomp C r₀)
    (prof : Space p.d → ℝ) {ρ₁ ρ₂ : ℝ} (hρ₁ : 1 < ρ₁) (hρ₁₂ : ρ₁ < ρ₂) (hρ₂ : ρ₂ < r₀)
    (_hnn : ∀ y, 0 ≤ prof y) (_hcont : Continuous prof)
    (hsupp : ∀ y, prof y ≠ 0 → ρ₁ ≤ cubicalRadius y ∧ cubicalRadius y ≤ ρ₂) :
    ∀ pc : ℝ, 0 < pc → ∃ c₁ b₀ ε₀ : ℝ, 0 ≤ c₁ ∧ c₁ < C ∧ 0 < b₀ ∧ 0 ≤ ε₀ ∧
      ∀ (z : Space p.d) (j : ℤ), normLGFLaw p.d {g | ¬ S20.ChronologicalContract
        (Ecan g).toExtMetric (Dcomp g).toExtMetric (fun _ => 1)
        (fun y => prof (((64 : ℝ) ^ j)⁻¹ • (y - z)))
        {y | (64 : ℝ) ^ j < cubicalRadius (y - z) ∧ cubicalRadius (y - z) < 15 / 4 * (64 : ℝ) ^ j}
        {y | cubicalRadius (y - z) < 4 * (64 : ℝ) ^ j} c₁ (b₀ * s21Unit p ((64 : ℝ) ^ j) z g)
        (ε₀ * s21Unit p ((64 : ℝ) ^ j) z g)} ≤ ENNReal.ofReal pc := by
  intro pc hpc
  obtain ⟨εA, cR, Hr, Rsh, hεA, hcR, hcRC, hRsh, hRshb, hprob⟩ := hshell (pc / 2) (half_pos hpc)
  have hρ₂1 : 1 < ρ₂ := hρ₁.trans hρ₁₂
  have hρR : ρ₂ < Rsh 0 := hρ₂.trans (hRshb 0).1
  obtain ⟨aD, haD, hcrossP⟩ := s21_labelCert_lowerCrossing p hD (pc / 2) (half_pos hpc) ρ₂ (Rsh 0)
    (by linarith) hρR
  set Hr' : ℝ := max Hr 1 with hHr'def
  set b₀ : ℝ := min (aD / 2) (1 / 2) with hb₀def
  set ε₀ : ℝ := εA * ((cR + εA) / cR + Hr' / εA) + Hr' + 1 with hε₀def
  have hHr'1 : 1 ≤ Hr' := le_max_right _ _
  have hb₀ : 0 < b₀ := lt_min (half_pos haD) (by norm_num)
  have hb₀a : b₀ < aD := (min_le_left _ _).trans_lt (half_lt_self haD)
  have hb₀1 : b₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hε₀ : 0 ≤ ε₀ := by
    have : 0 ≤ (cR + εA) / cR + Hr' / εA := by positivity
    have : 0 ≤ εA * ((cR + εA) / cR + Hr' / εA) := mul_nonneg hεA.le this
    linarith
  refine ⟨cR, b₀, ε₀, hcR.le, hcRC, hb₀, hε₀, fun z j => ?_⟩
  have hsub : {g | ¬ S20.ChronologicalContract (Ecan g).toExtMetric (Dcomp g).toExtMetric
      (fun _ => 1) (fun y => prof (((64 : ℝ) ^ j)⁻¹ • (y - z)))
      {y | (64 : ℝ) ^ j < cubicalRadius (y - z) ∧ cubicalRadius (y - z) < 15 / 4 * (64 : ℝ) ^ j}
      {y | cubicalRadius (y - z) < 4 * (64 : ℝ) ^ j} cR (b₀ * s21Unit p ((64 : ℝ) ^ j) z g)
      (ε₀ * s21Unit p ((64 : ℝ) ^ j) z g)} ⊆
      {g | ¬ S21BShellContract (Dcomp g).toExtMetric (Ecan g).toExtMetric z
        (fun k => (64 : ℝ) ^ j * Rsh k) εA (s21Unit p ((64 : ℝ) ^ j) z g) (εA / (cR + εA)) Hr} ∪
      {g | ¬ ∀ x y : Space p.d, cubicalRadius (x - z) ≤ ρ₂ * (64 : ℝ) ^ j →
        Rsh 0 * (64 : ℝ) ^ j ≤ cubicalRadius (y - z) →
        ENNReal.ofReal (aD * s21Unit p ((64 : ℝ) ^ j) z g) ≤ (Dcomp g).toExtMetric (x, y)} := by
    intro g hg
    by_contra hno
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hno
    obtain ⟨hsh, hcr⟩ := hno
    exact hg (t21lc_labelContract_of_events p Ecan Dcomp prof hρ₂1 (fun y hy => (hsupp y hy).2)
      hεA hcR hRsh (fun k => (hRshb k).2) hρR hb₀ hb₀a hb₀1 z j g
      (t21lc_shellContract_mono (le_max_left _ _) hsh) hcr)
  calc _ ≤ normLGFLaw p.d (_ ∪ _) := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (pc / 2) + ENNReal.ofReal (pc / 2) := add_le_add (hprob z j) (hcrossP z j)
    _ = ENNReal.ofReal pc := by
        rw [← ENNReal.ofReal_add (half_pos hpc).le (half_pos hpc).le, add_halves]

/-- **The design instance** (QAUDIT-9 §G3: profile annulus `(7/4, 12/5)`, shells in `(3, 15/4)`,
`T21R5LabelCert`'s `T21R5ProfileShape`): with the shell hypothesis at `r₀ = 3` (the bundle's shell
range `3 < Rsh k < 15/4`), clause (c) holds with high probability for every profile with
`1 < ρ₁ < ρ₂ < 3`. -/
theorem t21r5_labelChrono_prob_design (p : Parameters) (Ecan Dcomp : Rule p) (hE : Strong p Ecan)
    (hD : Strong p Dcomp) (hQ : 0 < Q p) {C : ℝ}
    (hEC : ∀ᵐ g ∂(normLGFLaw p.d), ∀ x y : Space p.d,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y))
    (hshell : T21R5LabelShellProb p Ecan Dcomp C 3)
    (prof : Space p.d → ℝ) {ρ₁ ρ₂ : ℝ} (hρ₁ : 1 < ρ₁) (hρ₁₂ : ρ₁ < ρ₂) (hρ₂ : ρ₂ < 3)
    (hnn : ∀ y, 0 ≤ prof y) (hcont : Continuous prof)
    (hsupp : ∀ y, prof y ≠ 0 → ρ₁ ≤ cubicalRadius y ∧ cubicalRadius y ≤ ρ₂) :
    ∀ pc : ℝ, 0 < pc → ∃ c₁ b₀ ε₀ : ℝ, 0 ≤ c₁ ∧ c₁ < C ∧ 0 < b₀ ∧ 0 ≤ ε₀ ∧
      ∀ (z : Space p.d) (j : ℤ), normLGFLaw p.d {g | ¬ S20.ChronologicalContract
        (Ecan g).toExtMetric (Dcomp g).toExtMetric (fun _ => 1)
        (fun y => prof (((64 : ℝ) ^ j)⁻¹ • (y - z)))
        {y | (64 : ℝ) ^ j < cubicalRadius (y - z) ∧ cubicalRadius (y - z) < 15 / 4 * (64 : ℝ) ^ j}
        {y | cubicalRadius (y - z) < 4 * (64 : ℝ) ^ j} c₁ (b₀ * s21Unit p ((64 : ℝ) ^ j) z g)
        (ε₀ * s21Unit p ((64 : ℝ) ^ j) z g)} ≤ ENNReal.ofReal pc :=
  t21r5_labelChrono_prob p Ecan Dcomp hE hD hQ hEC hshell prof hρ₁ hρ₁₂ hρ₂ hnn hcont hsupp

end PositiveQMetric

#print axioms PositiveQMetric.t21lc_labelContract_of_events
#print axioms PositiveQMetric.t21r5_labelChrono_prob
#print axioms PositiveQMetric.t21r5_labelChrono_prob_design
