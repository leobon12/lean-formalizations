import PositiveQMetric.S08.B_Assembly
import PositiveQMetric.Metric.Internal

/-!
# SV-08.13 with per-outcome branch inputs (backward prover PR-SV-08-B)

Proposition 8.2, (8.2), paper text lines 1674–1735. The forward prover states the branches per
outcome, with an existential core: on a record outcome at depth `m` "one finite connected polygonal
core inside `V` ... and every crossing arm is within internal distance `C_rel R_N 2^{-cm} len_D(P)`
of the core" (`s08_good_branch`, SV-08.5–SV-08.7), and on every outcome the fallback lattice with mass
`≤ B_N F_{N,L}` and attachments `≤ C 2^{-bL} len_D(P)` (`s08_fallback_branch`, SV-08.9). This file
assembles (8.2) from inputs of exactly that shape:

* `S08GoodBranchInput` — SV-08.5–SV-08.7 on the record outcome (cost form, existential core);
* `S08FallbackBranchInput` — SV-08.9 on every outcome (cost form, existential core);
* `s08_commonCore_assembly_branch` — the core of each branch is *chosen* (`Classical.choose`) once
  per `(N, m, ω)` / `(N, L, ω)`, before any arm, and the three-branch core `s08CommonCore` satisfies
  (8.2): measurable budget, `E Y^q ≤ e^{C_q L}`, and on every outcome core in `V`, connected, with the
  crossing, mass `≤ B_N Y`, every arm attached at cost `≤ C R_N 2^{-cL} len(P)`, every finite family
  attached to that same core at total cost `≤ C R_N 2^{-cL} ∑ len(P_j) + B_N Y`.

The attachment cost `att N ω P S` is abstract and antitone in the target; for the forward prover's
statements it is `(D N ω).internalSetDist V {points of P} {y | ↑y ∈ S}` (`s08InternalAtt`, antitone by
`ExtMetric.internalSetDist_anti_sets`).
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

variable {d : ℕ} {Ω : Type*}

/-- **Input from SV-08.5–SV-08.7** (record outcome, cost form), paper lines 1691–1716: there are
`C, c > 0` such that on an outcome whose records hold from `m` through `N` (`L₀ ≤ m ≤ N`) one finite
connected polygonal core in `V`, with the requested crossing and mass at most `B_N Z_{N,m}`, attaches
every crossing arm at cost at most `C R_N 2^{-cm} len_{D_N}(P)`. -/
def S08GoodBranchInput (V : Set (Space d)) (Cross : PolygonalTrace (Space d) → Prop)
    (Arm : ℕ → Ω → (ℝ → Space d) → Prop)
    (att : ℕ → Ω → (ℝ → Space d) → Set (Space d) → ℝ≥0∞)
    (len : ℕ → Ω → (ℝ → Space d) → ℝ≥0∞) (w : ℕ → Ω → Space d → ℝ≥0∞) (B R : ℕ → ℝ)
    (E : ℕ → ℕ → Set Ω) (L₀ : ℕ) (Z : ℕ → ℕ → Ω → ℝ≥0∞) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
  ∀ N m : ℕ, L₀ ≤ m → m ≤ N → ∀ ω ∈ simultaneousArmRecords N (E N) m,
    ∃ G : PolygonalTrace (Space d), G.trace ⊆ V ∧ IsConnected G.trace ∧ Cross G ∧
      G.mass (w N ω) ≤ ENNReal.ofReal (B N) * Z N m ω ∧
      ∀ P, Arm N ω P →
        att N ω P G.trace ≤ ENNReal.ofReal (C * R N * (2 : ℝ) ^ (-(c * (m : ℝ)))) * len N ω P

/-- **Input from SV-08.9** (every outcome, cost form), paper lines 1720–1735: there are `C, b > 0`
such that for all `N`, `L ≥ 1` and every outcome one finite connected polygonal lattice core in `V`,
with the requested crossing and mass at most `B_N F_{N,L}`, attaches every crossing arm at cost at
most `C 2^{-bL} len_{D_N}(P)`. -/
def S08FallbackBranchInput (V : Set (Space d)) (Cross : PolygonalTrace (Space d) → Prop)
    (Arm : ℕ → Ω → (ℝ → Space d) → Prop)
    (att : ℕ → Ω → (ℝ → Space d) → Set (Space d) → ℝ≥0∞)
    (len : ℕ → Ω → (ℝ → Space d) → ℝ≥0∞) (w : ℕ → Ω → Space d → ℝ≥0∞) (B : ℕ → ℝ)
    (F : ℕ → ℕ → Ω → ℝ≥0∞) : Prop :=
  ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ N L : ℕ, 1 ≤ L → ∀ ω,
    ∃ G : PolygonalTrace (Space d), G.trace ⊆ V ∧ IsConnected G.trace ∧ Cross G ∧
      G.mass (w N ω) ≤ ENNReal.ofReal (B N) * F N L ω ∧
      ∀ P, Arm N ω P →
        att N ω P G.trace ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(b * (L : ℝ)))) * len N ω P

/-- The internal-distance attachment cost in `V`: from the points `P s`, `s ∈ [0,1]`, of the arm to
the target set. -/
def s08InternalAtt (V : Set (Space d)) (D : ℕ → Ω → ExtMetric (Space d)) (N : ℕ) (ω : Ω)
    (P : ℝ → Space d) (S : Set (Space d)) : ℝ≥0∞ :=
  (D N ω).internalSetDist V {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = P s} {y | (y : Space d) ∈ S}

theorem s08InternalAtt_anti (V : Set (Space d)) (D : ℕ → Ω → ExtMetric (Space d)) (N : ℕ) (ω : Ω)
    (P : ℝ → Space d) {S S' : Set (Space d)} (h : S ⊆ S') :
    s08InternalAtt V D N ω P S' ≤ s08InternalAtt V D N ω P S :=
  (D N ω).internalSetDist_anti_sets V le_rfl (fun _ hy => h hy)

/-- The chosen good core (the empty presentation off the record outcomes). -/
def s08ChosenGood (V : Set (Space d)) (Cross : PolygonalTrace (Space d) → Prop)
    (Arm : ℕ → Ω → (ℝ → Space d) → Prop)
    (att : ℕ → Ω → (ℝ → Space d) → Set (Space d) → ℝ≥0∞)
    (len : ℕ → Ω → (ℝ → Space d) → ℝ≥0∞) (w : ℕ → Ω → Space d → ℝ≥0∞) (B R : ℕ → ℝ)
    (Z : ℕ → ℕ → Ω → ℝ≥0∞) (C c : ℝ) (N m : ℕ) (ω : Ω) : PolygonalTrace (Space d) := by
  classical
  exact if h : ∃ G : PolygonalTrace (Space d), G.trace ⊆ V ∧ IsConnected G.trace ∧ Cross G ∧
      G.mass (w N ω) ≤ ENNReal.ofReal (B N) * Z N m ω ∧
      ∀ P, Arm N ω P →
        att N ω P G.trace ≤ ENNReal.ofReal (C * R N * (2 : ℝ) ^ (-(c * (m : ℝ)))) * len N ω P
    then h.choose else PolygonalTrace.s08Empty

/-- The chosen fallback core. -/
def s08ChosenFallback (V : Set (Space d)) (Cross : PolygonalTrace (Space d) → Prop)
    (Arm : ℕ → Ω → (ℝ → Space d) → Prop)
    (att : ℕ → Ω → (ℝ → Space d) → Set (Space d) → ℝ≥0∞)
    (len : ℕ → Ω → (ℝ → Space d) → ℝ≥0∞) (w : ℕ → Ω → Space d → ℝ≥0∞) (B : ℕ → ℝ)
    (F : ℕ → ℕ → Ω → ℝ≥0∞) (C b : ℝ) (N L : ℕ) (ω : Ω) : PolygonalTrace (Space d) := by
  classical
  exact if h : ∃ G : PolygonalTrace (Space d), G.trace ⊆ V ∧ IsConnected G.trace ∧ Cross G ∧
      G.mass (w N ω) ≤ ENNReal.ofReal (B N) * F N L ω ∧
      ∀ P, Arm N ω P →
        att N ω P G.trace ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(b * (L : ℝ)))) * len N ω P
    then h.choose else PolygonalTrace.s08Empty

/-- **SV-08.13, Proposition 8.2 / (8.2), from per-outcome branch inputs.** -/
theorem s08_commonCore_assembly_branch [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (V : Set (Space d)) (Cross : PolygonalTrace (Space d) → Prop)
    (Arm : ℕ → Ω → (ℝ → Space d) → Prop)
    (att : ℕ → Ω → (ℝ → Space d) → Set (Space d) → ℝ≥0∞)
    (hanti : ∀ N ω P S S', S ⊆ S' → att N ω P S' ≤ att N ω P S)
    (len : ℕ → Ω → (ℝ → Space d) → ℝ≥0∞)
    (w : ℕ → Ω → Space d → ℝ≥0∞) (B R : ℕ → ℝ) (hR : ∀ N, 1 ≤ R N)
    (L₀ : ℕ) (E : ℕ → ℕ → Set Ω) (hdepth : S08DepthTailInput μ E L₀)
    (Z : ℕ → ℕ → Ω → ℝ≥0∞) (hZ : S08EnvelopeMomentInput μ Z)
    (hgood : S08GoodBranchInput V Cross Arm att len w B R E L₀ Z)
    (F : ℕ → ℕ → Ω → ℝ≥0∞) (hfb : S08FallbackBranchInput V Cross Arm att len w B F)
    (hF : S08FallbackMomentInput μ F) :
    ∃ (good : ℕ → ℕ → Ω → PolygonalTrace (Space d)) (fb : ℕ → ℕ → Ω → PolygonalTrace (Space d)),
    ∃ L₁ : ℕ, 1 ≤ L₁ ∧ L₀ ≤ L₁ ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      (∀ N L, L₁ ≤ L →
        Measurable (commonCoreBudget N L (armFirstGoodDepth N L (E N)) (Z N) (F N L))) ∧
      (∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ N L : ℕ, L₁ ≤ L →
        (∫⁻ ω, commonCoreBudget N L (armFirstGoodDepth N L (E N)) (Z N) (F N L) ω ^ q ∂μ) ≤
          ENNReal.ofReal (Real.exp (Cq * L))) ∧
      ∀ N L : ℕ, L₁ ≤ L → ∀ ω,
        let K := s08CommonCore N L (armFirstGoodDepth N L (E N)) (good N) (fb N L) ω
        let Y := commonCoreBudget N L (armFirstGoodDepth N L (E N)) (Z N) (F N L) ω
        K.trace ⊆ V ∧ IsConnected K.trace ∧ Cross K ∧
        K.mass (w N ω) ≤ ENNReal.ofReal (B N) * Y ∧
        (∀ P, Arm N ω P →
          att N ω P K.trace ≤ ENNReal.ofReal (C * R N * (2 : ℝ) ^ (-(c * (L : ℝ)))) * len N ω P) ∧
        ∀ (k : ℕ) (P : Fin k → ℝ → Space d), (∀ j, Arm N ω (P j)) →
          ∑ j, att N ω (P j) K.trace + K.mass (w N ω) ≤
            ENNReal.ofReal (C * R N * (2 : ℝ) ^ (-(c * (L : ℝ)))) * ∑ j, len N ω (P j) +
              ENNReal.ofReal (B N) * Y := by
  classical
  obtain ⟨Cg, cg, hCg, hcg, hg⟩ := hgood
  obtain ⟨Cf, bf, hCf, hbf, hf⟩ := hfb
  set good := s08ChosenGood V Cross Arm att len w B R Z Cg cg with hgood_def
  set fb := s08ChosenFallback V Cross Arm att len w B F Cf bf with hfb_def
  have hgoodSpec : ∀ N m, L₀ ≤ m → m ≤ N → ∀ ω ∈ simultaneousArmRecords N (E N) m,
      (good N m ω).trace ⊆ V ∧ IsConnected (good N m ω).trace ∧ Cross (good N m ω) ∧
      (good N m ω).mass (w N ω) ≤ ENNReal.ofReal (B N) * Z N m ω ∧
      ∀ P, Arm N ω P → att N ω P (good N m ω).trace ≤
        ENNReal.ofReal (Cg * R N * (2 : ℝ) ^ (-(cg * (m : ℝ)))) * len N ω P := by
    intro N m hm hmN ω hω
    have hex := hg N m hm hmN ω hω
    simp only [good, s08ChosenGood, dif_pos hex]
    exact hex.choose_spec
  have hfbSpec : ∀ N L, 1 ≤ L → ∀ ω,
      (fb N L ω).trace ⊆ V ∧ IsConnected (fb N L ω).trace ∧ Cross (fb N L ω) ∧
      (fb N L ω).mass (w N ω) ≤ ENNReal.ofReal (B N) * F N L ω ∧
      ∀ P, Arm N ω P → att N ω P (fb N L ω).trace ≤
        ENNReal.ofReal (Cf * (2 : ℝ) ^ (-(bf * (L : ℝ)))) * len N ω P := by
    intro N L hL ω
    have hex := hf N L hL ω
    simp only [fb, s08ChosenFallback, dif_pos hex]
    exact hex.choose_spec
  have hcore : S08GoodCoreInput V Cross w B E L₀ Z (fun N m ω => (good N m ω).trace) good :=
    fun N m hm hmN ω hω => by
      obtain ⟨h1, h2, h3, h4, -⟩ := hgoodSpec N m hm hmN ω hω
      exact ⟨h1, h2, le_rfl, h3, h4⟩
  have hatt : S08RecordAttachCostInput Arm att len R E L₀ (fun N m ω => (good N m ω).trace) :=
    ⟨Cg, cg, hCg, hcg, fun N m hm hmN ω hω P hP => (hgoodSpec N m hm hmN ω hω).2.2.2.2 P hP⟩
  have hgraph : S08FallbackGraphInput V Cross w B fb F := fun N L hL ω => by
    obtain ⟨h1, h2, h3, h4, -⟩ := hfbSpec N L hL ω
    exact ⟨h1, h2, h3, h4⟩
  have hfatt : S08FallbackAttachCostInput Arm att len fb :=
    ⟨Cf, bf, hCf, hbf, fun N L hL ω P hP => (hfbSpec N L hL ω).2.2.2.2 P hP⟩
  exact ⟨good, fb, s08_commonCore_assembly_cost μ V Cross Arm att hanti len w B R hR L₀ E hdepth Z
    hZ (fun N m ω => (good N m ω).trace) good hcore hatt fb F hgraph hfatt hF⟩

end PositiveQMetric

#print axioms PositiveQMetric.s08InternalAtt_anti
#print axioms PositiveQMetric.s08_commonCore_assembly_branch
