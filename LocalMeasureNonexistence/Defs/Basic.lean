import LocalMeasureNonexistence.Frozen.Domain
import LocalMeasureNonexistence.Frozen.Admissible
import HigherDimLQGMetric.Field.Affine
import GMCTilings.Normalizer.Field
import ConformalDimension.Rooting.RootCutoff
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Normed.Module.Connected

/-!
# DEF-A: the shared definitions of the local-measure nonexistence proof (packet P-LM-DEFS)

LM: `source/higher-dimensional-local-measure-nonexistence.pdf`, Theorem 1.2 (`.txt` l. 51–72: the assignments, locality (2),
covariance (3), the alternatives (a)/(b) and the corollary), §4 (l. 306–307: `D* = ℝ^d∖{0}`, the annuli `A_n`), §5
(l. 435–446: the Boolean pieces of rational balls and the locality event `E` of (20)). Graph nodes `LM:s4-domains` (closed
here: `dstar`, `puncBall`, `annulusSet`, `puncSet` and the two connectedness lemmas); the binders `LM:A-*` are stated as
literal copies of the binders `hloc`, `hcov` of the frozen `LocalMeasureNonexistence.theorem12` (`IsLocal`, `IsCovariant`).

Copied verbatim from section DEF-A of the normative probe `planning/drafts/PLAN-LM/Probe.lean` (l. 41–127; namespace
`LocalMeasureNonexistence` instead of the probe's `LocalMeasureNonexistence.Plan`), with the two placeholder proofs of the
connectedness lemmas replaced by proofs. Definitions only (plan `planning/PACKETS-LM.md` §2).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace LocalMeasureNonexistence

variable {d : ℕ}

/-- The assignments of Theorem 1.2 (`m U : 𝒟'(U) → {Borel measures on U}`). -/
abbrev Assignment (d : ℕ) : Type := (U : Domain d) → DistOn U.1 → Measure U.1

/-- LM (2), locality: literal copy of the binder `hloc` of `theorem12`. -/
def IsLocal (hd : 2 ≤ d) (m : Assignment d) : Prop :=
  ∀ (U : Domain d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : Ω → DistOn U.1), IsAdmissible hd U.1 P h →
      ∀ (V : Domain d) (hVU : V.1 ≤ U.1), ∀ᵐ ω ∂P, ∀ A : Set V.1, MeasurableSet A →
        m U (h ω) ((fun x : V.1 => (⟨x.1, hVU x.2⟩ : U.1)) '' A) =
          m V (restrictOn hVU (h ω)) A

/-- LM (3), translation and dilation covariance: literal copy of the binder `hcov` of `theorem12`. -/
def IsCovariant (hd : 2 ≤ d) (Q : ℝ) (m : Assignment d) : Prop :=
  ∀ (U : Domain d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : Ω → DistOn U.1), IsAdmissible hd U.1 P h →
      ∀ (Ũ : Domain d) (a : Rd d) (r : ℝ) (hr : 0 < r) (hf : ∀ x ∈ Ũ.1, r • x + a ∈ U.1),
      ∀ᵐ ω ∂P, ∀ A : Set Ũ.1, MeasurableSet A →
        m Ũ (restrictOn (V := Ũ.1) (U := preOpens r a U.1) hf (distAffine hr.ne' a (h ω)) +
            Distribution.ofFun Ũ.1 (fun _ => Q * Real.log r) volume ⊤) A =
          m U (h ω) ((fun x : Ũ.1 => (⟨r • x.1 + a, hf x.1 x.2⟩ : U.1)) '' A)

/-- Alternative (a) of Theorem 1.2 (literal copy of the first disjunct of `theorem12`). -/
def AltZero (hd : 2 ≤ d) (m : Assignment d) : Prop :=
  ∀ (U : Domain d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistOn U.1), IsAdmissible hd U.1 P h → ∀ᵐ ω ∂P, m U (h ω) = 0

/-- Alternative (b) of Theorem 1.2 (literal copy of the second disjunct of `theorem12`). -/
def AltInf (hd : 2 ≤ d) (m : Assignment d) : Prop :=
  ∀ (U : Domain d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistOn U.1), IsAdmissible hd U.1 P h →
      ∀ᵐ ω ∂P, ∀ O : Set U.1, IsOpen O → O.Nonempty → m U (h ω) O = ∞

/-- The premise of the corollary of Theorem 1.2 (literal copy from `theorem12`). -/
def AllLocFin (hd : 2 ≤ d) (m : Assignment d) : Prop :=
  ∀ (U : Domain d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistOn U.1), IsAdmissible hd U.1 P h → ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (m U (h ω))

/-- `ℝ^d∖{0}` is connected for `d ≥ 2` (Mathlib `isConnected_compl_singleton_of_one_lt_rank`). -/
theorem isConnected_compl_zero (hd : 2 ≤ d) : IsConnected ({0}ᶜ : Set (Rd d)) := by
  have hrank : 1 < Module.rank ℝ (Rd d) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast hd
  exact isConnected_compl_singleton_of_one_lt_rank hrank 0

/-- Punctured balls are connected for `d ≥ 2` (image of `sphere × Ioo 0 r`; Mathlib `isConnected_sphere`). -/
theorem isConnected_puncBall (hd : 2 ≤ d) (z : Rd d) {r : ℝ} (hr : 0 < r) :
    IsConnected (Metric.ball z r \ {z}) := by
  have hrank : 1 < Module.rank ℝ (Rd d) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast hd
  have heq : Metric.ball z r \ {z} =
      (fun p : Rd d × ℝ => z + p.2 • p.1) '' (Metric.sphere (0 : Rd d) 1 ×ˢ Ioo 0 r) := by
    ext x
    simp only [Set.mem_sdiff, Metric.mem_ball, mem_singleton_iff, mem_image, mem_prod,
      mem_sphere_zero_iff_norm, mem_Ioo, Prod.exists]
    constructor
    · rintro ⟨hx, hxz⟩
      have hpos : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hxz)
      refine ⟨‖x - z‖⁻¹ • (x - z), ‖x - z‖, ⟨?_, hpos, ?_⟩, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
      · rwa [← dist_eq_norm]
      · rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]; abel
    · rintro ⟨u, t, ⟨hu, ht0, htr⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_of_nonneg ht0.le]
        exact htr
      · intro h
        have h' : t • u = 0 := by simpa using h
        rcases smul_eq_zero.1 h' with h1 | h1
        · exact ht0.ne' h1
        · rw [h1, norm_zero] at hu; exact zero_ne_one hu
  rw [heq]
  exact ((isConnected_sphere hrank 0 zero_le_one).prod (isConnected_Ioo hr)).image _
    (by fun_prop : Continuous fun p : Rd d × ℝ => z + p.2 • p.1).continuousOn

/-- The whole space as a domain (`theorem12`'s `U = ℝ^d`). -/
def univD (d : ℕ) : Domain d := ⟨⊤, by simpa using isConnected_univ⟩

/-- `D* = ℝ^d∖{0}` (LM §4, l. 306–307). -/
def dstar (hd : 2 ≤ d) : Domain d := ⟨⟨{0}ᶜ, isOpen_compl_singleton⟩, isConnected_compl_zero hd⟩

/-- The punctured ball `B(z,r)∖{z}` (LM l. 335, 372, 381). -/
def puncBall (hd : 2 ≤ d) (z : Rd d) (r : ℝ) (hr : 0 < r) : Domain d :=
  ⟨⟨Metric.ball z r \ {z}, Metric.isOpen_ball.sdiff isClosed_singleton⟩, isConnected_puncBall hd z hr⟩

/-- The rational balls `B(q_i, 1/(j+1))` as domains (CDIM `ConformalDimension.Rooting.ratBall`). -/
def ratBallD (d : ℕ) (i j : ℕ) : Domain d :=
  ⟨ConformalDimension.Rooting.ratBall d i j,
    (convex_ball _ _).isConnected (Metric.nonempty_ball.2 (by positivity))⟩

/-- The annulus `A_n = e^{-n} A = {e^{-n-1} < |x| < e^{-n}}` as a subset of `D*` (LM l. 306; `A = A_0`). -/
def annulusSet (hd : 2 ≤ d) (n : ℕ) : Set (dstar hd).1 :=
  {x | Real.exp (-(n : ℝ) - 1) < ‖(x : Rd d)‖ ∧ ‖(x : Rd d)‖ < Real.exp (-(n : ℝ))}

/-- `B(0,r)∖{0}` as a subset of `D*` (LM (15)). -/
def puncSet (hd : 2 ≤ d) (r : ℝ) : Set (dstar hd).1 := {x | ‖(x : Rd d)‖ < r}

/-- The reference probability space `(𝒟'(ℝ^d) × ℝ, normLGFLaw ⊗ N(0,1))` of `hatHLaw`. -/
def hatP (d : ℕ) : Measure (DistRd d × ℝ) := (normLGFLaw d).prod (gaussianReal 0 1)

/-- The reference field `ĥ = h̄ + C` on `hatP` (so `(hatP d).map hatField = hatHLaw d hd` by `rfl`). -/
def hatField (p : DistRd d × ℝ) : DistRd d := addConst p.1 p.2

/-- The rooted reference field `ĥ + Q K̄(z,·)` (Route R′; GST `insF`). -/
def rootField (Q : ℝ) (z : Rd d) (p : DistRd d × ℝ) : DistRd d := hatField p + GMCTilings.Normalizer.insF Q z

/-- The Boolean pieces `B_i ∖ ⋃_{k∈s} B_k` of rational balls (LM (20)). -/
def pieceSet (d : ℕ) (i j : ℕ) (s : Finset (ℕ × ℕ)) : Set (Rd d) :=
  (ConformalDimension.Rooting.ratBall d i j : Set (Rd d)) \
    ⋃ k ∈ s, (ConformalDimension.Rooting.ratBall d k.1 k.2 : Set (Rd d))

/-- The locality event `E ⊆ 𝒟'(ℝ^d)` of LM (20). -/
def locEvent (m : Assignment d) : Set (DistRd d) :=
  {g | ∀ (i j : ℕ) (s : Finset (ℕ × ℕ)),
    m (univD d) (restrictTo (univD d).1 g) (Subtype.val ⁻¹' pieceSet d i j s) =
      m (ratBallD d i j) (restrictTo (ratBallD d i j).1 g) (Subtype.val ⁻¹' pieceSet d i j s)}

end LocalMeasureNonexistence
