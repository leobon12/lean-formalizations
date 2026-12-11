import PositiveQMetric.S05.CrossingTail
import PositiveQMetric.S05.ShellCharging
import PositiveQMetric.S05.DepthEvents
import PositiveQMetric.S05.ArmMesh

/-!
# Simultaneous shell charges and polynomial-tube oscillations

SV-05.7, (5.6) and the simultaneous assertion of Lemma 5.2, paper text lines
1250–1266 (PDF pp. 23–24). This file contains the deterministic core and the
one-crossing law transfer:

* `shellChargeBound_of_mesh`: if at depth `k` every mesh-centered fine shell
  (radii `(a₁+κ)2^-k < (a₂-κ)2^-k`) has fine crossing `≥ 2^-k c₀`, and the coarse
  field on `cbox x (a₂ 2^-k)` is at least `mlow x`, then every subpath completing
  the depth-`k` shell about any center `x` within `κ 2^-k` of the mesh costs at
  least `2^-k c₀ exp(ξ mlow x)` (`ShellChargeBound`);
* `fine_crossing_tail_at`: the fine crossing of a shell at any center `y` has
  the law of `2^-k` times the reference crossing at cutoff `n-k`, so SV-05.5
  bounds its lower tail (this includes the terminal depth `k = n`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal

namespace PositiveQMetric

/-- The `D`-length of a path joining the closed inner cube to the outside of
the open outer cube (either direction) is at least the crossing distance. -/
theorem acrossDist_le_weightedLength {d : ℕ} (hbridge : FiniteCutoffDistanceInput d)
    (xi : ℝ) (φ : C(Space d, ℝ)) {P : ℝ → Space d} {u v : ℝ} (huv : u ≤ v)
    (hP : ContinuousOn P (Icc u v)) {w : Space d} {ρi ρo : ℝ} (hρ : ρi < ρo)
    (hcross : (P u ∈ cbox w ρi ∧ P v ∉ obox w ρo) ∨ (P v ∈ cbox w ρi ∧ P u ∉ obox w ρo)) :
    ENNReal.ofReal (acrossDist xi φ w ρo ρi) ≤
      HigherDimLQGMetric.weightedLength (fun x => Real.exp (xi * φ x)) P u v := by
  have h1 := HigherDimLQGMetric.weylDistOn_le_of_curve
    (w := fun x => Real.exp (xi * φ x)) huv hP (fun _ _ => mem_univ _)
  rw [← hbridge xi φ univ isOpen_univ convex_univ.isPreconnected (P u) (mem_univ _) (P v)
    (mem_univ _), weightedDistanceIn_eq_ofReal xi φ.continuous (pcwJoined_univ _ _)] at h1
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) h1
  rcases hcross with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · exact acrossDist_le_lfppMetric_of_mem φ.continuous hρ hu hv
  · rw [HigherDimLFPP.lfppDistOn_comm xi φ univ (P u) (P v)]
    exact acrossDist_le_lfppMetric_of_mem φ.continuous hρ hv hu

/-- **SV-05.7, deterministic core.** Mesh-centered fine shells give the shell
charge at every center of `Kc` near the mesh. -/
theorem shellChargeBound_of_mesh {d : ℕ} (hbridge : FiniteCutoffDistanceInput d)
    {xi : ℝ} (hxi : 0 ≤ xi) (X G F : C(Space d, ℝ)) (hsplit : X = G + F)
    (Kc : Set (Space d)) (V : Set (Space d)) {k : ℕ} {a₁ a₂ κ c₀ : ℝ}
    (hgap : a₁ + κ < a₂ - κ)
    (hmesh : ∀ x ∈ Kc, ∃ w ∈ V, ∀ i, |x i - w i| ≤ κ * rscale k)
    (hfine : ∀ w ∈ V, rscale k * c₀ ≤
      acrossDist xi F w ((a₂ - κ) * rscale k) ((a₁ + κ) * rscale k))
    (mlow : Space d → ℝ) (hcoarse : ∀ x ∈ Kc, ∀ y ∈ cbox x (a₂ * rscale k), mlow x ≤ G y) :
    ShellChargeBound (weightedDistanceIn xi X univ) Kc a₁ a₂ k
      (fun x => rscale k * c₀ * Real.exp (xi * mlow x)) := by
  intro x hx P u v huv hP hmaps hcross
  obtain ⟨w, hwV, hw⟩ := hmesh x hx
  set s := rscale k
  have hs : 0 < s := rscale_pos k
  -- the crossing of the mesh-centered shell
  have hin : ∀ y ∈ cbox x (a₁ * s), y ∈ cbox w ((a₁ + κ) * s) := by
    intro y hy i
    have h1 := hy i
    have h2 := hw i
    have := abs_sub_le (y i) (x i) (w i)
    nlinarith
  have hout : ∀ y, y ∉ obox x (a₂ * s) → y ∉ obox w ((a₂ - κ) * s) := by
    intro y hy hyw
    apply hy
    intro i
    have h1 := hyw i
    have h2 := hw i
    have := abs_sub_le (y i) (w i) (x i)
    rw [abs_sub_comm (w i) (x i)] at this
    nlinarith
  have hcross' : (P u ∈ cbox w ((a₁ + κ) * s) ∧ P v ∉ obox w ((a₂ - κ) * s)) ∨
      (P v ∈ cbox w ((a₁ + κ) * s) ∧ P u ∉ obox w ((a₂ - κ) * s)) := by
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hin _ h1, hout _ h2⟩
    · exact Or.inr ⟨hin _ h1, hout _ h2⟩
  have hρ : (a₁ + κ) * s < (a₂ - κ) * s := mul_lt_mul_of_pos_right hgap hs
  have hF := acrossDist_le_weightedLength hbridge xi F huv hP hρ hcross'
  have hFc := (ENNReal.ofReal_le_ofReal (hfine w hwV)).trans hF
  -- restore the coarse factor
  have hrestore := coarse_factor_weightedLength xi hxi G F le_rfl huv le_rfl
    (fun t ht => hcoarse x hx _ (hmaps ht))
  have hscaled := mul_le_mul_right hFc (ENNReal.ofReal (Real.exp (xi * mlow x)))
  rw [finiteCutoff_curveLength_eq hbridge xi X hP]
  have hX : (fun y => Real.exp (xi * X y)) = (fun y => Real.exp (xi * (G y + F y))) := by
    funext y; rw [hsplit]; rfl
  rw [hX]
  calc ENNReal.ofReal (s * c₀ * Real.exp (xi * mlow x))
      = ENNReal.ofReal (Real.exp (xi * mlow x)) * ENNReal.ofReal (s * c₀) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
    _ ≤ _ := hscaled.trans hrestore

/-- **SV-05.7, one fine crossing.** By `FineSplitInput`, the fine crossing of
the shell with radii `ρo 2^-k > ρi 2^-k` about any center `y` has the law of
`2^-k` times the reference crossing `acrossDist X_(n-k) 0 ρo ρi`; hence its
lower tail at level `2^-k e^{-t} C_(n-k)` is that of SV-05.5. -/
theorem fine_crossing_law_at {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → C(Space d, ℝ)) (F : Ω → C(Space d, ℝ)) (xi : ℝ) {k m : ℕ}
    (y : Space d) (ρo ρi : ℝ) (q : ℝ)
    (hlaw : IdentDistrib (fun ω => fieldPullback (rscale k) y (F ω)) (X m) P P) :
    P {ω | acrossDist xi (F ω) y (ρo * rscale k) (ρi * rscale k) < rscale k * q} =
      P {ω | acrossDist xi (X m ω) 0 ρo ρi < q} := by
  have hs := rscale_pos k
  have hm : Measurable (fun φ : C(Space d, ℝ) => acrossDist xi φ 0 ρo ρi) :=
    measurable_acrossDist (fun φ => φ.continuous)
      (fun z => ContinuousMap.measurable_eval z) xi 0 _ _
  have hid := hlaw.comp hm
  have heq := hid.measure_mem_eq (measurableSet_Iio (a := q))
  have hsets : {ω | acrossDist xi (F ω) y (ρo * rscale k) (ρi * rscale k) < rscale k * q} =
      {ω | acrossDist xi (fieldPullback (rscale k) y (F ω)) 0 ρo ρi < q} := by
    ext ω
    have hsc := acrossDist_smul_add y xi (F ω) hs (0 : Space d) ρo ρi
    simp only [smul_zero, add_zero] at hsc
    simp only [mem_ofPred_eq]
    rw [show ρo * rscale k = rscale k * ρo by ring, show ρi * rscale k = rscale k * ρi by ring,
      hsc]
    exact mul_lt_mul_iff_right₀ hs
  rw [hsets]
  exact heq

end PositiveQMetric

#print axioms PositiveQMetric.acrossDist_le_weightedLength
#print axioms PositiveQMetric.shellChargeBound_of_mesh
#print axioms PositiveQMetric.fine_crossing_law_at
