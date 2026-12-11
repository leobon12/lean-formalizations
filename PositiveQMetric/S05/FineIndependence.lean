import PositiveQMetric.S03.Inputs
import HigherDimLQGMetric.DGZ.FunctionalsMeas
import HigherDimLFPP.Perc.Defs

/-!
# Full finite-family independence of local shell events

SV-05.4, equation (4.1) as used in the proof of Lemma 5.2,
paper text lines 1237–1242 (PDF p. 23). This adapter works for the actual
convolution fine field using its white-noise locality input, rather than
asserting that a convolution is itself a sharp band realization.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric
open HigherDimLFPP.DGZ (latPt cbox)
open scoped ENNReal

namespace PositiveQMetric

/-- Events measurable for disjoint enlarged noise boxes satisfy the entire
separated-family product bound. -/
theorem s05_productBound_of_noise_local {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    {s B : ℝ} (hs : 0 < s) (bad : Zd d → Set Ω)
    (hloc : ∀ z, MeasurableSet[wnsSigma P W (cbox (latPt s z) (B * s)) s] (bad z)) :
    ProductBound P bad (⌈2 * B⌉₊ : ℕ) := by
  intro S hS
  let A : S → Set (Space d) := fun z => cbox (latPt s z) (B * s)
  have hdisj : Pairwise fun z w : S => Disjoint (A z) (A w) := by
    intro z w hzw
    have hnot := hS z z.2 w w.2 (fun h => hzw (Subtype.ext h))
    obtain ⟨i, hi⟩ : ∃ i, (⌈2 * B⌉₊ : ℤ) < |z.1 i - w.1 i| := by
      simpa only [WithinInf, not_forall, not_le] using hnot
    have hsep : 2 * B < |(z.1 i : ℝ) - w.1 i| := by
      have hceil := Nat.le_ceil (2 * B)
      have hi' : (⌈2 * B⌉₊ : ℝ) < |(z.1 i : ℝ) - w.1 i| := by exact_mod_cast hi
      exact hceil.trans_lt hi'
    apply Set.disjoint_left.mpr
    intro x hx hy
    have h₁ := hx i
    have h₂ := hy i
    have htri := abs_sub_le (latPt s z i) (x i) (latPt s w i)
    have he : |latPt s z i - latPt s w i| = s * |(z.1 i : ℝ) - w.1 i| := by
      simp only [HigherDimLFPP.DGZ.latPt_apply, ← mul_sub, abs_mul, abs_of_pos hs]
    rw [he] at htri
    have h₁' : |latPt s z i - x i| ≤ B * s := by simpa only [abs_sub_comm] using h₁
    nlinarith
  have hind := iIndep_wnsSigma hW hdisj s
  have heq := hind.meas_iInter (s := fun z : S => bad z) (fun z => hloc z)
  have hsets : (⋂ z ∈ S, bad z) = ⋂ z : S, bad z := by
    ext ω
    simp only [mem_iInter, Subtype.forall]
  rw [hsets, heq, Finset.prod_coe_sort S (fun z => P (bad z))]

/-- The crossing functional is local for any continuous fine field whose
evaluations are measurable for the indicated noise box. -/
theorem fine_crossing_event_local {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ)
    (F : Ω → C(Space d, ℝ)) (xi : ℝ) (z : Space d)
    {r R s B q : ℝ} (hR : 0 ≤ R) (hrR : r < R)
    (hF : ∀ x ∈ cbox z R,
      Measurable[wnsSigma P W (cbox z B) s] (fun ω => F ω x)) :
    MeasurableSet[wnsSigma P W (cbox z B) s]
      {ω | HigherDimLQGMetric.DGZ.acrossDist xi (F ω) z R r < q} := by
  have hm := HigherDimLQGMetric.DGZ.measurable_acrossDist_comap
    (fun ω => (F ω).continuous) xi z hR hrR
  have heval : Measurable[wnsSigma P W (cbox z B) s]
      (fun ω => fun x : cbox z R => F ω x) :=
    @Measurable.of_eval Ω (cbox z R) (fun _ => ℝ)
      (wnsSigma P W (cbox z B) s) (fun _ => inferInstance) _
      (fun x => hF x x.2)
  have hcomp := hm.mono heval.comap_le le_rfl
  exact measurableSet_lt hcomp measurable_const

end PositiveQMetric

#print axioms PositiveQMetric.s05_productBound_of_noise_local
#print axioms PositiveQMetric.fine_crossing_event_local
