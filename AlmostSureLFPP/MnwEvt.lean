import NonposCharge.Defs.S09Cert
import NonposCharge.Proofs.S02Ind

/-!
# Step J7 (many good scales, noise model), part 1: the events at one centre

`evt_count`: events `E j`, `j ∈ J`, determined by the noise in regions `F j`, where `F i`, `F j` are disjoint for `i + J₀ ≤ j`, each failing with probability `≤ p`. Then more than `s` of them fail with probability `≤ 2^{|J|} p^{s/J₀}`: more than `s/J₀` of the
failing levels are in one residue class modulo `J₀`, and the events of one class are independent.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open PositiveQMetric NonposCharge NonposCharge.Proofs
open scoped ENNReal

namespace AlmostSureLFPP.Mnw

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}

/-- the events of the levels `T`, which have disjoint regions, are independent -/
theorem measure_inter_le (hW : IsWhiteNoise P W) {F : ℕ → Set (ℝ × Space d)} {T : Finset ℕ} (hF : ∀ i ∈ T, ∀ j ∈ T, i < j → Disjoint (F i) (F j)) {E : ℕ → Set Ω} {p : ℝ} (hp : 0 ≤ p)
    (hE : ∀ j ∈ T, DeterminedBy P (noiseBlockSigma P W (F j)) (E j) ∧ P (E j)ᶜ ≤ ENNReal.ofReal p) : P (⋂ j ∈ T, (E j)ᶜ) ≤ ENNReal.ofReal (p ^ T.card) := by
  classical
  have hi : iIndep (fun j : T => noiseBlockSigma P W (F j)) P := iIndep_noiseBlockSigma hW (fun j : T => F j) fun i j hij => by
    rcases lt_or_gt_of_ne fun h => hij (Subtype.ext h) with h | h
    · exact hF i i.2 j j.2 h
    · exact (hF j j.2 i i.2 h).symm
  choose B hB hEB using fun j : T => (hE j j.2).1
  have h1 := (iIndep_iff _ _).1 hi Finset.univ (f := fun j => (B j)ᶜ) fun j _ => (hB j).compl
  have h2 : (⋂ j ∈ T, (E j)ᶜ) = ⋂ j : T, (E j)ᶜ := by ext ω; simp
  have h3 : (⋂ j : T, (E j)ᶜ) =ᵐ[P] ⋂ j : T, (B j)ᶜ := EventuallyEqSet.countable_iInter fun j => (hEB j).compl
  rw [h2, measure_congr h3]
  simp only [Finset.mem_univ, iInter_true] at h1
  rw [h1, ENNReal.ofReal_pow hp]
  calc ∏ j : T, P (B j)ᶜ ≤ ∏ _j : T, ENNReal.ofReal p := Finset.prod_le_prod fun j _ => by rw [← measure_congr (hEB j).compl]; exact (hE j j.2).2
    _ = _ := by simp

open Classical in
/-- **Few events fail.** -/
theorem evt_count (hW : IsWhiteNoise P W) {F : ℕ → Set (ℝ × Space d)} {J₀ : ℕ} (hJ₀ : 0 < J₀) (hF : ∀ i j, i + J₀ ≤ j → Disjoint (F i) (F j)) (J : Finset ℕ) {E : ℕ → Set Ω} {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hE : ∀ j ∈ J, DeterminedBy P (noiseBlockSigma P W (F j)) (E j) ∧ P (E j)ᶜ ≤ ENNReal.ofReal p) (s : ℝ) :
    P {ω | s < ((J.filter fun j => ω ∉ E j).card : ℝ)} ≤ ENNReal.ofReal (2 ^ J.card * p ^ (s / J₀)) := by
  have hJ : (0 : ℝ) < J₀ := by exact_mod_cast hJ₀
  set 𝒯 : Finset (Finset ℕ) := J.powerset.filter fun T => (∀ i ∈ T, ∀ j ∈ T, i % J₀ = j % J₀) ∧ s / J₀ ≤ T.card
  have hsub : {ω | s < ((J.filter fun j => ω ∉ E j).card : ℝ)} ⊆ ⋃ T ∈ 𝒯, ⋂ j ∈ T, (E j)ᶜ := by
    intro ω hω
    have h1 : s < ((J.filter fun j => ω ∉ E j).card : ℝ) := hω
    obtain ⟨c, -, hc⟩ : ∃ c ∈ Finset.range J₀, s / J₀ ≤ (((J.filter fun j => ω ∉ E j).filter fun j => j % J₀ = c).card : ℝ) := by
      by_contra hn
      push Not at hn
      have h2 := Finset.card_eq_sum_card_fiberwise (s := J.filter fun j => ω ∉ E j) (t := Finset.range J₀) (f := fun j => j % J₀) fun j _ => Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt j hJ₀))
      have h3 : ((J.filter fun j => ω ∉ E j).card : ℝ) ≤ s := by
        rw [h2, Nat.cast_sum]
        refine (Finset.sum_le_sum fun c hc => (hn c hc).le).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hJ.ne']
      linarith
    refine mem_iUnion₂.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)), fun i hi j hj => ?_, hc⟩, mem_iInter₂.2 fun j hj => ?_⟩
    · rw [(Finset.mem_filter.1 hi).2, (Finset.mem_filter.1 hj).2]
    · exact (Finset.mem_filter.1 (Finset.mem_filter.1 hj).1).2
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hT : ∀ T ∈ 𝒯, P (⋂ j ∈ T, (E j)ᶜ) ≤ ENNReal.ofReal (p ^ (s / J₀)) := fun T hT => by
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hT
    refine (measure_inter_le hW (fun i hi j hj hij => hF i j ?_) hp.le fun j hj => hE j (Finset.mem_powerset.1 h1 hj)).trans (ENNReal.ofReal_le_ofReal ?_)
    · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hij.le).1 (h2 i hi j hj)
      have hk0 : k ≠ 0 := by rintro rfl; omega
      have := Nat.le_mul_of_pos_right J₀ (Nat.pos_of_ne_zero hk0)
      omega
    · rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge hp hp1 h3
  refine (Finset.sum_le_sum hT).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
  gcongr
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  have : 𝒯.card ≤ 2 ^ J.card := (Finset.card_filter_le _ _).trans (Finset.card_powerset J).le
  exact_mod_cast this

end AlmostSureLFPP.Mnw
