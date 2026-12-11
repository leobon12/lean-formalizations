import LBMHigherDim.ConeGMC.Exists
import LBMHigherDim.ConeLBM.Coupling.GMC
import LBMHigherDim.ConeLBM.Coupling.Kato
import LBMHigherDim.ConeLBM.Main
import LBMHigherDim.Cone.Inputs

/-!
# The GMC of the quantum cone (`ConeGMCInput`) and Lemma 6.8 (`Lemma68Input`) (blueprint L5, Lemma L5.19, Definition
L5.20, Lemma L5.20a, Lemma 6.8; L6, Prop L6.8 (a))

* **`coneGMCInput_of`** (`2 ≤ d`, `0 < α`, `α² < 2d`, `κ > 0`, every drift `β`): CLBM1's named input `ConeGMCInput d α β κ`.
  The coupled cone of LBM-CLBM3 (`cplField β` on `cplLaw d κ = normLGFLaw d ⊗ coneRadialLaw d κ`, law `coneLaw d β κ`) carries
  the version `µ⋆ = cplGMC α β = e^{αφ} 1_{·≠0} µ_{h,α}` of its `α`-GMC on `ℝ^d ∖ {0}` (Lemma L6.6 (c), `isGMCOf_cplGMC`);
  `exists_version_of_isGMCOf` turns it into a Borel function `m` of the cone field (Lemma L5.19 (a), Definition L5.20,
  Lemma L5.20a), with `m(h⋆) = µ⋆` a.s.; the support facts of `µ⋆` (finite on the compacts of `ℝ^d ∖ {0}`; full support,
  from the full support of `µ_{h,α}`, Proposition L1.19) transfer to `m` through the measurable set `coneSupportSet d`.
* `coneGMCInput` (subcritical `γ`, `β < Q`) and `coneGMCInput_field` (exactly the field `gmc` of `ConeClockInputs`).
* **`lemma68Input`**: CONE's named input `Lemma68Input d` (Lemma 6.8, the `G₁` form, every `d`), from `ConeGMCInput`,
  LBM-CLBM3's `coneKatoInput` (Prop L6.8 (a)), version uniqueness (`ae_eq_of_isGMCOf`) and the bounded potentials of
  `𝒦_pb` measures (`PCAF.exists_greenPot_le`), through CONE's `lemma68_of_bounded_greenPot`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

universe u

variable {d : ℕ}

/-! ### The support set is measurable -/

/-- The measures finite on the compacts of `ℝ^d ∖ {0}` and positive on its nonempty open subsets. -/
def coneSupportSet (d : ℕ) : Set (Measure (Rd d)) :=
  {μ | (∀ K : Set (Rd d), IsCompact K → K ⊆ {0}ᶜ → μ K < ⊤) ∧
    ∀ O : Set (Rd d), IsOpen O → O.Nonempty → O ⊆ {0}ᶜ → 0 < μ O}

/-- The closed shell `{1/(n+1) ≤ |x| ≤ n+1}`. -/
def closedShell (d : ℕ) (n : ℕ) : Set (Rd d) := {x | 1 / ((n : ℝ) + 1) ≤ ‖x‖ ∧ ‖x‖ ≤ (n : ℝ) + 1}

theorem isCompact_closedShell (n : ℕ) : IsCompact (closedShell d n) := by
  refine (isCompact_closedBall (0 : Rd d) ((n : ℝ) + 1)).of_isClosed_subset ?_ fun x hx => ?_
  · exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  · exact mem_closedBall_zero_iff.2 hx.2

theorem closedShell_subset (n : ℕ) : closedShell d n ⊆ {0}ᶜ := by
  intro x hx h
  have := hx.1
  rw [mem_singleton_iff.1 h, norm_zero] at this
  exact (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)).not_ge this

/-- Every compact subset of `ℝ^d ∖ {0}` lies in a closed shell. -/
theorem exists_subset_closedShell {K : Set (Rd d)} (hK : IsCompact K) (hK0 : K ⊆ {0}ᶜ) :
    ∃ n : ℕ, K ⊆ closedShell d n := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, empty_subset _⟩
  obtain ⟨x₀, hx₀K, hx₀⟩ := hK.exists_isMinOn hne continuous_norm.continuousOn
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hr : 0 < ‖x₀‖ := norm_pos_iff.2 (hK0 hx₀K)
  obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt hr
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt R
  refine ⟨max n₁ n₂, fun x hx => ⟨?_, ?_⟩⟩
  · have h1 : 1 / ((max n₁ n₂ : ℕ) + 1 : ℝ) ≤ 1 / ((n₁ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (le_max_left _ _) 1)
    have h3 : ‖x₀‖ ≤ ‖x‖ := hx₀ hx
    linarith
  · have h2 : (n₂ : ℝ) ≤ (max n₁ n₂ : ℕ) := by exact_mod_cast le_max_right _ _
    linarith [hR x hx]

theorem measurableSet_coneSupportSet : MeasurableSet (coneSupportSet d) := by
  set q := TopologicalSpace.denseSeq (Rd d) with hq
  have e : coneSupportSet d = (⋂ n : ℕ, {μ : Measure (Rd d) | μ (closedShell d n) < ⊤}) ∩
      ⋂ i : ℕ, ⋂ n : ℕ, {μ : Measure (Rd d) | ball (q i) (1 / ((n : ℝ) + 1)) ⊆ {0}ᶜ →
        0 < μ (ball (q i) (1 / ((n : ℝ) + 1)))} := by
    ext μ
    simp only [coneSupportSet, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun n => h1 _ (isCompact_closedShell n) (closedShell_subset n),
        fun i n hB => h2 _ isOpen_ball ⟨q i, mem_ball_self (by positivity)⟩ hB⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun K hK hK0 => ?_, fun O hO hne hO0 => ?_⟩
      · obtain ⟨n, hn⟩ := exists_subset_closedShell hK hK0
        exact (measure_mono hn).trans_lt (h1 n)
      · obtain ⟨x, hx⟩ := hne
        obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO x hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by positivity : 0 < r / 2)
        have hn' : 0 < 1 / ((n : ℝ) + 1) := by positivity
        obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq (Rd d)).exists_dist_lt x hn'
        have hsub : ball (q i) (1 / ((n : ℝ) + 1)) ⊆ O := by
          intro y hy
          refine hrO (mem_ball.2 ?_)
          have := dist_triangle y (q i) x
          rw [mem_ball] at hy
          rw [dist_comm] at hi
          linarith
        exact (h2 i n (hsub.trans hO0)).trans_le (measure_mono hsub)
  rw [e]
  refine (MeasurableSet.iInter fun n => ?_).inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun n => ?_)
  · exact measurableSet_lt (Measure.measurable_coe ((isCompact_closedShell n).measurableSet)) measurable_const
  · by_cases hB : ball (q i) (1 / ((n : ℝ) + 1)) ⊆ {0}ᶜ
    · simp only [hB, forall_const]
      exact measurableSet_lt measurable_const (Measure.measurable_coe measurableSet_ball)
    · simp only [hB, false_implies, ofPred_true, MeasurableSet.univ]

/-! ### `ConeGMCInput` -/

/-- **`ConeGMCInput d α β κ`** (blueprint L5, Lemma L5.19, Definition L5.20, Lemma L5.20a; support: Lemma L6.6 (c),
Proposition L1.19), for every `d ≥ 2`, `0 < α` with `α² < 2d`, every drift `β` and every `κ > 0`. -/
theorem coneGMCInput_of (hd : 2 ≤ d) {α β κ : ℝ} (hα : 0 < α) (hα2 : α ^ 2 < 2 * d) (hκ : 0 < κ) :
    ConeGMCInput d α β κ := by
  have := isProbabilityMeasure_cplLaw hd hκ
  have hin : CanonIsGMCOfInput.{0} d α := canonIsGMCOfInput_of_sq_lt_two_mul hd hα hα2
  obtain ⟨m, hm, hm0, -, hmG, hmeq⟩ := exists_version_of_isGMCOf (measurable_cplField β).aemeasurable
    (isGMCOf_cplGMC hd hκ hin) (ae_of_all _ fun ω K hK hK0 => cplGMC_lt_top hd α β ω hK hK0)
    (ae_of_all _ fun ω => cplGMC_zero α β ω)
  rw [map_cplField hd hκ] at hmG
  refine ⟨m, hm, hm0, hmG, ?_⟩
  have hsupp := canonFullSupportInput_of_sq_lt_two_mul.{0} hd hα2 (isNormalizedLGF_cplLaw hd hκ)
  have h : ∀ᵐ g ∂(coneLaw d β κ), m g ∈ coneSupportSet d := by
    rw [← map_cplField hd hκ, ae_map_iff (measurable_cplField β).aemeasurable (hm measurableSet_coneSupportSet)]
    filter_upwards [hmeq, hsupp] with ω h1 h2
    rw [h1]
    exact ⟨fun K hK hK0 => cplGMC_lt_top hd α β ω hK hK0, fun O hO hne hO0 => cplGMC_pos h2 hO hne hO0⟩
  exact h

/-- `ConeGMCInput` for the LBM parameters: `α = α(d, γ)`, every `β < Q`, `κ = Q − β`. -/
theorem coneGMCInput {γ : ℝ} (hγ : Subcritical d γ) {β : ℝ} (hβ : β < GMCTilings.coupling d γ) :
    ConeGMCInput d (GMCTilings.alpha d γ) β (GMCTilings.coupling d γ - β) :=
  coneGMCInput_of hγ.two_le hγ.alpha_pos (alpha_sq_lt_two_mul hγ) (by linarith)

/-- **The field `gmc` of `ConeClockInputs`**, exactly (parity unused). -/
theorem coneGMCInput_field : ∀ (d : ℕ) (γ β : ℝ), Even d → Subcritical d γ → β < GMCTilings.coupling d γ →
    ConeGMCInput d (GMCTilings.alpha d γ) β (GMCTilings.coupling d γ - β) :=
  fun _ _ _ _ hγ hβ => coneGMCInput hγ hβ

/-- Statement check: `coneGMCInput_field` is exactly the field `gmc` of CLBM1's `ConeClockInputs`. -/
example (hk : ∀ (d : ℕ) (γ β : ℝ), Even d → Subcritical d γ → β < GMCTilings.coupling d γ →
      ConeKatoInput d (GMCTilings.alpha d γ) β (GMCTilings.coupling d γ - β))
    (hi : ∀ (d : ℕ) (γ β : ℝ), Even d → Subcritical d γ → β < GMCTilings.coupling d γ →
      ConeIncreaseInput d (GMCTilings.alpha d γ) β (GMCTilings.coupling d γ - β))
    (hdv : ∀ (d : ℕ) (γ β : ℝ), Even d → Subcritical d γ → β < GMCTilings.coupling d γ →
      ConeDivergeInput d (GMCTilings.alpha d γ) β (GMCTilings.coupling d γ - β)) : ConeClockInputs :=
  ⟨coneGMCInput_field, hk, hi, hdv⟩

/-! ### Lemma 6.8 -/

/-- **Lemma 6.8** (`Lemma68Input d`, the `G₁` form, every `d`): for every `β`-cone (`β < Q`) and every measurable version `M`
of its `α`-GMC on `ℝ^d ∖ {0}` without atom at `0`, a.s. `∫_{B(0,1)} G₁(0, y) M(dy) = greenPot 1 M 0 < ∞`. -/
theorem lemma68Input (d : ℕ) : Lemma68Input.{u} d := by
  intro γ hγ β hβ Ω _ P _ hs hcone M _ hMG hM0
  have hd := hγ.two_le
  obtain ⟨m, hm, hm0, hmG, hmsupp⟩ := coneGMCInput hγ hβ
  have hK := coneKatoInput hγ hβ m ⟨hm, hm0, hmG⟩
  have hlaw := map_eq_coneLaw (by omega) hcone
  have hmeas := hcone.measurable
  have hG' : IsGMCOf P (GMCTilings.alpha d γ) hs {0}ᶜ fun ω => m (hs ω) :=
    isGMCOf_comp_of_map_eq hmeas.aemeasurable hlaw hmG
  have hsupp : ∀ᵐ ω ∂P, (∀ K : Set (Rd d), IsCompact K → K ⊆ {0}ᶜ → m (hs ω) K < ⊤) ∧
      ∀ O : Set (Rd d), IsOpen O → O.Nonempty → O ⊆ {0}ᶜ → 0 < m (hs ω) O :=
    ae_of_ae_map hmeas.aemeasurable (by rw [hlaw]; exact hmsupp)
  have heq := ae_eq_of_isGMCOf hMG hG' (ae_of_all _ hM0) (ae_of_all _ fun ω => hm0 _) (hsupp.mono fun _ h => h.1)
    (hsupp.mono fun _ h => h.2)
  have hKP : ∀ᵐ ω ∂P, IsKatoPB (m (hs ω)) := ae_of_ae_map hmeas.aemeasurable (by rw [hlaw]; exact hK)
  refine lemma68_of_bounded_greenPot ?_
  filter_upwards [heq, hKP] with ω e hk
  rw [e]
  obtain ⟨C, hC, -⟩ := PCAF.exists_greenPot_le hd (greenBallFacts hd) hk one_pos
  exact ⟨C, hC⟩

end LBMHigherDim
