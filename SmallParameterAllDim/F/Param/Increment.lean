import SmallParameterAllDim.F.SegPairing
import HigherDimLQGContinuity.Param.Lipschitz
import HigherDimLQGContinuity.Norm.Scaling
import HigherDimLQGContinuity.Endpoint.Profile
import HigherDimLQGContinuity.ConvTransfer.Moments
import GaussianLQG.LQG.Localization.Tail

/-!
# The parameter increments (packet PF-INC of `planning/PLAN-F.md`)

F p. 17, (7.5)–(7.6), and the seed (7.4) under the radius-ten pin (FL7). For `ξ, η ∈ [a, 2a]` with
`τ = |ξ - η| ≤ a^{1 + 1/16}`, on `B̄_R`
`ρ_ξ - ρ_η = (r^{α(ξ)} - r^{α(η)}) + (ξ - η) L + err_ξ - err_η`,
with the common length-weighted segment pairing `L` and `err` the spatial first-order error of PF-510. The profile
increment is `O(τ)` (`α = ξ Q(ξ)` is `√(2d)`-Lipschitz: HDC `phiXi_lipschitz_nonneg`), `τ L = O_{Lp}(a^{1+1/16})`
(moments of `sup_{B̄_R²} |L|`), and both errors are `O_{Lp}(a^{1+1/16})` (PF-510). Under the radius-ten pin,
`ρ_ξ ∘ pin₁₀ = e^{-ξU} ρ_ξ` with `U = h₁₀(0)` Gaussian (HDC `ae_apply_pin`); Cauchy–Schwarz against `e^{3|U|}`
gives the same rate.

Inputs still being proved elsewhere (named hypotheses, exact planned statements):
* `FirstOrderSupLpInput d` — PF-510's `firstOrder_sup_Lp` (`F/Spatial/FirstOrderSup.lean`), with its definition
  `firstOrderErr` unfolded;
* `PairSupMomentsInput d` — the third conjunct of PF-SP3's `lemma21` (`F/Pairing/Lemma21.lean`), with `pairSup`
  unfolded.

Main result: `rho_increment_sup_Lp` (the plan's statement, with the two inputs as hypotheses); it gives the rate
`a^{1 + 1/16}`, i.e. every `θ₁ ≤ 1/16`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim.F

open MeasureTheory Filter Topology Set Metric
open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd e₁)
open scoped ENNReal ProbabilityTheory

variable {d : ℕ}

/-! ## The two inputs -/

/-- **Input from PF-510** (`F/Spatial/FirstOrderSup.lean`, `firstOrder_sup_Lp`, PLAN-F §3 Layer E), verbatim, with
`firstOrderErr ξ (rho D g).1 g R` unfolded. Discharged by `firstOrder_sup_Lp hd`. -/
def FirstOrderSupLpInput (d : ℕ) : Prop :=
  ∀ R p : ℝ, 1 ≤ R → 1 ≤ p → ∃ ξ₃ C : ℝ, 0 < ξ₃ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃,
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      ∫⁻ g, (⨆ (x : Rd d) (_ : x ∈ closedBall (0 : Rd d) R) (y : Rd d) (_ : y ∈ closedBall (0 : Rd d) R),
        ENNReal.ofReal |(rho D g).1 (x, y) - ‖x - y‖ ^ (ξ * distExp d ξ) - ξ * segLenPairing g x y|) ^ p
          ∂(normLGFLaw d) ≤ ENNReal.ofReal (C * ξ ^ ((1 + 1 / 16) * p))

/-- **Input from PF-SP3** (`F/Pairing/Lemma21.lean`, third conjunct of `lemma21`, PLAN-F §3 Layer A), verbatim, with
`pairSup (fun q => segLenPairing g q.1 q.2) R` unfolded. Discharged by `(lemma21 hd).2.2.1`. -/
def PairSupMomentsInput (d : ℕ) : Prop :=
  ∀ R p : ℝ, 0 < R → 1 ≤ p → ∃ C : ℝ,
    ∫⁻ g, (⨆ (q : Rd d × Rd d) (_ : q ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R),
      ENNReal.ofReal |segLenPairing g q.1 q.2|) ^ p ∂(normLGFLaw d) ≤ ENNReal.ofReal C

/-! ## Deterministic estimates -/

/-- The power profile is Lipschitz in the exponent: `|r^s - r^t| ≤ (2 + M³) |s - t|` for `0 ≤ r ≤ M`, `1 ≤ M`,
`s, t ∈ [1/2, 2]`. -/
theorem inc_rpow_sub_le {M r s t : ℝ} (hM : 1 ≤ M) (hr0 : 0 ≤ r) (hrM : r ≤ M)
    (hs : s ∈ Icc (1 / 2 : ℝ) 2) (ht : t ∈ Icc (1 / 2 : ℝ) 2) :
    |r ^ s - r ^ t| ≤ (2 + M ^ 3) * |s - t| := by
  rcases hr0.eq_or_lt with h0 | hr
  · subst h0
    rw [Real.zero_rpow (by linarith [hs.1]), Real.zero_rpow (by linarith [ht.1]), sub_self, abs_zero]
    positivity
  have hder : ∀ u ∈ Icc (1 / 2 : ℝ) 2,
      HasDerivWithinAt (fun u => r ^ u) (r ^ u * Real.log r) (Icc (1 / 2 : ℝ) 2) u :=
    fun u _ => (Real.hasStrictDerivAt_const_rpow hr u).hasDerivAt.hasDerivWithinAt
  have hbd : ∀ u ∈ Icc (1 / 2 : ℝ) 2, ‖r ^ u * Real.log r‖ ≤ 2 + M ^ 3 := by
    intro u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr u)]
    rcases le_total r 1 with hr1 | hr1
    · have h1 : r ^ u ≤ r ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hr hr1 hu.1
      have h2 := Real.abs_log_mul_self_rpow_lt r (1 / 2) hr hr1 (by norm_num)
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _)] at h2
      have h3 : r ^ u * |Real.log r| ≤ |Real.log r| * r ^ (1 / 2 : ℝ) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      have : (0 : ℝ) ≤ M ^ 3 := by positivity
      norm_num at h2
      linarith
    · have h1 : r ^ u ≤ r ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1 hu.2
      have h1' : r ^ (2 : ℝ) ≤ M ^ 2 := by
        rw [Real.rpow_two]; exact pow_le_pow_left₀ hr.le hrM 2
      have hlog : |Real.log r| ≤ M := by
        rw [abs_of_nonneg (Real.log_nonneg hr1)]
        linarith [Real.log_le_sub_one_of_pos hr]
      have : r ^ u * |Real.log r| ≤ M ^ 2 * M :=
        mul_le_mul (h1.trans h1') hlog (abs_nonneg _) (by positivity)
      nlinarith
  have h := (convex_Icc (1 / 2 : ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd ht hs
  simpa only [Real.norm_eq_abs] using h

/-- `|e^x - e^y| ≤ |x - y| e^{max x y}`. -/
theorem inc_abs_exp_sub_exp_le (x y : ℝ) :
    |Real.exp x - Real.exp y| ≤ |x - y| * Real.exp (max x y) := by
  have key : ∀ u v : ℝ, u ≤ v → Real.exp v - Real.exp u ≤ (v - u) * Real.exp v := by
    intro u v huv
    have h := Real.add_one_le_exp (u - v)
    have e : Real.exp u = Real.exp v * Real.exp (u - v) := by rw [← Real.exp_add]; ring_nf
    rw [e]
    nlinarith [Real.exp_pos v]
  rcases le_total x y with hxy | hxy
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 hxy)), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 hxy), max_eq_right hxy]
    exact key x y hxy
  · rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 hxy)), abs_of_nonneg (sub_nonneg.2 hxy),
      max_eq_left hxy]
    exact key y x hxy

/-- The double supremum over `x, y ∈ B̄_R` is the supremum over the product ball. -/
theorem inc_iSup_pair_eq (R : ℝ) (f : Rd d × Rd d → ℝ≥0∞) :
    (⨆ (x : Rd d) (_ : x ∈ closedBall (0 : Rd d) R) (y : Rd d) (_ : y ∈ closedBall (0 : Rd d) R), f (x, y)) =
      ⨆ (q : Rd d × Rd d) (_ : q ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R), f q := by
  refine le_antisymm (iSup₂_le fun x hx => iSup₂_le fun y hy => ?_) (iSup₂_le fun q hq => ?_)
  · exact le_iSup₂_of_le (f := fun q (_ : q ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R) => f q)
      (x, y) ⟨hx, hy⟩ le_rfl
  · exact le_iSup₂_of_le q.1 hq.1 (le_iSup₂_of_le (f := fun y (_ : y ∈ closedBall (0 : Rd d) R) => f (q.1, y))
      q.2 hq.2 le_rfl)

/-! ## Measurability -/

/-- A supremum over a set of `|F_ω(q)|`, with `F_ω` a.s. continuous and every evaluation a.e.-measurable, is
a.e.-measurable (the supremum is a.s. one over a countable dense subset). -/
theorem inc_aemeasurable_biSup {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → Rd d × Rd d → ℝ}
    (hc : ∀ᵐ ω ∂μ, Continuous (F ω)) (hm : ∀ q, AEMeasurable (fun ω => F ω q) μ) (K : Set (Rd d × Rd d)) :
    AEMeasurable (fun ω => ⨆ (q : Rd d × Rd d) (_ : q ∈ K), ENNReal.ofReal |F ω q|) μ := by
  obtain ⟨T, hTc, hTK, hKT⟩ := TopologicalSpace.exists_countable_dense_subset K
  have hT : AEMeasurable (fun ω => ⨆ (q : Rd d × Rd d) (_ : q ∈ T), ENNReal.ofReal |F ω q|) μ :=
    AEMeasurable.biSup T hTc fun q _ =>
      ENNReal.measurable_ofReal.comp_aemeasurable (continuous_abs.measurable.comp_aemeasurable (hm q))
  refine hT.congr ?_
  filter_upwards [hc] with ω hω
  refine le_antisymm (biSup_mono fun q hq => hTK hq) ?_
  refine iSup₂_le fun q hq => ?_
  have hcont : Continuous fun q => ENNReal.ofReal |F ω q| :=
    ENNReal.continuous_ofReal.comp (continuous_abs.comp hω)
  have hclosed : IsClosed {q | ENNReal.ofReal |F ω q| ≤ ⨆ (q : Rd d × Rd d) (_ : q ∈ T), ENNReal.ofReal |F ω q|} :=
    isClosed_le hcont continuous_const
  have hsub : T ⊆ {q | ENNReal.ofReal |F ω q| ≤ ⨆ (q : Rd d × Rd d) (_ : q ∈ T), ENNReal.ofReal |F ω q|} :=
    fun q hq => le_iSup₂ (f := fun q (_ : q ∈ T) => ENNReal.ofReal |F ω q|) q hq
  exact hclosed.closure_subset_iff.2 hsub (hKT hq)

/-- `g ↦ L_g(x, y)` is a.e.-measurable under `normLGFLaw d` (an a.s. limit of field evaluations). -/
theorem inc_aemeasurable_segLenPairing (hd : 2 ≤ d) (x y : Rd d) :
    AEMeasurable (fun g : DistRd d => segLenPairing g x y) (normLGFLaw d) := by
  have hspec := normLGFLaw_spec_holds d hd
  have := hspec.1
  by_cases hxy : x = y
  · subst hxy
    simp only [segLenPairing, dist_self, zero_mul]
    exact aemeasurable_const
  have hh : IsWholeSpaceLGF (id : DistRd d → DistRd d) (normLGFLaw d) := hspec.2.1.1
  have hlim := SegPair.ae_tendsto_segPairing hd hh hxy
  simp_rw [SegPair.integral_segMeasure_eq_apply_segMol] at hlim
  have hH : AEMeasurable (fun g : DistRd d => segPairing g x y) (normLGFLaw d) :=
    aemeasurable_of_tendsto_metrizable_ae' (fun n => (measurable_distOn_apply _).aemeasurable) hlim
  exact hH.const_mul _

/-- A.s. continuity of `L` under `normLGFLaw d` (landed PG-SP). -/
theorem inc_ae_continuous_segLenPairing (hd : 2 ≤ d) :
    ∀ᵐ g ∂(normLGFLaw d), Continuous (fun p : Rd d × Rd d => segLenPairing g p.1 p.2) := by
  have hspec := normLGFLaw_spec_holds d hd
  have := hspec.1
  filter_upwards [SegPair.ae_continuous_segLenPairing hd hspec.2.1.1] with g hg
  exact hg.1

/-! ## The error functionals and the pointwise increment bound -/

/-- PF-510's spatial first-order error on `B̄_R` (`firstOrderErr` of `F/Spatial/FirstOrderSup.lean`, same body). -/
def incErr (ξ : ℝ) (F : C(Rd d × Rd d, ℝ)) (g : DistRd d) (R : ℝ) : ℝ≥0∞ :=
  ⨆ (x : Rd d) (_ : x ∈ closedBall (0 : Rd d) R) (y : Rd d) (_ : y ∈ closedBall (0 : Rd d) R),
    ENNReal.ofReal |F (x, y) - ‖x - y‖ ^ (ξ * distExp d ξ) - ξ * segLenPairing g x y|

/-- `sup_{B̄_R²} |L|` (`pairSup (fun q => segLenPairing g q.1 q.2) R` of PF-SP3, same body). -/
def incLSup (g : DistRd d) (R : ℝ) : ℝ≥0∞ :=
  ⨆ (q : Rd d × Rd d) (_ : q ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R),
    ENNReal.ofReal |segLenPairing g q.1 q.2|

/-- The increment majorant `err_ξ + err_η + K + |ξ - η| sup |L|`. -/
def incZ (ξ η K : ℝ) (F G : C(Rd d × Rd d, ℝ)) (g : DistRd d) (R : ℝ) : ℝ≥0∞ :=
  incErr ξ F g R + incErr η G g R + ENNReal.ofReal K + ENNReal.ofReal |ξ - η| * incLSup g R

theorem inc_le_incErr {R ξ : ℝ} (F : C(Rd d × Rd d, ℝ)) (g : DistRd d) {x y : Rd d}
    (hx : x ∈ closedBall (0 : Rd d) R) (hy : y ∈ closedBall (0 : Rd d) R) :
    ENNReal.ofReal |F (x, y) - ‖x - y‖ ^ (ξ * distExp d ξ) - ξ * segLenPairing g x y| ≤ incErr ξ F g R :=
  le_iSup₂_of_le x hx (le_iSup₂_of_le (f := fun y (_ : y ∈ closedBall (0 : Rd d) R) =>
    ENNReal.ofReal |F (x, y) - ‖x - y‖ ^ (ξ * distExp d ξ) - ξ * segLenPairing g x y|) y hy le_rfl)

theorem inc_le_incLSup {R : ℝ} (g : DistRd d) {x y : Rd d}
    (hx : x ∈ closedBall (0 : Rd d) R) (hy : y ∈ closedBall (0 : Rd d) R) :
    ENNReal.ofReal |segLenPairing g x y| ≤ incLSup g R :=
  le_iSup₂ (f := fun (q : Rd d × Rd d) (_ : q ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R) =>
    ENNReal.ofReal |segLenPairing g q.1 q.2|) (x, y) ⟨hx, hy⟩

/-- The real majorant at one pair is dominated by `incZ`. -/
theorem inc_ofReal_le_incZ {R ξ η K : ℝ} (hK : 0 ≤ K) (F G : C(Rd d × Rd d, ℝ)) (g : DistRd d) {x y : Rd d}
    (hx : x ∈ closedBall (0 : Rd d) R) (hy : y ∈ closedBall (0 : Rd d) R) :
    ENNReal.ofReal (|F (x, y) - ‖x - y‖ ^ (ξ * distExp d ξ) - ξ * segLenPairing g x y| +
      |G (x, y) - ‖x - y‖ ^ (η * distExp d η) - η * segLenPairing g x y| + K +
        |ξ - η| * |segLenPairing g x y|) ≤ incZ ξ η K F G g R := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) hK,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (abs_nonneg _)]
  unfold incZ
  gcongr
  · exact inc_le_incErr F g hx hy
  · exact inc_le_incErr G g hx hy
  · exact inc_le_incLSup g hx hy

/-- The real increment identity: `|F - G| ≤ |err_ξ| + |err_η| + K + |ξ - η| |L|` when the profile increment is at
most `K`. -/
theorem inc_abs_sub_le {f g r s t ξ η L K : ℝ} (hK : |r ^ s - r ^ t| ≤ K) :
    |f - g| ≤ |f - r ^ s - ξ * L| + |g - r ^ t - η * L| + K + |ξ - η| * |L| := by
  have e : f - g = (f - r ^ s - ξ * L) - (g - r ^ t - η * L) + (r ^ s - r ^ t) + (ξ - η) * L := by ring
  rw [e]
  calc |(f - r ^ s - ξ * L) - (g - r ^ t - η * L) + (r ^ s - r ^ t) + (ξ - η) * L|
      ≤ |(f - r ^ s - ξ * L) - (g - r ^ t - η * L) + (r ^ s - r ^ t)| + |(ξ - η) * L| := abs_add_le _ _
    _ ≤ |(f - r ^ s - ξ * L) - (g - r ^ t - η * L)| + |r ^ s - r ^ t| + |(ξ - η) * L| := by
        gcongr; exact abs_add_le _ _
    _ ≤ |f - r ^ s - ξ * L| + |g - r ^ t - η * L| + |r ^ s - r ^ t| + |(ξ - η) * L| := by
        gcongr; exact abs_sub _ _
    _ ≤ _ := by rw [abs_mul]; linarith

/-- **Pointwise increment bound** (F (7.5) before taking moments): if the profile increment is at most `K` on
`B̄_R`, then `sup_{B̄_R²} |F - G| ≤ err_ξ(F) + err_η(G) + K + |ξ - η| sup |L|`. -/
theorem inc_supDistLU_le {R ξ η K : ℝ} (hK0 : 0 ≤ K) (F G : C(Rd d × Rd d, ℝ)) (g : DistRd d)
    (hK : ∀ x ∈ closedBall (0 : Rd d) R, ∀ y ∈ closedBall (0 : Rd d) R,
      |‖x - y‖ ^ (ξ * distExp d ξ) - ‖x - y‖ ^ (η * distExp d η)| ≤ K) :
    supDistLU d R F G ≤ incZ ξ η K F G g R := by
  unfold supDistLU
  refine iSup₂_le fun q hq => ?_
  obtain ⟨x, y⟩ := q
  rw [edist_dist, Real.dist_eq]
  exact (ENNReal.ofReal_le_ofReal (inc_abs_sub_le (hK x hq.1 y hq.2))).trans
    (inc_ofReal_le_incZ hK0 F G g hq.1 hq.2)

/-! ## Measurability of the majorant -/

theorem inc_aemeasurable_incLSup (hd : 2 ≤ d) (R : ℝ) :
    AEMeasurable (fun g => incLSup g R) (normLGFLaw d) :=
  inc_aemeasurable_biSup (F := fun g (q : Rd d × Rd d) => segLenPairing g q.1 q.2)
    (inc_ae_continuous_segLenPairing hd) (fun q => inc_aemeasurable_segLenPairing hd q.1 q.2) _

theorem inc_aemeasurable_incErr (hd : 2 ≤ d) {ξ : ℝ} (hα : 0 ≤ ξ * distExp d ξ) {D : DistRd d → ContMetric d}
    (hD : Measurable D) (R : ℝ) :
    AEMeasurable (fun g => incErr ξ (rho D g).1 g R) (normLGFLaw d) := by
  have e : (fun g => incErr ξ (rho D g).1 g R) = fun g =>
      ⨆ (q : Rd d × Rd d) (_ : q ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R),
        ENNReal.ofReal |(rho D g).1 q - ‖q.1 - q.2‖ ^ (ξ * distExp d ξ) - ξ * segLenPairing g q.1 q.2| :=
    funext fun g => inc_iSup_pair_eq R (fun q =>
      ENNReal.ofReal |(rho D g).1 q - ‖q.1 - q.2‖ ^ (ξ * distExp d ξ) - ξ * segLenPairing g q.1 q.2|)
  rw [e]
  refine inc_aemeasurable_biSup
    (F := fun g (q : Rd d × Rd d) => (rho D g).1 q - ‖q.1 - q.2‖ ^ (ξ * distExp d ξ) - ξ * segLenPairing g q.1 q.2)
    ?_ ?_ _
  · filter_upwards [inc_ae_continuous_segLenPairing hd] with g hg
    exact ((rho D g).1.continuous.sub ((continuous_fst.sub continuous_snd).norm.rpow_const
      fun _ => Or.inr hα)).sub (continuous_const.mul hg)
  · intro q
    exact ((p2_measurable_contMetric_apply (measurable_rho hD) q).aemeasurable.sub aemeasurable_const).sub
      ((inc_aemeasurable_segLenPairing hd q.1 q.2).const_mul ξ)

theorem inc_aemeasurable_incZ (hd : 2 ≤ d) {ξ η K : ℝ} (hαξ : 0 ≤ ξ * distExp d ξ) (hαη : 0 ≤ η * distExp d η)
    {D E : DistRd d → ContMetric d} (hD : Measurable D) (hE : Measurable E) (R : ℝ) :
    AEMeasurable (fun g => incZ ξ η K (rho D g).1 (rho E g).1 g R) (normLGFLaw d) :=
  (((inc_aemeasurable_incErr hd hαξ hD R).add (inc_aemeasurable_incErr hd hαη hE R)).add aemeasurable_const).add
    ((inc_aemeasurable_incLSup hd R).const_mul _)

/-! ## Moments -/

/-- Four-term `L^q` bound in `[0, ∞]` (two rounds of `(a + b)^q ≤ 2^{q-1}(a^q + b^q)`). -/
theorem inc_lintegral_add4_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {q : ℝ} (hq : 1 ≤ q)
    {f₁ f₂ f₃ f₄ : Ω → ℝ≥0∞} (h₁ : AEMeasurable f₁ μ) (h₂ : AEMeasurable f₂ μ) (h₃ : AEMeasurable f₃ μ)
    {c₁ c₂ c₃ c₄ : ℝ} (hc₁0 : 0 ≤ c₁) (hc₂0 : 0 ≤ c₂) (hc₃0 : 0 ≤ c₃) (hc₄0 : 0 ≤ c₄)
    (hc₁ : ∫⁻ ω, f₁ ω ^ q ∂μ ≤ ENNReal.ofReal c₁) (hc₂ : ∫⁻ ω, f₂ ω ^ q ∂μ ≤ ENNReal.ofReal c₂)
    (hc₃ : ∫⁻ ω, f₃ ω ^ q ∂μ ≤ ENNReal.ofReal c₃) (hc₄ : ∫⁻ ω, f₄ ω ^ q ∂μ ≤ ENNReal.ofReal c₄) :
    ∫⁻ ω, (f₁ ω + f₂ ω + f₃ ω + f₄ ω) ^ q ∂μ ≤
      ENNReal.ofReal ((2 : ℝ) ^ (q - 1) * ((2 : ℝ) ^ (q - 1) * (c₁ + c₂) + (2 : ℝ) ^ (q - 1) * (c₃ + c₄))) := by
  set k : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (q - 1) with hkdef
  have hk : k ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top
  have hpt : ∀ ω, (f₁ ω + f₂ ω + f₃ ω + f₄ ω) ^ q ≤
      k * (k * (f₁ ω ^ q + f₂ ω ^ q) + k * (f₃ ω ^ q + f₄ ω ^ q)) := by
    intro ω
    calc (f₁ ω + f₂ ω + f₃ ω + f₄ ω) ^ q = ((f₁ ω + f₂ ω) + (f₃ ω + f₄ ω)) ^ q := by
          rw [← add_assoc]
      _ ≤ k * ((f₁ ω + f₂ ω) ^ q + (f₃ ω + f₄ ω) ^ q) := ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq
      _ ≤ _ := by
          gcongr <;> exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq
  have hk' : k = ENNReal.ofReal ((2 : ℝ) ^ (q - 1)) := by
    rw [hkdef, ← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]
  calc ∫⁻ ω, (f₁ ω + f₂ ω + f₃ ω + f₄ ω) ^ q ∂μ
      ≤ ∫⁻ ω, k * (k * (f₁ ω ^ q + f₂ ω ^ q) + k * (f₃ ω ^ q + f₄ ω ^ q)) ∂μ := lintegral_mono hpt
    _ = k * (k * (∫⁻ ω, f₁ ω ^ q ∂μ + ∫⁻ ω, f₂ ω ^ q ∂μ) +
          k * (∫⁻ ω, f₃ ω ^ q ∂μ + ∫⁻ ω, f₄ ω ^ q ∂μ)) := by
        have e1 : ∫⁻ ω, k * (f₁ ω ^ q + f₂ ω ^ q) + k * (f₃ ω ^ q + f₄ ω ^ q) ∂μ =
            ∫⁻ ω, k * (f₁ ω ^ q + f₂ ω ^ q) ∂μ + ∫⁻ ω, k * (f₃ ω ^ q + f₄ ω ^ q) ∂μ :=
          lintegral_add_left' (((h₁.pow_const q).add (h₂.pow_const q)).const_mul k) _
        have e2 : ∫⁻ ω, f₁ ω ^ q + f₂ ω ^ q ∂μ = ∫⁻ ω, f₁ ω ^ q ∂μ + ∫⁻ ω, f₂ ω ^ q ∂μ :=
          lintegral_add_left' (h₁.pow_const q) _
        have e3 : ∫⁻ ω, f₃ ω ^ q + f₄ ω ^ q ∂μ = ∫⁻ ω, f₃ ω ^ q ∂μ + ∫⁻ ω, f₄ ω ^ q ∂μ :=
          lintegral_add_left' (h₃.pow_const q) _
        rw [lintegral_const_mul' _ _ hk, e1, lintegral_const_mul' _ _ hk, lintegral_const_mul' _ _ hk, e2, e3]
    _ ≤ k * (k * (ENNReal.ofReal c₁ + ENNReal.ofReal c₂) + k * (ENNReal.ofReal c₃ + ENNReal.ofReal c₄)) := by
        gcongr
    _ = _ := by
        rw [hk', ← ENNReal.ofReal_add hc₁0 hc₂0, ← ENNReal.ofReal_add hc₃0 hc₄0,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]

/-- `ξ^{(1 + 1/16) q} ≤ 2^{2q} a^{(1 + 1/16) q}` for `ξ ∈ [a, 2a]`. -/
theorem inc_rpow_le_of_mem {a ξ q : ℝ} (ha : 0 < a) (hξ : ξ ∈ Icc a (2 * a)) (hq : 0 ≤ q) :
    ξ ^ ((1 + 1 / 16) * q) ≤ (2 : ℝ) ^ (2 * q) * a ^ ((1 + 1 / 16) * q) := by
  have hx : 0 ≤ (1 + 1 / 16) * q := by positivity
  calc ξ ^ ((1 + 1 / 16) * q) ≤ (2 * a) ^ ((1 + 1 / 16) * q) :=
        Real.rpow_le_rpow (by linarith [hξ.1]) hξ.2 hx
    _ = (2 : ℝ) ^ ((1 + 1 / 16) * q) * a ^ ((1 + 1 / 16) * q) := Real.mul_rpow (by norm_num) ha.le
    _ ≤ (2 : ℝ) ^ (2 * q) * a ^ ((1 + 1 / 16) * q) := by
        gcongr
        · norm_num
        · linarith

/-- **Moments of the increment majorant** (F (7.5)–(7.6) with the spatial grid replaced by PF-510's continuum sup):
for `ξ, η ∈ [a, 2a]`, `|ξ - η| ≤ a^{1+1/16}` and a profile allowance `K ≤ κ a^{1+1/16}`,
`E (err_ξ + err_η + K + |ξ - η| sup |L|)^q ≤ C a^{(1+1/16) q}`. -/
theorem inc_incZ_moment (hd : 2 ≤ d) (hFO : FirstOrderSupLpInput d) (hPS : PairSupMomentsInput d)
    {R q : ℝ} (hR : 1 ≤ R) (hq : 1 ≤ q) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ a₀ C : ℝ, 0 < a₀ ∧ 0 ≤ C ∧ ∀ a ∈ Ioc (0 : ℝ) a₀, ∀ ξ ∈ Icc a (2 * a), ∀ η ∈ Icc a (2 * a),
      |ξ - η| ≤ a ^ (1 + 1 / 16 : ℝ) → ∀ D E : DistRd d → ContMetric d,
      IsStrongExpMetric d ξ (distExp d ξ) D → IsStrongExpMetric d η (distExp d η) E →
      0 ≤ ξ * distExp d ξ → 0 ≤ η * distExp d η → ∀ K : ℝ, 0 ≤ K → K ≤ κ * a ^ (1 + 1 / 16 : ℝ) →
        ∫⁻ g, incZ ξ η K (rho D g).1 (rho E g).1 g R ^ q ∂(normLGFLaw d) ≤
          ENNReal.ofReal (C * a ^ ((1 + 1 / 16) * q)) := by
  have hspec := normLGFLaw_spec_holds d hd
  have := hspec.1
  have hq0 : 0 ≤ q := by linarith
  obtain ⟨ξ₃, C₁, hξ₃, hC₁⟩ := hFO R q hR hq
  obtain ⟨C₂, hC₂⟩ := hPS R q (by linarith) hq
  set c₁ : ℝ := max C₁ 0 * (2 : ℝ) ^ (2 * q) with hc₁
  set c₄ : ℝ := max C₂ 0 with hc₄
  set C : ℝ := (2 : ℝ) ^ (q - 1) * ((2 : ℝ) ^ (q - 1) * (c₁ + c₁) + (2 : ℝ) ^ (q - 1) * (κ ^ q + c₄)) with hC
  refine ⟨min (ξ₃ / 2) (1 / 2), C, lt_min (by linarith) (by norm_num), by positivity, ?_⟩
  intro a ha ξ hξ η hη hτ D E hD hE hαξ hαη K hK0 hK
  have ha0 := ha.1
  have ha3 : 2 * a ≤ ξ₃ := by linarith [min_le_left (ξ₃ / 2) (1 / 2), ha.2]
  have ha1 : a ≤ 1 := by linarith [min_le_right (ξ₃ / 2) (1 / 2), ha.2]
  set v : ℝ := a ^ ((1 + 1 / 16) * q) with hv
  have hv0 : 0 ≤ v := by positivity
  -- the two errors
  have herr : ∀ (ζ : ℝ) (F : DistRd d → ContMetric d), ζ ∈ Icc a (2 * a) →
      IsStrongExpMetric d ζ (distExp d ζ) F →
      ∫⁻ g, incErr ζ (rho F g).1 g R ^ q ∂(normLGFLaw d) ≤ ENNReal.ofReal (c₁ * v) := by
    intro ζ F hζ hF
    refine (hC₁ ζ ⟨by linarith [hζ.1], by linarith [hζ.2]⟩ F hF).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 := inc_rpow_le_of_mem ha0 hζ hq0
    have h2 : 0 ≤ ζ ^ ((1 + 1 / 16) * q) := Real.rpow_nonneg (by linarith [hζ.1]) _
    calc C₁ * ζ ^ ((1 + 1 / 16) * q) ≤ max C₁ 0 * ζ ^ ((1 + 1 / 16) * q) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) h2
      _ ≤ max C₁ 0 * ((2 : ℝ) ^ (2 * q) * v) := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
      _ = c₁ * v := by rw [hc₁]; ring
  -- `a^{1+1/16}` to the `q`
  have hpow : (a ^ (1 + 1 / 16 : ℝ)) ^ q = v := by
    rw [hv, ← Real.rpow_mul ha0.le]
  -- the constant
  have hconst : ∫⁻ _g : DistRd d, ENNReal.ofReal K ^ q ∂(normLGFLaw d) ≤ ENNReal.ofReal (κ ^ q * v) := by
    rw [lintegral_const, measure_univ, mul_one, ENNReal.ofReal_rpow_of_nonneg hK0 hq0]
    refine ENNReal.ofReal_le_ofReal ?_
    calc K ^ q ≤ (κ * a ^ (1 + 1 / 16 : ℝ)) ^ q := Real.rpow_le_rpow hK0 hK hq0
      _ = κ ^ q * v := by rw [Real.mul_rpow hκ (by positivity), hpow]
  -- the pairing term
  have hLt : ∫⁻ g, (ENNReal.ofReal |ξ - η| * incLSup g R) ^ q ∂(normLGFLaw d) ≤ ENNReal.ofReal (c₄ * v) := by
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0 ENNReal.ofReal_ne_top),
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0]
    have hτq : |ξ - η| ^ q ≤ v := hpow ▸ Real.rpow_le_rpow (abs_nonneg _) hτ hq0
    calc ENNReal.ofReal (|ξ - η| ^ q) * ∫⁻ g, incLSup g R ^ q ∂(normLGFLaw d)
        ≤ ENNReal.ofReal v * ENNReal.ofReal c₄ :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hτq) (hC₂.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      _ = ENNReal.ofReal (c₄ * v) := by rw [← ENNReal.ofReal_mul hv0, mul_comm]
  have hmain := inc_lintegral_add4_le hq (inc_aemeasurable_incErr hd hαξ hD.measurable R)
    (inc_aemeasurable_incErr hd hαη hE.measurable R) aemeasurable_const
    (by positivity) (by positivity) (by positivity) (by positivity)
    (herr ξ D hξ hD) (herr η E hη hE) hconst hLt
  refine hmain.trans (le_of_eq (congrArg ENNReal.ofReal ?_))
  rw [hC]; ring

/-! ## The exponent `α(ξ) = ξ Q(ξ)` and the profile -/

theorem inc_alpha_mem (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (hs : Real.sqrt (2 * d) * ξ ≤ 1 / 2) :
    ξ * distExp d ξ ∈ Icc (1 / 2 : ℝ) 2 := by
  have h := phiXi_lipschitz_nonneg hd hξ.le le_rfl
  rw [phiXi_of_pos hξ, phiXi_zero, sub_zero, abs_of_pos hξ] at h
  obtain ⟨h1, h2⟩ := abs_le.1 h
  constructor <;> linarith

theorem inc_alpha_sub (hd : 2 ≤ d) {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η) :
    |ξ * distExp d ξ - η * distExp d η| ≤ Real.sqrt (2 * d) * |ξ - η| := by
  have h := phiXi_lipschitz_nonneg hd hξ.le hη.le
  rwa [phiXi_of_pos hξ, phiXi_of_pos hη] at h

theorem inc_norm_sub_le {R : ℝ} {x y : Rd d} (hx : x ∈ closedBall (0 : Rd d) R)
    (hy : y ∈ closedBall (0 : Rd d) R) : ‖x - y‖ ≤ 2 * R := by
  rw [mem_closedBall_zero_iff] at hx hy
  linarith [norm_sub_le x y]

/-- `r^s ≤ M²` for `0 ≤ r ≤ M`, `1 ≤ M`, `s ∈ [1/2, 2]`. -/
theorem inc_rpow_le_sq {M r s : ℝ} (hM : 1 ≤ M) (hr0 : 0 ≤ r) (hrM : r ≤ M) (hs : s ∈ Icc (1 / 2 : ℝ) 2) :
    r ^ s ≤ M ^ 2 := by
  rcases le_total r 1 with hr1 | hr1
  · exact (Real.rpow_le_one hr0 hr1 (by linarith [hs.1])).trans (one_le_pow₀ hM)
  · calc r ^ s ≤ r ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1 hs.2
      _ = r ^ 2 := Real.rpow_two r
      _ ≤ M ^ 2 := pow_le_pow_left₀ hr0 hrM 2

/-! ## The radius-ten pin -/

/-- The pin factors: `|e^{-ξU} - e^{-ηU}| ≤ |ξ - η| e^{2|U|}` and `e^{-ηU} ≤ e^{2|U|}` for `ξ, η ∈ [0, 1]`. -/
theorem inc_exp_factor {ξ η U : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    |Real.exp (-(ξ * U)) - Real.exp (-(η * U))| ≤ |ξ - η| * Real.exp (2 * |U|) ∧
      Real.exp (-(η * U)) ≤ Real.exp (2 * |U|) := by
  have hb : ∀ ζ : ℝ, 0 ≤ ζ → ζ ≤ 1 → -(ζ * U) ≤ |U| := by
    intro ζ h0 h1
    have : -(ζ * U) ≤ ζ * |U| := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs U) h0
    nlinarith [abs_nonneg U]
  have hU := abs_nonneg U
  refine ⟨?_, Real.exp_le_exp.2 (by linarith [hb η hη0 hη1])⟩
  refine (inc_abs_exp_sub_exp_le _ _).trans ?_
  have e1 : |-(ξ * U) - -(η * U)| = |ξ - η| * |U| := by
    rw [show -(ξ * U) - -(η * U) = -((ξ - η) * U) by ring, abs_neg, abs_mul]
  have e2 : Real.exp (max (-(ξ * U)) (-(η * U))) ≤ Real.exp |U| :=
    Real.exp_le_exp.2 (max_le (hb ξ hξ0 hξ1) (hb η hη0 hη1))
  have e3 : |U| ≤ Real.exp |U| := by linarith [Real.add_one_le_exp |U|]
  have e4 : Real.exp (2 * |U|) = Real.exp |U| * Real.exp |U| := by rw [← Real.exp_add]; ring_nf
  rw [e1, e4, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul e3 e2 (Real.exp_pos _).le (Real.exp_pos _).le) (abs_nonneg _)

/-- The real inequality behind the pinned increment. -/
theorem inc_pin_real {u w W τ f g A₁ A₂ K L m : ℝ} (hu : |u - w| ≤ τ * W) (hw0 : 0 ≤ w) (hwW : w ≤ W)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hf : |f| ≤ A₁ + m + L) (hfg : |f - g| ≤ A₁ + A₂ + K + τ * L)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hK : 0 ≤ K) (hm : 0 ≤ m) :
    |u * f - w * g| ≤ W * (2 * (A₁ + A₂ + (K + τ * m) + τ * L)) := by
  have hW0 : 0 ≤ W := hw0.trans hwW
  have e : u * f - w * g = (u - w) * f + w * (f - g) := by ring
  have h1 : |u * f - w * g| ≤ τ * W * (A₁ + m + L) + W * (A₁ + A₂ + K + τ * L) := by
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hw0]
    exact add_le_add (mul_le_mul hu hf (abs_nonneg _) (by positivity))
      (mul_le_mul hwW hfg (abs_nonneg _) hW0)
  have h2 : τ * W * A₁ ≤ W * A₁ := by
    have := mul_le_mul_of_nonneg_right hτ1 (mul_nonneg hW0 hA₁); nlinarith
  nlinarith [mul_nonneg hW0 hA₂, mul_nonneg hW0 hK, mul_nonneg (mul_nonneg hτ0 hW0) hm, mul_nonneg hW0 hA₁]

/-- **Pointwise pinned increment bound**: with `u, w` the two pin factors,
`sup_{B̄_R²} |u F - w G| ≤ W · 2 · incZ(K + τ (2R)²)`. -/
theorem inc_supDistLU_smul_le {R ξ η K u w W : ℝ} (hR : 1 ≤ R) (hK0 : 0 ≤ K) (F G : C(Rd d × Rd d, ℝ))
    (g : DistRd d)
    (hK : ∀ x ∈ closedBall (0 : Rd d) R, ∀ y ∈ closedBall (0 : Rd d) R,
      |‖x - y‖ ^ (ξ * distExp d ξ) - ‖x - y‖ ^ (η * distExp d η)| ≤ K)
    (hα : ξ * distExp d ξ ∈ Icc (1 / 2 : ℝ) 2) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hτ1 : |ξ - η| ≤ 1)
    (hu : |u - w| ≤ |ξ - η| * W) (hw0 : 0 ≤ w) (hwW : w ≤ W) :
    supDistLU d R (u • F) (w • G) ≤
      ENNReal.ofReal W * (2 * incZ ξ η (K + |ξ - η| * (2 * R) ^ 2) F G g R) := by
  have hW0 : 0 ≤ W := hw0.trans hwW
  unfold supDistLU
  refine iSup₂_le fun q hq => ?_
  obtain ⟨x, y⟩ := q
  rw [edist_dist, Real.dist_eq, ContinuousMap.smul_apply, ContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul]
  set L := segLenPairing g x y
  set r := ‖x - y‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hrM : r ≤ 2 * R := inc_norm_sub_le hq.1 hq.2
  have hprof : r ^ (ξ * distExp d ξ) ≤ (2 * R) ^ 2 := inc_rpow_le_sq (by linarith) hr0 hrM hα
  have hf : |F (x, y)| ≤ |F (x, y) - r ^ (ξ * distExp d ξ) - ξ * L| + (2 * R) ^ 2 + |L| := by
    have hp0 : 0 ≤ r ^ (ξ * distExp d ξ) := Real.rpow_nonneg hr0 _
    have hξL : |ξ * L| ≤ |L| := by
      rw [abs_mul, abs_of_nonneg hξ0]; exact mul_le_of_le_one_left (abs_nonneg _) hξ1
    calc |F (x, y)| = |(F (x, y) - r ^ (ξ * distExp d ξ) - ξ * L) + r ^ (ξ * distExp d ξ) + ξ * L| := by
          congr 1; ring
      _ ≤ |F (x, y) - r ^ (ξ * distExp d ξ) - ξ * L| + |r ^ (ξ * distExp d ξ)| + |ξ * L| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := by rw [abs_of_nonneg hp0]; linarith
  have hfg := inc_abs_sub_le (f := F (x, y)) (g := G (x, y)) (ξ := ξ) (η := η) (L := L) (hK x hq.1 y hq.2)
  have hreal := inc_pin_real hu hw0 hwW (abs_nonneg _) hτ1 hf hfg (abs_nonneg _) (abs_nonneg _) hK0
    (by positivity)
  refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
  rw [ENNReal.ofReal_mul hW0, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  gcongr
  exact inc_ofReal_le_incZ (by positivity) F G g hq.1 hq.2

/-! ## The main theorem -/

/-- Under `normLGFLaw d`, `ρ^D_{pin₁₀ h} = e^{-ξ h₁₀(0)} ρ^D_h` almost surely (HDC `ae_apply_pin`). -/
theorem inc_ae_rho_pin (hd : 2 ≤ d) {ξ : ℝ} {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (distExp d ξ) D) :
    ∀ᵐ h ∂(normLGFLaw d), (rho D (pin 10 h)).1 = Real.exp (-(ξ * sphereAvg h 10 0)) • (rho D h).1 := by
  filter_upwards [ae_apply_pin hd hD 10] with h hh
  refine ContinuousMap.ext fun q => ?_
  rw [ContinuousMap.smul_apply, smul_eq_mul, rho_apply, rho_apply, show q = (q.1, q.2) from rfl, hh q.1 q.2]
  have e : Real.exp (-(ξ * sphereAvg h 10 0)) * Real.exp (ξ * sphereAvg h 10 0) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination (-(Real.exp (-logMean D) * (D (pin 10 h)).1 (q.1, q.2))) * e

/-- **PF-INC** (F (7.5)–(7.6), and the seed (7.4) under the radius-ten pin, FL7), every `d ≥ 2`: for
`ξ, η ∈ [a, 2a]` with `|ξ - η| ≤ a^{1+1/16}`, the `p`-th moment of `sup_{B̄_R²} |ρ_ξ - ρ_η|` is `O(a^{(1+θ₁)p})`,
under the unit pin and under the radius-ten pin. The plan's statement, with PF-510's `firstOrder_sup_Lp` and
PF-SP3's `pairSup` moments as the named inputs `FirstOrderSupLpInput d`, `PairSupMomentsInput d`. -/
theorem rho_increment_sup_Lp (hd : 2 ≤ d) (hFO : FirstOrderSupLpInput d) (hPS : PairSupMomentsInput d) :
    ∀ R p θ₁ : ℝ, 1 ≤ R → 1 ≤ p → 0 < θ₁ → θ₁ < 1 / 16 →
    ∃ a₀ C : ℝ, 0 < a₀ ∧ ∀ a ∈ Ioc (0 : ℝ) a₀, ∀ ξ ∈ Icc a (2 * a), ∀ η ∈ Icc a (2 * a),
      |ξ - η| ≤ a ^ (1 + 1 / 16 : ℝ) → ∀ D E : DistRd d → ContMetric d,
      IsStrongExpMetric d ξ (distExp d ξ) D → IsStrongExpMetric d η (distExp d η) E →
        (∫⁻ g, supDistLU d R (rho D g).1 (rho E g).1 ^ p ∂(normLGFLaw d) ≤ ENNReal.ofReal (C * a ^ ((1 + θ₁) * p))) ∧
        (∫⁻ g, supDistLU d R (rho D g).1 (rho E g).1 ^ p ∂(pinLaw d 10) ≤ ENNReal.ofReal (C * a ^ ((1 + θ₁) * p))) := by
  intro R p θ₁ hR hp hθ0 hθ1
  have hspec := normLGFLaw_spec_holds d hd
  have := hspec.1
  have hp0 : 0 ≤ p := by linarith
  set M : ℝ := 2 * R with hMdef
  have hM : 1 ≤ M := by linarith
  set s2 : ℝ := Real.sqrt (2 * d) with hs2
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs2pos : 0 < s2 := Real.sqrt_pos.2 (by linarith)
  set κ₁ : ℝ := (2 + M ^ 3) * s2 with hκ₁
  have hκ₁0 : 0 ≤ κ₁ := by positivity
  obtain ⟨a₁, C₁, ha₁, hC₁0, hZ₁⟩ := inc_incZ_moment hd hFO hPS hR hp hκ₁0
  obtain ⟨a₂, C₂, ha₂, hC₂0, hZ₂⟩ := inc_incZ_moment hd hFO hPS hR (q := 2 * p) (by linarith)
    (κ := κ₁ + M ^ 2) (by positivity)
  -- the Gaussian factor `e^{2|U|}`, `U = h₁₀(0)`
  obtain ⟨hG, hG0⟩ := hasGaussianLaw_sphereAvg_normLGFLaw hd (s := 10) (by norm_num)
  set V : ℝ := Var[fun h : DistRd d => sphereAvg h 10 0; normLGFLaw d] with hV
  set Gc : ℝ := 2 * Real.exp (V * (2 * (2 * p)) ^ 2 / 2) with hGc
  have hGc0 : 0 < Gc := by positivity
  have hWmom : ∫⁻ h, ENNReal.ofReal (Real.exp (2 * |sphereAvg h 10 0|)) ^ (2 * p) ∂(normLGFLaw d) ≤
      ENNReal.ofReal Gc := by
    have heq : ∀ h : DistRd d, ENNReal.ofReal (Real.exp (2 * |sphereAvg h 10 0|)) ^ (2 * p) =
        ENNReal.ofReal (Real.exp ((2 * (2 * p)) * |sphereAvg h 10 0|)) := by
      intro h
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by linarith), ← Real.exp_mul]
      congr 2; ring
    simp_rw [heq]
    exact convEnv_lintegral_exp_abs_gauss hG hG0 le_rfl _
  set C : ℝ := C₁ + Gc ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ (2 * p) * C₂) ^ (1 / 2 : ℝ) with hC
  have hC₁C : C₁ ≤ C := by
    have : 0 ≤ Gc ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ (2 * p) * C₂) ^ (1 / 2 : ℝ) := by positivity
    linarith
  refine ⟨min (min a₁ a₂) (min (1 / (4 * s2)) (1 / 2)), C,
    lt_min (lt_min ha₁ ha₂) (lt_min (by positivity) (by norm_num)), ?_⟩
  intro a ha ξ hξ η hη hτ D E hD hE
  have ha0 : 0 < a := ha.1
  have haa₁ : a ≤ a₁ := ha.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have haa₂ : a ≤ a₂ := ha.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have has2 : a ≤ 1 / (4 * s2) := ha.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha12 : a ≤ 1 / 2 := ha.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hξ0 : 0 < ξ := lt_of_lt_of_le ha0 hξ.1
  have hη0 : 0 < η := lt_of_lt_of_le ha0 hη.1
  have h2as : s2 * (2 * a) ≤ 1 / 2 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * s2)).1 has2
    nlinarith
  have hαξ : ξ * distExp d ξ ∈ Icc (1 / 2 : ℝ) 2 :=
    inc_alpha_mem hd hξ0 ((mul_le_mul_of_nonneg_left hξ.2 hs2pos.le).trans h2as)
  have hαη : η * distExp d η ∈ Icc (1 / 2 : ℝ) 2 :=
    inc_alpha_mem hd hη0 ((mul_le_mul_of_nonneg_left hη.2 hs2pos.le).trans h2as)
  set τ : ℝ := |ξ - η| with hτdef
  have hτ0 : 0 ≤ τ := abs_nonneg _
  have hapow0 : 0 ≤ a ^ (1 + 1 / 16 : ℝ) := by positivity
  have hapow1 : a ^ (1 + 1 / 16 : ℝ) ≤ 1 := Real.rpow_le_one ha0.le (by linarith) (by norm_num)
  have hτ1 : τ ≤ 1 := hτ.trans hapow1
  -- the profile allowance
  set K : ℝ := (2 + M ^ 3) * (s2 * τ) with hKdef
  have hK0 : 0 ≤ K := by positivity
  have hKκ : K ≤ κ₁ * a ^ (1 + 1 / 16 : ℝ) := by
    rw [hKdef, hκ₁, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hτ hs2pos.le) (by positivity)
  have hKpt : ∀ x ∈ closedBall (0 : Rd d) R, ∀ y ∈ closedBall (0 : Rd d) R,
      |‖x - y‖ ^ (ξ * distExp d ξ) - ‖x - y‖ ^ (η * distExp d η)| ≤ K := by
    intro x hx y hy
    refine (inc_rpow_sub_le hM (norm_nonneg _) (inc_norm_sub_le hx hy) hαξ hαη).trans ?_
    exact mul_le_mul_of_nonneg_left (inc_alpha_sub hd hξ0 hη0) (by positivity)
  -- exponent comparison
  have hexp : ∀ q : ℝ, 0 ≤ q → a ^ ((1 + 1 / 16) * q) ≤ a ^ ((1 + θ₁) * q) := by
    intro q hq
    exact Real.rpow_le_rpow_of_exponent_ge ha0 (by linarith) (by nlinarith)
  have hαξ0 : 0 ≤ ξ * distExp d ξ := by linarith [hαξ.1]
  have hαη0 : 0 ≤ η * distExp d η := by linarith [hαη.1]
  -- the unit pin
  have hunit : ∫⁻ g, supDistLU d R (rho D g).1 (rho E g).1 ^ p ∂(normLGFLaw d) ≤
      ENNReal.ofReal (C₁ * a ^ ((1 + 1 / 16) * p)) := by
    refine le_trans (lintegral_mono fun g => ENNReal.rpow_le_rpow
      (inc_supDistLU_le hK0 (rho D g).1 (rho E g).1 g hKpt) hp0) ?_
    exact hZ₁ a ⟨ha0, haa₁⟩ ξ hξ η hη hτ D E hD hE hαξ0 hαη0 K hK0 hKκ
  refine ⟨hunit.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · exact mul_le_mul hC₁C (hexp p hp0) (by positivity) (by linarith)
  -- the radius-ten pin
  have hSmeas : Measurable fun g => supDistLU d R (rho D g).1 (rho E g).1 :=
    endpt_measurable_supDistLU (fun q => p2_measurable_contMetric_apply (measurable_rho hD.measurable) q)
      (fun q => p2_measurable_contMetric_apply (measurable_rho hE.measurable) q) R
  rw [pinLaw, lintegral_map (hSmeas.pow_const p) (measurable_pin 10)]
  set Z : DistRd d → ℝ≥0∞ := fun h => incZ ξ η (K + τ * M ^ 2) (rho D h).1 (rho E h).1 h R with hZdef
  set W : DistRd d → ℝ≥0∞ := fun h => ENNReal.ofReal (Real.exp (2 * |sphereAvg h 10 0|)) with hWdef
  have hpt : ∀ᵐ h ∂(normLGFLaw d), supDistLU d R (rho D (pin 10 h)).1 (rho E (pin 10 h)).1 ^ p ≤
      W h ^ p * (2 * Z h) ^ p := by
    filter_upwards [inc_ae_rho_pin hd hD, inc_ae_rho_pin hd hE] with h hDh hEh
    rw [hDh, hEh, ← ENNReal.mul_rpow_of_nonneg _ _ hp0]
    refine ENNReal.rpow_le_rpow ?_ hp0
    obtain ⟨hf1, hf2⟩ := inc_exp_factor (U := sphereAvg h 10 0) hξ0.le
      (by linarith [hξ.2]) hη0.le (by linarith [hη.2])
    exact inc_supDistLU_smul_le hR hK0 (rho D h).1 (rho E h).1 h hKpt hαξ hξ0.le (by linarith [hξ.2]) hτ1
      hf1 (Real.exp_pos _).le hf2
  have hWm : AEMeasurable W (normLGFLaw d) :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (measurable_sphereAvg_left 10 0).abs))).aemeasurable
  have hZm : AEMeasurable (fun h => 2 * Z h) (normLGFLaw d) :=
    (inc_aemeasurable_incZ hd hαξ0 hαη0 hD.measurable hE.measurable R).const_mul 2
  have hZmom : ∫⁻ h, (2 * Z h) ^ (2 * p) ∂(normLGFLaw d) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 * p) * (C₂ * a ^ ((1 + 1 / 16) * (2 * p)))) := by
    have hKτ : K + τ * M ^ 2 ≤ (κ₁ + M ^ 2) * a ^ (1 + 1 / 16 : ℝ) := by
      have : τ * M ^ 2 ≤ M ^ 2 * a ^ (1 + 1 / 16 : ℝ) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hτ (by positivity)
      nlinarith
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ 2 * p)]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top),
      ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]
    gcongr
    exact hZ₂ a ⟨ha0, haa₂⟩ ξ hξ η hη hτ D E hD hE hαξ0 hαη0 _ (by positivity) hKτ
  calc ∫⁻ h, supDistLU d R (rho D (pin 10 h)).1 (rho E (pin 10 h)).1 ^ p ∂(normLGFLaw d)
      ≤ ∫⁻ h, W h ^ p * (2 * Z h) ^ p ∂(normLGFLaw d) := lintegral_mono_ae hpt
    _ ≤ (∫⁻ h, W h ^ (2 * p) ∂(normLGFLaw d)) ^ (1 / 2 : ℝ) *
          (∫⁻ h, (2 * Z h) ^ (2 * p) ∂(normLGFLaw d)) ^ (1 / 2 : ℝ) :=
        GaussianLQG.lintegral_rpow_mul_rpow_le hWm hZm
    _ ≤ (ENNReal.ofReal Gc) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal ((2 : ℝ) ^ (2 * p) * (C₂ * a ^ ((1 + 1 / 16) * (2 * p))))) ^ (1 / 2 : ℝ) := by
        gcongr
    _ = ENNReal.ofReal (Gc ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ (2 * p) * C₂) ^ (1 / 2 : ℝ) *
          a ^ ((1 + 1 / 16) * p)) := by
        have hsq : ((2 : ℝ) ^ (2 * p) * (C₂ * a ^ ((1 + 1 / 16) * (2 * p)))) ^ (1 / 2 : ℝ) =
            ((2 : ℝ) ^ (2 * p) * C₂) ^ (1 / 2 : ℝ) * a ^ ((1 + 1 / 16) * p) := by
          rw [← mul_assoc, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ha0.le]
          congr 2; ring
        rw [ENNReal.ofReal_rpow_of_nonneg hGc0.le (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← ENNReal.ofReal_mul (by positivity), hsq]
        congr 1; ring
    _ ≤ ENNReal.ofReal (C * a ^ ((1 + θ₁) * p)) := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ (hexp p hp0) (by positivity) (by linarith))
        linarith

end SmallParameterAllDim.F
