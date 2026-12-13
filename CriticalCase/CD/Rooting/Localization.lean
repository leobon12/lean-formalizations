import CriticalCase.Chaos.Exact
import CriticalCase.Chaos.Rooting
import CriticalCase.Chaos.KilledPlug
import CriticalCase.Chaos.BarrierPlug
import CriticalCase.CD.Rooting.RootedTopology
import CriticalCase.CD.Deficit.JX
import CriticalCase.CD.Deficit.VisitsPlug
import CriticalCase.CD.Radial.Lemma71
import ConformalDimension.Rooting.Localization

/-!
# Packet ROOT: localization, rooted `J`, barrier localization, rooted density comparison (CD l. 1199–1215)

Source: CD §7.3, proof of Proposition 7.2, l. 1197–1207 (`source/conformal-dimension-2026-11-23.txt`); blueprint
`blueprint/CD-C.md` §5.3. Notation: `γ = γ_c = √(2d)`, `H_t(x) = bandField P W t x`, `J_X(x) = ∫_0^∞ e^{ξ(H_t(x) − γt)} dt`
(`ConformalDimension.Chaos.jX`), `E_L(K)` the barrier event (`MinkowskiContent.Chaos.barrier`), `Q_L` the barrier law
(`CriticalCase.Prob.IsQL`), `rootBand` the rooted band (CH-ROOT).

* **`lintegral_barrier_le_root`** (ROOT headline, unconditional): barrier localization plus the rooting identity (7.5):
  `E[1_{E_L(K)} ∫_K Ψ(x, H, U) dM] ≤ L ∫_K E_{P⊗Q_L}[Ψ(x, rooted band, U)] dx`.
  The proof uses CH-NU (`exists_barrierLimit`), CH-EX's fixed-`K` restriction identity (`ae_restrict_eq_of_mem_barrier`)
  and CH-ROOT's `lintegral_rooting_crit_of` with CH-NU plugged in (the CH-ROOT GCR about `2 ≤ d` is moot here: the ROOT
  headline has `hd`).
* Node `cd.prop.7.2#barrier-localization`: `ae_eventually_barrier_restrict_eq`.
* Node `cd.prop.7.2#rooted-J`: `integral_rootBand_self_eq`, `jX_rootBand_eq`, `rootedJ_mem_Icc_iff`.
* Node `cd.prop.7.2#localization`: `locSetCrit`, `locVecCrit`, `ae_exists_locSetCrit`, `measurableSet_locEventCrit`.
* Node `cd.prop.7.2#rooted-density-comparison` (conditional on R3d's headline, plan rule D-6):
  `lintegral_loc_le_critLaw_of`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric ProbabilityTheory
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.CD.Rooting

open ConformalDimension HigherDimLQGMetric CriticalCase.CD.Radial
open ConformalDimension.Chaos (bandField hbar jX)
open ConformalDimension.Radial (envSpace jInt IsDilationInvariant)

variable {d : ℕ}

/-- `γ_c = √(2d) > 0` for `d ≥ 2`. -/
theorem gammaCrit_pos (hd : 2 ≤ d) : 0 < Real.sqrt (2 * d) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact Real.sqrt_pos.2 (by linarith)

/-- `γ_c² = 2d`. -/
theorem gammaCrit_sq (d : ℕ) : Real.sqrt (2 * d) ^ 2 = 2 * d :=
  Real.sq_sqrt (by positivity)

/-! ### The ROOT headline -/

section Headline

variable [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

set_option linter.unusedVariables false in
/-- **ROOT headline** (barrier localization + the rooting inequality; CD l. 1199–1205, (7.5)): on the barrier event
`E_L(K)` the critical measure `M` equals the barrier limit `Z^L` on `K` (CH-EX), and the rooting identity (7.5) (CH-ROOT)
turns `E ∫_K Ψ dZ^L` into `L ∫_K E_{P⊗Q_L}[Ψ(rooted)] dx`; the barrier indicator is discarded after applying (7.5).
Delivered at `Ω : Type` (ruling CR17). The binder `hMm` of the plan headline is kept verbatim but not needed: CH-EX's
restriction identity holds for every a.s. family of critical limits. -/
theorem lintegral_barrier_le_root [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W)
    {M : Ω → Measure (Rd d)} (hMm : Measurable M)
    (hM : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P W ω) (M ω))
    {L : ℝ} (hL : 0 < L) {K : Set (Rd d)} (hK : IsCompact K) {Q : Measure C(ℝ≥0, ℝ)}
    (hQ : CriticalCase.Prob.IsQL L Q)
    {𝒰 : Type*} [MeasurableSpace 𝒰] {U : Ω → 𝒰} (hU : Measurable U)
    (hUind : ProbabilityTheory.Indep (MeasurableSpace.comap U inferInstance)
      (⨆ p : ℝ × Rd d, MeasurableSpace.comap (bandField P W p.1 p.2) inferInstance) P)
    {Ψ : Rd d → (ℝ × Rd d → ℝ) → 𝒰 → ℝ≥0∞}
    (hΨ : Measurable fun p : Rd d × (ℝ × Rd d → ℝ) × 𝒰 => Ψ p.1 p.2.1 p.2.2) :
    ∫⁻ ω in MinkowskiContent.Chaos.barrier P W (Real.sqrt (2 * d)) L K,
        ∫⁻ x in K, Ψ x (fun p => bandField P W p.1 p.2 ω) (U ω) ∂(M ω) ∂P ≤
      ENNReal.ofReal L * ∫⁻ x in K, ∫⁻ b, ∫⁻ ω,
        Ψ x (fun p => CriticalCase.Chaos.rootBand (Real.sqrt (2 * d)) x (CriticalCase.Chaos.bandPathFun P W ω)
          (fun u => b u.toNNReal) p.1 p.2) (U ω) ∂P ∂Q ∂volume := by
  have hγ := gammaCrit_pos hd
  have hγd := gammaCrit_sq d
  obtain ⟨ν, hνm, hν, -⟩ := CriticalCase.Chaos.exists_barrierLimit hd hγ hγd hW hL
  have hνM : Measurable ν := Measure.measurable_of_measurable_coe ν hνm
  have hres := CriticalCase.Chaos.ae_restrict_eq_of_mem_barrier hd hγ hγd hW hM hL hν hK
  have hKm : MeasurableSet K := hK.measurableSet
  -- the functional cut off to roots in `K`
  set Φ : Rd d → (ℝ × Rd d → ℝ) → 𝒰 → ℝ≥0∞ := fun x f u =>
    (K ×ˢ (univ : Set ((ℝ × Rd d → ℝ) × 𝒰))).indicator (fun p => Ψ p.1 p.2.1 p.2.2) (x, f, u) with hΦdef
  have hΦ : Measurable fun p : Rd d × (ℝ × Rd d → ℝ) × 𝒰 => Φ p.1 p.2.1 p.2.2 :=
    hΨ.indicator (hKm.prod MeasurableSet.univ)
  have hΦK : ∀ x f u, Φ x f u = K.indicator (fun y => Ψ y f u) x := by
    intro x f u
    simp only [hΦdef]
    by_cases hx : x ∈ K
    · rw [indicator_of_mem (show (x, f, u) ∈ K ×ˢ (univ : Set ((ℝ × Rd d → ℝ) × 𝒰)) from
        mk_mem_prod hx (mem_univ _)), indicator_of_mem hx]
    · rw [indicator_of_notMem (show (x, f, u) ∉ K ×ˢ (univ : Set ((ℝ × Rd d → ℝ) × 𝒰)) from
        fun h => hx (mem_prod.1 h).1), indicator_of_notMem hx]
  have hroot := CriticalCase.Chaos.lintegral_rooting_crit_of CriticalCase.Chaos.exists_barrierLimit hd hW hγ hγd hL
    hνM hν hQ hU hUind hΦ
  calc ∫⁻ ω in MinkowskiContent.Chaos.barrier P W (Real.sqrt (2 * d)) L K,
        ∫⁻ x in K, Ψ x (fun p => bandField P W p.1 p.2 ω) (U ω) ∂(M ω) ∂P
      = ∫⁻ ω in MinkowskiContent.Chaos.barrier P W (Real.sqrt (2 * d)) L K,
          ∫⁻ x in K, Ψ x (fun p => bandField P W p.1 p.2 ω) (U ω) ∂(ν ω) ∂P := by
        refine setLIntegral_congr_fun_ae (CriticalCase.Chaos.measurableSet_barrier _ _ hK) ?_
        filter_upwards [hres] with ω hω hb
        rw [hω hb]
    _ ≤ ∫⁻ ω, ∫⁻ x in K, Ψ x (fun p => bandField P W p.1 p.2 ω) (U ω) ∂(ν ω) ∂P :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ ω, ∫⁻ x, Φ x (fun p => bandField P W p.1 p.2 ω) (U ω) ∂(ν ω) ∂P := by
        refine lintegral_congr fun ω => ?_
        simp_rw [hΦK]
        rw [lintegral_indicator hKm]
    _ = ENNReal.ofReal L * ∫⁻ x, ∫⁻ b, ∫⁻ ω,
          Φ x (fun p => CriticalCase.Chaos.rootBand (Real.sqrt (2 * d)) x (CriticalCase.Chaos.bandPathFun P W ω)
            (fun u => b u.toNNReal) p.1 p.2) (U ω) ∂P ∂Q ∂volume := hroot
    _ = ENNReal.ofReal L * ∫⁻ x in K, ∫⁻ b, ∫⁻ ω,
          Ψ x (fun p => CriticalCase.Chaos.rootBand (Real.sqrt (2 * d)) x (CriticalCase.Chaos.bandPathFun P W ω)
            (fun u => b u.toNNReal) p.1 p.2) (U ω) ∂P ∂Q ∂volume := by
        congr 1
        rw [← lintegral_indicator hKm]
        refine lintegral_congr fun x => ?_
        by_cases hx : x ∈ K
        · simp only [hΦK, indicator_of_mem hx]
        · simp only [hΦK, indicator_of_notMem hx, lintegral_zero]

end Headline

/-! ### Node `cd.prop.7.2#barrier-localization` -/

section BarrierLoc

variable [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **Node `cd.prop.7.2#barrier-localization`** (contract `cd.prop.7.2#barrier-localization@crit-1`; CD l. 1202–1204):
almost surely, for every compact `K`, for every sufficiently large integer `L` the barrier `L` is never hit on `K`
(`L + γ_c t − H_t(x) > 0` for all `x ∈ K`, `t ≥ 0`, i.e. `ω ∈ E_L(K)`), and on that event `Z^L = µ_X` on `K`
(`M|_K = Z^L|_K`), for every family `M` of critical limits and every family `Z^L` of barrier limits at the integer
levels `L ≥ 1`. The uniform deficit supremum enters through BAR's `ae_forall_compact_barrier` (every compact lies under
some integer barrier); the identification is CH-EXACT (`ae_forall_restrict_eq_of_mem_barrier`). -/
theorem ae_eventually_barrier_restrict_eq [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W)
    {M : Ω → Measure (Rd d)}
    (hM : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P W ω) (M ω))
    {Z : ℕ → Ω → Measure (Rd d)}
    (hZ : ∀ L : ℕ, 0 < L → ∀ᵐ ω ∂P,
      CriticalCase.Chaos.IsBarrierLimit d (Real.sqrt (2 * d)) L (CriticalCase.Chaos.bandPathFun P W ω) (Z L ω)) :
    ∀ᵐ ω ∂P, ∀ K : Set (Rd d), IsCompact K → ∀ᶠ L : ℕ in atTop,
      ω ∈ MinkowskiContent.Chaos.barrier P W (Real.sqrt (2 * d)) L K ∧
      (∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → 0 < (L : ℝ) + Real.sqrt (2 * d) * t - bandField P W t x ω) ∧
      (M ω).restrict K = (Z L ω).restrict K := by
  have hγ := gammaCrit_pos hd
  have hγd := gammaCrit_sq d
  have hall : ∀ᵐ ω ∂P, ∀ L : ℕ, 0 < L → ∀ K : Set (Rd d), IsCompact K →
      ω ∈ MinkowskiContent.Chaos.barrier P W (Real.sqrt (2 * d)) L K → (M ω).restrict K = (Z L ω).restrict K := by
    refine ae_all_iff.2 fun L => ?_
    by_cases hL : 0 < L
    · filter_upwards [CriticalCase.Chaos.ae_forall_restrict_eq_of_mem_barrier hd hW hγ hγd hM
        (Nat.cast_pos.2 hL) (hZ L hL)] with ω hω _ using hω
    · exact Eventually.of_forall fun ω h => absurd h hL
  filter_upwards [hall, CriticalCase.Chaos.ae_forall_compact_barrier hγ hγd hW] with ω hω hbar K hK
  obtain ⟨a, ha⟩ := hbar K hK
  filter_upwards [eventually_ge_atTop (max a 1)] with L hL
  have haL : (a : ℝ) ≤ L := by exact_mod_cast (le_max_left a 1).trans hL
  have hLb : ω ∈ MinkowskiContent.Chaos.barrier P W (Real.sqrt (2 * d)) L K :=
    MinkowskiContent.Chaos.barrier_mono haL subset_rfl ha
  have hL0 : 0 < L := lt_of_lt_of_le one_pos ((le_max_right a 1).trans hL)
  exact ⟨hLb, fun x hx t ht => hLb x hx t ht, hω L hL0 K hK hLb⟩

end BarrierLoc

/-! ### Node `cd.prop.7.2#rooted-J` -/

section RootedJ

/-- **The rooted inward integral is exact** (deterministic form): at the root, the rooted band path is `γ_c t + X_t`
for `t > 0` (ROOT-A's `rootBand_self_of_pos`), so `∫_0^∞ e^{ξ(rootBand_t(x) − γ_c t)} dt = ∫_0^∞ e^{ξ X_t} dt`, for every
band `F` and every path `X`. The value at `t = 0` (the kink of CR18) does not matter: `{0}` is null. -/
theorem integral_rootBand_self_eq (ξ : ℝ) (x : Rd d) (F : ℝ → Rd d → ℝ) (X : ℝ → ℝ) :
    ∫ t in Ioi (0 : ℝ),
        Real.exp (ξ * (CriticalCase.Chaos.rootBand (Real.sqrt (2 * d)) x F X t x - Real.sqrt (2 * d) * t)) =
      ∫ t in Ioi (0 : ℝ), Real.exp (ξ * X t) := by
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [rootBand_self_of_pos _ x F X ht, add_sub_cancel_left]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Node `cd.prop.7.2#rooted-J`** (contract `cd.prop.7.2#rooted-J@crit-1`; CD l. 1200–1201): under the rooted identity
the functional `J_X(x) = ∫_0^∞ e^{ξ(H_t(x) − γ_c t)} dt` (`jX`), evaluated at the rooted band at `x` (with inward path
`X ∼ Q_L`), is exactly the canonical inward integral `J = ∫_0^∞ e^{ξ X_t} dt` of Lemma 7.1
(`CriticalCase.CD.Radial.Lemma71.realJ`). This holds for every root `x` and every sample `q = (ω, X)`, not only for
Lebesgue-a.e. `x` under the rooted law. -/
theorem jX_rootBand_eq (P : Measure Ω) (W : WN d → Ω → ℝ) (ξ : ℝ) (x : Rd d) (q : Ω × C(ℝ≥0, ℝ)) :
    jX (fun t y (q : Ω × C(ℝ≥0, ℝ)) => CriticalCase.Chaos.rootBand (Real.sqrt (2 * d)) x
        (CriticalCase.Chaos.bandPathFun P W q.1) (fun u => q.2 u.toNNReal) t y) ξ (Real.sqrt (2 * d)) x q =
      Lemma71.realJ ξ q.2 :=
  integral_rootBand_self_eq ξ x _ _

/-- **Node `cd.prop.7.2#rooted-J`, localization form**: `J_X(x) ∈ [T⁻¹, T]` at the rooted band iff the canonical inward
integral `J` of the inward path lies in `[T⁻¹, T]` ("thus `J ∈ [T⁻¹, T]` on the rooted localization", CD l. 1201). -/
theorem rootedJ_mem_Icc_iff (P : Measure Ω) (W : WN d → Ω → ℝ) (ξ : ℝ) (T : ℝ) (x : Rd d) (q : Ω × C(ℝ≥0, ℝ)) :
    jX (fun t y (q : Ω × C(ℝ≥0, ℝ)) => CriticalCase.Chaos.rootBand (Real.sqrt (2 * d)) x
        (CriticalCase.Chaos.bandPathFun P W q.1) (fun u => q.2 u.toNNReal) t y) ξ (Real.sqrt (2 * d)) x q ∈
        Icc T⁻¹ T ↔ Lemma71.realJ ξ q.2 ∈ Icc T⁻¹ T := by
  rw [jX_rootBand_eq]

end RootedJ

/-! ### Node `cd.prop.7.2#localization` -/

section Loc

/-- **The localization set by `T`** (CD l. 1197–1200; twin of `ConformalDimension.Rooting.locSet`), as a Borel set of
the vector `(J, c, g, e)` of the localized quantities: `J ∈ [T⁻¹, T]` (so `J ≤ T` and `J⁻¹ ≤ T`), `|c| ≤ T`, `|g| ≤ T`
and escape distance `e ≥ T⁻¹`. -/
def locSetCrit (T : ℕ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {v | v.1 ∈ Icc ((T : ℝ)⁻¹) T ∧ |v.2.1| ≤ T ∧ |v.2.2.1| ≤ T ∧ (T : ℝ)⁻¹ ≤ v.2.2.2}

theorem measurableSet_locSetCrit (T : ℕ) : MeasurableSet (locSetCrit T) := by
  have h1 : MeasurableSet {v : ℝ × ℝ × ℝ × ℝ | v.1 ∈ Icc ((T : ℝ)⁻¹) T} := measurable_fst measurableSet_Icc
  have h2 : MeasurableSet {v : ℝ × ℝ × ℝ × ℝ | |v.2.1| ≤ T} :=
    measurableSet_le measurable_snd.fst.abs measurable_const
  have h3 : MeasurableSet {v : ℝ × ℝ × ℝ × ℝ | |v.2.2.1| ≤ T} :=
    measurableSet_le measurable_snd.snd.fst.abs measurable_const
  have h4 : MeasurableSet {v : ℝ × ℝ × ℝ × ℝ | (T : ℝ)⁻¹ ≤ v.2.2.2} :=
    measurableSet_le measurable_const measurable_snd.snd.snd
  exact h1.inter (h2.inter (h3.inter h4))

variable [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- The unrooted localized vector at the root `x`: `(J_X(x), c_x, g(x), D_h(x, ∂B^E_ρ(x)))`, with `h = h̄` and
`D_h(x, ∂B^E_ρ(x)) = ConformalDimension.Rooting.sphDist (D (h̄ ω)) x ρ`. The random functions `c` (the constant
`c_x = f_x(0)` of (7.7)) and `g` (the smooth part of `h = X + g`) are those of packet RID; here they are arbitrary. -/
def locVecCrit (P : Measure Ω) (W : WN d → Ω → ℝ) (D : DistRd d → ContMetric d) (ξ ρ : ℝ)
    (c g : Ω → Rd d → ℝ) (ω : Ω) (x : Rd d) : ℝ × ℝ × ℝ × ℝ :=
  (jX (bandField P W) ξ (Real.sqrt (2 * d)) x ω, c ω x, g ω x,
    ConformalDimension.Rooting.sphDist (D (hbar P W ω)) x ρ)

/-- **Node `cd.prop.7.2#localization`** (contract `cd.prop.7.2#localization@crit-1`; CD l. 1197–1200): almost surely,
for every compact set `K` of roots and every radius `ρ > 0` (in particular `ρ = 1/N₀`), there is an integer `T ≥ 1` with
`J_X(x), J_X(x)⁻¹, |c_x|, |g(x)| ≤ T` and `D_h(x, ∂B^E_ρ(x)) ≥ T⁻¹` for all `x ∈ K`. Here `J_X` is finite, positive and
continuous by (6.12) (SUM's `Deficit.ae_jX_crit_of` with the landed OSC and VIS headlines), and `c`, `g` are any random
functions that are almost surely continuous (for RID's `c_x` and `g`: (7.7) and the field split); `D` is any metric
assignment (the escape distance of a continuous metric is continuous and positive). `T` depends on the sample, `K`, `ρ`. -/
theorem ae_exists_locSetCrit [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W)
    (D : DistRd d → ContMetric d) {ξ : ℝ} (hξ : 0 < ξ) {c g : Ω → Rd d → ℝ}
    (hc : ∀ᵐ ω ∂P, Continuous (c ω)) (hg : ∀ᵐ ω ∂P, Continuous (g ω)) :
    ∀ᵐ ω ∂P, ∀ K : Set (Rd d), IsCompact K → ∀ ρ : ℝ, 0 < ρ → ∃ T : ℕ, 0 < T ∧
      ∀ x ∈ K, locVecCrit P W D ξ ρ c g ω x ∈ locSetCrit T := by
  have hJ := Deficit.ae_jX_crit_of (fun hd hW => Deficit.ae_eventually_oscCol_le hd hW)
    (fun hd hW => Deficit.ae_eventually_card_visits_le hd hW) hd hW hξ
  filter_upwards [hJ, hc, hg] with ω hω hcω hgω K hK ρ hρ
  obtain ⟨-, -, -, -, hb⟩ := hω
  obtain ⟨A, B, hA, hAB⟩ := hb K hK
  obtain ⟨Cc, hCc⟩ := hK.exists_bound_of_continuousOn hcω.continuousOn
  obtain ⟨Cg, hCg⟩ := hK.exists_bound_of_continuousOn hgω.continuousOn
  -- a positive lower bound of the escape distance on `K`
  obtain ⟨m, hm, hmK⟩ : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ K,
      m ≤ ConformalDimension.Rooting.sphDist (D (hbar P W ω)) x ρ := by
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · exact ⟨1, one_pos, fun x hx => by rw [hKe] at hx; exact absurd hx (notMem_empty x)⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hKne
        (ConformalDimension.Rooting.continuous_sphDist_right (D (hbar P W ω)) ρ).continuousOn
      exact ⟨ConformalDimension.Rooting.sphDist (D (hbar P W ω)) x₀ ρ,
        ConformalDimension.Rooting.sphDist_pos _ _ hρ, fun x hx => hmin hx⟩
  obtain ⟨T, hT⟩ := exists_nat_gt (max (max A⁻¹ B) (max (max Cc Cg) m⁻¹))
  have hT0 : (0 : ℝ) < T := lt_of_le_of_lt (le_max_of_le_left (le_max_of_le_left (inv_pos.2 hA).le)) hT
  refine ⟨T, by exact_mod_cast hT0, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hAB x hx
  have hA' : A⁻¹ < T := lt_of_le_of_lt (le_max_of_le_left (le_max_left _ _)) hT
  have hB' : B < T := lt_of_le_of_lt (le_max_of_le_left (le_max_right _ _)) hT
  have hCc' : Cc < T := lt_of_le_of_lt (le_max_of_le_right (le_max_of_le_left (le_max_left _ _))) hT
  have hCg' : Cg < T := lt_of_le_of_lt (le_max_of_le_right (le_max_of_le_left (le_max_right _ _))) hT
  have hm' : m⁻¹ < T := lt_of_le_of_lt (le_max_of_le_right (le_max_right _ _)) hT
  refine ⟨⟨?_, h2.trans hB'.le⟩, ?_, ?_, ?_⟩
  · calc (T : ℝ)⁻¹ ≤ A := by rw [inv_le_comm₀ hT0 hA]; exact hA'.le
      _ ≤ _ := h1
  · have := hCc x hx
    rw [Real.norm_eq_abs] at this
    exact this.trans hCc'.le
  · have := hCg x hx
    rw [Real.norm_eq_abs] at this
    exact this.trans hCg'.le
  · calc (T : ℝ)⁻¹ ≤ m := by rw [inv_le_comm₀ hT0 hm]; exact hm'.le
      _ ≤ _ := hmK x hx

/-- **The localization by `T` is an event** (node `cd.prop.7.2#localization`, last clause): `{(ω, x) : the localized
vector lies in locSetCrit T}` is jointly measurable, for a measurable metric assignment `D` and jointly measurable `c`,
`g`. -/
theorem measurableSet_locEventCrit (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {D : DistRd d → ContMetric d}
    (hD : Measurable D) (ξ ρ : ℝ) {c g : Ω → Rd d → ℝ} (hc : Measurable fun p : Ω × Rd d => c p.1 p.2)
    (hg : Measurable fun p : Ω × Rd d => g p.1 p.2) (T : ℕ) :
    MeasurableSet {p : Ω × Rd d | locVecCrit P W D ξ ρ c g p.1 p.2 ∈ locSetCrit T} := by
  have hJ : Measurable fun p : Ω × Rd d => jX (bandField P W) ξ (Real.sqrt (2 * d)) p.2 p.1 := by
    have h := ConformalDimension.Chaos.measurable_jX (ConformalDimension.Chaos.isBandField_bandField hW) ξ
      (Real.sqrt (2 * d))
    exact h
  have hS : Measurable fun p : Ω × Rd d => ConformalDimension.Rooting.sphDist (D (hbar P W p.1)) p.2 ρ := by
    have hh : Measurable (hbar P W) := (ConformalDimension.Chaos.isNormalizedLGF_hbar hd hW).1.measurable
    have hin : Measurable fun p : Ω × Rd d => (hbar P W p.1, p.2) :=
      (hh.comp measurable_fst).prodMk measurable_snd
    have h2 := ConformalDimension.Rooting.measurable_sphDist_comp hD ρ
    have h3 := h2.comp hin
    exact h3
  have hv : Measurable fun p : Ω × Rd d => locVecCrit P W D ξ ρ c g p.1 p.2 :=
    hJ.prodMk (hc.prodMk (hg.prodMk hS))
  exact hv (measurableSet_locSetCrit T)

end Loc

/-! ### Node `cd.prop.7.2#rooted-density-comparison` (conditional on R3d, plan rule D-6) -/

section Comparison

variable [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **Node `cd.prop.7.2#rooted-density-comparison`**, conditional on R3d's plan headline `hR3d`
(`CriticalCase.CD.Radial.exists_isQL_barrierEnvLaw_le`, copied verbatim as a `Prop`-valued binder; plan rule D-6, closes
nothing) (contract `cd.prop.7.2#rooted-density-comparison@crit-1`; CD l. 1204–1207).

Fix `ξ > 0`, a dilation-invariant residual law `μG`, a barrier index `L > 0`, a compact `K` and a bound `T > 0`. There is a
finite constant `C = C_{K,L,T}` (independent of the functionals) such that: for the barrier law `Q = Q_L`, every outer
noise `U` independent of the band, every environment map `S x : Ω × C(ℝ≥0, ℝ) → envSpace d` of the rooted samples with
law `barrierEnvLaw d Q μG` (RID's `exists_rootEnvSample` provides one with `μG = residualLaw d`), every functional `Φ ≥ 0`
of the root and the environment, every band functional `Ψ` whose ROOTED value is dominated by the localized
environment functional `1{J ≤ T} Φ_x` (the canonical inward integral `J = jInt ξ (S x q) 0`; this is where node
`#rooted-J` enters), and every random density exponent `g` (`µ_h = e^{γ_c g} µ_X`, node `#field-split`):
`E[1_{E_L(K)} ∫_K 1{|g(x)| ≤ T} Ψ(x, H, U) e^{γ_c g(x)} dµ_X] ≤ C sup_{x ∈ K} E_*[Φ_x]`.
The barrier event is discarded after (7.5) (`lintegral_barrier_le_root`), (7.3) bounds `L E_{Q_L}[1{J ≤ T} Φ_x]` by a
constant times `E_*[Φ_x]` (`hR3d`), and `|g(x)| ≤ T` bounds the density by `e^{γ_c T}`; no first moment of the
untruncated critical measure is used. -/
theorem lintegral_loc_le_critLaw_of
    (hR3d : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ {L : ℝ}, 0 < L →
        ∃ Q : Measure C(ℝ≥0, ℝ), CriticalCase.Prob.IsQL L Q ∧ ∀ T : ℝ, 0 < T → ∃ C : ℝ,
          ∀ Φ : envSpace d → ℝ≥0∞, Measurable Φ →
            ENNReal.ofReal L * ∫⁻ ω, (Iic T).indicator (1 : ℝ → ℝ≥0∞) (jInt ξ ω 0) * Φ ω ∂(barrierEnvLaw d Q μG) ≤
              ENNReal.ofReal C * ∫⁻ ω, Φ ω ∂(critLaw d ξ μG))
    [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W)
    {M : Ω → Measure (Rd d)} (hMm : Measurable M)
    (hM : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P W ω) (M ω))
    {ξ : ℝ} (hξ : 0 < ξ) {μG : Measure (DistRd d)} [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG)
    {L : ℝ} (hL : 0 < L) {K : Set (Rd d)} (hK : IsCompact K) {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Q : Measure C(ℝ≥0, ℝ)}, CriticalCase.Prob.IsQL L Q →
      ∀ {𝒰 : Type*} [MeasurableSpace 𝒰] {U : Ω → 𝒰}, Measurable U →
      ProbabilityTheory.Indep (MeasurableSpace.comap U inferInstance)
        (⨆ p : ℝ × Rd d, MeasurableSpace.comap (bandField P W p.1 p.2) inferInstance) P →
      ∀ S : Rd d → Ω × C(ℝ≥0, ℝ) → envSpace d, Measurable (Function.uncurry S) →
      (∀ x ∈ K, (P.prod Q).map (S x) = barrierEnvLaw d Q μG) →
      ∀ Φ : Rd d → envSpace d → ℝ≥0∞, Measurable (Function.uncurry Φ) →
      ∀ Ψ : Rd d → (ℝ × Rd d → ℝ) → 𝒰 → ℝ≥0∞,
        Measurable (fun p : Rd d × (ℝ × Rd d → ℝ) × 𝒰 => Ψ p.1 p.2.1 p.2.2) →
      (∀ x ∈ K, ∀ᵐ q ∂(P.prod Q),
        Ψ x (fun p => CriticalCase.Chaos.rootBand (Real.sqrt (2 * d)) x (CriticalCase.Chaos.bandPathFun P W q.1)
          (fun u => q.2 u.toNNReal) p.1 p.2) (U q.1) ≤
          (Iic T).indicator (1 : ℝ → ℝ≥0∞) (jInt ξ (S x q) 0) * Φ x (S x q)) →
      ∀ g : Ω → Rd d → ℝ, (∀ ω, Measurable (g ω)) →
        ∫⁻ ω in MinkowskiContent.Chaos.barrier P W (Real.sqrt (2 * d)) L K,
            ∫⁻ x in K, {y | |g ω y| ≤ T}.indicator (fun x => Ψ x (fun p => bandField P W p.1 p.2 ω) (U ω)) x
              ∂((M ω).withDensity fun x => ENNReal.ofReal (Real.exp (Real.sqrt (2 * d) * g ω x))) ∂P ≤
          ENNReal.ofReal C * ⨆ x ∈ K, ∫⁻ e, Φ x e ∂(critLaw d ξ μG) := by
  set γ := Real.sqrt (2 * d) with hγdef
  have hγ : 0 < γ := gammaCrit_pos hd
  have hKm : MeasurableSet K := hK.measurableSet
  have hKfin : volume K < ⊤ := hK.measure_lt_top
  obtain ⟨Q₀, hQ₀, hC⟩ := hR3d (d := d) hξ hG hL
  obtain ⟨C₁, hC₁⟩ := hC T hT
  refine ⟨Real.exp (γ * T) * (max C₁ 0 * (volume K).toReal), by positivity, ?_⟩
  intro Q hQ 𝒰 _ U hU hUind S hSm hSlaw Φ hΦ Ψ hΨ hdom g hg
  have hQQ₀ : Q = Q₀ := hQ.unique hQ₀
  subst hQQ₀
  have : IsProbabilityMeasure Q := hQ.1
  set E : ℝ≥0∞ := ⨆ x ∈ K, ∫⁻ e, Φ x e ∂(critLaw d ξ μG) with hEdef
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (γ * T)) with hcdef
  -- Step 1: the density bound `1{|g| ≤ T} e^{γ g} ≤ e^{γ T}`, for every sample
  have hstep1 : ∀ ω, ∫⁻ x in K, {y | |g ω y| ≤ T}.indicator
        (fun x => Ψ x (fun p => bandField P W p.1 p.2 ω) (U ω)) x
        ∂((M ω).withDensity fun x => ENNReal.ofReal (Real.exp (γ * g ω x))) ≤
      c * ∫⁻ x in K, Ψ x (fun p => bandField P W p.1 p.2 ω) (U ω) ∂(M ω) := by
    intro ω
    have hρm : Measurable fun x => ENNReal.ofReal (Real.exp (γ * g ω x)) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul (hg ω)))
    rw [restrict_withDensity hKm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (lintegral_withDensity_le_lintegral_mul _ hρm _).trans (lintegral_mono fun x => ?_)
    simp only [Pi.mul_apply]
    by_cases hx : x ∈ {y | |g ω y| ≤ T}
    · rw [indicator_of_mem hx]
      gcongr
      exact (le_abs_self _).trans hx
    · rw [indicator_of_notMem hx, mul_zero]
      exact bot_le
  -- Step 2: (7.5) through the headline
  have hΨ' : Measurable fun p : Rd d × (ℝ × Rd d → ℝ) × 𝒰 => Ψ p.1 p.2.1 p.2.2 := hΨ
  have hroot := lintegral_barrier_le_root hd hW hMm hM hL hK hQ hU hUind hΨ'
  -- Step 3: for each root `x ∈ K`, Tonelli, the law of `S x` and (7.3)
  have hstep3 : ∀ x ∈ K, ENNReal.ofReal L * ∫⁻ b, ∫⁻ ω,
        Ψ x (fun p => CriticalCase.Chaos.rootBand γ x (CriticalCase.Chaos.bandPathFun P W ω)
          (fun u => b u.toNNReal) p.1 p.2) (U ω) ∂P ∂Q ≤
      ENNReal.ofReal C₁ * ∫⁻ e, Φ x e ∂(critLaw d ξ μG) := by
    intro x hx
    have hSx : Measurable (S x) := hSm.comp (measurable_const.prodMk measurable_id)
    have hΦx : Measurable (Φ x) := hΦ.comp (measurable_const.prodMk measurable_id)
    set G : envSpace d → ℝ≥0∞ := fun e => (Iic T).indicator (1 : ℝ → ℝ≥0∞) (jInt ξ e 0) * Φ x e with hGdef
    have hGm : Measurable G :=
      ((measurable_const.indicator measurableSet_Iic).comp (ConformalDimension.Radial.measurable_jInt ξ 0)).mul hΦx
    have hae : ∀ᵐ b ∂Q, ∀ᵐ ω ∂P,
        Ψ x (fun p => CriticalCase.Chaos.rootBand γ x (CriticalCase.Chaos.bandPathFun P W ω)
          (fun u => b u.toNNReal) p.1 p.2) (U ω) ≤ G (S x (ω, b)) := by
      have h1 := (Measure.measurePreserving_swap (μ := Q) (ν := P)).quasiMeasurePreserving.ae (hdom x hx)
      exact Measure.ae_ae_of_ae_prod h1
    calc ENNReal.ofReal L * ∫⁻ b, ∫⁻ ω,
          Ψ x (fun p => CriticalCase.Chaos.rootBand γ x (CriticalCase.Chaos.bandPathFun P W ω)
            (fun u => b u.toNNReal) p.1 p.2) (U ω) ∂P ∂Q
        ≤ ENNReal.ofReal L * ∫⁻ b, ∫⁻ ω, G (S x (ω, b)) ∂P ∂Q := by
          gcongr ENNReal.ofReal L * ?_
          refine lintegral_mono_ae ?_
          filter_upwards [hae] with b hb using lintegral_mono_ae hb
      _ = ENNReal.ofReal L * ∫⁻ q, G (S x q) ∂(P.prod Q) := by
          rw [lintegral_prod_symm (fun q => G (S x q)) (hGm.comp hSx).aemeasurable]
      _ = ENNReal.ofReal L * ∫⁻ e, G e ∂(barrierEnvLaw d Q μG) := by
          rw [← hSlaw x hx, lintegral_map hGm hSx]
      _ ≤ ENNReal.ofReal C₁ * ∫⁻ e, Φ x e ∂(critLaw d ξ μG) := hC₁ (Φ x) hΦx
  -- Assembly
  calc ∫⁻ ω in MinkowskiContent.Chaos.barrier P W γ L K,
        ∫⁻ x in K, {y | |g ω y| ≤ T}.indicator (fun x => Ψ x (fun p => bandField P W p.1 p.2 ω) (U ω)) x
          ∂((M ω).withDensity fun x => ENNReal.ofReal (Real.exp (γ * g ω x))) ∂P
      ≤ ∫⁻ ω in MinkowskiContent.Chaos.barrier P W γ L K,
          c * ∫⁻ x in K, Ψ x (fun p => bandField P W p.1 p.2 ω) (U ω) ∂(M ω) ∂P :=
        lintegral_mono fun ω => hstep1 ω
    _ = c * ∫⁻ ω in MinkowskiContent.Chaos.barrier P W γ L K,
          ∫⁻ x in K, Ψ x (fun p => bandField P W p.1 p.2 ω) (U ω) ∂(M ω) ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ c * (ENNReal.ofReal L * ∫⁻ x in K, ∫⁻ b, ∫⁻ ω,
          Ψ x (fun p => CriticalCase.Chaos.rootBand γ x (CriticalCase.Chaos.bandPathFun P W ω)
            (fun u => b u.toNNReal) p.1 p.2) (U ω) ∂P ∂Q ∂volume) := by
        gcongr
    _ = c * ∫⁻ x in K, ENNReal.ofReal L * ∫⁻ b, ∫⁻ ω,
          Ψ x (fun p => CriticalCase.Chaos.rootBand γ x (CriticalCase.Chaos.bandPathFun P W ω)
            (fun u => b u.toNNReal) p.1 p.2) (U ω) ∂P ∂Q ∂volume := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ c * ∫⁻ x in K, ENNReal.ofReal C₁ * E ∂volume := by
        refine mul_le_mul_right (setLIntegral_mono' hKm fun x hx => (hstep3 x hx).trans ?_) c
        gcongr
        exact le_iSup₂ (f := fun x (_ : x ∈ K) => ∫⁻ e, Φ x e ∂(critLaw d ξ μG)) x hx
    _ = ENNReal.ofReal (Real.exp (γ * T) * (max C₁ 0 * (volume K).toReal)) * E := by
        rw [setLIntegral_const, hcdef, ENNReal.ofReal_mul (Real.exp_pos _).le,
          ENNReal.ofReal_mul (le_max_right _ _), ENNReal.ofReal_toReal hKfin.ne]
        have hmax : ENNReal.ofReal (max C₁ 0) = ENNReal.ofReal C₁ := by
          rcases le_total C₁ 0 with h | h
          · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
          · rw [max_eq_left h]
        rw [hmax]
        ring

end Comparison

end CriticalCase.CD.Rooting
