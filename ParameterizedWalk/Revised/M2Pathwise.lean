import ParameterizedWalk.Revised.M2PathSpace
import ParameterizedWalk.Revised.BoundaryStarts
import ParameterizedWalk.Coupling.MainTheorems
import ParameterizedWalk.Joint.SamplingTime
import ParameterizedWalk.Walk.LocalHit

/-!
# From a coupling of type (1.19) to the uniform metric on `C_∞` (packet PW2-M2)

The printed Theorems 1.8, 1.9 (revised paper, PDF p. 5) measure the distance of `µ^{n,z}` and `µ^z` with the Prokhorov
distance of the **uniform** metric on `C_∞`, and the printed `τ^n_U = inf{t ≥ 0 : X^n_t ∉ U ∪ {∞}}` is defined after `X^n`
has been redefined at its `∞`-times to be continuous: it is the exit time `τ̂ = pathExitTime U Y` of the continuous version `Y`
(survey A, gap M5). A coupling of the walk and of `X` with the bound (1.19) (`stoppedSup`, the supremum over the times with
`X^n_{t ∧ τ^n_U} ≠ ∞`, with the exit time `τ^n_U` of the unmodified walk) controls `Y` up to `τ^n_U` only. After that time
the target `X` is controlled by its **boundary regularity** (`TargetGood`, from Paper Lemma 7.4,
`uniform_speedTwo_boundary_oscillation`): this is the input missing from (1.19) that survey A records for Remark 1.12.

* `pathExitTime_le_interpolatedExitTime`: `τ̂ ≤ τ^n_U` for every continuous version;
* `interpolatedExitTime_le_hitT`, `ae_interpolatedExitTime_ne_top`: `τ^n_U < ∞` almost surely;
* `dist_le_of_stoppedSup_lt`: (1.19) at accuracy `ε` gives `‖Y_s - X_{s ∧ τ_U}‖ ≤ ε` for every `s ≤ τ^n_U`;
* `TargetGood`, `exists_targetGood`: uniform boundary regularity of `X`;
* `dist_stoppedPath_le`: the pathwise uniform bound of the two stopped paths, `≤ ε + η`;
* `prokhorovDist_stoppedLaw_le`: **the coupling bound** `d^Pr(µ^{n,z}, µ^z) ≤ η` on `C_∞`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

open BouRabeeGwynne ReflectedWalk

namespace ParameterizedWalk.Revised

variable {d : ℕ}

/-! ## Exit times of the walk -/

section Exit

variable {V : Type*} {pos : V → Euc d} {U : Set (Euc d)} {x : ℝ≥0 → Option V}

/-- `t ∧ τ = t` for `t ≤ τ`. -/
lemma stopTime_eq_self {t : ℝ≥0} {τ : ℝ≥0∞} (h : (t : ℝ≥0∞) ≤ τ) : stopTime t τ = t := by
  rw [stopTime]
  split_ifs with hτ
  · rfl
  · refine min_eq_left ?_
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hτ]
    exact h

/-- **The exit time of a continuous version is at most the exit time of the unmodified walk**: at every vertex time the
version is the interpolated position, so `τ̂ = inf{t : Y_t ∉ U} ≤ inf{t : X^n_t ≠ ∞, X^n_t ∉ U} = τ^n_U`. -/
theorem pathExitTime_le_interpolatedExitTime (hhold : HasCompleteHoldingIntervals x) {Y : C(ℝ≥0, Euc d)}
    (hY : InterpolatesOn pos x Y) : pathExitTime U Y ≤ interpolatedExitTime pos U x := by
  refine le_iInf₂ fun t ht => ?_
  obtain ⟨hx, hout⟩ := ht
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hx
  have hYt : Y t = interpolatedPosition pos x t := by
    rw [interpolatedPosition_eq_interpolation]
    exact hY.apply_eq_interpolation hhold hv
  have hnot : (0 : Euc d) + Y t ∉ U := by
    rw [zero_add, hYt]
    exact hout
  exact continuousExitTime_le_of_not_mem hnot

/-- **The exit time from `U` is at most the hitting time of the vertices off `U`** (the argument of
`RegularLocal.exit_le`): at the hitting time the walk enters a vertex `p` with `pos p ∉ U`, at the left end of a holding
interval, where the interpolated position is `pos p`. -/
theorem interpolatedExitTime_le_hitT (hhold : HasCompleteHoldingIntervals x) {t₁ : ℝ≥0}
    (hT : hitT {v | pos v ∉ U} x = t₁) : interpolatedExitTime pos U x ≤ t₁ := by
  refine le_of_forall_gt fun c hc => ?_
  obtain ⟨b, hb1, hb2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
  have hb1' : t₁ < b := ENNReal.coe_lt_coe.1 hb1
  obtain ⟨r, -, r2, p, hp, hpv⟩ := exists_hit_lt hT (tsub_pos_of_lt hb1')
  rw [add_tsub_cancel_of_le hb1'.le] at r2
  obtain ⟨w, s, t, hI, hmem⟩ := hhold r p hpv.symm
  have hys : interpolatedPosition pos x s = pos p := by
    rw [interpolatedPosition_eq_interpolation]
    exact interpolation_eq_pos_of_left hI
  have hs : s ∈ {t : ℝ≥0 | x t ≠ none ∧ interpolatedPosition pos x t ∉ U} :=
    ⟨by rw [hI.left_eq_some]; exact Option.some_ne_none p, by rw [hys]; exact hp⟩
  calc _ ≤ (s : ℝ≥0∞) := iInf₂_le (f := fun (r : ℝ≥0)
        (_ : r ∈ {t : ℝ≥0 | x t ≠ none ∧ interpolatedPosition pos x t ∉ U}) => (r : ℝ≥0∞)) s hs
    _ ≤ r := ENNReal.coe_le_coe.2 hmem.1
    _ < b := ENNReal.coe_lt_coe.2 r2
    _ < c := hb2

/-- **`τ^n_U < ∞` almost surely**, for the walk on the reference graph of `V` from every vertex, as soon as some vertex of
the graph has its position off `U` (the walk hits every nonempty set of vertices, `ae_hitT_ne_top`). -/
theorem ae_interpolatedExitTime_ne_top {T : OrthogonalTiling d} {hfin : GraphLocallyFinite T} {V : Set (Euc d)}
    {μ : Measure (Euc d)} {𝓧 : ProcessFamily (closedCellsMeeting T V)} (hw : IsParamWalk T hfin V μ 𝓧)
    (hconn : (refGraph T hfin V).toSimpleGraph.Connected) (hext : ∃ w : closedCellsMeeting T V, T.pos w ∉ U)
    (v : closedCellsMeeting T V) :
    ∀ᵐ ω ∂𝓧.P v, interpolatedExitTime (fun w : closedCellsMeeting T V => T.pos w) U (𝓧.trajectory ω) ≠ ⊤ := by
  have hhold := hw.ae_hasCompleteHoldingIntervals hconn v
  obtain ⟨hmin, hW⟩ := hw
  filter_upwards [ae_hitT_ne_top hW (A := {w : closedCellsMeeting T V | T.pos w ∉ U}) hext v, hhold] with ω hT hω
  obtain ⟨t₁, ht₁⟩ := WithTop.ne_top_iff_exists.1 hT
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top (interpolatedExitTime_le_hitT hω ht₁.symm)

/-- **(1.19) controls a continuous version up to `τ^n_U`**: if the supremum of (1.19) (over the times with
`X^n_{t ∧ τ^n_U} ≠ ∞`) is `< ε`, then `‖Y_s - c_s‖ ≤ ε` for every `s ≤ τ^n_U`, by density of the vertex times and continuity. -/
theorem dist_le_of_stoppedSup_lt (hreg : IsRegularTrajectory x) (h0 : x 0 ≠ none) {Y : C(ℝ≥0, Euc d)}
    (hY : InterpolatesOn pos x Y) {c : C(ℝ≥0, Euc d)} {ε : ℝ} (h : stoppedSup pos U x c < ENNReal.ofReal ε)
    {s : ℝ≥0} (hs : (s : ℝ≥0∞) ≤ interpolatedExitTime pos U x) : dist (Y s) (c s) ≤ ε := by
  have hat : ∀ r : ℝ≥0, (r : ℝ≥0∞) ≤ interpolatedExitTime pos U x → x r ≠ none → dist (Y r) (c r) ≤ ε := by
    intro r hr hrx
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hrx
    have hYr : Y r = interpolatedPosition pos x r := by
      rw [interpolatedPosition_eq_interpolation]
      exact hY.apply_eq_interpolation hreg.hold hv
    have hstop : stopTime r (interpolatedExitTime pos U x) = r := stopTime_eq_self hr
    have hmem : r ∈ {t : ℝ≥0 | x (stopTime t (interpolatedExitTime pos U x)) ≠ none} := by
      change x (stopTime r (interpolatedExitTime pos U x)) ≠ none
      rw [hstop]
      exact hrx
    have hle : edist (interpolatedPosition pos x r) (c r) ≤ stoppedSup pos U x c := by
      have := le_iSup₂_of_le (f := fun (t : ℝ≥0) (_ : t ∈ {t : ℝ≥0 | x (stopTime t (interpolatedExitTime pos U x)) ≠ none}) =>
        edist (interpolatedPosition pos x (stopTime t (interpolatedExitTime pos U x))) (c t)) r hmem le_rfl
      rw [hstop] at this
      exact this
    rw [hYr]
    exact (edist_lt_ofReal.1 (hle.trans_lt h)).le
  rcases eq_or_ne s 0 with rfl | hs0
  · exact hat 0 bot_le h0
  · have hspos : 0 < s := pos_iff_ne_zero.2 hs0
    have hclosed : IsClosed {r : ℝ≥0 | dist (Y r) (c r) ≤ ε} :=
      isClosed_le (Y.continuous.dist c.continuous) continuous_const
    have hsub : Iio s ⊆ closure (Iio s ∩ {r | ∃ v, x r = some v}) :=
      hreg.dense.open_subset_closure_inter isOpen_Iio
    have hmem : s ∈ closure (Iio s ∩ {r | ∃ v, x r = some v}) := by
      have hcl : s ∈ closure (Iio s) := by
        have hne : (Iio s).Nonempty := ⟨0, hspos⟩
        rw [closure_Iio' hne]
        exact Set.mem_Iic.2 le_rfl
      exact closure_minimal hsub isClosed_closure hcl
    refine closure_minimal ?_ hclosed hmem
    rintro r ⟨hrs, v, hv⟩
    exact hat r ((ENNReal.coe_le_coe.2 (le_of_lt hrs)).trans hs) (by simp [hv])

end Exit

/-! ## The target after its approach to the boundary -/

section Target

variable {U D : Set (Euc d)} {A : BrownianPath d → ℝ≥0 → ℝ≥0}

/-- **Boundary regularity of a path `X`**: after any time `ρ` at which `X` is within `θ` of `Uᶜ`, and up to its exit time
from `U`, the path moves by at most `η`. -/
def TargetGood (U : Set (Euc d)) (θ η : ℝ) (X : C(ℝ≥0, Euc d)) : Prop :=
  ∀ ρ r : ℝ≥0, ρ ≤ r → (r : ℝ≥0∞) ≤ pathExitTime U X → infDist (X ρ) Uᶜ ≤ θ → dist (X ρ) (X r) ≤ η

/-- Along a clock, the exit time of `X = B ∘ c` from `U` is at most `A(τ_U(B))`, whose clock time is `τ_U(B)`. -/
theorem pathExitTime_timeChangedPath_le (hU : IsOpen U) (hUD : U ⊆ D) {f : BrownianPath d}
    (hT : pathExitTime D f ≠ ⊤) (hc : IsClock (A f) (pathExitTime D f).toNNReal) :
    pathExitTime U (timeChangedPath D A f) ≤ A f (pathExitTime U f).toNNReal ∧
      clockTime (A f) (pathExitTime D f).toNNReal (A f (pathExitTime U f).toNNReal) = (pathExitTime U f).toNNReal := by
  have hσD : pathExitTime U f ≤ pathExitTime D f := pathExitTime_le_of_subset hUD f
  have hσfin : pathExitTime U f ≠ ⊤ := ne_top_of_le_ne_top hT hσD
  have hσT : (pathExitTime U f).toNNReal ≤ (pathExitTime D f).toNNReal := ENNReal.toNNReal_mono hT hσD
  have hcs₀ := hc.clockTime_clock hσT
  have hout : timeChangedPath D A f (A f (pathExitTime U f).toNNReal) ∉ U := by
    rw [timeChangedPath_apply_of_isClock hT hc, hcs₀]
    exact apply_pathExitTime_notMem hU hσfin
  refine ⟨continuousExitTime_le_of_not_mem (by simpa using hout), hcs₀⟩

/-- Along a clock, the clock time of a time before the exit of `X` from `U` is before the exit of `B` from `U`. -/
theorem clockTime_le_pathExitTime (hU : IsOpen U) (hUD : U ⊆ D) {f : BrownianPath d} (hT : pathExitTime D f ≠ ⊤)
    (hc : IsClock (A f) (pathExitTime D f).toNNReal) {r : ℝ≥0}
    (hr : (r : ℝ≥0∞) ≤ pathExitTime U (timeChangedPath D A f)) :
    clockTime (A f) (pathExitTime D f).toNNReal r ≤ (pathExitTime U f).toNNReal := by
  obtain ⟨hτ, hcs₀⟩ := pathExitTime_timeChangedPath_le hU hUD hT hc
  have hrs : r ≤ A f (pathExitTime U f).toNNReal := ENNReal.coe_le_coe.1 (hr.trans hτ)
  rw [← hcs₀]
  exact hc.monotone_clockTime hrs

/-- **The exit time of `X` from `U` is finite almost surely.** -/
theorem ae_pathExitTime_timeChangedPath_ne_top (hd : 1 ≤ d) (hU : IsOpen U) (hUD : U ⊆ D) (hDo : IsOpen D)
    (hDb : Bornology.IsBounded D) {μ : Measure (Euc d)} (hA : IsRevuzPCAF D μ A) (hF : HasFullSupport D A)
    {z : Euc d} (hz : z ∈ D) :
    ∀ᵐ ω ∂euclideanWienerLaw d, pathExitTime U (timeChangedPath D A (startAt z ω)) ≠ ⊤ := by
  filter_upwards [ae_isClock hd hDo hDb hA hF hz] with ω ⟨hT, hc⟩
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top (pathExitTime_timeChangedPath_le hU hUD hT hc).1

/-- **Uniform boundary regularity of the target** (from Paper Lemma 7.4, `uniform_speedTwo_boundary_oscillation`): for
`η, ε > 0` there is `θ > 0` such that, from every start `z ∈ U`, `X` is `TargetGood U θ η` except with probability `≤ ε`.
On the clock event, a time `ρ` at which `X_ρ = B_{c(ρ)}` is within `θ` of `Uᶜ` has `c(ρ)` after the exit of `B` from
`innerDomain U θ`, and a time `r ≤ τ_U(X)` has `c(r) ≤ τ_U(B)`, before the exit of `B` from `thickening θ U`. -/
theorem exists_targetGood (hS : StandingDomains d U D) {μ : Measure (Euc d)} (hA : IsRevuzPCAF D μ A)
    (hF : HasFullSupport D A) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ θ > 0, ∀ z ∈ U,
      euclideanWienerLaw d {ω | ¬ TargetGood U θ η (timeChangedPath D A (startAt z ω))} ≤ ENNReal.ofReal ε := by
  have hd1 : 1 ≤ d := by have := hS.two_le; omega
  have hUo : IsOpen U := hS.lipschitz.1.1
  have hUD : U ⊆ D := subset_closure.trans hS.closure_subset
  obtain ⟨a, ha, hosc⟩ := uniform_speedTwo_boundary_oscillation hd1 hS.lipschitz.2 hUo hS.bounded hη hε
  refine ⟨a, ha, fun z hz => ?_⟩
  refine le_trans (measure_mono_ae ?_) (hosc a ha le_rfl a ha le_rfl z hz)
  filter_upwards [ae_isClock hd1 hS.isOpen_D hS.bounded_D hA hF (hUD hz),
    ae_pathExitTime_ne_top hd1 hS.bounded.thickening z] with ω hω hout
  obtain ⟨hT, hc⟩ := hω
  intro hbad
  have hbad' : ¬ TargetGood U a η (timeChangedPath D A (startAt z ω)) := hbad
  simp only [TargetGood, not_forall, not_le] at hbad'
  obtain ⟨ρ, r, hρr, hr, hinf, hdist⟩ := hbad'
  set f := startAt z ω with hf
  set c := clockTime (A f) (pathExitTime D f).toNNReal with hcdef
  have hX : ∀ s, timeChangedPath D A f s = f (c s) := timeChangedPath_apply_of_isClock hT hc
  have hin : (pathExitTime (innerDomain U a) f).toNNReal ≤ c ρ := by
    have hnot : (0 : Euc d) + f (c ρ) ∉ innerDomain U a := by
      rw [zero_add, ← hX]
      simp only [innerDomain, mem_ofPred_eq, not_lt]
      exact hinf
    have hle : pathExitTime (innerDomain U a) f ≤ (c ρ : ℝ≥0∞) := continuousExitTime_le_of_not_mem hnot
    simpa using ENNReal.toNNReal_mono ENNReal.coe_ne_top hle
  have hcr : c r ≤ (pathExitTime U f).toNNReal := clockTime_le_pathExitTime hUo hUD hT hc hr
  have hσout : (pathExitTime U f).toNNReal ≤ (pathExitTime (thickening a U) f).toNNReal :=
    ENNReal.toNNReal_mono hout (pathExitTime_le_of_subset (self_subset_thickening ha U) f)
  have hcρr : c ρ ≤ c r := hc.monotone_clockTime hρr
  refine ⟨c ρ, ⟨hin, hcρr.trans (hcr.trans hσout)⟩, c r, ⟨hin.trans hcρr, hcr.trans hσout⟩, ?_⟩
  rw [← hX, ← hX]
  exact hdist

end Target

/-! ## The pathwise uniform bound -/

/-- **The pathwise uniform bound** of the two stopped paths. Let `Y` (the continuous walk) and `X` (the target) be continuous
paths, `τ^n ∈ [0, ∞]` with `τ̂ = τ_U(Y) ≤ τ^n`, such that `‖Y_s - X_{s ∧ τ_U(X)}‖ ≤ ε` for all `s ≤ τ^n`, and `X` is
`TargetGood U θ η` with `ε ≤ θ` and `τ_U(X) < ∞`. Then `‖Y_{t ∧ τ̂} - X_{t ∧ τ_U(X)}‖ ≤ ε + η` for every `t`: after `τ̂`,
`Y_{τ̂} ∉ U` is within `ε` of `X_{τ̂}`, so `X_{τ̂}` is within `θ` of `Uᶜ` and `X` moves by at most `η` until it exits `U`. -/
theorem dist_stoppedPath_le {U : Set (Euc d)} (hU : IsOpen U) {Y X : C(ℝ≥0, Euc d)} {τn : ℝ≥0∞} {ε θ η : ℝ}
    (hεθ : ε ≤ θ) (hη : 0 ≤ η) (hle : pathExitTime U Y ≤ τn)
    (h1 : ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ τn → dist (Y s) ((stoppedPath U X).path s) ≤ ε)
    (hgood : TargetGood U θ η X) (hX : pathExitTime U X ≠ ⊤) (t : ℝ≥0) :
    dist ((stoppedPath U Y).path t) ((stoppedPath U X).path t) ≤ ε + η := by
  have hstopX : ∀ s : ℝ≥0, (stoppedPath U X).path s = X (min s (pathExitTime U X).toNNReal) := fun s => by
    change stopAt X (pathExitTime U X) s = _
    rw [stopAt_apply, ite_eq_right hX]
  by_cases hτh : pathExitTime U Y = ⊤
  · have hY : (stoppedPath U Y).path t = Y t := by
      change stopAt Y (pathExitTime U Y) t = Y t
      rw [hτh, stopAt_top]
    have htn : τn = ⊤ := top_le_iff.1 (hτh ▸ hle)
    rw [hY]
    exact (h1 t (by rw [htn]; exact le_top)).trans (le_add_of_nonneg_right hη)
  set q := (pathExitTime U Y).toNNReal with hqdef
  have hqcoe : (q : ℝ≥0∞) = pathExitTime U Y := ENNReal.coe_toNNReal hτh
  have hstopY : ∀ s, (stoppedPath U Y).path s = Y (min s q) := fun s => by
    change stopAt Y (pathExitTime U Y) s = _
    rw [stopAt_apply, ite_eq_right hτh]
  have hYq : Y q ∉ U := apply_pathExitTime_notMem hU hτh
  have hqτn : (q : ℝ≥0∞) ≤ τn := hqcoe ▸ hle
  rw [hstopY]
  rcases le_total t q with htq | hqt
  · rw [min_eq_left htq]
    exact (h1 t ((ENNReal.coe_le_coe.2 htq).trans hqτn)).trans (le_add_of_nonneg_right hη)
  · rw [min_eq_right hqt]
    have hq1 := h1 q hqτn
    rw [hstopX] at hq1 ⊢
    rcases le_total (pathExitTime U X).toNNReal q with hτq | hqτ
    · rw [min_eq_right hτq] at hq1
      rw [min_eq_right (hτq.trans hqt)]
      exact hq1.trans (le_add_of_nonneg_right hη)
    · rw [min_eq_left hqτ] at hq1
      have hinf : infDist (X q) Uᶜ ≤ θ := by
        have h2 : infDist (X q) Uᶜ ≤ dist (X q) (Y q) := infDist_le_dist_of_mem (show Y q ∈ Uᶜ from hYq)
        rw [dist_comm] at h2
        exact h2.trans (hq1.trans hεθ)
      have hr : ((min t (pathExitTime U X).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ pathExitTime U X :=
        (ENNReal.coe_le_coe.2 (min_le_right _ _)).trans (ENNReal.coe_toNNReal hX).le
      have h2 := hgood q (min t (pathExitTime U X).toNNReal) (le_min hqt hqτ) hr hinf
      calc dist (Y q) (X (min t (pathExitTime U X).toNNReal))
          ≤ dist (Y q) (X q) + dist (X q) (X (min t (pathExitTime U X).toNNReal)) := dist_triangle _ _ _
        _ ≤ ε + η := add_le_add hq1 h2

/-! ## The coupling bound on `C_∞` -/

/-- **The coupling bound `d^Pr(µ^{n,z}, µ^z) ≤ η` for the uniform metric on `C_∞`.** Let `Y` be a continuous version of the
walk on the reference graph of `V` from `v`, and `Q` a coupling of the walk with the Wiener law such that the event of (1.19)
at accuracy `ε` has probability `≤ a`, and let the target from `z` be `TargetGood U θ η₁` (`ε ≤ θ`) except with probability
`≤ b`. If `ε + η₁ < η` and `a + b ≤ η`, then the laws on `C_∞` of `Y` and of `X` stopped at their exits from `U` are within
`η` in the Prokhorov distance of the uniform metric. -/
theorem prokhorovDist_stoppedLaw_le {T : OrthogonalTiling d} {hfin : GraphLocallyFinite T} {V U D : Set (Euc d)}
    {μ : Measure (Euc d)} {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hd1 : 1 ≤ d) (hU : IsOpen U) (hUD : U ⊆ D) (hDo : IsOpen D)
    (hDb : Bornology.IsBounded D) (hA : IsRevuzPCAF D μ A) (hF : HasFullSupport D A)
    {𝓧 : ProcessFamily (closedCellsMeeting T V)} {v : closedCellsMeeting T V} {Y : 𝓧.Ω → C(ℝ≥0, Euc d)}
    (hv : IsInterpolatedWalkVersion T hfin V μ v 𝓧 Y) (hconn : (refGraph T hfin V).toSimpleGraph.Connected)
    (hext : ∃ w : closedCellsMeeting T V, T.pos w ∉ U) {z : Euc d} (hz : z ∈ U)
    {Q : Measure (𝓧.Ω × BrownianPath d)} (hQ₁ : Q.map Prod.fst = 𝓧.P v)
    (hQ₂ : Q.map Prod.snd = euclideanWienerLaw d) {ε θ η₁ η : ℝ} (hε : 0 < ε) (hεθ : ε ≤ θ) (hη₁ : 0 ≤ η₁)
    (hεη : ε + η₁ < η) {a b : ℝ≥0∞}
    (hE : Q {p | ENNReal.ofReal ε ≤ stoppedSup (fun w : closedCellsMeeting T V => T.pos w) U (𝓧.trajectory p.1)
      (targetPath U D A z p.2).path} ≤ a)
    (hG : euclideanWienerLaw d {ω | ¬ TargetGood U θ η₁ (timeChangedPath D A (startAt z ω))} ≤ b)
    (hab : a + b ≤ ENNReal.ofReal η) :
    PathInf.prokhorovDist (stoppedLaw (𝓧.P v) U Y)
      (stoppedLaw (euclideanWienerLaw d) U fun ω => timeChangedPath D A (startAt z ω)) ≤ ENNReal.ofReal η := by
  set pos : closedCellsMeeting T V → Euc d := fun w => T.pos w with hpos
  have hwalk : ∀ᵐ ω ∂𝓧.P v, IsRegularTrajectory (𝓧.trajectory ω) ∧ InterpolatesOn pos (𝓧.trajectory ω) (Y ω) ∧
      𝓧.trajectory ω 0 ≠ none ∧ interpolatedExitTime pos U (𝓧.trajectory ω) ≠ ⊤ := by
    filter_upwards [hv.walk.ae_isRegularTrajectory hconn v, hv.interpolates,
      IsParamWalk.ae_trajectory_zero_ne_none hv.walk v, ae_interpolatedExitTime_ne_top hv.walk hconn hext v]
      with ω h₁ h₂ h₃ h₄ using ⟨h₁, h₂, h₃, h₄⟩
  have htarget : ∀ᵐ ω ∂euclideanWienerLaw d, pathExitTime U (timeChangedPath D A (startAt z ω)) ≠ ⊤ :=
    ae_pathExitTime_timeChangedPath_ne_top hd1 hU hUD hDo hDb hA hF (hUD hz)
  have hY : AEMeasurable Y (𝓧.P v) :=
    aemeasurable_of_interpolatesOn (𝓧.P v) pos 𝓧.X 𝓧.measurable_X Y
      ((hv.walk.ae_isRegularTrajectory hconn v).and hv.interpolates)
  have hX : AEMeasurable (fun ω => timeChangedPath D A (startAt z ω)) (euclideanWienerLaw d) :=
    aemeasurable_timeChangedPath hd1 hDo hDb hA hF (hUD hz)
  refine levyProkhorovEDist_map_le_of_coupling_prod hQ₁ hQ₂ (aemeasurable_ofPath_stoppedPath hU hY)
    (aemeasurable_ofPath_stoppedPath hU hX) ?_
  set E : Set (𝓧.Ω × BrownianPath d) := {p | ENNReal.ofReal ε ≤ stoppedSup pos U (𝓧.trajectory p.1)
    (targetPath U D A z p.2).path} with hEdef
  set Gb : Set (BrownianPath d) := {ω | ¬ TargetGood U θ η₁ (timeChangedPath D A (startAt z ω))} with hGbdef
  set N₁ : Set 𝓧.Ω := {ω | ¬ (IsRegularTrajectory (𝓧.trajectory ω) ∧ InterpolatesOn pos (𝓧.trajectory ω) (Y ω) ∧
      𝓧.trajectory ω 0 ≠ none ∧ interpolatedExitTime pos U (𝓧.trajectory ω) ≠ ⊤)} with hN₁def
  set N₂ : Set (BrownianPath d) := {ω | ¬ pathExitTime U (timeChangedPath D A (startAt z ω)) ≠ ⊤} with hN₂def
  have hN₁ : 𝓧.P v N₁ = 0 := ae_iff.1 hwalk
  have hN₂ : euclideanWienerLaw d N₂ = 0 := ae_iff.1 htarget
  have hη : 0 < η := by linarith
  have hsub : {p : 𝓧.Ω × BrownianPath d | ENNReal.ofReal η <
      edist (PathInf.ofPath (stoppedPath U (Y p.1)).path)
        (PathInf.ofPath (stoppedPath U (timeChangedPath D A (startAt z p.2))).path)} ⊆
      E ∪ Prod.snd ⁻¹' Gb ∪ Prod.fst ⁻¹' N₁ ∪ Prod.snd ⁻¹' N₂ := by
    intro p hp
    by_contra hcon
    simp only [mem_union, mem_preimage, not_or] at hcon
    obtain ⟨⟨⟨hpE, hpG⟩, hp1⟩, hp2⟩ := hcon
    have hgood : TargetGood U θ η₁ (timeChangedPath D A (startAt z p.2)) := by
      by_contra hc
      exact hpG hc
    have hwp : IsRegularTrajectory (𝓧.trajectory p.1) ∧ InterpolatesOn pos (𝓧.trajectory p.1) (Y p.1) ∧
        𝓧.trajectory p.1 0 ≠ none ∧ interpolatedExitTime pos U (𝓧.trajectory p.1) ≠ ⊤ := by
      by_contra hc
      exact hp1 hc
    obtain ⟨hreg, hint, h0, hτn⟩ := hwp
    have hτX : pathExitTime U (timeChangedPath D A (startAt z p.2)) ≠ ⊤ := fun hc => hp2 fun h => h hc
    have hlt : stoppedSup pos U (𝓧.trajectory p.1) (targetPath U D A z p.2).path < ENNReal.ofReal ε := by
      by_contra hc
      exact hpE (not_lt.1 hc)
    have hle : pathExitTime U (Y p.1) ≤ interpolatedExitTime pos U (𝓧.trajectory p.1) :=
      pathExitTime_le_interpolatedExitTime hreg.hold hint
    have hbound := dist_stoppedPath_le hU hεθ hη₁ hle
      (fun s hs => dist_le_of_stoppedSup_lt hreg h0 hint hlt hs) hgood hτX
    have hlimY := exists_tendsto_stoppedPath (U := U) (Y p.1) (ne_top_of_le_ne_top hτn hle)
    have hlimX := exists_tendsto_stoppedPath (U := U) (timeChangedPath D A (startAt z p.2)) hτX
    have hp' : ENNReal.ofReal η < edist (PathInf.ofPath (stoppedPath U (Y p.1)).path)
        (PathInf.ofPath (stoppedPath U (timeChangedPath D A (startAt z p.2))).path) := hp
    rw [PathInf.edist_ofPath hlimY hlimX] at hp'
    have hsup : ⨆ t, edist ((stoppedPath U (Y p.1)).path t)
        ((stoppedPath U (timeChangedPath D A (startAt z p.2))).path t) ≤ ENNReal.ofReal (ε + η₁) :=
      iSup_le fun t => by
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal (hbound t)
    have hlt' : ENNReal.ofReal (ε + η₁) < ENNReal.ofReal η := (ENNReal.ofReal_lt_ofReal_iff hη).2 hεη
    exact absurd (hp'.trans_le hsup) (not_lt.2 hlt'.le)
  have hG' : Q (Prod.snd ⁻¹' Gb) ≤ b := by
    calc Q (Prod.snd ⁻¹' Gb) ≤ Q.map Prod.snd Gb := Measure.le_map_apply measurable_snd.aemeasurable _
      _ = euclideanWienerLaw d Gb := by rw [hQ₂]
      _ ≤ b := hG
  have hN₁' : Q (Prod.fst ⁻¹' N₁) = 0 := by
    refine le_antisymm ?_ bot_le
    calc Q (Prod.fst ⁻¹' N₁) ≤ Q.map Prod.fst N₁ := Measure.le_map_apply measurable_fst.aemeasurable _
      _ = 0 := by rw [hQ₁, hN₁]
  have hN₂' : Q (Prod.snd ⁻¹' N₂) = 0 := by
    refine le_antisymm ?_ bot_le
    calc Q (Prod.snd ⁻¹' N₂) ≤ Q.map Prod.snd N₂ := Measure.le_map_apply measurable_snd.aemeasurable _
      _ = 0 := by rw [hQ₂, hN₂]
  calc Q _ ≤ Q (E ∪ Prod.snd ⁻¹' Gb ∪ Prod.fst ⁻¹' N₁ ∪ Prod.snd ⁻¹' N₂) := measure_mono hsub
    _ ≤ Q E + Q (Prod.snd ⁻¹' Gb) + Q (Prod.fst ⁻¹' N₁) + Q (Prod.snd ⁻¹' N₂) := by
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        exact measure_union_le _ _
    _ ≤ a + b + 0 + 0 := by
        rw [hN₁', hN₂']
        exact add_le_add (add_le_add (add_le_add hE hG') le_rfl) le_rfl
    _ ≤ ENNReal.ofReal η := by simpa using hab

end ParameterizedWalk.Revised
