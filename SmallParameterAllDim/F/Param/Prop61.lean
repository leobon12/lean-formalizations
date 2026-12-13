import SmallParameterAllDim.F.Param.Prop71
import SmallParameterAllDim.F.Param.Increment
import SmallParameterAllDim.F.Spatial.Prop51

/-!
# F Proposition 6.1 with a spatial supremum, via §7 (packet PF-61S of `planning/PLAN-F.md`)

F = `source/first-order-every-dimension-2026-10-26.pdf`, §6 (Proposition 6.1, the pathwise first-order expansion through
all real `ξ ↓ 0`) proved by the parameter control of §7 (pp. 17–19), with the observed functional the supremum over
`B̄_R × B̄_R` (PLAN-F's P-61′). For every `d ≥ 2`, on a small parameter window `(0, ξ₀)` carrying Proposition 3.7
(`Prop37ShapeSmall d ξ₀`) and the continuous version `X` (`PosVersionStmtSmall d ξ₀ X`), almost surely, for every
`R ≥ 1` and every `β < 1/512`,

  `sup_{x, y ∈ B̄_R} |X_ξ(x, y) - |x - y| - ξ L(x, y)| = O(ξ^{1+β})`  as `ξ ↓ 0` through all real `ξ`.

Route (PLAN-F §3, PF-61S; mirror of PF-71 `F/Param/Prop71.lean`):
* the functional: the sup over a **countable dense** subset `T` of `B̄_R × B̄_R` (`setSupN T`), not the sup over the
  whole ball (`supN d R`): the slab bound needs `hNmeas` (measurability in `g` for each `ξ`), which a countable sup of
  measurable functions has, while the uncountable sup `supN` has no measurability proof (the length pairing `L` is
  continuous only almost surely). On the a.s. event where `L` is continuous (`segPairing_spec`), the two sups agree
  (`ofReal_abs_le_setSupN`), so nothing is lost;
* base values (`θ = 1/512`): PF-51c `prop51_continuum` (`setSupN T ≤` the ball sup);
* increments: PF-INC `rho_increment_sup_Lp` at `θ₁ = (β + 1/512)/2`;
* `hLmeas`: PF-71's `aemeasurable_pairSup_segLenPairing`; `hL`: the sup moments of `L` (PF-SP3);
* the slab bound `slab_bound_mono` (PF-SLAB) at `m = 2`, Borel–Cantelli `ae_isBigO_of_slab` (PF-BC);
* all radii at once: integer radii `n + 1` (countably many null sets), then `B̄_R ⊆ B̄_{⌈R⌉₊ + 1}`.

## Inputs not yet landed (named hypotheses; the predicates the landed modules already define)
* `FirstOrderSupLpInput d` (`F/Param/Increment.lean`) — PF-510's `firstOrder_sup_Lp` (`F/Spatial/FirstOrderSup.lean`),
  `firstOrderErr` unfolded; discharge `firstOrder_sup_Lp hd`. It is also PF-51c's `Prop51FirstOrderInput d` (same body,
  definitionally equal; used here through that identification).
* `Prop51ExponentInput d` (`F/Spatial/Prop51.lean`) — PF-ALPHA's `phiXi_sub_one_rate` (`F/Spatial/Exponent.lean`),
  after `hd`; discharge `phiXi_sub_one_rate hd`.
* `PairSupMomentsInput d` (`F/Param/Increment.lean`) — PF-SP3's `lemma21`, third conjunct (`F/Pairing/Lemma21.lean`),
  `pairSup` unfolded; discharge `(lemma21 hd).2.2.1`.

Main result: `prop61_pathwise_spatial` (PLAN-F's statement, with the three inputs as hypotheses after `hd`, and RB-WIN's
`Prop37ShapeSmall` / `PosVersionStmtSmall` for the plan's `Prop37ShapeOn` / `PosVersionOn`, as in PF-SLAB and PF-71).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim.F

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal
open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd e₁)
open SmallParameterAllDim.R2.Win (Prop37ShapeSmall PosVersionStmtSmall)

variable {d : ℕ}

/-! ## The sup over a set of pairs -/

/-- The sup of `|F|` over a set `T` of pairs. With `T` a countable dense subset of `B̄_R × B̄_R` this is the
measurable stand-in for `supN d R` used in the slab bound. -/
def setSupN (T : Set (Rd d × Rd d)) (F : Rd d × Rd d → ℝ) : ℝ≥0∞ :=
  ⨆ q ∈ T, ENNReal.ofReal |F q|

theorem setSupN_add (T : Set (Rd d × Rd d)) (F G : Rd d × Rd d → ℝ) :
    setSupN T (F + G) ≤ setSupN T F + setSupN T G := by
  unfold setSupN
  refine iSup₂_le fun q hq => ?_
  calc ENNReal.ofReal |(F + G) q| ≤ ENNReal.ofReal |F q| + ENNReal.ofReal |G q| := by
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
    _ ≤ _ := add_le_add (le_iSup₂ (f := fun q (_ : q ∈ T) => ENNReal.ofReal |F q|) q hq)
        (le_iSup₂ (f := fun q (_ : q ∈ T) => ENNReal.ofReal |G q|) q hq)

theorem setSupN_smul (T : Set (Rd d × Rd d)) (c : ℝ) (F : Rd d × Rd d → ℝ) :
    setSupN T (c • F) = ENNReal.ofReal |c| * setSupN T F := by
  unfold setSupN
  simp only [ENNReal.mul_iSup, Pi.smul_apply, smul_eq_mul, abs_mul,
    ENNReal.ofReal_mul (abs_nonneg c)]

theorem setSupN_le_sup {R : ℝ} {T : Set (Rd d × Rd d)}
    (hT : T ⊆ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R) (F : Rd d × Rd d → ℝ) :
    setSupN T F ≤ ⨆ (x : Rd d) (_ : x ∈ closedBall (0 : Rd d) R) (y : Rd d)
      (_ : y ∈ closedBall (0 : Rd d) R), ENNReal.ofReal |F (x, y)| :=
  iSup₂_le fun _ hq => evalN_le_sup (hT hq) F

theorem setSupN_mono {R : ℝ} {T : Set (Rd d × Rd d)}
    (hT : T ⊆ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R) (F G : Rd d × Rd d → ℝ)
    (h : ∀ x ∈ closedBall (0 : Rd d) R, ∀ y ∈ closedBall (0 : Rd d) R, |F (x, y)| ≤ |G (x, y)|) :
    setSupN T F ≤ setSupN T G :=
  iSup₂_mono fun q hq => ENNReal.ofReal_le_ofReal (h q.1 (hT hq).1 q.2 (hT hq).2)

/-- For a continuous `F`, the sup over a set `T` whose closure contains `B̄_R × B̄_R` dominates every value on the
ball. -/
theorem ofReal_abs_le_setSupN {R : ℝ} {T : Set (Rd d × Rd d)}
    (hT : closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R ⊆ closure T) {F : Rd d × Rd d → ℝ}
    (hF : Continuous F) {x y : Rd d} (hx : x ∈ closedBall (0 : Rd d) R) (hy : y ∈ closedBall (0 : Rd d) R) :
    ENNReal.ofReal |F (x, y)| ≤ setSupN T F := by
  have hc : Continuous fun q : Rd d × Rd d => ENNReal.ofReal |F q| :=
    ENNReal.continuous_ofReal.comp (continuous_abs.comp hF)
  have hclosed : IsClosed {q : Rd d × Rd d | ENNReal.ofReal |F q| ≤ setSupN T F} :=
    isClosed_le hc continuous_const
  have hsub : T ⊆ {q : Rd d × Rd d | ENNReal.ofReal |F q| ≤ setSupN T F} := fun q hq =>
    le_iSup₂ (f := fun q (_ : q ∈ T) => ENNReal.ofReal |F q|) q hq
  exact hclosed.closure_subset_iff.2 hsub (hT ⟨hx, hy⟩)

/-- Measurability of the slab quantity for the countable sup (`hNmeas` of `slab_bound_mono`). -/
theorem measurable_setSupN_err {T : Set (Rd d × Rd d)} (hTc : T.Countable) {ξ₀ : ℝ}
    {X : ℝ → DistRd d → C(Rd d × Rd d, ℝ)} (hX : PosVersionStmtSmall d ξ₀ X) (ξ : ℝ) :
    Measurable fun g : DistRd d =>
      setSupN T (fun p => X ξ g p - ‖p.1 - p.2‖ - ξ * segLenPairing g p.1 p.2) := by
  unfold setSupN
  refine Measurable.biSup T hTc fun q _ => ?_
  have hXm : Measurable fun g => X ξ g := hX.1.comp measurable_prodMk_left
  have hXe : Measurable fun g => X ξ g q := (continuous_eval_const q).measurable.comp hXm
  have hL : Measurable fun g : DistRd d => segLenPairing g q.1 q.2 := by
    unfold segLenPairing
    exact (FaceMedian.measurable_segPairing q.1 q.2).const_mul _
  exact ENNReal.measurable_ofReal.comp (((hXe.sub_const _).sub (hL.const_mul ξ)).abs)

/-! ## The slab bound for the spatial sup -/

/-- **The slab bound for the spatial sup** (F (7.7)–(7.8) with `N` the sup over a countable subset `T` of
`B̄_R × B̄_R`): for every `β ∈ (0, 1/512)`,
`P(∃ ξ ∈ [a, 2a], sup_T |X_ξ − |x − y| − ξ L| > C a^{1+β}) ≤ C a²` for all small `a`. -/
theorem slab_spatial (hd : 2 ≤ d) (hFO : FirstOrderSupLpInput d) (hα : Prop51ExponentInput d)
    (hPS : PairSupMomentsInput d) {ξ₀ : ℝ} (h0 : 0 < ξ₀) (hc : ξ₀ < xiCrit d) (hP : Prop37ShapeSmall d ξ₀)
    {X : ℝ → DistRd d → C(Rd d × Rd d, ℝ)} (hX : PosVersionStmtSmall d ξ₀ X) {R : ℝ} (hR : 1 ≤ R)
    {T : Set (Rd d × Rd d)} (hTc : T.Countable)
    (hTsub : T ⊆ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R) :
    ∀ β : ℝ, 0 < β → β < 1 / 512 → ∃ a₀ C : ℝ, 0 < a₀ ∧ ∀ a ∈ Ioc (0 : ℝ) a₀,
      normLGFLaw d {g | ∃ ξ ∈ Icc a (2 * a), ENNReal.ofReal (C * a ^ (1 + β)) <
        setSupN T (fun p => X ξ g p - ‖p.1 - p.2‖ - ξ * segLenPairing g p.1 p.2)} ≤
        ENNReal.ofReal (C * a ^ (2 : ℝ)) := by
  intro β hβ hβ512
  set θ₁ : ℝ := (β + 1 / 512) / 2 with hθ₁
  have hθ₁a : β < θ₁ := by rw [hθ₁]; linarith
  have hθ₁b : θ₁ < 1 / 512 := by rw [hθ₁]; linarith
  have hbase : ∀ p : ℝ, 1 ≤ p → ∃ a₀ C : ℝ, 0 < a₀ ∧ ∀ ξ ∈ Ioc (0 : ℝ) a₀,
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
        ∫⁻ g, setSupN T (fun p => (rho D g).1 p - ‖p.1 - p.2‖ - ξ * segLenPairing g p.1 p.2) ^ p
          ∂(normLGFLaw d) ≤ ENNReal.ofReal (C * ξ ^ ((1 + 1 / 512) * p)) := by
    intro p hp
    obtain ⟨ξ₃, C, hξ₃, hC⟩ := prop51_continuum hd hFO hα R p hR hp
    refine ⟨ξ₃, C, hξ₃, fun ξ hξ D hD => ?_⟩
    refine le_trans (lintegral_mono fun g => ENNReal.rpow_le_rpow (setSupN_le_sup hTsub _)
      (by linarith)) (hC ξ hξ D hD)
  exact slab_bound_mono hd h0 hc hP hX hR (setSupN T) (setSupN_add T) (setSupN_smul T)
    (setSupN_le_sup hTsub) (setSupN_mono hTsub) (measurable_setSupN_err hTc hX) hβ hβ512
    (by norm_num) hbase
    ⟨θ₁, hθ₁a, hθ₁b, fun p hp =>
      rho_increment_sup_Lp hd hFO hPS R p θ₁ hR hp (by linarith) (by linarith)⟩
    (aemeasurable_pairSup_segLenPairing hd R) (fun p hp => hPS R p (by linarith) hp) 2 two_pos

/-! ## Proposition 6.1 with a spatial sup -/

/-- **Proposition 6.1 with the spatial sup, one radius** (every `d ≥ 2`): almost surely, for every `β ∈ (0, 1/512)`,
`|X_ξ(x, y) − |x − y| − ξ L(x, y)| ≤ C ξ^{1+β}` for all `x, y ∈ B̄_R` and all `ξ ∈ (0, ξ₁]`. -/
theorem prop61_ae_radius (hd : 2 ≤ d) (hFO : FirstOrderSupLpInput d) (hα : Prop51ExponentInput d)
    (hPS : PairSupMomentsInput d) {ξ₀ : ℝ} (h0 : 0 < ξ₀) (hc : ξ₀ < xiCrit d) (hP : Prop37ShapeSmall d ξ₀)
    {X : ℝ → DistRd d → C(Rd d × Rd d, ℝ)} (hX : PosVersionStmtSmall d ξ₀ X) {R : ℝ} (hR : 1 ≤ R) :
    ∀ᵐ g ∂(normLGFLaw d), ∀ β : ℝ, 0 < β → β < 1 / 512 → ∃ C ξ₁ : ℝ, 0 < ξ₁ ∧
      ∀ ξ ∈ Ioc (0 : ℝ) ξ₁, ∀ x ∈ closedBall (0 : Rd d) R, ∀ y ∈ closedBall (0 : Rd d) R,
        |X ξ g (x, y) - ‖x - y‖ - ξ * segLenPairing g x y| ≤ C * ξ ^ (1 + β) := by
  have hspec := normLGFLaw_spec_holds d hd
  have : IsProbabilityMeasure (normLGFLaw d) := hspec.1
  obtain ⟨T, hTc, hTsub, hTdense⟩ := TopologicalSpace.exists_countable_dense_subset
    (closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R)
  have hae := ae_isBigO_of_slab (P := normLGFLaw d)
    (Y := fun ξ g => setSupN T (fun p => X ξ g p - ‖p.1 - p.2‖ - ξ * segLenPairing g p.1 p.2))
    (θ := 1 / 512) (by norm_num) (slab_spatial hd hFO hα hPS h0 hc hP hX hR hTc hTsub)
  have hcont := (segPairing_spec d hd (normLGFLaw d) id hspec.2.1).1
  filter_upwards [hae, hcont] with g hg hgc β hβ hβ512
  obtain ⟨C, ξ₁, hξ₁, hle⟩ := hg β hβ hβ512
  refine ⟨max C 0, ξ₁, hξ₁, fun ξ hξ x hx y hy => ?_⟩
  have hLc : Continuous fun p : Rd d × Rd d => segLenPairing g p.1 p.2 := hgc.1
  have hF : Continuous fun p : Rd d × Rd d => X ξ g p - ‖p.1 - p.2‖ - ξ * segLenPairing g p.1 p.2 :=
    ((X ξ g).continuous.sub (continuous_fst.sub continuous_snd).norm).sub (continuous_const.mul hLc)
  have h := (ofReal_abs_le_setSupN hTdense hF hx hy).trans (hle ξ hξ)
  have hpow : 0 ≤ ξ ^ (1 + β) := Real.rpow_nonneg hξ.1.le _
  have h' : ENNReal.ofReal |X ξ g (x, y) - ‖x - y‖ - ξ * segLenPairing g x y| ≤
      ENNReal.ofReal (max C 0 * ξ ^ (1 + β)) :=
    h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow))
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (le_max_right _ _) hpow)).1 h'

/-- **Proposition 6.1 with the spatial sup, all radii, `ξ ∈ (0, ξ₁]`** (every `d ≥ 2`): one null set for every
`R ≥ 1` and every `β ∈ (0, 1/512)`. -/
theorem prop61_pathwise_spatial_Ioc (hd : 2 ≤ d) (hFO : FirstOrderSupLpInput d) (hα : Prop51ExponentInput d)
    (hPS : PairSupMomentsInput d) {ξ₀ : ℝ} (h0 : 0 < ξ₀) (hc : ξ₀ < xiCrit d) (hP : Prop37ShapeSmall d ξ₀)
    {X : ℝ → DistRd d → C(Rd d × Rd d, ℝ)} (hX : PosVersionStmtSmall d ξ₀ X) :
    ∀ᵐ g ∂(normLGFLaw d), ∀ R : ℝ, 1 ≤ R → ∀ β : ℝ, 0 < β → β < 1 / 512 → ∃ C ξ₁ : ℝ, 0 < ξ₁ ∧
      ∀ ξ ∈ Ioc (0 : ℝ) ξ₁, ∀ x ∈ closedBall (0 : Rd d) R, ∀ y ∈ closedBall (0 : Rd d) R,
        |X ξ g (x, y) - ‖x - y‖ - ξ * segLenPairing g x y| ≤ C * ξ ^ (1 + β) := by
  have hall : ∀ᵐ g ∂(normLGFLaw d), ∀ n : ℕ, ∀ β : ℝ, 0 < β → β < 1 / 512 → ∃ C ξ₁ : ℝ, 0 < ξ₁ ∧
      ∀ ξ ∈ Ioc (0 : ℝ) ξ₁, ∀ x ∈ closedBall (0 : Rd d) ((n : ℝ) + 1),
        ∀ y ∈ closedBall (0 : Rd d) ((n : ℝ) + 1),
        |X ξ g (x, y) - ‖x - y‖ - ξ * segLenPairing g x y| ≤ C * ξ ^ (1 + β) :=
    ae_all_iff.2 fun n => prop61_ae_radius hd hFO hα hPS h0 hc hP hX
      (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)
  filter_upwards [hall] with g hg R _ β hβ hβ512
  obtain ⟨C, ξ₁, hξ₁, hle⟩ := hg ⌈R⌉₊ β hβ hβ512
  have hRn : R ≤ (⌈R⌉₊ : ℝ) + 1 := by linarith [Nat.le_ceil R]
  exact ⟨C, ξ₁, hξ₁, fun ξ hξ x hx y hy =>
    hle ξ hξ x (closedBall_subset_closedBall hRn hx) y (closedBall_subset_closedBall hRn hy)⟩

/-- **PF-61S (PLAN-F §3, plan statement)**: F Proposition 6.1 via §7 with the spatial sup on `B̄_R`, every `β < 1/512`,
every `d ≥ 2`, given the named inputs PF-510 (`FirstOrderSupLpInput`), PF-ALPHA (`Prop51ExponentInput`) and PF-SP3's sup
moments (`PairSupMomentsInput`). -/
theorem prop61_pathwise_spatial (hd : 2 ≤ d) (hFO : FirstOrderSupLpInput d) (hα : Prop51ExponentInput d)
    (hPS : PairSupMomentsInput d) {ξ₀ : ℝ} (h0 : 0 < ξ₀) (hc : ξ₀ < xiCrit d) (hP : Prop37ShapeSmall d ξ₀)
    {X : ℝ → DistRd d → C(Rd d × Rd d, ℝ)} (hX : PosVersionStmtSmall d ξ₀ X) :
    ∀ᵐ g ∂(normLGFLaw d), ∀ R : ℝ, 1 ≤ R → ∀ β : ℝ, 0 < β → β < 1 / 512 → ∃ C ξ₁ : ℝ, 0 < ξ₁ ∧
      ∀ ξ ∈ Ioo (0 : ℝ) ξ₁, ∀ x ∈ closedBall (0 : Rd d) R, ∀ y ∈ closedBall (0 : Rd d) R,
        |X ξ g (x, y) - ‖x - y‖ - ξ * segLenPairing g x y| ≤ C * ξ ^ (1 + β) := by
  filter_upwards [prop61_pathwise_spatial_Ioc hd hFO hα hPS h0 hc hP hX] with g hg R hR β hβ hβ512
  obtain ⟨C, ξ₁, hξ₁, hle⟩ := hg R hR β hβ hβ512
  exact ⟨C, ξ₁, hξ₁, fun ξ hξ => hle ξ ⟨hξ.1, hξ.2.le⟩⟩

end SmallParameterAllDim.F
