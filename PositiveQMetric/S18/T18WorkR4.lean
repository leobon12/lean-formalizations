import PositiveQMetric.S18.T18PDc3bR4
import PositiveQMetric.S18.T18PDc3cUnit

/-!
# R6-F4Record: the binding designs R-W, R-El and R-Ex of field 4 (QAUDIT-9 §H2.1, §H2.2, §H2.4; ruling Q44)

* **R-W** (§H2.1): `T18UnitSpeedGeodesic` (the predicate §H2.1 calls `IsUnitSpeedGeodesic`, which does
  not exist in the library: smallest repair, see the report), `T18ArmEnv` (the arm environment of
  Def. 13.20 at `(z, r)`), and `t18WorkR4` (R4-a's working event one level up, the label-unit
  crossing, the arm environment).
* **R-El** (§H2.2): `t18ElR4 H α β`, the closed modulus set (`t18ElR4_isClosed` for `0 < β`,
  `t18ElR4_measurableSet`), and `t18ElR4_modulus` (the last conjunct of `T18PDc3bR4Ctr`).
* **R-Ex** (§H2.4 with the orchestrator's addendum of 12-11 02:47 ET): `t18ExMac`, `t18ExShell`
  verbatim and the record's common event `t18ExR4 = t18ExMac ∪ t18ExShell ∪ t18pdc3cLoEvent`
  (D3c-hlo, `S18/T18PDc3cUnit.lean`, with `B₀ := t18pdc3cB0 p`), budget `pUp/144` each
  (`t18ExR4_real_le`: the three budgets give `hEx`'s `pUp/48`).
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory
open scoped _root_.ENNReal
open Assembly Interfaces HigherDimLQGMetric
open LQGMetric.MetricGeometry

/-! ## R-W -/

/-- `γ` reparametrizes a unit-speed geodesic of `A` of length `L > 0`: `t ↦ γ(t/L)` has unit
speed on `[0, L]` and its length `L` is the distance of its ends. (§H2.1 writes
`IsUnitSpeedGeodesic`, which is not a library predicate; this is the reading §H2.1's comment gives:
`HasUnitSpeedOn` + `len = dist`.) -/
def T18UnitSpeedGeodesic {d : ℕ} (A : ExtMetric (Space d)) (γ : C(unitInterval, Space d))
    (L : ℝ) : Prop :=
  0 < L ∧ HasUnitSpeedOn (A.pt ∘ fun t => IccExtend zero_le_one γ (t / L)) (Icc 0 L) ∧
    A (γ 0, γ 1) = ENNReal.ofReal L

/-- **The arm environment of Def. 13.20 at the site `z`, scale `r`** (QAUDIT-9 §H2.1): every
geodesic segment of the recentred field inside the recentred ball of radius 2 is an arm code with
modulus `(H, α, β)` ((13.16)); the first inequality is the compact lower barrier, the second the
occupation bound. -/
def T18ArmEnv (p : Parameters) (D : Rule p) (H α β : ℝ) (z : Space p.d) (r : ℝ)
    (h : Distribution p.d) : Prop :=
  ∀ (γ : C(unitInterval, Space p.d)) (L : ℝ), (∀ t, cubicalRadius (γ t) ≤ 2) →
    -- `γ` reparametrizes a unit-speed geodesic of `(D (t18wlRec r z h)).toExtMetric` of length `L`
    T18UnitSpeedGeodesic (D (t18wlRec r z h)).toExtMetric γ L →
    T18PDc3bModulus H α β (γ, L)

/-- **Field 4's working predicate at the grid site `z` and the label's own level `j`**
(QAUDIT-9 §H2.1, R-W): R4-a's profile event recentred one level up, the lower crossing of the
label's middle shell in the label's unit, and the arm environment at the label. -/
def t18WorkR4 (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (aH H α β : ℝ)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (h : Distribution p.d) (z : Space p.d) (j : ℤ) :
    Prop :=
  t18pdc3bWork p D E Θ h z (j + 1) ∧
  MiddleShellLowerCrossing (D h).toExtMetric z ((64 : ℝ) ^ (j + 1))
    (aH * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z h) ∧
  T18ArmEnv p D H α β z ((64 : ℝ) ^ (j + 1)) h

/-- The three clauses of `t18WorkR4`, read off. -/
theorem t18WorkR4_iff (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (aH H α β : ℝ)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (h : Distribution p.d) (z : Space p.d) (j : ℤ) :
    t18WorkR4 p D E c aH H α β Θ h z j ↔
      (∃ k, h ∈ t18pdc3bEvent D E ((64 : ℝ) ^ (j + 1)) z (Θ z (j + 1) k)) ∧
      MiddleShellLowerCrossing (D h).toExtMetric z ((64 : ℝ) ^ (j + 1))
        (aH * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z h) ∧
      T18ArmEnv p D H α β z ((64 : ℝ) ^ (j + 1)) h := Iff.rfl

/-! ## R-El -/

/-- **R-El: the closed modulus set** `{PQ | (13.16) for PQ.1 and for the reversed PQ.2}`
(QAUDIT-9 §H2.1/§H2.2). The binding instantiation is `(Θ z j k).base.El := t18ElR4 H α β`. -/
def t18ElR4 {d : ℕ} (H α β : ℝ) : Set (S17.ArmCode (Space d) × S17.ArmCode (Space d)) :=
  {PQ | T18PDc3bModulus H α β PQ.1 ∧ T18PDc3bModulus H α β (t18pdc3bRev PQ.2)}

/-- R-El satisfies the last conjunct of `T18PDc3bR4Ctr` by definition. -/
theorem t18ElR4_modulus {d : ℕ} (H α β : ℝ) :
    ∀ PQ ∈ (t18ElR4 H α β : Set (S17.ArmCode (Space d) × S17.ArmCode (Space d))),
      T18PDc3bModulus H α β PQ.1 ∧ T18PDc3bModulus H α β (t18pdc3bRev PQ.2) :=
  fun _ h => h

/-- The modulus class of one code is closed (for `0 < β`: `x ↦ x ^ β` is continuous on `[0, ∞)`). -/
theorem t18_isClosed_modulus {d : ℕ} (H α β : ℝ) (hβ : 0 < β) :
    IsClosed {c : S17.ArmCode (Space d) | T18PDc3bModulus H α β c} := by
  have : {c : S17.ArmCode (Space d) | T18PDc3bModulus H α β c} =
      ⋂ s : unitInterval, ⋂ t : unitInterval,
        ({c : S17.ArmCode (Space d) | ‖c.1 t - c.1 s‖ ≤ H * |(t : ℝ) - s| ^ α} ∩
          {c : S17.ArmCode (Space d) | c.2 * |(t : ℝ) - s| ≤ H * ‖c.1 t - c.1 s‖ ^ β}) := by
    ext c
    simp only [mem_ofPred_eq, mem_iInter, mem_inter_iff, T18PDc3bModulus]
  rw [this]
  refine isClosed_iInter fun s => isClosed_iInter fun t => IsClosed.inter ?_ ?_
  · have hc : Continuous fun c : S17.ArmCode (Space d) => ‖c.1 t - c.1 s‖ :=
      ((continuous_eval_const t).comp continuous_fst).sub
        ((continuous_eval_const s).comp continuous_fst) |>.norm
    exact isClosed_le hc continuous_const
  · have hc : Continuous fun c : S17.ArmCode (Space d) => ‖c.1 t - c.1 s‖ :=
      ((continuous_eval_const t).comp continuous_fst).sub
        ((continuous_eval_const s).comp continuous_fst) |>.norm
    refine isClosed_le (continuous_snd.mul continuous_const) (continuous_const.mul ?_)
    exact hc.rpow_const fun _ => Or.inr hβ.le

/-- The reversal of codes is continuous. -/
theorem t18_continuous_rev {d : ℕ} :
    Continuous (t18pdc3bRev : S17.ArmCode (Space d) → S17.ArmCode (Space d)) := by
  unfold t18pdc3bRev
  exact ((ContinuousMap.continuous_precomp ⟨unitInterval.symm, unitInterval.continuous_symm⟩).comp
    continuous_fst).prodMk continuous_snd

/-- **R-El is closed** (for `0 < β`). -/
theorem t18ElR4_isClosed {d : ℕ} (H α β : ℝ) (hβ : 0 < β) :
    IsClosed (t18ElR4 H α β : Set (S17.ArmCode (Space d) × S17.ArmCode (Space d))) :=
  ((t18_isClosed_modulus H α β hβ).preimage continuous_fst).inter
    ((t18_isClosed_modulus H α β hβ).preimage (t18_continuous_rev.comp continuous_snd))

/-! ## R-Ex -/

/-- D3a's `hmac`: the macro crossing between `ρ = 11R/8` and `ρ = 13R/8` is at least `ℓ · u_R(0)`
(QAUDIT-9 §H2.4; the event is its failure). -/
def t18ExMac (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (ℓ R : ℝ) : Set (Distribution p.d) :=
  {h | ¬ ∀ a b : Space p.d, cubicalRadius a = 11 * R / 8 → cubicalRadius b = 13 * R / 8 →
    ENNReal.ofReal (ℓ * i11RawUnit p c R 0 h) ≤ (D h).toExtMetric (a, b)}

/-- D3a's `hshell₁/₂`: at every middle point, `nᵢ` good shells among the first `Nᵢ` (radius-`R`
form; QAUDIT-9 §H2.4; the event is its failure). -/
def t18ExShell (p : Parameters) (D : Rule p) (C b r₀ : ℝ) (n₁ n₂ N₁ N₂ : ℕ) (R : ℝ) :
    Set (Distribution p.d) :=
  {h | ¬ ∀ w : Space p.d, R ≤ cubicalRadius w → cubicalRadius w ≤ 2 * R →
    n₁ ≤ ((Finset.range N₁).filter
      (fun k => t18pdc3aShellGood (D h).toExtMetric (cappedConstraint 0 R) C b r₀ w k)).card ∧
    n₂ ≤ ((Finset.range N₂).filter
      (fun k => t18pdc3aShellGood (D h).toExtMetric (cappedConstraint 0 R) C b r₀ w k)).card}

/-- **R-Ex, the record's common event** (QAUDIT-9 §H2.4 with the orchestrator's addendum
(12-11 02:47 ET)): the macro crossing failure, the shell-count failure and D3c-hlo's lower unit
range failure `t18pdc3cLoEvent p c B₀ ε R` (`S18/T18PDc3cUnit.lean`). Binding instantiation:
`Ex ε R := t18ExR4 p D c ℓ C b r₀ n₁ n₂ N₁ (N₂ ε) (t18pdc3cB0 p) ε R`, i.e. `B₀ := t18pdc3cB0 p`. -/
def t18ExR4 (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (ℓ C b r₀ : ℝ) (n₁ n₂ N₁ N₂ : ℕ)
    (B₀ ε R : ℝ) : Set (Distribution p.d) :=
  t18ExMac p D c ℓ R ∪ t18ExShell p D C b r₀ n₁ n₂ N₁ N₂ R ∪ t18pdc3cLoEvent p c B₀ ε R

/-- **R-Ex's budget**: three events of probability `≤ pUp/144` give the record's `hEx` bound
`pUp/48`. -/
theorem t18ExR4_real_le (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (ℓ C b r₀ : ℝ)
    (n₁ n₂ N₁ N₂ : ℕ) (B₀ ε R pUp : ℝ)
    (hMac : (i11Law p).real (t18ExMac p D c ℓ R) ≤ pUp / 144)
    (hShell : (i11Law p).real (t18ExShell p D C b r₀ n₁ n₂ N₁ N₂ R) ≤ pUp / 144)
    (hLo : (i11Law p).real (t18pdc3cLoEvent p c B₀ ε R) ≤ pUp / 144) :
    (i11Law p).real (t18ExR4 p D c ℓ C b r₀ n₁ n₂ N₁ N₂ B₀ ε R) ≤ pUp / 48 := by
  unfold t18ExR4
  calc (i11Law p).real (t18ExMac p D c ℓ R ∪ t18ExShell p D C b r₀ n₁ n₂ N₁ N₂ R ∪
        t18pdc3cLoEvent p c B₀ ε R)
      ≤ (i11Law p).real (t18ExMac p D c ℓ R ∪ t18ExShell p D C b r₀ n₁ n₂ N₁ N₂ R) +
          (i11Law p).real (t18pdc3cLoEvent p c B₀ ε R) := measureReal_union_le _ _
    _ ≤ ((i11Law p).real (t18ExMac p D c ℓ R) +
          (i11Law p).real (t18ExShell p D C b r₀ n₁ n₂ N₁ N₂ R)) +
          (i11Law p).real (t18pdc3cLoEvent p c B₀ ε R) := by
        gcongr; exact measureReal_union_le _ _
    _ ≤ pUp / 48 := by linarith


/-- **The record's `hEx` for `Ex ε R := t18ExR4 … (N₂ ε) (t18pdc3cB0 p) ε R`** (orchestrator addendum,
D3c-hlo; §H2.4's `N₂(ε)`): from the radius-uniform budget `pUp/144` of `t18ExMac` (its constant `ℓ`
is chosen before `ε`), the budget `pUp/144` of `t18ExShell` at `N₂ ε` for `ε < ε₁`, and D3c-hlo's
`t18pdc3c_hlo_event_real` at `η := pUp/144`, there is `ε₀ > 0` with `P(Ex ε R) ≤ pUp/48` for all
`ε ∈ (0, ε₀)` and `R > 0` — the shape of the record's `hEx` (take `εMax₀ ≤ ε₀`). -/
theorem t18ExR4_hEx (p : Parameters) (hQ : 0 ≤ Q p) (D : Rule p) {E : Rule p} {c : ℝ → ℝ}
    (hprof : I11RescalingProfile p E c) (hratio : T18PDc3cProfileLowerRatio p c)
    (ℓ C b r₀ : ℝ) (n₁ n₂ N₁ : ℕ) (N₂ : ℝ → ℕ) {pUp ε₁ : ℝ} (hpUp : 0 < pUp) (hε₁ : 0 < ε₁)
    (hMac : ∀ R : ℝ, 0 < R → (i11Law p).real (t18ExMac p D c ℓ R) ≤ pUp / 144)
    (hShell : ∀ ε ∈ Ioo 0 ε₁, ∀ R : ℝ, 0 < R →
      (i11Law p).real (t18ExShell p D C b r₀ n₁ n₂ N₁ (N₂ ε) R) ≤ pUp / 144) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ R : ℝ, 0 < R →
      (i11Law p).real (t18ExR4 p D c ℓ C b r₀ n₁ n₂ N₁ (N₂ ε) (t18pdc3cB0 p) ε R) ≤ pUp / 48 := by
  obtain ⟨ε₂, hε₂, H⟩ := t18pdc3c_hlo_event_real p hQ hprof hratio (pUp / 144) (by positivity)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε R hR => ?_⟩
  exact t18ExR4_real_le p D c ℓ C b r₀ n₁ n₂ N₁ (N₂ ε) _ ε R pUp (hMac R hR)
    (hShell ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩ R hR)
    (H ε hε.1 (hε.2.trans_le (min_le_right _ _)) R hR)

end PositiveQMetric

end

#print axioms PositiveQMetric.T18UnitSpeedGeodesic
#print axioms PositiveQMetric.T18ArmEnv
#print axioms PositiveQMetric.t18WorkR4
#print axioms PositiveQMetric.t18WorkR4_iff
#print axioms PositiveQMetric.t18ElR4
#print axioms PositiveQMetric.t18ElR4_modulus
#print axioms PositiveQMetric.t18_isClosed_modulus
#print axioms PositiveQMetric.t18_continuous_rev
#print axioms PositiveQMetric.t18ElR4_isClosed
#print axioms PositiveQMetric.t18ExMac
#print axioms PositiveQMetric.t18ExShell
#print axioms PositiveQMetric.t18ExR4
#print axioms PositiveQMetric.t18ExR4_real_le
#print axioms PositiveQMetric.t18ExR4_hEx
