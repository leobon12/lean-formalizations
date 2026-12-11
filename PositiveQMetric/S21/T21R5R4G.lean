import PositiveQMetric.S21.T21R5R4

/-!
# R6-EnvGuard: field 3's bundle with the guarded upper environment (QAUDIT-9 H′, ruling Q44(5))

QAUDIT-9 H′ found that the transfer count never uses working labels whose shells straddle a face of
`K = cappedConstraint 0 1`: every label it reads sits within `64^j/2 ≤ ε/2` of a good time in the
middle shell `r₁ < ‖·‖_∞ < r₂` with `1 ≤ β₁ ≤ γ₁ < r₁ < r₂ < γ₂ ≤ β₂ < 2`. The decision: guard
`S21UpperEnv`'s all-arm clause by the interior band `1/4 + ρm ≤ ‖z‖_∞ ≤ 4 − ρm` (the own-region
crossing stays at every working site) and drop T3's face input `T21R5W2FaceShellInput`.

This file:

* `S21UpperEnvG` — `S21UpperEnv` (`S21/BinEvent.lean:28`) with the all-arm half (the annuli and
  their half-count) asked only at sites of the interior band; `s21_upperEnvG_of_upperEnv` (the
  guarded form asks less) and `s21_upperEnv_guard_of_G` (the guarded form is the unguarded one for
  the working predicate restricted to the band, `s21GuardWork`);
* `T21R5R4TailG`, `T21R5InputR4G` — `T21R5R4Tail`, `T21R5InputR4` (`S21/T21R5R4.lean`) verbatim with
  `S21UpperEnvG` in place of `S21UpperEnv` (copy by `planning/drafts/R6-EnvGuard/gen_r4g.py`), and
  the bridge `t21r5r4g_inputR4G_of_R4`;
* **named target `t21r5_transferCountDataR4G`**: the conclusion of `t21r5_transferCountDataR4`
  (verbatim binders and conclusion) from `T21R5InputR4G`. The transfer is re-run on the guarded
  clause: the R3AM consumer's proof (`t21r5_transferCountDataR3AM`, `S21/T21R5R4A.lean`) with the
  tail taken at `ρg = min ρm (1/16)` and the assembly `t21r5r4_transferCountData_assembled` applied
  to the band-restricted working predicate `s21GuardWork (Work g) ρg`; the transfer's event moves to
  it by `t21r5r4g_shellNMM_guard` (all transfer labels lie in `1 < ‖·‖_∞ < 2`, hence in the band),
  and the output map moves back by `t21r5r4g_binDataM_mono`.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric LQGMetric.MetricGeometry

/-! ### The guarded environment -/

/-- **The guarded upper-range environment** (QAUDIT-9 H′): `S21UpperEnv` verbatim, except that the
all-arm half (at least half of the geometric annuli between `3·64^j` and `ρ'/λ` carry the all-arm
event) is asked only at working sites of the interior band `1/4 + ρ' ≤ ‖z‖_∞ ≤ 4 − ρ'`, whose
annuli (outer radius `≤ ρ'`) lie in `cappedConstraint 0 1`; the own-region crossing bound is asked
at every working site, as before. -/
def S21UpperEnvG (p : Parameters) (E : ExtMetric (Space p.d)) (g : Distribution p.d)
    (Work : Space p.d → ℤ → Prop) (C κ lam a ρ' : ℝ) (W : Set ℤ) : Prop :=
  ∀ j ∈ W, ∀ z : Space p.d, cubicalRadius z ≤ 5 → Work z j →
    ∃ (good : ℕ → Bool) (buffer : ℕ → Set (Space p.d)),
      (1 / 4 + ρ' ≤ cubicalRadius z → cubicalRadius z ≤ 4 - ρ' →
        (∀ k, good k → S15.AllArmAnnulus E
          (HigherDimLFPP.DGZ.cbox z (3 * (64 : ℝ) ^ j *
            lam ^ (((⌊Real.logb lam (ρ' / (3 * (64 : ℝ) ^ j))⌋₊ - 1 : ℕ) : ℤ) - k)))
          (HigherDimLFPP.DGZ.obox z (lam * (3 * (64 : ℝ) ^ j *
            lam ^ (((⌊Real.logb lam (ρ' / (3 * (64 : ℝ) ^ j))⌋₊ - 1 : ℕ) : ℤ) - k))))
          (buffer k) (cappedConstraint (0 : Space p.d) 1) (κ / C)) ∧
        (((⌊Real.logb lam (ρ' / (3 * (64 : ℝ) ^ j))⌋₊ - 1 : ℕ) : ℝ) / 2 ≤
          (((Finset.range (⌊Real.logb lam (ρ' / (3 * (64 : ℝ) ^ j))⌋₊ - 1)).filter
            (fun k => good k)).card : ℝ))) ∧
      (∀ x y : Space p.d, cubicalRadius (x - z) ≤ (64 : ℝ) ^ j / 2 →
        3 * (64 : ℝ) ^ j ≤ cubicalRadius (y - z) →
        ENNReal.ofReal (a * s21Unit p ((64 : ℝ) ^ j) z g) ≤ E (x, y))

/-- **The working predicate restricted to the interior band** `1/4 + ρ' ≤ ‖z‖_∞ ≤ 4 − ρ'`. -/
def s21GuardWork (d : ℕ) (Work : Space d → ℤ → Prop) (ρ' : ℝ) : Space d → ℤ → Prop :=
  fun z j => Work z j ∧ 1 / 4 + ρ' ≤ cubicalRadius z ∧ cubicalRadius z ≤ 4 - ρ'

/-- The guarded environment asks less than the unguarded one. -/
theorem s21_upperEnvG_of_upperEnv {p : Parameters} {E : ExtMetric (Space p.d)}
    {g : Distribution p.d} {Work : Space p.d → ℤ → Prop} {C κ lam a ρ' : ℝ} {W : Set ℤ}
    (h : S21UpperEnv p E g Work C κ lam a ρ' W) : S21UpperEnvG p E g Work C κ lam a ρ' W := by
  intro j hj z hz hw
  obtain ⟨good, buffer, h1, h2, h3⟩ := h j hj z hz hw
  exact ⟨good, buffer, fun _ _ => ⟨h1, h2⟩, h3⟩

/-- **The guarded environment is the unguarded one for the band-restricted working predicate.** -/
theorem s21_upperEnv_guard_of_G {p : Parameters} {E : ExtMetric (Space p.d)}
    {g : Distribution p.d} {Work : Space p.d → ℤ → Prop} {C κ lam a ρ' : ℝ} {W : Set ℤ}
    (h : S21UpperEnvG p E g Work C κ lam a ρ' W) :
    S21UpperEnv p E g (s21GuardWork p.d Work ρ') C κ lam a ρ' W := by
  intro j hj z hz hw
  obtain ⟨good, buffer, h1, h3⟩ := h j hj z hz hw.1
  obtain ⟨h1a, h1b⟩ := h1 hw.2.1 hw.2.2
  exact ⟨good, buffer, h1a, h1b, h3⟩

/-- On a working predicate supported in the band the two environments coincide. -/
theorem s21_upperEnvG_iff_of_band {p : Parameters} {E : ExtMetric (Space p.d)}
    {g : Distribution p.d} {Work : Space p.d → ℤ → Prop} {C κ lam a ρ' : ℝ} {W : Set ℤ}
    (hband : ∀ z j, Work z j → 1 / 4 + ρ' ≤ cubicalRadius z ∧ cubicalRadius z ≤ 4 - ρ') :
    S21UpperEnvG p E g Work C κ lam a ρ' W ↔ S21UpperEnv p E g Work C κ lam a ρ' W := by
  refine ⟨fun h => ?_, s21_upperEnvG_of_upperEnv⟩
  have h' := s21_upperEnv_guard_of_G h
  exact fun j hj z hz hw => h' j hj z hz ⟨hw, hband z j hw⟩

/-! ### Moving the transfer's event to the band-restricted labels -/

/-- **The transfer's labels lie in the band.** On `T21R5cShellNMM` at the middle shell `(r₁, r₂)`,
every visited label `i` sits within `64^{i.1}/2` of a good time `Q t` with `r₁ < ‖Q t‖_∞ < r₂`;
if `64^{i.1} ≤ 2δg`, `1/4 + ρ' + δg ≤ r₁` and `r₂ + δg ≤ 4 − ρ'`, the label is in the band
`1/4 + ρ' ≤ ‖·‖_∞ ≤ 4 − ρ'`, so the event holds for `s21GuardWork Work ρ'`, and for every smaller
far-radius `ρ' ≤ ρ` (the far conditions `2ρ'R < ‖Q t − Q 0‖_∞` only weaken). -/
theorem t21r5r4g_shellNMM_guard {d : ℕ} {A B : ExtMetric (Space d)} {sLoc : ℝ → Space d → ℝ}
    {Work : Space d → ℤ → Prop} {R C S η δ ℓ₀ AH ρ ρ' r₁ r₂ δg : ℝ} {J : Set ℤ}
    {V₁ V₂ U₁ U₂ M₁ M₂ : Set (Space d)}
    (hρ : ρ' ≤ ρ) (hR : 0 ≤ R) (hJ : ∀ j ∈ J, (64 : ℝ) ^ j ≤ 2 * δg)
    (hg₁ : 1 / 4 + ρ' + δg ≤ r₁) (hg₂ : r₂ + δg ≤ 4 - ρ')
    (h : T21R5cShellNMM A B sLoc Work R C S η δ ℓ₀ AH ρ r₁ r₂ J V₁ V₂ U₁ U₂ M₁ M₂) :
    T21R5cShellNMM A B sLoc (s21GuardWork d Work ρ') R C S η δ ℓ₀ AH ρ' r₁ r₂ J V₁ V₂ U₁ U₂
      M₁ M₂ := by
  obtain ⟨q₁, hq₁, q₂, hq₂, hc, hu, hd, hm⟩ := h
  refine ⟨q₁, hq₁, q₂, hq₂, hc, hu, hd, ?_⟩
  obtain ⟨q₁', hq₁', q₂', hq₂', L, Q, h1, h2, hL, h3, h4, h5, h6, h7, F, hF1, hF2, hF3, hF4⟩ := hm
  have hρR : 2 * ρ' * R ≤ 2 * ρ * R := by nlinarith
  refine ⟨q₁', hq₁', q₂', hq₂', L, Q, h1, h2, hL, h3, h4, h5, h6, h7, F, fun i hi => ?_, hF2, hF3,
    fun i hi => ?_⟩
  · obtain ⟨t, -, -, -, -, k4, k5, k6⟩ := hF4 i hi
    have hj := hJ i.1 (hF1 i hi).1
    have e1 := PositiveQMetric.cubicalRadius_sub_le i.2 (Q t : Space d) 0
    have e2 := PositiveQMetric.cubicalRadius_sub_le (Q t : Space d) i.2 0
    have e3 := PositiveQMetric.cubicalRadius_sub_comm i.2 (Q t : Space d)
    simp only [sub_zero] at e1 e2 k4 k5
    refine ⟨(hF1 i hi).1, (hF1 i hi).2, ?_, ?_⟩ <;> linarith
  · obtain ⟨t, ht, k1, k2, k3, k4, k5, k6⟩ := hF4 i hi
    exact ⟨t, ht, k1, lt_of_le_of_lt hρR k2, lt_of_le_of_lt hρR k3, k4, k5, k6⟩

/-- **The bin data is monotone in the working predicate** (the predicate enters only through
`∀ i ∈ F, i.1 ∈ J ∧ Work i.2 i.1`). -/
theorem t21r5r4g_binDataM_mono {p : Parameters} {D E : ExtMetric (Space p.d)}
    {g : Distribution p.d} {Work Work' : Space p.d → ℤ → Prop} {C η δ ℓ₀ AH ρ r₁ r₂ : ℝ}
    {J : Set ℤ} {V₁ V₂ U₁ U₂ : Set (Space p.d)} {e : (Fin p.d → ℚ) × (Fin p.d → ℚ)} {b : ℕ × ℤ}
    {V : Finset (Space p.d)} (hsub : ∀ z j, Work' z j → Work z j)
    (h : T21R5SaBinDataM p D E g Work' C η δ ℓ₀ AH ρ r₁ r₂ J V₁ V₂ U₁ U₂ e b V) :
    T21R5SaBinDataM p D E g Work C η δ ℓ₀ AH ρ r₁ r₂ J V₁ V₂ U₁ U₂ e b V := by
  obtain ⟨h1, h2, h3, L, Qp, h4, h5, h6, h7, h8, h9, h10, h11, F, hF1, hF2, hF3, hV⟩ := h
  exact ⟨h1, h2, h3, L, Qp, h4, h5, h6, h7, h8, h9, h10, h11, F,
    fun i hi => ⟨(hF1 i hi).1, hsub _ _ (hF1 i hi).2⟩, hF2, hF3, hV⟩

/-! ### The guarded tail and bundle (copies of `T21R5R4Tail`, `T21R5InputR4`) -/

open Classical in
/-- **The tail of `T21R5InputR4G`**: `T21R5R4Tail` verbatim with the guarded environment
`S21UpperEnvG` (QAUDIT-9 H′: the all-arm clause only at sites with `1/4 + ρm ≤ ‖z‖_∞ ≤ 4 − ρm`)
in place of `S21UpperEnv`. -/
def T21R5R4TailG (p : Parameters) (Ecan Dcomp : Rule p) (C AH γ₁ γ₂ : ℝ)
    (V₁ V₂ U₁ U₂ : Set (Space p.d)) (κ lam a bexp : ℝ)
    (P : T21R5ProfileShape p.d) (aG εA cR qR Hr c₁ b₀ ε₀ : ℝ) (Rsh : ℕ → ℝ) : Prop :=
  ∀ (ℓ₀ ρm Ecost r₁ r₂ : ℝ) (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)), 0 < ℓ₀ → 0 < ρm →
    γ₁ < r₁ → r₁ < r₂ → r₂ < γ₂ →
    ∃ (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Jf : ℝ → Set ℤ) (εS : ℝ),
      0 < εS ∧ T21R5DenseWorkingAt (normLGFLaw p.d) Work G 1 ∧
      -- R4 (QAUDIT-9 §G2.3): every working label carries the certificate at the fixed shape `P`
      (∀ g z j, Work g z j → T21R5LabelCert p P (Dcomp g).toExtMetric (Ecan g).toExtMetric g
        aG εA cR qR Hr c₁ b₀ ε₀ Rsh z j) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 / 64 → Jf ε ⊆ HigherDimLQGMetric.scaleWin ε 1 ∧ Jf ε ⊆ G ∧
        (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε 1).ncard < (Jf ε).ncard) ∧
      (∀ g z j, Work g z j → z ∈ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image
        (gridPoint ((64 : ℝ) ^ j / 4))) ∧
      (∀ ηU : ℝ, 0 < ηU → ∃ εU : ℝ, 0 < εU ∧ ∀ ε ∈ Ioo 0 εU, normLGFLaw p.d
        {g | ¬ S21UpperEnvG p (Ecan g).toExtMetric g (Work g) C κ lam a ρm (Jf ε)} ≤
          ENNReal.ofReal ηU) ∧
      ∃ (r k : ℕ)
        (Ev : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → Finset (Space p.d) → Set (DistRd p.d))
        (F : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → Finset (Space p.d) → C(Space p.d, ℝ))
        (M α H K κ₂ : ℝ), 1 ≤ k ∧ 0 < α ∧ α < 1 ∧ 0 ≤ K ∧ 0 ≤ κ₂ ∧ (37 : ℝ) ^ p.d ≤ H ∧
        0 ≤ α * κ₂ * (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) -
          2 * (p.d : ℝ) * (1 - α) ∧
        Ecost < (α * κ₂ * (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) -
          2 * (p.d : ℝ) * (1 - α)) * (r : ℝ) ∧
        -- SV-21.10–.13: the output map on the full bin data (T21-R5c, (13.25) on hand)
        (∀ ε ∈ Ioo 0 εS, ∀ g e b (V : Finset (Space p.d)),
          e ∈ W₁ ε ×ˢ W₂ ε →
          b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
            (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε →
          V ⊆ s21BinUniverse p.d b → 2 * k ≤ V.card →
          T21R5SaBinDataM p (Dcomp g).toExtMetric (Ecan g).toExtMetric g (Work g) C
            (ε ^ bexp / 16) (ε ^ bexp) ℓ₀ AH ρm r₁ r₂ (Jf ε) V₁ V₂ U₁ U₂ e b V →
          ∃ out : Finset (Space p.d) → Finset (Space p.d), ∀ I ∈ V.powersetCard k,
            out I ⊆ I ∧ r ≤ (out I).card ∧ id g ∈ Ev ε e b (out I)) ∧
        -- SV-21.17: null-measurability of the output events
        (∀ ε e b Z, NullMeasurableSet (Ev ε e b Z) ((normLGFLaw p.d).map id)) ∧
        -- SV-21.17: invariance of the output events under the pinning constant
        (∀ ε ∈ Ioo 0 εS, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
          ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
            (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε,
          ∀ m ∈ Finset.Icc r k, ∀ᵐ g ∂normLGFLaw p.d,
          ∀ Z ∈ (s21BinUniverse p.d b).powersetCard m,
            (shiftNorm (id g) (F ε e b Z) ∈ Ev ε e b Z ↔
              addFun (id g) (F ε e b Z) ∈ Ev ε e b Z)) ∧
        -- SV-21.17: Cameron–Martin bound of the counting shifts
        (∀ ε e b Z, IsCMBounded (F ε e b Z) M) ∧
        -- SV-21.14–.16: the shifted count
        (∀ ε ∈ Ioo 0 εS, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
          ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
            (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε,
          ∀ m ∈ Finset.Icc r k, ∀ᵐ g ∂normLGFLaw p.d,
          ((((s21BinUniverse p.d b).powersetCard m).filter
              (fun Z => addFun (id g) (F ε e b Z) ∈ Ev ε e b Z)).card : ℝ) ≤
            K * ((2 : ℝ)⁻¹ ^ b.1) ^ (-((m : ℝ) - ⌈κ₂ * m⌉₊)))

open Classical in
/-- **Field 3's bundle with the guarded environment** (QAUDIT-9 H′, ruling Q44(5)):
`T21R5InputR4` verbatim with the tail `T21R5R4TailG` (environment `S21UpperEnvG`). -/
def T21R5InputR4G (p : Parameters) (Ecan Dcomp : Rule p) (C AH : ℝ) : Prop :=
  ∃ (β₁ β₁' β₂ β₂' γ₁ γ₂ : ℝ) (V₁ V₂ U₁ U₂ : Set (Space p.d)) (κ lam a bexp : ℝ)
    (P : T21R5ProfileShape p.d) (aG εA cR qR Hr c₁ b₀ ε₀ : ℝ) (Rsh : ℕ → ℝ),
    1 ≤ β₁ ∧ β₁ < β₁' ∧ β₁' < β₂ ∧ β₂ < β₂' ∧ β₂' ≤ 2 ∧ 0 < γ₁ ∧ γ₁ < γ₂ ∧
    (∀ x : Space p.d, β₁ * 1 ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₁' * 1 →
      x ∈ V₁) ∧
    (∀ x : Space p.d, β₂ * 1 ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₂' * 1 →
      x ∈ V₂) ∧
    -- F3-U (QAUDIT-9 §G2.1): the buffers inside the collar bands
    V₁ ⊆ U₁ ∧ V₂ ⊆ U₂ ∧
    (∀ x ∈ U₁, cubicalRadius (x - 0) ≤ γ₁ * 1) ∧
    (∀ x ∈ U₂, γ₂ * 1 ≤ cubicalRadius (x - 0)) ∧
    IsCompact V₁ ∧ IsCompact V₂ ∧ IsCompact U₁ ∧ IsCompact U₂ ∧
    V₁ ⊆ cappedConstraint 0 1 ∧ V₂ ⊆ cappedConstraint 0 1 ∧
    U₁ ⊆ cappedConstraint 0 1 ∧ U₂ ⊆ cappedConstraint 0 1 ∧
    1 ≤ bexp ∧ 0 < κ ∧ 1 < lam ∧ 0 < a ∧
    -- R4 (QAUDIT-9 §G2.3): the certificate's constants
    0 < aG ∧ 0 < εA ∧ 0 < cR ∧ cR < C ∧ qR = εA / (cR + εA) ∧ 0 ≤ Hr ∧ 0 ≤ c₁ ∧ c₁ < C ∧
    0 < b₀ ∧ 0 ≤ ε₀ ∧ StrictMono Rsh ∧ (∀ k, 3 < Rsh k ∧ Rsh k < 15 / 4) ∧
    -- T2: polynomial `Ecan`-menus for the one-path two-sided good contacts of each collar
    T21R5MenuInput (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric) U₁ (s21Unit p 1 0)
      (fun ω x => T21R5MidContact (Dcomp ω).toExtMetric (Ecan ω).toExtMetric 1 C
        (AH * s21Unit p 1 0 ω) V₁ x) ∧
    T21R5MenuInput (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric) U₂ (s21Unit p 1 0)
      (fun ω x => T21R5MidContact (Dcomp ω).toExtMetric (Ecan ω).toExtMetric 1 C
        (AH * s21Unit p 1 0 ω) V₂ x) ∧
    T21R5R4TailG p Ecan Dcomp C AH γ₁ γ₂ V₁ V₂ U₁ U₂ κ lam a bexp P aG εA cR qR Hr c₁ b₀ ε₀ Rsh


/-- The unguarded tail gives the guarded one (`s21_upperEnvG_of_upperEnv` under the measure). -/
theorem t21r5r4g_tailG_of_tail {p : Parameters} {Ecan Dcomp : Rule p} {C AH γ₁ γ₂ : ℝ}
    {V₁ V₂ U₁ U₂ : Set (Space p.d)} {κ lam a bexp : ℝ} {P : T21R5ProfileShape p.d}
    {aG εA cR qR Hr c₁ b₀ ε₀ : ℝ} {Rsh : ℕ → ℝ}
    (h : T21R5R4Tail p Ecan Dcomp C AH γ₁ γ₂ V₁ V₂ U₁ U₂ κ lam a bexp P aG εA cR qR Hr c₁ b₀ ε₀
      Rsh) :
    T21R5R4TailG p Ecan Dcomp C AH γ₁ γ₂ V₁ V₂ U₁ U₂ κ lam a bexp P aG εA cR qR Hr c₁ b₀ ε₀
      Rsh := by
  intro ℓ₀ ρm Ecost r₁ r₂ W₁ W₂ hℓ₀ hρm h1 h2 h3
  obtain ⟨Work, G, Jf, εS, hεS, hdense, hcert, hJf, hgrid, henv, rest⟩ :=
    h ℓ₀ ρm Ecost r₁ r₂ W₁ W₂ hℓ₀ hρm h1 h2 h3
  refine ⟨Work, G, Jf, εS, hεS, hdense, hcert, hJf, hgrid, fun ηU hηU => ?_, rest⟩
  obtain ⟨εU, hεU, hU⟩ := henv ηU hηU
  refine ⟨εU, hεU, fun ε hε => (measure_mono ?_).trans (hU ε hε)⟩
  intro g hg hG
  exact hg (s21_upperEnvG_of_upperEnv hG)

/-- **The bridge `T21R5InputR4 → T21R5InputR4G`**: the guarded bundle asks less. -/
theorem t21r5r4g_inputR4G_of_R4 {p : Parameters} {Ecan Dcomp : Rule p} {C AH : ℝ}
    (h : T21R5InputR4 p Ecan Dcomp C AH) : T21R5InputR4G p Ecan Dcomp C AH := by
  obtain ⟨β₁, β₁', β₂, β₂', γ₁, γ₂, V₁, V₂, U₁, U₂, κ, lam, a, bexp, P, aG, εA, cR, qR, Hr, c₁,
    b₀, ε₀, Rsh, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
    h37, hatt₁, hatt₂, htail⟩ := h
  exact ⟨β₁, β₁', β₂, β₂', γ₁, γ₂, V₁, V₂, U₁, U₂, κ, lam, a, bexp, P, aG, εA, cR, qR, Hr, c₁,
    b₀, ε₀, Rsh, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
    h37, hatt₁, hatt₂, t21r5r4g_tailG_of_tail htail⟩

/-! ### The named target: the transfer re-run on the guarded clause -/

/-- **Named target: `S21TransferCountData` in IF-15's consumer form from `T21R5InputR4G`** (binders
and conclusion of `t21r5_transferCountDataR4`, verbatim). Proof: `t21r5_transferCountDataR3AM`'s,
with three changes. (1) F3-U and the collar bands give `1 ≤ β₁ ≤ γ₁` and `γ₂ ≤ β₂ < 2` (test points
`β_i·e₀`), so the transfer's middle shell `r₁ = γ₁ + (γ₂−γ₁)/4`, `r₂ = γ₂ − (γ₂−γ₁)/4` lies in
`(1, 2)`. (2) The tail is taken at `ρg = min ρm (1/16)` (`ρm` the transfer's far radius). (3) The
assembly `t21r5r4_transferCountData_assembled` runs on the band-restricted labels
`s21GuardWork (Work g) ρg`: the transfer's event moves there by `t21r5r4g_shellNMM_guard`
(`64^j ≤ ε < 1/64`, `1/4 + 1/16 + 1/128 ≤ r₁`, `r₂ + 1/128 ≤ 4 − 1/16`), the environment by
`s21_upperEnv_guard_of_G`, and the output map back by `t21r5r4g_binDataM_mono`. -/
theorem t21r5_transferCountDataR4G (p : Parameters) (Ecan Dcomp : Rule p) (hE : Strong p Ecan)
    {C AH pStar κc : ℝ} (hC : 0 < C) (hAH : 0 < AH) (hpStar : 0 < pStar) (hκc : 0 ≤ κc)
    (hcomp : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y))
    (hcan : S21CanonicalSlackDensity (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric)
      (s21Unit p) (fun R g => s21Unit p R 0 g) C (C / 2) κc 64 AH)
    (hin : T21R5InputR4G p Ecan Dcomp C AH) :
    S21TransferCountData (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
      (fun g => (Ecan g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0) := by
  have hQ : 0 ≤ Q p := hE.1.le
  have hshell := t21r5a_shellZero_strong p hE
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  obtain ⟨β₁, β₁', β₂, β₂', γ₁, γ₂, V₁, V₂, U₁, U₂, κ, lam, a, bexp, P, aG, εA, cR, qR, Hr, c₁,
    b₀, ε₀, Rsh, hβ₁, hβ₁', hβ₁₂, hβ₂, hβ₂', hγ₁, hγ, hV₁, hV₂, hVU₁, hVU₂, hU₁γ, hU₂γ, hV₁c, hV₂c,
    hU₁c, hU₂c, hV₁K, hV₂K, hU₁, hU₂, hbexp, hκ, hlam, ha, -, -, -, -, -, -, -, -, -, -, -, -,
    hatt₁, hatt₂, hsteps⟩ := hin
  have hV₁γ : ∀ x ∈ V₁, cubicalRadius (x - 0) ≤ γ₁ * 1 := fun x hx => hU₁γ x (hVU₁ hx)
  have hV₂γ : ∀ x ∈ V₂, γ₂ * 1 ≤ cubicalRadius (x - 0) := fun x hx => hU₂γ x (hVU₂ hx)
  -- (1) the collars force `β₁ ≤ γ₁` and `γ₂ ≤ β₂`: test points `β_i · e₀`
  have hρe : ∀ t : ℝ, cubicalRadius (t • EuclideanSpace.single (⟨0, by omega⟩ : Fin p.d) (1 : ℝ)
      - 0 : Space p.d) = |t| := fun t => by
    rw [sub_zero]; exact t21r5r4_cubicalRadius_smul_single _ t
  have hγ₁β : β₁ ≤ γ₁ := by
    have hb : |β₁| = β₁ := abs_of_pos (by linarith)
    have hx := hV₁ (β₁ • EuclideanSpace.single (⟨0, by omega⟩ : Fin p.d) (1 : ℝ))
      (by rw [hρe, hb]; linarith) (by rw [hρe, hb]; linarith)
    have := hV₁γ _ hx
    rw [hρe, hb] at this
    linarith
  have hγ₂β : γ₂ ≤ β₂ := by
    have hb : |β₂| = β₂ := abs_of_pos (by linarith)
    have hx := hV₂ (β₂ • EuclideanSpace.single (⟨0, by omega⟩ : Fin p.d) (1 : ℝ))
      (by rw [hρe, hb]; linarith) (by rw [hρe, hb]; linarith)
    have := hV₂γ _ hx
    rw [hρe, hb] at this
    linarith
  obtain ⟨ε₁, CM, Ecost, ℓ₀, ρm, W₁, W₂, uf, hε₁, hℓ₀, hρm, hTF, hTW⟩ := t21r5r4a_transfer_fields_shell
    (normLGFLaw p.d) Dcomp Ecan (fun R g => s21Unit p R 0 g) (s21Unit p) one_pos hC hAH
    (fun g => s21Unit_pos p one_pos 0 g) hβ₁ hβ₁' hβ₁₂ hβ₂ hβ₂' hγ₁ hγ hV₁ hV₂ hV₁γ hV₂γ hV₁c hV₂c
    hU₁c hU₂c hV₁K hV₂K hU₁ hU₂ hshell hcomp
    hatt₁ hatt₂
    hκc (by norm_num : (1 : ℝ) < 64) hcan (p₀ := pStar / 8) (by positivity) hbexp
  -- (2) the tail at the guarded far radius `ρg = min ρm (1/16)`
  set ρg : ℝ := min ρm (1 / 16) with hρgdef
  have hρg0 : 0 < ρg := lt_min hρm (by norm_num)
  have hρgm : ρg ≤ ρm := min_le_left _ _
  have hρg16 : ρg ≤ 1 / 16 := min_le_right _ _
  obtain ⟨Work, G, Jf, εS, hεS, hdense, -, hJf, hgrid, henv, r, k, Ev, F, M, α, H, K, κ₂, hk, hα0,
    hα1, hK, hκ₂, hH, hγ', hdecay, hmap, hEv, hinv, hF, hshift⟩ :=
    hsteps ℓ₀ ρg Ecost (γ₁ * 1 + (γ₂ * 1 - γ₁ * 1) / 4) (γ₂ * 1 - (γ₂ * 1 - γ₁ * 1) / 4) W₁ W₂ hℓ₀
      hρg0 (by linarith) (by linarith) (by linarith)
  obtain ⟨εU, hεU, henvU⟩ := henv (pStar / 16) (by positivity)
  obtain ⟨ε₄, hε₄, hTJ⟩ := hTW Work G hdense
  obtain ⟨ε₂, hε₂, hlowS⟩ := s21_unit_lower_range_small_B p (B := 5) (by norm_num) (pStar / 16)
    (by positivity)
  obtain ⟨ε₃, hε₃, hsideS⟩ := s21_bin_constants_small hC hκ hlam ha hρg0 hAH
  set εV := min εS εU with hεV
  have hεV0 : 0 < εV := lt_min hεS hεU
  set εM := min ε₁ (min ε₄ (min εV (min ε₂ (min ε₃ (1 / 64))))) with hεM
  have hεM0 : 0 < εM :=
    lt_min hε₁ (lt_min hε₄ (lt_min hεV0 (lt_min hε₂ (lt_min hε₃ (by norm_num)))))
  have h1 : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 ε₁ := fun ε hε =>
    ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have h4 : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 ε₄ := fun ε hε =>
    ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hSV : ∀ ε ∈ Ioo 0 εM, ε < εV := fun ε hε =>
    hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hS' : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 εS := fun ε hε =>
    ⟨hε.1, (hSV ε hε).trans_le (min_le_left _ _)⟩
  have hU' : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 εU := fun ε hε =>
    ⟨hε.1, (hSV ε hε).trans_le (min_le_right _ _)⟩
  have h2 : ∀ ε ∈ Ioo 0 εM, ε < ε₂ := fun ε hε =>
    hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have h3 : ∀ ε ∈ Ioo 0 εM, ε < ε₃ := fun ε hε =>
    hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have h64 : ∀ ε ∈ Ioo 0 εM, ε < 1 / 64 := fun ε hε =>
    hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have hq0 : 0 < κ / (C - C / 2 + κ) := div_pos hκ (by linarith)
  have hq1 : κ / (C - C / 2 + κ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hθ₀ : 0 < Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2 := by
    have := Real.log_pos (one_lt_inv₀ hq0 |>.mpr hq1)
    have := Real.log_pos hlam
    positivity
  -- (3) the band of the guarded labels contains every transfer label
  have hg₁ : 1 / 4 + ρg + 1 / 128 ≤ γ₁ * 1 + (γ₂ * 1 - γ₁ * 1) / 4 := by linarith
  have hg₂ : γ₂ * 1 - (γ₂ * 1 - γ₁ * 1) / 4 + 1 / 128 ≤ 4 - ρg := by linarith
  have hlev : ∀ ε ∈ Ioo 0 εM, ∀ j ∈ Jf ε, (64 : ℝ) ^ j ≤ 2 * (1 / 128) := fun ε hε j hj => by
    have hjW := (hJf ε hε.1 (h64 ε hε)).1 hj
    have := hjW.2
    have := h64 ε hε
    linarith
  exact t21r5r4_transferCountData_assembled p hQ Dcomp Ecan
    (fun g => s21GuardWork p.d (Work g) ρg) W₁ W₂ uf (fun ε => ε ^ bexp / 16)
    (fun ε => ε ^ bexp)
    Jf Ev F (CM := max CM 0)
    hk hC hκ hlam ha hℓ₀ hAH hθ₀ (by positivity : (0 : ℝ) ≤ pStar / 16)
    (by positivity : (0 : ℝ) ≤ pStar / 16)
    (by linarith : pStar / 8 + pStar / 16 + pStar / 16 ≤ pStar / 4) hεM0 (le_max_right _ _) hα0
    hα1 hK hκ₂ hγ' hdecay hH hcomp
    (fun ε hε => ((hTF ε (h1 ε hε)).1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hε.1.le _)))
    (fun ε hε => by
      obtain ⟨-, hu1, hu2⟩ := hTF ε (h1 ε hε)
      obtain ⟨hJW, hJG, hJd⟩ := hJf ε hε.1 (h64 ε hε)
      obtain ⟨B, hB, hBsub⟩ := hTJ ε (h4 ε hε) (Jf ε) hJW hJG hJd
      refine ⟨hu1, hu2, B, hB, fun g hg => ?_⟩
      rcases hBsub hg with hb | hv
      · exact Or.inl hb
      · exact Or.inr (t21r5r4g_shellNMM_guard hρgm zero_le_one (hlev ε hε) hg₁ hg₂ hv))
    (fun ε hε => (hJf ε hε.1 (h64 ε hε)).1)
    (fun ε hε => hlowS ε hε.1 (h2 ε hε))
    (fun ε hε => hsideS ε hε.1 (h3 ε hε))
    (fun ε hε => (measure_mono (fun g (hg : g ∈ {g : Distribution p.d | ¬ S21UpperEnv p
        (Ecan g).toExtMetric g (s21GuardWork p.d (Work g) ρg) C κ lam a ρg (Jf ε)}) =>
        show g ∈ {g : Distribution p.d | ¬ S21UpperEnvG p (Ecan g).toExtMetric g (Work g) C κ lam a
          ρg (Jf ε)} from fun hG => hg (s21_upperEnv_guard_of_G hG))).trans
      (henvU ε (hU' ε hε)))
    (fun g z j hw => hgrid g z j hw.1)
    (fun ε hε g e b V he hb hV h2k hd => hmap ε (hS' ε hε) g e b V he hb hV h2k
      (t21r5r4g_binDataM_mono (fun _ _ hw => hw.1) hd)) hEv
    (fun ε hε e he b hb m hm => hinv ε (hS' ε hε) e he b hb m hm) hF
    (fun ε hε e he b hb m hm => hshift ε (hS' ε hε) e he b hb m hm)

/-- **The unguarded bundle through the guarded consumer** (consistency: `t21r5_transferCountDataR4`
is recovered from `t21r5_transferCountDataR4G` and the bridge). -/
theorem t21r5_transferCountDataR4_viaG (p : Parameters) (Ecan Dcomp : Rule p)
    (hE : Strong p Ecan)
    {C AH pStar κc : ℝ} (hC : 0 < C) (hAH : 0 < AH) (hpStar : 0 < pStar) (hκc : 0 ≤ κc)
    (hcomp : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y))
    (hcan : S21CanonicalSlackDensity (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric)
      (s21Unit p) (fun R g => s21Unit p R 0 g) C (C / 2) κc 64 AH)
    (hin : T21R5InputR4 p Ecan Dcomp C AH) :
    S21TransferCountData (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
      (fun g => (Ecan g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0) :=
  t21r5_transferCountDataR4G p Ecan Dcomp hE hC hAH hpStar hκc hcomp hcan
    (t21r5r4g_inputR4G_of_R4 hin)

/-! ### Field-level forms with the guarded tail -/

/-- **T2 discharges both attachment conjuncts of `T21R5InputR4G` at band collars** (copy of
`t21r5r4_inputR4_of_tail_bands` with the guarded tail): collars `V_i = {β_i ≤ ρ ≤ β_i'}` and buffer bands
`U_i = {a_i ≤ ρ ≤ b_i}` with `65/64 ≤ β₁`, `a₁ < β₁ < β₁' < b₁ ≤ γ₁ < γ₂ ≤ a₂ < β₂ < β₂' < b₂`,
`β₂' ≤ 127/64`, `1/4 ≤ a₁`, `b₂ ≤ 4` (F3-U: `b₁ ≤ γ₁`, `γ₂ ≤ a₂`); the attachment conjuncts by
`t2att_midMenuInput_band` (T2), so the bundle follows from its tail, the shape and its constants. -/
theorem t21r5r4g_inputR4G_of_tail_bands (p : Parameters) {Ecan Dcomp : Rule p}
    (hcan : Canonical p Ecan) (hE : Strong p Ecan) {C AH : ℝ} (hC : 0 < C)
    (hcomp : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y))
    {β₁ β₁' β₂ β₂' γ₁ γ₂ a₁ b₁ a₂ b₂ : ℝ} (h65 : 65 / 64 ≤ β₁) (hβ₁ : β₁ < β₁')
    (hβ₁b : β₁' < b₁) (hb₁γ : b₁ ≤ γ₁) (hγ : γ₁ < γ₂) (hγa₂ : γ₂ ≤ a₂) (ha₂β : a₂ < β₂)
    (hβ₂ : β₂ < β₂') (h127 : β₂' ≤ 127 / 64) (ha₁ : 1 / 4 ≤ a₁) (ha₁β : a₁ < β₁)
    (hb₂β : β₂' < b₂) (hb₂ : b₂ ≤ 4)
    {κ lam a bexp : ℝ} (hbexp : 1 ≤ bexp) (hκ : 0 < κ) (hlam : 1 < lam) (ha : 0 < a)
    (P : T21R5ProfileShape p.d) {aG εA cR qR Hr c₁ b₀ ε₀ : ℝ} {Rsh : ℕ → ℝ}
    (haG : 0 < aG) (hεA : 0 < εA) (hcR : 0 < cR) (hcRC : cR < C) (hqR : qR = εA / (cR + εA))
    (hHr : 0 ≤ Hr) (hc₁ : 0 ≤ c₁) (hc₁C : c₁ < C) (hb₀ : 0 < b₀) (hε₀ : 0 ≤ ε₀)
    (hRsh : StrictMono Rsh) (hRsh' : ∀ k, 3 < Rsh k ∧ Rsh k < 15 / 4)
    (htail : T21R5R4TailG p Ecan Dcomp C AH γ₁ γ₂ (t2attBand p.d β₁ β₁') (t2attBand p.d β₂ β₂')
      (t2attBand p.d a₁ b₁) (t2attBand p.d a₂ b₂) κ lam a bexp P aG εA cR qR Hr c₁ b₀ ε₀ Rsh) :
    T21R5InputR4G p Ecan Dcomp C AH := by
  refine ⟨β₁, β₁', β₂, β₂', γ₁, γ₂, t2attBand p.d β₁ β₁', t2attBand p.d β₂ β₂',
    t2attBand p.d a₁ b₁, t2attBand p.d a₂ b₂, κ, lam, a, bexp, P, aG, εA, cR, qR, Hr, c₁, b₀, ε₀,
    Rsh, by linarith, hβ₁, by linarith, hβ₂, by linarith, by linarith, hγ, ?_, ?_, ?_, ?_, ?_, ?_,
    t2att_band_isCompact (by linarith) (by linarith),
    t2att_band_isCompact (by linarith) (by linarith),
    t2att_band_isCompact ha₁ (by linarith), t2att_band_isCompact (by linarith) hb₂, ?_, ?_, ?_, ?_,
    hbexp, hκ, hlam, ha, haG, hεA, hcR, hcRC, hqR, hHr, hc₁, hc₁C, hb₀, hε₀, hRsh, hRsh',
    t2att_midMenuInput_band p hcan hE hC hcomp ha₁ ha₁β h65 hβ₁.le (by linarith) hβ₁b
      (by linarith),
    t2att_midMenuInput_band p hcan hE hC hcomp (by linarith) ha₂β (by linarith) hβ₂.le h127 hb₂β
      hb₂,
    htail⟩
  · intro x h1 h2; exact ⟨by linarith, by linarith⟩
  · intro x h1 h2; exact ⟨by linarith, by linarith⟩
  · intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx; linarith [hx.2]
  · intro x hx; linarith [hx.1]
  · intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩


namespace Interfaces

/-- **Field 3's field with the guarded environment** (`T21R5InputFieldR4` with `T21R5InputR4G`): for every canonical,
strong, normalized `Ecan`, strong competitor, optimal constant and positive-probability template,
caps `AH` above any threshold at which `T21R5InputR4` holds. -/
def T21R5InputFieldR4G (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
    ∀ Dcomp : Rule p, Strong p Dcomp → ∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
      ∀ τ, 0 < normLGFLaw p.d (i15S21Template p Ecan Dcomp C τ) →
        ∀ AH₀ : ℝ, ∃ AH : ℝ, AH₀ ≤ AH ∧ 0 < AH ∧ T21R5InputR4G p Ecan Dcomp C AH

/-- The field form of the bridge `t21r5r4g_inputR4G_of_R4` (the guarded field asks less). -/
theorem t21r5r4g_inputFieldR4G_of_R4 (p : Parameters) (h : T21R5InputFieldR4 p) :
    T21R5InputFieldR4G p := by
  intro Ecan hCan hE hN Dcomp hD C hopt τ hτ AH₀
  obtain ⟨AH, h1, h2, hin⟩ := h Ecan hCan hE hN Dcomp hD C hopt τ hτ AH₀
  exact ⟨AH, h1, h2, t21r5r4g_inputR4G_of_R4 hin⟩

/-- **The guarded field as `Theorem12OpenInputs6.transferCount`**: `T21R5InputFieldR4G` gives
`Asm6TransferCountField` (with `pStar := pS₀`), by `t21r5_transferCountDataR4G` (copy of
`t21r5r4a_asm6TransferCountField`). -/
theorem t21r5r4g_asm6TransferCountField (p : Parameters) (h : T21R5InputFieldR4G p) :
    Asm6TransferCountField p := by
  intro Ecan hCan hE hN Dcomp hD C hopt τ hτ κc AH₀ pS₀ hκc hpS₀
  obtain ⟨AH, hAH₀, hAH, hin⟩ := h Ecan hCan hE hN Dcomp hD C hopt τ hτ AH₀
  exact ⟨AH, pS₀, hAH₀, hpS₀, le_rfl, fun hcan =>
    t21r5_transferCountDataR4G p Ecan Dcomp hE hopt.1 hAH hpS₀ hκc.le hopt.2.1 hcan hin⟩

/-- **`T21R5TailFieldBandsR4` with the guarded tail** `T21R5R4TailG` (QAUDIT-9 H′): what remains of
`T21R5InputFieldR4G` once T2 has discharged the attachment conjuncts (T3's conjuncts:
`t21r5w2_workEnv_bundleG`; T4: the steps and `hcert`). -/
def T21R5TailFieldBandsR4G (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
    ∀ Dcomp : Rule p, Strong p Dcomp → ∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
      ∀ τ, 0 < normLGFLaw p.d (i15S21Template p Ecan Dcomp C τ) →
        ∀ AH₀ : ℝ, ∃ AH : ℝ, AH₀ ≤ AH ∧ 0 < AH ∧
          ∃ (β₁ β₁' β₂ β₂' γ₁ γ₂ a₁ b₁ a₂ b₂ κ lam a bexp : ℝ) (P : T21R5ProfileShape p.d)
            (aG εA cR qR Hr c₁ b₀ ε₀ : ℝ) (Rsh : ℕ → ℝ),
          65 / 64 ≤ β₁ ∧ β₁ < β₁' ∧ β₁' < b₁ ∧ b₁ ≤ γ₁ ∧ γ₁ < γ₂ ∧ γ₂ ≤ a₂ ∧ a₂ < β₂ ∧
          β₂ < β₂' ∧ β₂' ≤ 127 / 64 ∧ 1 / 4 ≤ a₁ ∧ a₁ < β₁ ∧ β₂' < b₂ ∧ b₂ ≤ 4 ∧
          1 ≤ bexp ∧ 0 < κ ∧ 1 < lam ∧ 0 < a ∧
          0 < aG ∧ 0 < εA ∧ 0 < cR ∧ cR < C ∧ qR = εA / (cR + εA) ∧ 0 ≤ Hr ∧ 0 ≤ c₁ ∧ c₁ < C ∧
          0 < b₀ ∧ 0 ≤ ε₀ ∧ StrictMono Rsh ∧ (∀ k, 3 < Rsh k ∧ Rsh k < 15 / 4) ∧
          T21R5R4TailG p Ecan Dcomp C AH γ₁ γ₂ (t2attBand p.d β₁ β₁') (t2attBand p.d β₂ β₂')
            (t2attBand p.d a₁ b₁) (t2attBand p.d a₂ b₂) κ lam a bexp P aG εA cR qR Hr c₁ b₀ ε₀ Rsh

/-- **T2's discharge for `T21R5InputR4G` in field form** (`t21r5r4g_inputR4G_of_tail_bands`). -/
theorem t21r5r4g_inputFieldR4G_of_tailFieldBandsR4G (p : Parameters)
    (h : T21R5TailFieldBandsR4G p) : T21R5InputFieldR4G p := by
  intro Ecan hCan hE hN Dcomp hD C hopt τ hτ AH₀
  obtain ⟨AH, h1, h2, β₁, β₁', β₂, β₂', γ₁, γ₂, a₁, b₁, a₂, b₂, κ, lam, a, bexp, P, aG, εA, cR, qR,
    Hr, c₁, b₀, ε₀, Rsh, h65, hβ₁, hβ₁b, hb₁γ, hγ, hγa₂, ha₂β, hβ₂, h127, ha₁, ha₁β, hb₂β, hb₂,
    hbexp, hκ, hlam, ha, haG, hεA, hcR, hcRC, hqR, hHr, hc₁, hc₁C, hb₀, hε₀, hRsh, hRsh',
    htail⟩ := h Ecan hCan hE hN Dcomp hD C hopt τ hτ AH₀
  exact ⟨AH, h1, h2, t21r5r4g_inputR4G_of_tail_bands p hCan hE hopt.1 hopt.2.1 h65 hβ₁ hβ₁b hb₁γ
    hγ hγa₂ ha₂β hβ₂ h127 ha₁ ha₁β hb₂β hb₂ hbexp hκ hlam ha P haG hεA hcR hcRC hqR hHr hc₁ hc₁C
    hb₀ hε₀ hRsh hRsh' htail⟩

/-- **Field 3 from the guarded tail at band collars, in `Theorem12OpenInputs6`'s form.** -/
theorem t21r5r4g_asm6TransferCountField_of_tailFieldBandsR4G (p : Parameters)
    (h : T21R5TailFieldBandsR4G p) : Asm6TransferCountField p :=
  t21r5r4g_asm6TransferCountField p (t21r5r4g_inputFieldR4G_of_tailFieldBandsR4G p h)

end Interfaces

end PositiveQMetric

#print axioms PositiveQMetric.s21_upperEnvG_of_upperEnv
#print axioms PositiveQMetric.s21_upperEnv_guard_of_G
#print axioms PositiveQMetric.s21_upperEnvG_iff_of_band
#print axioms PositiveQMetric.t21r5r4g_shellNMM_guard
#print axioms PositiveQMetric.t21r5r4g_binDataM_mono
#print axioms PositiveQMetric.t21r5r4g_tailG_of_tail
#print axioms PositiveQMetric.t21r5r4g_inputR4G_of_R4
#print axioms PositiveQMetric.t21r5_transferCountDataR4G
#print axioms PositiveQMetric.t21r5_transferCountDataR4_viaG
#print axioms PositiveQMetric.t21r5r4g_inputR4G_of_tail_bands
#print axioms PositiveQMetric.Interfaces.t21r5r4g_inputFieldR4G_of_R4
#print axioms PositiveQMetric.Interfaces.t21r5r4g_asm6TransferCountField
#print axioms PositiveQMetric.Interfaces.t21r5r4g_inputFieldR4G_of_tailFieldBandsR4G
#print axioms PositiveQMetric.Interfaces.t21r5r4g_asm6TransferCountField_of_tailFieldBandsR4G
