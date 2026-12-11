import PositiveQMetric.S18.C7ProfBridge
import PositiveQMetric.S18.O15ExChain
import PositiveQMetric.S18.T18PDc3a

/-!
# C7-Rev2: field 4's C7 plan, mechanical fixes after AUD-KR-1 / AUD-KR-2 (QAUDIT-9 §K″, ruling Q64)

* **O9 at the record's profile — PROVED** (AUD-KR-2 F2). The chain sum of `t18ChainEnv` does not
  depend on the profile (each term is `q^t · s · (⨆ num)/s`, `c7r2_chainTerm_eq`), so the envelope
  transfers from `D`'s profile `cD` to `E`'s profile `c` with `AHc ↦ Kc·AHc` when `cD ≤ Kc·c`
  (`c7r2_chainEnv_transfer`, `c7r2_exChainD_transfer`). With the proved bridge
  `c7r_profileBridge_holds` and O15-Ex's corrected chain bound `o15ex_chainBound` (`εc ≤ εc₀`, window
  depth `N ≥ d + 1`): `c7r2_chainBound_E`. With O15-Ex's assembly `o15ex_hEx` and the competitor's
  macro member `o15ex_macro_of_upper` (Corollary 13.9's upper comparison), the record's whole common
  event at `E`'s profile: `c7r2_hEx_E`.
* **The per-label failure budget at `q₀/5`** (AUD-KR-1 F3(b)): `c7r2_label_failure_union` (four parts
  of the Work at `q₀/5` each, and O17's occupation event at `q₀/5`).
* **Per-point level selection** (AUD-KR-1 F2; paper 4423–4426): D3a's label geometry with the chain
  environment as a third per-point density hypothesis, `c7r2_labelGeometryEnv` — every central time
  carries a label whose own site and own level `j + 1` have the envelope. Density `1/32` per point
  and window `≥ 32` leave room for the working half-density and the capped span event. Its input in
  the lattice form the paper uses ("at every point"): `c7r2_chainPt_of_lattice`; the probabilistic
  producer is the open per-point obligation `T18F4O9PtC7` (it does **not** follow from the per-centre
  O9: the label's site changes with the level), stated at `D`'s profile and transferred to `E`'s by
  `c7r2_chainPtEvent_transfer`. The envelope rides along D3c's heavy-bin step through the strengthened
  working predicate (`c7r2_labelAt_withEnv`, `c7r2_env_of_labelAt_withEnv`).

* **§L folded in** (Fable consult QAUDIT-9g): §L2's mesoscopic depth `c7Nν`; O9 and O9-Pt restated at
  that depth (`T18F4O9NuC7`, open sub-item O9-ν: the depth varies with `ε`; `c7r2_chainBoundNu_E`,
  `c7r2_chainPt_E` at `E`'s profile, proved from them); §L1's corrected O6C7r `T18F4O6C7rB`
  (restoration at the base field, no `e^{ξ fb}`), typechecked, open.

Report: `planning/reports/C7-Design.md` (§ C7-Rev2).
-/

set_option autoImplicit false
noncomputable section

namespace PositiveQMetric

open Set MeasureTheory
open scoped _root_.ENNReal
open Assembly Interfaces HigherDimLQGMetric

/-! ## O9 at the record's profile (AUD-KR-2 F2) -/

/-- **A chain term does not depend on the unit**: `ofReal(a·s) · localCoreExcess(…, s) =
ofReal a · ⨆ (numerator)` for `s > 0`, `a ≥ 0`. -/
theorem c7r2_chainTerm_eq {d : ℕ} (ρ : Space d → Space d → ℝ≥0∞) (K hole outer : Set (Space d))
    (εc : ℝ) {a s : ℝ} (ha : 0 ≤ a) (hs : 0 < s) :
    ENNReal.ofReal (a * s) * S15.localCoreExcess ρ K hole outer εc s =
      ENNReal.ofReal a * ⨆ (x : (S15.CurveCode d × S15.CurveCode d) × ℕ)
        (_ : S15.AdmissiblePair ρ K hole outer x),
        (S15.codeSetDist ρ K x.1.1 x.1.2 -
          ENNReal.ofReal εc * (S15.codeLen ρ x.1.1 + S15.codeLen ρ x.1.2)) := by
  unfold S15.localCoreExcess S15.coreExcessValue
  rw [ENNReal.mul_iSup, ENNReal.mul_iSup]
  refine iSup_congr fun x => ?_
  rw [ENNReal.mul_iSup, ENNReal.mul_iSup]
  refine iSup_congr fun _ => ?_
  rw [ENNReal.ofReal_mul ha, mul_assoc,
    ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top]

/-- Units are positive for a positive profile. -/
theorem c7r2_unit_pos {p : Parameters} {c : ℝ → ℝ} (hc : ∀ r, 0 < r → 0 < c r) {r : ℝ}
    (hr : 0 < r) (z : Space p.d) (h : Distribution p.d) : 0 < i11RawUnit p c r z h :=
  mul_pos (hc r hr) (Real.exp_pos _)

/-- **The chain envelope transfers between profiles** (`cD ≤ Kc·c`): the weighted sum is the same
for both units, and the right side grows from `AHc·u_{cD}` to `Kc·AHc·u_c`. -/
theorem c7r2_chainEnv_transfer {p : Parameters} (D : Rule p) {c cD : ℝ → ℝ} {Kc : ℝ}
    (hc : ∀ r, 0 < r → 0 < c r) (hcD : ∀ r, 0 < r → 0 < cD r)
    (hK : ∀ r, 0 < r → cD r ≤ Kc * c r) {εc AHc : ℝ} (hεc : 0 ≤ εc) (hAHc : 0 ≤ AHc)
    (R : ℝ) (h : Distribution p.d) (x' : Space p.d) (j₀ j : ℤ)
    (H : t18ChainEnv p D cD εc AHc R h x' j₀ j) : t18ChainEnv p D c εc (Kc * AHc) R h x' j₀ j := by
  unfold t18ChainEnv at H ⊢
  have hq : ∀ m : ℕ, 0 ≤ (εc / (1 + εc)) ^ m := fun m => pow_nonneg (by positivity) m
  have hpow : ∀ k : ℤ, (0 : ℝ) < (64 : ℝ) ^ k := fun k => zpow_pos (by norm_num) k
  have hsum : ∀ k ∈ Finset.range (j₀ - j).toNat,
      ENNReal.ofReal ((εc / (1 + εc)) ^ ((j₀ - j).toNat - 1 - k) *
          i11RawUnit p c ((64 : ℝ) ^ (j₀ - k - 1)) x' h) *
        S15.localCoreExcess
          (S15.localRho (D h).toExtMetric
            (S15.annulusBox x' (4 * (64 : ℝ) ^ (j₀ - k - 1)) (4 * (64 : ℝ) ^ (j₀ - k))))
          (S15.annulusBox x' (4 * (64 : ℝ) ^ (j₀ - k - 1)) (4 * (64 : ℝ) ^ (j₀ - k)) ∩
            cappedConstraint 0 R)
          (HigherDimLFPP.DGZ.cbox x' (4 * (64 : ℝ) ^ (j₀ - k - 1)))
          (HigherDimLFPP.DGZ.obox x' (4 * (64 : ℝ) ^ (j₀ - k))) εc
          (i11RawUnit p c ((64 : ℝ) ^ (j₀ - k - 1)) x' h) =
      ENNReal.ofReal ((εc / (1 + εc)) ^ ((j₀ - j).toNat - 1 - k) *
          i11RawUnit p cD ((64 : ℝ) ^ (j₀ - k - 1)) x' h) *
        S15.localCoreExcess
          (S15.localRho (D h).toExtMetric
            (S15.annulusBox x' (4 * (64 : ℝ) ^ (j₀ - k - 1)) (4 * (64 : ℝ) ^ (j₀ - k))))
          (S15.annulusBox x' (4 * (64 : ℝ) ^ (j₀ - k - 1)) (4 * (64 : ℝ) ^ (j₀ - k)) ∩
            cappedConstraint 0 R)
          (HigherDimLFPP.DGZ.cbox x' (4 * (64 : ℝ) ^ (j₀ - k - 1)))
          (HigherDimLFPP.DGZ.obox x' (4 * (64 : ℝ) ^ (j₀ - k))) εc
          (i11RawUnit p cD ((64 : ℝ) ^ (j₀ - k - 1)) x' h) := by
    intro k _
    rw [c7r2_chainTerm_eq _ _ _ _ _ (hq _) (c7r2_unit_pos hc (hpow _) x' h),
      c7r2_chainTerm_eq _ _ _ _ _ (hq _) (c7r2_unit_pos hcD (hpow _) x' h)]
  rw [Finset.sum_congr rfl hsum]
  refine H.trans (ENNReal.ofReal_le_ofReal ?_)
  have hu : i11RawUnit p cD ((64 : ℝ) ^ j) x' h ≤ Kc * i11RawUnit p c ((64 : ℝ) ^ j) x' h := by
    unfold i11RawUnit
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hK _ (hpow j)) (Real.exp_pos _).le
  calc AHc * i11RawUnit p cD ((64 : ℝ) ^ j) x' h
      ≤ AHc * (Kc * i11RawUnit p c ((64 : ℝ) ^ j) x' h) := mul_le_mul_of_nonneg_left hu hAHc
    _ = Kc * AHc * i11RawUnit p c ((64 : ℝ) ^ j) x' h := by ring

/-- **The chain failure event transfers** (density form): failing at `c` with `Kc·AHc` implies
failing at `cD` with `AHc`. -/
theorem c7r2_exChainD_transfer {p : Parameters} (D : Rule p) {c cD : ℝ → ℝ} {Kc : ℝ}
    (hc : ∀ r, 0 < r → 0 < c r) (hcD : ∀ r, 0 < r → 0 < cD r)
    (hK : ∀ r, 0 < r → cD r ≤ Kc * c r) {εc AHc : ℝ} (hεc : 0 ≤ εc) (hAHc : 0 ≤ AHc) (N : ℕ)
    {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    t18ExChainD p D c εc (Kc * AHc) N ε R ⊆ t18ExChainD p D cD εc AHc N ε R := by
  intro h hh hgood
  apply hh
  intro x' hx'
  refine le_trans (Nat.mul_le_mul_left 16 (Set.ncard_le_ncard ?_
    ((s4c_scaleWin_finite hε hR).subset fun j hj => hj.1))) (hgood x' hx')
  intro j ⟨hj, hbad⟩
  exact ⟨hj, fun H => hbad (c7r2_chainEnv_transfer D hc hcD hK hεc hAHc R h x' _ _ H)⟩

/-- **O9 at the record's profile** (AUD-KR-2 F2; the corrected O9 of O15-Ex, transferred): for a
canonical `PreStrong` pair and a rescaling profile `c` of `E`, there is `εc₀ > 0` such that for
every `εc ∈ (0, εc₀]` some `AHc ≥ 0` makes the chain failure (density form, window depth
`N ≥ d + 1`) at `c` small. No open input. -/
theorem c7r2_chainBound_E (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) :
    ∃ εc₀ : ℝ, 0 < εc₀ ∧ ∀ εc : ℝ, 0 < εc → εc ≤ εc₀ → ∃ AHc : ℝ, 0 ≤ AHc ∧
      ∀ N : ℕ, p.d + 1 ≤ N → O15ExChainBound p D c εc AHc N := by
  obtain ⟨cD, hcD, Kc, hKc1, hKc⟩ := c7r_profileBridge_holds p hQ hD hDpre hE hEpre c hc
  obtain ⟨εc₀, hεc₀, H⟩ := o15ex_chainBound p hQ hD hDpre hcD
  refine ⟨εc₀, hεc₀, fun εc hεc hεc₀' => ?_⟩
  obtain ⟨AHc, hAHc, H⟩ := H εc hεc hεc₀'
  refine ⟨Kc * AHc, mul_nonneg (by linarith) hAHc, fun N hN pUp hpUp => ?_⟩
  obtain ⟨ε₀, hε₀, H⟩ := H N hN pUp hpUp
  refine ⟨ε₀, hε₀, fun ε hε R hR => ?_⟩
  refine le_trans (measureReal_mono (c7r2_exChainD_transfer D (fun r hr => (hc r hr).1)
    (fun r hr => (hcD r hr).1) (fun r hr => (hKc r hr).1) hεc.le hAHc N hε.1 hR)) (H ε hε R hR)

/-- **The record's whole common event at `E`'s profile** (`hEx`): O15-Ex's assembly `o15ex_hEx` with
the competitor's macro member from Corollary 13.9's upper comparison (`o15ex_macro_of_upper`) and the
chain member `c7r2_chainBound_E`. No open input. -/
theorem c7r2_hEx_E (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) :
    ∃ εc₀ : ℝ, 0 < εc₀ ∧ ∀ εc : ℝ, 0 < εc → εc ≤ εc₀ → ∃ AHc : ℝ, 0 ≤ AHc ∧
    ∃ C b r₁ lam θ : ℝ, ∃ k₀ : ℕ, 0 < C ∧ 1 < b ∧ 0 < r₁ ∧ b * r₁ ≤ 1 / 16 ∧ 1 ≤ lam ∧ 0 < θ ∧
      ∀ pUp : ℝ, 0 < pUp → ∃ ℓ : ℝ, 0 < ℓ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ Nc : ℕ, p.d + 1 ≤ Nc →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ R : ℝ, 0 < R →
          (i11Law p).real (t18ExR5 p D c ℓ C b (r₁ * R) lam (⌈θ * N⌉₊ - k₀) (⌈θ * N⌉₊ - k₀) N N
            εc AHc Nc (t18pdc3cB0 p) ε R) ≤ pUp / 48 := by
  have H : XferS11InputsA p := s21sq_xferA_of_pos p hQ
  have est : UniformEstimates p := s09_uniformEstimates_holds p hQ
  obtain ⟨c₀, C₀, hc₀, -, hup, -⟩ := S15.t13acm_pairCor139A p H est D E hD hDpre hE hEpre
  have hup' : UpperConst (i11Law p) (i11Metric D) (i11Metric E) (C₀ + 1) := by
    refine ⟨by linarith [hup.1], ?_⟩
    filter_upwards [hup.2] with h hh x y
    refine (hh x y).trans ?_
    gcongr
    linarith
  have hMac := o15ex_macro_of_upper p hQ hc (by linarith [hup.1]) hup'
  obtain ⟨εc₀, hεc₀, hch⟩ := c7r2_chainBound_E p hQ hD hDpre hE hEpre hc
  obtain ⟨C, b, r₁, lam, θ, k₀, hC, hb, hr₁, hbr₁, hlam, hθ, HX⟩ :=
    o15ex_hEx p hQ hD hDpre hE hc hMac
  refine ⟨εc₀, hεc₀, fun εc hεc hεc₀' => ?_⟩
  obtain ⟨AHc, hAHc, hch⟩ := hch εc hεc hεc₀'
  refine ⟨AHc, hAHc, C, b, r₁, lam, θ, k₀, hC, hb, hr₁, hbr₁, hlam, hθ, fun pUp hpUp => ?_⟩
  obtain ⟨ℓ, hℓ, N₀, HN⟩ := HX pUp hpUp
  exact ⟨ℓ, hℓ, N₀, fun N hN Nc hNc => HN N hN εc AHc Nc (hch Nc hNc)⟩

/-! ## The per-label failure budget (AUD-KR-1 F3(b)) -/

/-- **Five parts at `q₀/5`**: the Work's four parts (event-only restoration, environment, the two
crossings) and O17's occupation event, each at `q₀/5`, bound the label's failure by `q₀`. -/
theorem c7r2_label_failure_union (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (aH aO AH : ℝ)
    (K : T18C7Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (z : Space p.d) (j : ℤ)
    {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hev : i11Law p {h | ¬ t18pdc3bWork p D E Θ h z (j + 1)} ≤ ENNReal.ofReal (q₀ / 5))
    (henv : i11Law p {h | ¬ t18ArmEnvC7 p D c K z ((64 : ℝ) ^ (j + 1)) h} ≤
      ENNReal.ofReal (q₀ / 5))
    (hcr₁ : i11Law p {h | ¬ MiddleShellLowerCrossing (D h).toExtMetric z ((64 : ℝ) ^ (j + 1) / 2)
      (aH * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z h)} ≤ ENNReal.ofReal (q₀ / 5))
    (hcr₂ : i11Law p {h | ¬ MiddleShellLowerCrossing (D h).toExtMetric z (4 * (64 : ℝ) ^ (j + 1))
      (aO * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z h)} ≤ ENNReal.ofReal (q₀ / 5))
    (hocc : i11Law p (c7OccEvent p D c K AH z ((64 : ℝ) ^ (j + 1)))ᶜ ≤ ENNReal.ofReal (q₀ / 5)) :
    i11Law p ({h | ¬ t18WorkC7 p D E c aH aO K Θ h z j} ∪
      (c7OccEvent p D c K AH z ((64 : ℝ) ^ (j + 1)))ᶜ) ≤ ENNReal.ofReal q₀ := by
  have e : q₀ / 5 = 4 * q₀ / 5 / 4 := by ring
  rw [e] at hev henv hcr₁ hcr₂
  have hW := c7r_work_marginal_union p D E c aH aO K Θ z j (by positivity) hev henv hcr₁ hcr₂
  calc i11Law p ({h | ¬ t18WorkC7 p D E c aH aO K Θ h z j} ∪
        (c7OccEvent p D c K AH z ((64 : ℝ) ^ (j + 1)))ᶜ)
      ≤ ENNReal.ofReal (4 * q₀ / 5) + ENNReal.ofReal (q₀ / 5) :=
        (measure_union_le _ _).trans (add_le_add hW hocc)
    _ = ENNReal.ofReal q₀ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-! ## Per-point level selection (AUD-KR-1 F2; paper 4423–4426) -/

open Classical in
/-- **D3a with the chain environment at each label's own site and level** (AUD-KR-1 F2's repair:
"put the own-centre chain env into the per-point level selection"). As `t18pdc3a_labelGeometry`,
with a third per-point density hypothesis `hchainPt`: at every point `x` of `K_{0,R}`, at most
`1/32` of the window's levels `j` have a working site `z` near `x` (`|x − z|_∞ < 64^j/2`) whose
label site `gOf j z` lacks the environment `Env` at the label level `j + 1`; and a window of at
least `32` levels. Then every central time carries a D3a label `(j, g)` with `Env g (j + 1)`. -/
theorem c7r2_labelGeometryEnv {d : ℕ} (A : ExtMetric (Space d)) (s : ℝ → Space d → ℝ)
    (Work : Space d → ℤ → Prop) (gOf : ℤ → Space d → Space d) (G : Set ℤ) (Env : Space d → ℤ → Prop)
    {aH AH Lcap ρ ε R sR ℓ C b r₀ L : ℝ} {N₁ n₁ N₂ n₂ : ℕ}
    (hR : 0 < R) (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) (hsR : 0 < sR)
    (hC : 0 ≤ C) (hb : 1 < b) (hr₀ : 0 < r₀) (hbr₀ : b * r₀ ≤ R / 16)
    (hρ98 : ρ ≤ 9 / 8) (hρsep : ρ * R ≤ r₀ / b ^ N₁)
    (hocc : (C / (1 + C)) ^ n₁ * Lcap < ℓ / 4)
    (hW32 : 32 ≤ (scaleWin ε R).ncard)
    (Q : ℝ → cappedConstraint (0 : Space d) R)
    (hgeo : ConstrainedGeodesic A (cappedConstraint (0 : Space d) R) Q 0 L)
    (hunit : HasUnitSpeedOn (A.pt ∘ fun τ => (Q τ : Space d)) (Icc 0 L))
    (hcont : ContinuousOn (fun τ => (Q τ : Space d)) (Icc 0 L))
    (hx : cubicalRadius (Q 0 : Space d) ≤ 5 * R / 4)
    (hy : 7 * R / 4 ≤ cubicalRadius (Q L : Space d))
    (hcap : L ≤ Lcap * sR)
    (hdens : T18PDbMarginalDenseAt G ε R) (hhalf : T18PDbWorkingHalfDensity Work G ε R)
    (hspan : CappedSpanEvent A s AH Lcap ρ R ε sR)
    (hchainPt : ∀ x ∈ cappedConstraint (0 : Space d) R,
      32 * {j ∈ scaleWin ε R | ¬ ∀ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 →
        Work z j → Env (gOf j z) (j + 1)}.ncard ≤ (scaleWin ε R).ncard)
    (hWork : T18PDc3aWorkCrossing A s Work gOf aH)
    (hmac : ∀ a c : Space d, cubicalRadius a = 11 * R / 8 → cubicalRadius c = 13 * R / 8 →
      ENNReal.ofReal (ℓ * sR) ≤ A (a, c))
    (hshell₁ : ∀ w : Space d, R ≤ cubicalRadius w → cubicalRadius w ≤ 2 * R →
      n₁ ≤ ((Finset.range N₁).filter fun k =>
        t18pdc3aShellGood A (cappedConstraint (0 : Space d) R) C b r₀ w k).card)
    (hshell₂ : ∀ w : Space d, R ≤ cubicalRadius w → cubicalRadius w ≤ 2 * R →
      n₂ ≤ ((Finset.range N₂).filter fun k =>
        t18pdc3aShellGood A (cappedConstraint (0 : Space d) R) C b r₀ w k).card) :
    ∃ u v : ℝ, 0 ≤ u ∧ u < v ∧ v ≤ L ∧ ℓ * sR ≤ v - u ∧
      (∀ τ ∈ Icc u v, 11 * R / 8 ≤ cubicalRadius (Q τ : Space d) ∧
        cubicalRadius (Q τ : Space d) ≤ 13 * R / 8) ∧
      ∀ t ∈ Icc (u + (v - u) / 4) (u + 3 * (v - u) / 4), ∃ j : ℤ, ∃ g : Space d,
        T18PDc3aLabelAt A s Work gOf G aH AH ε R C b r₀ N₂ n₂ (fun τ => (Q τ : Space d)) L u v t
          j g ∧ Env g (j + 1) := by
  set P : ℝ → Space d := fun τ => (Q τ : Space d) with hPdef
  have hL0 : 0 ≤ L := hgeo.1.1
  have hcr : ∀ x : Space d, cubicalRadius (x - 0) = cubicalRadius x := fun x => by rw [sub_zero]
  have hrev : ∀ a c : Space d, cubicalRadius a - cubicalRadius c ≤ cubicalRadius (a - c) :=
    fun a c => by have := t18pdc3a_abs_sub_le a c; rwa [hcr, hcr] at this
  have hrev' : ∀ a c : Space d, cubicalRadius c - cubicalRadius a ≤ cubicalRadius (a - c) :=
    fun a c => by
      have := hrev c a
      have hs : cubicalRadius (c - a) = cubicalRadius (a - c) := by
        unfold cubicalRadius
        rw [show (fun i : Fin d => (c - a) i) = -(fun i : Fin d => (a - c) i) by
          funext i; simp, norm_neg]
      linarith
  -- the crossing portion `[u, v]`
  have hfc : ContinuousOn (fun τ => cubicalRadius (P τ)) (Icc 0 L) :=
    continuous_cubicalRadius.comp_continuousOn hcont
  obtain ⟨v, hvI, hv0, hvval, hvbelow⟩ := exists_first_ge hfc
    (show cubicalRadius (P 0) < 13 * R / 8 by simp only [P]; linarith)
    ⟨L, right_mem_Icc.mpr hL0, by simp only [P]; linarith⟩
  have hfc' : ContinuousOn (fun τ => cubicalRadius (P τ)) (Icc 0 v) :=
    hfc.mono (Icc_subset_Icc le_rfl hvI.2)
  obtain ⟨u, huI, huv, huval, huabove⟩ := exists_last_le hfc' hvI.1
    (show cubicalRadius (P 0) ≤ 11 * R / 8 by simp only [P]; linarith)
    (show 11 * R / 8 < cubicalRadius (P v) by rw [hvval]; linarith)
  have hband : ∀ τ ∈ Icc u v, 11 * R / 8 ≤ cubicalRadius (P τ) ∧
      cubicalRadius (P τ) ≤ 13 * R / 8 := by
    intro τ hτ
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le hτ.1 with h | h
      · rw [← h, huval]
      · exact (huabove τ ⟨h, hτ.2⟩).le
    · rcases eq_or_lt_of_le hτ.2 with h | h
      · rw [h, hvval]
      · exact (hvbelow τ ⟨huI.1.trans hτ.1, h⟩).le
  -- length of the crossing portion
  have hlen : ℓ * sR ≤ v - u := by
    have h1 := hmac (P u) (P v) huval hvval
    have h2 := A.le_len P huv.le
    have h3 : A.len P u v = ENNReal.ofReal (v - u) :=
      S15.len_eq_of_hasUnitSpeedOn hunit huI.1 huv.le hvI.2
    rw [h3] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 (h1.trans h2)
  refine ⟨u, v, huI.1, huv, hvI.2, hlen, hband, ?_⟩
  intro t ht
  have hvu : 0 < v - u := by linarith
  have htI : t ∈ Icc u v := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have htL : t ∈ Icc 0 L := ⟨huI.1.trans htI.1, htI.2.trans hvI.2⟩
  have huL : u ∈ Icc 0 L := ⟨huI.1, huv.le.trans hvI.2⟩
  have hvL : v ∈ Icc 0 L := ⟨huI.1.trans huv.le, hvI.2⟩
  have hbpos : 0 < b := by linarith
  -- central separation from `Q u` and `Q v` (Lemma 13.13 at the two ends)
  have hq0 : 0 ≤ (C / (1 + C)) ^ n₁ := pow_nonneg (div_nonneg hC (by linarith)) _
  have hoccL : (C / (1 + C)) ^ n₁ * L < (v - u) / 4 := by
    have h1 : (C / (1 + C)) ^ n₁ * L ≤ (C / (1 + C)) ^ n₁ * Lcap * sR := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcap hq0
    have h2 : (C / (1 + C)) ^ n₁ * Lcap * sR < ℓ / 4 * sR := mul_lt_mul_of_pos_right hocc hsR
    nlinarith
  have hrN : 0 ≤ r₀ / b ^ N₁ := div_nonneg hr₀.le (pow_pos hbpos _).le
  have hsep : ∀ w ∈ ({u, v} : Set ℝ), ρ * R ≤ dist (Q t : Space d) (Q w : Space d) := by
    intro w hw
    have hwL : w ∈ Icc 0 L := by rcases hw with rfl | rfl; exacts [huL, hvL]
    have hwb := hband w (by rcases hw with rfl | rfl; exacts [⟨le_rfl, huv.le⟩, ⟨huv.le, le_rfl⟩])
    have hfar : (v - u) / 4 ≤ |t - w| := by
      rcases hw with rfl | rfl
      · rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1]
      · rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2]
    have hsp := t18pdc3a_visitSpan_le hC hb hr₀ Q hgeo hunit hcont (P w) N₁ n₁
      (hshell₁ (P w) (by linarith [hwb.1]) (by linarith [hwb.2]))
      (by
        have h1 : cubicalRadius (P w) - cubicalRadius (P 0) ≤ cubicalRadius (P 0 - P w) :=
          hrev' _ _
        have h2 : cubicalRadius (P 0) ≤ 5 * R / 4 := hx
        exact le_trans (by linarith [hwb.1]) h1)
      (by
        have h1 : cubicalRadius (P L) - cubicalRadius (P w) ≤ cubicalRadius (P L - P w) :=
          hrev _ _
        have h2 : 7 * R / 4 ≤ cubicalRadius (P L) := hy
        exact le_trans (by linarith [hwb.2]) h1)
    have hnot : (Q t : Space d) ∉ HigherDimLFPP.DGZ.cbox (P w) (r₀ / b ^ N₁) := by
      intro hin
      have hwin : P w ∈ HigherDimLFPP.DGZ.cbox (P w) (r₀ / b ^ N₁) := by
        rw [t18pdc3a_mem_cbox_iff hrN, sub_self]
        exact (t18pdc3a_cubicalRadius_le_norm 0).trans (by rw [norm_zero]; exact hrN)
      have hv1 : w ∈ S15.visitTimes P L (HigherDimLFPP.DGZ.cbox (P w) (r₀ / b ^ N₁)) :=
        ⟨hwL, hwin⟩
      have hv2 : t ∈ S15.visitTimes P L (HigherDimLFPP.DGZ.cbox (P w) (r₀ / b ^ N₁)) :=
        ⟨htL, hin⟩
      have e1 := S15.sub_le_visitSpan hv1 hv2
      have e2 := S15.sub_le_visitSpan hv2 hv1
      have : |t - w| ≤ S15.visitSpan P L (HigherDimLFPP.DGZ.cbox (P w) (r₀ / b ^ N₁)) := by
        rcases le_total w t with h | h
        · rw [abs_of_nonneg (by linarith)]; exact e1
        · rw [abs_of_nonpos (by linarith)]; linarith
      have hpow : (C / (1 + C)) ^ n₁ * L < (v - u) / 4 := hoccL
      linarith
    exact hρsep.trans (t18pdc3a_lt_dist_of_notMem_cbox hrN hnot).le
  -- clearance of the crossing portion
  have hclear : ∀ τ ∈ Icc u v, ∀ y ∉ cappedConstraint (0 : Space d) R, ρ * R ≤ dist (Q τ : Space d) y := by
    intro τ hτ y hy
    have hb' := hband τ hτ
    have hd := t18pdc3a_cubicalRadius_sub_le_dist (Q τ : Space d) y
    simp only [cappedConstraint, Set.mem_ofPred_eq, hcr, not_and_or, not_le] at hy
    have h98 : ρ * R ≤ 9 / 8 * R := mul_le_mul_of_nonneg_right hρ98 hR.le
    rcases hy with hy | hy
    · have := hrev (Q τ : Space d) y; simp only [P] at hb'; linarith
    · have := hrev' (Q τ : Space d) y; simp only [P] at hb'; linarith
  -- the capped span event on the shifted sub-geodesic `[u, v]`
  have hfin : A.internal (cappedConstraint (0 : Space d) R) (Q 0, Q L) ≠ ⊤ := by
    rw [← hgeo.2, S15.len_eq_of_hasUnitSpeedOn hunit le_rfl hL0 le_rfl]
    exact ENNReal.ofReal_ne_top
  have hsub : ConstrainedGeodesic A (cappedConstraint (0 : Space d) R) Q u v :=
    constrained_geodesic_subconstraint A (subset_refl _) Q hgeo hfin huI.1 huv.le hvI.2
  have hshift := constrainedGeodesic_shift A _ hsub
  have huvI : Icc u v ⊆ Icc 0 L := Icc_subset_Icc huI.1 hvI.2
  have hunit' : HasUnitSpeedOn (A.pt ∘ fun τ => (Q (τ + u) : Space d)) (Icc 0 (v - u)) := by
    have hu : HasUnitSpeedOn (A.pt ∘ fun τ => (Q τ : Space d)) (Icc (0 + u) (v - u + u)) := by
      rw [zero_add, sub_add_cancel]
      exact hasUnitSpeedOn_restrict hunit huvI (fun _ _ => rfl)
    exact hasUnitSpeedOn_comp_add hu
  have hmaps : ∀ τ ∈ Icc 0 (v - u), τ + u ∈ Icc u v :=
    fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hclear' : ∀ τ ∈ Icc 0 (v - u), ∀ y ∉ cappedConstraint (0 : Space d) R, ρ * R ≤ dist (Q (τ + u) : Space d) y :=
    fun τ hτ y hy => hclear _ (hmaps τ hτ) y hy
  have ht' : t - u ∈ Icc ((v - u) / 4) (3 * (v - u) / 4) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have e1 : t - u + u = t := by ring
  have e2 : (0 : ℝ) + u = u := by ring
  have e3 : v - u + u = v := by ring
  have hsep0' : ρ * R ≤ dist (Q (t - u + u) : Space d) (Q (0 + u) : Space d) := by
    rw [e1, e2]; exact hsep u (by simp)
  have hsepL' : ρ * R ≤ dist (Q (t - u + u) : Space d) (Q (v - u + u) : Space d) := by
    rw [e1, e3]; exact hsep v (by simp)
  have hcap' : v - u ≤ Lcap * sR := by linarith [huI.1, hvI.2]
  have hS := hspan (v - u) (fun τ => Q (τ + u)) hshift hunit' hcap' hclear' (t - u) ht' hsep0'
    hsepL'
  simp only [e1] at hS
  -- the half-density of working labels at `Q t`
  have hloc := hhalf _ (Q t).2
  -- counting: a working level `j` with `j + 1` span-good
  set W := scaleWin ε R with hWdef
  have hWfin : W.Finite := s4c_scaleWin_finite hε hR
  set G₀ : Set ℤ := {j ∈ W ∩ G | ∃ z : Space d,
    cubicalRadius ((Q t : Space d) - z) < (64 : ℝ) ^ j / 2 ∧ Work z j} with hG₀
  set G₁ : Set ℤ := {j ∈ W ∩ G | ∃ z : Space d,
    cubicalRadius ((Q t : Space d) - z) < (64 : ℝ) ^ j / 2 ∧ Work z j ∧ Env (gOf j z) (j + 1)}
    with hG₁
  set G₃ : Set ℤ := {j ∈ W | ¬ ∀ z : Space d, cubicalRadius ((Q t : Space d) - z) < (64 : ℝ) ^ j / 2 →
    Work z j → Env (gOf j z) (j + 1)} with hG₃
  have hG₀sub : G₀ ⊆ G₁ ∪ G₃ := by
    intro j ⟨hjWG, z, hz, hw⟩
    by_cases hall : ∀ z : Space d, cubicalRadius ((Q t : Space d) - z) < (64 : ℝ) ^ j / 2 →
        Work z j → Env (gOf j z) (j + 1)
    · exact Or.inl ⟨hjWG, z, hz, hw, hall z hz hw⟩
    · exact Or.inr ⟨hjWG.1, hall⟩
  have hG₀le : G₀.ncard ≤ G₁.ncard + G₃.ncard :=
    (Set.ncard_le_ncard hG₀sub ((hWfin.subset fun j hj => hj.1.1).union
      (hWfin.subset fun j hj => hj.1))).trans (Set.ncard_union_le _ _)
  set G₂ : Set ℤ := {j ∈ W | ¬ SpanGood s AH (fun τ => (Q (τ + u) : Space d)) (v - u)
    (Q t : Space d) ((64 : ℝ) ^ j)} with hG₂
  have hWG : (W.ncard : ℝ) < 4 * ((W ∩ G).ncard : ℝ) := by
    have := hdens; unfold T18PDbMarginalDenseAt at this; linarith
  have hWG' : W.ncard < 4 * (W ∩ G).ncard := by exact_mod_cast hWG
  have hcount : G₂.ncard + 1 < G₁.ncard := by
    have h1 : 16 * G₂.ncard ≤ W.ncard := hS
    have h2 : (W ∩ G).ncard ≤ 2 * G₀.ncard := hloc
    have h3 : 32 * G₃.ncard ≤ W.ncard := hchainPt _ (Q t).2
    omega
  obtain ⟨j, hj₁, hjW, hj₂⟩ := t18pdc3a_level_of_counts_shift hWfin
    (fun j hj => hj.1.1) (fun j hj => hj.1) (t18pdc3a_top_ncard_le_one) hcount
  obtain ⟨hjWG, z, hz, hw, henv⟩ := hj₁
  have hgood : SpanGood s AH (fun τ => (Q (τ + u) : Space d)) (v - u) (Q t : Space d)
      ((64 : ℝ) ^ (j + 1)) := by
    by_contra hc; exact hj₂ ⟨hjW, hc⟩
  obtain ⟨hzg, hlow⟩ := hWork z j hw
  set g := gOf j z with hgdef
  -- scale bookkeeping
  have h64 : (64 : ℝ) ^ (j + 1) = 64 * (64 : ℝ) ^ j := by
    rw [zpow_add_one₀ (by norm_num : (64 : ℝ) ≠ 0)]; ring
  have hj0 : 0 < (64 : ℝ) ^ j := zpow_pos (by norm_num) _
  have hjε : (64 : ℝ) ^ (j + 1) ≤ ε * R := hjW.2
  have hεR : ε * R ≤ R / 8 := by nlinarith
  have htg : cubicalRadius ((Q t : Space d) - g) < (64 : ℝ) ^ (j + 1) / 2 := by
    have := cubicalRadius_sub_le (Q t : Space d) z g
    rw [h64]; linarith
  have htg' : cubicalRadius ((Q t : Space d) - g) < R / 16 := by linarith
  have htb := hband t htI
  have hg1 : 21 * R / 16 < cubicalRadius g := by
    have := hrev (Q t : Space d) g; simp only [P] at htb; linarith
  have hg2 : cubicalRadius g < 27 * R / 16 := by
    have := hrev' (Q t : Space d) g; simp only [P] at htb; linarith
  have hg0 : R / 16 < cubicalRadius ((Q 0 : Space d) - g) := by
    have := hrev' (Q 0 : Space d) g; linarith
  have hgL : R / 16 < cubicalRadius ((Q L : Space d) - g) := by
    have := hrev (Q L : Space d) g; linarith
  refine ⟨j, g, ⟨⟨hjWG, hjW, z, hw, rfl⟩, htg, hlow, ?_, hg0, hgL, by linarith, by linarith, ?_⟩, henv⟩
  · -- Lemma 13.14's span envelope at the label, on `[u, v]`
    intro t₁ h₁ t₂ h₂ hv₁ hv₂
    have h₁' : t₁ - u ∈ Icc 0 (v - u) := ⟨by linarith [h₁.1], by linarith [h₁.2]⟩
    have h₂' : t₂ - u ∈ Icc 0 (v - u) := ⟨by linarith [h₂.1], by linarith [h₂.2]⟩
    have f₁ : t₁ - u + u = t₁ := by ring
    have f₂ : t₂ - u + u = t₂ := by ring
    have hv₁' : cubicalRadius ((Q (t₁ - u + u) : Space d) - g) ≤ 3 * (64 : ℝ) ^ (j + 1) := by
      rw [f₁]; exact hv₁
    have hv₂' : cubicalRadius ((Q (t₂ - u + u) : Space d) - g) ≤ 3 * (64 : ℝ) ^ (j + 1) := by
      rw [f₂]; exact hv₂
    have := hgood g htg (t₁ - u) h₁' (t₂ - u) h₂' hv₁' hv₂'
    linarith
  · -- Lemma 13.13's mesoscopic window at the label
    have hsp := t18pdc3a_visitSpan_le hC hb hr₀ Q hgeo hunit hcont g N₂ n₂
      (hshell₂ g (by linarith) (by linarith)) (by linarith) (by linarith)
    obtain ⟨t₁, t₂, h12, hlen12, hwin⟩ := t18pdc3a_window_of_visitSpan hsp
    refine ⟨t₁, t₂, h12, hlen12, fun τ hτ hτg => hwin τ hτ ?_⟩
    exact (t18pdc3a_mem_cbox_iff (div_nonneg hr₀.le (pow_pos hbpos _).le)).2 hτg


/-- **The envelope rides along D3c** (the heavy-bin step consumes `T18PDc3aLabelAt` for an arbitrary
working predicate): a D3a label with the envelope at its own site and level is a D3a label of the
strengthened working predicate `Work z j ∧ Env (gOf j z) (j + 1)`, so D3c run on that predicate
returns labels that keep the envelope (`c7r2_env_of_labelAt_withEnv`). -/
theorem c7r2_labelAt_withEnv {d : ℕ} (A : ExtMetric (Space d)) (s : ℝ → Space d → ℝ)
    (Work : Space d → ℤ → Prop) (gOf : ℤ → Space d → Space d) (G : Set ℤ)
    (Env : Space d → ℤ → Prop) (aH AH ε R C b r₀ : ℝ) (N n : ℕ) (P : ℝ → Space d)
    (L u v t : ℝ) (j : ℤ) (g : Space d)
    (H : T18PDc3aLabelAt A s Work gOf G aH AH ε R C b r₀ N n P L u v t j g ∧ Env g (j + 1)) :
    T18PDc3aLabelAt A s (fun z j => Work z j ∧ Env (gOf j z) (j + 1)) gOf G aH AH ε R C b r₀ N n
      P L u v t j g := by
  obtain ⟨⟨⟨hj, hj1, z, hw, hz⟩, rest⟩, henv⟩ := H
  exact ⟨⟨hj, hj1, z, ⟨hw, hz ▸ henv⟩, hz⟩, rest⟩

/-- Converse: a D3a label of the strengthened predicate carries the envelope at its own site. -/
theorem c7r2_env_of_labelAt_withEnv {d : ℕ} (A : ExtMetric (Space d)) (s : ℝ → Space d → ℝ)
    (Work : Space d → ℤ → Prop) (gOf : ℤ → Space d → Space d) (G : Set ℤ)
    (Env : Space d → ℤ → Prop) (aH AH ε R C b r₀ : ℝ) (N n : ℕ) (P : ℝ → Space d)
    (L u v t : ℝ) (j : ℤ) (g : Space d)
    (H : T18PDc3aLabelAt A s (fun z j => Work z j ∧ Env (gOf j z) (j + 1)) gOf G aH AH ε R C b r₀
      N n P L u v t j g) :
    T18PDc3aLabelAt A s Work gOf G aH AH ε R C b r₀ N n P L u v t j g ∧ Env g (j + 1) := by
  obtain ⟨⟨hj, hj1, z, ⟨hw, henv⟩, hz⟩, rest⟩ := H
  exact ⟨⟨⟨hj, hj1, z, hw, hz⟩, rest⟩, hz ▸ henv⟩

/-- **The per-point hypothesis from the lattice form** (the form the paper's Lemma 13.14 gives, "at
every point"): if `gOf` sends every working site of level `j` to a lattice point of mesh
`mesh (j + 1)` within `64^j/2` of it (D3a's `T18PDc3aWorkCrossing` design; the working predicate itself
is not lattice-restricted, since the good levels quantify over every site), and the envelope holds
at every lattice site within `64^j` of `x` for all but `1/32` of the levels, then D3a's `hchainPt`
holds. -/
theorem c7r2_chainPt_of_lattice {d : ℕ} (Work : Space d → ℤ → Prop) (gOf : ℤ → Space d → Space d)
    (Env : Space d → ℤ → Prop) (mesh : ℤ → ℝ) {ε R : ℝ}
    (hnear : ∀ z j, Work z j → cubicalRadius (z - gOf j z) ≤ (64 : ℝ) ^ j / 2)
    (hsite : ∀ z j, Work z j → ∃ k : Fin d → ℤ, gOf j z = gridPoint (mesh (j + 1)) k)
    (H : ∀ x ∈ cappedConstraint (0 : Space d) R,
      32 * {j ∈ scaleWin ε R | ¬ ∀ k : Fin d → ℤ,
        cubicalRadius (x - gridPoint (mesh (j + 1)) k) < (64 : ℝ) ^ j →
          Env (gridPoint (mesh (j + 1)) k) (j + 1)}.ncard ≤ (scaleWin ε R).ncard)
    (hε : 0 < ε) (hR : 0 < R) :
    ∀ x ∈ cappedConstraint (0 : Space d) R,
      32 * {j ∈ scaleWin ε R | ¬ ∀ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 →
        Work z j → Env (gOf j z) (j + 1)}.ncard ≤ (scaleWin ε R).ncard := by
  intro x hx
  refine le_trans (Nat.mul_le_mul_left 32 (Set.ncard_le_ncard ?_
    ((s4c_scaleWin_finite hε hR).subset fun j hj => hj.1))) (H x hx)
  intro j ⟨hj, hbad⟩
  refine ⟨hj, fun hall => hbad fun z hz hw => ?_⟩
  obtain ⟨k, hk⟩ := hsite z j hw
  have h1 := cubicalRadius_sub_le x z (gOf j z)
  have h2 := hnear z j hw
  rw [hk] at h1 h2 ⊢
  exact hall k (by linarith)

open Classical in
/-- The per-point chain failure event in lattice form: some point of `K_{0,R}` has more than `1/32`
of the window's levels with a lattice site of level `j + 1` within `64^j` lacking the envelope. -/
def c7r2ChainPtEvent (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (εc AHc : ℝ) (N : ℕ)
    (mesh : ℤ → ℝ) (ε R : ℝ) : Set (Distribution p.d) :=
  {h | ¬ ∀ x ∈ cappedConstraint (0 : Space p.d) R,
    32 * {j ∈ scaleWin ε R | ¬ ∀ k : Fin p.d → ℤ,
      cubicalRadius (x - gridPoint (mesh (j + 1)) k) < (64 : ℝ) ^ j →
        t18ChainEnv p D c εc AHc R h (gridPoint (mesh (j + 1)) k) (t18MesoLevel R N) (j + 1)}.ncard ≤
      (scaleWin ε R).ncard}

/-- **The per-point event transfers between profiles** (as `c7r2_exChainD_transfer`). -/
theorem c7r2_chainPtEvent_transfer {p : Parameters} (D : Rule p) {c cD : ℝ → ℝ} {Kc : ℝ}
    (hc : ∀ r, 0 < r → 0 < c r) (hcD : ∀ r, 0 < r → 0 < cD r)
    (hK : ∀ r, 0 < r → cD r ≤ Kc * c r) {εc AHc : ℝ} (hεc : 0 ≤ εc) (hAHc : 0 ≤ AHc) (N : ℕ)
    (mesh : ℤ → ℝ) {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    c7r2ChainPtEvent p D c εc (Kc * AHc) N mesh ε R ⊆ c7r2ChainPtEvent p D cD εc AHc N mesh ε R := by
  intro h hh hgood
  apply hh
  intro x hx
  refine le_trans (Nat.mul_le_mul_left 32 (Set.ncard_le_ncard ?_
    ((s4c_scaleWin_finite hε hR).subset fun j hj => hj.1))) (hgood x hx)
  intro j ⟨hj, hbad⟩
  exact ⟨hj, fun H => hbad fun k hk =>
    c7r2_chainEnv_transfer D hc hcD hK hεc hAHc R h _ _ _ (H k hk)⟩

/-! ## The mesoscopic depth (QAUDIT-9 §L2) -/

/-- **§L2's mesoscopic depth** `N(ε) = ⌈ν log₆₄ ε⁻¹⌉`: the chain top `t18MesoLevel R (c7Nν ε ν)` is at
the paper's separation scale `≈ ε^ν R` (4410–4411, 4423–4428). It replaces the fixed `N₀`. -/
def c7Nν (ε ν : ℝ) : ℕ := ⌈ν * Real.logb 64 ε⁻¹⌉₊

/-- **O9 at the mesoscopic depth (open sub-item O9-ν)**: O15-Ex's corrected chain bound with the window
depth `c7Nν ε ν`, which varies with `ε`. The proved `o15ex_chainBound` chooses its constant `Cc`, hence
`ε₀`, after the depth `N`; at a depth that grows as `ε → 0` it is needed uniformly. Stated at `D`'s
profile, as O15-Ex. -/
def T18F4O9NuC7 (p : Parameters) : Prop :=
  0 < Q p → ∀ {D : Rule p}, Canonical p D → PreStrong p D → ∀ cD : ℝ → ℝ,
    I11RescalingProfile p D cD → ∀ ν : ℝ, 0 < ν → ν < 1 →
    ∃ εc₀ : ℝ, 0 < εc₀ ∧ ∀ εc : ℝ, 0 < εc → εc ≤ εc₀ → ∃ AHc : ℝ, 0 ≤ AHc ∧
      ∀ pUp : ℝ, 0 < pUp → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ R : ℝ, 0 < R →
        (i11Law p).real (t18ExChainD p D cD εc AHc (c7Nν ε ν) ε R) ≤ pUp / 192

/-- **O9-ν at the record's profile** (from the open `T18F4O9NuC7` and the proved bridge). -/
theorem c7r2_chainBoundNu_E (p : Parameters) (h9 : T18F4O9NuC7 p) (hQ : 0 < Q p) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    {c : ℝ → ℝ} (hc : I11RescalingProfile p E c) {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1) :
    ∃ εc₀ : ℝ, 0 < εc₀ ∧ ∀ εc : ℝ, 0 < εc → εc ≤ εc₀ → ∃ AHc : ℝ, 0 ≤ AHc ∧
      ∀ pUp : ℝ, 0 < pUp → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ R : ℝ, 0 < R →
        (i11Law p).real (t18ExChainD p D c εc AHc (c7Nν ε ν) ε R) ≤ pUp / 192 := by
  obtain ⟨cD, hcD, Kc, hKc1, hKc⟩ := c7r_profileBridge_holds p hQ hD hDpre hE hEpre c hc
  obtain ⟨εc₀, hεc₀, H⟩ := h9 hQ hD hDpre cD hcD ν hν hν1
  refine ⟨εc₀, hεc₀, fun εc hεc hεc₀' => ?_⟩
  obtain ⟨AHc, hAHc, H⟩ := H εc hεc hεc₀'
  refine ⟨Kc * AHc, mul_nonneg (by linarith) hAHc, fun pUp hpUp => ?_⟩
  obtain ⟨ε₀, hε₀, H⟩ := H pUp hpUp
  refine ⟨ε₀, hε₀, fun ε hε R hR => ?_⟩
  exact le_trans (measureReal_mono (c7r2_exChainD_transfer D (fun r hr => (hc r hr).1)
    (fun r hr => (hcD r hr).1) (fun r hr => (hKc r hr).1) hεc.le hAHc _ hε.1 hR)) (H ε hε R hR)

/-- **O9-Pt (open; the producer of `hchainPt`)**: Lemma 13.14 "at that density of scales at every
point", for the label lattice, at §L2's mesoscopic depth `c7Nν ε ν`. At `D`'s own profile (O15-Ex's
setting): there is `εc₀ > 0` such that for every `εc ∈ (0, εc₀]` some `AHc ≥ 0` makes the per-point
chain failure small, for every label lattice whose mesh at level `j + 1` is within a fixed factor
`κ` of `64^j`. The per-centre O9 (`o15ex_chainBound`) does not give it: at a point, the label's site
changes with the level, so a per-centre density over levels says nothing about the level-`(j+1)`
envelope at the level-`j` site (AUD-KR-1 §3.5's configuration). Route: O15-Ex's per-centre argument
(`o15ex_perCentre`) along each point's nested sequence of lattice sites, with the union bound over
the at most `C ε^{-2d}` such sequences, uniformly in the depth (as O9-ν). -/
def T18F4O9PtC7 (p : Parameters) : Prop :=
  0 < Q p → ∀ {D : Rule p}, Canonical p D → PreStrong p D → ∀ cD : ℝ → ℝ,
    I11RescalingProfile p D cD → ∀ κ : ℝ, 1 ≤ κ → ∀ ν : ℝ, 0 < ν → ν < 1 →
    ∃ εc₀ : ℝ, 0 < εc₀ ∧ ∀ εc : ℝ, 0 < εc → εc ≤ εc₀ → ∃ AHc : ℝ, 0 ≤ AHc ∧
      ∀ mesh : ℤ → ℝ,
        (∀ j : ℤ, 0 < mesh (j + 1) ∧ mesh (j + 1) ≤ (64 : ℝ) ^ j ∧ (64 : ℝ) ^ j ≤ κ * mesh (j + 1)) →
        ∀ pUp : ℝ, 0 < pUp → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ R : ℝ, 0 < R →
          (i11Law p).real (c7r2ChainPtEvent p D cD εc AHc (c7Nν ε ν) mesh ε R) ≤ pUp / 192

/-- **O9-Pt at the record's profile** (from the open `T18F4O9PtC7` and the proved bridge). -/
theorem c7r2_chainPt_E (p : Parameters) (h9 : T18F4O9PtC7 p) (hQ : 0 < Q p) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    {c : ℝ → ℝ} (hc : I11RescalingProfile p E c) {κ : ℝ} (hκ : 1 ≤ κ) {ν : ℝ} (hν : 0 < ν)
    (hν1 : ν < 1) :
    ∃ εc₀ : ℝ, 0 < εc₀ ∧ ∀ εc : ℝ, 0 < εc → εc ≤ εc₀ → ∃ AHc : ℝ, 0 ≤ AHc ∧
      ∀ mesh : ℤ → ℝ,
        (∀ j : ℤ, 0 < mesh (j + 1) ∧ mesh (j + 1) ≤ (64 : ℝ) ^ j ∧ (64 : ℝ) ^ j ≤ κ * mesh (j + 1)) →
        ∀ pUp : ℝ, 0 < pUp → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ R : ℝ, 0 < R →
          (i11Law p).real (c7r2ChainPtEvent p D c εc AHc (c7Nν ε ν) mesh ε R) ≤ pUp / 192 := by
  obtain ⟨cD, hcD, Kc, hKc1, hKc⟩ := c7r_profileBridge_holds p hQ hD hDpre hE hEpre c hc
  obtain ⟨εc₀, hεc₀, H⟩ := h9 hQ hD hDpre cD hcD κ hκ ν hν hν1
  refine ⟨εc₀, hεc₀, fun εc hεc hεc₀' => ?_⟩
  obtain ⟨AHc, hAHc, H⟩ := H εc hεc hεc₀'
  refine ⟨Kc * AHc, mul_nonneg (by linarith) hAHc, fun mesh hmesh pUp hpUp => ?_⟩
  obtain ⟨ε₀, hε₀, H⟩ := H mesh hmesh pUp hpUp
  refine ⟨ε₀, hε₀, fun ε hε R hR => ?_⟩
  exact le_trans (measureReal_mono (c7r2_chainPtEvent_transfer D (fun r hr => (hc r hr).1)
    (fun r hr => (hcD r hr).1) (fun r hr => (hKc r hr).1) hεc.le hAHc _ mesh hε.1 hR))
    (H ε hε R hR)

/-! ## O6 with restoration at the base field (QAUDIT-9 §L1) -/

/-- **O6C7r, corrected per §L1** (open; replaces `T18F4O6C7r`): restoration is costed in the original
`E` of the field at which the event is evaluated, `E (addFun ω F)` — the paper's convention
(3688–3692, 3960–3972, 4443–4445) — so no `e^{ξ fb}` arises. The active interval is read at `ω`.
Route (§L1): `t18c5_hobl_of_cert`'s proof without transporting the restoration branches. Its
consumer is the ledger's `hobl` retyped with restoration at the base field of the counted output
(`localHybridObligationB`, §L1). -/
def T18F4O6C7rB (p : Parameters) : Prop :=
  ∀ {D E : Rule p}, Canonical p D → Canonical p E → ∀ (c : ℝ → ℝ) (K : T18C7Consts)
    (θ : T18PDc3bArmData p.d) (z : Space p.d) (r : ℝ), 0 < r →
    T18C7CtrR p.ξ.1 c K θ z r θ.base.f θ.base.U θ.base.c1 →
    ∀ (ω : Distribution p.d), ω ∈ s18GoodField p D → ω ∈ s18GoodField p E →
    ∀ (F : C(Space p.d, ℝ)), (∀ w ∈ θ.base.B, F w = θ.base.f w) →
      (∀ w ∈ Metric.sphere z r, F w = 0) →
      addFun ω F ∈ t18pdc3bEvent D E r z θ →
      ∀ P : C(unitInterval, Space p.d),
        (ω, P) ∈ S17.localAdmissibleCodes D E (fun _ => 1) θ.base.B θ.base.W
          (K.A' * i11RawUnit p c r z ω) →
        (S17.ActiveInterval (D ω).toExtMetric (E ω).toExtMetric (fun _ => 1) θ.base.U
            (K.b' * i11RawUnit p c r z ω) θ.base.c1 (IccExtend zero_le_one P) ∨
          S17.StrictRestoration (E (addFun ω F)).toExtMetric θ.base.f θ.base.buffers
            (ENNReal.ofReal (K.rI * i11RawUnit p c r z ω)) P) ∧
        S17.StrictRestoration (E (addFun ω F)).toExtMetric θ.base.f θ.base.buffers
          (ENNReal.ofReal (K.rG * i11RawUnit p c r z ω)) P

/-- Probe (non-vacuity of the selection's output): with the label site and level the selection
returns, `T18F4SpanC7R`'s chain premise is exactly the `Env` the variant delivers at
`Env := fun g J => t18ChainEnv p D c εc AHc R ω g (t18MesoLevel R N₀) J`. -/
theorem c7r2_env_feeds_span (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (εc AHc R : ℝ) (N₀ : ℕ)
    (ω : Distribution p.d) (g : Space p.d) (j : ℤ)
    (H : (fun g J => t18ChainEnv p D c εc AHc R ω g (t18MesoLevel R N₀) J) g (j + 1)) :
    t18ChainEnv p D c εc AHc R ω g (t18MesoLevel R N₀) (j + 1) := H

end PositiveQMetric

end

#print axioms PositiveQMetric.c7r2_chainTerm_eq
#print axioms PositiveQMetric.c7r2_chainEnv_transfer
#print axioms PositiveQMetric.c7r2_exChainD_transfer
#print axioms PositiveQMetric.c7r2_chainBound_E
#print axioms PositiveQMetric.c7r2_hEx_E
#print axioms PositiveQMetric.c7r2_label_failure_union
#print axioms PositiveQMetric.c7r2_labelGeometryEnv
#print axioms PositiveQMetric.c7r2_labelAt_withEnv
#print axioms PositiveQMetric.c7r2_env_of_labelAt_withEnv
#print axioms PositiveQMetric.c7r2_chainPt_of_lattice
#print axioms PositiveQMetric.c7r2_chainPtEvent_transfer
#print axioms PositiveQMetric.c7r2_chainPt_E
#print axioms PositiveQMetric.c7r2_chainBoundNu_E
