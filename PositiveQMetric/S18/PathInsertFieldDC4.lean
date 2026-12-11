import PositiveQMetric.S18.PathInsertFieldDC
import PositiveQMetric.S18.T18PDc3bR4
import PositiveQMetric.S18.CappedDensity
import PositiveQMetric.S19.ShellMesh

/-!
# R6-F4Record: field 4's record retype R-D4 in one packet (QAUDIT-9 §H2.3, ruling Q44)

* `t18Cert` (the label's certificate) and **`i11FullOutputEvent3`** (SV-18.23's output event with
  the cap of (13.25), the untouched confined crossing charge of every label of `Z` and the label's
  working certificate);
* `s18_middleShellLowerCrossing_shift` (**lemma L1** of §H2.5: a lower crossing of a middle shell
  on which `F` vanishes survives the discount `h ↦ h − F`);
* **`S18PairPredecessorDataRPdC4`**: `S18PairPredecessorDataRPdC` with R-D4 — additive data
  `zR radR hradR hsuppR Θ hΘ aD haD` (plus the binders and the certificate measurability the
  §H2.3 form needs, see "Repairs"), `hlabCR`'s four additive conjuncts, and `hlabLCV` over the
  labels `fam.biUnion id` of the counted outputs with `i11FullOutputEvent3`;
* the consumers re-run: `s18RecordEvent4` (+ `hA`, `hinv`), the survivor clause
  `s18_hsurvL_of_coreRWSPdC4`, the ledger clause `s18Record4_hgeom`, the scene record
  `s18_sceneRecordAVisGE_canonical4`, `i11_suppressionPredecessors_of_coresFLSgPdC4`;
* **`s18_asm5PairPredecessorField_of_pathMenusPdC4`**: `S01.ASM5PairPredecessorField p`, the binders
  of `s18_asm5PairPredecessorField_of_pathMenusPdC` with `hdata` producing the new record, plus the
  one named hypothesis `S18ShiftedCrossingNullMeas p` (null-measurability of the crossing clause).

Repairs of the §H2.3 forms (report `planning/reports/R6-F4Record.md`, §3):
1. `hΘ` names `ρc H α β`, which §H2.3 does not bind (`H`, `α` would capture the record's unrelated
   grid constant and counting exponent; `ρc`, `β` are unbound): new record binders `ρc Hm αm βm`.
2. `hΘ` is stated in the label's rescaled coordinates, but `t18pdc3bEvent` (hence `t18Cert`) and
   `T18WLData.Fits` evaluate `Θ`'s regions and weight in the original coordinates
   (`t18pdc3bR4_designated`'s `hw : w x = e^{−ξ f x}`): the weight clause and `T18PDc3bR4Ctr` are
   stated at `zR i` with collector radius `ρc · radR i`.
3. The crossing clause's charge is `aD · q · u(g)` (unit at the output field), not
   `aD · q · u(g − F)`: the survivor side owns only `a·q·u(h) ≤ m i` (`hmLB`, `hSu`), and the ledger
   side reads `u(ω + F_Z) = S` off its own `huF`, as §H2.3's text ("charge `aD·q·S` (by `huF`)") says.
4. `hCertM`: the certificates are null-measurable (§H2.3(5) claims it through
   `t18wl_nullMeasurable_event`, which covers `t18wlEvent` with a fixed eligible set, not R4-a's
   metric-dependent one, and the record's `Θ` carries neither `Admissible` nor R-El).
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

section
open Set MeasureTheory
open scoped _root_.ENNReal
open Assembly Interfaces HigherDimLQGMetric
open LQGMetric.MetricGeometry

/-! ## The certificate and the output event -/

/-- **The label's certificate** (QAUDIT-9 §H2.3): R4-a's working event of the label's data `Θ i`
at its site `zR i` and radius `radR i`. -/
def t18Cert {p : Parameters} (D E : Rule p) {Lab : Type} (zR : Lab → Space p.d) (radR : Lab → ℝ)
    (Θ : Lab → T18PDc3bArmData p.d) (i : Lab) : Set (Distribution p.d) :=
  t18pdc3bEvent D E (radR i) (zR i) (Θ i)

/-- **SV-18.23's output event with the per-label certificates of Prop. 13.31 (4447–4448)**
(QAUDIT-9 §H2.3(1)+(3)): the cap of (13.25), the untouched confined crossing charge of every label
of `Z` in the discounted metric and the macro unit, and the label's working certificate at the
output field. (Repair 3: the charge's unit is the output field's `u(g)`.) -/
def i11FullOutputEvent3 (p : Parameters) (D E : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {Lab : Type} [DecidableEq Lab]
    (f : Lab → Space p.d → ℝ) (U : Lab → Set (Space p.d)) (Z : Finset Lab) (F : C(Space p.d, ℝ))
    (K : Set (Space p.d)) (x y : K) (c : ℝ → ℝ) (R θ b c1 : ℝ) (n : ℕ) (C δ : ℝ)
    (AUpη : ℝ) (zR : Lab → Space p.d) (radR : Lab → ℝ) (aD q : ℝ)
    (Cert : Lab → Set (Distribution p.d)) : Set (Distribution p.d) :=
  i11FullOutputEvent2 p D E Sel f U Z F K x y c R θ b c1 n C δ ∩
  {g | (D g).toExtMetric.internal K (x, y) ≤ ENNReal.ofReal (AUpη * i11RawUnit p c R 0 g)} ∩
  {g | ∀ i ∈ Z, MiddleShellLowerCrossing (D (addFun g (-F))).toExtMetric (zR i) (radR i)
      (aD * q * i11RawUnit p c R 0 g)} ∩
  {g | ∀ i ∈ Z, g ∈ Cert i}

/-- Event 3 lies in event 2. -/
theorem i11FullOutputEvent3_subset (p : Parameters) (D E : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {Lab : Type} [DecidableEq Lab]
    (f : Lab → Space p.d → ℝ) (U : Lab → Set (Space p.d)) (Z : Finset Lab) (F : C(Space p.d, ℝ))
    (K : Set (Space p.d)) (x y : K) (c : ℝ → ℝ) (R θ b c1 : ℝ) (n : ℕ) (C δ : ℝ)
    (AUpη : ℝ) (zR : Lab → Space p.d) (radR : Lab → ℝ) (aD q : ℝ)
    (Cert : Lab → Set (Distribution p.d)) :
    i11FullOutputEvent3 p D E Sel f U Z F K x y c R θ b c1 n C δ AUpη zR radR aD q Cert ⊆
      i11FullOutputEvent2 p D E Sel f U Z F K x y c R θ b c1 n C δ :=
  fun _ hg => hg.1.1.1

/-! ## Lemma L1: crossing on an untouched shell -/

/-- **Lemma L1 (QAUDIT-9 §H2.5).** At a good field, a lower crossing of the middle shell of
`(z, r)` survives the discount `h ↦ h − F` when `F` vanishes on the closed shell: every path between
the two boundary spheres has a sub-portion inside the closed shell from `ρ = r` to `ρ = 2r`
(`s19_exists_crossing_subinterval`), whose `e^{−ξF}`-weighted length is its length, which is at
least the distance of its ends. -/
theorem s18_middleShellLowerCrossing_shift (p : Parameters) (D : Rule p) {h : Distribution p.d}
    (hg : h ∈ s18GoodField p D) (F : C(Space p.d, ℝ)) {z : Space p.d} {r m : ℝ} (hr : 0 < r)
    (hvan : ∀ w, r ≤ cubicalRadius (w - z) → cubicalRadius (w - z) ≤ 2 * r → F w = 0)
    (hlow : MiddleShellLowerCrossing (D h).toExtMetric z r m) :
    MiddleShellLowerCrossing (D (addFun h (-F))).toExtMetric z r m := by
  intro x y hx hy
  set M := (D h).toExtMetric with hM
  have hW : (D (addFun h (-F))).toExtMetric (x, y) =
      M.weightedDistOn (fun w => Real.exp (p.ξ.1 * (-F) w)) univ (x, y) := hg.1 (-F) x y
  rw [hW]
  unfold ExtMetric.weightedDistOn
  refine le_weylDistOn fun P hPc h0 h1 _ => ?_
  have hvc : Continuous M.val := hg.2.2
  have hρ : Continuous fun w : Space p.d => cubicalRadius (w - z) := by
    unfold cubicalRadius
    fun_prop
  have hφ : ContinuousOn (fun t => cubicalRadius (M.val (P t) - z)) (Icc 0 1) :=
    (hρ.comp hvc).comp_continuousOn hPc
  have hφ0 : cubicalRadius (M.val (P 0) - z) = r := by rw [h0, M.val_pt]; exact hx
  have hφ1 : cubicalRadius (M.val (P 1) - z) = 2 * r := by rw [h1, M.val_pt]; exact hy
  obtain ⟨t₁, t₂, ht₁, ht₁₂, ht₂, hf₁, hf₂, hmid⟩ :=
    s19_exists_crossing_subinterval zero_le_one hφ (by linarith : r < 2 * r) hφ0.le hφ1.ge
  have hw1 : ∀ s ∈ Icc t₁ t₂,
      (1 : ℝ) ≤ ((fun w => Real.exp (p.ξ.1 * (-F) w)) ∘ M.val) (P s) := by
    intro s hs
    have h0' := hvan _ (hmid s hs).1 (hmid s hs).2
    simp only [Function.comp, ContinuousMap.neg_apply, h0', neg_zero, mul_zero, Real.exp_zero,
      le_refl]
  have hedist : ENNReal.ofReal m ≤ curveLength P t₁ t₂ := by
    have h := edist_le_curveLength P ht₁₂
    rw [← M.pt_val (P t₁), ← M.pt_val (P t₂), ExtMetric.edist_pt] at h
    exact le_trans (hlow _ _ hf₁ hf₂) h
  calc ENNReal.ofReal m ≤ curveLength P t₁ t₂ := hedist
    _ = ENNReal.ofReal 1 * curveLength P t₁ t₂ := by rw [ENNReal.ofReal_one, one_mul]
    _ ≤ HigherDimLQGMetric.weightedLength ((fun w => Real.exp (p.ξ.1 * (-F) w)) ∘ M.val) P t₁ t₂ :=
        ofReal_mul_curveLength_le_weightedLength ht₁₂ hw1
    _ ≤ HigherDimLQGMetric.weightedLength ((fun w => Real.exp (p.ξ.1 * (-F) w)) ∘ M.val) P 0 1 :=
        weightedLength_mono_interval ht₁ ht₁₂ ht₂

/-- A label's summed profile vanishes on the label's middle shell: its own bump lives in the inner
hole (`hsuppR`), the other bumps of `Z ⊆ S0` miss the shell by the color separation. -/
theorem s18_profileSum_vanish_shell {d : ℕ} {Lab : Type} [DecidableEq Lab]
    (f : Lab → Space d → ℝ) (S0 Z : Finset Lab) (hZ : Z ⊆ S0) (z : Lab → Space d)
    (rad : Lab → ℝ) (hrad : ∀ i ∈ S0, 0 < rad i) {gm wm : ℝ} (hgm : 2 ≤ gm) (hgw : gm ≤ wm)
    (hsuppf : ∀ i ∈ S0, tsupport (f i) ⊆ {x | cubicalRadius (x - z i) < gm * rad i})
    (hcolor : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → wm * (rad i + rad j) < cubicalRadius (z i - z j))
    {i : Lab} (hi : i ∈ Z) (hsuppi : tsupport (f i) ⊆ {w | cubicalRadius (w - z i) < rad i})
    (F : C(Space d, ℝ)) (hF : ∀ w, F w = ∑ j ∈ Z, f j w) :
    ∀ w, rad i ≤ cubicalRadius (w - z i) → cubicalRadius (w - z i) ≤ 2 * rad i → F w = 0 := by
  intro w hw1 hw2
  rw [hF]
  refine Finset.sum_eq_zero fun j hj => ?_
  by_contra hne
  have hsup : w ∈ tsupport (f j) := subset_tsupport _ (Function.mem_support.mpr hne)
  by_cases hji : j = i
  · subst hji
    exact absurd (hsuppi hsup) (not_lt.mpr hw1)
  · have h1 : cubicalRadius (w - z j) < gm * rad j := hsuppf j (hZ hj) hsup
    have h2 := hcolor i (hZ hi) j (hZ hj) (Ne.symm hji)
    have h3 := cubicalRadius_sub_le (z i) w (z j)
    rw [cubicalRadius_sub_comm (z i) w] at h3
    have hri := hrad i (hZ hi)
    have hrj := hrad j (hZ hj)
    nlinarith


/-! ## The one named hypothesis: null-measurability of the crossing clause -/

/-- **The one named hypothesis of the field theorem** (§H2.3(5), "the crossing clause through the
existing measurability of crossing events (A.2) composed with the shift"): for a canonical
`PreStrong` rule (the rules the field theorem quantifies over), the lower crossing event of a fixed
middle shell, at the discounted field `g − F` and with a measurable charge, is null-measurable. (No library lemma states measurability of `MiddleShellLowerCrossing`
for the full metric; A.2/A.4 give it for compactly constrained internal distances,
`S21/T21R5Sb.lean`.) -/
def S18ShiftedCrossingNullMeas (p : Parameters) : Prop :=
  ∀ D : Rule p, Canonical p D → PreStrong p D → ∀ (F : C(Space p.d, ℝ)) (z : Space p.d) (r : ℝ)
    (m : Distribution p.d → ℝ), Measurable m →
    NullMeasurableSet {g | MiddleShellLowerCrossing (D (addFun g (-F))).toExtMetric z r (m g)}
      (i11Law p)

/-! ## The record -/

open Classical in
/-- **R6-F4Record (QAUDIT-9 §H2.3, ruling Q44): field 4's per-pair record with R-D4.**
`S18PairPredecessorDataRPdC` with
* additive data before `Work` (§H2.3(0)): the labels' sites `zR`, middle-shell radii `radR > 0`,
  every bump inside the inner hole of its own middle shell (`hsuppR`), the labels' working data
  `Θ` with the contract `hΘ` (weight `e^{−ξ f_i}`, `T18PDc3bR4Ctr` at the label, positive insertion
  charge) and the event's crossing charge `aD > 0`; with repairs 1, 2 and 4 of the module doc
  (binders `ρc Hm αm βm`, original coordinates, `hCertM`);
* `hlabCR`'s four additive conjuncts (§H2.3(2)): deterministic sites and radii, the certificate at
  the survivor field, `aD ≤ a`, and `(2 + gm)·radM ≤ Hsep`;
* `hlabLCV` (§H2.3(1)) over the labels `fam.biUnion id` of the counted outputs, the outputs in
  `i11FullOutputEvent3` (cap, crossing charge `aD·q·u`, certificate `t18Cert`). -/
inductive S18PairPredecessorDataRPdC4 (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    (AUp pUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (U₁ U₂ : ℝ → Set (Space p.d))
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (Cm K₀ δ₀ b₂ : ℝ) : Prop where
  | intro
      (C : ℝ)
      (hCdef : C = i11Upper p D E)
      (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
      (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
      (hU₁ : ∀ R, U₁ R ⊆ cappedConstraint (0 : Space p.d) R)
      (hU₂ : ∀ R, U₂ R ⊆ cappedConstraint (0 : Space p.d) R)
      (B₀ : ℝ)
      (hB₀ : 0 ≤ B₀)
      (Lab : Type)
      [decLab : DecidableEq Lab]
      (nc : ℕ)
      (J : ℕ)
      (θ₀ : ℝ)
      (H : ℝ)
      (hθ₀ : 0 ≤ θ₀)
      (hH : 1 ≤ H)
      (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
      (f : Lab → Space p.d → ℝ)
      (hf : ∀ i, Continuous (f i))
      (U : Lab → Set (Space p.d))
      (hUo : ∀ j, IsOpen (U j))
      (hUb : ∀ j, Bornology.IsBounded (U j))
      (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab → C(Space p.d, ℝ))
      (M : ℝ)
      (hF : ∀ ε R e b m Z, IsCMBounded (F ε R e b m Z) M)
      (σ : ℤ)
      (r : ℕ)
      (k : ℕ)
      (hk : 1 ≤ k)
      (θ : ℝ)
      (v₀ : ℝ)
      (α : ℝ)
      (κ : ℝ)
      (hθ : θ < 3 / 4)
      (hv₀ : 0 < v₀)
      (hv₀1 : v₀ ≤ 1)
      (hα0 : 0 < α)
      (hα1 : α < 1)
      (hκ : 0 ≤ κ)
      (hγ : 0 ≤ α * κ * θ₀ - 2 * (p.d : ℝ) * (1 - α))
      (hdecay : 0 < (α * κ * θ₀ - 2 * (p.d : ℝ) * (1 - α)) * (r : ℝ) - 2 * K₀ * (B₀ + 1))
      (hrk : ∀ m ∈ Finset.Icc r k, ⌈κ * (m : ℝ)⌉₊ ≤ m)
      (θb : ℕ × Fin nc × Fin J × ℕ → ℝ)
      (bA : ℕ × Fin nc × Fin J × ℕ → ℝ)
      (hθb : ∀ b, 0 ≤ θb b)
      (c₁ : ℝ)
      (bl : ℝ)
      (Arest : ℝ)
      (H₀ : ℝ)
      (hc₁ : 0 ≤ c₁)
      (hCc : c₁ < C)
      (hbl : 0 < bl)
      (hArest : 0 ≤ Arest)
      (εMax₀ : ℝ)
      (hεMax₀ : 0 < εMax₀)
      (hεsmall : ∀ ε ∈ Ioo 0 εMax₀, ε ^ (B₀ + 1) / (8 * C) < δ₀ ∧ ε ^ (B₀ + 1) ≤ C * AUp)
      (hgrid : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ((grid ε R e b).card : ℝ) ≤ H * ε ^ (-2 * (p.d : ℝ)))
      (hxy : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), pt₁ R e.1 ≠ pt₂ R e.2)
      -- R-D4(0): additive record data
      (zR : Lab → Space p.d)
      (radR : Lab → ℝ)
      (hradR : ∀ i, 0 < radR i)
      -- every label's bump lives inside the inner hole of its own middle shell
      (hsuppR : ∀ i, tsupport (f i) ⊆ {w | cubicalRadius (w - zR i) < radR i})
      -- the label's working data (weight `e^{−ξ f_i}`, regions, thresholds in the label's unit)
      (Θ : Lab → T18PDc3bArmData p.d)
      -- repair 1: the contract's collector radius (in the label's unit) and moduli
      (ρc : ℝ)
      (Hm : ℝ)
      (αm : ℝ)
      (βm : ℝ)
      -- repair 2: in the original coordinates of `t18pdc3bEvent` and `T18WLData.Fits`
      (hΘ : ∀ i, (∀ w, (Θ i).base.w.toContinuousMap w = Real.exp (-p.ξ.1 * f i w)) ∧
        T18PDc3bR4Ctr (Θ i) (zR i) (ρc * radR i) Hm αm βm ∧ 0 < (Θ i).base.a)
      -- repair 4: the certificates are null-measurable (§H2.3(5))
      (hCertM : ∀ i, NullMeasurableSet (t18Cert D E zR radR Θ i) (i11Law p))
      (aD : ℝ)
      (haD : 0 < aD)
      (Work : Distribution p.d → Space p.d → ℤ → Prop)
      (G : Set ℤ)
      (Lcap : ℝ)
      (ρ : ℝ)
      (Ex : ℝ → ℝ → Set (Distribution p.d))
      (hbadW : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R) ≤ pUp / 48)
      (hEx : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (Ex ε R) ≤ pUp / 48)
      (hlabCR : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ (t18pdaProfLevels p D E c ARev pRev σ) ε R → ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂ (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R, ω ∉ t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R ∪ Ex ε R → ω ∈ s18GoodSet p D E C → ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R) (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤ ENNReal.ofReal ((AUp + 2 * s18RecEta B₀ C ε) * i11RawUnit p c R 0 ω) → ENNReal.ofReal C * (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R) (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤ (i11Metric E ω).internal (cappedConstraint (0 : Space p.d) R) (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) + ENNReal.ofReal (ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω) → ∃ b ∈ assemblyBins nc J B₀ θ₀ ε, ∃ L : S18SurvivorLabelCoreRWSPd p D E ω R k r (assemblyQ b) f (Sel R e) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ (fun Z => F ε R e b Z.card Z) c (θb b) U (bA b) c₁ κ C (ε ^ (B₀ + 1)), L.S0 ⊆ grid ε R e b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (L.S0.card : ℝ) * assemblyQ b
          -- R-D4(2): the four additive conjuncts
          ∧ (∀ i ∈ L.S0, L.z i = zR i ∧ L.rad i = radR i)
          ∧ (∀ i ∈ L.S0, ω ∈ t18Cert D E zR radR Θ i)
          ∧ aD ≤ L.a
          ∧ (2 + L.gm) * L.radM ≤ L.Hsep)
      -- R-D4(1): the ledger clause over the counted outputs' labels, event 3
      (hlabLCV : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R,
        S18ScaleDensityAt θ (t18pdaProfLevels p D E c ARev pRev σ) ε R →
        ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
        ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ∀ m ∈ Finset.Icc r k, ∀ᵐ ω ∂(i11Law p),
        let fam := ((grid ε R e b).powersetCard m).filter (fun Z => addFun ω (F ε R e b m Z) ∈
          i11FullOutputEvent3 p D E (Sel R e) f U Z (F ε R e b m Z) (cappedConstraint 0 R)
            ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁
            ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
            (AUp + 2 * s18RecEta B₀ C ε) zR radR aD (assemblyQ b) (t18Cert D E zR radR Θ))
        Nonempty (S18LedgerLabelCoreWV p D E (Sel R e) R ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
          ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω U f
          (fam.biUnion id) fam (i11RawUnit p c R 0) (bA b) ⌈κ * (m : ℝ)⌉₊ (assemblyQ b)
          (ε ^ (B₀ + 1)) C c₁ Arest bl H₀ (F ε R e b m) c))
      : S18PairPredecessorDataRPdC4 p D E c AUp pUp ARev pRev pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ Cm K₀ δ₀ b₂

/-! ## The record's output events: event 3 with the record's parameters -/

open Classical in
/-- **The record's output events with R-D4**: `i11FullOutputEvent3` at radius `R > 0` for the menu
pair `e` (as `s18RecordEvent`), with the cap `AUp + 2·s18RecEta B₀ C ε`, the labels' sites and
radii, the crossing charge `aD`, `q = assemblyQ b` and the certificates `t18Cert`; empty otherwise. -/
noncomputable def s18RecordEvent4 (p : Parameters) (D E : Rule p)
    (Sel : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → Distribution p.d → C(unitInterval, Space p.d))
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) {Lab : Type} [DecidableEq Lab] {nc J : ℕ}
    (f : Lab → Space p.d → ℝ) (U : Lab → Set (Space p.d))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab →
      C(Space p.d, ℝ))
    (c : ℝ → ℝ) (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ) (c₁ κ C B₀ AUp : ℝ)
    (zR : Lab → Space p.d) (radR : Lab → ℝ) (aD : ℝ) (Θ : Lab → T18PDc3bArmData p.d)
    (ε R : ℝ) (e : (Fin p.d → ℚ) × (Fin p.d → ℚ)) (b : ℕ × Fin nc × Fin J × ℕ) (m : ℕ)
    (Z : Finset Lab) : Set (Distribution p.d) :=
  if h : 0 < R ∧ pt₁ R e.1 ∈ cappedConstraint (0 : Space p.d) R ∧
      pt₂ R e.2 ∈ cappedConstraint (0 : Space p.d) R then
    i11FullOutputEvent3 p D E (Sel R e) f U Z (F ε R e b m Z) (cappedConstraint (0 : Space p.d) R)
      ⟨_, h.2.1⟩ ⟨_, h.2.2⟩ c R (θb b) (bA b) c₁ ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
      (AUp + 2 * s18RecEta B₀ C ε) zR radR aD (assemblyQ b) (t18Cert D E zR radR Θ)
  else ∅

open Classical in
/-- **`hA` of the record's events 3**: event 2 (`i11_fullOutputEvent2_hA`), the cap (Borel), the
crossing clause (the named hypothesis), the certificates (`hCertM`). -/
theorem s18Record4_hA (p : Parameters) {D E : Rule p} (hD : BorelRule D) (hE : BorelRule E)
    (hmeas : S18ShiftedCrossingNullMeas p) (hDc : Canonical p D) (hDpre : PreStrong p D)
    (Sel : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → Distribution p.d → C(unitInterval, Space p.d))
    (hSelm : letI : MeasurableSpace C(unitInterval, Space p.d) := borel _
      ∀ R e, ∀ μ : Measure (Distribution p.d), IsFiniteMeasure μ → NullMeasurable (Sel R e) μ)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) {Lab : Type} [DecidableEq Lab] {nc J : ℕ}
    (f : Lab → Space p.d → ℝ) (hf : ∀ i, Continuous (f i)) (U : Lab → Set (Space p.d))
    (hUo : ∀ j, IsOpen (U j)) (hUb : ∀ j, Bornology.IsBounded (U j))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab →
      C(Space p.d, ℝ))
    (c : ℝ → ℝ) (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ) (c₁ κ C B₀ AUp : ℝ)
    (zR : Lab → Space p.d) (radR : Lab → ℝ) (aD : ℝ) (Θ : Lab → T18PDc3bArmData p.d)
    (hCertM : ∀ i, NullMeasurableSet (t18Cert D E zR radR Θ i) (i11Law p)) :
    ∀ ε R e b m Z, NullMeasurableSet
      (s18RecordEvent4 p D E Sel pt₁ pt₂ f U F c θb bA c₁ κ C B₀ AUp zR radR aD Θ ε R e b m Z)
      ((i11Law p).map id) := by
  intro ε R e b m Z
  unfold s18RecordEvent4
  split_ifs with h
  · have hK := isCompact_cappedConstraint (0 : Space p.d) R
    have hu : Measurable fun g : Distribution p.d => i11RawUnit p c R 0 g :=
      measurable_const.mul (Real.measurable_exp.comp
        (measurable_const.mul (measurable_sphereAvg_left R 0)))
    have h2 := i11_fullOutputEvent2_hA p hD hE (Sel R e) (hSelm R e) f hf U hUo hUb Z
      (F ε R e b m Z) hK ⟨_, h.2.1⟩ ⟨_, h.2.2⟩ c R (θb b) (bA b) c₁ ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
    rw [Measure.map_id] at h2 ⊢
    have hcap : MeasurableSet {g : Distribution p.d |
        (D g).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (⟨_, h.2.1⟩, ⟨_, h.2.2⟩) ≤
          ENNReal.ofReal ((AUp + 2 * s18RecEta B₀ C ε) * i11RawUnit p c R 0 g)} :=
      measurableSet_le (s18_measurable_internal_rule hD hK _ _)
        (ENNReal.measurable_ofReal.comp (measurable_const.mul hu))
    have hcross : NullMeasurableSet {g : Distribution p.d | ∀ i ∈ Z,
        MiddleShellLowerCrossing (D (addFun g (-F ε R e b m Z))).toExtMetric (zR i) (radR i)
          (aD * assemblyQ b * i11RawUnit p c R 0 g)} (i11Law p) := by
      have hset : {g : Distribution p.d | ∀ i ∈ Z,
          MiddleShellLowerCrossing (D (addFun g (-F ε R e b m Z))).toExtMetric (zR i) (radR i)
            (aD * assemblyQ b * i11RawUnit p c R 0 g)} = ⋂ i ∈ (Z : Set Lab),
          {g : Distribution p.d | MiddleShellLowerCrossing
            (D (addFun g (-F ε R e b m Z))).toExtMetric (zR i) (radR i)
            (aD * assemblyQ b * i11RawUnit p c R 0 g)} := by
        ext g
        simp only [mem_ofPred_eq, mem_iInter, Finset.mem_coe]
      rw [hset]
      exact NullMeasurableSet.biInter Z.countable_toSet fun i _ =>
        hmeas D hDc hDpre (F ε R e b m Z) (zR i) (radR i) _ (measurable_const.mul hu)
    have hcert : NullMeasurableSet {g : Distribution p.d | ∀ i ∈ Z,
        g ∈ t18Cert D E zR radR Θ i} (i11Law p) := by
      have hset : {g : Distribution p.d | ∀ i ∈ Z, g ∈ t18Cert D E zR radR Θ i} =
          ⋂ i ∈ (Z : Set Lab), t18Cert D E zR radR Θ i := by
        ext g
        simp only [mem_ofPred_eq, mem_iInter, Finset.mem_coe]
      rw [hset]
      exact NullMeasurableSet.biInter Z.countable_toSet fun i _ => hCertM i
    exact ((h2.inter hcap.nullMeasurableSet).inter hcross).inter hcert
  · exact nullMeasurableSet_empty

/-- **The certificate depends on the field only through its recentring** `t18wlRec r z`. -/
theorem t18pdc3bEvent_congr_rec {p : Parameters} (D E : Rule p) (r : ℝ) (z : Space p.d)
    (θ : T18PDc3bArmData p.d) {s s' : Distribution p.d} (h : t18wlRec r z s = t18wlRec r z s') :
    s ∈ t18pdc3bEvent D E r z θ ↔ s' ∈ t18pdc3bEvent D E r z θ := by
  have hm : t18pdc3bArmMetric D r z θ.K s = t18pdc3bArmMetric D r z θ.K s' := by
    unfold t18pdc3bArmMetric
    rw [h]
  simp only [t18pdc3bEvent, S17.localWorkingEvent, mem_ofPred_eq, S17.localAdmissibleCodes,
    S17.localPathObligation, S17.localHybridDomain, S17.localHybridObligation,
    S17.localInsertionObligation, t18pdc3bEligible, hm, h]

/-- **Recentring forgets constants** at a field whose sphere average at `(r, z)` shifts with the
constant. -/
theorem t18wlRec_addConst_of_avg {d : ℕ} {r : ℝ} {z : Space d} {g : Distribution d} {c : ℝ}
    (havg : sphereAvg (addConst g c) r z = sphereAvg g r z + c) :
    t18wlRec r z (addConst g c) = t18wlRec r z g := by
  unfold t18wlRec
  rw [havg, addConst_addConst]
  congr 1
  ring

open Classical in
/-- **`hinv` of the record's events 3**: a.s. at the shifted field, adding a constant changes
neither event 2 (`i11_fullOutputEvent2_hinv`), nor the cap and the crossing clause (both sides scale
by `e^{ξc}`), nor the certificates (recentring forgets constants). -/
theorem s18Record4_hinv (p : Parameters) {D E : Rule p} (hDpre : PreStrong p D)
    (hEpre : PreStrong p E)
    (Sel : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → Distribution p.d → C(unitInterval, Space p.d))
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) {Lab : Type} [DecidableEq Lab] {nc J : ℕ}
    (f : Lab → Space p.d → ℝ) (U : Lab → Set (Space p.d))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab →
      C(Space p.d, ℝ))
    (c : ℝ → ℝ) (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ) (hθb : ∀ b, 0 ≤ θb b) (c₁ κ C B₀ AUp : ℝ)
    (zR : Lab → Space p.d) (radR : Lab → ℝ) (hradR : ∀ i, 0 < radR i) (aD : ℝ)
    (Θ : Lab → T18PDc3bArmData p.d) :
    ∀ ε R e b m Z, ∀ᵐ ω ∂i11Law p, ∀ c' : ℝ,
      addConst (addFun (id ω) (F ε R e b m Z)) c' ∈
          s18RecordEvent4 p D E Sel pt₁ pt₂ f U F c θb bA c₁ κ C B₀ AUp zR radR aD Θ ε R e b m Z ↔
        addFun (id ω) (F ε R e b m Z) ∈
          s18RecordEvent4 p D E Sel pt₁ pt₂ f U F c θb bA c₁ κ C B₀ AUp zR radR aD Θ ε R e b m Z := by
  intro ε R e b m Z
  unfold s18RecordEvent4
  split_ifs with h
  · have hh := i11_isNormalizedLGF_id p
    set Fz := F ε R e b m Z with hFz
    have hunit := s18b2_ae_unit_addConst (i11_two_le_dim p) hh Fz (J := Unit) p.ξ.1
      (fun _ => c R) (fun _ => R) (fun _ => 0) (fun _ => h.1)
    have havg : ∀ i ∈ Z, ∀ᵐ ω ∂i11Law p, ∀ c' : ℝ,
        sphereAvg (addConst (addFun (id ω) Fz) c') (radR i) (zR i) =
          sphereAvg (addFun (id ω) Fz) (radR i) (zR i) + c' := by
      intro i _
      filter_upwards [s18b2_ae_unit_addConst (i11_two_le_dim p) hh Fz (J := Unit) p.ξ.1
        (fun _ => 1) (fun _ => radR i) (fun _ => zR i) (fun _ => hradR i)] with ω hω c'
      have h1 := hω c' ()
      simp only [one_mul] at h1
      rw [← Real.exp_add] at h1
      have h2 := Real.exp_injective h1
      have hξ : p.ξ.1 ≠ 0 := p.ξ.2.ne'
      have h3 : p.ξ.1 * sphereAvg (addConst (addFun (id ω) Fz) c') (radR i) (zR i) =
          p.ξ.1 * (sphereAvg (addFun (id ω) Fz) (radR i) (zR i) + c') := by
        rw [h2]; ring
      exact mul_left_cancel₀ hξ h3
    filter_upwards [i11_fullOutputEvent2_hinv p hDpre hEpre (Sel R e) f U Z Fz
        (cappedConstraint (0 : Space p.d) R) ⟨_, h.2.1⟩ ⟨_, h.2.2⟩ c h.1 (hθb b) (bA b) c₁
        ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1)),
      s18b2_preStrong_addConst_scale hDpre hh Fz, s18b2_preStrong_addConst_scale hDpre hh 0,
      hunit, (Filter.eventually_all_finset Z).mpr havg] with ω h2 hDs hD0 hu hav c'
    have hl : 0 < Real.exp (p.ξ.1 * c') := Real.exp_pos _
    have hl0 : ENNReal.ofReal (Real.exp (p.ξ.1 * c')) ≠ 0 := (ENNReal.ofReal_pos.mpr hl).ne'
    have hlt : ENNReal.ofReal (Real.exp (p.ξ.1 * c')) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hus : i11RawUnit p c R 0 (addConst (addFun (id ω) Fz) c') =
        Real.exp (p.ξ.1 * c') * i11RawUnit p c R 0 (addFun (id ω) Fz) := by
      have := hu c' ()
      simp only [i11RawUnit] at this ⊢
      exact this
    -- the discounted field of the shifted output is the shifted base field
    have hbase : addFun (addConst (addFun (id ω) Fz) c') (-Fz) = addConst (id ω) c' := by
      rw [addFun_addConst, addFun_neg]
    have hbase0 : addFun (addFun (id ω) Fz) (-Fz) = id ω := addFun_neg _ _
    have hD0' : (D (addConst (id ω) c')).toExtMetric =
        (D (id ω)).toExtMetric.scale (Real.exp (p.ξ.1 * c')) hl := by
      have := hD0 c'
      rwa [addFun_zero] at this
    have hsplit : ∀ A u : ℝ, ENNReal.ofReal (A * (Real.exp (p.ξ.1 * c') * u)) =
        ENNReal.ofReal (Real.exp (p.ξ.1 * c')) * ENNReal.ofReal (A * u) := by
      intro A u
      rw [← ENNReal.ofReal_mul hl.le]
      congr 1
      ring
    have hcap : (D (addConst (addFun (id ω) Fz) c')).toExtMetric.internal
          (cappedConstraint (0 : Space p.d) R) (⟨_, h.2.1⟩, ⟨_, h.2.2⟩) ≤
          ENNReal.ofReal ((AUp + 2 * s18RecEta B₀ C ε) *
            i11RawUnit p c R 0 (addConst (addFun (id ω) Fz) c')) ↔
        (D (addFun (id ω) Fz)).toExtMetric.internal (cappedConstraint (0 : Space p.d) R)
          (⟨_, h.2.1⟩, ⟨_, h.2.2⟩) ≤
          ENNReal.ofReal ((AUp + 2 * s18RecEta B₀ C ε) * i11RawUnit p c R 0 (addFun (id ω) Fz)) := by
      rw [hDs c', ExtMetric.internal_scale, hus, hsplit]
      exact ENNReal.mul_le_mul_iff_right hl0 hlt
    have hcross : ∀ i : Lab,
        MiddleShellLowerCrossing (D (addFun (addConst (addFun (id ω) Fz) c') (-Fz))).toExtMetric
          (zR i) (radR i)
          (aD * assemblyQ b * i11RawUnit p c R 0 (addConst (addFun (id ω) Fz) c')) ↔
        MiddleShellLowerCrossing (D (addFun (addFun (id ω) Fz) (-Fz))).toExtMetric (zR i) (radR i)
          (aD * assemblyQ b * i11RawUnit p c R 0 (addFun (id ω) Fz)) := by
      intro i
      rw [hbase, hbase0, hD0', hus]
      refine forall_congr' fun x => forall_congr' fun y => imp_congr_right fun _ =>
        imp_congr_right fun _ => ?_
      show ENNReal.ofReal (aD * assemblyQ b * (Real.exp (p.ξ.1 * c') *
          i11RawUnit p c R 0 (addFun (id ω) Fz))) ≤
          ((D (id ω)).toExtMetric.scale (Real.exp (p.ξ.1 * c')) hl).dist (x, y) ↔ _
      rw [ExtMetric.scale_apply, hsplit]
      exact ENNReal.mul_le_mul_iff_right hl0 hlt
    have hcert : ∀ i ∈ Z, (addConst (addFun (id ω) Fz) c' ∈ t18Cert D E zR radR Θ i ↔
        addFun (id ω) Fz ∈ t18Cert D E zR radR Θ i) := fun i hi =>
      t18pdc3bEvent_congr_rec D E (radR i) (zR i) (Θ i)
        (t18wlRec_addConst_of_avg (hav i hi c'))
    simp only [i11FullOutputEvent3, mem_inter_iff, mem_ofPred_eq]
    rw [h2 c', hcap]
    refine and_congr (and_congr Iff.rfl (forall₂_congr fun i _ => hcross i))
      (forall₂_congr fun i hi => hcert i hi)
  · exact Filter.Eventually.of_forall fun _ _ => by simp only [Set.mem_empty_iff_false]


/-! ## The survivor side: outputs in event 3 -/

/-- A survivor scene whose output clause implies another (on subsets of `S0`) is a scene for the
other clause. -/
def S18SurvivorSceneAVisE.mono_out {X α : Type*} [DecidableEq α] {D E : ExtMetric X} {K : Set X}
    {S0 : Finset α} {k r : ℕ} {q : ℝ} {Out Out' : Finset α → Prop}
    (sc : S18SurvivorSceneAVisE D E K S0 k r q Out) (h : ∀ Z ⊆ S0, Out Z → Out' Z) :
    S18SurvivorSceneAVisE D E K S0 k r q Out' :=
  { sc with hout := fun Z hZ hc => h Z hZ.1 (sc.hout Z hZ hc) }

open Classical in
/-- **R6-F4Record: the record's survivor clause with outputs in event 3.** As
`s18_hlab_of_coreRWPdC` + `s18_hsurvL_of_labelDataVisPd` (core → windows → label data → scene for
event 2), and every output of the scene lies in event 3 at the survivor field: the cap is the
near-maximal event's own `hDle`; the crossing of each label of `Z` is the core's `hlow` moved to the
discounted field by lemma L1 (`F_Z` vanishes on the label's shell by `hsuppR`, the first conjunct and
the color separation), with charge `aD·q·u ≤ a·q·S ≤ m i` (third conjunct, `hmLB`, `hSu`); the
certificate is the second conjunct. -/
theorem s18_hsurvL_of_coreRWSPdC4 (p : Parameters) {D E : Rule p} (c : ℝ → ℝ) (hc : ∀ r, 0 ≤ c r)
    {C : ℝ} (hC : 0 < C) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (B₀ : ℝ) {Lab : Type} [DecidableEq Lab] (nc J : ℕ)
    (θ₀ : ℝ) (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
    (f : Lab → Space p.d → ℝ) (hf : ∀ i, Continuous (f i)) (U : Lab → Set (Space p.d))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab →
      C(Space p.d, ℝ))
    (Gprof : Set ℤ) (r k : ℕ) (θ v₀ κ : ℝ) (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ) (c₁ : ℝ)
    (εMax₀ : ℝ) (badL : ℝ → ℝ → Set (Distribution p.d))
    (hxy : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), pt₁ R e.1 ≠ pt₂ R e.2)
    (AUp : ℝ) (zR : Lab → Space p.d) (radR : Lab → ℝ)
    (hsuppR : ∀ i, tsupport (f i) ⊆ {w | cubicalRadius (w - zR i) < radR i})
    (aD : ℝ) (Θ : Lab → T18PDc3bArmData p.d)
    (hlabCR : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
          (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
          (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
        ω ∉ badL ε R → ω ∈ s18GoodSet p D E C →
        ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
        (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
          ENNReal.ofReal ((AUp + 2 * s18RecEta B₀ C ε) * i11RawUnit p c R 0 ω) →
        ENNReal.ofReal C * (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
          (i11Metric E ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) +
            ENNReal.ofReal (ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω) →
        ∃ b ∈ assemblyBins nc J B₀ θ₀ ε,
        ∃ L : S18SurvivorLabelCoreRWSPd p D E ω R k r (assemblyQ b) f (Sel R e)
            ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩
            (fun Z => F ε R e b Z.card Z) c (θb b) U (bA b) c₁ κ C (ε ^ (B₀ + 1)),
          L.S0 ⊆ grid ε R e b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (L.S0.card : ℝ) * assemblyQ b
          ∧ (∀ i ∈ L.S0, L.z i = zR i ∧ L.rad i = radR i)
          ∧ (∀ i ∈ L.S0, ω ∈ t18Cert D E zR radR Θ i)
          ∧ aD ≤ L.a
          ∧ (2 + L.gm) * L.radM ≤ L.Hsep) :
    ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → S18ScaleDensityAt θ Gprof ε R →
      ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
          (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
          (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
        ω ∉ badL ε R → ω ∈ (fun _ _ => s18GoodSet p D E C) ε R →
        ∃ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
        ∃ b ∈ assemblyBins nc J B₀ θ₀ ε, ∃ S0 : Finset Lab, S0 ⊆ grid ε R e b ∧
          v₀ / (Real.log ε⁻¹) ^ 2 ≤ (S0.card : ℝ) * assemblyQ b ∧
          Nonempty (S18SurvivorSceneAVisE (i11Metric D ω) (i11Metric E ω)
            (cappedConstraint (0 : Space p.d) R) S0 k r (assemblyQ b)
            (fun Z => ω ∈ s18RecordEvent4 p D E Sel pt₁ pt₂ f U F c θb bA c₁ κ C B₀ AUp zR radR aD Θ
              ε R e b Z.card Z)) := by
  intro Sel hSel ε hε R hR hdens ω hω hbad hgood
  obtain ⟨⟨hgD, hgE⟩, hcomp⟩ := hgood
  obtain ⟨q₁, hq₁, q₂, hq₂, h₁, h₂, hDle, hnm⟩ := hω
  have he : (q₁, q₂) ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)) :=
    Finset.mem_product.mpr ⟨hq₁, hq₂⟩
  obtain ⟨b, hb, L, hL0, hunit, hzr, hcert, haDa, -⟩ := hlabCR Sel hSel ε hε R hR hdens ω
    ⟨q₁, hq₁, q₂, hq₂, h₁, h₂, hDle, hnm⟩ hbad ⟨⟨hgD, hgE⟩, hcomp⟩ (q₁, q₂) he hDle hnm
  have hxR := hpt₁ R hR q₁
  have hyR := hpt₂ R hR q₂
  have hDfin : (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
      (⟨pt₁ R q₁, hxR⟩, ⟨pt₂ R q₂, hyR⟩) < ⊤ :=
    hDle.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨Lc, hSc⟩ := (L.toRW hcomp).core hf hgD hgE hcomp (hxy ε hε R hR _ he)
    (fun g hg => hSel R (q₁, q₂) hxR hyR g hg) hDfin
  have hu0 : 0 ≤ i11RawUnit p c R 0 ω := mul_nonneg (hc R) (Real.exp_pos _).le
  have hδS : 0 ≤ ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω :=
    mul_nonneg (Real.rpow_nonneg hε.1.le _) hu0
  obtain ⟨L', hS0⟩ := Lc.data hf hgD hDfin hC.le hδS hnm
  have hS : L'.S0 = L.S0 := hS0.trans hSc
  obtain ⟨sc⟩ := L'.scene (hxy ε hε R hR _ he) (fun g hg => hSel R (q₁, q₂) hxR hyR g hg) hC.le
  have hmono : ∀ Z ⊆ L'.S0,
      ω ∈ i11FullOutputEvent2 p D E (Sel R (q₁, q₂)) f U Z (F ε R (q₁, q₂) b Z.card Z)
        (cappedConstraint (0 : Space p.d) R) ⟨pt₁ R q₁, hxR⟩ ⟨pt₂ R q₂, hyR⟩ c R (θb b) (bA b) c₁
        ⌈κ * (Z.card : ℝ)⌉₊ C (ε ^ (B₀ + 1)) →
      ω ∈ s18RecordEvent4 p D E Sel pt₁ pt₂ f U F c θb bA c₁ κ C B₀ AUp zR radR aD Θ
        ε R (q₁, q₂) b Z.card Z := by
    intro Z hZ hout
    have hZ' : Z ⊆ L.S0 := hS ▸ hZ
    unfold s18RecordEvent4
    simp only [hR, hxR, hyR, and_self, ↓reduceDIte]
    refine ⟨⟨⟨hout, hDle⟩, ?_⟩, fun i hi => hcert i (hZ' hi)⟩
    intro i hi
    obtain ⟨hz, hr⟩ := hzr i (hZ' hi)
    have hvan := s18_profileSum_vanish_shell f L.S0 Z hZ' L.z L.rad L.hrad L.hgm L.hgw L.hsuppf
      L.hcolor hi (by rw [hz, hr]; exact hsuppR i) (F ε R (q₁, q₂) b Z.card Z)
      (fun w => L.hFof Z w)
    have hcr := s18_middleShellLowerCrossing_shift p D hgD (F ε R (q₁, q₂) b Z.card Z)
      (L.hrad i (hZ' hi)) hvan (L.hlow i (hZ' hi))
    rw [hz, hr] at hcr
    intro x y hx hy
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hcr x y hx hy)
    have hm := L.hmLB i (hZ' hi)
    rw [L.hSu] at hm
    calc aD * assemblyQ b * i11RawUnit p c R 0 ω ≤ L.a * assemblyQ b * i11RawUnit p c R 0 ω :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right haDa L.hq.le) hu0
      _ ≤ L.m i := hm
  exact ⟨(q₁, q₂), he, b, hb, L'.S0, hS ▸ hL0, hS ▸ hunit, ⟨sc.mono_out hmono⟩⟩

/-! ## The ledger side: inputs over the labels of the counted outputs -/

open Classical in
/-- **The `hgeomScene` field for the output events 3**, at one index, from inputs whose label set is
`fam.biUnion id` (`i11_ledgerScene2_ae` with `hsub` the identity of `biUnion` up to the decidability
instance). -/
theorem i11_ledgerScene3_ae (p : Parameters) {D E : Rule p} (hDpre : PreStrong p D)
    {Cl : ℝ} (hup : UpperConst (i11Law p) (i11Metric D) (i11Metric E) Cl) (hCl : 0 < Cl)
    {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (hCc : c₁ < Cl) {Arest : ℝ} (hArest : 0 ≤ Arest)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {K : Set (Space p.d)}
    (hK : IsCompact K) (x y : K) (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P, (g, P) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y K
        (s18ConstrainedSpeed D K x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y K (s18ConstrainedSpeed D K x y))
    {Lab : Type} [DecidableEq Lab] (U : Lab → Set (Space p.d)) (f : Lab → Space p.d → ℝ)
    (labels : Finset Lab) (Fof : Finset Lab → C(Space p.d, ℝ)) (c : ℝ → ℝ) (R θ bA C' δ' AUpη : ℝ)
    (zR : Lab → Space p.d) (radR : Lab → ℝ) (aD q' : ℝ) (Cert : Lab → Set (Distribution p.d))
    {q δ bl H₀ κ : ℝ} {k m : ℕ} (hmk : m ≤ k)
    (hin : ∀ᵐ h ∂i11Law p, Nonempty (I11LedgerInputs p D E Sel K x y h U f
      (((labels.powersetCard m).filter fun Z =>
        addFun (id h) (Fof Z) ∈ i11FullOutputEvent3 p D E Sel f U Z (Fof Z) K x y c R θ bA c₁
          ⌈κ * (m : ℝ)⌉₊ C' δ' AUpη zR radR aD q' Cert).biUnion id)
      ((labels.powersetCard m).filter fun Z =>
        addFun (id h) (Fof Z) ∈ i11FullOutputEvent3 p D E Sel f U Z (Fof Z) K x y c R θ bA c₁
          ⌈κ * (m : ℝ)⌉₊ C' δ' AUpη zR radR aD q' Cert)
      (fun g => i11RawUnit p c R 0 g) bA ⌈κ * (m : ℝ)⌉₊ q δ Cl c₁ Arest bl H₀)) :
    ∀ᵐ h ∂i11Law p, Nonempty (S18LedgerSceneSw (i11Metric D h) (i11Metric E h) K
      ((labels.powersetCard m).filter fun Z =>
        addFun (id h) (Fof Z) ∈ i11FullOutputEvent3 p D E Sel f U Z (Fof Z) K x y c R θ bA c₁
          ⌈κ * (m : ℝ)⌉₊ C' δ' AUpη zR radR aD q' Cert)
      q δ k m κ Cl c₁ bl Arest H₀) := by
  filter_upwards [hin, i11_pin_metric_ae p hDpre, hup.2] with h hI hpin hcomp
  obtain ⟨I⟩ := hI
  set fam := (labels.powersetCard m).filter fun Z =>
    addFun (id h) (Fof Z) ∈ i11FullOutputEvent3 p D E Sel f U Z (Fof Z) K x y c R θ bA c₁
      ⌈κ * (m : ℝ)⌉₊ C' δ' AUpη zR radR aD q' Cert with hfam
  have hsub : ∀ (inst : DecidableEq Lab) (i : Lab), i ∈ @Finset.biUnion (Finset Lab) Lab inst fam id →
      i ∈ fam.biUnion id := by
    intro inst i hi
    obtain ⟨Z, hZ, hiZ⟩ := Finset.mem_biUnion.mp hi
    exact Finset.mem_biUnion.mpr ⟨Z, hZ, hiZ⟩
  have hmem : ∀ Z ∈ fam, addFun h (Fof Z) ∈ i11FullOutputEvent p D E Sel f U Z (Fof Z) K x y c
      R θ bA c₁ ⌈κ * (m : ℝ)⌉₊ := fun Z hZ => (Finset.mem_filter.mp hZ).2.1.1.1.1
  exact i11_ledgerSceneSw_of_outputEvents p D E Sel hK x y hxy hSelRel h (Real.exp_pos _) hpin
    I.hfin U f Fof (fun g => i11RawUnit p c R 0 g) bA ⌈κ * (m : ℝ)⌉₊ fam
    (fun j hj => I.hUK j (hsub _ j hj))
    (fun j hj j' hj' hjj' => I.hUdisj j (hsub _ j hj) j' (hsub _ j' hj') hjj')
    (fun Z hZ => (hmem Z hZ).2) (fun Z hZ => (hmem Z hZ).1.1)
    I.z I.rad I.m I.Γ (fun i hi => I.hrad i (hsub _ i hi)) (fun i hi => I.hΓ i (hsub _ i hi))
    (fun i hi => I.hshell i (hsub _ i hi)) (fun i hi => I.hposf i (hsub _ i hi))
    (fun i hi => I.hfar i (hsub _ i hi)) (fun i hi => I.hlow i (hsub _ i hi))
    (fun i hi j hj hij => I.hΓdisj i (hsub _ i hi) j (hsub _ j hj) hij)
    I.hq I.hS hCl hc₁ hCc hArest I.hcharge (fun i hi => I.hm i (hsub _ i hi)) I.hM0 I.hcap I.hH₀
    hcomp
    (fun Z hZ => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hZ).1).2.le.trans hmk)
    le_rfl I.hbS I.hhyb

open Classical in
/-- **The ledger field of the record with R-D4** from the a.s. ledger inputs over the counted
outputs' labels (`i11_ledgerScene3_ae`). -/
theorem s18Record4_hgeom (p : Parameters) {D E : Rule p} (hDpre : PreStrong p D) (c : ℝ → ℝ)
    {C : ℝ} (hC : 0 < C) (hup : UpperConst (i11Law p) (i11Metric D) (i11Metric E) C)
    (Sel : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → Distribution p.d → C(unitInterval, Space p.d))
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (hSel : S18RecordSelector p D pt₁ pt₂ Sel)
    {Lab : Type} [DecidableEq Lab] {nc J : ℕ} (f : Lab → Space p.d → ℝ) (U : Lab → Set (Space p.d))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab →
      C(Space p.d, ℝ))
    (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ) {c₁ bl Arest H₀ κ B₀ : ℝ} {k : ℕ} (hc₁ : 0 ≤ c₁)
    (hCc : c₁ < C) (hArest : 0 ≤ Arest)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
    (AUp : ℝ) (zR : Lab → Space p.d) (radR : Lab → ℝ) (aD : ℝ) (Θ : Lab → T18PDc3bArmData p.d)
    (ε R : ℝ) (hR : 0 < R) (e : (Fin p.d → ℚ) × (Fin p.d → ℚ))
    (hxR : pt₁ R e.1 ∈ cappedConstraint (0 : Space p.d) R)
    (hyR : pt₂ R e.2 ∈ cappedConstraint (0 : Space p.d) R) (hxy : pt₁ R e.1 ≠ pt₂ R e.2)
    (b : ℕ × Fin nc × Fin J × ℕ) (m : ℕ) (hmk : m ≤ k)
    (hin : ∀ᵐ ω ∂i11Law p, Nonempty (I11LedgerInputs p D E (Sel R e)
        (cappedConstraint (0 : Space p.d) R) ⟨_, hxR⟩ ⟨_, hyR⟩ ω U f
        ((((grid ε R e b).powersetCard m).filter fun Z =>
          addFun (id ω) (F ε R e b m Z) ∈ i11FullOutputEvent3 p D E (Sel R e) f U Z
            (F ε R e b m Z) (cappedConstraint (0 : Space p.d) R) ⟨_, hxR⟩ ⟨_, hyR⟩ c R (θb b)
            (bA b) c₁ ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
            (AUp + 2 * s18RecEta B₀ C ε) zR radR aD (assemblyQ b) (t18Cert D E zR radR Θ)).biUnion id)
        (((grid ε R e b).powersetCard m).filter fun Z =>
          addFun (id ω) (F ε R e b m Z) ∈ i11FullOutputEvent3 p D E (Sel R e) f U Z
            (F ε R e b m Z) (cappedConstraint (0 : Space p.d) R) ⟨_, hxR⟩ ⟨_, hyR⟩ c R (θb b)
            (bA b) c₁ ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
            (AUp + 2 * s18RecEta B₀ C ε) zR radR aD (assemblyQ b) (t18Cert D E zR radR Θ))
        (fun g => i11RawUnit p c R 0 g) (bA b) ⌈κ * (m : ℝ)⌉₊ (assemblyQ b) (ε ^ (B₀ + 1)) C c₁
        Arest bl H₀)) :
    ∀ᵐ ω ∂i11Law p, Nonempty (S18LedgerSceneSw (i11Metric D ω) (i11Metric E ω)
      (cappedConstraint (0 : Space p.d) R)
      (((grid ε R e b).powersetCard m).filter (fun Z =>
        addFun (id ω) (F ε R e b m Z) ∈
          s18RecordEvent4 p D E Sel pt₁ pt₂ f U F c θb bA c₁ κ C B₀ AUp zR radR aD Θ ε R e b m Z))
      (assemblyQ b) (ε ^ (B₀ + 1)) k m κ C c₁ bl Arest H₀) := by
  have hL := i11_ledgerScene3_ae p hDpre hup hC hc₁ hCc hArest (Sel R e)
    (isCompact_cappedConstraint (0 : Space p.d) R) ⟨_, hxR⟩ ⟨_, hyR⟩ hxy
    (fun g hg => hSel R e hxR hyR g hg) U f (grid ε R e b) (F ε R e b m) c R (θb b) (bA b) C
    (ε ^ (B₀ + 1)) (AUp + 2 * s18RecEta B₀ C ε) zR radR aD (assemblyQ b) (t18Cert D E zR radR Θ)
    (q := assemblyQ b) (δ := ε ^ (B₀ + 1)) (bl := bl) (H₀ := H₀) (κ := κ)
    (k := k) (m := m) hmk hin
  filter_upwards [hL] with ω hω
  have hfam : ((grid ε R e b).powersetCard m).filter (fun Z =>
        addFun (id ω) (F ε R e b m Z) ∈
          s18RecordEvent4 p D E Sel pt₁ pt₂ f U F c θb bA c₁ κ C B₀ AUp zR radR aD Θ ε R e b m Z) =
      ((grid ε R e b).powersetCard m).filter (fun Z =>
        addFun (id ω) (F ε R e b m Z) ∈ i11FullOutputEvent3 p D E (Sel R e) f U Z
          (F ε R e b m Z) (cappedConstraint (0 : Space p.d) R) ⟨_, hxR⟩ ⟨_, hyR⟩ c R (θb b)
          (bA b) c₁ ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
          (AUp + 2 * s18RecEta B₀ C ε) zR radR aD (assemblyQ b) (t18Cert D E zR radR Θ)) := by
    refine Finset.filter_congr fun Z _ => ?_
    unfold s18RecordEvent4
    simp only [hR, hxR, hyR, and_self, ↓reduceDIte]
  rw [hfam]
  exact hω

open Classical in
/-- **R6-F4Record: the record's ledger clause gives the ledger inputs** over the counted outputs'
labels (`s18_hlabL_of_coreWVg` with `labels := fam.biUnion id` and event 3; the cores' `hfamEv` is
read off event 3 ⊆ event 2). -/
theorem s18_hgeomL_of_coreWVg4 (p : Parameters) {D E : Rule p}
    (hgDae : ∀ᵐ h ∂i11Law p, h ∈ s18GoodField p D)
    (hgEae : ∀ᵐ h ∂i11Law p, h ∈ s18GoodField p E)
    (c : ℝ → ℝ) (hc : ∀ r, 0 ≤ c r) {C : ℝ} (hC : 0 < C)
    (hup : UpperConst (i11Law p) (i11Metric D) (i11Metric E) C)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (B₀ : ℝ) {Lab : Type} [DecidableEq Lab] (nc J : ℕ)
    (θ₀ : ℝ)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
    (f : Lab → Space p.d → ℝ) (U : Lab → Set (Space p.d))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab →
      C(Space p.d, ℝ))
    (Gprof : Set ℤ) (r k : ℕ) (θ κ : ℝ)
    (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ) (hθb : ∀ b, 0 ≤ θb b)
    {c₁ bl Arest H₀ : ℝ} (hc₁ : 0 ≤ c₁) (hArest : 0 ≤ Arest) (εMax₀ : ℝ)
    (hxy : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), pt₁ R e.1 ≠ pt₂ R e.2)
    (AUp : ℝ) (zR : Lab → Space p.d) (radR : Lab → ℝ) (aD : ℝ) (Θ : Lab → T18PDc3bArmData p.d)
    (hlabLCV : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
      ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ∀ m ∈ Finset.Icc r k, ∀ᵐ ω ∂(i11Law p),
      let fam := ((grid ε R e b).powersetCard m).filter (fun Z => addFun ω (F ε R e b m Z) ∈
        i11FullOutputEvent3 p D E (Sel R e) f U Z (F ε R e b m Z) (cappedConstraint 0 R)
          ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁
          ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
          (AUp + 2 * s18RecEta B₀ C ε) zR radR aD (assemblyQ b) (t18Cert D E zR radR Θ))
      Nonempty (S18LedgerLabelCoreWV p D E (Sel R e) R ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
        ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω U f
        (fam.biUnion id) fam (i11RawUnit p c R 0) (bA b) ⌈κ * (m : ℝ)⌉₊ (assemblyQ b)
        (ε ^ (B₀ + 1)) C c₁ Arest bl H₀ (F ε R e b m) c)) :
    ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
      ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ∀ m ∈ Finset.Icc r k,
      ∀ᵐ ω ∂i11Law p, Nonempty (I11LedgerInputs p D E (Sel R e)
        (cappedConstraint (0 : Space p.d) R) ⟨_, hpt₁ R hR e.1⟩ ⟨_, hpt₂ R hR e.2⟩ ω U f
        ((((grid ε R e b).powersetCard m).filter fun Z =>
          addFun (id ω) (F ε R e b m Z) ∈ i11FullOutputEvent3 p D E (Sel R e) f U Z
            (F ε R e b m Z) (cappedConstraint (0 : Space p.d) R) ⟨_, hpt₁ R hR e.1⟩
            ⟨_, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁ ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
            (AUp + 2 * s18RecEta B₀ C ε) zR radR aD (assemblyQ b) (t18Cert D E zR radR Θ)).biUnion id)
        (((grid ε R e b).powersetCard m).filter fun Z =>
          addFun (id ω) (F ε R e b m Z) ∈ i11FullOutputEvent3 p D E (Sel R e) f U Z
            (F ε R e b m Z) (cappedConstraint (0 : Space p.d) R) ⟨_, hpt₁ R hR e.1⟩
            ⟨_, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁ ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
            (AUp + 2 * s18RecEta B₀ C ε) zR radR aD (assemblyQ b) (t18Cert D E zR radR Θ))
        (fun g => i11RawUnit p c R 0 g) (bA b) ⌈κ * (m : ℝ)⌉₊ (assemblyQ b) (ε ^ (B₀ + 1)) C c₁
        Arest bl H₀) := by
  intro Sel hSel ε hε R hR hdens e he b hb m hm
  filter_upwards [hlabLCV Sel hSel ε hε R hR hdens e he b hb m hm, hgDae,
    hgEae, hup.2] with ω hL hgD hgE hcomp
  obtain ⟨L₀⟩ := hL
  have hev : ∀ Z ∈ ((grid ε R e b).powersetCard m).filter (fun Z => addFun ω (F ε R e b m Z) ∈
      i11FullOutputEvent3 p D E (Sel R e) f U Z (F ε R e b m Z) (cappedConstraint 0 R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁
        ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
        (AUp + 2 * s18RecEta B₀ C ε) zR radR aD (assemblyQ b) (t18Cert D E zR radR Θ)),
      addFun ω (F ε R e b m Z) ∈ i11FullOutputEvent2 p D E (Sel R e) f U Z (F ε R e b m Z)
        (cappedConstraint 0 R) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R (θb b)
        (bA b) c₁ ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1)) :=
    fun Z hZ => (Finset.mem_filter.mp hZ).2.1.1.1
  obtain ⟨L⟩ := L₀.toCoreV hgD (hxy ε hε R hR e he)
    (fun g hg => hSel R e (hpt₁ R hR e.1) (hpt₂ R hR e.2) g hg) hev
  obtain ⟨Ld⟩ := L.data hgD hgE (hcomp ·) (hxy ε hε R hR e he)
    (fun g hg => hSel R e (hpt₁ R hR e.1) (hpt₂ R hR e.2) g hg) hC.le hc₁ hArest
    (Real.rpow_nonneg hε.1.le _) (hθb b) (hc R) hev
  exact Ld.inputs


open Classical in
/-- **R6-F4Record: one complete `S18SceneDataSwAVisGE` for canonical pairs with the output events
`i11FullOutputEvent3`** (R-D4): `A := s18RecordEvent4`, `hA` from the named hypothesis and
`hCertM`, `hinv` from `s18Record4_hinv`, the ledger scenes from inputs over the labels
`fam.biUnion id` of the counted outputs. -/
theorem s18_sceneRecordAVisGE_canonical4 (p : Parameters) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (c : ℝ → ℝ) {C AUp pUp : ℝ} (hC : 0 < C) (hpUp : 0 < pUp)
    (hup : UpperConst (i11Law p) (i11Metric D) (i11Metric E) C)
    -- SV-18.3: menus at the two collars, at every mesh `δ < δ₀`
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (U₁ U₂ : ℝ → Set (Space p.d)) (hU₁ : ∀ R, U₁ R ⊆ cappedConstraint (0 : Space p.d) R)
    (hU₂ : ∀ R, U₂ R ⊆ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) {Cm K₀ δ₀ B₀ : ℝ} (hCm : 0 ≤ Cm) (hδ₀ : 0 < δ₀)
    (hB₀ : 0 ≤ B₀)
    (hWm₁ : ∀ δ ∈ Ioo 0 δ₀, ((Wm₁ δ).card : ℝ) ≤ Cm * δ ^ (-K₀))
    (hWm₂ : ∀ δ ∈ Ioo 0 δ₀, ((Wm₂ δ).card : ℝ) ≤ Cm * δ ^ (-K₀))
    (hacc₁ : ∀ δ ∈ Ioo 0 δ₀, ∀ R : ℝ, 0 < R → (i11Law p).real {ω | ¬ ∀ x,
      cubicalRadius (x - 0) = R → S08GeodesicContact (i11Metric D ω) R (AUp * i11RawUnit p c R 0 ω) x →
        ∃ q ∈ Wm₁ δ, ∃ (hx : x ∈ U₁ R) (hq : pt₁ R q ∈ U₁ R),
          (i11Metric D ω).internal (U₁ R) (⟨x, hx⟩, ⟨pt₁ R q, hq⟩) ≤
            ENNReal.ofReal (δ * i11RawUnit p c R 0 ω)} ≤ pUp / 24)
    (hacc₂ : ∀ δ ∈ Ioo 0 δ₀, ∀ R : ℝ, 0 < R → (i11Law p).real {ω | ¬ ∀ x,
      cubicalRadius (x - 0) = 2 * R → S08GeodesicContact (i11Metric D ω) R (AUp * i11RawUnit p c R 0 ω) x →
        ∃ q ∈ Wm₂ δ, ∃ (hx : x ∈ U₂ R) (hq : pt₂ R q ∈ U₂ R),
          (i11Metric D ω).internal (U₂ R) (⟨x, hx⟩, ⟨pt₂ R q, hq⟩) ≤
            ENNReal.ofReal (δ * i11RawUnit p c R 0 ω)} ≤ pUp / 24)
    -- the label universe: bins, grids, profiles, activity regions
    (Lab : Type) [DecidableEq Lab] (nc J : ℕ) {θ₀ H : ℝ} (hθ₀ : 0 ≤ θ₀) (hH : 1 ≤ H)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
    (f : Lab → Space p.d → ℝ) (hf : ∀ i, Continuous (f i)) (U : Lab → Set (Space p.d))
    (hUo : ∀ j, IsOpen (U j)) (hUb : ∀ j, Bornology.IsBounded (U j))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab →
      C(Space p.d, ℝ)) {M : ℝ} (hF : ∀ ε R e b m Z, IsCMBounded (F ε R e b m Z) M)
    -- counting constants (SV-18.22, `exists_assembly_constants`)
    (Gprof : Set ℤ) (σ : ℤ) (r k : ℕ) (hk : 1 ≤ k) {θ v₀ α κ : ℝ} (hθ : θ < 3 / 4)
    (hv₀ : 0 < v₀) (hv₀1 : v₀ ≤ 1) (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 ≤ κ)
    (hγ : 0 ≤ α * κ * θ₀ - 2 * (p.d : ℝ) * (1 - α))
    (hdecay : 0 < (α * κ * θ₀ - 2 * (p.d : ℝ) * (1 - α)) * (r : ℝ) - 2 * K₀ * (B₀ + 1))
    (hrk : ∀ m ∈ Finset.Icc r k, ⌈κ * (m : ℝ)⌉₊ ≤ m)
    -- event and ledger constants
    (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ) (hθb : ∀ b, 0 ≤ θb b)
    {c₁ bl Arest H₀ : ℝ} (hc₁ : 0 ≤ c₁) (hCc : c₁ < C) (hbl : 0 < bl) (hArest : 0 ≤ Arest)
    -- smallness of `ε`
    {εMax₀ : ℝ} (hεMax₀ : 0 < εMax₀)
    (hεsmall : ∀ ε ∈ Ioo 0 εMax₀, ε ^ (B₀ + 1) / (8 * C) < δ₀ ∧ ε ^ (B₀ + 1) ≤ C * AUp)
    (hgrid : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
      ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ((grid ε R e b).card : ℝ) ≤ H * ε ^ (-2 * (p.d : ℝ)))
    (hxy : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), pt₁ R e.1 ≠ pt₂ R e.2)
    -- the label system: its failure event, the survivor side's a.s. set, and its two clauses
    (hmeas : S18ShiftedCrossingNullMeas p)
    (zR : Lab → Space p.d) (radR : Lab → ℝ) (hradR : ∀ i, 0 < radR i) (aD : ℝ)
    (Θ : Lab → T18PDc3bArmData p.d)
    (hCertM : ∀ i, NullMeasurableSet (t18Cert D E zR radR Θ i) (i11Law p))
    (badL : ℝ → ℝ → Set (Distribution p.d))
    (hbadL : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (badL ε R) ≤ pUp / 24)
    (Good : ℝ → ℝ → Set (Distribution p.d))
    (hGood : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → ∀ᵐ ω ∂i11Law p, ω ∈ Good ε R)
    (hsurvL : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → S18ScaleDensityAt θ Gprof ε R →
      ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
          (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
          (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
        ω ∉ badL ε R → ω ∈ Good ε R →
        ∃ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
        ∃ b ∈ assemblyBins nc J B₀ θ₀ ε, ∃ S0 : Finset Lab, S0 ⊆ grid ε R e b ∧
          v₀ / (Real.log ε⁻¹) ^ 2 ≤ (S0.card : ℝ) * assemblyQ b ∧
          Nonempty (S18SurvivorSceneAVisE (i11Metric D ω) (i11Metric E ω)
            (cappedConstraint (0 : Space p.d) R) S0 k r (assemblyQ b)
            (fun Z => ω ∈ s18RecordEvent4 p D E Sel pt₁ pt₂ f U F c θb bA c₁ κ C B₀ AUp zR radR aD Θ ε R e b
              Z.card Z)))
    (hgeomL : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
      ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ∀ m ∈ Finset.Icc r k,
      ∀ᵐ ω ∂i11Law p, Nonempty (I11LedgerInputs p D E (Sel R e)
        (cappedConstraint (0 : Space p.d) R) ⟨_, hpt₁ R hR e.1⟩ ⟨_, hpt₂ R hR e.2⟩ ω U f
        ((((grid ε R e b).powersetCard m).filter fun Z =>
          addFun (id ω) (F ε R e b m Z) ∈ i11FullOutputEvent3 p D E (Sel R e) f U Z
            (F ε R e b m Z) (cappedConstraint (0 : Space p.d) R) ⟨_, hpt₁ R hR e.1⟩
            ⟨_, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁ ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
            (AUp + 2 * s18RecEta B₀ C ε) zR radR aD (assemblyQ b) (t18Cert D E zR radR Θ)).biUnion id)
        (((grid ε R e b).powersetCard m).filter fun Z =>
          addFun (id ω) (F ε R e b m Z) ∈ i11FullOutputEvent3 p D E (Sel R e) f U Z
            (F ε R e b m Z) (cappedConstraint (0 : Space p.d) R) ⟨_, hpt₁ R hR e.1⟩
            ⟨_, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁ ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
            (AUp + 2 * s18RecEta B₀ C ε) zR radR aD (assemblyQ b) (t18Cert D E zR radR Θ))
        (fun g => i11RawUnit p c R 0 g) (bA b) ⌈κ * (m : ℝ)⌉₊ (assemblyQ b) (ε ^ (B₀ + 1)) C c₁
        Arest bl H₀)) :
    ∃ X : S18SceneDataSwAVisGE (i11Law p) id (i11Metric D) (i11Metric E)
      (fun R h => i11RawUnit p c R 0 h) C AUp pUp, X.Gprof = Gprof ∧ X.σ = σ := by
  obtain ⟨Sel, hSel, hSelm⟩ := exists_s18RecordSelector p hD.1 pt₁ pt₂
  have h8C : 0 < 8 * C := by positivity
  have hηε : ∀ ε ∈ Ioo 0 εMax₀, s18RecEta B₀ C ε = ε ^ (B₀ + 1) / (8 * C) := fun ε hε =>
    max_eq_left (div_pos (Real.rpow_pos_of_pos hε.1 _) h8C).le
  have hW : ∀ (Wm : ℝ → Finset (Fin p.d → ℚ)),
      (∀ δ ∈ Ioo 0 δ₀, ((Wm δ).card : ℝ) ≤ Cm * δ ^ (-K₀)) →
      ∀ δ ∈ Ioo 0 (8 * C * δ₀), ((s18RecW Wm C δ).card : ℝ) ≤ Cm * (8 * C) ^ K₀ * δ ^ (-K₀) := by
    intro Wm hWm δ hδ
    have hδ' : δ / (8 * C) ∈ Ioo 0 δ₀ :=
      ⟨div_pos hδ.1 h8C, by rw [div_lt_iff₀ h8C]; linarith [hδ.2]⟩
    have e : (δ / (8 * C)) ^ (-K₀) = (8 * C) ^ K₀ * δ ^ (-K₀) := by
      rw [Real.div_rpow hδ.1.le h8C.le, Real.rpow_neg h8C.le, div_inv_eq_mul, mul_comm]
    calc ((s18RecW Wm C δ).card : ℝ) ≤ Cm * (δ / (8 * C)) ^ (-K₀) := hWm _ hδ'
      _ = Cm * (8 * C) ^ K₀ * δ ^ (-K₀) := by rw [e]; ring
  have hδacc : ∀ ε ∈ Ioo 0 εMax₀, 0 < ε ^ (B₀ + 1) ∧ ε ^ (B₀ + 1) ≤ C * AUp ∧
      4 * C * s18RecEta B₀ C ε ≤ ε ^ (B₀ + 1) / 2 := by
    intro ε hε
    refine ⟨Real.rpow_pos_of_pos hε.1 _, (hεsmall ε hε).2, ?_⟩
    rw [hηε ε hε]
    apply le_of_eq
    field_simp
    ring
  exact ⟨{
    G₁ := Fin p.d → ℚ
    G₂ := Fin p.d → ℚ
    Lab := Lab
    W₁ := s18RecW Wm₁ C
    W₂ := s18RecW Wm₂ C
    pt₁ := pt₁
    pt₂ := pt₂
    U₁ := U₁
    U₂ := U₂
    hU₁ := hU₁
    hU₂ := hU₂
    Cm := Cm * (8 * C) ^ K₀
    K₀ := K₀
    δ₀ := 8 * C * δ₀
    B₀ := B₀
    hCm := mul_nonneg hCm (Real.rpow_nonneg h8C.le _)
    hδ₀ := mul_pos h8C hδ₀
    hB₀ := hB₀
    hW₁ := hW Wm₁ hWm₁
    hW₂ := hW Wm₂ hWm₂
    δacc := fun ε => ε ^ (B₀ + 1)
    η := s18RecEta B₀ C
    hη := fun ε => le_max_right _ _
    εMax₀ := εMax₀
    hεMax₀ := hεMax₀
    hδacc := hδacc
    κF := Fin 5
    Fk := Finset.univ
    badk := s18RecBadG p D E c C AUp B₀ pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ badL Good
    ζ := s18RecZeta pUp
    hbadk := s18RecBadG_le p c hC hup pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ hacc₁ hacc₂
      (fun ε hε => (hεsmall ε hε).1) badL hbadL Good hGood
    hζ := s18RecZeta_sum pUp
    hgood := fun ε _ R _ ω hω => by
      obtain ⟨h0, h1, h2, -, -⟩ := s18RecBadG_good p c pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ badL Good ε R ω hω
      exact ⟨h0, h1, h2⟩
    nc := nc
    J := J
    θ₀ := θ₀
    hθ₀ := hθ₀
    grid := grid
    H := H
    hH := hH
    hgrid := hgrid
    A := s18RecordEvent4 p D E Sel pt₁ pt₂ f U F c θb bA c₁ κ C B₀ AUp zR radR aD Θ
    hA := s18Record4_hA p hD.1 hE.1 hmeas hD hDpre Sel hSelm pt₁ pt₂ f hf U hUo hUb F c θb bA c₁ κ C B₀ AUp
      zR radR aD Θ hCertM
    F := F
    M := M
    hF := hF
    hinv := s18Record4_hinv p hDpre hEpre Sel pt₁ pt₂ f U F c θb bA hθb c₁ κ C B₀ AUp zR radR hradR
      aD Θ
    Gprof := Gprof
    σ := σ
    r := r
    k := k
    hk := hk
    θ := θ
    v₀ := v₀
    α := α
    κ := κ
    hθ := hθ
    hv₀ := hv₀
    hv₀1 := hv₀1
    hα0 := hα0
    hα1 := hα1
    hκ := hκ
    hγ := hγ
    hdecay := hdecay
    hrk := hrk
    hsurvScene := fun ε hε R hR hdens ω hω hωU => by
      obtain ⟨-, -, -, h3, h4⟩ := s18RecBadG_good p c pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ badL Good ε R ω hωU
      exact hsurvL Sel hSel ε hε R hR hdens ω hω h3 h4
    H₀ := H₀
    Cl := C
    c₁ := c₁
    bl := bl
    Arest := Arest
    hCc := hCc
    hbl := hbl
    hgeomScene := fun ε hε R hR hdens e he b hb m hm =>
      s18Record4_hgeom p hDpre c hC hup Sel pt₁ pt₂ hSel f U F θb bA hc₁ hCc hArest grid AUp zR radR aD Θ ε R hR e
        (hpt₁ R hR e.1) (hpt₂ R hR e.2) (hxy ε hε R hR e he) b m (Finset.mem_Icc.mp hm).2
        (hgeomL Sel hSel ε hε R hR hdens e he b hb m hm) }, rfl, rfl⟩

open Classical in
/-- **R6-F4Record: IF-11's predecessors at one threshold `b₂`** from the record's two clauses with
R-D4 (`hlabCR` with the four conjuncts, `hlabLCV` over the counted outputs' labels in event 3). -/
theorem i11_suppressionPredecessors_of_coresFLSgPdC4 (p : Parameters)
    {D E : Rule p} (hgDae : ∀ᵐ h ∂i11Law p, h ∈ s18GoodField p D)
    (hgEae : ∀ᵐ h ∂i11Law p, h ∈ s18GoodField p E)
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (c : ℝ → ℝ) (hc : ∀ r, 0 ≤ c r) {C AUp pUp ARev pRev : ℝ} (hCdef : C = i11Upper p D E)
    (hAUp : 0 < AUp) (hpUp : 0 < pUp)
    -- Corollary 13.9 for `(D, E)`
    {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hlow : LowerConst (i11Law p) (i11Metric D) (i11Metric E) c₀)
    (hup₀ : UpperConst (i11Law p) (i11Metric D) (i11Metric E) C₀)
    (hnd : ¬ ∀ᵐ h ∂i11Law p, ∀ x y, i11Metric D h (x, y) = 0 ∨ i11Metric D h (x, y) = ⊤)
    -- SV-18.3: menus at the two collars, at every mesh `δ < δ₀`
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (U₁ U₂ : ℝ → Set (Space p.d)) (hU₁ : ∀ R, U₁ R ⊆ cappedConstraint (0 : Space p.d) R)
    (hU₂ : ∀ R, U₂ R ⊆ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) {Cm K₀ δ₀ B₀ : ℝ} (hCm : 0 ≤ Cm) (hδ₀ : 0 < δ₀)
    (hB₀ : 0 ≤ B₀)
    (hWm₁ : ∀ δ ∈ Ioo 0 δ₀, ((Wm₁ δ).card : ℝ) ≤ Cm * δ ^ (-K₀))
    (hWm₂ : ∀ δ ∈ Ioo 0 δ₀, ((Wm₂ δ).card : ℝ) ≤ Cm * δ ^ (-K₀))
    (hacc₁ : ∀ δ ∈ Ioo 0 δ₀, ∀ R : ℝ, 0 < R → (i11Law p).real {ω | ¬ ∀ x,
      cubicalRadius (x - 0) = R → S08GeodesicContact (i11Metric D ω) R (AUp * i11RawUnit p c R 0 ω) x →
        ∃ q ∈ Wm₁ δ, ∃ (hx : x ∈ U₁ R) (hq : pt₁ R q ∈ U₁ R),
          (i11Metric D ω).internal (U₁ R) (⟨x, hx⟩, ⟨pt₁ R q, hq⟩) ≤
            ENNReal.ofReal (δ * i11RawUnit p c R 0 ω)} ≤ pUp / 24)
    (hacc₂ : ∀ δ ∈ Ioo 0 δ₀, ∀ R : ℝ, 0 < R → (i11Law p).real {ω | ¬ ∀ x,
      cubicalRadius (x - 0) = 2 * R → S08GeodesicContact (i11Metric D ω) R (AUp * i11RawUnit p c R 0 ω) x →
        ∃ q ∈ Wm₂ δ, ∃ (hx : x ∈ U₂ R) (hq : pt₂ R q ∈ U₂ R),
          (i11Metric D ω).internal (U₂ R) (⟨x, hx⟩, ⟨pt₂ R q, hq⟩) ≤
            ENNReal.ofReal (δ * i11RawUnit p c R 0 ω)} ≤ pUp / 24)
    -- the label universe: bins, grids, profiles, activity regions
    (Lab : Type) [DecidableEq Lab] (nc J : ℕ) {θ₀ H : ℝ} (hθ₀ : 0 ≤ θ₀) (hH : 1 ≤ H)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
    (f : Lab → Space p.d → ℝ) (hf : ∀ i, Continuous (f i)) (U : Lab → Set (Space p.d))
    (hUo : ∀ j, IsOpen (U j)) (hUb : ∀ j, Bornology.IsBounded (U j))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab →
      C(Space p.d, ℝ)) {M : ℝ} (hF : ∀ ε R e b m Z, IsCMBounded (F ε R e b m Z) M)
    -- counting constants (SV-18.22, `exists_assembly_constants`)
    (Gprof : Set ℤ) (σ : ℤ) (r k : ℕ) (hk : 1 ≤ k) {θ v₀ α κ : ℝ} (hθ : θ < 3 / 4)
    (hv₀ : 0 < v₀) (hv₀1 : v₀ ≤ 1) (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 ≤ κ)
    (hγ : 0 ≤ α * κ * θ₀ - 2 * (p.d : ℝ) * (1 - α))
    (hdecay : 0 < (α * κ * θ₀ - 2 * (p.d : ℝ) * (1 - α)) * (r : ℝ) - 2 * K₀ * (B₀ + 1))
    (hrk : ∀ m ∈ Finset.Icc r k, ⌈κ * (m : ℝ)⌉₊ ≤ m)
    -- event and ledger constants
    (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ) (hθb : ∀ b, 0 ≤ θb b)
    {c₁ bl Arest H₀ : ℝ} (hc₁ : 0 ≤ c₁) (hCc : c₁ < C) (hbl : 0 < bl) (hArest : 0 ≤ Arest)
    -- smallness of `ε`
    {εMax₀ : ℝ} (hεMax₀ : 0 < εMax₀)
    (hεsmall : ∀ ε ∈ Ioo 0 εMax₀, ε ^ (B₀ + 1) / (8 * C) < δ₀ ∧ ε ^ (B₀ + 1) ≤ C * AUp)
    (hgrid : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
      ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ((grid ε R e b).card : ℝ) ≤ H * ε ^ (-2 * (p.d : ℝ)))
    (hxy : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), pt₁ R e.1 ≠ pt₂ R e.2)
    -- R-D4's data and the one named hypothesis
    (hmeas : S18ShiftedCrossingNullMeas p)
    (zR : Lab → Space p.d) (radR : Lab → ℝ) (hradR : ∀ i, 0 < radR i) (aD : ℝ)
    (Θ : Lab → T18PDc3bArmData p.d)
    (hCertM : ∀ i, NullMeasurableSet (t18Cert D E zR radR Θ i) (i11Law p))
    (hsuppR : ∀ i, tsupport (f i) ⊆ {w | cubicalRadius (w - zR i) < radR i})
    -- the label system: its failure event, the survivor side's a.s. set, and its two clauses
    (badL : ℝ → ℝ → Set (Distribution p.d))
    (hbadL : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (badL ε R) ≤ pUp / 24)
    (hlabCR : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
          (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
          (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
        ω ∉ badL ε R → ω ∈ s18GoodSet p D E C →
        ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
        (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
          ENNReal.ofReal ((AUp + 2 * s18RecEta B₀ C ε) * i11RawUnit p c R 0 ω) →
        ENNReal.ofReal C * (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
          (i11Metric E ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) +
            ENNReal.ofReal (ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω) →
        ∃ b ∈ assemblyBins nc J B₀ θ₀ ε,
        ∃ L : S18SurvivorLabelCoreRWSPd p D E ω R k r (assemblyQ b) f (Sel R e)
            ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩
            (fun Z => F ε R e b Z.card Z) c (θb b) U (bA b) c₁ κ C (ε ^ (B₀ + 1)),
          L.S0 ⊆ grid ε R e b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (L.S0.card : ℝ) * assemblyQ b
          ∧ (∀ i ∈ L.S0, L.z i = zR i ∧ L.rad i = radR i)
          ∧ (∀ i ∈ L.S0, ω ∈ t18Cert D E zR radR Θ i)
          ∧ aD ≤ L.a
          ∧ (2 + L.gm) * L.radM ≤ L.Hsep)
    (hlabLCV : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
      ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ∀ m ∈ Finset.Icc r k, ∀ᵐ ω ∂(i11Law p),
      let fam := ((grid ε R e b).powersetCard m).filter (fun Z => addFun ω (F ε R e b m Z) ∈
        i11FullOutputEvent3 p D E (Sel R e) f U Z (F ε R e b m Z) (cappedConstraint 0 R)
          ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁
          ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
          (AUp + 2 * s18RecEta B₀ C ε) zR radR aD (assemblyQ b) (t18Cert D E zR radR Θ))
      Nonempty (S18LedgerLabelCoreWV p D E (Sel R e) R ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
        ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω U f
        (fam.biUnion id) fam (i11RawUnit p c R 0) (bA b) ⌈κ * (m : ℝ)⌉₊ (assemblyQ b)
        (ε ^ (B₀ + 1)) C c₁ Arest bl H₀ (F ε R e b m) c))
    (b₂ : ℝ)
    (htransport : ∀ j ∈ S18CappedGoodLevels (i11Law p) (i11Metric E) (i11Metric D)
        (fun R h => i11RawUnit p c R 0 h) ARev pRev b₂, j + σ ∈ Gprof) :
    ∃ ι β L : Type, S18SuppressionPredecessors ι β L (i11Law p) id
      (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h)
      (i11Upper p D E) AUp pUp ARev pRev b₂ := by
  subst hCdef
  obtain ⟨hcpos, hcC, hae, -, -⟩ := exists_optimal_comparison_constants hc₀ hlow hup₀ hnd
  have hCpos : 0 < i11Upper p D E := lt_of_lt_of_le hcpos hcC
  have hup : UpperConst (i11Law p) (i11Metric D) (i11Metric E) (i11Upper p D E) :=
    ⟨hcpos.le.trans hcC, hae.mono fun ω h x y => (h x y).2⟩
  have hAUp' := hAUp
  obtain ⟨X, hG, hσ⟩ := s18_sceneRecordAVisGE_canonical4 p hD hDpre hE hEpre c hCpos hpUp hup pt₁ pt₂
    hpt₁ hpt₂ U₁ U₂ hU₁ hU₂ Wm₁ Wm₂ hCm hδ₀ hB₀ hWm₁ hWm₂ hacc₁ hacc₂ Lab nc J hθ₀ hH grid f hf U
    hUo hUb F hF Gprof σ r k hk hθ hv₀ hv₀1 hα0 hα1 hκ hγ hdecay hrk θb bA hθb hc₁ hCc hbl hArest
    hεMax₀ hεsmall hgrid hxy hmeas zR radR hradR aD Θ hCertM badL hbadL
    (fun _ _ => s18GoodSet p D E (i11Upper p D E))
    (fun _ _ _ _ => s18GoodSet_ae_of_good p hgDae hgEae hup)
    (s18_hsurvL_of_coreRWSPdC4 p c hc hCpos pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ B₀ nc J θ₀ grid f hf U F Gprof r
      k θ v₀ κ θb bA c₁ εMax₀ badL hxy AUp zR radR hsuppR aD Θ hlabCR)
    (s18_hgeomL_of_coreWVg4 p hgDae hgEae c hc hCpos hup pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ B₀ nc J θ₀ grid f U
      F Gprof r k θ κ θb bA hθb hc₁ hArest εMax₀ hxy AUp zR radR aD Θ hlabLCV)
  exact ⟨X.G₁ × X.G₂, ℕ × Fin X.nc × Fin X.J × ℕ, Finset X.Lab,
    X.predecessors (i11_two_le_dim p) (i11_isNormalizedLGF_id p) measurable_id
      (fun R h => mul_nonneg (hc R) (Real.exp_pos _).le) hCpos hAUp'
      (by rw [hG, hσ]; exact htransport)⟩

open Classical in
/-- **R6-F4Record: the field `pairPredecessors` from the record with R-D4** — the binders of
`s18_asm5PairPredecessorField_of_pathMenusPdC` with `hdata` producing `S18PairPredecessorDataRPdC4`,
and the one named hypothesis `hmeas : S18ShiftedCrossingNullMeas p` (null-measurability of the
crossing clause of `i11FullOutputEvent3`). -/
theorem s18_asm5PairPredecessorField_of_pathMenusPdC4 (p : Parameters)
    (hmeas : S18ShiftedCrossingNullMeas p)
    (hB : I13CanonicalBoundedBallsInput p) (hcor : S18PairCor139Input p)
    (pt₁ pt₂ : Rule p → (ℝ → ℝ) → ℝ → (Fin p.d → ℚ) → Space p.d)
    (U₁ U₂ : Rule p → (ℝ → ℝ) → ℝ → Set (Space p.d))
    (hmenu : ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      S08CollarGeodesicMenuInput p D c (pt₁ D c) (pt₂ D c) (U₁ D c) (U₂ D c))
    (hdata : ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      ∀ p₀ A₀ : ℝ, 0 < p₀ → 0 < A₀ →
      ∃ AUp pUp ARev pRev : ℝ, A₀ ≤ AUp ∧ 0 < pUp ∧ pUp ≤ p₀ ∧ A₀ ≤ ARev ∧ 0 < pRev ∧
        pRev ≤ p₀ ∧ ∀ (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (Cm K₀ δ₀ : ℝ),
          S18MenuOutputG p D c AUp pUp (pt₁ D c) (pt₂ D c) (U₁ D c) (U₂ D c) Wm₁ Wm₂ Cm K₀ δ₀ →
          ∀ b₂ : ℝ, (i11Upper p D E)⁻¹ < b₂ → i11Upper p E D / 2 ≤ b₂ → b₂ < i11Upper p E D →
          S18PairPredecessorDataRPdC4 p D E c AUp pUp ARev pRev (pt₁ D c) (pt₂ D c) (U₁ D c)
            (U₂ D c) Wm₁ Wm₂ Cm K₀ δ₀ b₂) :
    S01.ASM5PairPredecessorField p := by
  intro D E hD hDpre hE hEpre c hc hprof p₀ A₀ hp₀ hA₀
  obtain ⟨c₀, C₀, hc₀, hlow, hup₀, hnd⟩ := hcor D E hD hDpre hE hEpre
  obtain ⟨AUp, pUp, ARev, pRev, h1, h2, h3, h4, h5, h6, X⟩ :=
    hdata D E hD hDpre hE hEpre c hc hprof p₀ A₀ hp₀ hA₀
  have hAUp : 0 < AUp := hA₀.trans_le h1
  obtain ⟨nrm₁, nrm₂, Bn, hBn, hBn₁, hBn₂, hin₁, hin₂⟩ :=
    hmenu D E hD hDpre hE hEpre c hc hprof AUp hAUp
  obtain ⟨Wm₁, Wm₂, Cm, K₀, δ₀, hM⟩ :=
    s18_recordMenus_of_geoMesh p D c AUp (pt₁ D c) (pt₂ D c) (U₁ D c) (U₂ D c) nrm₁ nrm₂ hBn
      hBn₁ hBn₂ hin₁ hin₂ h2
  refine ⟨AUp, pUp, ARev, pRev, h1, h2, h3, h4, h5, h6, ?_⟩
  intro b₂ hb1 hb2 hb3
  obtain ⟨C, hCdef, hpt₁, hpt₂, hU₁, hU₂, B₀, hB₀, Lab, nc, J, θ₀, H, hθ₀, hH, grid, f, hf, U, hUo, hUb, F, M, hF, σ, r, k, hk, θ, v₀, α, κ, hθ, hv₀, hv₀1, hα0, hα1, hκ, hγ, hdecay, hrk, θb, bA, hθb, c₁, bl, Arest, H₀, hc₁, hCc, hbl, hArest, εMax₀, hεMax₀, hεsmall, hgrid, hxy, zR, radR, hradR, hsuppR, Θ, ρc, Hm, αm, βm, hΘ, hCertM, aD, haD,
    Work, G, Lcap, ρ, Ex, hbadW, hEx, hlabCR, hlabLCV⟩ :=
    X Wm₁ Wm₂ Cm K₀ δ₀ hM b₂ hb1 hb2 hb3
  obtain ⟨hCm, hδ₀, hWm₁, hWm₂, hacc₁, hacc₂⟩ := hM
  have hbadL : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real
      (t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R ∪ Ex ε R) ≤ pUp / 24 := by
    intro ε hε R hR
    have h1 := hbadW ε hε R hR
    have h2 := hEx ε hε R hR
    calc (i11Law p).real (t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R ∪ Ex ε R)
        ≤ (i11Law p).real (t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R) +
            (i11Law p).real (Ex ε R) := measureReal_union_le _ _
      _ ≤ pUp / 24 := by linarith
  exact
    i11_suppressionPredecessors_of_coresFLSgPdC4 p (s18GoodField_ae_of_balls p hB hD hDpre)
      (s18GoodField_ae_of_balls p hB hE hEpre) hD hDpre hE hEpre c hc hCdef hAUp h2 hc₀ hlow
      hup₀ hnd (pt₁ D c) (pt₂ D c) hpt₁ hpt₂ (U₁ D c) (U₂ D c) hU₁ hU₂ Wm₁ Wm₂ hCm hδ₀ hB₀ hWm₁
      hWm₂ hacc₁ hacc₂ Lab nc J hθ₀ hH grid f hf U hUo hUb F hF (t18pdaProfLevels p D E c ARev pRev σ) σ r k hk hθ hv₀ hv₀1 hα0 hα1
      hκ hγ hdecay hrk θb bA hθb hc₁ hCc hbl hArest hεMax₀ hεsmall hgrid hxy
      hmeas zR radR hradR aD Θ hCertM hsuppR
      (fun ε R => t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R ∪ Ex ε R) hbadL
      hlabCR hlabLCV b₂ (t18pda_htransport p D E c ARev pRev σ b₂ hb1 hb2 hb3)


/-! ## §C probes on the new record (R6-F4Record)

* thick point (D4's attack): every label the ledger speaks about at `ω` carries its own crossing at
  `ω` by membership in event 3 (`t18pdc4_ledger_hlow_of_event3`), so `t18pdd_hlabLCV_noBad`'s
  conclusion "every label of the deterministic universe `grid ε R e b` is a.s. good" is no longer
  extracted: the ledger's labels are `fam.biUnion id`, which depend on `ω`;
* degenerate instance: universes smaller than `m` have empty families and empty label sets
  (`t18pdc4_fam_empty_of_card_lt`);
* vacuity: event 3 counts a subfamily of event 2's family (`t18pdc4_fam_subset`), and the survivor
  outputs still lie in event 3 (`s18_hsurvL_of_coreRWSPdC4`); an empty certificate makes the
  survivor clause unsatisfiable (`t18pdc4_cert_empty_absurd`), so `Cert := ∅` is no hole. -/

open Classical in
/-- **Thick-point probe.** Every label of the counted outputs' label set carries, at the base field
`ω`, the middle-shell crossing at its own site and radius with charge `aD·q·S`, where `S` is the
common unit of the outputs (the ledger core's `huF`): the ledger's per-label crossing is read off
event 3, not demanded at labels outside every output. -/
theorem t18pdc4_ledger_hlow_of_event3 (p : Parameters) (D E : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {Lab : Type} [DecidableEq Lab]
    (f : Lab → Space p.d → ℝ) (U : Lab → Set (Space p.d)) (labels : Finset Lab) (m : ℕ)
    (Fof : Finset Lab → C(Space p.d, ℝ)) (K : Set (Space p.d)) (x y : K) (c : ℝ → ℝ)
    (R θ b c1 : ℝ) (n : ℕ) (C δ AUpη : ℝ) (zR : Lab → Space p.d) (radR : Lab → ℝ) (aD q : ℝ)
    (Cert : Lab → Set (Distribution p.d)) (ω : Distribution p.d) (S : ℝ)
    (huF : ∀ Z ∈ (labels.powersetCard m).filter (fun Z => addFun ω (Fof Z) ∈
        i11FullOutputEvent3 p D E Sel f U Z (Fof Z) K x y c R θ b c1 n C δ AUpη zR radR aD q Cert),
      i11RawUnit p c R 0 (addFun ω (Fof Z)) = S) :
    ∀ i ∈ ((labels.powersetCard m).filter (fun Z => addFun ω (Fof Z) ∈
        i11FullOutputEvent3 p D E Sel f U Z (Fof Z) K x y c R θ b c1 n C δ AUpη zR radR aD q
          Cert)).biUnion id,
      MiddleShellLowerCrossing (D ω).toExtMetric (zR i) (radR i) (aD * q * S) ∧
        ∃ Z ⊆ labels, i ∈ Z ∧ addFun ω (Fof Z) ∈ Cert i := by
  intro i hi
  obtain ⟨Z, hZ, hiZ⟩ := Finset.mem_biUnion.mp hi
  have hmem := (Finset.mem_filter.mp hZ).2
  have hcr := hmem.1.2 i hiZ
  rw [addFun_neg, huF Z hZ] at hcr
  exact ⟨hcr, Z, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hZ).1).1, hiZ, hmem.2 i hiZ⟩

open Classical in
/-- **Degenerate probe.** A universe with fewer than `m` labels has no counted output of size `m`,
hence an empty ledger label set. -/
theorem t18pdc4_fam_empty_of_card_lt {Lab : Type} [DecidableEq Lab] (labels : Finset Lab) (m : ℕ)
    (hm : labels.card < m) (P : Finset Lab → Prop) [DecidablePred P] :
    (labels.powersetCard m).filter P = ∅ ∧ ((labels.powersetCard m).filter P).biUnion id = ∅ := by
  have h0 : labels.powersetCard m = ∅ := Finset.powersetCard_eq_empty.mpr hm
  simp [h0]

open Classical in
/-- **Vacuity probe (1).** Event 3's counted family is a subfamily of event 2's. -/
theorem t18pdc4_fam_subset (p : Parameters) (D E : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {Lab : Type} [DecidableEq Lab]
    (f : Lab → Space p.d → ℝ) (U : Lab → Set (Space p.d)) (labels : Finset Lab) (m : ℕ)
    (Fof : Finset Lab → C(Space p.d, ℝ)) (K : Set (Space p.d)) (x y : K) (c : ℝ → ℝ)
    (R θ b c1 : ℝ) (n : ℕ) (C δ AUpη : ℝ) (zR : Lab → Space p.d) (radR : Lab → ℝ) (aD q : ℝ)
    (Cert : Lab → Set (Distribution p.d)) (ω : Distribution p.d) :
    (labels.powersetCard m).filter (fun Z => addFun ω (Fof Z) ∈
        i11FullOutputEvent3 p D E Sel f U Z (Fof Z) K x y c R θ b c1 n C δ AUpη zR radR aD q Cert)
      ⊆ (labels.powersetCard m).filter (fun Z => addFun ω (Fof Z) ∈
        i11FullOutputEvent2 p D E Sel f U Z (Fof Z) K x y c R θ b c1 n C δ) := by
  intro Z hZ
  rw [Finset.mem_filter] at hZ ⊢
  exact ⟨hZ.1, hZ.2.1.1.1⟩

/-- **Vacuity probe (2).** With empty certificates the survivor conclusion of `hlabCR` (second new
conjunct together with the unit count `v₀/(log ε⁻¹)² ≤ |S0|·q`, `v₀ > 0`, `0 < ε < 1`) is
unsatisfiable: `Cert := ∅` is not a trivial instance. -/
theorem t18pdc4_cert_empty_absurd {X Lab : Type} (Cert : Lab → Set X) (hE : ∀ i, Cert i = ∅)
    (ω : X) (S0 : Finset Lab) (hS0 : ∀ i ∈ S0, ω ∈ Cert i) {v₀ ε q : ℝ} (hv₀ : 0 < v₀)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hcard : v₀ / (Real.log ε⁻¹) ^ 2 ≤ (S0.card : ℝ) * q) : False := by
  have hS : S0 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    have := hS0 i hi
    rw [hE i] at this
    exact this
  rw [hS, Finset.card_empty, Nat.cast_zero, zero_mul] at hcard
  have hlog : 0 < Real.log ε⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hε0, hε1⟩)
  have : 0 < v₀ / (Real.log ε⁻¹) ^ 2 := div_pos hv₀ (pow_pos hlog 2)
  linarith

end

end PositiveQMetric

end

#print axioms PositiveQMetric.t18Cert
#print axioms PositiveQMetric.i11FullOutputEvent3
#print axioms PositiveQMetric.i11FullOutputEvent3_subset
#print axioms PositiveQMetric.s18_middleShellLowerCrossing_shift
#print axioms PositiveQMetric.s18_profileSum_vanish_shell
#print axioms PositiveQMetric.S18ShiftedCrossingNullMeas
#print axioms PositiveQMetric.S18PairPredecessorDataRPdC4
#print axioms PositiveQMetric.s18Record4_hA
#print axioms PositiveQMetric.t18pdc3bEvent_congr_rec
#print axioms PositiveQMetric.t18wlRec_addConst_of_avg
#print axioms PositiveQMetric.s18Record4_hinv
#print axioms PositiveQMetric.S18SurvivorSceneAVisE.mono_out
#print axioms PositiveQMetric.s18_hsurvL_of_coreRWSPdC4
#print axioms PositiveQMetric.i11_ledgerScene3_ae
#print axioms PositiveQMetric.s18Record4_hgeom
#print axioms PositiveQMetric.s18_hgeomL_of_coreWVg4
#print axioms PositiveQMetric.s18_sceneRecordAVisGE_canonical4
#print axioms PositiveQMetric.i11_suppressionPredecessors_of_coresFLSgPdC4
#print axioms PositiveQMetric.s18_asm5PairPredecessorField_of_pathMenusPdC4
#print axioms PositiveQMetric.t18pdc4_ledger_hlow_of_event3
#print axioms PositiveQMetric.t18pdc4_fam_empty_of_card_lt
#print axioms PositiveQMetric.t18pdc4_fam_subset
#print axioms PositiveQMetric.t18pdc4_cert_empty_absurd
