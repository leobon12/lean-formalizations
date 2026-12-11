import PositiveQMetric.S21.T21R5R4

/-!
# T5-R4Chain, part 1: the shell-excess coincidence, the `SubsetRest'` bridge, the own charge

Deterministic lemmas for field 3's field-level chain on the R4 bundle (`S21/T21R5R4Steps.lean`).

* `t21r5r4_weightedLen_eq_len`: the weighted length of a curve in the weight-one region is its
  length;
* `t21r5r4_shellExcess_weighted`: **the shell-excess coincidence** — if the weight `w` is `1` on the
  closed `k`-th shell of `z`, then `s21BShellExcess (D.weighted w) E z R ε s k =
  s21BShellExcess D E z R ε s k` (an arm of the closed shell is a finite-length `D_w`-curve iff it
  is a finite-length `D`-curve, `ExtMetric.rectifiable_weighted_iff`, with the same length);
* `t21r5r4_shellContract_weighted`: hence the contract at `D` gives the contract at `D_w` when
  `w = 1` on the label's hollow band `{R 0 ≤ ‖·−z‖_∞ < Rinf}`;
* `t21r5r4_restorationAvail_of_contract`: Lemma 13.37 at one outcome from the contract (the proof
  of `s21B_outputPred_of_shell`, for one label);
* `t21r5r4_outputPred_of_shell`: `s21B_outputPred_of_shell` with the side conditions asked only of
  labels with a nonempty support (for the others the restoration clause is vacuous: it asks a visit
  to the support);
* `t21r5r4_subsetRest_of_subsetRest'`: **the missing bridge `T21R5cSubsetRest' → T21R5cSubsetRest`**
  (restoration for every minimizer of `D_{g−f_Z}` from the contract at `D_g`, through the
  coincidence: the discount weight is `1` on the label's hollow band);
* `t21r5r4_ownCharge_of_lower`: the own-region charge in `D_w` from a lower crossing of `E`,
  `E ≤ C D` and `w ≥ m` (QAUDIT-9 §G2.4's base-field argument);
* `t21r5r4_unit_ge_of_bin`: the bin class gives `s ≥ 2^{-n} S`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open HigherDimLQGMetric.DGZ (linfDist)

namespace PositiveQMetric

open S19 HigherDimLQGMetric LQGMetric.MetricGeometry

variable {d : ℕ}

/-! ### Weight one -/

/-- The weighted length of a curve along which the weight is `1` is its length. -/
theorem t21r5r4_weightedLen_eq_len (D : ExtMetric (Space d)) {w : Space d → ℝ}
    {P : ℝ → Space d} {a b : ℝ} (hab : a ≤ b) (h1 : ∀ t ∈ Icc a b, w (P t) = 1) :
    D.weightedLen w P a b = D.len P a b := by
  have hle : D.weightedLen w P a b ≤ ENNReal.ofReal 1 * D.len P a b :=
    weightedLength_le_ofReal_mul_curveLength fun s hs => (h1 s hs).le
  have hge : ENNReal.ofReal 1 * D.len P a b ≤ D.weightedLen w P a b :=
    ofReal_mul_curveLength_le_weightedLength hab fun s hs => (h1 s hs).ge
  rw [ENNReal.ofReal_one, one_mul] at hle hge
  exact le_antisymm hle hge

/-! ### The shell-excess coincidence -/

/-- **The shell-excess coincidence**: if the weight is `1` on the closed `k`-th shell, the least
all-arm excess of that shell is the same for `D` and for `D` weighted by `w`. -/
theorem t21r5r4_shellExcess_weighted (D E : ExtMetric (Space d)) (w : Space d → ℝ)
    (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x) (z : Space d) (R : ℕ → ℝ) (ε s : ℝ)
    (k : ℕ) (h1 : ∀ x, R k ≤ linfDist z x → linfDist z x ≤ R (k + 1) → w x = 1) :
    s21BShellExcess (D.weighted w hw hpos) E z R ε s k = s21BShellExcess D E z R ε s k := by
  have key : ∀ (A : ℝ → Space d) (a b : ℝ), b2ShellArm z R k A a b →
      (((D.weighted w hw hpos).IsCurve A a b ∧ (D.weighted w hw hpos).len A a b < ⊤) ↔
        (D.IsCurve A a b ∧ D.len A a b < ⊤)) ∧
      (D.IsCurve A a b → (D.weighted w hw hpos).len A a b = D.len A a b) := by
    intro A a b hA
    have hab : a ≤ b := hA.1.le
    have h1A : ∀ t ∈ Icc a b, w (A t) = 1 := fun t ht =>
      h1 _ (hA.2.2.1 t ht).1 (hA.2.2.1 t ht).2
    have hrect := D.rectifiable_weighted_iff w hw hpos (P := A) hab
    refine ⟨?_, fun hc => ?_⟩
    · simp only [ExtMetric.IsCurve, lt_top_iff_ne_top]
      constructor
      · rintro ⟨⟨-, hc⟩, hl⟩
        exact ⟨⟨hab, (hrect.mp ⟨hc, hl⟩).1⟩, (hrect.mp ⟨hc, hl⟩).2⟩
      · rintro ⟨⟨-, hc⟩, hl⟩
        exact ⟨⟨hab, (hrect.mpr ⟨hc, hl⟩).1⟩, (hrect.mpr ⟨hc, hl⟩).2⟩
    · rw [D.len_weighted w hw hpos hc.2, t21r5r4_weightedLen_eq_len D hab h1A]
  unfold s21BShellExcess
  apply le_antisymm
  · refine iSup_le fun Am => iSup_le fun am => iSup_le fun bm => iSup_le fun hAm =>
      iSup_le fun hDm => iSup_le fun hlm => iSup_le fun Ap => iSup_le fun ap =>
      iSup_le fun bp => iSup_le fun hAp => iSup_le fun hDp => iSup_le fun hlp => ?_
    obtain ⟨hm1, hm2⟩ := key Am am bm hAm
    obtain ⟨hp1, hp2⟩ := key Ap ap bp hAp
    have hDm' := hm1.mp ⟨hDm, hlm⟩
    have hDp' := hp1.mp ⟨hDp, hlp⟩
    rw [hm2 hDm'.1, hp2 hDp'.1]
    exact le_iSup_of_le Am <| le_iSup_of_le am <| le_iSup_of_le bm <| le_iSup_of_le hAm <|
      le_iSup_of_le hDm'.1 <| le_iSup_of_le hDm'.2 <| le_iSup_of_le Ap <| le_iSup_of_le ap <|
      le_iSup_of_le bp <| le_iSup_of_le hAp <| le_iSup_of_le hDp'.1 <|
      le_iSup_of_le hDp'.2 le_rfl
  · refine iSup_le fun Am => iSup_le fun am => iSup_le fun bm => iSup_le fun hAm =>
      iSup_le fun hDm => iSup_le fun hlm => iSup_le fun Ap => iSup_le fun ap =>
      iSup_le fun bp => iSup_le fun hAp => iSup_le fun hDp => iSup_le fun hlp => ?_
    obtain ⟨hm1, hm2⟩ := key Am am bm hAm
    obtain ⟨hp1, hp2⟩ := key Ap ap bp hAp
    have hDm' := hm1.mpr ⟨hDm, hlm⟩
    have hDp' := hp1.mpr ⟨hDp, hlp⟩
    rw [← hm2 hDm, ← hp2 hDp]
    exact le_iSup_of_le Am <| le_iSup_of_le am <| le_iSup_of_le bm <| le_iSup_of_le hAm <|
      le_iSup_of_le hDm'.1 <| le_iSup_of_le hDm'.2 <| le_iSup_of_le Ap <| le_iSup_of_le ap <|
      le_iSup_of_le bp <| le_iSup_of_le hAp <| le_iSup_of_le hDp'.1 <|
      le_iSup_of_le hDp'.2 le_rfl

/-- **The contract passes to the weighted metric** when the weight is `1` on the label's hollow
band `{R 0 ≤ ‖·−z‖_∞ < Rinf}` (every closed shell lies there: `R` monotone, `R k < Rinf`). -/
theorem t21r5r4_shellContract_weighted {D E : ExtMetric (Space d)} {w : Space d → ℝ}
    (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x) {z : Space d} {R : ℕ → ℝ}
    {Rinf ε s qR Hr : ℝ} (hR : Monotone R) (hRinf : ∀ k, R k < Rinf)
    (h1 : ∀ x, R 0 ≤ linfDist z x → linfDist z x < Rinf → w x = 1)
    (h : S21BShellContract D E z R ε s qR Hr) :
    S21BShellContract (D.weighted w hw hpos) E z R ε s qR Hr := by
  unfold S21BShellContract at h ⊢
  have heq : (fun k => ENNReal.ofReal (qR ^ k) *
      (s21BShellExcess (D.weighted w hw hpos) E z R ε s k + 1)) =
      fun k => ENNReal.ofReal (qR ^ k) * (s21BShellExcess D E z R ε s k + 1) := by
    funext k
    rw [t21r5r4_shellExcess_weighted D E w hw hpos z R ε s k fun x hx1 hx2 =>
      h1 x ((hR (Nat.zero_le k)).trans hx1) (hx2.trans_lt (hRinf (k + 1)))]
  rw [heq]
  exact h

/-! ### Restoration from the contract, one label -/

/-- **Lemma 13.37 at one outcome from the shell contract** (one label of
`s21B_outputPred_of_shell`'s proof): the contract gives Lemma 13.36's connectors
(`s21B_connectors_of_shellContract`), the restoration (`s21B_restorationAvail_of_connectors`) and
the common quantile `Hr` (`s21B_restorationAvail_mono`). -/
theorem t21r5r4_restorationAvail_of_contract {Dz Ec : ExtMetric (Space d)} (O : OriginalPath Dz)
    {z : Space d} {Rsh : ℕ → ℝ} {Rinf c εA qR Hr s : ℝ} {work support : Set (Space d)}
    (hElsc : LowerSemicontinuous (fun p : Space d × Space d => Ec p)) (hs : 0 < s)
    (hεA : 0 < εA) (hc : 0 < c) (hqR : qR = εA / (c + εA)) (hHr : 0 ≤ Hr)
    (hRsh : StrictMono Rsh) (hRinf : ∀ k, Rsh k < Rinf)
    (hwork : ∀ x, Rsh 0 ≤ linfDist z x → linfDist z x < Rinf → x ∈ work)
    (hsupp : ∀ x ∈ support, linfDist z x < Rsh 0)
    (h0 : Rinf < linfDist z (O.curve 0)) (hT : Rinf < linfDist z (O.curve O.duration))
    (hcon : S21BShellContract Dz Ec z Rsh εA s qR Hr) :
    S21BRestorationAvail O Ec c qR Hr s work support := by
  have hqRpos : 0 < qR := by rw [hqR]; positivity
  have hq1 : qR ≤ 1 := by rw [hqR]; exact (div_le_one (by linarith)).mpr (by linarith)
  have hconn := s21B_connectors_of_shellContract hs hqRpos hcon
  have hsum : ∑' k, ENNReal.ofReal ((εA / (c + εA)) ^ k) *
      (s21BShellExcess Dz Ec z Rsh εA s k + 1) < ⊤ := by
    rw [← hqR]; exact hcon.trans_lt ENNReal.ofReal_lt_top
  have hav := s21B_restorationAvail_of_connectors hElsc O z Rsh hRsh hRinf hc hεA
    (ENNReal.ofReal_pos.mpr hs) ENNReal.ofReal_lt_top hconn hsum hwork hsupp h0 hT
  rw [← hqR, ENNReal.toReal_ofReal hs.le] at hav
  exact s21B_restorationAvail_mono hav hq1 ENNReal.toReal_nonneg
    (ENNReal.toReal_le_of_le_ofReal hHr hcon) hs.le le_rfl

/-- A label with empty support needs no restoration (the clause asks a visit to the support). -/
theorem t21r5r4_restorationAvail_of_empty {X : Type*} [TopologicalSpace X] {D E : ExtMetric X}
    (O : OriginalPath D) {c q H s : ℝ} {work support : Set X} (he : support = ∅) :
    S21BRestorationAvail O E c q H s work support := by
  intro hy _ _ _ hvis
  obtain ⟨t, -, ht⟩ := hvis
  rw [he] at ht
  exact absurd ht (Set.notMem_empty _)

/-- **`s21B_outputPred_of_shell` with the side conditions asked only of labels with a nonempty
support** (copy; for a label with empty support the restoration clause is vacuous). -/
theorem t21r5r4_outputPred_of_shell {ι : Type*} {Dz Ec Df : ExtMetric (Space d)}
    {K K₁ K₂ : Set (Space d)} {ξ C c₁ b g q S δ κ c εA qR Hr ρ₁ ρ₂ aD : ℝ}
    {f : ι → Space d → ℝ} {R : ι → Set (Space d)} {s : ι → ℝ} {zc : ι → Space d}
    {Rsh : ι → ℕ → ℝ} {rad Rinf : ι → ℝ} {Z : Finset ι}
    (hElsc : LowerSemicontinuous (fun p : Space d × Space d => Ec p))
    (hs : ∀ j ∈ Z, 0 < s j) (hεA : 0 < εA) (hc : 0 < c) (hqR : qR = εA / (c + εA))
    (hHr : 0 ≤ Hr) (hRsh : ∀ j ∈ Z, StrictMono (Rsh j)) (hRinf : ∀ j ∈ Z, ∀ k, Rsh j k < Rinf j)
    (hwork : ∀ j ∈ Z, (s21BSupp f j).Nonempty →
      ∀ x, Rsh j 0 ≤ linfDist (zc j) x → linfDist (zc j) x < Rinf j → x ∈ R j)
    (hsupp : ∀ j ∈ Z, ∀ x ∈ s21BSupp f j, linfDist (zc j) x < Rsh j 0)
    (hend : ∀ j ∈ Z, (s21BSupp f j).Nonempty → ∀ x ∈ K₁ ∪ K₂, Rinf j < linfDist (zc j) x)
    (h : S21BOutputPred' Dz Ec Df K K₁ K₂ ξ C c₁ b g q S δ κ c εA qR Hr f R s zc Rsh rad ρ₁ ρ₂ aD
      Z) :
    S21BOutputPred Dz Ec Df K K₁ K₂ ξ C c₁ b g q S δ κ c qR Hr f R s Z := by
  obtain ⟨h1338, hgain, hshell, -, hpath⟩ := h
  refine ⟨h1338, hgain, fun O hdur hOK hO0 hOT => ?_⟩
  obtain ⟨hvis, hact⟩ := hpath O hdur hOK hO0 hOT
  refine ⟨hvis, hact, fun j hj => ?_⟩
  rcases (s21BSupp f j).eq_empty_or_nonempty with he | hne
  · exact t21r5r4_restorationAvail_of_empty O he
  · exact t21r5r4_restorationAvail_of_contract O hElsc (hs j hj) hεA hc hqR hHr (hRsh j hj)
      (hRinf j hj) (hwork j hj hne) (hsupp j hj) (hend j hj hne _ (Or.inl hO0))
      (hend j hj hne _ (Or.inr hOT)) (hshell j hj)

/-! ### The missing bridge `T21R5cSubsetRest' → T21R5cSubsetRest` -/

/-- **The bridge `T21R5cSubsetRest' → T21R5cSubsetRest`** (R3c at the insertion clause): for every
`Z ⊆ I`, every minimizer `O` of `D_{g−f_Z} = D_g·e^{−ξ f_Z}` between the endpoint sets and every
label `j ∈ Z`, the restoration `S21BRestorationAvail` follows from the label's contract at `D_g`:
on `j`'s hollow band the discount `f_Z` vanishes (`hzero`), so the discount weight is `1` there and
the shell excesses of `D_{g−f_Z}` and `D_g` coincide (`t21r5r4_shellContract_weighted`), and Lemma
13.37 restores (`t21r5r4_restorationAvail_of_contract`). Labels with empty support need nothing.
Side conditions (deterministic): lower semicontinuity of `E_g`, positive units, `εA, cR > 0`,
`qR = εA/(cR + εA)`, `Hr ≥ 0`, shells strictly increasing below `Rinf j`, and for labels with a
nonempty support: the hollow band inside the region, the endpoint sets outside the limiting cube,
the support inside the first shell. -/
theorem t21r5r4_subsetRest_of_subsetRest' (X : T21R5cFieldData d)
    {q cR εA qR Hr ε₀ c₁ b₀ : ℝ} {Rsh : Space d → ℕ → ℝ} {Rinf : Space d → ℝ} {g : DistRd d}
    {I : Finset (Space d)}
    (hElsc : LowerSemicontinuous (fun p : Space d × Space d => X.Em g p))
    (hs : ∀ j ∈ I, 0 < X.sf j g) (hεA : 0 < εA) (hcR : 0 < cR) (hqR : qR = εA / (cR + εA))
    (hHr : 0 ≤ Hr) (hRsh : ∀ j ∈ I, StrictMono (Rsh j)) (hRinf : ∀ j ∈ I, ∀ k, Rsh j k < Rinf j)
    (hwork : ∀ j ∈ I, (s21BSupp X.f j).Nonempty →
      ∀ x, Rsh j 0 ≤ linfDist j x → linfDist j x < Rinf j → x ∈ X.R j)
    (hsupp : ∀ j ∈ I, ∀ x ∈ s21BSupp X.f j, linfDist j x < Rsh j 0)
    (hend : ∀ j ∈ I, (s21BSupp X.f j).Nonempty →
      ∀ x ∈ X.K₁f g ∪ X.K₂f g, Rinf j < linfDist j x)
    (hzero : ∀ Z ⊆ I, ∀ j ∈ Z, (s21BSupp X.f j).Nonempty → ∀ x, Rsh j 0 ≤ linfDist j x →
      linfDist j x < Rinf j → ∀ i ∈ Z, X.f i x = 0)
    (h : T21R5cSubsetRest' X q cR εA qR Hr ε₀ c₁ b₀ Rsh g I) :
    T21R5cSubsetRest X q cR qR Hr ε₀ c₁ b₀ g I := by
  obtain ⟨hval, hrest⟩ := h
  refine ⟨hval, fun hw => ?_⟩
  obtain ⟨hK₁, hK₂, hfin, hgainI, hposZ, hshell, hfresh⟩ := hrest hw
  refine ⟨hK₁, hK₂, hfin, hgainI, hposZ, fun Z hZ O hOK hO0 hOT j hj => ?_, hfresh⟩
  rcases (s21BSupp X.f j).eq_empty_or_nonempty with he | hne
  · exact t21r5r4_restorationAvail_of_empty O he
  have hjI := hZ hj
  have hw1 : ∀ x, Rsh j 0 ≤ linfDist j x → linfDist j x < Rinf j →
      s21DiscountWeight X.ξ X.f Z x = 1 := by
    intro x h1 h2
    unfold s21DiscountWeight
    rw [Finset.sum_eq_zero (fun i hi => hzero Z hZ j hj hne x h1 h2 i hi), mul_zero, neg_zero,
      Real.exp_zero]
  have hcon := t21r5r4_shellContract_weighted (hw Z) (fun _ => Real.exp_pos _)
    (hRsh j hjI).monotone (hRinf j hjI) hw1 (hshell j hjI)
  exact t21r5r4_restorationAvail_of_contract O hElsc (hs j hjI) hεA hcR hqR hHr (hRsh j hjI)
    (hRinf j hjI) (hwork j hjI hne) (hsupp j hjI) (hend j hjI hne _ (Or.inl hO0))
    (hend j hjI hne _ (Or.inr hOT)) hcon

/-! ### The own-region charge from a lower crossing (QAUDIT-9 §G2.4) -/

/-- **The own-region charge in a weighted metric from a lower crossing of `E`**: if `E ≥ A` across
the annulus, `E ≤ C D` and the weight is at least `m > 0`, then every path inside any region `R`
across the annulus costs at least `charge` in `D_w` whenever `charge · C ≤ m · A` (confined
distance `≥` unconfined `≥ m D ≥ m E / C`). -/
theorem t21r5r4_ownCharge_of_lower {D E : ExtMetric (Space d)} {w : Space d → ℝ}
    (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x) {m C A charge : ℝ} (hm : 0 < m)
    (hC : 0 < C) (hwm : ∀ x, m ≤ w x) (hCE : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    {zc : Space d} {rad ρ₁ ρ₂ : ℝ} (R : Set (Space d))
    (hA : ∀ x y : Space d, cubicalRadius (x - zc) ≤ ρ₁ * rad → ρ₂ * rad ≤ cubicalRadius (y - zc) →
      ENNReal.ofReal A ≤ E (x, y))
    (hcharge : charge * C ≤ m * A) :
    S21BOwnCharge (D.weighted w hw hpos) zc rad ρ₁ ρ₂ charge R := by
  intro x y hx hy
  by_cases hch : charge ≤ 0
  · rw [ENNReal.ofReal_of_nonpos hch]; exact bot_le
  push Not at hch
  -- the confined unit-weight distance dominates the distance
  have h1 : (D.weighted w hw hpos) (x, y) ≤
      (D.weighted w hw hpos).weightedDistOn (fun _ => 1) R (x, y) := by
    have e1 := (D.weighted w hw hpos).le_internal univ (⟨x, mem_univ x⟩, ⟨y, mem_univ y⟩)
    have e2 := (D.weighted w hw hpos).weightedDistOn_const univ one_pos ⟨x, mem_univ x⟩
      ⟨y, mem_univ y⟩
    have e3 := (D.weighted w hw hpos).weightedDistOn_anti (fun _ => (1 : ℝ)) (subset_univ R) (x, y)
    rw [ENNReal.ofReal_one, one_mul] at e2
    rw [← e2] at e1
    exact e1.trans e3
  -- the weighted distance dominates `m D`
  have h2 : ENNReal.ofReal m * D (x, y) ≤ (D.weighted w hw hpos) (x, y) := by
    have e1 := D.le_internal univ (⟨x, mem_univ x⟩, ⟨y, mem_univ y⟩)
    have e2 := D.weightedDistOn_const univ hm ⟨x, mem_univ x⟩ ⟨y, mem_univ y⟩
    have e3 := D.weightedDistOn_mono_weight univ (fun z _ => hwm z) (x, y)
    calc ENNReal.ofReal m * D (x, y)
        ≤ ENNReal.ofReal m * D.internal univ (⟨x, mem_univ x⟩, ⟨y, mem_univ y⟩) :=
          mul_le_mul' le_rfl e1
      _ = D.weightedDistOn (fun _ => m) univ (x, y) := e2.symm
      _ ≤ D.weightedDistOn w univ (x, y) := e3
      _ = (D.weighted w hw hpos) (x, y) := rfl
  -- `E ≥ A` and `E ≤ C D`
  have h3 : ENNReal.ofReal A ≤ ENNReal.ofReal C * D (x, y) := (hA x y hx hy).trans (hCE x y)
  have hA0 : 0 ≤ A := by
    by_contra hneg; push Not at hneg
    have : m * A < 0 := mul_neg_of_pos_of_neg hm hneg
    nlinarith
  have hC0 : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
  have h4 : ENNReal.ofReal C * ENNReal.ofReal charge ≤
      ENNReal.ofReal C * (ENNReal.ofReal m * D (x, y)) := by
    calc ENNReal.ofReal C * ENNReal.ofReal charge = ENNReal.ofReal (charge * C) := by
          rw [← ENNReal.ofReal_mul hC.le, mul_comm]
      _ ≤ ENNReal.ofReal (m * A) := ENNReal.ofReal_le_ofReal hcharge
      _ = ENNReal.ofReal m * ENNReal.ofReal A := ENNReal.ofReal_mul hm.le
      _ ≤ ENNReal.ofReal m * (ENNReal.ofReal C * D (x, y)) := mul_le_mul' le_rfl h3
      _ = ENNReal.ofReal C * (ENNReal.ofReal m * D (x, y)) := by ring
  have h5 := (ENNReal.mul_le_mul_iff_right hC0 ENNReal.ofReal_ne_top).mp h4
  exact h5.trans (h2.trans h1)

/-! ### The bin class -/

/-- **The bin class bounds the unit from below**: `⌈log₂ (s/S)⁻¹⌉₊ = n` with `s, S > 0` gives
`2^{-n} S ≤ s`. -/
theorem t21r5r4_unit_ge_of_bin {s S : ℝ} {n : ℕ} (hs : 0 < s) (hS : 0 < S)
    (hn : ⌈Real.logb 2 (s / S)⁻¹⌉₊ = n) : (2 : ℝ)⁻¹ ^ n * S ≤ s := by
  have hx : 0 < s / S := div_pos hs hS
  have h1 : Real.logb 2 (s / S)⁻¹ ≤ n := hn ▸ Nat.le_ceil _
  rw [Real.logb_inv] at h1
  have h2 : (-(n : ℝ)) ≤ Real.logb 2 (s / S) := by linarith
  rw [Real.le_logb_iff_rpow_le (by norm_num) hx] at h2
  have h3 : (2 : ℝ) ^ (-(n : ℝ)) = (2 : ℝ)⁻¹ ^ n := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
  rw [h3, le_div_iff₀ hS] at h2
  exact h2

end PositiveQMetric

#print axioms PositiveQMetric.t21r5r4_weightedLen_eq_len
#print axioms PositiveQMetric.t21r5r4_shellExcess_weighted
#print axioms PositiveQMetric.t21r5r4_shellContract_weighted
#print axioms PositiveQMetric.t21r5r4_restorationAvail_of_contract
#print axioms PositiveQMetric.t21r5r4_restorationAvail_of_empty
#print axioms PositiveQMetric.t21r5r4_outputPred_of_shell
#print axioms PositiveQMetric.t21r5r4_subsetRest_of_subsetRest'
#print axioms PositiveQMetric.t21r5r4_ownCharge_of_lower
#print axioms PositiveQMetric.t21r5r4_unit_ge_of_bin
