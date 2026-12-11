import PositiveQMetric.S21.T21R5R4StepsCount
import PositiveQMetric.S18.AssemblyActivity
import PositiveQMetric.S18.AssemblyMenus

/-!
# T5-R4Chain: field 3's field-level chain on the R4 bundle — field inputs to the step clauses

The R4 copy of T21-R5c's chain `t21r5c_fieldInputsN_of_fieldInputs` / `t21r5c_steps_of_fieldInputsN`
(`S21/T21R5c.lean`) with the retyped event `T21R5cFieldData.event'`, the charged visited count of
`T21R5cShiftRest'` (through `s21B_shifted_count_of_preds'`, `S21/T21R5R4StepsCount.lean`) and the
thin-shell insertion clause `T21R5cSubsetRest'` (through the bridge
`t21r5r4_subsetRest_of_subsetRest'`, `S21/T21R5R4StepsShell.lean`).

**Named hypothesis.** `T21R5cFieldInputsR4` has the charge constant `aD > 0` existential and tied to
nothing, while the output event `event'` asks, at the base field, every output label's own-region
`D_{g−f_Z}`-crossing to be at least `aD·q·S` (`S21BOutputPred'`, 4th conjunct). Nothing in the bundle
bounds that crossing from below in terms of `aD` (the certificate's clause (a) gives
`E ≥ aG·s_j` across the inner annulus, which gives the charge only when `aD·C ≤ e^{−ξ f}·aG`,
QAUDIT-9 §G2.4's choice `aD := e^{−ξ c_max} aG/C`), and `T21R5cShiftRest'` is not monotone in `aD`
the way a fix would need. The named hypothesis `T21R5cFieldInputsR4T` is `T21R5cFieldInputsR4`
plus that tie (one conjunct, `∀ y, aD·C ≤ exp(−ξ·P.prof y)·aG`); `t21r5r4_fieldInputsR4_of_T`
drops it.

Main results:
* `t21r5r4_supp_nonempty`: a label with `T21R5cSubsetRest'` at `{j}` has a nonempty support (the
  gain clause is false for a zero profile);
* `t21r5r4_zero_on_band`, `t21r5r4_sum_eq_single`: on a monochromatic set with disjoint regions
  every profile vanishes on a label's hollow band, and at every point at most one profile is
  nonzero;
* `t21r5r4_insertion_of_subsets` (copy of `t21r5c_insertion_of_subsets`): outputs in `event'`;
* `T21R5R4FieldInputsN`, `t21r5r4_steps_of_fieldInputsN` (copies of `T21R5cFieldInputsN`,
  `t21r5c_steps_of_fieldInputsN`);
* `T21R5cFieldInputsR4T` (named hypothesis), `t21r5r4_fieldInputsR4_of_T`, `t21r5r4_tie_of_bound`;
* `t21r5r4_fieldInputsN_of_fieldInputs` (copy of `t21r5c_fieldInputsN_of_fieldInputs`): the zone
  geometry, the shells `64^{b.2}·Rsh k` below `Rinf = 15/4·64^{b.2}`, the endpoint sets outside the
  zone's working balls, and the base-field crossings from the certificate (a) and the bin class;
* **`t21r5r4_steps_of_fieldInputs`** (target): `T21R5R4Steps` (the step clauses of `T21R5R4Tail`);
* `t21r5r4_tail_of_fieldInputs`: the whole `T21R5R4Tail` from working objects and the named
  hypothesis (packaging for field 3's consumer).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open HigherDimLQGMetric.DGZ (linfDist)

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S15 S19 LQGMetric.MetricGeometry

/-! ### Deterministic lemmas -/

/-- On a set of labels with pairwise disjoint regions (containing the supports), every profile
vanishes at a point `x` of the region of `j` outside `j`'s support radius `r`. -/
theorem t21r5r4_zero_on_band {d : ℕ} {f : Space d → Space d → ℝ} {R : Space d → Set (Space d)}
    (hf : ∀ i x, 0 ≤ f i x) (hsuppR : ∀ i, s21BSupp f i ⊆ R i) {Z : Finset (Space d)}
    (hdisj : (↑Z : Set (Space d)).PairwiseDisjoint R) {j : Space d} (hj : j ∈ Z) {x : Space d}
    {r : ℝ} (hxR : x ∈ R j) (hsupp : ∀ y ∈ s21BSupp f j, linfDist j y < r)
    (hx : r ≤ linfDist j x) : ∀ i ∈ Z, f i x = 0 := by
  intro i hi
  refine le_antisymm (not_lt.mp fun hpos => ?_) (hf i x)
  by_cases hij : i = j
  · subst hij
    exact lt_irrefl _ ((hsupp x hpos).trans_le hx)
  · exact Set.disjoint_left.mp (hdisj (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj) hij)
      (hsuppR i hpos) hxR

/-- On a nonempty set of labels with pairwise disjoint regions (containing the supports), the
sum of the profiles at any point is one of the profiles. -/
theorem t21r5r4_sum_eq_single {d : ℕ} {f : Space d → Space d → ℝ} {R : Space d → Set (Space d)}
    (hf : ∀ i x, 0 ≤ f i x) (hsuppR : ∀ i, s21BSupp f i ⊆ R i) {Z : Finset (Space d)}
    (hdisj : (↑Z : Set (Space d)).PairwiseDisjoint R) (hne : Z.Nonempty) (x : Space d) :
    ∃ i ∈ Z, ∑ l ∈ Z, f l x = f i x := by
  by_cases hpos : ∃ i ∈ Z, 0 < f i x
  · obtain ⟨i, hi, hix⟩ := hpos
    refine ⟨i, hi, Finset.sum_eq_single_of_mem i hi fun l hl hli => ?_⟩
    refine le_antisymm (not_lt.mp fun hlx => ?_) (hf l x)
    exact Set.disjoint_left.mp (hdisj (Finset.mem_coe.mpr hl) (Finset.mem_coe.mpr hi) hli)
      (hsuppR l hlx) (hsuppR i hix)
  · push Not at hpos
    obtain ⟨i, hi⟩ := hne
    have h0 : ∀ l ∈ Z, f l x = 0 := fun l hl => le_antisymm (hpos l hl) (hf l x)
    exact ⟨i, hi, by rw [Finset.sum_eq_zero h0, h0 i hi]⟩

/-- **A label with the insertion gain at `{j}` has a nonempty support**: for a zero profile the
discounted distance of `{j}` is the plain one (weight `1`, `weightedDistOn_one_eq_internalEDist`),
so the gain clause `D_{g−f_j} ≤ D_g − gain·q·S` fails for `gain, q, S > 0`. -/
theorem t21r5r4_supp_nonempty {d : ℕ} {D : ExtMetric (Space d)} {ξ : ℝ}
    {f : Space d → Space d → ℝ} {K K₁ K₂ : Set (Space d)} {gain q S : ℝ}
    (hf : ∀ i x, 0 ≤ f i x) (hgain : 0 < gain) (hq : 0 < q) (hS : 0 < S) (j : Space d)
    (h : (s21DiscountedDist D ξ f K K₁ K₂ {j}).toReal ≤
      (s21SetDist D K K₁ K₂).toReal - gain * ({j} : Finset (Space d)).card * q * S) :
    (s21BSupp f j).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have h0 : ∀ x, f j x = 0 := fun x => le_antisymm (not_lt.mp fun hx => by
    have hx' : x ∈ s21BSupp f j := hx
    rw [hne] at hx'
    exact (Set.notMem_empty x) hx') (hf j x)
  have hw : s21DiscountWeight ξ f {j} = fun _ => (1 : ℝ) := funext fun x => by
    simp [s21DiscountWeight, h0 x]
  have heq : s21DiscountedDist D ξ f K K₁ K₂ {j} = s21SetDist D K K₁ K₂ := by
    unfold s21DiscountedDist s21SetDist
    rw [hw]
    simp only [weightedDistOn_one_eq_internalEDist]
  rw [heq, Finset.card_singleton, Nat.cast_one] at h
  have : 0 < gain * 1 * q * S := by positivity
  linarith

/-! ### The insertion clause in the retyped event -/

open Classical in
/-- **SV-21.13 with colours in the retyped event** (copy of `t21r5c_insertion_of_subsets`,
`S21/T21R5c.lean:1703`): as the original, and the output `Z` also carries the labels' thin-shell
contracts and own-region charges at `D_{g−f_Z}` (hypotheses `hshell`, `hcharge` for every
monochromatic subset of `V`), so `g` lies in the retyped coloured event `event'`. -/
theorem t21r5r4_insertion_of_subsets {d : ℕ} (X : T21R5cFieldData d)
    {C q cR εA qR Hr ε₀ c₁ b₀ ρ₁ ρ₂ aD : ℝ} {Rsh : Space d → ℕ → ℝ} {radC : Space d → ℝ}
    (hC : 0 < C) (hc : 0 < cR) (hcC : cR < C) (hqR : qR < 1) (hHr : 0 ≤ Hr) (hg : 0 < X.gain)
    (hA : C * X.gain ≤ 1 + (1 - qR) * Hr) (hq : 0 < q) (L : ℕ) (hL : 1 ≤ L) (g : DistRd d)
    (V : Finset (Space d)) (hcol : ∀ i ∈ V, X.col i < L)
    (hin : ∀ I ⊆ V, I.Nonempty → (∃ c, ∀ x ∈ I, X.col x = c) →
      T21R5cSubsetInputs X C q cR qR Hr ε₀ c₁ b₀ g I)
    (h1338 : ENNReal.ofReal (C * (s21SetDist (X.Dm g) X.K (X.K₁f g) (X.K₂f g)).toReal -
      X.δ * X.Sf g) ≤ s21SetDist (X.Em g) X.K (X.K₁f g) (X.K₂f g))
    (hshell : ∀ Z ⊆ V, (∃ c, ∀ x ∈ Z, X.col x = c) → ∀ j ∈ Z,
      S21BShellContract (X.Dz Z g) (X.Em g) j (Rsh j) εA (X.sf j g) qR Hr)
    (hcharge : ∀ Z ⊆ V, (∃ c, ∀ x ∈ Z, X.col x = c) → ∀ j ∈ Z,
      S21BOwnCharge (X.Dz Z g) j (radC j) ρ₁ ρ₂ (aD * q * X.Sf g) (X.R j))
    (k : ℕ) (hk : 1 ≤ k) :
    ∀ I ∈ V.powersetCard k, ∃ Z ⊆ I,
      C * X.gain / (4 * (1 + (1 - qR) * Hr)) / L * k ≤ Z.card ∧
      g ∈ X.event' C c₁ b₀ q (C * X.gain / (4 * (1 + (1 - qR) * Hr))) cR εA qR Hr Rsh radC ρ₁ ρ₂
        aD Z := by
  intro I hI
  obtain ⟨hIV, hIk⟩ := Finset.mem_powersetCard.mp hI
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  -- pigeonhole: a colour class of `I` with at least `k / L` elements
  have hmaps : ∀ x ∈ I, X.col x ∈ Finset.range L := fun x hx =>
    Finset.mem_range.mpr (hcol x (hIV hx))
  have hne : (Finset.range L).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hb : (Finset.range L).card • ((k : ℝ) / L) ≤ (I.card : ℝ) := by
    rw [Finset.card_range, nsmul_eq_mul, hIk, mul_div_cancel₀ _ hLpos.ne']
  obtain ⟨c, -, hcard⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps hne hb
  set Ic := I.filter fun x => X.col x = c with hIc
  have hIcI : Ic ⊆ I := Finset.filter_subset _ _
  have hkpos : (0 : ℝ) < k / L := div_pos (by exact_mod_cast hk) hLpos
  have hIcpos : (0 : ℝ) < Ic.card := lt_of_lt_of_le hkpos hcard
  have hIc1 : 1 ≤ Ic.card := by exact_mod_cast hIcpos
  have hIcne : Ic.Nonempty := Finset.card_pos.mp (by omega)
  have hmono : ∀ x ∈ Ic, X.col x = c := fun x hx => (Finset.mem_filter.mp hx).2
  obtain ⟨hw, hval, hξ, hf, hCE, ⟨DJ, hDJ⟩, hDz, hK, hK₁, hK₂, hK₁K, hK₂K, hfin, hε₀0, hε₀,
    hS, herror, hgainI, hposZ, hs, hs2, hRdisj, hRK, hSV19, hSV2111⟩ :=
    hin Ic (hIcI.trans hIV) hIcne ⟨c, hmono⟩
  have hgainI' : (s21DiscountedDist (X.Dm g) X.ξ X.f X.K (X.K₁f g) (X.K₂f g) Ic).toReal ≤
      (s21SetDist (X.Dm g) X.K (X.K₁f g) (X.K₂f g)).toReal -
        X.gain * (Ic.card : ℕ) * q * X.Sf g := hgainI
  obtain ⟨Z, hZI, hZcard, hpred⟩ := s21B_outputPred_of_subset (X.Dm g) (X.Em g) hval hC hCE hξ
    X.f hf hw DJ hDJ hK hK₁ hK₂ hK₁K hK₂K hfin Ic le_rfl hIc1 (c₁ := c₁)
    (b := b₀ * q * X.Sf g) hc hcC hqR hHr hε₀0 hg hA hε₀ hq hS herror hgainI' hposZ X.R
    (fun i => X.sf i g) hs hs2 hRdisj hRK hSV19 hSV2111 h1338
  have hκ0 : 0 ≤ C * X.gain / (4 * (1 + (1 - qR) * Hr)) := by
    have : 0 < 1 + (1 - qR) * Hr := by nlinarith
    positivity
  refine ⟨Z, hZI.trans hIcI, ?_, ⟨c, fun x hx => hmono x (hZI hx)⟩, ?_⟩
  · calc C * X.gain / (4 * (1 + (1 - qR) * Hr)) / L * k
        = C * X.gain / (4 * (1 + (1 - qR) * Hr)) * (k / L) := by ring
      _ ≤ C * X.gain / (4 * (1 + (1 - qR) * Hr)) * Ic.card :=
          mul_le_mul_of_nonneg_left hcard hκ0
      _ ≤ Z.card := hZcard
  · have hZV : Z ⊆ V := hZI.trans (hIcI.trans hIV)
    have hZmono : ∃ c', ∀ x ∈ Z, X.col x = c' := ⟨c, fun x hx => hmono x (hZI hx)⟩
    have hsh := hshell Z hZV hZmono
    have hch := hcharge Z hZV hZmono
    change S21BOutputPred' (X.Dz Z g) (X.Em g) (X.Dm g) X.K (X.K₁f g) (X.K₂f g) X.ξ C c₁
      (b₀ * q * X.Sf g) X.gain q (X.Sf g) X.δ (C * X.gain / (4 * (1 + (1 - qR) * Hr))) cR εA qR
      Hr X.f X.R (fun i => X.sf i g) id Rsh radC ρ₁ ρ₂ aD Z
    rw [hDz Z hZI] at hsh hch ⊢
    obtain ⟨p1, p2, p3⟩ := hpred
    exact ⟨p1, p2, hsh, hch, fun O hdur hOK hO0 hOT =>
      ⟨(p3 O hdur hOK hO0 hOT).1, (p3 O hdur hOK hO0 hOT).2.1⟩⟩

/-! ### The field inputs with the competitor's Weyl identity outside `N` -/

open Classical in
/-- **`T21R5cFieldInputsN` on the R4 bundle** (copy, `S21/T21R5c.lean:1869`): the output events are
`N ∪ event'` (shells `Rs b`, charge radius `radC b`, annulus `(ρ₁, ρ₂)`, charge constant `aD`, arm
charge `εA` with `qR = εA/(cR+εA)`); SV-21.14 is `T21R5cShiftRest'`; new clauses: the shell geometry
of `t21r5r4_outputPred_of_shell` / `t21r5r4_subsetRest_of_subsetRest'` (shells increasing below
`Rinf`, hollow band in the region, support inside the first shell, endpoint sets outside the limiting
cube; the last three only for labels with a nonempty support), the discount bound
`aD·C ≤ e^{−ξ f_i}·aG` of one profile, and, at the insertion clause (premise `T21R5SaBinDataM`), the
lower-count inputs `T21R5cSubsetRest'` and the base field's lower crossings `E ≥ aG·A` across the
charge annulus at units `A ≥ qS`. -/
def T21R5R4FieldInputsN (p : Parameters) (Ecan Dcomp : Rule p) (C AH κ lam bexp ℓ₀ ρm r₁ r₂ : ℝ)
    (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)) (V₁ V₂ U₁ U₂ : Set (Space p.d))
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (Jf : ℝ → Set ℤ) (εS : ℝ) : Prop :=
  ∃ (X : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → T21R5cFieldData p.d)
    (L : ℕ) (c₁ b₀ cR qR Hr AV gain ε₀ εA aG aD ρ₁ ρ₂ : ℝ)
    (Rs : ℕ × ℤ → Space p.d → ℕ → ℝ) (radC Rinf : ℕ × ℤ → Space p.d → ℝ),
    0 < C ∧ 0 ≤ c₁ ∧ c₁ < C ∧ 0 < cR ∧ cR < C ∧ qR < 1 ∧ 0 ≤ Hr ∧ 0 < b₀ ∧ 1 ≤ L ∧
    0 < gain ∧ C * gain ≤ 1 + (1 - qR) * Hr ∧ 0 ≤ AV ∧ 0 ≤ ε₀ ∧ ε₀ < C * gain / 16 ∧
    0 < εA ∧ qR = εA / (cR + εA) ∧ 0 < aG ∧ 0 < aD ∧
    (∀ ε e b Z, NullMeasurableSet ((X ε e b).eventN' C c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1)
      (C * gain / (4 * (1 + (1 - qR) * Hr))) cR εA qR Hr (Rs b) (radC b) ρ₁ ρ₂ aD Z)
      ((normLGFLaw p.d).map id)) ∧
    (∀ k : ℕ, ∃ M, 0 ≤ M ∧ ∀ ε e b Z, Z.card ≤ k → IsCMBounded ((X ε e b).Fz Z) M) ∧
    ∀ ε ∈ Ioo 0 εS, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
      ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε,
      -- the data at every field are the rules' endpoint problem
      (∀ G, (X ε e b).Dm G = (Dcomp G).toExtMetric) ∧
      (∀ G, (X ε e b).Em G = (Ecan G).toExtMetric) ∧
      (X ε e b).K = cappedConstraint (0 : Space p.d) 1 ∧
      (∀ G, (X ε e b).K₁f G = s21EndpointSet (Ecan G).toExtMetric V₁ U₁
        (HigherDimLFPP.ratPt e.1) (ε ^ bexp / 16 * s21Unit p 1 0 G)) ∧
      (∀ G, (X ε e b).K₂f G = s21EndpointSet (Ecan G).toExtMetric V₂ U₂
        (HigherDimLFPP.ratPt e.2) (ε ^ bexp / 16 * s21Unit p 1 0 G)) ∧
      (∀ G, (X ε e b).Sf G = s21Unit p 1 0 G) ∧ (X ε e b).δ = ε ^ bexp ∧
      (X ε e b).gain = gain ∧
      (∀ Z G, (X ε e b).Dz Z G = (Dcomp (addFun G (-(X ε e b).Fz Z))).toExtMetric) ∧
      -- the deterministic hypotheses of the shifted count
      (∀ i x, 0 ≤ (X ε e b).f i x) ∧ (∀ i, s21BSupp (X ε e b).f i ⊆ (X ε e b).R i) ∧
      (∀ i ∈ s21BinUniverse p.d b, (X ε e b).R i ⊆ (X ε e b).K) ∧
      (∀ c, (↑((s21BinUniverse p.d b).filter fun x => (X ε e b).col x = c) :
        Set (Space p.d)).PairwiseDisjoint (X ε e b).R) ∧
      (∀ i ∈ s21BinUniverse p.d b, (X ε e b).col i < L) ∧
      (X ε e b).δ / (2 : ℝ)⁻¹ ^ b.1 ≤ 1 ∧ (X ε e b).δ / (2 : ℝ)⁻¹ ^ b.1 ≤ C * gain / 4 ∧
      -- the profiles: the rules' exponent, continuous, the shifts are their sums
      (X ε e b).ξ = p.ξ.1 ∧ (∀ i, Continuous ((X ε e b).f i)) ∧
      (∀ Z x, (X ε e b).Fz Z x = ∑ i ∈ Z, (X ε e b).f i x) ∧
      -- R4: the shell geometry (`t21r5r4_outputPred_of_shell`, `t21r5r4_subsetRest_of_subsetRest'`)
      (∀ j ∈ s21BinUniverse p.d b, StrictMono (Rs b j)) ∧
      (∀ j ∈ s21BinUniverse p.d b, ∀ k, Rs b j k < Rinf b j) ∧
      (∀ j ∈ s21BinUniverse p.d b, (s21BSupp (X ε e b).f j).Nonempty →
        ∀ x, Rs b j 0 ≤ linfDist j x → linfDist j x < Rinf b j → x ∈ (X ε e b).R j) ∧
      (∀ j ∈ s21BinUniverse p.d b, ∀ x ∈ s21BSupp (X ε e b).f j, linfDist j x < Rs b j 0) ∧
      (∀ G, ∀ j ∈ s21BinUniverse p.d b, (s21BSupp (X ε e b).f j).Nonempty →
        ∀ x ∈ (X ε e b).K₁f G ∪ (X ε e b).K₂f G, Rinf b j < linfDist j x) ∧
      -- R5: the discount of one profile is at least `aD C / aG`
      (∀ i x, aD * C ≤ Real.exp (-((X ε e b).ξ * (X ε e b).f i x)) * aG) ∧
      -- SV-21.14 (beyond what the rules supply) and the charged visited count, almost surely
      (∀ᵐ h ∂normLGFLaw p.d,
        T21R5cShiftRest' (X ε e b) C c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1)
          (C * gain / (4 * (1 + (1 - qR) * Hr))) cR εA qR Hr AV (Rs b) (radC b) ρ₁ ρ₂ aD
          (s21BinUniverse p.d b) h) ∧
      -- the exceptional set is null; the shifts have zero unit-sphere mean
      normLGFLaw p.d (X ε e b).N = 0 ∧
      (∀ Z ⊆ s21BinUniverse p.d b, ∫ u, (X ε e b).Fz Z u ∂(unitSphereProb p.d) = 0) ∧
      -- the local units are sphere units capped at `2qS`; monochromatic shifts have zero mean on
      -- the spheres
      (∃ rad : Space p.d → ℝ, (∀ j ∈ s21BinUniverse p.d b, 0 < rad j) ∧
        (∀ j G, (X ε e b).sf j G =
          min (s21Unit p (rad j) j G) (2 * (2 : ℝ)⁻¹ ^ b.1 * s21Unit p 1 0 G)) ∧
        ∀ Z ⊆ s21BinUniverse p.d b, (∃ c, ∀ x ∈ Z, (X ε e b).col x = c) →
          ∀ j ∈ Z, ∫ u, (X ε e b).Fz Z (j + rad j • u) ∂(unitSphereProb p.d) = 0) ∧
      -- outside the exceptional set the competitor satisfies its Weyl identity
      (∀ g, id g ∉ (X ε e b).N → ∀ f : C(Space p.d, ℝ), ∀ x y, Dcomp (addFun g f) (x, y) =
        (Dcomp g).toExtMetric.weightedDistOn (fun z => Real.exp (p.ξ.1 * f z)) univ (x, y)) ∧
      -- SV-21.10–.13's lower-count inputs on the full bin data (R1′), except (13.38), with the
      -- thin-shell contracts (R3c), and the base field's lower crossings (R5)
      (∀ g (V : Finset (Space p.d)), V ⊆ s21BinUniverse p.d b →
        T21R5SaBinDataM p (Dcomp g).toExtMetric (Ecan g).toExtMetric g (Work g) C
          (ε ^ bexp / 16) (ε ^ bexp) ℓ₀ AH ρm r₁ r₂ (Jf ε) V₁ V₂ U₁ U₂ e b V →
          id g ∉ (X ε e b).N →
        (∀ I ⊆ V, I.Nonempty → (∃ c, ∀ x ∈ I, (X ε e b).col x = c) →
          T21R5cSubsetRest' (X ε e b) ((2 : ℝ)⁻¹ ^ b.1) cR εA qR Hr ε₀ c₁ b₀ (Rs b) g I) ∧
        ∀ j ∈ V, ∃ A, (2 : ℝ)⁻¹ ^ b.1 * s21Unit p 1 0 g ≤ A ∧
          ∀ x y : Space p.d, cubicalRadius (x - j) ≤ ρ₁ * radC b j →
            ρ₂ * radC b j ≤ cubicalRadius (y - j) →
            ENNReal.ofReal (aG * A) ≤ (Ecan g).toExtMetric (x, y))

open Classical in
/-- **`T21R5R4Steps` from the R4 field inputs** (copy of `t21r5c_steps_of_fieldInputsN`,
`S21/T21R5c.lean:1932`): SV-21.14 by `t21r5r4_shiftAt_of_rest`; at the insertion clause each
nonempty monochromatic subset's `T21R5cSubsetRest'` gives `T21R5cSubsetRest` by the bridge
`t21r5r4_subsetRest_of_subsetRest'` (the coincidence needs every profile of the subset to vanish on
each label's hollow band, `t21r5r4_zero_on_band`), the contracts at `D_{g−f_Z}` come from those at
`D_g` by `t21r5r4_shellContract_weighted` (every label of `V` has a nonempty support,
`t21r5r4_supp_nonempty`), and the charges at `D_{g−f_Z}` from the lower crossings by
`t21r5r4_ownCharge_of_lower` (the discount weight is one profile's, `t21r5r4_sum_eq_single`); then
`t21r5r4_insertion_of_subsets` and `t21r5r4_steps_of_fieldOutputs`. -/
theorem t21r5r4_steps_of_fieldInputsN (p : Parameters) (Ecan Dcomp : Rule p)
    {C AH κ lam bexp ℓ₀ ρm Ecost r₁ r₂ εS : ℝ} (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ))
    (V₁ V₂ U₁ U₂ : Set (Space p.d)) (Work : Distribution p.d → Space p.d → ℤ → Prop)
    (Jf : ℝ → Set ℤ)
    (hθ : 0 < Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2)
    (hEs : Strong p Ecan) (hV₁K : V₁ ⊆ cappedConstraint 0 1) (hV₂K : V₂ ⊆ cappedConstraint 0 1)
    (hcomp : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y))
    (h : T21R5R4FieldInputsN p Ecan Dcomp C AH κ lam bexp ℓ₀ ρm r₁ r₂ W₁ W₂ V₁ V₂ U₁ U₂ Work Jf
      εS) :
    T21R5R4Steps p Ecan Dcomp C AH κ lam bexp ℓ₀ ρm Ecost r₁ r₂ W₁ W₂ V₁ V₂ U₁ U₂ Work Jf εS := by
  obtain ⟨X, L, c₁, b₀, cR, qR, Hr, AV, gain, ε₀, εA, aG, aD, ρ₁, ρ₂, Rs, radC, Rinf, hC, hc₁,
    hc₁C, hc, hcC, hqR, hHr, hb₀, hL, hgain, hA, hAV, hε₀0, hε₀, hεA, hqRe, haG, haD, hEv, hF,
    hrange⟩ := h
  have hden : 0 < 1 + (1 - qR) * Hr := by nlinarith
  set κo := C * gain / (4 * (1 + (1 - qR) * Hr)) with hκo
  have hκo0 : 0 < κo := by positivity
  have hκo1 : κo ≤ 1 := by
    rw [hκo, div_le_one (by positivity)]
    linarith
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, hplus⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  have hweyl := hEs.2.1.weyl (normLGFLaw p.d) id hplus
  have hconv : ∀ᵐ g ∂normLGFLaw p.d, id g ∈ convSet p.d :=
    hnorm.1.ae_exists_tendsto_sphereAvgSeq hd2 one_pos 0
  apply t21r5r4_steps_of_fieldOutputs p Ecan Dcomp W₁ W₂ V₁ V₂ U₁ U₂ Work Jf hθ
  have hκL : κo / L ≤ 1 := (div_le_one hLpos).mpr (by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    linarith)
  refine ⟨X, L, 1, C, c₁, b₀, κo, cR, εA, qR, Hr, AV, κo / L, ρ₁, ρ₂, aD, Rs, radC, Rinf, hc₁,
    hc₁C, hc, hcC, hqR, hHr, hb₀, hκo0, hκo1, div_pos hκo0 hLpos, hκL, hAV, hεA, hqRe, hEv, hF,
    ?_⟩
  intro ε hε e he b hb
  obtain ⟨hDm, hEm, hK, hK₁, hK₂, hSf, hδ, hgX, hDz, hf, hsuppR, hRK, hRdisj, hcol, herror,
    herror4, hξ, hfc, hFz, hRsh, hRinf, hwork, hsupp, hend, hwt, hrest, hNnull, hmean,
    ⟨rad, hrad, hsf, hmeanL⟩, hweylD, hsubI⟩ := hrange ε hε e he b hb
  have hgain' : 0 < (X ε e b).gain := by rw [hgX]; exact hgain
  have hElsc : ∀ G, LowerSemicontinuous
      (fun xy : Space p.d × Space p.d => (X ε e b).Em G xy) := fun G => by
    rw [hEm G]; exact (Ecan G).lowerSemicontinuous
  have hconvL : ∀ᵐ g ∂normLGFLaw p.d, ∀ j ∈ s21BinUniverse p.d b,
      ∃ a, Tendsto (sphereAvgSeq (id g) (rad j) j) atTop (nhds a) :=
    (Filter.eventually_all_finset _).2 fun j hj =>
      hnorm.1.ae_exists_tendsto_sphereAvgSeq hd2 (hrad j hj) j
  have hq : (0 : ℝ) < (2 : ℝ)⁻¹ ^ b.1 := by positivity
  have hsf' : ∀ j G, (X ε e b).sf j G =
      min (s21Unit p (rad j) j G) (2 * (2 : ℝ)⁻¹ ^ b.1 * (X ε e b).Sf G) := fun j G => by
    rw [hsf j G, hSf G]
  -- SV-21.14's rule-level clauses
  have hae : ∀ᵐ h ∂normLGFLaw p.d,
      T21R5R4ShiftAt (X ε e b) C c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1) (C * gain / (4 * (1 + (1 - qR) * Hr)))
        cR εA qR Hr AV (Rs b) (radC b) ρ₁ ρ₂ aD (s21BinUniverse p.d b) h := by
    filter_upwards [hrest, hcomp, hweyl, hconv, hconvL] with h h1 h2 h3 h4 h5
    exact t21r5r4_shiftAt_of_rest p Ecan Dcomp (X ε e b) _ h hDm hEm hDz hSf hξ hfc hFz hmean hq
      rad hrad hsf' hmeanL h1 h2 h3 h4 h5
  -- avoidance of the exceptional set, from its nullity (`map_shiftNorm_ac`)
  have hav : ∀ m, ∀ᵐ g ∂normLGFLaw p.d, ∀ Z ∈ (s21BinUniverse p.d b).powersetCard m,
      addFun (id g) ((X ε e b).Fz Z) ∉ (X ε e b).N ∧
        shiftNorm (id g) ((X ε e b).Fz Z) ∉ (X ε e b).N := by
    intro m
    obtain ⟨M, -, hMb⟩ := hF m
    rw [eventually_all_finset]
    intro Z hZ
    obtain ⟨hZU, hZm⟩ := Finset.mem_powersetCard.mp hZ
    filter_upwards [t21r5c_avoid_of_null hd2 (normLGFLaw p.d) hnorm hNnull ((X ε e b).Fz Z)
      (hMb ε e b Z hZm.le)] with g hg
    refine ⟨?_, hg⟩
    rwa [t21r5c_shiftNorm_eq_addFun _ _ (hmean Z hZU)] at hg
  -- pinning invariance: the pinned shift is the plain shift
  have hinv : ∀ m, ∀ᵐ g ∂normLGFLaw p.d, ∀ Z ∈ (s21BinUniverse p.d b).powersetCard m,
      (shiftNorm (id g) ((X ε e b).Fz Z) ∈ (X ε e b).event' C c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1)
          (C * gain / (4 * (1 + (1 - qR) * Hr))) cR εA qR Hr (Rs b) (radC b) ρ₁ ρ₂ aD Z ↔
        addFun (id g) ((X ε e b).Fz Z) ∈ (X ε e b).event' C c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1)
          (C * gain / (4 * (1 + (1 - qR) * Hr))) cR εA qR Hr (Rs b) (radC b) ρ₁ ρ₂ aD Z) :=
    fun m => Filter.Eventually.of_forall fun g Z hZ => by
      rw [t21r5c_shiftNorm_eq_addFun _ _ (hmean Z (Finset.mem_powersetCard.mp hZ).1)]
  refine ⟨hf, hsuppR, hRK, hRdisj, hcol, hgain'.le, herror, hElsc, hRsh, hRinf, hwork, hsupp,
    hend, hae, hav, hinv, ?_⟩
  intro k hk1 g V hVU _ hbin hN I hI
  obtain ⟨hsubR', hcross⟩ := hsubI g V hVU hbin hN
  have hKc : IsCompact (X ε e b).K := by rw [hK]; exact isCompact_cappedConstraint _ _
  have hK₁K : ∀ G, (X ε e b).K₁f G ⊆ (X ε e b).K := fun G x hx => by
    rw [hK₁] at hx
    rw [hK]
    exact hV₁K hx.1
  have hK₂K : ∀ G, (X ε e b).K₂f G ⊆ (X ε e b).K := fun G x hx => by
    rw [hK₂] at hx
    rw [hK]
    exact hV₂K hx.1
  have hSpos : ∀ G, 0 < (X ε e b).Sf G := fun G => by
    rw [hSf]
    simp only [s21Unit, abs_one, Real.one_rpow, one_mul]
    exact Real.exp_pos _
  have hRdisjI : ∀ I' ⊆ V, (∃ c, ∀ x ∈ I', (X ε e b).col x = c) →
      (↑I' : Set (Space p.d)).PairwiseDisjoint (X ε e b).R := fun I' hIV ⟨c, hc⟩ =>
    (hRdisj c).subset fun x hx => Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨hVU (hIV (Finset.mem_coe.mp hx)), hc x (Finset.mem_coe.mp hx)⟩)
  -- (13.38) at the base field: the (13.25) conjunct of the full bin data
  have h1338 : ENNReal.ofReal (C * (s21SetDist ((X ε e b).Dm g) (X ε e b).K ((X ε e b).K₁f g)
      ((X ε e b).K₂f g)).toReal - (X ε e b).δ * (X ε e b).Sf g) ≤
      s21SetDist ((X ε e b).Em g) (X ε e b).K ((X ε e b).K₁f g) ((X ε e b).K₂f g) := by
    rw [hDm, hEm, hK, hK₁, hK₂, hSf, hδ]
    exact hbin.2.2.1
  -- the discount weights and the discounted competitors (Weyl for `Dcomp` at `g ∉ N`)
  have hwOf : Continuous ((X ε e b).Dm g).val → ∀ J,
      Continuous (s21DiscountWeight (X ε e b).ξ (X ε e b).f J ∘ ((X ε e b).Dm g).val) :=
    fun hval J => (Real.continuous_exp.comp ((continuous_const.mul
      (continuous_finsetSum _ fun i _ => hfc i)).neg)).comp hval
  have hDzw : ∀ (hval : Continuous ((X ε e b).Dm g).val) Z, (X ε e b).Dz Z g =
      ((X ε e b).Dm g).weighted (s21DiscountWeight (X ε e b).ξ (X ε e b).f Z) (hwOf hval Z)
        (fun _ => Real.exp_pos _) := by
    intro hval Z
    refine ExtMetric.ext fun pr => ?_
    change ((X ε e b).Dz Z g).dist pr =
      ((X ε e b).Dm g).weightedDistOn (s21DiscountWeight (X ε e b).ξ (X ε e b).f Z) univ pr
    have hwf : s21DiscountWeight (X ε e b).ξ (X ε e b).f Z =
        fun z => Real.exp (p.ξ.1 * (-((X ε e b).Fz Z)) z) :=
      funext fun z => by
        simp only [s21DiscountWeight, hξ, ContinuousMap.neg_apply, hFz, mul_neg]
    rw [hwf, hDz, hDm]
    obtain ⟨x, y⟩ := pr
    exact hweylD g hN (-((X ε e b).Fz Z)) x y
  -- the labels of `V` have nonempty supports (`T21R5cSubsetRest'` at `{j}`: the gain)
  have hsuppV : ∀ j ∈ V, (s21BSupp (X ε e b).f j).Nonempty := fun j hj => by
    obtain ⟨hval, hrest'⟩ := hsubR' {j} (Finset.singleton_subset_iff.mpr hj)
      (Finset.singleton_nonempty j)
      ⟨(X ε e b).col j, fun x hx => by rw [Finset.mem_singleton.mp hx]⟩
    obtain ⟨-, -, -, hgainI, -⟩ := hrest' (hwOf hval)
    exact t21r5r4_supp_nonempty hf hgain' hq (hSpos g) j hgainI
  -- every profile of a monochromatic subset vanishes on each label's hollow band
  have hzero : ∀ I' ⊆ V, (∃ c, ∀ x ∈ I', (X ε e b).col x = c) → ∀ Z ⊆ I', ∀ j ∈ Z,
      (s21BSupp (X ε e b).f j).Nonempty → ∀ x, Rs b j 0 ≤ linfDist j x →
      linfDist j x < Rinf b j → ∀ i ∈ Z, (X ε e b).f i x = 0 :=
    fun I' hIV hmono Z hZ j hj hne x hx0 hx1 =>
      t21r5r4_zero_on_band hf hsuppR ((hRdisjI I' hIV hmono).subset (Finset.coe_subset.mpr hZ))
        hj (hwork j (hVU (hIV (hZ hj))) hne x hx0 hx1) (hsupp j (hVU (hIV (hZ hj)))) hx0
  have hsg : ∀ j ∈ V, 0 < (X ε e b).sf j g := fun j hj => by
    rw [hsf']
    exact lt_min (mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr (hrad j (hVU hj)).ne') _)
      (Real.exp_pos _)) (mul_pos (mul_pos two_pos hq) (hSpos g))
  -- the contracts at `D_{g−f_Z}` (the coincidence)
  have hshellZ : ∀ Z ⊆ V, (∃ c, ∀ x ∈ Z, (X ε e b).col x = c) → ∀ j ∈ Z,
      S21BShellContract ((X ε e b).Dz Z g) ((X ε e b).Em g) j (Rs b j) εA ((X ε e b).sf j g) qR
        Hr := by
    intro Z hZV hmono j hj
    obtain ⟨hval, hrest'⟩ := hsubR' Z hZV ⟨j, hj⟩ hmono
    have hcon := (hrest' (hwOf hval)).2.2.2.2.2.1 j hj
    have hjU : j ∈ s21BinUniverse p.d b := hVU (hZV hj)
    rw [hDzw hval Z]
    refine t21r5r4_shellContract_weighted (hwOf hval Z) (fun _ => Real.exp_pos _)
      (hRsh j hjU).monotone (hRinf j hjU) (fun x hx0 hx1 => ?_) hcon
    have hz := hzero Z hZV hmono Z subset_rfl j hj (hsuppV j (hZV hj)) x hx0 hx1
    simp only [s21DiscountWeight, Finset.sum_eq_zero hz, mul_zero, neg_zero, Real.exp_zero]
  -- the own-region charges at `D_{g−f_Z}` (the lower crossings, `E ≤ C D`, one profile's discount)
  have hchargeZ : ∀ Z ⊆ V, (∃ c, ∀ x ∈ Z, (X ε e b).col x = c) → ∀ j ∈ Z,
      S21BOwnCharge ((X ε e b).Dz Z g) j (radC b j) ρ₁ ρ₂
        (aD * (2 : ℝ)⁻¹ ^ b.1 * (X ε e b).Sf g) ((X ε e b).R j) := by
    intro Z hZV hmono j hj
    obtain ⟨hval, -⟩ := hsubR' Z hZV ⟨j, hj⟩ hmono
    obtain ⟨A, hqA, hcrossj⟩ := hcross j (hZV hj)
    rw [hDzw hval Z]
    refine t21r5r4_ownCharge_of_lower (E := (X ε e b).Em g) (hwOf hval Z)
      (fun _ => Real.exp_pos _) (m := aD * C / aG) (A := aG * A)
      (div_pos (mul_pos haD hC) haG) hC (fun x => ?_) (fun x y => ?_) ((X ε e b).R j)
      (fun x y hx hy => ?_) ?_
    · obtain ⟨i, -, hsum⟩ :=
        t21r5r4_sum_eq_single hf hsuppR (hRdisjI Z hZV hmono) ⟨j, hj⟩ x
      rw [div_le_iff₀ haG]
      show aD * C ≤ Real.exp (-((X ε e b).ξ * ∑ l ∈ Z, (X ε e b).f l x)) * aG
      rw [hsum]
      exact hwt i x
    · rw [hEm, hDm]; exact hbin.1 x y
    · rw [hEm]; exact hcrossj x y hx hy
    · rw [hSf]
      have e1 : aD * C / aG * (aG * A) = aD * C * A := by field_simp
      rw [e1]
      calc aD * (2 : ℝ)⁻¹ ^ b.1 * s21Unit p 1 0 g * C
          = aD * C * ((2 : ℝ)⁻¹ ^ b.1 * s21Unit p 1 0 g) := by ring
        _ ≤ aD * C * A := mul_le_mul_of_nonneg_left hqA (mul_pos haD hC).le
  have hins := t21r5r4_insertion_of_subsets (X ε e b) (Rsh := Rs b) (radC := radC b)
    (εA := εA) (ρ₁ := ρ₁) (ρ₂ := ρ₂) (aD := aD) hC hc hcC hqR hHr hgain' (hgX ▸ hA) hq L hL g V
    (fun i hi => hcol i (hVU hi))
    (fun I' hIV hne hmono => t21r5c_subsetInputs_of_rest p Ecan Dcomp (X ε e b) g I' hDm hEm
      hDz hξ hfc hFz hf hq rad (fun j hj => hrad j (hVU (hIV hj))) hsf' hbin.1 (hweylD g hN)
      hKc (hK₁K g) (hK₂K g) hε₀0 (hgX ▸ hε₀) (hSpos g) (hgX ▸ herror4)
      (hRdisjI I' hIV hmono) (fun j hj => hRK j (hVU (hIV hj)))
      (t21r5r4_subsetRest_of_subsetRest' (X ε e b) (Rinf := Rinf b) (hElsc g)
        (fun j hj => hsg j (hIV hj)) hεA hc hqRe hHr (fun j hj => hRsh j (hVU (hIV hj)))
        (fun j hj => hRinf j (hVU (hIV hj))) (fun j hj => hwork j (hVU (hIV hj)))
        (fun j hj => hsupp j (hVU (hIV hj))) (fun j hj => hend g j (hVU (hIV hj)))
        (hzero I' hIV hmono) (hsubR' I' hIV hne hmono)))
    h1338 hshellZ hchargeZ k hk1 I hI
  rw [hgX] at hins
  exact hins

/-! ### The named hypothesis and the bundle's field inputs -/

open Classical in
/-- **The named hypothesis of T5-R4Chain** (copy of `T21R5cFieldInputsR4`,
`S21/T21R5R4.lean:333`, with one more conjunct): the charge constant `aD` of the retyped events is
tied to the shape's profile and the certificate's quantile, `aD·C ≤ e^{−ξ·prof y}·aG` for every `y`
(QAUDIT-9 §G2.4's `aD := e^{−ξ c_max} aG/C`). Without the tie, the own-region charge of the outputs
at the base field has no source in the bundle. -/
def T21R5cFieldInputsR4T (p : Parameters) (Ecan Dcomp : Rule p) (C AH κ lam bexp ℓ₀ ρm r₁ r₂ : ℝ)
    (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)) (V₁ V₂ U₁ U₂ : Set (Space p.d))
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (Jf : ℝ → Set ℤ) (εS : ℝ)
    (P : T21R5ProfileShape p.d) (aG εA cR qR Hr c₁ b₀ ε₀ : ℝ) (Rsh : ℕ → ℝ) : Prop :=
  ∃ (X : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → T21R5cFieldData p.d)
    (m : ℕ) (AV gain aD : ℝ),
    0 < C ∧ 0 ≤ c₁ ∧ c₁ < C ∧ 0 < cR ∧ cR < C ∧ qR < 1 ∧ 0 ≤ Hr ∧ 0 < b₀ ∧
    0 < gain ∧ C * gain ≤ 1 + (1 - qR) * Hr ∧ 0 ≤ AV ∧ 0 ≤ ε₀ ∧ ε₀ < C * gain / 16 ∧
    0 < aG ∧ 0 < aD ∧
    -- T5-R4Chain (named hypothesis): the charge constant is tied to the profile and the quantile
    -- (QAUDIT-9 §G2.4, `aD := exp(-ξ cmax)·aG/C`)
    (∀ y, aD * C ≤ Real.exp (-(p.ξ.1 * P.prof y)) * aG) ∧
    -- the error exponent beats the bins: `δ/q ≤ 2 εS^(bexp - B₀)` (`t21r5c_error_le`)
    0 ≤ 2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6) ∧
    2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6) ≤ bexp ∧ εS ≤ 1 ∧
    2 * εS ^ (bexp - (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))) ≤ min 1 (C * gain / 4) ∧
    (∀ ε e b Z, NullMeasurableSet ((X ε e b).N ∪ (X ε e b).event' C c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1)
      (C * gain / (4 * (1 + (1 - qR) * Hr))) cR εA qR Hr (fun _ k => (64 : ℝ) ^ b.2 * Rsh k)
      (fun _ => (64 : ℝ) ^ b.2) P.ρ₁' P.ρ₂' aD Z) ((normLGFLaw p.d).map id)) ∧
    -- the profiles: continuous and uniformly Cameron–Martin bounded; the shifts are their sums
    (∃ M₁, 0 ≤ M₁ ∧ ∀ ε e b i, Continuous ((X ε e b).f i) ∧ IsCMBounded ((X ε e b).f i) M₁) ∧
    (∀ ε e b Z x, (X ε e b).Fz Z x = ∑ i ∈ Z, (X ε e b).f i x) ∧
    ∀ ε ∈ Ioo 0 εS, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
      ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε,
      -- the data at every field are the rules' endpoint problem
      (∀ G, (X ε e b).Dm G = (Dcomp G).toExtMetric) ∧
      (∀ G, (X ε e b).Em G = (Ecan G).toExtMetric) ∧
      (X ε e b).K = cappedConstraint (0 : Space p.d) 1 ∧
      (∀ G, (X ε e b).K₁f G = s21EndpointSet (Ecan G).toExtMetric V₁ U₁
        (HigherDimLFPP.ratPt e.1) (ε ^ bexp / 16 * s21Unit p 1 0 G)) ∧
      (∀ G, (X ε e b).K₂f G = s21EndpointSet (Ecan G).toExtMetric V₂ U₂
        (HigherDimLFPP.ratPt e.2) (ε ^ bexp / 16 * s21Unit p 1 0 G)) ∧
      (∀ G, (X ε e b).Sf G = s21Unit p 1 0 G) ∧ (X ε e b).δ = ε ^ bexp ∧
      (X ε e b).gain = gain ∧
      -- R4 (QAUDIT-9 §G2.3): the step data are tied to the shape on the zone
      (∀ i, (X ε e b).f i =
        if i ∈ t21r5r4Zone p r₁ r₂ b then P.atLabel i b.2 else fun _ => 0) ∧
      (∀ i, (X ε e b).R i = if i ∈ t21r5r4Zone p r₁ r₂ b then
        {y | cubicalRadius (y - i) < 4 * (64 : ℝ) ^ b.2} else ∅) ∧
      (∀ Z G, (X ε e b).Dz Z G = (Dcomp (addFun G (-(X ε e b).Fz Z))).toExtMetric) ∧
      -- the deterministic hypotheses of the shifted count
      (∀ i x, 0 ≤ (X ε e b).f i x) ∧ (∀ i, s21BSupp (X ε e b).f i ⊆ (X ε e b).R i) ∧
      (∀ i ∈ s21BinUniverse p.d b, (X ε e b).R i ⊆ (X ε e b).K) ∧
      -- the colours are the grid residues mod `m+1`; each region is near its label
      (X ε e b).col = t21r5cGridCol p.d m ((64 : ℝ) ^ b.2 / 4) ∧
      (∀ i ∈ s21BinUniverse p.d b, ∀ y ∈ (X ε e b).R i, ∀ l,
        |y l - i l| < (m + 1) * ((64 : ℝ) ^ b.2 / 4) / 2) ∧
      -- the rules' exponent
      (X ε e b).ξ = p.ξ.1 ∧
      -- SV-21.14 (beyond what the rules supply) and the visited count, almost surely
      (∀ᵐ h ∂normLGFLaw p.d,
        T21R5cShiftRest' (X ε e b) C c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1) (C * gain / (4 * (1 + (1 - qR) * Hr)))
          cR εA qR Hr AV (fun _ k => (64 : ℝ) ^ b.2 * Rsh k) (fun _ => (64 : ℝ) ^ b.2) P.ρ₁' P.ρ₂'
          aD (s21BinUniverse p.d b) h) ∧
      -- the exceptional set is null; the shifts have zero unit-sphere mean
      normLGFLaw p.d (X ε e b).N = 0 ∧
      (∀ Z ⊆ s21BinUniverse p.d b, ∫ u, (X ε e b).Fz Z u ∂(unitSphereProb p.d) = 0) ∧
      -- the local units are sphere units capped at `2qS`; monochromatic shifts have zero mean on
      -- the spheres
      -- (QAUDIT-9 §G2.3, §G3: `rad j = 64^{b.2}`)
      ((∀ j G, (X ε e b).sf j G =
          min (s21Unit p ((64 : ℝ) ^ b.2) j G) (2 * (2 : ℝ)⁻¹ ^ b.1 * s21Unit p 1 0 G)) ∧
        ∀ Z ⊆ s21BinUniverse p.d b, (∃ c, ∀ x ∈ Z, (X ε e b).col x = c) →
          ∀ j ∈ Z, ∫ u, (X ε e b).Fz Z (j + (64 : ℝ) ^ b.2 • u) ∂(unitSphereProb p.d) = 0) ∧
      -- SV-21.10–.13's lower-count inputs on the full bin data, except (13.38)
      (∀ g (V : Finset (Space p.d)), V ⊆ s21BinUniverse p.d b →
        T21R5SaBinDataM p (Dcomp g).toExtMetric (Ecan g).toExtMetric g (Work g) C
          (ε ^ bexp / 16) (ε ^ bexp) ℓ₀ AH ρm r₁ r₂ (Jf ε) V₁ V₂ U₁ U₂ e b V →
          id g ∉ (X ε e b).N →
        ∀ I ⊆ V, I.Nonempty → (∃ c, ∀ x ∈ I, (X ε e b).col x = c) →
          T21R5cSubsetRest' (X ε e b) ((2 : ℝ)⁻¹ ^ b.1) cR εA qR Hr ε₀ c₁ b₀
            (fun _ k => (64 : ℝ) ^ b.2 * Rsh k) g I)

/-- The named hypothesis gives the bundle's field inputs (drop the tie). -/
theorem t21r5r4_fieldInputsR4_of_T {p : Parameters} {Ecan Dcomp : Rule p}
    {C AH κ lam bexp ℓ₀ ρm r₁ r₂ : ℝ} {W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)}
    {V₁ V₂ U₁ U₂ : Set (Space p.d)} {Work : Distribution p.d → Space p.d → ℤ → Prop}
    {Jf : ℝ → Set ℤ} {εS : ℝ} {P : T21R5ProfileShape p.d} {aG εA cR qR Hr c₁ b₀ ε₀ : ℝ}
    {Rsh : ℕ → ℝ}
    (h : T21R5cFieldInputsR4T p Ecan Dcomp C AH κ lam bexp ℓ₀ ρm r₁ r₂ W₁ W₂ V₁ V₂ U₁ U₂ Work Jf
      εS P aG εA cR qR Hr c₁ b₀ ε₀ Rsh) :
    T21R5cFieldInputsR4 p Ecan Dcomp C AH κ lam bexp ℓ₀ ρm r₁ r₂ W₁ W₂ V₁ V₂ U₁ U₂ Work Jf εS P
      aG εA cR qR Hr c₁ b₀ ε₀ Rsh := by
  obtain ⟨X, m, AV, gain, aD, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    -, rest⟩ := h
  exact ⟨X, m, AV, gain, aD, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    rest⟩

/-- **The tie is satisfiable** (evidence for the named hypothesis): for a profile bounded by `M`
the choice `aD := e^{−ξ M}·aG/C` of QAUDIT-9 §G2.4 satisfies it. -/
theorem t21r5r4_tie_of_bound {d : ℕ} (P : T21R5ProfileShape d) {ξ C aG M : ℝ} (hξ : 0 ≤ ξ)
    (hC : 0 < C) (haG : 0 ≤ aG) (hM : ∀ y, P.prof y ≤ M) :
    ∀ y, Real.exp (-(ξ * M)) * aG / C * C ≤ Real.exp (-(ξ * P.prof y)) * aG := by
  intro y
  rw [div_mul_cancel₀ _ hC.ne']
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (hM y) hξ))) haG

open Classical in
/-- **The named hypothesis gives the R4 field inputs with the competitor's Weyl identity outside
`N`** (copy of `t21r5c_fieldInputsN_of_fieldInputs`, `S21/T21R5c.lean:2223`): as the original
(Weyl failures into `N`, `M_k = k M₁`, residue colours, error bounds), and the R4 clauses from the
bundle's tie of the data to the shape on the zone: shells `64^{b.2}·Rsh k` below
`Rinf = 15/4·64^{b.2}` (`Rsh < 15/4`), charge radius `64^{b.2}`, charge annulus `(ρ₁', ρ₂')`; a label
with a nonempty support is in the zone, so its hollow band lies in its working ball
`{‖·−j‖_∞ < 4·64^{b.2}}`, its support in `{‖·−j‖_∞ ≤ ρ₂·64^{b.2}}` (`P.supp`, `ρ₂ < Rsh 0`), and
the endpoint sets (inside `V₁ ⊆ {‖·‖_∞ ≤ r₁}`, `V₂ ⊆ {r₂ ≤ ‖·‖_∞}`) outside the ball; the discount
bound from the tie (`e^0 = 1` off the zone); the base field's crossings from the certificate's
clause (a) at the label's working scale `i.1 = b.2` and the bin class (`t21r5r4_unit_ge_of_bin`:
`s_j ≥ 2^{-b.1} S`). -/
theorem t21r5r4_fieldInputsN_of_fieldInputs (p : Parameters) (Ecan Dcomp : Rule p)
    {C AH κ lam bexp ℓ₀ ρm r₁ r₂ εS : ℝ} (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ))
    (V₁ V₂ U₁ U₂ : Set (Space p.d)) (Work : Distribution p.d → Space p.d → ℤ → Prop)
    (Jf : ℝ → Set ℤ) (P : T21R5ProfileShape p.d) {aG εA cR qR Hr c₁ b₀ ε₀ : ℝ} {Rsh : ℕ → ℝ}
    (hDs : Strong p Dcomp)
    (hV₁r : ∀ x ∈ V₁, cubicalRadius (x - 0) ≤ r₁) (hV₂r : ∀ x ∈ V₂, r₂ ≤ cubicalRadius (x - 0))
    (hεA : 0 < εA) (hqRe : qR = εA / (cR + εA))
    (hRsh : StrictMono Rsh) (hRsh' : ∀ k, 3 < Rsh k ∧ Rsh k < 15 / 4) (hρRsh : P.ρ₂ < Rsh 0)
    (hcert : ∀ g z j, Work g z j → T21R5LabelCert p P (Dcomp g).toExtMetric (Ecan g).toExtMetric
      g aG εA cR qR Hr c₁ b₀ ε₀ Rsh z j)
    (h : T21R5cFieldInputsR4T p Ecan Dcomp C AH κ lam bexp ℓ₀ ρm r₁ r₂ W₁ W₂ V₁ V₂ U₁ U₂ Work Jf
      εS P aG εA cR qR Hr c₁ b₀ ε₀ Rsh) :
    T21R5R4FieldInputsN p Ecan Dcomp C AH κ lam bexp ℓ₀ ρm r₁ r₂ W₁ W₂ V₁ V₂ U₁ U₂ Work Jf εS := by
  obtain ⟨X, m, AV, gain, aD, hC, hc₁, hc₁C, hc, hcC, hqR, hHr, hb₀, hgain, hA, hAV, hε₀0, hε₀,
    haG, haD, htie, hB0, hBb, hεS1, hεSb, hEv, ⟨M₁, hM₁, hprof⟩, hFz, hrange⟩ := h
  have hF : ∀ k : ℕ, ∃ M, 0 ≤ M ∧ ∀ ε e b (Z : Finset (Space p.d)), Z.card ≤ k →
      IsCMBounded ((X ε e b).Fz Z) M := fun k => ⟨k * M₁, by positivity, fun ε e b Z hZ => by
    have hsum := IsCMBounded.sum Z (fun i _ => (hprof ε e b i).1) (fun i _ => (hprof ε e b i).2)
    have hfun : (fun x => ∑ i ∈ Z, (X ε e b).f i x) = ⇑((X ε e b).Fz Z) :=
      funext fun x => (hFz ε e b Z x).symm
    rw [hfun] at hsum
    refine hsum.mono ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hZ) hM₁⟩
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, hplus⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  set WF : Set (DistRd p.d) := {g | ¬ ∀ f : C(Space p.d, ℝ), ∀ x y, Dcomp (addFun g f) (x, y) =
    (Dcomp g).toExtMetric.weightedDistOn (fun z => Real.exp (p.ξ.1 * f z)) univ (x, y)} with hWF
  have hWF0 : normLGFLaw p.d WF = 0 := ae_iff.mp (hDs.2.1.weyl (normLGFLaw p.d) id hplus)
  refine ⟨fun ε e b => { X ε e b with N := (X ε e b).N ∪ WF }, (m + 1) ^ p.d, c₁, b₀, cR, qR,
    Hr, AV, gain, ε₀, εA, aG, aD, P.ρ₁', P.ρ₂', fun b _ k => (64 : ℝ) ^ b.2 * Rsh k,
    fun b _ => (64 : ℝ) ^ b.2, fun b _ => 15 / 4 * (64 : ℝ) ^ b.2, hC, hc₁, hc₁C, hc, hcC, hqR,
    hHr, hb₀, Nat.one_le_pow _ _ m.succ_pos, hgain, hA, hAV, hε₀0, hε₀, hεA, hqRe, haG, haD,
    fun ε e b Z => ?_, hF, ?_⟩
  · have hset : ({ X ε e b with N := (X ε e b).N ∪ WF } : T21R5cFieldData p.d).eventN' C c₁ b₀
        ((2 : ℝ)⁻¹ ^ b.1) (C * gain / (4 * (1 + (1 - qR) * Hr))) cR εA qR Hr
        (fun _ k => (64 : ℝ) ^ b.2 * Rsh k) (fun _ => (64 : ℝ) ^ b.2) P.ρ₁' P.ρ₂' aD Z =
        ((X ε e b).N ∪ (X ε e b).event' C c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1)
          (C * gain / (4 * (1 + (1 - qR) * Hr))) cR εA qR Hr (fun _ k => (64 : ℝ) ^ b.2 * Rsh k)
          (fun _ => (64 : ℝ) ^ b.2) P.ρ₁' P.ρ₂' aD Z) ∪ WF := by
      simp only [T21R5cFieldData.eventN', T21R5cFieldData.event']
      ext G
      simp only [Set.mem_union]
      tauto
    rw [hset]
    refine (hEv ε e b Z).union (NullMeasurableSet.of_null ?_)
    rw [Measure.map_id]
    exact hWF0
  · intro ε hε e he b hb
    obtain ⟨hDm, hEm, hK, hK₁, hK₂, hSf, hδ, hgX, hfP, hRP, hDz, hf, hsuppR, hRK, hcolX, hRloc,
      hξ, hrest, hNnull, hmean, ⟨hsf, hmeanL⟩, hsubI⟩ := hrange ε hε e he b hb
    have herr : (X ε e b).δ / (2 : ℝ)⁻¹ ^ b.1 ≤
        2 * εS ^ (bexp - (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))) := by
      rw [hδ]
      exact t21r5c_error_le hB0 hBb hε.1 hε.2 hεS1 hb
    have hRdisj : ∀ c, (↑((s21BinUniverse p.d b).filter fun x => (X ε e b).col x = c) :
        Set (Space p.d)).PairwiseDisjoint (X ε e b).R := fun c => by
      rw [hcolX]
      exact t21r5cGridCol_disjoint m (by positivity) _ _ hRloc c
    have hcol : ∀ i ∈ s21BinUniverse p.d b, (X ε e b).col i < (m + 1) ^ p.d := fun i _ => by
      rw [hcolX]
      exact t21r5cGridCol_lt _ _ _ _
    have h64 : (0 : ℝ) < (64 : ℝ) ^ b.2 := by positivity
    -- a label with a nonempty support is in the zone
    have hzone : ∀ j, (s21BSupp (X ε e b).f j).Nonempty → j ∈ t21r5r4Zone p r₁ r₂ b := by
      intro j ⟨x, hx⟩
      by_contra hz
      have hx' : 0 < (X ε e b).f j x := hx
      rw [hfP j, ite_eq_right hz] at hx'
      exact lt_irrefl _ hx'
    refine ⟨hDm, hEm, hK, hK₁, hK₂, hSf, hδ, hgX, hDz, hf, hsuppR, hRK, hRdisj, hcol,
      herr.trans (hεSb.trans (min_le_left _ _)), herr.trans (hεSb.trans (min_le_right _ _)), hξ,
      fun i => (hprof ε e b i).1, hFz ε e b, ?_, ?_, ?_, ?_, ?_, ?_, hrest,
      measure_union_null hNnull hWF0, hmean, ⟨fun _ => (64 : ℝ) ^ b.2, fun _ _ => h64, hsf, hmeanL⟩,
      fun g hg => not_not.mp fun hw => hg (Or.inr hw),
      fun g V hVU hbin hN => ⟨hsubI g V hVU hbin fun hg => hN (Or.inl hg), ?_⟩⟩
    · -- the shells increase
      intro j _ a c hac
      exact mul_lt_mul_of_pos_left (hRsh hac) h64
    · -- the shells stay below `Rinf = 15/4·64^{b.2}`
      intro j _ k
      show (64 : ℝ) ^ b.2 * Rsh k < 15 / 4 * (64 : ℝ) ^ b.2
      have := mul_lt_mul_of_pos_left (hRsh' k).2 h64
      linarith
    · -- the hollow band lies in the working ball
      intro j _ hne x _ hx1
      have hj := hzone j hne
      show x ∈ (X ε e b).R j
      rw [hRP j, ite_eq_left hj]
      show cubicalRadius (x - j) < 4 * (64 : ℝ) ^ b.2
      have : cubicalRadius (x - j) < 15 / 4 * (64 : ℝ) ^ b.2 := hx1
      linarith
    · -- the support lies inside the first shell
      intro j _ x hx
      have hj := hzone j ⟨x, hx⟩
      have hx' : 0 < (X ε e b).f j x := hx
      rw [hfP j, ite_eq_left hj] at hx'
      have hx'' : 0 < P.prof (((64 : ℝ) ^ b.2)⁻¹ • (x - j)) := hx'
      have hsp := (P.supp _ hx''.ne').2
      rw [cubicalRadius_smul, abs_of_pos (inv_pos.mpr h64), inv_mul_le_iff₀ h64] at hsp
      show cubicalRadius (x - j) < (64 : ℝ) ^ b.2 * Rsh 0
      have h2 := mul_lt_mul_of_pos_left hρRsh h64
      linarith
    · -- the endpoint sets lie outside the working ball
      intro G j _ hne x hx
      have hj := (Finset.mem_filter.mp (hzone j hne)).2
      show 15 / 4 * (64 : ℝ) ^ b.2 < cubicalRadius (x - j)
      by_contra hle
      push Not at hle
      have hin := hj x (by linarith)
      rcases hx with hx | hx
      · have hx1 : x ∈ (X ε e b).K₁f G := hx
        rw [hK₁ G] at hx1
        linarith [hV₁r x hx1.1, hin.1]
      · have hx1 : x ∈ (X ε e b).K₂f G := hx
        rw [hK₂ G] at hx1
        linarith [hV₂r x hx1.1, hin.2]
    · -- one profile's discount is at least `aD C / aG` (the tie; `e^0 = 1` off the zone)
      intro i x
      show aD * C ≤ Real.exp (-((X ε e b).ξ * (X ε e b).f i x)) * aG
      rw [hξ, hfP i]
      split_ifs with hi
      · exact htie (((64 : ℝ) ^ b.2)⁻¹ • (x - i))
      · have h0 := htie 0
        have h1 : Real.exp (-(p.ξ.1 * P.prof 0)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg p.ξ.2.le (P.nonneg 0)))
        have h2 := mul_le_mul_of_nonneg_right h1 haG.le
        simp only [mul_zero, neg_zero, Real.exp_zero, one_mul]
        linarith
    · -- the base field's lower crossings: certificate (a) at the label's working scale
      intro j hj
      obtain ⟨-, -, -, Lq, Qp, -, -, -, -, -, -, -, -, F, hF1, -, -, hVF⟩ := hbin
      rw [hVF] at hj
      obtain ⟨i, hiF, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hiF', hbinI⟩ := Finset.mem_filter.mp hiF
      have hi1 : i.1 = b.2 := (Prod.ext_iff.mp hbinI).2
      have hi2 := (Prod.ext_iff.mp hbinI).1
      obtain ⟨-, hW⟩ := hF1 i hiF'
      have hc := (hcert g i.2 i.1 hW).1
      rw [hi1] at hc hi2
      have hs : 0 < s21Unit p ((64 : ℝ) ^ b.2) i.2 g := by
        unfold s21Unit
        exact mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr h64.ne') _) (Real.exp_pos _)
      have hS : 0 < s21Unit p 1 0 g := by
        unfold s21Unit
        simp only [abs_one, Real.one_rpow, one_mul]
        exact Real.exp_pos _
      exact ⟨s21Unit p ((64 : ℝ) ^ b.2) i.2 g, t21r5r4_unit_ge_of_bin hs hS hi2,
        fun x y hx hy => hc x y hx hy⟩

open Classical in
/-- **Target (T5-R4Chain): the step clauses of `T21R5R4Tail` from the R4 field inputs**, CONDITIONAL
on the named hypothesis `T21R5cFieldInputsR4T` (`T21R5cFieldInputsR4` with the charge constant tied
to the profile and the quantile). Side hypotheses: as `t21r5c_steps_of_fieldInputs` (positive
occupation exponent, strong `Ecan` and `Dcomp`, `V_i ⊆ K`, `E ≤ C D` a.s.), the bundle's
certificate clause `hcert` and constants (`εA > 0`, `qR = εA/(cR+εA)`, `Rsh` strictly increasing in
`(3, 15/4)`), the middle shell's separation from the collars (`V₁ ⊆ {‖·‖_∞ ≤ r₁}`,
`V₂ ⊆ {r₂ ≤ ‖·‖_∞}`, from F3-U and `γ₁ < r₁ < r₂ < γ₂`) and the shape's support inside the first
shell, `P.ρ₂ < Rsh 0` (true at §G3's constants `ρ₂ = 12/5 < 7/2`). Route:
`t21r5r4_fieldInputsN_of_fieldInputs`, then `t21r5r4_steps_of_fieldInputsN`. -/
theorem t21r5r4_steps_of_fieldInputs (p : Parameters) (Ecan Dcomp : Rule p)
    {C AH κ lam bexp ℓ₀ ρm Ecost r₁ r₂ εS : ℝ} (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ))
    (V₁ V₂ U₁ U₂ : Set (Space p.d)) (Work : Distribution p.d → Space p.d → ℤ → Prop)
    (Jf : ℝ → Set ℤ) (P : T21R5ProfileShape p.d) {aG εA cR qR Hr c₁ b₀ ε₀ : ℝ} {Rsh : ℕ → ℝ}
    (hθ : 0 < Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2)
    (hEs : Strong p Ecan) (hDs : Strong p Dcomp) (hV₁K : V₁ ⊆ cappedConstraint 0 1)
    (hV₂K : V₂ ⊆ cappedConstraint 0 1)
    (hcomp : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y))
    (hV₁r : ∀ x ∈ V₁, cubicalRadius (x - 0) ≤ r₁) (hV₂r : ∀ x ∈ V₂, r₂ ≤ cubicalRadius (x - 0))
    (hεA : 0 < εA) (hqRe : qR = εA / (cR + εA))
    (hRsh : StrictMono Rsh) (hRsh' : ∀ k, 3 < Rsh k ∧ Rsh k < 15 / 4) (hρRsh : P.ρ₂ < Rsh 0)
    (hcert : ∀ g z j, Work g z j → T21R5LabelCert p P (Dcomp g).toExtMetric (Ecan g).toExtMetric
      g aG εA cR qR Hr c₁ b₀ ε₀ Rsh z j)
    (h : T21R5cFieldInputsR4T p Ecan Dcomp C AH κ lam bexp ℓ₀ ρm r₁ r₂ W₁ W₂ V₁ V₂ U₁ U₂ Work Jf
      εS P aG εA cR qR Hr c₁ b₀ ε₀ Rsh) :
    T21R5R4Steps p Ecan Dcomp C AH κ lam bexp ℓ₀ ρm Ecost r₁ r₂ W₁ W₂ V₁ V₂ U₁ U₂ Work Jf εS :=
  t21r5r4_steps_of_fieldInputsN p Ecan Dcomp W₁ W₂ V₁ V₂ U₁ U₂ Work Jf hθ hEs hV₁K hV₂K hcomp
    (t21r5r4_fieldInputsN_of_fieldInputs p Ecan Dcomp W₁ W₂ V₁ V₂ U₁ U₂ Work Jf P hDs hV₁r hV₂r
      hεA hqRe hRsh hRsh' hρRsh hcert h)

open Classical in
/-- **Probe (the insertion clause forces the zone)**: with the bundle's tie of the profiles to the
shape on the zone (`f_i = 0` off the zone), `T21R5cSubsetRest'` at a singleton `{j}` (which
`T21R5cFieldInputsR4`'s insertion clause asks for every label `j` of a visited set `V` with
`T21R5SaBinDataM` at `g ∉ N`) puts `j` in the zone. `T21R5SaBinDataM` does not: its good time only
gives `r₁ < ‖Q(t)‖_∞ < r₂` and `‖Q(t) − j‖_∞ < 64^{j-scale}/2`, so the working ball
`{‖·−j‖_∞ < 4·64^{b.2}}` of a label near the middle shell's boundary leaves the shell. -/
theorem t21r5r4_mem_zone_of_subsetRest' {p : Parameters} (X : T21R5cFieldData p.d)
    (P : T21R5ProfileShape p.d) {r₁ r₂ : ℝ} {b : ℕ × ℤ} {q cR εA qR Hr ε₀ c₁ b₀ : ℝ}
    {Rsh : Space p.d → ℕ → ℝ} {g : DistRd p.d} {j : Space p.d}
    (hfP : ∀ i, X.f i = if i ∈ t21r5r4Zone p r₁ r₂ b then P.atLabel i b.2 else fun _ => 0)
    (hf : ∀ i x, 0 ≤ X.f i x) (hfc : ∀ i, Continuous (X.f i)) (hgain : 0 < X.gain)
    (hq : 0 < q) (hS : 0 < X.Sf g)
    (h : T21R5cSubsetRest' X q cR εA qR Hr ε₀ c₁ b₀ Rsh g {j}) :
    j ∈ t21r5r4Zone p r₁ r₂ b := by
  obtain ⟨hval, hrest⟩ := h
  have hw : ∀ J, Continuous (s21DiscountWeight X.ξ X.f J ∘ (X.Dm g).val) := fun J =>
    (Real.continuous_exp.comp ((continuous_const.mul
      (continuous_finsetSum _ fun i _ => hfc i)).neg)).comp hval
  obtain ⟨-, -, -, hgainI, -⟩ := hrest hw
  obtain ⟨x, hx⟩ := t21r5r4_supp_nonempty hf hgain hq hS j hgainI
  by_contra hz
  have hx' : 0 < X.f j x := hx
  rw [hfP j, ite_eq_right hz] at hx'
  exact lt_irrefl _ hx'

open Classical in
/-- **`T21R5R4Tail` from the named hypothesis** (packaging for field 3's consumer): for every
middle shell `γ₁ < r₁ < r₂ < γ₂` and every `ℓ₀, ρm, W₁, W₂`, working objects with the tail's
density, certificate, window, grid and envelope clauses and `T21R5cFieldInputsR4T` give the tail;
the step clauses by `t21r5r4_steps_of_fieldInputs` (for every `Ecost`), with
`V₁ ⊆ {‖·‖_∞ ≤ γ₁}`, `V₂ ⊆ {γ₂ ≤ ‖·‖_∞}` (F3-U through `V_i ⊆ U_i`) separating the collars from the
middle shell. -/
theorem t21r5r4_tail_of_fieldInputs {p : Parameters} {Ecan Dcomp : Rule p} {C AH γ₁ γ₂ : ℝ}
    {V₁ V₂ U₁ U₂ : Set (Space p.d)} {κ lam a bexp : ℝ} {P : T21R5ProfileShape p.d}
    {aG εA cR qR Hr c₁ b₀ ε₀ : ℝ} {Rsh : ℕ → ℝ}
    (hθ : 0 < Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2)
    (hEs : Strong p Ecan) (hDs : Strong p Dcomp) (hV₁K : V₁ ⊆ cappedConstraint 0 1)
    (hV₂K : V₂ ⊆ cappedConstraint 0 1)
    (hcomp : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y))
    (hV₁γ : ∀ x ∈ V₁, cubicalRadius (x - 0) ≤ γ₁) (hV₂γ : ∀ x ∈ V₂, γ₂ ≤ cubicalRadius (x - 0))
    (hεA : 0 < εA) (hqRe : qR = εA / (cR + εA))
    (hRsh : StrictMono Rsh) (hRsh' : ∀ k, 3 < Rsh k ∧ Rsh k < 15 / 4) (hρRsh : P.ρ₂ < Rsh 0)
    (h : ∀ (ℓ₀ ρm r₁ r₂ : ℝ) (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)), 0 < ℓ₀ → 0 < ρm →
      γ₁ < r₁ → r₁ < r₂ → r₂ < γ₂ →
      ∃ (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Jf : ℝ → Set ℤ) (εS : ℝ),
        0 < εS ∧ T21R5DenseWorkingAt (normLGFLaw p.d) Work G 1 ∧
        (∀ g z j, Work g z j → T21R5LabelCert p P (Dcomp g).toExtMetric (Ecan g).toExtMetric g
          aG εA cR qR Hr c₁ b₀ ε₀ Rsh z j) ∧
        (∀ ε : ℝ, 0 < ε → ε < 1 / 64 → Jf ε ⊆ HigherDimLQGMetric.scaleWin ε 1 ∧ Jf ε ⊆ G ∧
          (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε 1).ncard < (Jf ε).ncard) ∧
        (∀ g z j, Work g z j → z ∈ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image
          (gridPoint ((64 : ℝ) ^ j / 4))) ∧
        (∀ ηU : ℝ, 0 < ηU → ∃ εU : ℝ, 0 < εU ∧ ∀ ε ∈ Ioo 0 εU, normLGFLaw p.d
          {g | ¬ S21UpperEnv p (Ecan g).toExtMetric g (Work g) C κ lam a ρm (Jf ε)} ≤
            ENNReal.ofReal ηU) ∧
        T21R5cFieldInputsR4T p Ecan Dcomp C AH κ lam bexp ℓ₀ ρm r₁ r₂ W₁ W₂ V₁ V₂ U₁ U₂ Work Jf
          εS P aG εA cR qR Hr c₁ b₀ ε₀ Rsh) :
    T21R5R4Tail p Ecan Dcomp C AH γ₁ γ₂ V₁ V₂ U₁ U₂ κ lam a bexp P aG εA cR qR Hr c₁ b₀ ε₀ Rsh := by
  intro ℓ₀ ρm Ecost r₁ r₂ W₁ W₂ hℓ₀ hρm h1 h2 h3
  obtain ⟨Work, G, Jf, εS, hεS, hdense, hcert, hJf, hgrid, henv, hFI⟩ :=
    h ℓ₀ ρm r₁ r₂ W₁ W₂ hℓ₀ hρm h1 h2 h3
  exact ⟨Work, G, Jf, εS, hεS, hdense, hcert, hJf, hgrid, henv,
    t21r5r4_steps_of_fieldInputs p Ecan Dcomp W₁ W₂ V₁ V₂ U₁ U₂ Work Jf P hθ hEs hDs hV₁K hV₂K
      hcomp (fun x hx => (hV₁γ x hx).trans h1.le) (fun x hx => h3.le.trans (hV₂γ x hx)) hεA hqRe
      hRsh hRsh' hρRsh hcert hFI⟩

end PositiveQMetric

#print axioms PositiveQMetric.t21r5r4_zero_on_band
#print axioms PositiveQMetric.t21r5r4_sum_eq_single
#print axioms PositiveQMetric.t21r5r4_supp_nonempty
#print axioms PositiveQMetric.t21r5r4_insertion_of_subsets
#print axioms PositiveQMetric.t21r5r4_steps_of_fieldInputsN
#print axioms PositiveQMetric.t21r5r4_fieldInputsR4_of_T
#print axioms PositiveQMetric.t21r5r4_tie_of_bound
#print axioms PositiveQMetric.t21r5r4_fieldInputsN_of_fieldInputs
#print axioms PositiveQMetric.t21r5r4_steps_of_fieldInputs
#print axioms PositiveQMetric.t21r5r4_mem_zone_of_subsetRest'
#print axioms PositiveQMetric.t21r5r4_tail_of_fieldInputs
