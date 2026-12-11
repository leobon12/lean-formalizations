import PositiveQMetric.S21.T21R5R4FTransfer
import PositiveQMetric.S21.T21R5R4Meas

/-!
# R7-F3Final (4/4): probes on the final field inputs and tail

Evidence that the clauses of `T21R5cFieldInputsR4F` / `T21R5R4TailF` / `T21R5TailFieldBandsR4F`
are satisfiable as typed (singular-point, degenerate-instance and dropped-datum probes,
`planning/reports/R7-F3Final.md` §4):

* **zone** (T5-R4Chain's pitfall repaired): every label of `T21R5SaBinDataM` at a bin of
  `s21Bins … ε`, `ε < εS`, lies in the collar-gap zone `t21r5r4Zone p γ₁ γ₂ b` once
  `9 εS ≤ 2 min(r₁−γ₁, γ₂−r₂)` (`t21r5r4f_binData_subset_zone`), so the insertion clause's forced
  zone membership (`t21r5r4_mem_zone_of_subsetRest'`) is no longer an obstruction;
* **tie**: a bounded family satisfies the charge tie with `aD = e^{−ξM}·aX/C > 0`
  (`t21r5r4f_tie_of_bound`), and every family is bounded (`t21r5r4f_family_bounded`);
* **common outer radius**: any family can be widened to a common `ρ₂ = ρS < 4` without changing a
  profile, so the certificate is unchanged (`T21R5ProfileShape.widenOuter`,
  `t21r5r4f_family_common`, `t21r5r4f_constructionImplies_widen`);
* **degenerate family**: `nF = 0` forces the construction event to be empty
  (`t21r5r4f_not_wc_of_isEmpty`), so no label is certified (the tail's density then fails: the
  provider must take `nF ≥ 1`, which Prop. 13.42 gives);
* **Prop. 13.42's output** (ruling Q45, addendum (6)): S20's per-profile output
  (`s20_prop1342_atLabels`, written `T21R5S20Works`) at `r = 64^j` is `T21R5MemberCert` by
  definition (`t21r5r4f_memberCert_iff_works`); a pure profile on `s20chO` with a plateau lower
  bound is a `T21R5ProfileShape` with `ρ₂ = 29/10` (`t21r5r4f_shapeOfPure`; the CM bound from
  smoothness, `exists_isCMBounded`); and S20's family output plus the plateau bound gives the
  bundle's family, construction event and `T21R5ConstructionImplies`
  (`t21r5r4f_construction_of_family`). Dropped data of S20's export: the plateau bound and the
  locality of the construction event (report §5).
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric LQGMetric.MetricGeometry

/-! ### The zone -/

open Classical in
/-- **Probe (zone)**: at a bin `b ∈ s21Bins B₀ θ₀ ε` with `0 < ε < εS` and
`9 εS ≤ 2 (r₁ − γ₁)`, `9 εS ≤ 2 (γ₂ − r₂)`, every label of the repaired bin data
`T21R5SaBinDataM … r₁ r₂ … b V` (inside the bin's universe) lies in the collar-gap zone
`t21r5r4Zone p γ₁ γ₂ b`: its good time `Q(t)` has `r₁ < ‖Q(t)‖_∞ < r₂` and `‖Q(t) − j‖_∞ < 64^{b.2}/2`,
and the window gives `64^{b.2} ≤ ε`, so the working ball `{‖·−j‖_∞ < 4·64^{b.2}}` stays within
`9/2·ε < 9/2·εS` of the middle shell. -/
theorem t21r5r4f_binData_subset_zone {p : Parameters} {D E : ExtMetric (Space p.d)}
    {g : Distribution p.d} {Work : Space p.d → ℤ → Prop} {C η δ ℓ₀ AH ρ r₁ r₂ : ℝ} {J : Set ℤ}
    {V₁ V₂ U₁ U₂ : Set (Space p.d)} {e : (Fin p.d → ℚ) × (Fin p.d → ℚ)}
    {B₀ θ₀ ε εS γ₁ γ₂ : ℝ} {b : ℕ × ℤ} {V : Finset (Space p.d)}
    (hε : 0 < ε) (hεS : ε < εS) (hz₁ : 9 * εS ≤ 2 * (r₁ - γ₁)) (hz₂ : 9 * εS ≤ 2 * (γ₂ - r₂))
    (hb : b ∈ s21Bins B₀ θ₀ ε) (hVU : V ⊆ s21BinUniverse p.d b)
    (hd : T21R5SaBinDataM p D E g Work C η δ ℓ₀ AH ρ r₁ r₂ J V₁ V₂ U₁ U₂ e b V) :
    V ⊆ t21r5r4Zone p γ₁ γ₂ b := by
  intro j hj
  have hwin : (64 : ℝ) ^ b.2 ≤ ε * 1 :=
    ((s21_mem_winFinset hε).mp (Finset.mem_product.mp hb).2).2
  have hjU := hVU hj
  obtain ⟨-, -, -, L, Qp, -, -, -, -, -, -, -, -, F, -, -, hgood, hV⟩ := hd
  rw [hV] at hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨hiF, hib⟩ := Finset.mem_filter.mp hi
  have hi2 : i.1 = b.2 := by rw [← hib]
  obtain ⟨t, -, -, -, -, ht₁, ht₂, hti⟩ := hgood i hiF
  rw [hi2] at hti
  refine Finset.mem_filter.mpr ⟨hjU, fun y hy => ?_⟩
  have e1 := PositiveQMetric.cubicalRadius_sub_le ((Qp t : Space p.d)) i.2 0
  have e2 := PositiveQMetric.cubicalRadius_sub_le i.2 y 0
  have e3 := PositiveQMetric.cubicalRadius_sub_le y i.2 0
  have e4 := PositiveQMetric.cubicalRadius_sub_le i.2 ((Qp t : Space p.d)) 0
  have c1 := PositiveQMetric.cubicalRadius_sub_comm i.2 y
  have c2 := PositiveQMetric.cubicalRadius_sub_comm i.2 ((Qp t : Space p.d))
  constructor <;> nlinarith

/-! ### The tie -/

/-- Every profile of a finite family is bounded above (continuous, vanishing outside the compact
`{‖·‖_∞ ≤ ρ₂}`). -/
theorem t21r5r4f_family_bounded {d nF : ℕ} (Fam : Fin nF → T21R5ProfileShape d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ κ y, (Fam κ).prof y ≤ M := by
  have hone : ∀ P : T21R5ProfileShape d, ∃ M : ℝ, ∀ y, P.prof y ≤ M := by
    intro P
    have hK : IsCompact {y : Space d | cubicalRadius y ≤ P.ρ₂} := by
      have hc : Continuous fun y : Space d => cubicalRadius y :=
        continuous_norm.comp (continuous_pi fun i => (EuclideanSpace.proj i).continuous)
      have hb : Bornology.IsBounded {y : Space d | cubicalRadius y ≤ P.ρ₂} := by
        rw [Metric.isBounded_iff_subset_closedBall (0 : Space d)]
        refine ⟨Real.sqrt d * P.ρ₂, fun y hy => ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have hy' : cubicalRadius y ≤ P.ρ₂ := hy
        rw [EuclideanSpace.norm_eq]
        have hsq : ∀ i, ‖y i‖ ^ 2 ≤ P.ρ₂ ^ 2 := fun i => by
          have h1 : ‖y i‖ ≤ cubicalRadius y := norm_le_pi_norm (fun i : Fin d => y i) i
          have h0 : 0 ≤ ‖y i‖ := norm_nonneg _
          nlinarith
        have hρ : 0 ≤ P.ρ₂ := by linarith [P.one_lt, P.lt_inner, P.inner_lt, P.inner_lt']
        calc Real.sqrt (∑ i, ‖y i‖ ^ 2) ≤ Real.sqrt (∑ _i : Fin d, P.ρ₂ ^ 2) :=
              Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => hsq i)
          _ = Real.sqrt d * P.ρ₂ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hρ]
      exact Metric.isCompact_of_isClosed_isBounded (isClosed_le hc continuous_const) hb
    have hcs : HasCompactSupport P.prof := HasCompactSupport.intro hK fun y hy => by
      by_contra hne
      exact hy (P.supp y hne).2
    obtain ⟨M, hM⟩ := P.cont.bounded_above_of_compact_support hcs
    exact ⟨M, fun y => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM y)⟩
  choose M hM using fun κ => hone (Fam κ)
  refine ⟨∑ κ, |M κ|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun κ y => ?_⟩
  exact (hM κ y).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun κ => |M κ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ κ)))

/-- **Probe (tie)**: for a family bounded by `M`, `aD := e^{−ξM}·aX/C` is positive and satisfies
the bundle's tie `∀ κ y, aD·C ≤ e^{−ξ·(Fam κ).prof y}·aX` (QAUDIT-9 §G2.4, R5′'s quantile `aX`). -/
theorem t21r5r4f_tie_of_bound {d nF : ℕ} (Fam : Fin nF → T21R5ProfileShape d) {ξ C aX M : ℝ}
    (hξ : 0 ≤ ξ) (hC : 0 < C) (haX : 0 < aX) (hM : ∀ κ y, (Fam κ).prof y ≤ M) :
    0 < Real.exp (-(ξ * M)) * aX / C ∧
      ∀ κ y, Real.exp (-(ξ * M)) * aX / C * C ≤ Real.exp (-(ξ * (Fam κ).prof y)) * aX :=
  ⟨by positivity, fun κ => t21r5r4_tie_of_bound (Fam κ) hξ hC haX.le (hM κ)⟩

/-- **The tie is satisfiable for every family** (`t21r5r4f_family_bounded` +
`t21r5r4f_tie_of_bound`). -/
theorem t21r5r4f_exists_tie {d nF : ℕ} (Fam : Fin nF → T21R5ProfileShape d) {ξ C aX : ℝ}
    (hξ : 0 ≤ ξ) (hC : 0 < C) (haX : 0 < aX) :
    ∃ aD : ℝ, 0 < aD ∧ ∀ κ y, aD * C ≤ Real.exp (-(ξ * (Fam κ).prof y)) * aX := by
  obtain ⟨M, -, hM⟩ := t21r5r4f_family_bounded Fam
  exact ⟨_, (t21r5r4f_tie_of_bound Fam hξ hC haX hM).1, (t21r5r4f_tie_of_bound Fam hξ hC haX hM).2⟩

/-! ### The common outer radius -/

/-- A profile shape with its outer radius widened to `ρ ∈ [ρ₂, 4)` (same profile). -/
def T21R5ProfileShape.widenOuter {d : ℕ} (P : T21R5ProfileShape d) (ρ : ℝ) (hρ : P.ρ₂ ≤ ρ)
    (h4 : ρ < 4) : T21R5ProfileShape d :=
  { P with
    ρ₂ := ρ
    inner_lt' := P.inner_lt'.trans_le hρ
    lt_four := h4
    supp := fun y hy => ⟨(P.supp y hy).1, (P.supp y hy).2.trans hρ⟩ }

/-- **Probe (common outer radius)**: every finite family has a widened copy with the same profiles
and a common outer radius `ρS < 4` that is the largest of the family's outer radii. -/
theorem t21r5r4f_family_common {d nF : ℕ} (Fam : Fin nF → T21R5ProfileShape d) :
    ∃ (Fam' : Fin nF → T21R5ProfileShape d) (ρS : ℝ), (∀ κ, (Fam' κ).prof = (Fam κ).prof) ∧
      (∀ κ, (Fam' κ).ρ₂ = ρS) ∧ ρS < 4 ∧ ∀ κ, (Fam κ).ρ₂ ≤ ρS := by
  rcases isEmpty_or_nonempty (Fin nF) with h | h
  · exact ⟨Fam, 0, fun _ => rfl, fun κ => isEmptyElim κ, by norm_num, fun κ => isEmptyElim κ⟩
  · obtain ⟨κ₀, -, hκ₀⟩ := Finset.exists_max_image Finset.univ (fun κ => (Fam κ).ρ₂)
      Finset.univ_nonempty
    exact ⟨fun κ => (Fam κ).widenOuter (Fam κ₀).ρ₂ (hκ₀ κ (Finset.mem_univ _)) (Fam κ₀).lt_four,
      (Fam κ₀).ρ₂, fun _ => rfl, fun _ => rfl, (Fam κ₀).lt_four,
      fun κ => hκ₀ κ (Finset.mem_univ _)⟩

/-- The certificate depends on a member only through its profile: widening keeps the
construction implication. -/
theorem t21r5r4f_constructionImplies_widen {p : Parameters} {Ecan Dcomp : Rule p} {nF : ℕ}
    {Fam Fam' : Fin nF → T21R5ProfileShape p.d} (hprof : ∀ κ, (Fam' κ).prof = (Fam κ).prof)
    {Wc : Distribution p.d → Space p.d → ℤ → Prop} {gain c₁ b₀ ε₀ : ℝ}
    (h : T21R5ConstructionImplies p Ecan Dcomp Fam Wc gain c₁ b₀ ε₀) :
    T21R5ConstructionImplies p Ecan Dcomp Fam' Wc gain c₁ b₀ ε₀ := by
  intro g z j hw
  obtain ⟨κ, hκ⟩ := h g z j hw
  refine ⟨κ, ?_⟩
  unfold T21R5MemberCert at hκ ⊢
  rw [hprof κ]
  exact hκ

/-! ### The degenerate family -/

/-- **Probe (`nF = 0`)**: an empty family forces the construction event to be empty. -/
theorem t21r5r4f_not_wc_of_isEmpty {p : Parameters} {Ecan Dcomp : Rule p} {nF : ℕ}
    [IsEmpty (Fin nF)] {Fam : Fin nF → T21R5ProfileShape p.d}
    {Wc : Distribution p.d → Space p.d → ℤ → Prop} {gain c₁ b₀ ε₀ : ℝ}
    (h : T21R5ConstructionImplies p Ecan Dcomp Fam Wc gain c₁ b₀ ε₀) :
    ∀ g z j, ¬ Wc g z j := fun g z j hw => (h g z j hw).elim fun κ _ => isEmptyElim κ

/-! ### Proposition 13.42's output -/

/-- **S20's per-profile output at a label** `(z, r)`, verbatim the body of
`s20_prop1342_atLabels` (`S20/S20Chain.lean:294`) for the profile `f`, threshold `b` and inactive
budget `ε`. -/
def T21R5S20Works (p : Parameters) (Ecan Dcomp : Rule p) (f : S20.PureProfile (s20chO p.d))
    (gain c₁ b ε : ℝ) (g : Distribution p.d) (z : Space p.d) (r : ℝ) (hr : 0 < r) : Prop :=
  S20.InsertionGain (Dcomp g).toExtMetric
      (S20.discount p.ξ.1 f.1 ∘ (s20chAff hr z).toEquiv.symm)
      (fun P' => S20.CodedCrossing (s20chCodes p.d)
        ((s20chAff hr z).toEquiv.symm ∘ P'))
      (s21Unit p r z g * gain) ∧
    S20.LocalChronologicalContract (Ecan g).toExtMetric (Dcomp g).toExtMetric
      (S20.discount p.ξ.1 f.1 ∘ (s20chAff hr z).symm) (f.1 ∘ (s20chAff hr z).symm)
      (s20chAff hr z '' s20chU p.d) (s20chAff hr z '' s20W p.d) c₁
      (s21Unit p r z g * b) (s21Unit p r z g * ε)

/-- **A pure profile on `s20chO` with a plateau bound is a profile shape** (`ρ₁ = 3/2`,
`ρ₂ = 29/10`, plateau `(ρ₁', ρ₂')`, CM bound from smoothness `exists_isCMBounded`). -/
def t21r5r4f_shapeOfPure {d : ℕ} (hd : 1 ≤ d) (f : S20.PureProfile (s20chO d)) {ρ₁' ρ₂' c₀ : ℝ}
    (h1 : 3 / 2 < ρ₁') (h2 : ρ₁' < ρ₂') (h3 : ρ₂' < 29 / 10) (hc₀ : 0 < c₀)
    (hlow : ∀ y, ρ₁' ≤ cubicalRadius y → cubicalRadius y ≤ ρ₂' → c₀ ≤ f.1 y) :
    T21R5ProfileShape d where
  prof := f.1
  ρ₁ := 3 / 2
  ρ₂ := 29 / 10
  ρ₁' := ρ₁'
  ρ₂' := ρ₂'
  c₀ := c₀
  M₁ := Classical.choose (exists_isCMBounded hd f.2.1.1 f.2.1.2.1)
  one_lt := by norm_num
  lt_inner := h1
  inner_lt := h2
  inner_lt' := h3
  lt_four := by norm_num
  c₀_pos := hc₀
  nonneg := f.2.2
  cont := f.2.1.1.continuous
  supp := fun y hy => by
    have hy' : y ∈ s20chO d := f.2.1.2.2 (subset_tsupport _ hy)
    exact ⟨hy'.1.le, hy'.2.le⟩
  lower := hlow
  cm := (Classical.choose_spec (exists_isCMBounded hd f.2.1.1 f.2.1.2.1)).2

/-- **`T21R5MemberCert` is S20's output at `r = 64^j`** (definitional). -/
theorem t21r5r4f_memberCert_iff_works (p : Parameters) (Ecan Dcomp : Rule p) (hd : 1 ≤ p.d)
    (f : S20.PureProfile (s20chO p.d)) {ρ₁' ρ₂' c₀ : ℝ} (h1 : 3 / 2 < ρ₁') (h2 : ρ₁' < ρ₂')
    (h3 : ρ₂' < 29 / 10) (hc₀ : 0 < c₀)
    (hlow : ∀ y, ρ₁' ≤ cubicalRadius y → cubicalRadius y ≤ ρ₂' → c₀ ≤ f.1 y)
    (g : Distribution p.d) (gain c₁ b₀ ε₀ : ℝ) (z : Space p.d) (j : ℤ) :
    T21R5MemberCert p (t21r5r4f_shapeOfPure hd f h1 h2 h3 hc₀ hlow) (Dcomp g).toExtMetric
        (Ecan g).toExtMetric g gain c₁ b₀ ε₀ z j ↔
      T21R5S20Works p Ecan Dcomp f gain c₁ b₀ ε₀ g z ((64 : ℝ) ^ j) (t21r5r4f_pos64 j) :=
  Iff.rfl

/-- **S20's family output gives the bundle's family clause (c)** (ruling Q45, addendum (6)): from
a finite family of pure profiles on `s20chO` with a common plateau bound and, at every label
`(z, 64^j)`, an event `Ev z j` on which some member works (`s20_prop1342_atLabels`'s output at a
prescribed budget `ε₀` and threshold `b₀`), the enumerated family `Fam` (outer radius `29/10`) and
the construction event `Wc g z j := g ∈ Ev z j` satisfy `T21R5ConstructionImplies`. -/
theorem t21r5r4f_construction_of_family (p : Parameters) (Ecan Dcomp : Rule p) (hd : 1 ≤ p.d)
    (profiles : Finset (S20.PureProfile (s20chO p.d))) {ρ₁' ρ₂' c₀ : ℝ} (h1 : 3 / 2 < ρ₁')
    (h2 : ρ₁' < ρ₂') (h3 : ρ₂' < 29 / 10) (hc₀ : 0 < c₀)
    (hlow : ∀ f ∈ profiles, ∀ y, ρ₁' ≤ cubicalRadius y → cubicalRadius y ≤ ρ₂' → c₀ ≤ f.1 y)
    {gain c₁ b₀ ε₀ : ℝ} (Ev : Space p.d → ℤ → Set (Distribution p.d))
    (hEv : ∀ z j, ∀ g ∈ Ev z j, ∃ f ∈ profiles,
      T21R5S20Works p Ecan Dcomp f gain c₁ b₀ ε₀ g z ((64 : ℝ) ^ j) (t21r5r4f_pos64 j)) :
    ∃ Fam : Fin profiles.card → T21R5ProfileShape p.d,
      (∀ κ, (Fam κ).ρ₂ = 29 / 10) ∧
      T21R5ConstructionImplies p Ecan Dcomp Fam (fun g z j => g ∈ Ev z j) gain c₁ b₀ ε₀ := by
  let conv : profiles → T21R5ProfileShape p.d := fun f =>
    t21r5r4f_shapeOfPure hd f.1 h1 h2 h3 hc₀ (hlow f.1 f.2)
  refine ⟨fun κ => conv (profiles.equivFin.symm κ), fun _ => rfl, fun g z j hg => ?_⟩
  obtain ⟨f, hf, hw⟩ := hEv z j g hg
  refine ⟨profiles.equivFin ⟨f, hf⟩, ?_⟩
  have hκ : profiles.equivFin.symm (profiles.equivFin ⟨f, hf⟩) = ⟨f, hf⟩ :=
    Equiv.symm_apply_apply _ _
  show T21R5MemberCert p (conv (profiles.equivFin.symm (profiles.equivFin ⟨f, hf⟩)))
    (Dcomp g).toExtMetric (Ecan g).toExtMetric g gain c₁ b₀ ε₀ z j
  rw [hκ]
  exact hw

/-- **Probe (the tail's certificate on T3c's working labels)**: T3c's bundle
(`t21r5w2g_certDensityB_bundle`, domain `t21r5w2VB 5`) applies to `Cert := T21R5LabelCertF`
once clauses (a″)–(b) form one local clause with marginal `qab` and the construction event `Wc`
is local with marginal `qc`, `qab + qc ≤ q₀`: the working block of `T21R5R4TailF` (density,
certificate, window, grid, guarded environment) holds for every `ρm > 0` and with any smaller
`εS' ∈ (0, 1/64]` (the zone clauses ask `εS` small). -/
theorem t21r5r4f_workBlock_of_local (p : Parameters) {Ecan Dcomp : Rule p}
    (hcanE : Canonical p Ecan) (hE : Strong p Ecan) {C : ℝ} (hC : 0 < C) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∃ κ lam a : ℝ, 0 < κ ∧ 1 < lam ∧ 0 < a ∧
      ∀ (ρS ρX aX εA qR Hr : ℝ) (Rsh : ℕ → ℝ) (Wc : Distribution p.d → Space p.d → ℤ → Prop)
        (qab qc : ℝ),
      T21R5W2LocalClause p 5 (fun g z j => T21R5LabelCertF p ρS ρX (fun _ _ _ => True)
        (Dcomp g).toExtMetric (Ecan g).toExtMetric g aX εA qR Hr Rsh z j) qab →
      T21R5W2LocalClause p 5 Wc qc → qab + qc ≤ q₀ →
      ∀ ρm : ℝ, 0 < ρm → ∀ εS' : ℝ, 0 < εS' →
      ∃ (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Jf : ℝ → Set ℤ),
        0 < εS' ∧ T21R5DenseWorkingAt (normLGFLaw p.d) Work G 1 ∧
        (∀ g z j, Work g z j → T21R5LabelCertF p ρS ρX Wc (Dcomp g).toExtMetric
          (Ecan g).toExtMetric g aX εA qR Hr Rsh z j) ∧
        (∀ ε : ℝ, 0 < ε → ε < 1 / 64 → Jf ε ⊆ HigherDimLQGMetric.scaleWin ε 1 ∧ Jf ε ⊆ G ∧
          (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε 1).ncard < (Jf ε).ncard) ∧
        (∀ g z j, Work g z j → z ∈ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image
          (gridPoint ((64 : ℝ) ^ j / 4))) ∧
        (∀ ηU : ℝ, 0 < ηU → ∃ εU : ℝ, 0 < εU ∧ ∀ ε ∈ Ioo 0 εU, normLGFLaw p.d
          {g | ¬ S21UpperEnvG p (Ecan g).toExtMetric g (Work g) C κ lam a ρm (Jf ε)} ≤
            ENNReal.ofReal ηU) := by
  obtain ⟨q₀, hq₀, κ, lam, a, hκ, hlam, ha, hmain⟩ :=
    t21r5w2g_certDensityB_bundle p hcanE hE hC (B := 5) (by norm_num)
  refine ⟨q₀, hq₀, κ, lam, a, hκ, hlam, ha, fun ρS ρX aX εA qR Hr Rsh Wc qab qc hab hc hq ρm hρm
    εS' hεS' => ?_⟩
  obtain ⟨Work, G, Jf, -, -, hdense, hcert, hJf, hgrid, henv⟩ :=
    hmain _ _ (hab.and hc) hq
      (fun g z j => T21R5LabelCertF p ρS ρX Wc (Dcomp g).toExtMetric (Ecan g).toExtMetric g aX
        εA qR Hr Rsh z j)
      (fun g z j _ hw => ⟨hw.1.1, hw.1.2.1, hw.2⟩) ρm hρm
  exact ⟨Work, G, Jf, hεS', hdense, hcert, hJf, hgrid, henv⟩

/-! ### R5′'s capped events are measurable -/

/-- **Probe (`hEv` for R5′)**: for data tied to the rules (`T21R5SbTied`), T4b2's measurability of
`N ∪ event'` (`t21r5r4_eventN'_nullMeasurable_of`, any annulus `(ρ₁, ρ₂)`, so in particular R5′'s gap
annulus `(ρS, ρX)`) extends to `N ∪ eventCap`: the cap `{D_{G−f_Z}[K](K₁,K₂) ≤ A_H·S}` is a Borel
set of the field (`t21r5sb_measurable_setDists`). Applied per `(ε, e, (b, κ))` as in
`t21r5r4_hEv_holds`, this gives the R4F bundle's `hEv`. -/
theorem t21r5r4f_eventCapN_nullMeasurable_of {p : Parameters} (Ecan Dcomp : Rule p)
    (hEs : Strong p Ecan) (hDs : Strong p Dcomp) {V₁ V₂ U₁ U₂ : Set (Space p.d)}
    (hV₁ : IsCompact V₁) (hV₂ : IsCompact V₂) (hU₁ : IsCompact U₁) (hU₂ : IsCompact U₂)
    (e : (Fin p.d → ℚ) × (Fin p.d → ℚ)) (η : ℝ) (X : T21R5cFieldData p.d)
    (hX : T21R5Sb.T21R5SbTied p Ecan Dcomp V₁ V₂ U₁ U₂ e η X) (C c₁ b₀ q κ cR εA qR Hr : ℝ)
    (Rsh : Space p.d → ℕ → ℝ) (rad : Space p.d → ℝ) (ρ₁ ρ₂ aD AH : ℝ) (Z : Finset (Space p.d))
    (μ : Measure (DistRd p.d)) [IsFiniteMeasure μ] (hN : μ X.N = 0)
    (hR : ∀ j ∈ Z, ∃ (K : ℕ → Set (Space p.d)) (B : Set (Space p.d)),
      T21R5R4Meas.IsExh (X.R j) K ∧ IsCompact B ∧ X.R j ⊆ B)
    (hshell : (∃ c, ∀ x ∈ Z, X.col x = c) →
      NullMeasurableSet (T21R5R4Meas.t21r5r4ShellEv X εA qR Hr Rsh Z) μ)
    (hpath : (∃ c, ∀ x ∈ Z, X.col x = c) →
      NullMeasurableSet (T21R5R4Meas.t21r5r4PathEv X c₁ b₀ q κ Z) μ) :
    NullMeasurableSet (X.N ∪ X.eventCap C c₁ b₀ q κ cR εA qR Hr Rsh rad ρ₁ ρ₂ aD AH Z) μ := by
  have h1 := T21R5R4Meas.t21r5r4_eventN'_nullMeasurable_of Ecan Dcomp hEs hDs hV₁ hV₂ hU₁ hU₂ e
    η X hX C c₁ b₀ q κ cR εA qR Hr Rsh rad ρ₁ ρ₂ aD Z μ hN hR hshell hpath
  have hS : Measurable X.Sf := by
    have : X.Sf = s21Unit p 1 0 := funext hX.2.2.2.2.2.1
    rw [this]
    exact s21Unit_measurable p 1 0
  have hcap : MeasurableSet
      {G | s21SetDist (X.Dz Z G) X.K (X.K₁f G) (X.K₂f G) ≤ ENNReal.ofReal (AH * X.Sf G)} :=
    measurableSet_le (T21R5Sb.t21r5sb_measurable_setDists Ecan Dcomp hEs hDs hV₁ hV₂ hU₁ hU₂ e
      η X hX Z).2.2 (ENNReal.measurable_ofReal.comp (measurable_const.mul hS))
  unfold T21R5cFieldData.eventCap
  rw [Set.union_inter_distrib_left]
  exact h1.inter ((NullMeasurableSet.of_null hN).union hcap.nullMeasurableSet)

end PositiveQMetric

#print axioms PositiveQMetric.t21r5r4f_binData_subset_zone
#print axioms PositiveQMetric.t21r5r4f_family_bounded
#print axioms PositiveQMetric.t21r5r4f_tie_of_bound
#print axioms PositiveQMetric.t21r5r4f_exists_tie
#print axioms PositiveQMetric.t21r5r4f_family_common
#print axioms PositiveQMetric.t21r5r4f_constructionImplies_widen
#print axioms PositiveQMetric.t21r5r4f_not_wc_of_isEmpty
#print axioms PositiveQMetric.t21r5r4f_memberCert_iff_works
#print axioms PositiveQMetric.t21r5r4f_construction_of_family
#print axioms PositiveQMetric.t21r5r4f_workBlock_of_local
#print axioms PositiveQMetric.t21r5r4f_eventCapN_nullMeasurable_of
