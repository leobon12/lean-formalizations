import PositiveQMetric.S21.F3TailInsertion

/-!
# F3-Tail (4/6): the multi-label gain (SV-21.10) for the provider's step data

`f3t_insertionCore_of_fresh`: `F3TailFreshInput p → F3TailInsertionCore p`. The gain conjunct of
`T21R5cSubsetRest'`, `L_I ≤ L − gain·|I|·q·S`, is proved from the bin data `T21R5SaBinDataM` and the
members' insertion gains (`T21R5MemberCert`, first clause):

* every label `j ∈ I` lies in the zone (`f3t_binData_subset_zone`), is visited by the bin data's
  unit-speed constrained geodesic `Q` within `64^k/2` (its good time) and `Q(L) ∈ K₂` lies outside
  its working ball;
* `Q` therefore has an outward crossing `[α_j, β_j]` of the label's plateau
  `{17/10 ≤ ‖·−j‖_∞/64^k ≤ 23/10}` (`s20_up_crossing`), which read in the label's chart is a confined
  baseline crossing (`s20chCodes`), so the member's `InsertionGain` saves `s_j·gain` on it
  (`f3t_label_crossing`; the weights agree: `s21DiscountWeight ξ f {j} = discount ξ prof ∘ A_j⁻¹`);
* the crossings of distinct labels of one colour lie in disjoint working balls
  (`t21r5cGridCol_disjoint`), so they are disjoint and avoid the other labels' supports;
  `s21_insertion_gain` gives `L_I ≤ L − Σ_j s_j·gain`, and `s_j ≥ q·S` (`t21r5r4_unit_ge_of_bin`).

The other conjunct of the core, SV-21.11 (the fresh contacts, `F3TailFreshInput`), is proved in
`F3TailFresh` (`f3t_freshInput_holds`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S19 LQGMetric.MetricGeometry

/-! ### Geometry of one label -/

/-- The inverse of a label's affine chart `x ↦ z + r•x`. -/
theorem f3t_aff_symm {d : ℕ} {r : ℝ} (hr : 0 < r) (z x : Space d) :
    (s20chAff hr z).symm x = r⁻¹ • (x - z) := by
  have h := (s20chAff hr z).apply_symm_apply x
  rw [s20chAff_apply] at h
  have hy : r • (s20chAff hr z).symm x = x - z := by
    rw [eq_sub_iff_add_eq, add_comm]; exact h
  rw [← hy, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

theorem f3t_rad_aff_symm {d : ℕ} {r : ℝ} (hr : 0 < r) (z x : Space d) :
    s20Rad ((s20chAff hr z).symm x) = r⁻¹ * cubicalRadius (x - z) := by
  rw [f3t_aff_symm]
  show cubicalRadius (r⁻¹ • (x - z)) = _
  rw [cubicalRadius_smul, abs_of_pos (inv_pos.mpr hr)]

/-- **Working balls of one colour are disjoint** (the grid colouring with `m = 31`). -/
theorem f3t_ball_disjoint {d : ℕ} (b : ℕ × ℤ) {i j : Space d}
    (hi : i ∈ s21BinUniverse d b) (hj : j ∈ s21BinUniverse d b)
    (hcol : t21r5cGridCol d 31 ((64 : ℝ) ^ b.2 / 4) i = t21r5cGridCol d 31 ((64 : ℝ) ^ b.2 / 4) j)
    (hij : i ≠ j) {y : Space d} (hyi : cubicalRadius (y - i) < 4 * (64 : ℝ) ^ b.2)
    (hyj : cubicalRadius (y - j) < 4 * (64 : ℝ) ^ b.2) : False := by
  set R : Space d → Set (Space d) := fun x => {y | cubicalRadius (y - x) < 4 * (64 : ℝ) ^ b.2}
  have hu4 : (0 : ℝ) < (64 : ℝ) ^ b.2 / 4 := by positivity
  have hpd := t21r5cGridCol_disjoint (d := d) 31 hu4 (⌈4 / ((64 : ℝ) ^ b.2 / 4)⌉₊ + 1) R
    (fun x _ y hy l => f3t_ball_near b.2 x y hy l) (t21r5cGridCol d 31 ((64 : ℝ) ^ b.2 / 4) j)
  have hi' : i ∈ (↑(((gridIndex d (⌈4 / ((64 : ℝ) ^ b.2 / 4)⌉₊ + 1)).image
      (gridPoint ((64 : ℝ) ^ b.2 / 4))).filter fun x =>
        t21r5cGridCol d 31 ((64 : ℝ) ^ b.2 / 4) x =
          t21r5cGridCol d 31 ((64 : ℝ) ^ b.2 / 4) j) : Set (Space d)) := by
    simp only [Finset.coe_filter]
    exact ⟨hi, hcol⟩
  have hj' : j ∈ (↑(((gridIndex d (⌈4 / ((64 : ℝ) ^ b.2 / 4)⌉₊ + 1)).image
      (gridPoint ((64 : ℝ) ^ b.2 / 4))).filter fun x =>
        t21r5cGridCol d 31 ((64 : ℝ) ^ b.2 / 4) x =
          t21r5cGridCol d 31 ((64 : ℝ) ^ b.2 / 4) j) : Set (Space d)) := by
    simp only [Finset.coe_filter]
    exact ⟨hj, rfl⟩
  exact Set.disjoint_left.mp (hpd hi' hj' hij) hyi hyj

open Classical in
/-- **The zone** (`t21r5r4f_binData_subset_zone` with the non-strict margins `9ε ≤ 2(r₁−γ₁)`,
`9ε ≤ 2(γ₂−r₂)`). -/
theorem f3t_binData_subset_zone {p : Parameters} {D E : ExtMetric (Space p.d)}
    {g : Distribution p.d} {Work : Space p.d → ℤ → Prop} {C η δ ℓ₀ AH ρ r₁ r₂ : ℝ} {J : Set ℤ}
    {V₁ V₂ U₁ U₂ : Set (Space p.d)} {e : (Fin p.d → ℚ) × (Fin p.d → ℚ)}
    {B₀ θ₀ ε γ₁ γ₂ : ℝ} {b : ℕ × ℤ} {V : Finset (Space p.d)}
    (hε : 0 < ε) (hz₁ : 9 * ε ≤ 2 * (r₁ - γ₁)) (hz₂ : 9 * ε ≤ 2 * (γ₂ - r₂))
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

open Classical in
/-- **One label's crossing and its saving.** If a unit-speed curve `P` on `[0, L]` (Euclidean
continuous) comes within `64^k/2` of a zone label `j` and ends outside its working ball, it has an
outward crossing `[α, β]` of the label's plateau, and the member's insertion gain saves `s` on it:
`D.weightedLen (w_{j}) P α β + s ≤ β − α`. -/
theorem f3t_label_crossing {p : Parameters} {nF : ℕ} (Fam : Fin nF → T21R5ProfileShape p.d)
    {γ₁ γ₂ : ℝ} (b : (ℕ × ℤ) × Fin nF) (D : ExtMetric (Space p.d)) (P : ℝ → Space p.d) {L : ℝ}
    (hunit : HasUnitSpeedOn (D.pt ∘ P) (Icc 0 L)) (hPc : ContinuousOn P (Icc 0 L))
    {j : Space p.d} (hjz : j ∈ t21r5r4Zone p γ₁ γ₂ b.1)
    (hvisit : ∃ t ∈ Icc (0 : ℝ) L, cubicalRadius (P t - j) < (64 : ℝ) ^ b.1.2 / 2)
    (hend : 4 * (64 : ℝ) ^ b.1.2 ≤ cubicalRadius (P L - j)) {s : ℝ}
    (hgain : S20.InsertionGain D
      (S20.discount p.ξ.1 (Fam b.2).prof ∘ (s20chAff (t21r5r4f_pos64 b.1.2) j).toEquiv.symm)
      (fun P' => S20.CodedCrossing (s20chCodes p.d)
        ((s20chAff (t21r5r4f_pos64 b.1.2) j).toEquiv.symm ∘ P')) s) :
    ∃ α β : ℝ, 0 ≤ α ∧ α < β ∧ β ≤ L ∧
      (∀ t ∈ Icc α β, 17 / 10 * (64 : ℝ) ^ b.1.2 ≤ cubicalRadius (P t - j) ∧
        cubicalRadius (P t - j) ≤ 23 / 10 * (64 : ℝ) ^ b.1.2) ∧
      D.weightedLen (s21DiscountWeight p.ξ.1 (f3tF p Fam γ₁ γ₂ b) {j}) P α β +
        ENNReal.ofReal s ≤ ENNReal.ofReal (β - α) := by
  obtain ⟨t₀, ht₀, hvis⟩ := hvisit
  have hr : (0 : ℝ) < (64 : ℝ) ^ b.1.2 := t21r5r4f_pos64 b.1.2
  set r : ℝ := (64 : ℝ) ^ b.1.2 with hrdef
  set A := s20chAff (t21r5r4f_pos64 b.1.2) j with hA
  have hφ : ∀ t, s20Rad (A.symm (P t)) = r⁻¹ * cubicalRadius (P t - j) := fun t =>
    f3t_rad_aff_symm _ j (P t)
  have hφc : ContinuousOn (fun t => s20Rad (A.symm (P t))) (Icc t₀ L) :=
    (continuous_s20Rad p.d).comp_continuousOn
      (A.symm.continuous.comp_continuousOn (hPc.mono (Icc_subset_Icc ht₀.1 le_rfl)))
  have hφ0 : s20Rad (A.symm (P t₀)) ≤ 17 / 10 := by
    rw [hφ, inv_mul_le_iff₀ hr]; linarith
  have hφL : 23 / 10 ≤ s20Rad (A.symm (P L)) := by
    rw [hφ, le_inv_mul_iff₀ hr]; nlinarith
  obtain ⟨α, β, hα, hαβ, hβ, hφα, hφβ, hbet⟩ :=
    s20_up_crossing ht₀.2 hφc (by norm_num : (17 / 10 : ℝ) < 23 / 10) hφ0 hφL
  have hα0 : 0 ≤ α := ht₀.1.trans hα
  have hαβ' : α ≤ β := hαβ.le
  have hbet' : ∀ t ∈ Icc α β, 17 / 10 * r ≤ cubicalRadius (P t - j) ∧
      cubicalRadius (P t - j) ≤ 23 / 10 * r := by
    intro t ht
    obtain ⟨h1, h2⟩ := hbet t ht
    rw [hφ, le_inv_mul_iff₀ hr] at h1
    rw [hφ, inv_mul_le_iff₀ hr] at h2
    constructor <;> linarith
  -- the crossing read in the label's chart is a confined baseline crossing
  set P'' : ℝ → Space p.d := fun u => P (α + u * (β - α)) with hP''
  have hmaps : ∀ u : unitInterval, α + (u : ℝ) * (β - α) ∈ Icc (0 : ℝ) L := by
    intro u
    have h0 := u.2.1
    have h1 := u.2.2
    constructor <;> nlinarith
  have hmapsαβ : ∀ u ∈ Icc (0 : ℝ) 1, α + u * (β - α) ∈ Icc α β := by
    intro u hu
    constructor <;> nlinarith [hu.1, hu.2]
  have hcc : S20.CodedCrossing (s20chCodes p.d) (A.toEquiv.symm ∘ P'') := by
    let γc : C(unitInterval, Space p.d) :=
      ⟨fun u => A.symm (P (α + (u : ℝ) * (β - α))),
        A.symm.continuous.comp (hPc.comp_continuous (by fun_prop) hmaps)⟩
    refine ⟨γc, ⟨fun u => ?_, ?_, ?_⟩, fun u hu => ?_⟩
    · exact hbet _ (hmapsαβ u ⟨u.2.1, u.2.2⟩)
    · show s20Rad (A.symm (P (α + ((0 : unitInterval) : ℝ) * (β - α)))) = 17 / 10
      simp only [Set.Icc.coe_zero, zero_mul, add_zero]
      exact hφα
    · show s20Rad (A.symm (P (α + ((1 : unitInterval) : ℝ) * (β - α)))) = 23 / 10
      simp only [Set.Icc.coe_one, one_mul, add_sub_cancel]
      exact hφβ
    · simp only [Function.comp, IccExtend_of_mem _ _ hu, Homeomorph.coe_symm_toEquiv]
      rfl
  -- lengths and weighted lengths are invariant under the affine reparametrization
  have hlenP : D.len P α β = ENNReal.ofReal (β - α) :=
    curveLength_of_hasUnitSpeedOn hunit ⟨hα0, hαβ'.trans hβ⟩ ⟨hα0.trans hαβ', hβ⟩
  have hlen'' : D.len P'' 0 1 = D.len P α β := by
    unfold ExtMetric.len
    have h := curveLength_comp_of_continuousOn_monotoneOn (D.pt ∘ P)
      (φ := fun u => α + u * (β - α)) zero_le_one (by fun_prop)
      (fun x _ y _ hxy => by simp only; nlinarith [sub_nonneg.2 hαβ'])
    simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at h
    exact h
  have hw : s21DiscountWeight p.ξ.1 (f3tF p Fam γ₁ γ₂ b) {j} =
      S20.discount p.ξ.1 (Fam b.2).prof ∘ A.toEquiv.symm := by
    funext x
    simp only [s21DiscountWeight, Finset.sum_singleton, S20.discount, Function.comp,
      f3tF, hjz, ↓reduceIte, T21R5ProfileShape.atLabel, Homeomorph.coe_symm_toEquiv]
    rw [f3t_aff_symm, neg_mul]
  have hwl'' : D.weightedLen (s21DiscountWeight p.ξ.1 (f3tF p Fam γ₁ γ₂ b) {j}) P'' 0 1 =
      D.weightedLen (s21DiscountWeight p.ξ.1 (f3tF p Fam γ₁ γ₂ b) {j}) P α β := by
    unfold ExtMetric.weightedLen
    exact weightedLength_affine (P := D.pt ∘ P) hαβ'
  have hg := hgain P'' hcc (by rw [hlen'', hlenP]; exact ENNReal.ofReal_lt_top)
  rw [hlen'', hlenP, ← hw, hwl''] at hg
  exact ⟨α, β, hα0, hαβ, hβ, hbet', hg⟩

/-! ### The gain -/

open Classical in
/-- **SV-21.10 along a curve** (deterministic): a unit-speed constrained curve from `K₁` to `K₂`
of length `L` that visits every label of a monochromatic set `I` of zone labels within `64^k/2`
and ends outside their working balls, with the members' insertion gains `s_j`, has
`L_I ≤ L − Σ_{j∈I} s_j`. -/
theorem f3t_gain_along {p : Parameters} {nF : ℕ} (Fam : Fin nF → T21R5ProfileShape p.d)
    {γ₁ γ₂ : ℝ} (b : (ℕ × ℤ) × Fin nF) (D : ExtMetric (Space p.d)) (K K₁ K₂ : Set (Space p.d))
    (P : ℝ → Space p.d) {L : ℝ} (hP : D.IsCurve P 0 L)
    (hunit : HasUnitSpeedOn (D.pt ∘ P) (Icc 0 L)) (hPc : ContinuousOn P (Icc 0 L))
    (hK : MapsTo P (Icc 0 L) K) (h0 : P 0 ∈ K₁) (hL : P L ∈ K₂)
    (I : Finset (Space p.d)) (hIU : I ⊆ s21BinUniverse p.d b.1)
    (hIz : I ⊆ t21r5r4Zone p γ₁ γ₂ b.1)
    (hcol : ∃ c, ∀ x ∈ I, t21r5cGridCol p.d 31 ((64 : ℝ) ^ b.1.2 / 4) x = c)
    (hvisit : ∀ j ∈ I, ∃ t ∈ Icc (0 : ℝ) L, cubicalRadius (P t - j) < (64 : ℝ) ^ b.1.2 / 2)
    (hend : ∀ j ∈ I, 4 * (64 : ℝ) ^ b.1.2 ≤ cubicalRadius (P L - j))
    (s : Space p.d → ℝ) (hs : ∀ j ∈ I, 0 ≤ s j)
    (hgain : ∀ j ∈ I, S20.InsertionGain D
      (S20.discount p.ξ.1 (Fam b.2).prof ∘ (s20chAff (t21r5r4f_pos64 b.1.2) j).toEquiv.symm)
      (fun P' => S20.CodedCrossing (s20chCodes p.d)
        ((s20chAff (t21r5r4f_pos64 b.1.2) j).toEquiv.symm ∘ P')) (s j)) :
    s21DiscountedDist D p.ξ.1 (f3tF p Fam γ₁ γ₂ b) K K₁ K₂ I ≤
      ENNReal.ofReal (L - ∑ j ∈ I, s j) := by
  have hr : (0 : ℝ) < (64 : ℝ) ^ b.1.2 := t21r5r4f_pos64 b.1.2
  have hξ : 0 ≤ p.ξ.1 := p.ξ.2.le
  have hf0 : ∀ i x, 0 ≤ f3tF p Fam γ₁ γ₂ b i x := by
    intro i x; unfold f3tF; split_ifs
    · exact (Fam b.2).nonneg _
    · exact le_rfl
  have hcross : ∀ j ∈ I, ∃ α β : ℝ, 0 ≤ α ∧ α < β ∧ β ≤ L ∧
      (∀ t ∈ Icc α β, 17 / 10 * (64 : ℝ) ^ b.1.2 ≤ cubicalRadius (P t - j) ∧
        cubicalRadius (P t - j) ≤ 23 / 10 * (64 : ℝ) ^ b.1.2) ∧
      D.weightedLen (s21DiscountWeight p.ξ.1 (f3tF p Fam γ₁ γ₂ b) {j}) P α β +
        ENNReal.ofReal (s j) ≤ ENNReal.ofReal (β - α) := fun j hj =>
    f3t_label_crossing Fam b D P hunit hPc (hIz hj) (hvisit j hj) (hend j hj) (hgain j hj)
  choose! α β hα0 hαβ hβL hbet hsave using hcross
  obtain ⟨c, hc⟩ := hcol
  -- points of two crossings of distinct labels cannot coincide
  have hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ y : Space p.d,
      cubicalRadius (y - i) < 4 * (64 : ℝ) ^ b.1.2 →
      cubicalRadius (y - j) < 4 * (64 : ℝ) ^ b.1.2 → False := by
    intro i hi j hj hij y hyi hyj
    exact f3t_ball_disjoint b.1 (hIU hi) (hIU hj) ((hc i hi).trans (hc j hj).symm) hij hyi hyj
  have hin4 : ∀ i ∈ I, ∀ t ∈ Icc (α i) (β i), cubicalRadius (P t - i) < 4 * (64 : ℝ) ^ b.1.2 :=
    fun i hi t ht => lt_of_le_of_lt (hbet i hi t ht).2 (by nlinarith)
  refine s21_insertion_gain D hξ hf0 K K₁ K₂ P hP hunit hK h0 hL I α β s
    (fun i hi => ⟨hα0 i hi, hαβ i hi, hβL i hi⟩) ?_ ?_ ?_ ?_
  · -- disjoint crossings
    intro i hi j hj hij
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    set t := max (α i) (α j)
    have hti : t ∈ Icc (α i) (β i) :=
      ⟨le_max_left _ _, max_le (hαβ i hi).le hcon.1.le⟩
    have htj : t ∈ Icc (α j) (β j) :=
      ⟨le_max_right _ _, max_le hcon.2.le (hαβ j hj).le⟩
    exact hsep i hi j hj hij (P t) (hin4 i hi t hti) (hin4 j hj t htj)
  · -- the other labels' profiles vanish on a crossing
    intro i hi j hj hji t ht
    by_contra hne
    obtain ⟨-, -, h2⟩ := f3tF_ne_zero hne
    have hj4 : cubicalRadius (P t - j) < 4 * (64 : ℝ) ^ b.1.2 :=
      h2.trans_lt (mul_lt_mul_of_pos_right (Fam b.2).lt_four hr)
    exact hsep i hi j hj (Ne.symm hji) (P t) (hin4 i hi t ht) hj4
  · -- the saving is at most the crossing's length
    intro i hi
    have h := le_add_self.trans (hsave i hi)
    exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (hαβ i hi).le)).mp h
  · -- the saving on each crossing
    intro i hi
    rw [ENNReal.ofReal_sub _ (hs i hi)]
    exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top (hsave i hi)

/-- **Positivity of the discounted distances** (deterministic): with profiles in `[0, M]` and a
positive set distance, every `L_Z` is positive. -/
theorem f3t_discountedDist_pos {X ι : Type*} (D : ExtMetric X) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (f : ι → X → ℝ) {M : ℝ} (hfM : ∀ i x, f i x ≤ M) (K K₁ K₂ : Set X) (Z : Finset ι)
    (hpos : 0 < s21SetDist D K K₁ K₂) : 0 < s21DiscountedDist D ξ f K K₁ K₂ Z := by
  have hm : 0 < Real.exp (-(ξ * (Z.card * M))) := Real.exp_pos _
  have hw : ∀ x, Real.exp (-(ξ * (Z.card * M))) ≤ s21DiscountWeight ξ f Z x := by
    intro x
    unfold s21DiscountWeight
    apply Real.exp_le_exp.mpr
    have hsum : ∑ i ∈ Z, f i x ≤ Z.card * M := by
      calc ∑ i ∈ Z, f i x ≤ ∑ _i ∈ Z, M := Finset.sum_le_sum fun i _ => hfM i x
        _ = Z.card * M := by rw [Finset.sum_const, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_left hsum hξ
    linarith
  exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hm).ne' hpos.ne')
    (f3t_discountedDist_ge D ξ f K K₁ K₂ Z hm hw)

open Classical in
/-- **SV-21.10 for the provider's step data** (the gain conjunct of `T21R5cSubsetRest'`): from the
bin data and the members' certificates, `L_I ≤ L − gain·|I|·q·S` with `q = 2^{-n}`. -/
theorem f3t_gain_of_binData (p : Parameters) (Ecan Dcomp : Rule p) {C β₁ β₁' β₂ β₂' γ₁ γ₂ a₁ b₁
    a₂ b₂ : ℝ} {nF : ℕ} (Fam : Fin nF → T21R5ProfileShape p.d)
    {gain c₁ b₀ ε₀ AH ℓ₀ ρm r₁ r₂ ε B₀ θ₀ : ℝ} {Work : Distribution p.d → Space p.d → ℤ → Prop}
    {Jf : ℝ → Set ℤ} {e : (Fin p.d → ℚ) × (Fin p.d → ℚ)} {b : (ℕ × ℤ) × Fin nF}
    {g : Distribution p.d}
    (hγa : γ₂ ≤ a₂) (ha₂β : a₂ < β₂) (hgain : 0 < gain) (hℓ₀ : 0 < ℓ₀) (hε : 0 < ε)
    (hz₁ : 9 * ε ≤ 2 * (r₁ - γ₁)) (hz₂ : 9 * ε ≤ 2 * (γ₂ - r₂))
    (hbin : b.1 ∈ s21Bins B₀ θ₀ ε)
    {V V' I : Finset (Space p.d)} (hVU : V ⊆ s21BinUniverse p.d b.1) (hV'V : V' ⊆ V)
    (hbd : T21R5SaBinDataM p (Dcomp g).toExtMetric (Ecan g).toExtMetric g (Work g) C
      (ε ^ (f3tB₀ p + 1) / 16) (ε ^ (f3tB₀ p + 1)) ℓ₀ AH ρm r₁ r₂ (Jf ε)
      (t2attBand p.d β₁ β₁') (t2attBand p.d β₂ β₂') (t2attBand p.d a₁ b₁) (t2attBand p.d a₂ b₂)
      e b.1 V)
    (hmem : ∀ j ∈ V', T21R5MemberCert p (Fam b.2) (Dcomp g).toExtMetric (Ecan g).toExtMetric g
      gain c₁ b₀ ε₀ j b.1.2)
    (hIV' : I ⊆ V') (hcol : ∃ c, ∀ x ∈ I, t21r5cGridCol p.d 31 ((64 : ℝ) ^ b.1.2 / 4) x = c) :
    (s21DiscountedDist (Dcomp g).toExtMetric p.ξ.1 (f3tF p Fam γ₁ γ₂ b) (cappedConstraint 0 1)
        (s21EndpointSet (Ecan g).toExtMetric (t2attBand p.d β₁ β₁') (t2attBand p.d a₁ b₁)
          (HigherDimLFPP.ratPt e.1) (ε ^ (f3tB₀ p + 1) / 16 * s21Unit p 1 0 g))
        (s21EndpointSet (Ecan g).toExtMetric (t2attBand p.d β₂ β₂') (t2attBand p.d a₂ b₂)
          (HigherDimLFPP.ratPt e.2) (ε ^ (f3tB₀ p + 1) / 16 * s21Unit p 1 0 g)) I).toReal ≤
      (s21SetDist (Dcomp g).toExtMetric (cappedConstraint 0 1)
        (s21EndpointSet (Ecan g).toExtMetric (t2attBand p.d β₁ β₁') (t2attBand p.d a₁ b₁)
          (HigherDimLFPP.ratPt e.1) (ε ^ (f3tB₀ p + 1) / 16 * s21Unit p 1 0 g))
        (s21EndpointSet (Ecan g).toExtMetric (t2attBand p.d β₂ β₂') (t2attBand p.d a₂ b₂)
          (HigherDimLFPP.ratPt e.2) (ε ^ (f3tB₀ p + 1) / 16 * s21Unit p 1 0 g))).toReal -
        gain * I.card * (2 : ℝ)⁻¹ ^ b.1.1 * s21Unit p 1 0 g := by
  have hS : 0 < s21Unit p 1 0 g := s21Unit_pos p one_pos 0 g
  have hr : (0 : ℝ) < (64 : ℝ) ^ b.1.2 := t21r5r4f_pos64 b.1.2
  have hξ : 0 ≤ p.ξ.1 := p.ξ.2.le
  have hzone := f3t_binData_subset_zone hε hz₁ hz₂ hbin hVU hbd
  obtain ⟨M, -, hM⟩ := t21r5r4f_family_bounded Fam
  have hfM : ∀ i x, f3tF p Fam γ₁ γ₂ b i x ≤ M := by
    intro i x; unfold f3tF; split_ifs
    · exact hM _ _
    · exact (hM b.2 0).trans' ((Fam b.2).nonneg 0)
  have hbd2 := hbd
  obtain ⟨-, -, -, L, Qp, hLlow, -, hLeq, hQ0, hQL, hgeo, hunit, hcont, F, hF, -, hgood, hVeq⟩ :=
    hbd2
  have hIV : I ⊆ V := hIV'.trans hV'V
  -- each label of `I` is a working label of the bin at scale `b.1.2`
  have hlab : ∀ j ∈ I, ∃ i ∈ F, i.2 = j ∧ i.1 = b.1.2 ∧
      ⌈Real.logb 2 (s21Unit p ((64 : ℝ) ^ b.1.2) j g / s21Unit p 1 0 g)⁻¹⌉₊ = b.1.1 := by
    intro j hj
    have hjV := hIV hj
    rw [hVeq, Finset.mem_image] at hjV
    obtain ⟨i, hiF, rfl⟩ := hjV
    obtain ⟨hiF, hbi⟩ := Finset.mem_filter.mp hiF
    have hi1 : i.1 = b.1.2 := congrArg Prod.snd hbi
    have hin := congrArg Prod.fst hbi
    simp only at hin
    rw [hi1] at hin
    exact ⟨i, hiF, rfl, hi1, hin⟩
  have hvisit : ∀ j ∈ I, ∃ t ∈ Icc (0 : ℝ) L,
      cubicalRadius ((Qp t : Space p.d) - j) < (64 : ℝ) ^ b.1.2 / 2 := by
    intro j hj
    obtain ⟨i, hiF, rfl, hi1, -⟩ := hlab j hj
    obtain ⟨t, ht, -, -, -, -, -, hti⟩ := hgood i hiF
    rw [hi1] at hti
    exact ⟨t, ht, hti⟩
  have hend : ∀ j ∈ I, 4 * (64 : ℝ) ^ b.1.2 ≤ cubicalRadius ((Qp L : Space p.d) - j) := by
    intro j hj
    by_contra hlt
    rw [not_le] at hlt
    have hjz := hzone (hIV hj)
    have h1 := ((Finset.mem_filter.mp hjz).2 _ hlt).2
    have h2 : β₂ ≤ cubicalRadius ((Qp L : Space p.d) - 0) := (hQL.1).1
    linarith
  have halong := f3t_gain_along Fam b (Dcomp g).toExtMetric (cappedConstraint 0 1)
    (s21EndpointSet (Ecan g).toExtMetric (t2attBand p.d β₁ β₁') (t2attBand p.d a₁ b₁)
      (HigherDimLFPP.ratPt e.1) (ε ^ (f3tB₀ p + 1) / 16 * s21Unit p 1 0 g))
    (s21EndpointSet (Ecan g).toExtMetric (t2attBand p.d β₂ β₂') (t2attBand p.d a₂ b₂)
      (HigherDimLFPP.ratPt e.2) (ε ^ (f3tB₀ p + 1) / 16 * s21Unit p 1 0 g))
    (fun t => (Qp t : Space p.d)) hgeo.1 hunit hcont (fun t _ => (Qp t).2) hQ0 hQL I
    (hIV.trans hVU) (hIV.trans hzone) hcol hvisit hend
    (fun j => s21Unit p ((64 : ℝ) ^ b.1.2) j g * gain)
    (fun j _ => mul_nonneg (s21Unit_nonneg p _ j g) hgain.le)
    (fun j hj => (hmem j (hIV' hj)).1)
  -- the set distance is positive, hence so is `L_I`, and `L − Σ s_j > 0`
  have hposSet : 0 < s21SetDist (Dcomp g).toExtMetric (cappedConstraint 0 1)
      (s21EndpointSet (Ecan g).toExtMetric (t2attBand p.d β₁ β₁') (t2attBand p.d a₁ b₁)
        (HigherDimLFPP.ratPt e.1) (ε ^ (f3tB₀ p + 1) / 16 * s21Unit p 1 0 g))
      (s21EndpointSet (Ecan g).toExtMetric (t2attBand p.d β₂ β₂') (t2attBand p.d a₂ b₂)
        (HigherDimLFPP.ratPt e.2) (ε ^ (f3tB₀ p + 1) / 16 * s21Unit p 1 0 g)) := by
    have hL : 0 < L := lt_of_lt_of_le (mul_pos hℓ₀ hS) hLlow
    rw [hLeq] at hL
    exact (ENNReal.toReal_pos_iff.mp hL).1
  have hposI := f3t_discountedDist_pos (Dcomp g).toExtMetric hξ (f3tF p Fam γ₁ γ₂ b) hfM
    (cappedConstraint 0 1) _ _ I hposSet
  have hdiff : 0 ≤ L - ∑ j ∈ I, s21Unit p ((64 : ℝ) ^ b.1.2) j g * gain :=
    (ENNReal.ofReal_pos.mp (lt_of_lt_of_le hposI halong)).le
  have hsum : gain * I.card * (2 : ℝ)⁻¹ ^ b.1.1 * s21Unit p 1 0 g ≤
      ∑ j ∈ I, s21Unit p ((64 : ℝ) ^ b.1.2) j g * gain := by
    calc gain * I.card * (2 : ℝ)⁻¹ ^ b.1.1 * s21Unit p 1 0 g
        = ∑ _j ∈ I, (2 : ℝ)⁻¹ ^ b.1.1 * s21Unit p 1 0 g * gain := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ j ∈ I, s21Unit p ((64 : ℝ) ^ b.1.2) j g * gain := by
          refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ hgain.le
          obtain ⟨-, -, -, -, hn⟩ := hlab j hj
          exact t21r5r4_unit_ge_of_bin (s21Unit_pos p hr j g) hS hn
  rw [← hLeq]
  calc _ ≤ L - ∑ j ∈ I, s21Unit p ((64 : ℝ) ^ b.1.2) j g * gain :=
        ENNReal.toReal_le_of_le_ofReal hdiff halong
    _ ≤ _ := by linarith

/-! ### The bridge -/

/-- **The insertion core from the fresh contacts**: the multi-label gain is proved for the
provider's step data (`f3t_gain_of_binData`), so only SV-21.11 remains. -/
theorem f3t_insertionCore_of_fresh (p : Parameters) (hfresh : F3TailFreshInput p) :
    F3TailInsertionCore p := by
  intro Ecan Dcomp hCan hE hNorm hD C hopt β₁ β₁' β₂ β₂' γ₁ γ₂ a₁ b₁ a₂ b₂ κ lam nF Fam Wc
    ρS ρX gain aX εA cR Hr c₁ b₀ ε₀ AH ℓ₀ ρm r₁ r₂ ε Rsh Work Jf e b
    hβ₁ hβ₁' hβ₁b hb₁γ hγ hγa hβ₂ hβ₂' hβ₂'' ha₁ ha₁β hβ₂b hb₂ hκ hlam hAH haX hεA hcR hcRC hHr
    hc₁ hc₁C hb₀ hgain hCgain hε₀ hε₀C hRsh hRsh' hFamρ hρSR hρSX hρX hcert
    hℓ₀ hρm hr₁ hr₁₂ hr₂ hε hε64 hz₁ hz₂ hε2 hbin
  filter_upwards [hfresh Ecan Dcomp hCan hE hNorm hD C hopt β₁ β₁' β₂ β₂' γ₁ γ₂ a₁ b₁ a₂ b₂ κ lam
      Fam Wc ρS ρX gain aX εA cR Hr c₁ b₀ ε₀ AH ℓ₀ ρm r₁ r₂ ε Rsh Work Jf e b
      hβ₁ hβ₁' hβ₁b hb₁γ hγ hγa hβ₂ hβ₂' hβ₂'' ha₁ ha₁β hβ₂b hb₂ hκ hlam hAH haX hεA hcR hcRC hHr
      hc₁ hc₁C hb₀ hgain hCgain hε₀ hε₀C hRsh hRsh' hFamρ hρSR hρSX hρX hcert
      hℓ₀ hρm hr₁ hr₁₂ hr₂ hε hε64 hz₁ hz₂ hε2 hbin] with g hg
  intro V V' hVU hV'V hbd hmem I hIV' hIne hcol hw
  exact ⟨f3t_gain_of_binData p Ecan Dcomp Fam hγa hβ₂ hgain hℓ₀ hε hz₁ hz₂ hbin hVU hV'V hbd
      hmem hIV' hcol,
    hg V V' hVU hV'V hbd hmem I hIV' hIne hcol hw⟩

end PositiveQMetric

#print axioms PositiveQMetric.f3t_gain_of_binData
#print axioms PositiveQMetric.f3t_insertionCore_of_fresh
