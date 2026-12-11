import PositiveQMetric.S18.AssemblyUnitPath

/-!
# The common path of the shifted family at unit speed, with its active labels and shortcuts

SV-18.20/.21 (Lemma 13.30). At the field `h`, the A.8 selector at the pinned field
`pin h = h + c` gives one constrained geodesic `γ = Sel (pin h)` (extended to `ℝ`); it is the
base path of **every** output of the shifted family (`s18_basePath_shift`).

* `i11_commonPath_speed`: when `D(pin h) = λ·D_h` (a.s. for `PreStrong` rules,
  `i11_pin_metric_ae`) and the constrained distance is finite and the endpoints differ, `γ`
  is a `D_h`-curve in `K` from `x` to `y` with constant speed `L = D_h[K](x, y)`;
* `i11_pin_metric_ae`: the scaling `D(pin h) = e^{−ξ h_1(0)} D_h` almost surely;
* `i11_ledgerActivity_on_commonPath`: the unit-speed common path `P τ = γ (τ / L)` on
  `[0, L]`, and, for every family of outputs whose shifted fields lie in their activity
  events, the active labels (`activeOf Z ⊆ Z`, `n ≤ |activeOf Z|`) and pairwise disjoint
  shortcut intervals of the active labels, each of length `> b·u(h)` with weighted `E`-cost
  at most `c₁ ×` its length for every weight `≤ 1` on the activity region — the fields
  `P, L, hP, hPK, hunit, activeOf, hactsub, hactcard, sa, sb, hsab, hsdisj, hshortlen,
  hshort` of `S18LedgerSceneSw`, from the output events.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- **The common path has constant speed `D_h[K](x, y)`.** -/
theorem i11_commonPath_speed (p : Parameters) (D : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {K : Set (Space p.d)}
    (hK : IsCompact K) (x y : K) (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P, (g, P) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y K
        (s18ConstrainedSpeed D K x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y K (s18ConstrainedSpeed D K x y))
    (h : Distribution p.d) {lam : ℝ} (hlam : 0 < lam)
    (hM : (D (s18Pin h)).toExtMetric = (D h).toExtMetric.scale lam hlam)
    (hfin : (D h).toExtMetric.internal K (x, y) < ⊤) :
    ∃ L' : ℝ≥0, 0 < (L' : ℝ) ∧ (D h).toExtMetric.internal K (x, y) = (L' : ℝ≥0∞) ∧
      (D h).toExtMetric.IsCurve (Set.IccExtend zero_le_one (Sel (s18Pin h))) 0 1 ∧
      MapsTo (Set.IccExtend zero_le_one (Sel (s18Pin h))) (Icc 0 1) K ∧
      Set.IccExtend zero_le_one (Sel (s18Pin h)) 0 = x ∧
      Set.IccExtend zero_le_one (Sel (s18Pin h)) 1 = y ∧
      Appendix.MetricSpeedBound (fun a b => (D h).toExtMetric (a, b))
        (Set.IccExtend zero_le_one (Sel (s18Pin h))) L' 0 1 := by
  set g₀ := s18Pin h with hg₀
  have hfin₀ : (D g₀).toExtMetric.internal K (x, y) < ⊤ := by
    rw [hM, ExtMetric.internal_scale]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  obtain ⟨code, hcpos, hc0, hc1, hcK, hcspeed⟩ :=
    exists_constrained_code (D g₀) hK x y hxy hfin₀
  obtain ⟨hpos, hs0, hs1, hsK, hsspeed⟩ := hSelRel g₀ ⟨code, hcpos, hc0, hc1, hcK, hcspeed⟩
  set γ : ℝ → Space p.d := Set.IccExtend zero_le_one (Sel g₀) with hγ
  have hγCM : (⇑(ContinuousMap.IccExtendCM (Sel g₀)) : ℝ → Space p.d) = γ := rfl
  rw [hγCM, hM] at hsspeed
  have hspeed := s18_speedBound_of_scale (D h).toExtMetric hlam γ hsspeed
  set I := (D h).toExtMetric.internal K (x, y) with hI
  have hItop : I ≠ ⊤ := hfin.ne
  -- the speed `/λ` is the constrained distance at `h`
  have hspeq : (s18ConstrainedSpeed D K x y g₀ : ℝ) / lam = I.toReal := by
    unfold s18ConstrainedSpeed
    rw [hM, ExtMetric.internal_scale, ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hlam.le]
    field_simp
    rfl
  set L' : ℝ≥0 := ⟨(s18ConstrainedSpeed D K x y g₀ : ℝ) / lam,
    div_nonneg (NNReal.coe_nonneg _) hlam.le⟩ with hL'def
  have hL'val : (L' : ℝ) = I.toReal := hspeq
  have hL'pos : 0 < (L' : ℝ) := div_pos hpos hlam
  have hIL : I = (L' : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, hL'val, ENNReal.ofReal_toReal hItop]
  have hγK : MapsTo γ (Icc 0 1) K := by
    intro t ht
    rw [hγ, Set.IccExtend_of_mem zero_le_one _ ht]
    exact hsK _
  have hγ0 : γ 0 = x := by
    rw [hγ, Set.IccExtend_of_mem zero_le_one _ (left_mem_Icc.mpr zero_le_one)]; exact hs0
  have hγ1 : γ 1 = y := by
    rw [hγ, Set.IccExtend_of_mem zero_le_one _ (right_mem_Icc.mpr zero_le_one)]; exact hs1
  have hlip : LipschitzOnWith L' ((D h).toExtMetric.pt ∘ γ) (Icc 0 1) := by
    intro a ha b hb
    change (D h).toExtMetric (γ a, γ b) ≤ (L' : ℝ≥0∞) * edist a b
    calc (D h).toExtMetric (γ a, γ b) ≤ ENNReal.ofReal (L' * dist a b) := hspeed a ha b hb
      _ = (L' : ℝ≥0∞) * edist a b := by
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg L'), edist_dist, ENNReal.ofReal_coe_nnreal]
  exact ⟨L', hL'pos, hIL, ⟨zero_le_one, hlip.continuousOn⟩, hγK, hγ0, hγ1, hspeed⟩

/-- **The pinned field's metric** is a constant multiple of the field's metric, almost surely
(`PreStrong`, constant Weyl scaling at `F = 0`). -/
theorem i11_pin_metric_ae (p : Parameters) {D : Rule p} (hDpre : PreStrong p D) :
    ∀ᵐ h ∂i11Law p, (D (s18Pin h)).toExtMetric =
      (D h).toExtMetric.scale (Real.exp (p.ξ.1 * -(sphereAvg h 1 0))) (Real.exp_pos _) := by
  have hh := i11_isNormalizedLGF_id p
  filter_upwards [s18b2_preStrong_addConst_scale hDpre hh 0] with h hP
  have h0 : addFun h (0 : C(Space p.d, ℝ)) = h := addFun_zero h
  have := hP (-(sphereAvg h 1 0))
  simp only [id] at this
  rw [h0] at this
  exact this

open Classical in
/-- **The ledger's path, active labels and shortcuts from the output events.** At the field
`h`, for every family `fam` of outputs whose shifted fields `h + F_Z` lie in their activity
events, the unit-speed common path and the active labels with their shortcut intervals. -/
theorem i11_ledgerActivity_on_commonPath (p : Parameters) (D E : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {K : Set (Space p.d)}
    (hK : IsCompact K) (x y : K) (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P, (g, P) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y K
        (s18ConstrainedSpeed D K x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y K (s18ConstrainedSpeed D K x y))
    (h : Distribution p.d) {lam : ℝ} (hlam : 0 < lam)
    (hM : (D (s18Pin h)).toExtMetric = (D h).toExtMetric.scale lam hlam)
    (hfin : (D h).toExtMetric.internal K (x, y) < ⊤)
    {α : Type*} (U : α → Set (Space p.d)) (Fof : Finset α → C(Space p.d, ℝ))
    (u : Distribution p.d → ℝ) (b c1 : ℝ) (hc1 : 0 ≤ c1) (n : ℕ)
    (fam : Finset (Finset α))
    (hUK : ∀ j ∈ fam.biUnion id, U j ⊆ K)
    (hUdisj : ∀ j ∈ fam.biUnion id, ∀ j' ∈ fam.biUnion id, j ≠ j' → Disjoint (U j) (U j'))
    (hfam : ∀ Z ∈ fam, addFun h (Fof Z) ∈ s18ActEvent p D E Sel U Z (Fof Z) u b c1 n) :
    ∃ (P : ℝ → Space p.d) (L : ℝ), 0 < L ∧ (D h).toExtMetric.IsCurve P 0 L ∧
      MapsTo P (Icc 0 L) K ∧ HasUnitSpeedOn ((D h).toExtMetric.pt ∘ P) (Icc 0 L) ∧
      P 0 = x ∧ P L = y ∧ (D h).toExtMetric.internal K (x, y) = ENNReal.ofReal L ∧
      ∃ (activeOf : Finset α → Finset α) (sa sb : α → ℝ),
        (∀ Z ∈ fam, activeOf Z ⊆ Z ∧ n ≤ (activeOf Z).card) ∧
        (∀ j ∈ fam.biUnion activeOf,
          0 ≤ sa j ∧ sa j ≤ sb j ∧ sb j ≤ L ∧ b * u h < sb j - sa j) ∧
        (∀ j ∈ fam.biUnion activeOf, ∀ j' ∈ fam.biUnion activeOf, j ≠ j' →
          Disjoint (Icc (sa j) (sb j)) (Icc (sa j') (sb j'))) ∧
        ∀ j ∈ fam.biUnion activeOf, ∀ wZ : Space p.d → ℝ, (∀ z ∈ U j, wZ z ≤ 1) →
          (E h).toExtMetric.weightedDistOn wZ K (P (sa j), P (sb j)) ≤
            ENNReal.ofReal (c1 * (sb j - sa j)) := by
  obtain ⟨L', hL'pos, hIL, hγc, hγK, hγ0, hγ1, hspeed⟩ :=
    i11_commonPath_speed p D Sel hK x y hxy hSelRel h hlam hM hfin
  set γ : ℝ → Space p.d := Set.IccExtend zero_le_one (Sel (s18Pin h)) with hγ
  set L : ℝ := (L' : ℝ) with hLdef
  set P : ℝ → Space p.d := fun τ => γ (τ / L) with hPdef
  obtain ⟨hP, hPK, hunit, hP0, hPL⟩ :=
    s18_unitPath_of_geodesic (D h).toExtMetric x y γ hγc hγK hγ0 hγ1 rfl hL'pos hspeed hIL P
      (fun _ => rfl)
  -- the active labels at the base field `h` along `γ`
  let act : α → Prop := fun j => S17.RationalActiveInterval (D h).toExtMetric
    (E h).toExtMetric (fun _ => 1) (U j) (b * u h) c1 γ
  let activeOf : Finset α → Finset α := fun Z => Z.filter act
  have hactOf := i11_activeOf_of_outputEvents p D E Sel U Fof u b c1 n h fam hfam
  have hsubU : ∀ j ∈ fam.biUnion activeOf, j ∈ fam.biUnion id := by
    intro j hj
    obtain ⟨Z, hZ, hjZ⟩ := Finset.mem_biUnion.mp hj
    exact Finset.mem_biUnion.mpr ⟨Z, hZ, (Finset.mem_filter.mp hjZ).1⟩
  have hactj : ∀ j ∈ fam.biUnion activeOf, act j := by
    intro j hj
    obtain ⟨Z, -, hjZ⟩ := Finset.mem_biUnion.mp hj
    exact (Finset.mem_filter.mp hjZ).2
  obtain ⟨sa, sb, hbd, hdisj, hcost⟩ := s18_ledgerShortcuts_unit (D h).toExtMetric
    (E h).toExtMetric (fam.biUnion activeOf) U (fun j hj => hUK j (hsubU j hj))
    (fun j hj j' hj' hjj' => hUdisj j (hsubU j hj) j' (hsubU j' hj') hjj') γ hc1 rfl hL'pos
    hspeed (fun _ => b * u h) hactj P (fun _ => rfl)
  refine ⟨P, L, hL'pos, hP, hPK, hunit, hP0, hPL, ?_, activeOf, sa, sb,
    fun Z hZ => ⟨Finset.filter_subset _ _, hactOf Z hZ⟩, hbd, hdisj, hcost⟩
  rw [hIL, ← ENNReal.ofReal_coe_nnreal]

end PositiveQMetric

#print axioms PositiveQMetric.i11_commonPath_speed
#print axioms PositiveQMetric.i11_pin_metric_ae
#print axioms PositiveQMetric.i11_ledgerActivity_on_commonPath
