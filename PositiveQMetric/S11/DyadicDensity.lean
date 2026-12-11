import PositiveQMetric.S11.AnnularDensity

/-!
# SV-11.3 with dyadic annuli recorded

SV-11.3, Lemma 12.1, paper pp. 40–41, text lines 2187–2216. Variants of the theorems of
`AnnularDensity.lean` whose conclusions also record that every selected annulus is the dyadic
annulus `s11DyadicAnnulus z m` (centre `z`, radius `2^(-m)`, tag `m`). The proofs are those of
`AnnularDensity.lean` with this conjunct carried along; the original statements are unchanged
(they are used by `B_Assembly.lean`). The realization wiring (`LFPPConstruction.lean`) needs the
recorded radius to match each retained success bit with its template.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Classical
open scoped ENNReal
namespace PositiveQMetric

/-- SV-11.3, the deterministic every-point conclusion on the common grid
success event. The shell margins apply to the actual enlarged working sets.
The result is universal in x before any finite annuli are selected. -/
theorem s11_successful_dyadic_annuli_every_point {d L Cg : ℕ}
    (hL : 0 < L) (hCg : 0 < Cg) (a : {r : ℚ // 0 < r})
    {b : ℝ} (hb : 0 < b) (hmesh : 1 / (Cg : ℝ) ≤ (a.1 : ℝ) / 4)
    (success : (Fin d → ℚ) → ℕ → Prop)
    (hgrid : ∀ R : ℕ, ∀ᶠ k in atTop,
      ∀ z ∈ s11RationalGrid d (R + 1) Cg k,
        (1 / (4 * (L : ℝ))) * k ≤
          (((Finset.univ : Finset (Fin (k / L + 1))).filter
            (fun i => success z (k + L * i.val))).card : ℝ))
    (work : S11AnnularIndex d → Set (Space d))
    (hwork : ∀ A y, y ∈ work A →
      (∃ i, (a.1 : ℝ) * (A.2.1.1 : ℝ) ≤ |y i - HigherDimLFPP.ratPt A.1 i|) ∧
      (∀ i, |y i - HigherDimLFPP.ratPt A.1 i| ≤ b * (A.2.1.1 : ℝ))) :
    ∀ (x : Space d) (N : ℕ) (r : ℝ), 0 < r →
      ∃ ann : Fin N → S11AnnularIndex d,
        (∀ i, ann i = s11DyadicAnnulus (ann i).1 (ann i).2.2) ∧
        (∀ i, success (ann i).1 (ann i).2.2) ∧
        (∀ i, x ∈ (s11AnnularInner a (ann i)).openSet) ∧
        (∀ i, work (ann i) ⊆ HigherDimLFPP.DGZ.obox x r) ∧
        Pairwise (fun i j => Disjoint (work (ann i)) (work (ann j))) := by
  intro x N r hr
  have ha : (0 : ℝ) < a.1 := by exact_mod_cast a.2
  have hLr : 0 < (L : ℝ) := by exact_mod_cast hL
  obtain ⟨R, hR⟩ := exists_nat_gt ‖x‖
  have hx : x ∈ HigherDimLFPP.Osc.box (0 : Space d) (R + 1 : ℕ) := by
    intro i
    have hh := PiLp.norm_apply_le x i
    have hhi : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using hh
    simpa only [PiLp.zero_apply, sub_zero, Nat.cast_add, Nat.cast_one] using
      hhi.trans (by linarith : ‖x‖ ≤ (R : ℝ) + 1)
  let P : S11AnnularIndex d → ℕ → Prop := fun A j =>
    (success A.1 A.2.2 ∧ A = s11DyadicAnnulus A.1 A.2.2) ∧ x ∈ (s11AnnularInner a A).openSet ∧
      ∀ y ∈ work A,
        (∃ i, ((a.1 : ℝ) / 2) * (1 / 2 : ℝ) ^ (2 * (3 : ℕ) ^ j) ≤ |y i - x i|) ∧
        (∀ i, |y i - x i| ≤ (b + (a.1 : ℝ)) * (1 / 2 : ℝ) ^ ((3 : ℕ) ^ j))
  have h3 : Tendsto (fun j : ℕ => (3 : ℕ) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hex : ∀ᶠ j in atTop, ∃ A, P A j := by
    filter_upwards [h3.eventually ((hgrid R).and (eventually_ge_atTop 1))] with j hj
    have hpos (z : Fin d → ℚ) (hz : z ∈ s11RationalGrid d (R + 1) Cg ((3 : ℕ) ^ j)) :
        0 < (((Finset.univ : Finset (Fin ((3 : ℕ) ^ j / L + 1))).filter
          (fun i => success z ((3 : ℕ) ^ j + L * i.val))).card : ℝ) := by
      have hh := hj.1 z hz
      have hp : (0 : ℝ) < (((3 : ℕ) ^ j : ℕ) : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 1) hj.2)
      exact (mul_pos (by positivity : 0 < 1 / (4 * (L : ℝ))) hp).trans_le hh
    obtain ⟨z, m, hkm, hmk, hs, hz⟩ :=
      s11_successful_stage_at_point hL hCg success ((3 : ℕ) ^ j) hpos x hx
    have hh := s11_working_shell_at_point a hb hCg hmesh z x hkm hmk hz work hwork
    exact ⟨s11DyadicAnnulus z m, ⟨hs, rfl⟩, hh.1, hh.2⟩
  have hchoose (j : ℕ) : ∃ A, (∃ B, P B j) → P A j := by
    by_cases h : ∃ A, P A j
    · obtain ⟨A, hA⟩ := h
      exact ⟨A, fun _ => hA⟩
    · exact ⟨s11DyadicAnnulus (fun _ => 0) 0, fun h' => (h h').elim⟩
  choose A hA using hchoose
  have hprop : ∀ᶠ j in atTop, P (A j) j := hex.mono fun j hj => hA j hj
  obtain ⟨J, hgood, hsub, hdisj⟩ := s11_finite_disjoint_triadic_shells x
    (fun j => work (A j)) (by positivity : 0 < (a.1 : ℝ) / 2)
    (by positivity : 0 < b + (a.1 : ℝ))
    (hprop.mono fun _ h => h.2.2)
    (fun j => (success (A j).1 (A j).2.2 ∧ A j = s11DyadicAnnulus (A j).1 (A j).2.2) ∧
      x ∈ (s11AnnularInner a (A j)).openSet)
    (hprop.mono fun _ h => ⟨h.1, h.2.1⟩) N hr
  exact ⟨fun i => A (J + i.val), (fun i => (hgood i).1.2), (fun i => (hgood i).1.1),
    (fun i => (hgood i).2), hsub, hdisj⟩

/-- The exact-center supplement yields arbitrarily many disjoint successful
annuli centered exactly at each rational point, inside every positive cube.
This is the form used for deterministic rational menus in SV-11.9–10. -/
theorem s11_exact_center_dyadic_annuli {d L Cg : ℕ}
    (hL : 0 < L) (hCg : 0 < Cg) (a : {r : ℚ // 0 < r})
    {b : ℝ} (hb : 0 < b) (hmesh : 1 / (Cg : ℝ) ≤ (a.1 : ℝ) / 4)
    (success : (Fin d → ℚ) → ℕ → Prop)
    (hcenter : ∀ z : Fin d → ℚ, ∀ᶠ k in atTop,
      ((k / L + 1 : ℕ) : ℝ) / 2 ≤
        (((Finset.univ : Finset (Fin (k / L + 1))).filter
          (fun i => success z (k + L * i.val))).card : ℝ))
    (work : S11AnnularIndex d → Set (Space d))
    (hwork : ∀ A y, y ∈ work A →
      (∃ i, (a.1 : ℝ) * (A.2.1.1 : ℝ) ≤ |y i - HigherDimLFPP.ratPt A.1 i|) ∧
      (∀ i, |y i - HigherDimLFPP.ratPt A.1 i| ≤ b * (A.2.1.1 : ℝ))) :
    ∀ (z : Fin d → ℚ) (N : ℕ) (r : ℝ), 0 < r →
      ∃ ann : Fin N → S11AnnularIndex d,
        (∀ i, (ann i).1 = z) ∧ (∀ i, ann i = s11DyadicAnnulus (ann i).1 (ann i).2.2) ∧
        (∀ i, success (ann i).1 (ann i).2.2) ∧
        (∀ i, HigherDimLFPP.ratPt z ∈ (s11AnnularInner a (ann i)).openSet) ∧
        (∀ i, work (ann i) ⊆ HigherDimLFPP.DGZ.obox (HigherDimLFPP.ratPt z) r) ∧
        Pairwise (fun i j => Disjoint (work (ann i)) (work (ann j))) := by
  intro z N r hr
  have ha : (0 : ℝ) < a.1 := by exact_mod_cast a.2
  let P : ℕ → ℕ → Prop := fun m j =>
    success z m ∧ HigherDimLFPP.ratPt z ∈ (s11AnnularInner a (s11DyadicAnnulus z m)).openSet ∧
      ∀ y ∈ work (s11DyadicAnnulus z m),
        (∃ i, ((a.1 : ℝ) / 2) * (1 / 2 : ℝ) ^ (2 * (3 : ℕ) ^ j) ≤
          |y i - HigherDimLFPP.ratPt z i|) ∧
        (∀ i, |y i - HigherDimLFPP.ratPt z i| ≤
          (b + (a.1 : ℝ)) * (1 / 2 : ℝ) ^ ((3 : ℕ) ^ j))
  have h3 : Tendsto (fun j : ℕ => (3 : ℕ) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hex : ∀ᶠ j in atTop, ∃ m, P m j := by
    filter_upwards [h3.eventually (hcenter z)] with j hj
    have hpos : 0 < (((Finset.univ : Finset (Fin ((3 : ℕ) ^ j / L + 1))).filter
        (fun i => success z ((3 : ℕ) ^ j + L * i.val))).card : ℝ) := by
      have hh : (0 : ℝ) < (((3 : ℕ) ^ j / L + 1 : ℕ) : ℝ) := by positivity
      linarith
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by exact_mod_cast hpos)
    let m := (3 : ℕ) ^ j + L * i.val
    have hm := (e24_logarithmic_candidates hL ((3 : ℕ) ^ j)).2.1 i
    have hs := (Finset.mem_filter.mp hi).2
    have hh := s11_working_shell_at_point a hb hCg hmesh z (HigherDimLFPP.ratPt z)
      hm.1 hm.2 (fun _ => by simp; positivity) work hwork
    exact ⟨m, hs, hh.1, hh.2⟩
  have hchoose (j : ℕ) : ∃ m, (∃ n, P n j) → P m j := by
    by_cases h : ∃ m, P m j
    · obtain ⟨m, hm⟩ := h; exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose m hm using hchoose
  have hprop : ∀ᶠ j in atTop, P (m j) j := hex.mono fun j hj => hm j hj
  obtain ⟨J, hg, hsub, hdisj⟩ := s11_finite_disjoint_triadic_shells (HigherDimLFPP.ratPt z)
    (fun j => work (s11DyadicAnnulus z (m j))) (by positivity : 0 < (a.1 : ℝ) / 2)
    (by positivity : 0 < b + (a.1 : ℝ)) (hprop.mono fun _ h => h.2.2)
    (fun j => success z (m j) ∧ HigherDimLFPP.ratPt z ∈
      (s11AnnularInner a (s11DyadicAnnulus z (m j))).openSet)
    (hprop.mono fun _ h => ⟨h.1, h.2.1⟩) N hr
  exact ⟨fun i => s11DyadicAnnulus z (m (J + i.val)), (fun _ => rfl), (fun _ => rfl),
    (fun i => (hg i).1), (fun i => (hg i).2), hsub, hdisj⟩

/-- The same exact-center choice can enforce every eventual deterministic
level property. Applying this to the realized menu errors gives N disjoint
successful p-centered annuli with every error below a prescribed accuracy. -/
theorem s11_exact_center_dyadic_with_property {d L Cg : ℕ}
    (hL : 0 < L) (hCg : 0 < Cg) (a : {r : ℚ // 0 < r})
    {b : ℝ} (hb : 0 < b) (hmesh : 1 / (Cg : ℝ) ≤ (a.1 : ℝ) / 4)
    (success : (Fin d → ℚ) → ℕ → Prop)
    (hcenter : ∀ z : Fin d → ℚ, ∀ᶠ k in atTop,
      ((k / L + 1 : ℕ) : ℝ) / 2 ≤
        (((Finset.univ : Finset (Fin (k / L + 1))).filter
          (fun i => success z (k + L * i.val))).card : ℝ))
    (good : (Fin d → ℚ) → ℕ → Prop) (hgood : ∀ z, ∀ᶠ m in atTop, good z m)
    (work : S11AnnularIndex d → Set (Space d))
    (hwork : ∀ A y, y ∈ work A →
      (∃ i, (a.1 : ℝ) * (A.2.1.1 : ℝ) ≤ |y i - HigherDimLFPP.ratPt A.1 i|) ∧
      (∀ i, |y i - HigherDimLFPP.ratPt A.1 i| ≤ b * (A.2.1.1 : ℝ))) :
    ∀ (z : Fin d → ℚ) (N : ℕ) (r : ℝ), 0 < r →
      ∃ ann : Fin N → S11AnnularIndex d,
        (∀ i, (ann i).1 = z) ∧ (∀ i, ann i = s11DyadicAnnulus (ann i).1 (ann i).2.2) ∧
        (∀ i, success (ann i).1 (ann i).2.2) ∧
        (∀ i, good (ann i).1 (ann i).2.2) ∧
        (∀ i, HigherDimLFPP.ratPt z ∈ (s11AnnularInner a (ann i)).openSet) ∧
        (∀ i, work (ann i) ⊆ HigherDimLFPP.DGZ.obox (HigherDimLFPP.ratPt z) r) ∧
        Pairwise (fun i j => Disjoint (work (ann i)) (work (ann j))) := by
  have hc (z : Fin d → ℚ) : ∀ᶠ k in atTop,
      ((k / L + 1 : ℕ) : ℝ) / 2 ≤
        (((Finset.univ : Finset (Fin (k / L + 1))).filter
          (fun i => success z (k + L * i.val) ∧ good z (k + L * i.val))).card : ℝ) := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hgood z)
    filter_upwards [hcenter z, eventually_ge_atTop M] with k hk hMk
    have he : ((Finset.univ : Finset (Fin (k / L + 1))).filter
          (fun i => success z (k + L * i.val) ∧ good z (k + L * i.val))) =
        (Finset.univ.filter (fun i => success z (k + L * i.val))) := by
      apply Finset.filter_congr
      intro i _
      simp only [hM (k + L * i.val) (by omega), and_true]
    rw [he]
    exact hk
  intro z N r hr
  obtain ⟨ann, hz, hdy, hs, hi, hw, hd⟩ := s11_exact_center_dyadic_annuli hL hCg a hb hmesh
    (fun z m => success z m ∧ good z m) (by convert hc) work hwork z N r hr
  exact ⟨ann, hz, hdy, (fun i => (hs i).1), (fun i => (hs i).2), hi, hw, hd⟩

/-- SV-11.3 on one common probability-one event: fixed L, then one success
parameter C0 and deterministic positive grid density, all-point disjoint
shrinking annuli, and exact rational-center density. All conclusions use the
same retained bits and the same success constant. -/
theorem s11_dyadic_density_on_coupling {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {L Cg : ℕ} (hL : 0 < L) (hCg : 0 < Cg)
    (a : {r : ℚ // 0 < r}) {b : ℝ} (hb : 0 < b)
    (hmesh : 1 / (Cg : ℝ) ≤ (a.1 : ℝ) / 4)
    (success : ℕ → ℕ → (Fin d → ℚ) → ℕ → Ω → Bool)
    (retained : ℕ → (Fin d → ℚ) → ℕ → Ω → Bool)
    (hs : ∀ C n z m, Measurable (success C n z m))
    (hr : ∀ C z m, Measurable (retained C z m))
    (hc : ∀ C z m, ∀ᵐ ω ∂P,
      Tendsto (fun n => success C n z m ω) atTop (𝓝 (retained C z m ω)))
    (hblock : S11AnnularBlockInput P L success)
    (work : S11AnnularIndex d → Set (Space d))
    (hwork : ∀ A y, y ∈ work A →
      (∃ i, (a.1 : ℝ) * (A.2.1.1 : ℝ) ≤ |y i - HigherDimLFPP.ratPt A.1 i|) ∧
      (∀ i, |y i - HigherDimLFPP.ratPt A.1 i| ≤ b * (A.2.1.1 : ℝ))) :
    ∃ C0 : ℕ, ∀ᵐ ω ∂P,
      (∀ R : ℕ, ∀ᶠ k in atTop,
        ∀ z ∈ s11RationalGrid d (R + 1) Cg k,
          (1 / (4 * (L : ℝ))) * k ≤
            (((Finset.univ : Finset (Fin (k / L + 1))).filter
              (fun i => retained C0 z (k + L * i.val) ω = true)).card : ℝ)) ∧
      (∀ (x : Space d) (N : ℕ) (r : ℝ), 0 < r →
        ∃ ann : Fin N → S11AnnularIndex d,
          (∀ i, ann i = s11DyadicAnnulus (ann i).1 (ann i).2.2) ∧
          (∀ i, retained C0 (ann i).1 (ann i).2.2 ω = true) ∧
          (∀ i, x ∈ (s11AnnularInner a (ann i)).openSet) ∧
          (∀ i, work (ann i) ⊆ HigherDimLFPP.DGZ.obox x r) ∧
          Pairwise (fun i j => Disjoint (work (ann i)) (work (ann j)))) ∧
      (∀ z : Fin d → ℚ, ∀ᶠ k in atTop,
        ((k / L + 1 : ℕ) : ℝ) / 2 ≤
          (((Finset.univ : Finset (Fin (k / L + 1))).filter
            (fun i => retained C0 z (k + L * i.val) ω = true)).card : ℝ)) := by
  let B : ℝ := (2 * d * Real.log 2 + 2) * L
  have hLr : 0 < (L : ℝ) := by exact_mod_cast hL
  have hBpos : 0 < B := by dsimp [B]; positivity
  obtain ⟨C0, htail⟩ := s11_retained_block_tail P success retained hs hr hc hblock B hBpos.le
  have hgap : 2 * d * Real.log 2 < B * (1 / (L : ℝ)) := by
    dsimp [B]
    field_simp
    nlinarith
  refine ⟨C0, ?_⟩
  filter_upwards [s11_grid_density_from_tail P hL hCg (retained C0) hBpos.le hgap htail,
    s11_exact_rational_center_density P hL (retained C0) hBpos.le hBpos htail] with ω hg he
  exact ⟨hg, s11_successful_dyadic_annuli_every_point hL hCg a hb hmesh
    (fun z m => retained C0 z m ω = true) (by convert hg) work hwork, he⟩

end PositiveQMetric

#print axioms PositiveQMetric.s11_successful_dyadic_annuli_every_point
#print axioms PositiveQMetric.s11_exact_center_dyadic_annuli
#print axioms PositiveQMetric.s11_exact_center_dyadic_with_property
#print axioms PositiveQMetric.s11_dyadic_density_on_coupling
