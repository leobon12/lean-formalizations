import NonposCharge.Defs.S05
import NonposCharge.Defs.S16
import PositiveQMetric.S09.Surgery

/-!
# The geometry and the grid measures of Lemma 16.24 (`lem:escmoment`)

The cubes `𝖰`, `2𝖰` in the box `Ω = (1/2,3) × (-1,1)^{d-1}`; the measures `ν_{k,n}` are spread, and they are images of each other under dilations.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S16Esc

variable {d : ℕ} [NeZero d]

/-! ### The geometry -/

/-- The point `a e₁`. -/
def pt (d : ℕ) [NeZero d] (a : ℝ) : Space d := WithLp.toLp 2 fun i => if i = 0 then a else 0

theorem pt_zero (a : ℝ) : pt d a 0 = a := by simp [pt]

theorem pt_ne (a : ℝ) {i : Fin d} (hi : i ≠ 0) : pt d a i = 0 := by simp [pt, hi]

/-- The half sides of `Ω`. -/
def wid (d : ℕ) [NeZero d] (i : Fin d) : ℝ := if i = 0 then 5 / 4 else 1

/-- `Ω = (1/2,3) × (-1,1)^{d-1}`. -/
def omg (d : ℕ) [NeZero d] : Set (Space d) := {x | ∀ i, |x i - pt d (7 / 4) i| < wid d i}

theorem mem_omg {x : Space d} : x ∈ omg d ↔ (1 / 2 < x 0 ∧ x 0 < 3) ∧ ∀ i, i ≠ 0 → |x i| < 1 := by
  constructor
  · intro h
    refine ⟨?_, fun i hi => ?_⟩
    · have h0 := abs_lt.1 (h 0)
      rw [pt_zero, wid, ite_eq_left rfl] at h0
      constructor <;> linarith [h0.1, h0.2]
    · have h1 := h i
      rwa [pt_ne _ hi, wid, ite_eq_right hi, sub_zero] at h1
  · rintro ⟨h0, h⟩ i
    by_cases hi : i = 0
    · subst hi
      rw [pt_zero, wid, ite_eq_left rfl, abs_lt]
      constructor <;> linarith [h0.1, h0.2]
    · rw [pt_ne _ hi, wid, ite_eq_right hi, sub_zero]
      exact h i hi

theorem omg_eq : omg d = ⋂ i, (fun x : Space d => x i) ⁻¹' Metric.ball (pt d (7 / 4) i) (wid d i) := by
  ext x
  simp only [omg, mem_ofPred_eq, mem_iInter, mem_preimage, Metric.mem_ball, Real.dist_eq]

theorem isOpen_omg : IsOpen (omg d) := by
  rw [omg_eq]
  exact isOpen_iInter_of_finite fun i => Metric.isOpen_ball.preimage (by fun_prop)

theorem convex_omg : Convex ℝ (omg d) := by
  rw [omg_eq]
  exact convex_iInter fun i => (convex_ball _ _).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap

/-- A cube with center on the axis. -/
theorem mem_cb {a r : ℝ} {x : Space d} : x ∈ cbox (pt d a) r ↔ (a - r ≤ x 0 ∧ x 0 ≤ a + r) ∧ ∀ i, i ≠ 0 → |x i| ≤ r := by
  constructor
  · intro h
    refine ⟨?_, fun i hi => ?_⟩
    · have h0 := abs_le.1 (h 0)
      rw [pt_zero] at h0
      constructor <;> linarith [h0.1, h0.2]
    · have h1 := h i
      rwa [pt_ne _ hi, sub_zero] at h1
  · rintro ⟨h0, h⟩ i
    by_cases hi : i = 0
    · subst hi
      rw [pt_zero, abs_le]
      constructor <;> linarith [h0.1, h0.2]
    · rw [pt_ne _ hi, sub_zero]
      exact h i hi

theorem pt_mem_cb {a b r : ℝ} (h : |a - b| ≤ r) : pt d a ∈ cbox (pt d b) r := by
  have h1 := abs_le.1 h
  refine mem_cb.2 ⟨by rw [pt_zero]; constructor <;> linarith [h1.1, h1.2], fun i hi => ?_⟩
  rw [pt_ne _ hi, abs_zero]
  exact (abs_nonneg _).trans h

theorem connected_cb (a : ℝ) {r : ℝ} (hr : 0 ≤ r) : IsConnected (cbox (pt d a) r) :=
  (PositiveQMetric.convex_cbox' _ _).isConnected ⟨pt d a, pt_mem_cb (by simpa using hr)⟩

/-- `𝖪`, the two cubes `𝖰`, `2𝖰` and a third one which joins them. -/
def cor (d : ℕ) [NeZero d] : Set (Space d) := cbox (pt d 1) (1 / 4) ∪ (cbox (pt d (7 / 5)) (1 / 4) ∪ cbox (pt d 2) (1 / 2))

theorem mem_cor {x : Space d} (h : x ∈ cor d) : (3 / 4 ≤ x 0 ∧ x 0 ≤ 5 / 2) ∧ ∀ i, i ≠ 0 → |x i| ≤ 1 / 2 := by
  rcases h with h | h | h <;> obtain ⟨h0, h1⟩ := mem_cb.1 h
  · exact ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, fun i hi => (h1 i hi).trans (by norm_num)⟩
  · exact ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, fun i hi => (h1 i hi).trans (by norm_num)⟩
  · exact ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, h1⟩

/-- The geometry of Lemma 16.24. -/
def geoE (d : ℕ) [NeZero d] : Geometry d where
  core := cor d
  dom := omg d
  rad := 1 / 8
  isOpen_dom := isOpen_omg
  isBounded_dom := (HigherDimLQGMetric.DGZ.isBounded_obox (0 : Space d) 4).subset fun x hx i => by
    obtain ⟨h0, h1⟩ := mem_omg.1 hx
    rw [PiLp.zero_apply, sub_zero]
    by_cases hi : i = 0
    · subst hi; rw [abs_lt]; constructor <;> linarith [h0.1, h0.2]
    · exact (h1 i hi).trans (by norm_num)
  isConnected_dom := convex_omg.isConnected ⟨pt d 1, mem_omg.2 ⟨by rw [pt_zero]; norm_num, fun i hi => by rw [pt_ne _ hi]; norm_num⟩⟩
  core_eq := by
    classical
    refine ⟨{(pt d 1, 1 / 4), (pt d (7 / 5), 1 / 4), (pt d 2, 1 / 2)}, fun c hc => ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl <;> norm_num
    · rw [Finset.set_biUnion_insert, Finset.set_biUnion_insert, Finset.set_biUnion_singleton]; rfl
  isConnected_core := by
    refine IsConnected.union ⟨pt d (6 / 5), pt_mem_cb ?_, Or.inl (pt_mem_cb ?_)⟩ (connected_cb _ (by norm_num))
      (IsConnected.union ⟨pt d (8 / 5), pt_mem_cb ?_, pt_mem_cb ?_⟩ (connected_cb _ (by norm_num)) (connected_cb _ (by norm_num))) <;>
      rw [abs_le] <;> constructor <;> norm_num
  core_subset := fun x hx => by
    obtain ⟨h0, h1⟩ := mem_cor hx
    exact mem_omg.2 ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, fun i hi => (h1 i hi).trans_lt (by norm_num)⟩
  rad_pos := by norm_num
  rad_lt_one := by norm_num
  dist_core := fun x hx y hy => by
    by_contra hcon
    push Not at hcon
    obtain ⟨h0, h1⟩ := mem_cor hx
    refine hy (mem_omg.2 ⟨?_, fun i hi => ?_⟩)
    · have h2 := abs_lt.1 (hcon 0)
      constructor <;> linarith [h0.1, h0.2, h2.1, h2.2]
    · have h2 := hcon i
      have h3 := h1 i hi
      have h4 := abs_sub_abs_le_abs_sub (y i) (x i)
      rw [abs_sub_comm] at h4
      linarith

theorem escQ_zero : escQ 0 = cbox (pt d 1) (1 / 4) := by
  ext x
  rw [mem_cb, escQ, mem_ofPred_eq, and_assoc]
  norm_num

theorem escQ_one : escQ 1 = cbox (pt d 2) (1 / 2) := by
  ext x
  rw [mem_cb, escQ, mem_ofPred_eq, and_assoc]
  norm_num

theorem disjoint_escQ : Disjoint (escQ 0 : Set (Space d)) (escQ 1) := by
  rw [disjoint_left, escQ_zero, escQ_one]
  intro x h1 h2
  linarith [(mem_cb.1 h1).1.2, (mem_cb.1 h2).1.1]

/-- `2^k Ω` is contained in the interior of `𝖥_k`. -/
theorem image_omg_subset (k : ℕ) : (fun u : Space d => (0 : Space d) + (2 : ℝ) ^ k • u) '' omg d ⊆ interior (escF k) := by
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  refine interior_maximal ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨h0, h1⟩ := mem_omg.1 hu
    simp only [escF, mem_ofPred_eq, zero_add, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos h2]
    exact ⟨mul_le_mul_of_nonneg_left h0.1.le h2.le, mul_le_mul_of_nonneg_left h0.2.le h2.le, fun i hi => mul_le_of_le_one_right h2.le (h1 i hi).le⟩
  · simp only [zero_add]
    exact (Homeomorph.smulOfNeZero ((2 : ℝ) ^ k) h2.ne').isOpenMap _ isOpen_omg

/-! ### The grid measures -/

/-- `2^k 𝖰 ∩ 2^{-n} ℤ^d`. -/
def grid (d : ℕ) [NeZero d] (k n : ℕ) : Set (Space d) := escQ k ∩ range (latPt ((2 : ℝ) ^ (-(n : ℝ))))

omit [NeZero d] in
theorem latPt_ap (s : ℝ) (z : Zd d) (i : Fin d) : latPt s z i = s * z i := rfl

omit [NeZero d] in
/-- The number of points of a grid in a cube. -/
theorem count_grid_le {s : ℝ} (hs : 0 < s) (a : Fin d → ℝ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    ∃ F : Finset (Space d), (range (latPt (d := d) s) ∩ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + ϱ} ⊆ F) ∧ (F.card : ℝ) ≤ (ϱ / s + 1) ^ d := by
  classical
  refine ⟨(Fintype.piFinset fun i => Finset.Icc ⌈a i / s⌉ ⌊(a i + ϱ) / s⌋).image (latPt s), ?_, ?_⟩
  · rintro _ ⟨⟨z, rfl⟩, hz⟩
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨z, Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩, rfl⟩)
    · rw [div_le_iff₀ hs, mul_comm]; exact (hz i).1
    · rw [le_div_iff₀ hs, mul_comm]; exact (hz i).2
  · have h1 : ∀ i, (((Finset.Icc ⌈a i / s⌉ ⌊(a i + ϱ) / s⌋).card : ℕ) : ℝ) ≤ ϱ / s + 1 := fun i => by
      rw [Int.card_Icc]
      have h2 : ((⌊(a i + ϱ) / s⌋ + 1 - ⌈a i / s⌉ : ℤ) : ℝ) ≤ ϱ / s + 1 := by
        push_cast
        have h3 := Int.floor_le ((a i + ϱ) / s)
        have h4 := Int.le_ceil (a i / s)
        rw [add_div] at h3
        rw [add_div]
        linarith
      have h5 : (0 : ℝ) ≤ ϱ / s + 1 := by positivity
      have h6 : (((⌊(a i + ϱ) / s⌋ + 1 - ⌈a i / s⌉).toNat : ℤ) : ℝ) ≤ ϱ / s + 1 := by
        rw [Int.toNat_eq_max]; push_cast; push_cast at h2; exact max_le h2 h5
      exact_mod_cast h6
    calc _ ≤ ((Fintype.piFinset fun i => Finset.Icc ⌈a i / s⌉ ⌊(a i + ϱ) / s⌋).card : ℝ) := by exact_mod_cast Finset.card_image_le
      _ = ∏ i, ((Finset.Icc ⌈a i / s⌉ ⌊(a i + ϱ) / s⌋).card : ℝ) := by rw [Fintype.card_piFinset]; push_cast; rfl
      _ ≤ ∏ _i : Fin d, (ϱ / s + 1) := Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => h1 i
      _ = _ := by simp

omit [NeZero d] in
theorem latPt_inj {s : ℝ} (hs : 0 < s) : Function.Injective (latPt (d := d) s) := fun z w h => by
  funext i
  have h1 : s * (z i : ℝ) = s * w i := congrArg (fun x : Space d => x i) h
  exact_mod_cast mul_left_cancel₀ hs.ne' h1

/-- `2^k 𝖰` contains at least `2^{(m-1)d}` points of the grid. -/
theorem le_count_grid (j m : ℕ) : ∃ F : Finset (Space d), (F : Set (Space d)) ⊆ grid d j (m + 2) ∧ F.card = (2 ^ (m + 1)) ^ d := by
  classical
  set s : ℝ := (2 : ℝ) ^ (-((m + 2 : ℕ) : ℝ)) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos two_pos _
  have hs1 : s * (2 ^ m * 4) = 1 := by
    rw [hs, Real.rpow_neg two_pos.le, Real.rpow_natCast, pow_add]; field_simp; norm_num
  let c : Fin d → ℤ := fun i => if i = 0 then 3 * 2 ^ (j + m) else -2 ^ (j + m)
  let f : (Fin d → ℕ) → Space d := fun u => latPt s fun i => c i + u i
  have hf : Function.Injective f := fun u v h => by
    funext i
    have h1 := congrFun (latPt_inj hs0 h) i
    simpa using h1
  refine ⟨(Fintype.piFinset fun _ : Fin d => Finset.range (2 ^ (m + 1))).image f, ?_, by rw [Finset.card_image_of_injective _ hf]; simp⟩
  intro x hx
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
  have hu1 : ∀ i, 0 ≤ s * (u i : ℝ) ∧ s * (u i : ℝ) ≤ 2 ^ j * (1 / 2) := fun i => by
    have h1 := Finset.mem_range.1 (Fintype.mem_piFinset.1 hu i)
    have h2 : (u i : ℝ) ≤ 2 ^ m * 2 := by rw [← pow_succ]; exact_mod_cast h1.le
    have h3 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    refine ⟨by positivity, ?_⟩
    have h4 := mul_le_mul_of_nonneg_left h2 hs0.le
    linarith
  have e : s * 2 ^ (j + m) = 2 ^ j * (1 / 4) := by
    rw [pow_add]; linear_combination (2 ^ j * (1 / 4) : ℝ) * hs1
  refine ⟨⟨?_, ?_, fun i hi => ?_⟩, ⟨_, rfl⟩⟩
  · have h1 := (hu1 0).1
    simp only [f, c, latPt_ap, ite_eq_left]
    push_cast
    linarith
  · have h1 := (hu1 0).2
    simp only [f, c, latPt_ap, ite_eq_left]
    push_cast
    linarith
  · have h1 := hu1 i
    simp only [f, c, latPt_ap, ite_eq_right hi]
    push_cast
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2]

theorem escQ_subset (k : ℕ) : (escQ k : Set (Space d)) ⊆ {x | ∀ i, -(2 ^ k * 2 : ℝ) ≤ x i ∧ x i ≤ -(2 ^ k * 2 : ℝ) + 2 ^ k * 4} := fun x hx i => by
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  obtain ⟨h0, h1, h⟩ := hx
  by_cases hi : i = 0
  · subst hi; constructor <;> linarith
  · have h3 := abs_le.1 (h i hi)
    constructor <;> linarith [h3.1, h3.2]

theorem finite_grid (k n : ℕ) : (grid d k n).Finite := by
  obtain ⟨F, hF, -⟩ := count_grid_le (Real.rpow_pos_of_pos two_pos (-(n : ℝ))) (fun _ : Fin d => -(2 ^ k * 2 : ℝ)) (ϱ := 2 ^ k * 4) (by positivity)
  exact F.finite_toSet.subset fun x hx => hF ⟨hx.2, escQ_subset k hx.1⟩

theorem nonempty_grid (j : ℕ) {n : ℕ} (hn : 2 ≤ n) : (grid d j n).Nonempty := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨F, hF, hc⟩ := le_count_grid (d := d) j m
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (hc ▸ by positivity : 0 < F.card)
  exact ⟨x, hF hx⟩

/-- The measures `ν_{j,n}` are spread, with one constant. -/
theorem isSpread_gridNu (j : ℕ) {n : ℕ} (hn : 2 ≤ n) : IsSpread (Finset.univ : Finset (Fin d)) (4 ^ d) (n : ℝ≥0) (gridNu j n) := by
  have hfin := finite_grid (d := d) j n
  have hne := nonempty_grid (d := d) j hn
  have hp : IsProbabilityMeasure (gridNu (d := d) j n) := isProbabilityMeasure_uniformOn hfin hne
  refine ⟨hp, ⟨hfin.toFinset, ?_⟩, fun a ϱ hϱ => ?_⟩
  · rw [hfin.coe_toFinset]
    exact (uniformOn_eq_zero_iff hfin).2 (inter_compl_self _)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨F, hF, hc⟩ := le_count_grid (d := d) j m
    set s : ℝ := (2 : ℝ) ^ (-((m + 2 : ℕ) : ℝ)) with hs
    have hs0 : 0 < s := Real.rpow_pos_of_pos two_pos _
    have hs1 : s * (2 ^ m * 4) = 1 := by
      rw [hs, Real.rpow_neg two_pos.le, Real.rpow_natCast, pow_add]; field_simp; norm_num
    have hϱ' : s ≤ ϱ := by simpa [hs] using hϱ
    have hϱ0 := hs0.trans_le hϱ'
    obtain ⟨F', hF', hc'⟩ := count_grid_le hs0 a hϱ0.le
    have h1 : ENNReal.ofReal ((2 ^ (m + 1)) ^ d) ≤ Measure.count (grid d j (m + 2)) := by
      refine le_trans (le_of_eq ?_) (measure_mono hF)
      rw [Measure.count_apply_finset, hc]
      push_cast
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow two_pos.le]; norm_num
    have h2 : Measure.count (grid d j (m + 2) ∩ {x | ∀ i ∈ Finset.univ, a i ≤ x i ∧ x i ≤ a i + ϱ}) ≤ ENNReal.ofReal ((ϱ / s + 1) ^ d) := by
      refine (measure_mono (t := (F' : Set (Space d))) fun x hx => hF' ⟨hx.1.2, fun i => hx.2 i (Finset.mem_univ i)⟩).trans ?_
      rw [Measure.count_apply_finset, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hc'
    have hp0 : (0 : ℝ) < (2 ^ (m + 1)) ^ d := by positivity
    change uniformOn (grid d j (m + 2)) _ ≤ _
    rw [uniformOn, cond_apply hfin.measurableSet, Finset.card_univ, Fintype.card_fin]
    refine (mul_le_mul' (ENNReal.inv_le_inv.2 h1) h2).trans ?_
    rw [← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_mul_le_iff₀ hp0, ← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    have h3 : 1 ≤ ϱ / s := (one_le_div hs0).2 hϱ'
    have h4 : ϱ / s = ϱ * (2 ^ m * 4) := by rw [div_eq_iff hs0.ne']; linear_combination -ϱ * hs1
    rw [pow_succ]
    linarith

theorem gridNu_compl (j n : ℕ) : gridNu (d := d) j n (escQ j)ᶜ = 0 :=
  (uniformOn_eq_zero_iff (finite_grid j n)).2 (by rw [← disjoint_iff_inter_eq_empty]; exact disjoint_compl_right.mono_left inter_subset_left)

/-- The dilation `u ↦ 2^k u`. -/
def dil (d k : ℕ) : Space d ≃ᵐ Space d := (Homeomorph.smulOfNeZero ((2 : ℝ) ^ k) (by positivity)).toMeasurableEquiv

omit [NeZero d] in
theorem dil_apply (k : ℕ) (u : Space d) : dil d k u = (2 : ℝ) ^ k • u := rfl

theorem image_grid (j k n : ℕ) : dil d k '' grid d j (n + k) = grid d (j + k) n := by
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have hl : ∀ z : Zd d, dil d k (latPt ((2 : ℝ) ^ (-((n + k : ℕ) : ℝ))) z) = latPt ((2 : ℝ) ^ (-(n : ℝ))) z := fun z => by
    ext i
    rw [dil_apply, PiLp.smul_apply, latPt_ap, latPt_ap, smul_eq_mul, Real.rpow_neg two_pos.le, Real.rpow_neg two_pos.le, Real.rpow_natCast, Real.rpow_natCast, pow_add]
    field_simp
  have hq : ∀ x : Space d, dil d k x ∈ escQ (j + k) ↔ x ∈ escQ j := fun x => by
    simp only [escQ, mem_ofPred_eq, dil_apply, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos h2, pow_add]
    rw [mul_comm ((2 : ℝ) ^ j) (2 ^ k)]
    simp only [mul_assoc, mul_le_mul_iff_right₀ h2]
  ext y
  constructor
  · rintro ⟨_, ⟨h1, z, rfl⟩, rfl⟩
    exact ⟨(hq _).2 h1, z, (hl z).symm⟩
  · rintro ⟨h1, z, rfl⟩
    exact ⟨_, ⟨(hq _).1 (by rw [hl]; exact h1), z, rfl⟩, hl z⟩

/-- `ν_{j+k,n}` is the image of `ν_{j,n+k}` under `u ↦ 2^k u`. -/
theorem gridNu_eq_map (j k n : ℕ) : gridNu (d := d) (j + k) n = (gridNu j (n + k)).map (dil d k) := by
  refine Measure.ext fun t ht => ?_
  rw [(dil d k).map_apply]
  change uniformOn (grid d (j + k) n) t = uniformOn (grid d j (n + k)) _
  rw [uniformOn, uniformOn, cond_apply (finite_grid _ _).measurableSet, cond_apply (finite_grid _ _).measurableSet, ← image_grid,
    ← image_inter_preimage, Measure.count_injective_image (dil d k).injective, Measure.count_injective_image (dil d k).injective]

end NonposCharge.Proofs.S16Esc
