import PositiveQMetric.S11.Inputs
import PositiveQMetric.S11.MenuErrors
import PositiveQMetric.Prelim.E24Eventual
import PositiveQMetric.Prelim.E24Stages

/-!
# Successful annular density on the enhanced coupling

SV-11.3; Lemma 12.1, paper pp. 40–41, text lines 2154–2216.
Finite stages pass to retained Boolean coordinates before Borel–Cantelli.
The geometric separation is fixed before the rate pays for grid entropy.
Exact rational centers are included separately; they do not follow from nets.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Classical
open scoped ENNReal
namespace PositiveQMetric

/-- A measurable finite-bit test retains every eventual probability upper
bound. The proof uses exact stabilization of the entire finite bit vector. -/
theorem s11_finite_bit_probability_transfer {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] (P : Measure Ω)
    (u : ℕ → ι → Ω → Bool) (v : ι → Ω → Bool)
    (hu : ∀ n i, Measurable (u n i)) (hv : ∀ i, Measurable (v i))
    (hconv : ∀ᵐ ω ∂P, ∀ i, Tendsto (fun n => u n i ω) atTop (𝓝 (v i ω)))
    (test : (ι → Bool) → Prop) {b : ℝ≥0∞}
    (hb : ∀ᶠ n in atTop, P {ω | test (fun i => u n i ω)} ≤ b) :
    P {ω | test (fun i => v i ω)} ≤ b := by
  let E : ℕ → Set Ω := fun n => {ω | test (fun i => u n i ω)}
  let F : Set Ω := {ω | test (fun i => v i ω)}
  have hE (n : ℕ) : MeasurableSet (E n) :=
    (measurable_pi_iff.mpr (hu n)) (Set.to_countable _).measurableSet
  have hF : MeasurableSet F :=
    (measurable_pi_iff.mpr hv) (Set.to_countable _).measurableSet
  have hc : ∀ᵐ ω ∂P, Tendsto (fun n => (E n).indicator (fun _ => (1 : ℝ≥0∞)) ω)
      atTop (𝓝 (F.indicator (fun _ => (1 : ℝ≥0∞)) ω)) := by
    filter_upwards [hconv] with ω hω
    have he : ∀ᶠ n in atTop, ∀ i, u n i ω = v i ω :=
      eventually_all.mpr fun i => s11_bit_eventually_eq (hω i)
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with n hn
    simp only [E, F, Set.indicator_apply, Set.mem_ofPred_eq]
    simp only [show (fun i => u n i ω) = (fun i => v i ω) from funext hn]
  have hi := s11_retained_power_moment P
    (fun n => (E n).indicator (fun _ => (1 : ℝ≥0∞)))
    (F.indicator (fun _ => (1 : ℝ≥0∞))) 1
    (fun n => measurable_const.indicator (hE n)) hc
    (K := b) (hb.mono fun n hn => by
      simpa only [ENNReal.rpow_one, lintegral_indicator_const (hE n), one_mul] using hn)
  simpa only [ENNReal.rpow_one, lintegral_indicator_const hF, one_mul] using hi

/-- The one-center finite block estimate of Lemma 2.9 passes to the retained
bits. The levels are arbitrary deterministic L-separated levels. -/
theorem s11_retained_block_tail {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {L : ℕ}
    (success : ℕ → ℕ → (Fin d → ℚ) → ℕ → Ω → Bool)
    (retained : ℕ → (Fin d → ℚ) → ℕ → Ω → Bool)
    (hs : ∀ C n z m, Measurable (success C n z m))
    (hr : ∀ C z m, Measurable (retained C z m))
    (hc : ∀ C z m, ∀ᵐ ω ∂P,
      Tendsto (fun n => success C n z m ω) atTop (𝓝 (retained C z m ω)))
    (hblock : S11AnnularBlockInput P L success) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C0 : ℕ, ∀ (z : Fin d → ℚ) (N : ℕ) (m : Fin N → ℕ),
      (∀ i j, i < j → m i + L ≤ m j) →
      P {ω | (((Finset.univ.filter (fun i => retained C0 z (m i) ω = true)).card : ℕ) : ℝ)
          < (N : ℝ) / 2} ≤ ENNReal.ofReal (2 * Real.exp (-B * N)) := by
  obtain ⟨C0, hC⟩ := hblock B hB
  refine ⟨C0, fun z N m hm => ?_⟩
  exact s11_finite_bit_probability_transfer P
    (fun n i => success C0 n z (m i)) (fun i => retained C0 z (m i))
    (fun n i => hs C0 n z (m i)) (fun i => hr C0 z (m i))
    (ae_all_iff.mpr fun i => hc C0 z (m i))
    (fun f => (((Finset.univ.filter (fun i => f i = true)).card : ℕ) : ℝ) < (N : ℝ) / 2)
    (hC z N m hm)

/-- Rational coding of the existing finite coordinate grid. Its real image is
literally `Osc.grid`; this is only a countable-coordinate adapter. -/
def s11RationalGrid (d R C k : ℕ) : Finset (Fin d → ℚ) :=
  let a : ℚ := ((2 : ℚ) ^ (2 * k))⁻¹ / C
  (Finset.univ : Finset (Fin d → Fin (⌊2 * (R : ℝ) / (a : ℝ)⌋₊ + 1))).image
    (fun n i => -(R : ℚ) + a * (n i : ℕ))

private theorem s11_ratPt_injective {d : ℕ} :
    Function.Injective (HigherDimLFPP.ratPt : (Fin d → ℚ) → Space d) := by
  intro x y h
  funext i
  have hi : (x i : ℝ) = (y i : ℝ) := by
    simpa only [HigherDimLFPP.ratPt] using congrArg (fun z : Space d => z i) h
  exact Rat.cast_injective hi

/-- No irrational centers are added by the real-grid adapter. -/
theorem s11RationalGrid_image (d R C k : ℕ) :
    (s11RationalGrid d R C k).image HigherDimLFPP.ratPt =
      HigherDimLFPP.Osc.grid 0 R ((1 / 2 : ℝ) ^ (2 * k) / C) := by
  have ha : ((((2 : ℚ) ^ (2 * k))⁻¹ / C : ℚ) : ℝ) =
      (1 / 2 : ℝ) ^ (2 * k) / C := by
    push_cast
    rw [one_div_pow]
    simp only [one_div]
  unfold s11RationalGrid
  dsimp only
  rw [ha, Finset.image_image]
  unfold HigherDimLFPP.Osc.grid
  congr 1
  funext n
  ext i
  simp [HigherDimLFPP.ratPt, HigherDimLFPP.Osc.gridPt]

/-- The rational grid has exactly the entropy estimate already proved for
the existing grid. -/
theorem s11RationalGrid_card (d R : ℕ) {C : ℕ} (hC : 0 < C) (k : ℕ) :
    ((s11RationalGrid d R C k).card : ℝ) ≤
      (2 * (R : ℝ) * C + 1) ^ d * Real.exp ((2 * d * Real.log 2) * k) := by
  have he : (s11RationalGrid d R C k).card =
      (HigherDimLFPP.Osc.grid (0 : Space d) R ((1 / 2 : ℝ) ^ (2 * k) / C)).card := by
    rw [← s11RationalGrid_image d R C k, Finset.card_image_of_injective _ s11_ratPt_injective]
  rw [he]
  exact e24_grid_card 0 (Nat.cast_nonneg R) (by exact_mod_cast hC) k

/-- The concrete grid entropy and summability argument for retained finite
block tails. All geometric and event parameters are held fixed here. -/
theorem s11_grid_density_from_tail {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {L Cg : ℕ} (hL : 0 < L) (hCg : 0 < Cg)
    (retained : (Fin d → ℚ) → ℕ → Ω → Bool) {B : ℝ} (hB : 0 ≤ B)
    (hgap : 2 * d * Real.log 2 < B * (1 / (L : ℝ)))
    (htail : ∀ (z : Fin d → ℚ) (N : ℕ) (m : Fin N → ℕ),
      (∀ i j, i < j → m i + L ≤ m j) →
      P {ω | (((Finset.univ.filter (fun i => retained z (m i) ω = true)).card : ℕ) : ℝ)
          < (N : ℝ) / 2} ≤ ENNReal.ofReal (2 * Real.exp (-B * N))) :
    ∀ᵐ ω ∂P, ∀ R : ℕ, ∀ᶠ k in atTop,
      ∀ z ∈ s11RationalGrid d (R + 1) Cg k,
        (1 / (4 * (L : ℝ))) * k ≤
          (((Finset.univ : Finset (Fin (k / L + 1))).filter
            (fun i => retained z (k + L * i.val) ω = true)).card : ℝ) := by
  apply ae_all_iff.mpr
  intro R
  have hevent := e24_eventually_all_net_points P
    (s11RationalGrid d (R + 1) Cg) (fun k => k / L + 1)
    (fun k z => {ω | (((Finset.univ : Finset (Fin (k / L + 1))).filter
      (fun i => retained z (k + L * i.val) ω = true)).card : ℝ) <
        ((k / L + 1 : ℕ) : ℝ) / 2})
    (D := (2 * ((R + 1 : ℕ) : ℝ) * Cg + 1) ^ d)
    (k := 2 * d * Real.log 2) (c := 1 / (L : ℝ)) (B := B)
    (by positivity) hB hgap (s11RationalGrid_card d (R + 1) hCg)
    (fun k => (e24_logarithmic_candidates hL k).1)
    (fun k z _ => ?_)
  · filter_upwards [hevent] with ω hω
    filter_upwards [hω] with k hk z hz
    have hb := le_of_not_gt (hk z hz)
    have hn := (e24_logarithmic_candidates hL k).1
    have hhalf : (1 / (4 * (L : ℝ))) * k ≤ ((k / L + 1 : ℕ) : ℝ) / 2 := by
      have hnon : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have he : (1 / (4 * (L : ℝ))) = (1 / (L : ℝ)) / 4 := by ring
      rw [he]
      nlinarith
    exact hhalf.trans hb
  · have hb := htail z (k / L + 1) (fun i => k + L * i.val)
      (fun i j hij => (e24_logarithmic_candidates hL k).2.2 i j hij)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
      (ENNReal.toReal_ofReal (by positivity))

/-- The single-center supplement uses the same C0, the same rate and the same
finite-block theorem. Its countable intersection includes every rational
center exactly, irrespective of membership in any spatial grid. -/
theorem s11_exact_rational_center_density {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {L : ℕ} (hL : 0 < L)
    (retained : (Fin d → ℚ) → ℕ → Ω → Bool) {B : ℝ} (hB : 0 ≤ B) (hBpos : 0 < B)
    (htail : ∀ (z : Fin d → ℚ) (N : ℕ) (m : Fin N → ℕ),
      (∀ i j, i < j → m i + L ≤ m j) →
      P {ω | (((Finset.univ.filter (fun i => retained z (m i) ω = true)).card : ℕ) : ℝ)
          < (N : ℝ) / 2} ≤ ENNReal.ofReal (2 * Real.exp (-B * N))) :
    ∀ᵐ ω ∂P, ∀ z : Fin d → ℚ, ∀ᶠ k in atTop,
      ((k / L + 1 : ℕ) : ℝ) / 2 ≤
        (((Finset.univ : Finset (Fin (k / L + 1))).filter
          (fun i => retained z (k + L * i.val) ω = true)).card : ℝ) := by
  apply ae_all_iff.mpr
  intro z
  have hLr : 0 < (L : ℝ) := by exact_mod_cast hL
  have hevent := e24_eventually_all_net_points P (fun _ => {z}) (fun k => k / L + 1)
    (fun k z => {ω | (((Finset.univ : Finset (Fin (k / L + 1))).filter
      (fun i => retained z (k + L * i.val) ω = true)).card : ℝ) <
        ((k / L + 1 : ℕ) : ℝ) / 2})
    (D := 1) (k := 0) (c := 1 / (L : ℝ)) (B := B)
    (by norm_num) hB (by positivity)
    (fun _ => by simp) (fun k => (e24_logarithmic_candidates hL k).1)
    (fun k z _ => ?_)
  · filter_upwards [hevent] with ω hω
    exact hω.mono fun k hk => le_of_not_gt (hk z (by simp))
  · have hb := htail z (k / L + 1) (fun i => k + L * i.val)
      (fun i j hij => (e24_logarithmic_candidates hL k).2.2 i j hij)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
      (ENNReal.toReal_ofReal (by positivity))

/-- Stages k_j=3^j separate annular working buffers. The strict inequality
holds for every later stage simultaneously, not only consecutive stages. -/
theorem s11_triadic_shell_separation {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∀ᶠ j : ℕ in atTop, ∀ i : ℕ, j < i →
      β * (1 / 2 : ℝ) ^ ((3 : ℕ) ^ i) <
        α * (1 / 2 : ℝ) ^ (2 * (3 : ℕ) ^ j) := by
  have h3 : Tendsto (fun j : ℕ => (3 : ℕ) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have ht : Tendsto (fun j : ℕ => β * (1 / 2 : ℝ) ^ ((3 : ℕ) ^ j)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).comp h3 |>.const_mul β
  filter_upwards [ht.eventually (gt_mem_nhds hα)] with j hj i hij
  have hpow : 3 * (3 : ℕ) ^ j ≤ (3 : ℕ) ^ i := by
    calc
      3 * (3 : ℕ) ^ j = (3 : ℕ) ^ (j + 1) := by rw [pow_succ]; omega
      _ ≤ (3 : ℕ) ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hhalf : (1 / 2 : ℝ) ^ ((3 : ℕ) ^ i) ≤
      (1 / 2 : ℝ) ^ (3 * (3 : ℕ) ^ j) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hpow
  calc
    β * (1 / 2 : ℝ) ^ ((3 : ℕ) ^ i) ≤
        β * (1 / 2 : ℝ) ^ (3 * (3 : ℕ) ^ j) :=
      mul_le_mul_of_nonneg_left hhalf hβ.le
    _ = (β * (1 / 2 : ℝ) ^ ((3 : ℕ) ^ j)) *
        (1 / 2 : ℝ) ^ (2 * (3 : ℕ) ^ j) := by
      rw [show 3 * (3 : ℕ) ^ j = (3 : ℕ) ^ j + 2 * (3 : ℕ) ^ j by omega, pow_add]
      ring
    _ < α * (1 / 2 : ℝ) ^ (2 * (3 : ℕ) ^ j) :=
      mul_lt_mul_of_pos_right hj (by positivity)

/-- A finite arbitrarily small pairwise-disjoint family follows from the
literal cubical shell estimates at stages 3^j. This is the deterministic
selection used after the probability-one grid event. -/
theorem s11_finite_disjoint_triadic_shells {d : ℕ} (x : Space d)
    (W : ℕ → Set (Space d)) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hW : ∀ᶠ j in atTop, ∀ y ∈ W j,
      (∃ i, α * (1 / 2 : ℝ) ^ (2 * (3 : ℕ) ^ j) ≤ |y i - x i|) ∧
      (∀ i, |y i - x i| ≤ β * (1 / 2 : ℝ) ^ ((3 : ℕ) ^ j)))
    (good : ℕ → Prop) (hgood : ∀ᶠ j in atTop, good j)
    (N : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ J : ℕ, (∀ i : Fin N, good (J + i.val)) ∧
      (∀ i : Fin N, W (J + i.val) ⊆ HigherDimLFPP.DGZ.obox x r) ∧
      Pairwise (fun i j : Fin N => Disjoint (W (J + i.val)) (W (J + j.val))) := by
  have h3 : Tendsto (fun j : ℕ => (3 : ℕ) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have ht : Tendsto (fun j : ℕ => β * (1 / 2 : ℝ) ^ ((3 : ℕ) ^ j)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).comp h3 |>.const_mul β
  obtain ⟨J, hJ⟩ := eventually_atTop.mp
    ((hW.and ((s11_triadic_shell_separation hα hβ).and (ht.eventually (gt_mem_nhds hr)))).and hgood)
  have hg := fun j hj => (hJ j hj).2
  have hJ := fun j hj => (hJ j hj).1
  refine ⟨J, (fun i => hg (J + i.val) (by omega)), ?_, ?_⟩
  · intro i y hy l
    exact ((hJ (J + i.val) (by omega)).1 y hy).2 l |>.trans_lt
      (hJ (J + i.val) (by omega)).2.2
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro y hyi hyj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · obtain ⟨l, hl⟩ := ((hJ (J + i.val) (by omega)).1 y hyi).1
      have hu := ((hJ (J + j.val) (by omega)).1 y hyj).2 l
      have hs := (hJ (J + i.val) (by omega)).2.1 (J + j.val) (by omega)
      linarith
    · obtain ⟨l, hl⟩ := ((hJ (J + j.val) (by omega)).1 y hyj).1
      have hu := ((hJ (J + i.val) (by omega)).1 y hyi).2 l
      have hs := (hJ (J + j.val) (by omega)).2.1 (J + i.val) (by omega)
      linarith

/-- A retained dyadic annulus uses the existing enhanced-coordinate index;
the tag records its logarithmic radius and does not create a new carrier. -/
def s11DyadicAnnulus {d : ℕ} (z : Fin d → ℚ) (m : ℕ) : S11AnnularIndex d :=
  (z, ⟨((2 : ℚ) ^ m)⁻¹, by positivity⟩, m)

/-- The literal open inner hole for a fixed positive rational template factor. -/
def s11AnnularInner {d : ℕ} (a : {r : ℚ // 0 < r})
    (A : S11AnnularIndex d) : RationalCube d :=
  (A.1, ⟨a.1 * A.2.1.1, mul_pos a.2 A.2.1.2⟩)

/-- A successful grid annulus can be chosen around every point of the box,
with the finest-stage coordinate displacement bound. No recentering of a
success event is used. -/
theorem s11_successful_stage_at_point {d L Cg R : ℕ} (hL : 0 < L) (hCg : 0 < Cg)
    (success : (Fin d → ℚ) → ℕ → Prop) (k : ℕ)
    (hstage : ∀ z ∈ s11RationalGrid d R Cg k,
      0 < (((Finset.univ : Finset (Fin (k / L + 1))).filter
          (fun i => success z (k + L * i.val))).card : ℝ))
    (x : Space d) (hx : x ∈ HigherDimLFPP.Osc.box 0 R) :
    ∃ (z : Fin d → ℚ) (m : ℕ),
      k ≤ m ∧ m ≤ 2 * k ∧ success z m ∧
      ∀ i, |x i - HigherDimLFPP.ratPt z i| < (1 / 2 : ℝ) ^ (2 * k) / Cg := by
  let mesh : ℝ := (1 / 2 : ℝ) ^ (2 * k) / Cg
  have hmesh : 0 < mesh := by dsimp [mesh]; positivity
  let z := HigherDimLFPP.Osc.gridOf (0 : Space d) R mesh x
  have hz : z ∈ HigherDimLFPP.Osc.grid 0 R mesh :=
    HigherDimLFPP.Osc.gridOf_mem_grid 0 hmesh hx
  rw [show mesh = (1 / 2 : ℝ) ^ (2 * k) / Cg from rfl,
    ← s11RationalGrid_image] at hz
  obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hz
  have hpos := hstage q hq
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by exact_mod_cast hpos)
  refine ⟨q, k + L * i.val, (e24_logarithmic_candidates hL k).2.1 i |>.1,
    (e24_logarithmic_candidates hL k).2.1 i |>.2, (Finset.mem_filter.mp hi).2, ?_⟩
  intro l
  have he := HigherDimLFPP.Osc.gridOf_coord 0 hmesh hx l
  rw [heq]
  exact abs_lt.mpr ⟨by linarith [he.1], he.2⟩

/-- Radial working-buffer bounds become shells about the surrounded point.
The bounds are literal coordinate-cube inequalities, so they also cover the
open enlarged working buffer when it has the stipulated radial margins. -/
theorem s11_working_shell_at_point {d : ℕ} (a : {r : ℚ // 0 < r})
    {b : ℝ} (hb : 0 < b) {Cg k m : ℕ} (hCg : 0 < Cg)
    (hmesh : 1 / (Cg : ℝ) ≤ (a.1 : ℝ) / 4)
    (z : Fin d → ℚ) (x : Space d) (hkm : k ≤ m) (hmk : m ≤ 2 * k)
    (hz : ∀ i, |x i - HigherDimLFPP.ratPt z i| < (1 / 2 : ℝ) ^ (2 * k) / Cg)
    (work : S11AnnularIndex d → Set (Space d))
    (hwork : ∀ A y, y ∈ work A →
      (∃ i, (a.1 : ℝ) * (A.2.1.1 : ℝ) ≤ |y i - HigherDimLFPP.ratPt A.1 i|) ∧
      (∀ i, |y i - HigherDimLFPP.ratPt A.1 i| ≤ b * (A.2.1.1 : ℝ))) :
    x ∈ (s11AnnularInner a (s11DyadicAnnulus z m)).openSet ∧
      ∀ y ∈ work (s11DyadicAnnulus z m),
        (∃ i, ((a.1 : ℝ) / 2) * (1 / 2 : ℝ) ^ (2 * k) ≤ |y i - x i|) ∧
        (∀ i, |y i - x i| ≤ (b + (a.1 : ℝ)) * (1 / 2 : ℝ) ^ k) := by
  have ha : (0 : ℝ) < a.1 := by exact_mod_cast a.2
  have hcast : (((s11DyadicAnnulus z m).2.1.1 : ℚ) : ℝ) = (1 / 2 : ℝ) ^ m := by
    simp [s11DyadicAnnulus, one_div_pow]
  have hrlo : (1 / 2 : ℝ) ^ (2 * k) ≤ (1 / 2 : ℝ) ^ m :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hmk
  have hrhi : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hkm
  have he (i : Fin d) : |x i - HigherDimLFPP.ratPt z i| ≤
      ((a.1 : ℝ) / 4) * (1 / 2 : ℝ) ^ m := by
    calc
      _ ≤ (1 / 2 : ℝ) ^ (2 * k) / Cg := (hz i).le
      _ = (1 / (Cg : ℝ)) * (1 / 2 : ℝ) ^ (2 * k) := by ring
      _ ≤ ((a.1 : ℝ) / 4) * (1 / 2 : ℝ) ^ (2 * k) :=
        mul_le_mul_of_nonneg_right hmesh (by positivity)
      _ ≤ ((a.1 : ℝ) / 4) * (1 / 2 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_left hrlo (by positivity)
  refine ⟨?_, fun y hy => ?_⟩
  · intro i
    change |x i - HigherDimLFPP.ratPt z i| < ((a.1 * ((2 : ℚ) ^ m)⁻¹ : ℚ) : ℝ)
    have hrad : ((a.1 * ((2 : ℚ) ^ m)⁻¹ : ℚ) : ℝ) =
        (a.1 : ℝ) * (1 / 2 : ℝ) ^ m := by push_cast; simp [one_div_pow]
    rw [hrad]
    nlinarith [he i, pow_pos (by norm_num : (0 : ℝ) < 1 / 2) m]
  · obtain ⟨⟨i, hi⟩, hu⟩ := hwork _ y hy
    rw [hcast] at hi hu
    change (∀ i, |y i - HigherDimLFPP.ratPt z i| ≤ b * (1 / 2 : ℝ) ^ m) at hu
    change (a.1 : ℝ) * (1 / 2 : ℝ) ^ m ≤ |y i - HigherDimLFPP.ratPt z i| at hi
    constructor
    · refine ⟨i, ?_⟩
      have ht := abs_sub_le (y i) (x i) (HigherDimLFPP.ratPt z i)
      have hnon : 0 ≤ (a.1 : ℝ) * (1 / 2 : ℝ) ^ m := by positivity
      nlinarith [he i, mul_le_mul_of_nonneg_left hrlo ha.le]
    · intro i
      have ht := abs_sub_le (y i) (HigherDimLFPP.ratPt z i) (x i)
      rw [abs_sub_comm (HigherDimLFPP.ratPt z i) (x i)] at ht
      have hu' := hu i
      have hh := mul_le_mul_of_nonneg_left hrhi (show 0 ≤ b + (a.1 : ℝ) by positivity)
      have hnon : 0 ≤ (a.1 : ℝ) * (1 / 2 : ℝ) ^ m := by positivity
      nlinarith [he i]

/-- SV-11.3, the deterministic every-point conclusion on the common grid
success event. The shell margins apply to the actual enlarged working sets.
The result is universal in x before any finite annuli are selected. -/
theorem s11_successful_annuli_every_point {d L Cg : ℕ}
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
    success A.1 A.2.2 ∧ x ∈ (s11AnnularInner a A).openSet ∧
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
    exact ⟨s11DyadicAnnulus z m, hs, hh.1, hh.2⟩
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
    (fun j => success (A j).1 (A j).2.2 ∧ x ∈ (s11AnnularInner a (A j)).openSet)
    (hprop.mono fun _ h => ⟨h.1, h.2.1⟩) N hr
  exact ⟨fun i => A (J + i.val), (fun i => (hgood i).1),
    (fun i => (hgood i).2), hsub, hdisj⟩

/-- The exact-center supplement yields arbitrarily many disjoint successful
annuli centered exactly at each rational point, inside every positive cube.
This is the form used for deterministic rational menus in SV-11.9–10. -/
theorem s11_exact_center_disjoint_annuli {d L Cg : ℕ}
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
        (∀ i, (ann i).1 = z) ∧ (∀ i, success (ann i).1 (ann i).2.2) ∧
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
  exact ⟨fun i => s11DyadicAnnulus z (m (J + i.val)), (fun _ => rfl),
    (fun i => (hg i).1), (fun i => (hg i).2), hsub, hdisj⟩

/-- The same exact-center choice can enforce every eventual deterministic
level property. Applying this to the realized menu errors gives N disjoint
successful p-centered annuli with every error below a prescribed accuracy. -/
theorem s11_exact_center_disjoint_annuli_with_property {d L Cg : ℕ}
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
        (∀ i, (ann i).1 = z) ∧ (∀ i, success (ann i).1 (ann i).2.2) ∧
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
  obtain ⟨ann, hz, hs, hi, hw, hd⟩ := s11_exact_center_disjoint_annuli hL hCg a hb hmesh
    (fun z m => success z m ∧ good z m) (by convert hc) work hwork z N r hr
  exact ⟨ann, hz, (fun i => (hs i).1), (fun i => (hs i).2), hi, hw, hd⟩

/-- SV-11.3 on one common probability-one event: fixed L, then one success
parameter C0 and deterministic positive grid density, all-point disjoint
shrinking annuli, and exact rational-center density. All conclusions use the
same retained bits and the same success constant. -/
theorem s11_annular_density_on_coupling {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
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
  exact ⟨hg, s11_successful_annuli_every_point hL hCg a hb hmesh
    (fun z m => retained C0 z m ω = true) (by convert hg) work hwork, he⟩

end PositiveQMetric
#print axioms PositiveQMetric.s11_finite_bit_probability_transfer
#print axioms PositiveQMetric.s11_retained_block_tail

#print axioms PositiveQMetric.s11_annular_density_on_coupling
#print axioms PositiveQMetric.s11_successful_annuli_every_point
#print axioms PositiveQMetric.s11_exact_rational_center_density

#print axioms PositiveQMetric.s11_exact_center_disjoint_annuli

#print axioms PositiveQMetric.s11_exact_center_disjoint_annuli_with_property
