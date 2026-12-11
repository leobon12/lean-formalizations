import PositiveQMetric.S21.T21R5R2
import PositiveQMetric.Prelim.E24DenseLabels
import PositiveQMetric.Prelim.E24StrongLabels
import PositiveQMetric.Field.AnnularBounded
import PositiveQMetric.S15.BridgedShellDensity
import PositiveQMetric.S09.R7Consumers
import PositiveQMetric.A112.Interfaces.TransferInputs
import PositiveQMetric.S08.VertexUnits

/-!
# T3-T21R5W2F: the working-field and environment conjuncts of the transfer-count bundle

Target (FINISHING-PLAN T3): the conjuncts of `T21R5InputR3` (identical to `T21R5InputR2`'s)
```
∃ Work G Jf εS, 0 < εS ∧ T21R5DenseWorkingAt (normLGFLaw p.d) Work G 1 ∧ (Jf density) ∧
  (grid support) ∧ (∀ ηU > 0, ∃ εU > 0, ∀ ε ∈ Ioo 0 εU,
    normLGFLaw p.d {g | ¬ S21UpperEnv p (Ecan g).toExtMetric g (Work g) C κ lam a ρm (Jf ε)} ≤ ηU)
```
Part 1 (this section): **Lemma 2.9 on T21-R5's level grids.** E-24's dense engine
(`e24_dense_label_concentration`) puts its labels at the points of one fine net, at every level.
The bundle's labels must sit on the level-`j` grid of spacing `64^j/4`. The nearest level-`j` grid
site of a net point is at cubical distance `≤ 64^j/8`, i.e. Euclidean distance `≤ √d·64^j/8`;
a label event local on the Euclidean annulus `ann s (a 64^j) (b 64^j)` about that site is then
local on `ann g ((a - √d/8) 64^j) ((b + √d/8) 64^j)` about the net point, which is an annulus only
when `a > √d/8`. This is the condition of `t21r5w2_grid_dense` below.

Main results.
* `t21r5w2_workEnv`: for a canonical strong rule and `C > 0`, **for every `d`, on the face
  Lemma 12.9 (`T21R5W2FaceShellInput`)**, there are `q₀ > 0`, `κ > 0`, `λ = 4096`, `a > 0`
  (before `ρm`) such that for every `ρm > 0`, every certificate family `W₀` of the step part (local
  on the label domain `t21r5w2V z 64^j`, marginal `≤ q₀`) and every `Jf` with `Jf ε ⊆ Win(ε,1)`,
  `|Jf ε| > |Win|/4`, the shared labels `t21r5w2Work p Ecan a W₀` (grid site ∧ `W₀` ∧ own
  middle-shell crossing) satisfy the four conjuncts with `G = univ`. `t21r5w2_workEnv_bundle` is
  the bundle-shaped instance (`W₀ ≡ True`, `Jf ε = Win(ε,1)`, `εS = 1/64`).
* `t21r5w2_dense2` (conjunct 1, every `d`), `t21r5w2_env` (conjunct 4, from Lemma 12.9 at every
  centre `‖z‖_∞ ≤ 5`), `t21r5w2_shellAll` (Lemma 12.9 at interior centres from `0 < Q`,
  `t21r5w2_localShell_interior`, plus the face input). The `_lt64` variants and
  `t21r5w2_grid_dense` / `t21r5w2_dense` are the simpler route for `d < 64` (nearest site,
  Euclidean label annuli).

Findings (report `planning/reports/T3-T21R5W2F.md`): **A** the labels must be dense up to the faces
of `cappedConstraint 0 1`, so `S21UpperEnv` needs the constrained all-arm event about sites whose
shells straddle a face, which T12-LS's Lemma 12.9 (centres whose `13·64^j`-ball lies in the
constraint) does not give; **B** with the grid spacing `64^j/4` the nearest site of a net point
can have the net point on its unit sphere `∂B(s, 64^j)` once `d ≥ 64` (E-24's common-centre
decoupling then fails); repaired by `t21r5w2_exists_goodSite` (one or two grid steps in one
coordinate) and the label domain `t21r5w2V`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter
open HigherDimLQGMetric
open scoped ENNReal

namespace PositiveQMetric

/-! ### The nearest level-`j` grid site -/

/-- `exists_gridPoint_near` with the slack `u/2` in the box: a point of cubical radius
`≤ 4 + u/2` has a grid point of `gridIndex d (⌈4/u⌉₊ + 1)` within cubical distance `u/2`. -/
theorem t21r5w2_exists_gridPoint_near {d : ℕ} {u : ℝ} (hu : 0 < u) {x : Space d}
    (hx : cubicalRadius x ≤ 4 + u / 2) :
    ∃ k ∈ gridIndex d (⌈4 / u⌉₊ + 1), cubicalRadius (x - gridPoint u k) ≤ u / 2 := by
  let k : Fin d → ℤ := fun i => round (x i / u)
  have hxi : ∀ i, |x i| ≤ 4 + u / 2 := by
    intro i
    have := norm_le_pi_norm (fun j : Fin d => x j) i
    rw [Real.norm_eq_abs] at this
    exact this.trans hx
  refine ⟨k, ?_, ?_⟩
  · rw [gridIndex, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have h1 := abs_sub_round (x i / u)
    have h2 : |x i / u| ≤ 4 / u + 1 / 2 := by
      rw [abs_div, abs_of_pos hu, div_le_iff₀ hu]
      have := hxi i
      have e : (4 / u + 1 / 2) * u = 4 + u / 2 := by field_simp
      rw [e]; exact this
    have h3 : 4 / u ≤ (⌈4 / u⌉₊ : ℝ) := Nat.le_ceil _
    rw [abs_le] at h1 h2
    constructor
    · have : (-(((⌈4 / u⌉₊ + 1 : ℕ) : ℤ) : ℝ)) ≤ (round (x i / u) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    · have : (round (x i / u) : ℝ) ≤ (((⌈4 / u⌉₊ + 1 : ℕ) : ℤ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
  · unfold cubicalRadius
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have h1 := abs_sub_round (x i / u)
    have e : (x - gridPoint u k) i = x i - (round (x i / u) : ℝ) * u := by
      simp [gridPoint, k]
    rw [Real.norm_eq_abs, e]
    have e2 : x i - (round (x i / u) : ℝ) * u = (x i / u - round (x i / u)) * u := by
      field_simp
    rw [e2, abs_mul, abs_of_pos hu]
    nlinarith

/-- The level-`j` grid site attached to a point `g` (when one is within `64^j/8`). -/
def t21r5w2HasSite (d : ℕ) (j : ℤ) (g : Space d) : Prop :=
  ∃ s ∈ t21r5wGrid d j, cubicalRadius (g - s) ≤ (64 : ℝ) ^ j / 8

open Classical in
/-- The bad event of the attached grid site (empty when there is none). -/
def t21r5w2SiteBad {d : ℕ} {Ω : Type*} (bad : Space d → ℤ → Set Ω) (g : Space d) (j : ℤ) :
    Set Ω :=
  if h : t21r5w2HasSite d j g then bad h.choose j else ∅

theorem t21r5w2_hasSite_of_le {d : ℕ} (j : ℤ) {g : Space d}
    (hg : cubicalRadius g ≤ 4 + (64 : ℝ) ^ j / 8) : t21r5w2HasSite d j g := by
  have hu : (0 : ℝ) < (64 : ℝ) ^ j / 4 := by positivity
  have hg' : cubicalRadius g ≤ 4 + (64 : ℝ) ^ j / 4 / 2 := by
    have : (64 : ℝ) ^ j / 4 / 2 = (64 : ℝ) ^ j / 8 := by ring
    rw [this]; exact hg
  obtain ⟨k, hk, hnear⟩ := t21r5w2_exists_gridPoint_near hu hg'
  refine ⟨gridPoint ((64 : ℝ) ^ j / 4) k, Finset.mem_image_of_mem _ hk, ?_⟩
  have : (64 : ℝ) ^ j / 4 / 2 = (64 : ℝ) ^ j / 8 := by ring
  rw [← this]; exact hnear

/-- Euclidean annuli about a site at cubical distance `≤ r/8` from `g` lie in a wider annulus
about `g`. -/
theorem t21r5w2_ann_shift {d : ℕ} {a b r : ℝ} (_hr : 0 < r) {g s : Space d}
    (hs : cubicalRadius (g - s) ≤ r / 8) :
    ann s (a * r) (b * r) ⊆
      ann g ((a - Real.sqrt d / 8) * r) ((b + Real.sqrt d / 8) * r) := by
  intro y hy
  change a * r < ‖y - s‖ ∧ ‖y - s‖ < b * r at hy
  change (a - Real.sqrt d / 8) * r < ‖y - g‖ ∧ ‖y - g‖ < (b + Real.sqrt d / 8) * r
  have hgs : ‖g - s‖ ≤ Real.sqrt d / 8 * r := by
    have h1 := norm_le_sqrt_mul_cubicalRadius (g - s)
    have h2 := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg (d : ℝ))
    nlinarith
  have t1 := norm_sub_le (y - g) (s - g)
  have t2 := norm_sub_le (y - s) (g - s)
  have e1 : y - g - (s - g) = y - s := by abel
  have e2 : y - s - (g - s) = y - g := by abel
  rw [e1, norm_sub_rev s g] at t1
  rw [e2] at t2
  constructor <;> nlinarith

/-- **Locality of the attached site's event** about `g`. -/
theorem t21r5w2_siteBad_local {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → DistRd d) {a b : ℝ} (bad : Space d → ℤ → Set Ω)
    (hloc : ∀ z j, ∃ E : Set Ω,
      MeasurableSet[restrictionSigma h (ann z (a * (64 : ℝ) ^ j) (b * (64 : ℝ) ^ j))] E ∧
        bad z j =ᵐ[P] E) (g : Space d) (j : ℤ) :
    ∃ E : Set Ω, MeasurableSet[restrictionSigma h
        (ann g ((a - Real.sqrt d / 8) * (64 : ℝ) ^ j) ((b + Real.sqrt d / 8) * (64 : ℝ) ^ j))] E ∧
      t21r5w2SiteBad bad g j =ᵐ[P] E := by
  classical
  unfold t21r5w2SiteBad
  split_ifs with hs
  · obtain ⟨E, hE, hEq⟩ := hloc hs.choose j
    refine ⟨E, restrictionSigma_mono h (t21r5w2_ann_shift (by positivity) hs.choose_spec.2) E hE,
      hEq⟩
  · exact ⟨∅, @MeasurableSet.empty _ (restrictionSigma h _), ae_eq_refl _⟩

theorem t21r5w2_siteBad_marg {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (bad : Space d → ℤ → Set Ω) (j : ℤ) {q : ℝ≥0∞}
    (hmarg : ∀ z ∈ t21r5wGrid d j, P (bad z j) ≤ q) (g : Space d) :
    P (t21r5w2SiteBad bad g j) ≤ q := by
  classical
  unfold t21r5w2SiteBad
  split_ifs with hs
  · exact hmarg _ hs.choose_spec.1
  · simp

/-! ### Lemma 2.9 on the level grids -/

open Classical in
/-- **Lemma 2.9's all-point form with labels on T21-R5's level grids** (radius `1`). For events
`bad z j` a.e. measurable for the field on the Euclidean annulus `ann z (a 64^j) (b 64^j)` modulo
constants, with `√d/8 < a < b`: if every marginal failure at a **grid site** of a level of `J` is
`≤ q₀` and `J` has more than a quarter of the levels of `Win(ε,1)`, then outside probability
`≤ Cc e^{-|J|}` every point of `cappedConstraint 0 1` has, at least at half of the levels of `J`,
a **level-`j` grid site** within cubical distance `64^j/2` whose event fails. Proof: E-24's net
argument (`e24_dense_label_concentration`) with the label of a net point `g` at level `j` read at
the grid site attached to `g` (`t21r5w2SiteBad`), and E-24's colour bound for the shifted annuli
`ann g ((a - √d/8) 64^j) ((b + √d/8) 64^j)` (`t21r5w2_siteBad_local`). -/
theorem t21r5w2_grid_dense {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : Real.sqrt d / 8 < a)
    (hab : a < b) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ ≤ 1 ∧ ∃ Cc : ℝ, 0 < Cc ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∀ bad : Space d → ℤ → Set Ω,
      (∀ z j, ∃ E : Set Ω,
        MeasurableSet[restrictionSigma h (ann z (a * (64 : ℝ) ^ j) (b * (64 : ℝ) ^ j))] E ∧
          bad z j =ᵐ[P] E) →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 64 → ∀ J : Set ℤ,
      J ⊆ scaleWin ε 1 →
      (1 / 4 : ℝ) * ((scaleWin ε 1).ncard : ℝ) < (J.ncard : ℝ) →
      (∀ j ∈ J, ∀ z ∈ t21r5wGrid d j, P (bad z j) ≤ ENNReal.ofReal q₀) →
      P {ω | ¬ ∀ x ∈ cappedConstraint (0 : Space d) 1,
        J.ncard ≤ 2 * {j ∈ J | ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
          (z ∈ t21r5wGrid d j ∧ ω ∉ bad z j)}.ncard} ≤
        ENNReal.ofReal (Cc * Real.exp (-(J.ncard : ℝ))) := by
  have hs0 : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
  have ha' : 0 < a - Real.sqrt d / 8 := by linarith
  have hab' : a - Real.sqrt d / 8 < b + Real.sqrt d / 8 := by linarith
  obtain ⟨ℓ, hℓ, hcol⟩ := e24_color_intersection_bound hd ha' hab'
  set θ : ℝ := Real.exp (-1) / (2 * (64 : ℝ) ^ (8 * d)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by positivity)]
    have h1 := Real.exp_le_one_iff.2 (by norm_num : (-1 : ℝ) ≤ 0)
    have h2 : (1 : ℝ) ≤ (64 : ℝ) ^ (8 * d) := one_le_pow₀ (by norm_num)
    nlinarith
  have hq0 : θ ^ (4 * ℓ) ≤ 1 := pow_le_one₀ hθ0.le hθ1
  refine ⟨θ ^ (4 * ℓ), by positivity, hq0, (4 * (17 * 64 ^ 2)) ^ d, by positivity, ?_⟩
  intro Ω _ P _ h hh bad hloc ε hε hε64 J hJW hJcard hmarg
  have hR : (0 : ℝ) < 1 := one_pos
  have hWfin := s4c_scaleWin_finite hε hR
  have hJfin : J.Finite := hWfin.subset hJW
  set Jf := hJfin.toFinset with hJf
  have hJncard : J.ncard = Jf.card := Set.ncard_eq_toFinset_card J hJfin
  set jtop : ℤ := ⌊Real.logb 64 (ε * 1)⌋ with hjtop
  have hJtop : ∀ j ∈ Jf, j ≤ jtop := by
    intro j hj
    have hjW := hJW (hJfin.mem_toFinset.1 hj)
    rw [s4c_scaleWin_eq_Icc hε hR] at hjW
    exact hjW.2
  set τ : ℝ := ε ^ 2 / 8 with hτ
  have hτ0 : 0 < τ := by positivity
  set G := HigherDimLFPP.Osc.grid (0 : Space d) 4 τ with hG
  let bad' : Space d → ℤ → Set Ω := t21r5w2SiteBad bad
  let Fail : Space d → Set Ω := fun g =>
    {ω | ¬ (Jf.card ≤ 2 * (Jf.filter (fun j => ω ∉ bad' g j)).card)}
  have hcover : {ω | ¬ ∀ x ∈ cappedConstraint (0 : Space d) 1,
      J.ncard ≤ 2 * {j ∈ J | ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
        (z ∈ t21r5wGrid d j ∧ ω ∉ bad z j)}.ncard} ⊆ ⋃ g ∈ G, Fail g := by
    intro ω hω
    by_contra hnot
    apply hω
    intro x hx
    simp only [mem_iUnion₂, not_exists] at hnot
    have hx4 : cubicalRadius x ≤ 4 := by
      have := hx.2; rw [sub_zero, mul_one] at this; exact this
    have hxbox : x ∈ HigherDimLFPP.Osc.box (0 : Space d) 4 := by
      intro i
      have h1 : ‖(fun k : Fin d => x k) i‖ ≤ cubicalRadius x :=
        norm_le_pi_norm (fun k : Fin d => x k) i
      simp only [Real.norm_eq_abs] at h1
      simpa using h1.trans hx4
    set g := HigherDimLFPP.Osc.gridOf (0 : Space d) 4 τ x with hg
    have hgG : g ∈ G := HigherDimLFPP.Osc.gridOf_mem_grid _ hτ0 hxbox
    have hgood := hnot g hgG
    simp only [Fail, mem_ofPred_eq, not_not] at hgood
    have hclose : cubicalRadius (x - g) < τ := by
      unfold cubicalRadius
      rw [pi_norm_lt_iff hτ0]
      intro i
      obtain ⟨h1, h2⟩ := HigherDimLFPP.Osc.gridOf_coord _ hτ0 hxbox i
      rw [Real.norm_eq_abs, abs_lt]
      have e : (x - g) i = x i - g i := rfl
      constructor <;> linarith
    have hgρ : cubicalRadius g ≤ cubicalRadius x + τ := by
      have h1 := s21_cubicalRadius_sub_le' x (x - g)
      rw [show x - (x - g) = g by abel] at h1
      linarith
    have hsubset : ((Jf.filter (fun j => ω ∉ bad' g j) : Finset ℤ) : Set ℤ) ⊆
        {j ∈ J | ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
          (z ∈ t21r5wGrid d j ∧ ω ∉ bad z j)} := by
      intro j hj
      rw [Finset.coe_filter] at hj
      obtain ⟨hjJ, hjb⟩ := hj
      have hjJ' := hJfin.mem_toFinset.1 hjJ
      have hlow : ε ^ 2 * 1 ≤ (64 : ℝ) ^ j := (hJW hjJ').1
      have hτj : τ ≤ (64 : ℝ) ^ j / 8 := by rw [hτ]; linarith
      have hsite : t21r5w2HasSite d j g := t21r5w2_hasSite_of_le j (by linarith)
      have hb' : bad' g j = bad hsite.choose j := by
        simp only [bad', t21r5w2SiteBad, dif_pos hsite]
      rw [hb'] at hjb
      refine ⟨hjJ', hsite.choose, ?_, hsite.choose_spec.1, hjb⟩
      have h2 : cubicalRadius (x - hsite.choose) ≤
          cubicalRadius (x - g) + cubicalRadius (g - hsite.choose) := by
        have := norm_add_le (fun i : Fin d => (x - g) i) (fun i : Fin d => (g - hsite.choose) i)
        have e : (fun i : Fin d => (x - g) i) + (fun i : Fin d => (g - hsite.choose) i) =
            fun i : Fin d => (x - hsite.choose) i := by
          funext i; simp
        rw [e] at this
        exact this
      have h3 := hsite.choose_spec.2
      have hpos : (0 : ℝ) < (64 : ℝ) ^ j := by positivity
      linarith
    have hfin : {j ∈ J | ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
        (z ∈ t21r5wGrid d j ∧ ω ∉ bad z j)}.Finite := hJfin.subset fun j hj => hj.1
    have hle := Set.ncard_le_ncard hsubset hfin
    rw [Set.ncard_coe_finset] at hle
    rw [hJncard]
    omega
  have hq1 : ENNReal.ofReal (θ ^ (4 * ℓ)) ≤ 1 := ENNReal.ofReal_le_one.2 hq0
  have hcenter : ∀ g, P (Fail g) ≤
      2 ^ Jf.card * (ENNReal.ofReal (θ ^ (4 * ℓ))) ^ ((Jf.card : ℝ) / (4 * ℓ)) := by
    intro g
    apply e24_center_failure_bound P hℓ (bad' g) hq1 Jf
    intro T hT
    exact hcol P h hh g jtop (bad' g) (t21r5w2_siteBad_local P h bad hloc g) _ hq1 T
      (fun j hj => hJtop j (hT hj))
      (fun j hj => t21r5w2_siteBad_marg P bad j
        (fun z hz => hmarg j (hJfin.mem_toFinset.1 (hT hj)) z hz) g)
  have hpow : (ENNReal.ofReal (θ ^ (4 * ℓ))) ^ ((Jf.card : ℝ) / (4 * ℓ)) =
      ENNReal.ofReal θ ^ Jf.card := by
    rw [ENNReal.ofReal_pow hθ0.le, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_natCast]
    congr 1
    have : ((ℓ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne'
    push_cast
    field_simp
  have hGcard : (G.card : ℝ) ≤ 4 ^ d * (16 / ε ^ 2 + 1) ^ d := by
    have hc := HigherDimLFPP.Osc.card_grid_le (0 : Space d) (by positivity : (0 : ℝ) ≤ 4) hτ0
    have e : 2 * 4 / τ = 64 / ε ^ 2 := by
      rw [hτ]
      field_simp
      ring
    rw [e] at hc
    refine hc.trans ?_
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have : (0 : ℝ) < ε ^ 2 := by positivity
    rw [mul_add, mul_one, show (4 : ℝ) * (16 / ε ^ 2) = 64 / ε ^ 2 by ring]
    linarith
  have hreal := e24_grid_union_real (d := d) (n := Jf.card) hε (by linarith)
    (s4c_scaleWin_count hε hε64 hR) (by rw [← hJncard]; exact hJcard)
  calc P {ω | ¬ ∀ x ∈ cappedConstraint (0 : Space d) 1,
        J.ncard ≤ 2 * {j ∈ J | ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
          (z ∈ t21r5wGrid d j ∧ ω ∉ bad z j)}.ncard}
      ≤ P (⋃ g ∈ G, Fail g) := measure_mono hcover
    _ ≤ ∑ g ∈ G, P (Fail g) := measure_biUnion_finset_le G _
    _ ≤ ∑ _g ∈ G, 2 ^ Jf.card * ENNReal.ofReal θ ^ Jf.card :=
        Finset.sum_le_sum fun g _ => (hcenter g).trans_eq (by rw [hpow])
    _ = ENNReal.ofReal (G.card * (2 * θ) ^ Jf.card) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_pow, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_pow hθ0.le, ENNReal.ofReal_ofNat]
    _ ≤ ENNReal.ofReal ((4 * (17 * 64 ^ 2)) ^ d * Real.exp (-(J.ncard : ℝ))) := by
        apply ENNReal.ofReal_le_ofReal
        rw [hJncard, mul_pow (4 : ℝ) (17 * 64 ^ 2 : ℝ) d, mul_assoc]
        calc (G.card : ℝ) * (2 * θ) ^ Jf.card
            ≤ 4 ^ d * (16 / ε ^ 2 + 1) ^ d * (2 * θ) ^ Jf.card :=
              mul_le_mul_of_nonneg_right hGcard (by positivity)
          _ = 4 ^ d * ((16 / ε ^ 2 + 1) ^ d * (2 * θ) ^ Jf.card) := by ring
          _ ≤ 4 ^ d * ((17 * 64 ^ 2) ^ d * Real.exp (-(Jf.card : ℝ))) :=
              mul_le_mul_of_nonneg_left hreal (by positivity)

/-! ### The own-region crossing event: locality on a thinner annulus, marginal, clause 3 -/

/-- The Euclidean annulus `ann z (a R) ((4√d+1) R)` as an open set. -/
def t21r5w2Ann (d : ℕ) (z : Space d) (a R : ℝ) : TopologicalSpace.Opens (Space d) :=
  ⟨HigherDimLQGMetric.ann z (a * R) ((4 * Real.sqrt d + 1) * R), HigherDimLQGMetric.isOpen_ann _ _ _⟩

theorem t21r5w2_sphere_subset_ann {d : ℕ} (hd : 1 ≤ d) (z : Space d) {a R : ℝ} (ha1 : a < 1)
    (hR : 0 < R) : Metric.sphere z R ⊆ (t21r5w2Ann d z a R : Set (Space d)) := by
  intro x hx
  rw [Metric.mem_sphere, dist_eq_norm] at hx
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast hd)
  exact ⟨by rw [hx]; nlinarith, by rw [hx]; nlinarith⟩

theorem t21r5w2_middleShell_subset_ann {d : ℕ} (z : Space d) {a R : ℝ} (ha1 : a < 1)
    (hR : 0 < R) : e24MiddleShell z R ⊆ (t21r5w2Ann d z a R : Set (Space d)) := by
  intro x hx
  obtain ⟨h1, h2⟩ := hx
  have hn1 := cubicalRadius_le_norm (x - z)
  have hn2 := norm_le_sqrt_mul_cubicalRadius (x - z)
  have hs : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  refine ⟨by nlinarith, ?_⟩
  calc ‖x - z‖ ≤ Real.sqrt d * cubicalRadius (x - z) := hn2
    _ ≤ Real.sqrt d * (2 * R) := mul_le_mul_of_nonneg_left h2 hs
    _ < (4 * Real.sqrt d + 1) * R := by nlinarith

open Assembly Interfaces in
attribute [local instance] epigraphBorel in
/-- **Locality of the lower-crossing event on `ann z (a 64^j) ((4√d+1) 64^j)` for any `a < 1`**
(E-24's `e24_crossingEventLocal_of_balls`, whose annulus has `a = 1/8`; the proof only needs the
unit sphere `∂B(z, 64^j)` and the middle shell inside the annulus). -/
theorem t21r5w2_crossingEventLocal (p : Parameters) {A : Rule p} (hApre : PreStrong p A)
    (hballs : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (A h).toExtMetric) (c : ℝ → ℝ)
    {a : ℝ} (ha1 : a < 1) (m : ℝ) (z : Space p.d) (j : ℤ) :
    ∃ F : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
        (HigherDimLQGMetric.ann z (a * (64 : ℝ) ^ j) ((4 * Real.sqrt p.d + 1) * (64 : ℝ) ^ j))] F ∧
      e24CrossingEvent p A c z ((64 : ℝ) ^ j) m =ᵐ[i11Law p] F := by
  set R : ℝ := (64 : ℝ) ^ j with hRdef
  have hR : 0 < R := zpow_pos (by norm_num) j
  set J := t21r5w2Ann p.d z a R with hJ
  let gf : Distribution p.d → Distribution p.d := fun ω =>
    HigherDimLQGMetric.addConst ω (-HigherDimLQGMetric.sphereAvg ω R z)
  have hid := (i11_isNormalizedLGF_id p).1
  have hgf : HigherDimLQGMetric.IsWholeSpaceLGF gf (i11Law p) :=
    hid.addConst (HigherDimLQGMetric.measurable_sphereAvg_left R z).neg
  obtain ⟨FA, -, hFA⟩ := hApre.locality (i11Law p) gf hgf.isLGFPlusCont J
  have hscale : ∀ᵐ h ∂i11Law p, ∀ κ : ℝ, (A (HigherDimLQGMetric.addConst h κ)).toExtMetric =
      (A h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _) := by
    filter_upwards [hApre.weyl (i11Law p) id hid.isLGFPlusCont,
      hApre.length (i11Law p) id hid.isLGFPlusCont] with h hW hL κ
    exact s18b2_addConst_eq_scale (fun g => (A g).toExtMetric) h (fun f x y => hW f x y) hL κ
  let Good : Distribution p.d → Prop := fun h =>
    (∀ κ : ℝ, (A (HigherDimLQGMetric.addConst h κ)).toExtMetric =
        (A h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _)) ∧
    (∀ q : J × J, internal (A (gf h)) J q.1 q.2 = FA (HigherDimLQGMetric.restrictTo J (gf h)) q) ∧
    (A (gf h)).toExtMetric.IsLength ∧ MetricBallsBoundedInput (A h).toExtMetric
  have hGood : ∀ᵐ h ∂i11Law p, Good h := by
    filter_upwards [hscale, hFA, hApre.length (i11Law p) gf hgf.isLGFPlusCont,
      hballs] with h h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hval : ∀ h, Good h → Continuous (A (gf h)).toExtMetric.val := by
    intro h hg
    set κ := HigherDimLQGMetric.sphereAvg h R z
    set l := Real.exp (p.ξ.1 * κ)
    have hl0 : 0 < l := Real.exp_pos _
    apply LSCMetric.continuous_val_of_bounded_balls
    intro x
    refine (hg.2.2.2 x (ENNReal.ofReal l) ENNReal.ofReal_lt_top).subset ?_
    intro y hy
    simp only [mem_ofPred_eq] at hy ⊢
    have hsc := congrArg (fun e : ExtMetric (Space p.d) => e (y, x)) (hg.1 (-κ))
    simp only [ExtMetric.scale_apply] at hsc
    have hsc' : (A (gf h)) (y, x) =
        ENNReal.ofReal l⁻¹ * (A h).toExtMetric (y, x) := by
      rw [show l⁻¹ = Real.exp (p.ξ.1 * -κ) by
        simp only [l]; rw [← Real.exp_neg]; ring_nf]
      exact hsc
    rw [hsc'] at hy
    rw [(A h).toExtMetric.comm]
    have hprod : ENNReal.ofReal l * (ENNReal.ofReal l⁻¹ * (A h).toExtMetric (y, x)) =
        (A h).toExtMetric (y, x) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hl0.le, mul_inv_cancel₀ hl0.ne', ENNReal.ofReal_one,
        one_mul]
    calc (A h).toExtMetric (y, x) = ENNReal.ofReal l * (ENNReal.ofReal l⁻¹ *
          (A h).toExtMetric (y, x)) := hprod.symm
      _ ≤ ENNReal.ofReal l * 1 := mul_le_mul' le_rfl hy
      _ = ENNReal.ofReal l := mul_one _
  refine e24_localVersion_of_fiber p (V := J) le_rfl z hR
    (t21r5w2_sphere_subset_ann (by have := p.dimension; omega) z ha1 hR) _
    (e24_crossingEvent_measurable p hApre.borel c z R m).nullMeasurableSet Good hGood ?_
  intro h h' hg hg' hrec
  rw [e24_crossingEvent_iff_recentered p A c z R m h hg.1,
    e24_crossingEvent_iff_recentered p A c z R m h' hg'.1]
  change ¬ MiddleShellLowerCrossing (i11Metric A (gf h)) z R (m * c R) ↔
    ¬ MiddleShellLowerCrossing (i11Metric A (gf h')) z R (m * c R)
  apply not_congr
  have k1 := e24_crossing_iff_internal (i11Metric A (gf h)) hg.2.2.1 (hval h hg) z hR
    (t21r5w2_middleShell_subset_ann z ha1 hR) (m * c R)
  have k2 := e24_crossing_iff_internal (i11Metric A (gf h')) hg'.2.2.1 (hval h' hg') z hR
    (t21r5w2_middleShell_subset_ann z ha1 hR) (m * c R)
  rw [k1, k2]
  have hrec' : HigherDimLQGMetric.restrictTo J (gf h) = HigherDimLQGMetric.restrictTo J (gf h') :=
    hrec
  refine forall_congr' fun x => forall_congr' fun y => imp_congr_right fun hx =>
    imp_congr_right fun hy => ?_
  have hxJ : x ∈ (J : Set (Space p.d)) :=
    t21r5w2_middleShell_subset_ann z ha1 hR ⟨by rw [hx], by rw [hx]; linarith⟩
  have hyJ : y ∈ (J : Set (Space p.d)) :=
    t21r5w2_middleShell_subset_ann z ha1 hR ⟨by rw [hy]; linarith, by rw [hy]⟩
  have e1 := hg.2.1 (⟨x, hxJ⟩, ⟨y, hyJ⟩)
  have e2 := hg'.2.1 (⟨x, hxJ⟩, ⟨y, hyJ⟩)
  rw [hrec'] at e1
  have : internal (A (gf h)) J x y = internal (A (gf h')) J x y := e1.trans e2.symm
  change ENNReal.ofReal (m * c R) ≤ internal (A (gf h)) J x y ↔
    ENNReal.ofReal (m * c R) ≤ internal (A (gf h')) J x y
  rw [this]

open LQGMetric.MetricGeometry in
/-- **Clause 3 of `S21UpperEnv` from the middle-shell lower crossing** (deterministic): for a length
metric with Euclidean-continuous points, a lower bound `t` for the distances between the cubical
spheres `{ρ(·-z) = r}` and `{ρ(·-z) = 2r}` bounds every distance from `{ρ(·-z) ≤ r/2}` to
`{ρ(·-z) ≥ 3r}` (a short path is cut at a visit of each sphere, by the intermediate value
theorem). -/
theorem t21r5w2_ownRegion_of_middleShell {d : ℕ} (A : ExtMetric (Space d)) (hL : A.IsLength)
    (hval : Continuous A.val) (z : Space d) {r t : ℝ} (hr : 0 < r)
    (h : MiddleShellLowerCrossing A z r t) :
    ∀ x y : Space d, cubicalRadius (x - z) ≤ r / 2 → 3 * r ≤ cubicalRadius (y - z) →
      ENNReal.ofReal t ≤ A (x, y) := by
  intro x y hx hy
  by_contra hlt
  push Not at hlt
  have hlen : internalEDist univ (A.pt x) (A.pt y) < ENNReal.ofReal t := by
    rw [hL x y]; exact hlt
  obtain ⟨γγ, hγ⟩ := iInf_lt_iff.1 hlen
  set γ := γγ.1
  let F : ℝ → A.Space := γ.extend
  have hFc : Continuous F := γ.continuous_extend
  let f : ℝ → ℝ := fun τ => cubicalRadius (A.val (F τ) - z)
  have hfc : Continuous f :=
    Interfaces.i11_cubicalRadius_continuous.comp ((hval.comp hFc).sub continuous_const)
  have hf0 : f 0 ≤ r / 2 := by
    simp only [f, F, Path.extend_zero]; exact hx
  have hf1 : 3 * r ≤ f 1 := by
    simp only [f, F, Path.extend_one]; exact hy
  obtain ⟨τ₁, hτ₁, hfτ₁⟩ := intermediate_value_Icc (zero_le_one' ℝ) hfc.continuousOn
    (show r ∈ Icc (f 0) (f 1) from ⟨by linarith, by linarith⟩)
  obtain ⟨τ₂, hτ₂, hfτ₂⟩ := intermediate_value_Icc hτ₁.2 hfc.continuousOn
    (show 2 * r ∈ Icc (f τ₁) (f 1) from ⟨by rw [hfτ₁]; linarith, by linarith⟩)
  have hmaps : MapsTo F (Icc τ₁ τ₂) (A.pt '' univ) := fun τ _ =>
    ⟨A.val (F τ), mem_univ _, rfl⟩
  have hle := internalEDist_le_curveLength hτ₂.1 hFc.continuousOn hmaps
  have hmono : curveLength F τ₁ τ₂ ≤ curveLength F 0 1 := curveLength_mono F hτ₁.1 hτ₂.2
  have hkey := h (A.val (F τ₁)) (A.val (F τ₂)) hfτ₁ hfτ₂
  have : ENNReal.ofReal t ≤ pathLength γ :=
    (hkey.trans (edist_le_internalEDist (A.pt '' univ) _ _)).trans (hle.trans hmono)
  exact absurd hγ (not_lt.2 this)

open Assembly Interfaces in
/-- **The crossing failure has a uniformly small marginal** (SV-13.3 for the strong rule,
`e24_middleCrossing_strong`, moved to every centre by `e24_crossingEvent_translate_eq_strong`):
for every `q > 0` there is `a > 0` with `P(crossing fails at (z, R) with constant a) ≤ q` for every
centre and radius. -/
theorem t21r5w2_crossing_marg (p : Parameters) {A : Rule p} (hA : Strong p A) {q : ℝ}
    (hq : 0 < q) :
    ∃ a : ℝ, 0 < a ∧ ∀ (z : Space p.d) (R : ℝ), 0 < R →
      i11Law p (e24CrossingEvent p A (e24PowerProfile p) z R a) ≤ ENNReal.ofReal q := by
  obtain ⟨aH, haH, hbd⟩ := e24_middleCrossing_strong p hA (8 * q) (by positivity)
  refine ⟨aH, haH, fun z R hR => ?_⟩
  rw [e24_crossingEvent_translate_eq_strong p hA _ z hR aH]
  have := hbd R hR
  have e : 8 * q / 8 = q := by ring
  rw [e] at this
  exact this

/-! ### The working labels and their dense field (conjunct 1, for `d < 64`) -/

open Assembly

/-- The inner radius factor of the label annuli: `(√d/8 + 1)/2`, strictly between `√d/8` and `1`
when `d < 64`. -/
def t21r5w2InnerC (d : ℕ) : ℝ := (Real.sqrt d / 8 + 1) / 2

theorem t21r5w2_innerC_bounds {d : ℕ} (hd64 : d < 64) :
    Real.sqrt d / 8 < t21r5w2InnerC d ∧ t21r5w2InnerC d < 1 ∧
      t21r5w2InnerC d < 4 * Real.sqrt d + 1 := by
  have hs : Real.sqrt (d : ℝ) < 8 := by
    rw [show (8 : ℝ) = Real.sqrt 64 by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (by exact_mod_cast hd64)
  have hs0 : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
  unfold t21r5w2InnerC
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **The working labels.** A level-`j` working label of the field `g` at `z` is a site of T21-R5's
level-`j` grid at which the certificate `W₀` (any family supplied by the step part, e.g. the
labels' local certificates; `W₀ ≡ True` is allowed) holds and the canonical middle-shell lower
crossing about `z` at radius `64^j` has the constant `a` in units `s_{64^j}(z)`. -/
def t21r5w2Work (p : Parameters) (Ecan : Rule p) (a : ℝ)
    (W₀ : Distribution p.d → Space p.d → ℤ → Prop) (g : Distribution p.d) (z : Space p.d)
    (j : ℤ) : Prop :=
  z ∈ t21r5wGrid p.d j ∧ W₀ g z j ∧
    g ∉ e24CrossingEvent p Ecan (e24PowerProfile p) z ((64 : ℝ) ^ j) a

/-- Grid support of the working labels (conjunct 3 of the bundle). -/
theorem t21r5w2Work_grid (p : Parameters) (Ecan : Rule p) (a : ℝ)
    (W₀ : Distribution p.d → Space p.d → ℤ → Prop) :
    ∀ g z j, t21r5w2Work p Ecan a W₀ g z j → z ∈ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image
      (gridPoint ((64 : ℝ) ^ j / 4)) := fun _ _ _ h => h.1

open Assembly Interfaces in
/-- **Conjunct 1: the dense working-label field at radius one** (`T21R5DenseWorkingAt … univ 1`),
for `d < 64`. There are `q₀ > 0` and `a > 0` such that for every certificate family `W₀` whose
failure is local on `ann z (c_d 64^j) ((4√d+1) 64^j)` (`c_d = t21r5w2InnerC d`) with marginals
`≤ q₀` at the grid sites, the labels `t21r5w2Work p Ecan a W₀` are dense. Proof: the failure of a
label is the union of `¬W₀` and the crossing failure, local on the same annulus
(`t21r5w2_crossingEventLocal`) with marginal `≤ q₀` (`t21r5w2_crossing_marg`), and
`t21r5w2_grid_dense`. -/
theorem t21r5w2_dense (p : Parameters) (hd64 : p.d < 64) {Ecan : Rule p} (hE : Strong p Ecan)
    (hballs : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (Ecan h).toExtMetric) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∃ a : ℝ, 0 < a ∧
      ∀ W₀ : Distribution p.d → Space p.d → ℤ → Prop,
      (∀ (z : Space p.d) (j : ℤ), ∃ E : Set (Distribution p.d),
        MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
          (ann z (t21r5w2InnerC p.d * (64 : ℝ) ^ j)
            ((4 * Real.sqrt p.d + 1) * (64 : ℝ) ^ j))] E ∧
          {g | ¬ W₀ g z j} =ᵐ[i11Law p] E) →
      (∀ (j : ℤ), ∀ z ∈ t21r5wGrid p.d j, i11Law p {g | ¬ W₀ g z j} ≤ ENNReal.ofReal q₀) →
      T21R5DenseWorkingAt (normLGFLaw p.d) (t21r5w2Work p Ecan a W₀) univ 1 := by
  have hd : 1 ≤ p.d := by have := p.dimension; omega
  obtain ⟨hc1, hc2, hc3⟩ := t21r5w2_innerC_bounds hd64
  obtain ⟨q₀', hq₀', -, Cc, hCc, hgrid⟩ := t21r5w2_grid_dense hd hc1 hc3
  obtain ⟨a, ha, hmarg⟩ := t21r5w2_crossing_marg p hE (q := q₀' / 2) (by positivity)
  refine ⟨q₀' / 2, by positivity, a, ha, fun W₀ hW₀loc hW₀marg => ?_⟩
  have : IsProbabilityMeasure (i11Law p) := (normLGFLaw_spec_holds p.d (i11_two_le_dim p)).1
  have hid := (i11_isNormalizedLGF_id p).1
  let bad : Space p.d → ℤ → Set (Distribution p.d) := fun z j =>
    {g | ¬ W₀ g z j} ∪ e24CrossingEvent p Ecan (e24PowerProfile p) z ((64 : ℝ) ^ j) a
  have hloc : ∀ z j, ∃ E : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
        (ann z (t21r5w2InnerC p.d * (64 : ℝ) ^ j) ((4 * Real.sqrt p.d + 1) * (64 : ℝ) ^ j))] E ∧
        bad z j =ᵐ[i11Law p] E := by
    intro z j
    obtain ⟨E₁, hE₁, h₁⟩ := hW₀loc z j
    obtain ⟨E₂, hE₂, h₂⟩ := t21r5w2_crossingEventLocal p hE.2.1 hballs (e24PowerProfile p) hc2 a
      z j
    exact ⟨E₁ ∪ E₂, hE₁.union hE₂, h₁.union h₂⟩
  have hmarg' : ∀ j, ∀ z ∈ t21r5wGrid p.d j, i11Law p (bad z j) ≤ ENNReal.ofReal q₀' := by
    intro j z hz
    calc i11Law p (bad z j) ≤ i11Law p {g | ¬ W₀ g z j} +
          i11Law p (e24CrossingEvent p Ecan (e24PowerProfile p) z ((64 : ℝ) ^ j) a) :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (q₀' / 2) + ENNReal.ofReal (q₀' / 2) :=
          add_le_add (hW₀marg j z hz) (hmarg z _ (zpow_pos (by norm_num) j))
      _ = ENNReal.ofReal q₀' := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  refine ⟨Cc, 1, one_pos, fun ε hε hε64 J hJW _ hJcard => ?_⟩
  have key := hgrid (i11Law p) id hid bad hloc ε hε hε64 J hJW hJcard
    (fun j _ z hz => hmarg' j z hz)
  have hiff : ∀ (g : Distribution p.d) (z : Space p.d) (j : ℤ),
      (z ∈ t21r5wGrid p.d j ∧ g ∉ bad z j) ↔ t21r5w2Work p Ecan a W₀ g z j := by
    intro g z j
    simp only [bad, t21r5w2Work, mem_union, mem_setOf_eq, not_or, not_not]
  simp only [hiff] at key
  rw [neg_one_mul]
  exact key

/-! ### The environment: deterministic geometry of the annuli (conjunct 4) -/

open S15 in
/-- `AllArmAnnulus` is monotone in its coefficient. -/
theorem t21r5w2_allArm_coef_mono {X : Type*} [TopologicalSpace X] {D : ExtMetric X}
    {hole outer buffer K : Set X} {C C' : ℝ} (h : AllArmAnnulus D hole outer buffer K C)
    (hC : C ≤ C') : AllArmAnnulus D hole outer buffer K C' := by
  intro P Q a b c e hP hQ hPc hQc hPf hQf hPK hQK hPa hPb hQa hQb
  obtain ⟨u, hu, v, hv, γ, s, t, hγ, hγK, h1, h2, h3⟩ :=
    h P Q a b c e hP hQ hPc hQc hPf hQf hPK hQK hPa hPb hQa hQb
  exact ⟨u, hu, v, hv, γ, s, t, hγ, hγK, h1, h2,
    h3.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC) _)⟩

theorem t21r5w2_abs_le {d : ℕ} (v : Space d) (i : Fin d) : |v i| ≤ cubicalRadius v := by
  have := norm_le_pi_norm (fun i : Fin d => v i) i
  simpa [cubicalRadius, Real.norm_eq_abs] using this

open S15 in
/-- **Large annuli are vacuous**: about a centre of cubical radius `≤ 5`, an outer box of radius
`> 9` contains `cappedConstraint 0 1`, so no constrained arm leaves it. -/
theorem t21r5w2_allArm_large {d : ℕ} {D : ExtMetric (Space d)} {z : Space d}
    (hz : cubicalRadius z ≤ 5) {R : ℝ} (hR : 9 < R) (hole buffer : Set (Space d)) (C : ℝ) :
    AllArmAnnulus D hole (HigherDimLFPP.DGZ.obox z R) buffer (cappedConstraint 0 1) C := by
  intro P Q a b c e hP hQ hPc hQc hPf hQf hPK hQK hPa hPb hQa hQb
  exfalso
  apply hPb
  have hK := hPK ⟨hP.1, le_rfl⟩
  intro i
  have h1 := t21r5w2_abs_le (P b - 0) i
  have h2 := t21r5w2_abs_le z i
  simp only [sub_zero] at h1
  have h3 : cubicalRadius (P b - 0) ≤ 4 * 1 := hK.2
  rw [sub_zero] at h3
  have h4 : |P b i - z i| ≤ |P b i| + |z i| := abs_sub _ _
  linarith

theorem t21r5w2_pow_eq (j m : ℤ) : (64 : ℝ) ^ j * (4096 : ℝ) ^ m = (64 : ℝ) ^ (j + 2 * m) := by
  rw [show (4096 : ℝ) = (64 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul, zpow_add₀ (by norm_num)]

open S15 in
/-- **Lemma 12.9's shell at level `j + 2m + 1` gives the annulus of radius `3·64^j·4096^m`**: the
shell's hole `[−2·64^{j+2m+1}, 2·64^{j+2m+1}]^d` contains the box of radius `3·64^{j+2m}`, and its
outer box of radius `32·64^{j+2m+1}` lies in the box of radius `4096·3·64^{j+2m}`. -/
theorem t21r5w2_allArm_of_zShell {d : ℕ} {D : ExtMetric (Space d)} {C : ℝ} {z : Space d}
    {j m : ℤ} (h : zShell D C z (j + 2 * m + 1)) :
    AllArmAnnulus D (HigherDimLFPP.DGZ.cbox z (3 * (64 : ℝ) ^ j * (4096 : ℝ) ^ m))
      (HigherDimLFPP.DGZ.obox z (4096 * (3 * (64 : ℝ) ^ j * (4096 : ℝ) ^ m))) univ
      (cappedConstraint 0 1) C := by
  have e : 3 * (64 : ℝ) ^ j * (4096 : ℝ) ^ m = 3 * (64 : ℝ) ^ (j + 2 * m) := by
    rw [mul_assoc, t21r5w2_pow_eq]
  have e1 : (64 : ℝ) ^ (j + 2 * m + 1) = 64 * (64 : ℝ) ^ (j + 2 * m) := by
    rw [zpow_add_one₀ (by norm_num)]; ring
  have hu : 0 < (64 : ℝ) ^ (j + 2 * m) := zpow_pos (by norm_num) _
  rw [e]
  refine AllArmAnnulus.mono h ?_ ?_ le_rfl
  · intro y hy i
    refine (hy i).trans ?_
    rw [e1]; linarith
  · intro y hy i
    refine (hy i).trans_le ?_
    rw [e1]; linarith

/-- The shell level attached to the annulus `k` (of radius `3·64^j·4096^{N-k}`). -/
def t21r5w2Lev (j : ℤ) (N k : ℕ) : ℤ := j + 2 * ((N : ℤ) - k) + 1

theorem t21r5w2Lev_injOn (j : ℤ) (N : ℕ) (s : Finset ℕ) : Set.InjOn (t21r5w2Lev j N) s := by
  intro k _ k' _ h
  unfold t21r5w2Lev at h
  omega

open Classical S15 in
/-- **The annular half of the environment from the shells** (deterministic): about a centre of
cubical radius `≤ 5`, if `2B + 2 ≤ N` where `B` counts the annuli `k < N` whose shell level
`t21r5w2Lev j N k ≤ -2` fails, then at least half of the `N` annuli of radii `3·64^j·4096^{N-k}`
carry the all-arm event (buffer `univ`): an annulus is good when its shell level is `≥ 0` (outer
box of radius `≥ 192`, vacuous) or its shell succeeds; at most one annulus has shell level `-1`. -/
theorem t21r5w2_env_annuli {d : ℕ} {D : ExtMetric (Space d)} {C : ℝ} {z : Space d}
    (hz : cubicalRadius z ≤ 5) (j : ℤ) (N : ℕ)
    (hcount : 2 * ((Finset.range N).filter (fun k =>
      t21r5w2Lev j N k ≤ -2 ∧ ¬ zShell D C z (t21r5w2Lev j N k))).card + 2 ≤ N) :
    ∃ good : ℕ → Bool,
      (∀ k, good k → AllArmAnnulus D
        (HigherDimLFPP.DGZ.cbox z (3 * (64 : ℝ) ^ j * (4096 : ℝ) ^ ((N : ℤ) - k)))
        (HigherDimLFPP.DGZ.obox z (4096 * (3 * (64 : ℝ) ^ j * (4096 : ℝ) ^ ((N : ℤ) - k))))
        univ (cappedConstraint 0 1) C) ∧
      (N : ℝ) / 2 ≤ (((Finset.range N).filter (fun k => good k)).card : ℝ) := by
  refine ⟨fun k => decide (0 ≤ t21r5w2Lev j N k ∨ zShell D C z (t21r5w2Lev j N k)), ?_, ?_⟩
  · intro k hk
    simp only [decide_eq_true_eq] at hk
    rcases hk with hk | hk
    · apply t21r5w2_allArm_large hz
      have e : 3 * (64 : ℝ) ^ j * (4096 : ℝ) ^ ((N : ℤ) - k) =
          3 * (64 : ℝ) ^ (j + 2 * ((N : ℤ) - k)) := by rw [mul_assoc, t21r5w2_pow_eq]
      rw [e]
      have hle : (64 : ℝ) ^ (-1 : ℤ) ≤ (64 : ℝ) ^ (j + 2 * ((N : ℤ) - k)) := by
        apply zpow_le_zpow_right₀ (by norm_num)
        unfold t21r5w2Lev at hk
        omega
      have : (64 : ℝ) ^ (-1 : ℤ) = 1 / 64 := by norm_num
      rw [this] at hle
      linarith
    · exact t21r5w2_allArm_of_zShell hk
  · set B := (Finset.range N).filter (fun k =>
      t21r5w2Lev j N k ≤ -2 ∧ ¬ zShell D C z (t21r5w2Lev j N k)) with hB
    set Gd := (Finset.range N).filter (fun k =>
      (decide (0 ≤ t21r5w2Lev j N k ∨ zShell D C z (t21r5w2Lev j N k)) = true)) with hGd
    set Ng := (Finset.range N).filter (fun k =>
      ¬ (decide (0 ≤ t21r5w2Lev j N k ∨ zShell D C z (t21r5w2Lev j N k)) = true)) with hNg
    have hsplit : Gd.card + Ng.card = N := by
      rw [hGd, hNg, Finset.card_filter_add_card_filter_not, Finset.card_range]
    set M1 := (Finset.range N).filter (fun k => t21r5w2Lev j N k = -1) with hM1
    have hM1card : M1.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro k hk k' hk'
      have h1 := (Finset.mem_filter.1 hk).2
      have h2 := (Finset.mem_filter.1 hk').2
      unfold t21r5w2Lev at h1 h2
      omega
    have hsub : Ng ⊆ B ∪ M1 := by
      intro k hk
      obtain ⟨hkN, hk⟩ := Finset.mem_filter.1 hk
      simp only [decide_eq_true_eq, not_or, not_le] at hk
      rcases lt_or_ge (t21r5w2Lev j N k) (-1) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hkN, by omega, hk.2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hkN, by omega⟩)
    have hNgcard : Ng.card ≤ B.card + 1 :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
    have : N ≤ 2 * Gd.card := by omega
    have : (N : ℝ) ≤ 2 * (Gd.card : ℝ) := by exact_mod_cast this
    linarith

open Classical in
/-- **The failure count bound at one centre** (E-24's `e24_center_failure_bound` with an arbitrary
threshold): if every `T ⊆ J` has `P(⋂_{T} bad) ≤ q^{|T|/(2ℓ)}`, then
`P(at least t indices of J fail) ≤ 2^{|J|} q^{t/(2ℓ)}`. -/
theorem t21r5w2_failure_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {ℓ : ℕ}
    (hℓ : 0 < ℓ) (bad : ℤ → Set Ω) {q : ℝ≥0∞} (hq1 : q ≤ 1) (J : Finset ℤ)
    (hint : ∀ T ⊆ J, P (⋂ j ∈ T, bad j) ≤ q ^ ((T.card : ℝ) / (2 * ℓ))) (t : ℕ) :
    P {ω | t ≤ (J.filter (fun j => ω ∈ bad j)).card} ≤ 2 ^ J.card * q ^ ((t : ℝ) / (2 * ℓ)) := by
  classical
  let M : Finset (Finset ℤ) := J.powerset.filter (fun T => t ≤ T.card)
  have hcover : {ω | t ≤ (J.filter (fun j => ω ∈ bad j)).card} ⊆ ⋃ T ∈ M, ⋂ j ∈ T, bad j := by
    intro ω hω
    simp only [mem_setOf_eq] at hω
    refine mem_iUnion₂.2 ⟨J.filter (fun j => ω ∈ bad j), ?_, ?_⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), hω⟩
    · simp only [mem_iInter₂]
      exact fun j hj => (Finset.mem_filter.1 hj).2
  have hterm : ∀ T ∈ M, P (⋂ j ∈ T, bad j) ≤ q ^ ((t : ℝ) / (2 * ℓ)) := by
    intro T hT
    obtain ⟨hTJ, hle⟩ := Finset.mem_filter.1 hT
    refine (hint T (Finset.mem_powerset.1 hTJ)).trans
      (ENNReal.rpow_le_rpow_of_exponent_ge hq1 ?_)
    have hle' : (t : ℝ) ≤ T.card := by exact_mod_cast hle
    have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
    exact div_le_div_of_nonneg_right hle' (by positivity)
  have hMcard : M.card ≤ 2 ^ J.card :=
    (Finset.card_filter_le _ _).trans (Finset.card_powerset J).le
  calc P {ω | t ≤ (J.filter (fun j => ω ∈ bad j)).card}
      ≤ P (⋃ T ∈ M, ⋂ j ∈ T, bad j) := measure_mono hcover
    _ ≤ ∑ T ∈ M, P (⋂ j ∈ T, bad j) := measure_biUnion_finset_le M _
    _ ≤ ∑ _T ∈ M, q ^ ((t : ℝ) / (2 * ℓ)) := Finset.sum_le_sum hterm
    _ = M.card * q ^ ((t : ℝ) / (2 * ℓ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ J.card * q ^ ((t : ℝ) / (2 * ℓ)) := by
        gcongr
        exact_mod_cast hMcard

/-! ### Lemma 12.9 at every working site (Finding A) -/

open HigherDimLFPP (ratPt) in
/-- T12-LS's standard working set at `(q, m)` (`2^{-m} = 2r`, `q` within `r/4` of `z`) lies in the
cubical ball of radius `13r` about `z` (the first half of `T12LS.t12ls_work_capped`). -/
theorem t21r5w2_work_near {d : ℕ} {z : Space d} {r : ℝ} {q : Fin d → ℚ} {m : ℕ} (hr : 0 < r)
    (hq : ∀ i, |ratPt q i - z i| < r / 4) (hm : (1 / 2 : ℝ) ^ m = 2 * r) :
    T12LS.stdWork q m ⊆ {x | cubicalRadius (x - z) ≤ 13 * r} := by
  rw [T12LS.stdWork_eq, hm]
  rintro x ⟨hx, -⟩
  show cubicalRadius (x - z) ≤ 13 * r
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have h1 := hx i
  have h2 := hq i
  have h3 := abs_sub_le (x i) (ratPt q i) (z i)
  rw [Real.norm_eq_abs]
  simp only [PiLp.sub_apply]
  linarith

open Interfaces T12LS S11 in
/-- **Lemma 12.9's local shell at every interior centre, from `0 < Q`.** T12-LS's proof
(`T12LS.t12ls_localShell_of_std`) uses the middle-centre hypothesis `3/4 ≤ ‖z‖_∞ ≤ 3` only to put
its working set (inside the cubical ball of radius `13·64^j` about `z`) into
`cappedConstraint 0 1`. The same proof therefore gives the shell at every centre whose cubical
`13·64^j`-ball lies in `cappedConstraint 0 1`. -/
theorem t21r5w2_localShell_interior (p : Parameters) (hQ : 0 < Q p) :
    ∀ qq : ℝ, 0 < qq → ∃ C : ℝ, 0 ≤ C ∧ ∀ E : Rule p, Canonical p E → PreStrong p E →
      ∀ (z : Space p.d) (j : ℤ), (64 : ℝ) ^ j ≤ 1 / 128 →
      (∀ x : Space p.d, cubicalRadius (x - z) ≤ 13 * (64 : ℝ) ^ j →
        x ∈ cappedConstraint (0 : Space p.d) 1) →
      ∃ F : Set (Distribution p.d),
        MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
          (HigherDimLQGMetric.ann z ((1 : ℝ) * (64 : ℝ) ^ j)
            ((64 * (Real.sqrt p.d + 1)) * (64 : ℝ) ^ j))] F ∧
        i11Law p F ≤ ENNReal.ofReal qq ∧
        ∀ᵐ h ∂(i11Law p), h ∉ F → S15.zShell (i11Metric E h) C z j := by
  have hs := S11.t08vu_stdCappedInput hQ (s09_uniformEstimates_holds p hQ)
  have H := S01.s09_xferS11InputsA_holds p hQ hs
  obtain ⟨γ, hγ⟩ := hs.stdT
  have hstd := hγ.toStd
  intro qq hqq
  obtain ⟨C₀, s₁, hs₁, hsmall⟩ := t12ls_std_actual_small p hstd qq hqq
  set C : NNReal := max C₀ 1 with hCdef
  have hC0 : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨2 * (C : ℝ), by positivity, fun E hcan hPS z j hj hin => ?_⟩
  set r : ℝ := (64 : ℝ) ^ j with hrdef
  have hr : 0 < r := zpow_pos (by norm_num) _
  obtain ⟨m, hm⟩ := t12ls_exists_level (t12ls_j_le j hj)
  obtain ⟨q, hq⟩ := t12ls_exists_rat z hr
  set J : TopologicalSpace.Opens (Space p.d) :=
    ⟨HigherDimLQGMetric.ann z ((1 : ℝ) * r) ((64 * (Real.sqrt p.d + 1)) * r),
      HigherDimLQGMetric.isOpen_ann _ _ _⟩ with hJ
  have hWJ : stdWork q m ⊆ (J : Set (Space p.d)) := t12ls_work_ann hr hq hm
  obtain ⟨F, hFm, hFeq⟩ := t12ls_local p E hPS J z (ρ := 3 / 2 * r) (by positivity)
    (t12ls_sphere_ann hr) (stdWork_compact q m) hWJ (dcube q m aI) (dcube q m aO) C
  refine ⟨Fᶜ, hFm.compl, ?_, ?_⟩
  · rw [← measure_congr hFeq.compl]
    exact t12ls_prob p H hcan q m hs₁ hqq.le (fun ε hε => hsmall ε m q hε) (dcube q m aI)
      (dcube q m aO) (dcube_closure_subset q m (by norm_num [aI, stdA0]))
      (dcube_closure_subset q m (by norm_num [aO, stdB0])) (le_max_left _ _)
  · filter_upwards [hFeq] with h hh hnot
    have hgood : CodeGood (fun x y => (E h).toExtMetric (x, y)) (stdWork q m) (stdWork q m)
        (dcube q m aI) (dcube q m aO) C := by
      have : h ∈ F := not_not.1 hnot
      rw [← hh] at this
      exact this
    exact t12ls_allArm_of_codeGood _ hC0
      (dcube_closure_subset q m (by norm_num [aI, aO])) (t12ls_band_subset_work q m)
      ((t21r5w2_work_near hr hq hm).trans fun x hx => hin x hx) (t12ls_hole hr hq hm)
      (t12ls_outer hr hq hm) hgood

open S15 in
/-- **Shells whose hole misses the constraint are vacuous.** -/
theorem t21r5w2_zShell_vacuous {d : ℕ} (D : ExtMetric (Space d)) (C : ℝ) (z : Space d) (j : ℤ)
    (hK : ∀ x : Space d, cubicalRadius (x - z) ≤ 2 * (64 : ℝ) ^ j →
      x ∉ cappedConstraint (0 : Space d) 1) : zShell D C z j := by
  intro P Q a b c e hP hQ hPc hQc hPf hQf hPK hQK hPa hPb hQa hQb
  exfalso
  refine hK (P a) ?_ (hPK ⟨le_rfl, hP.1⟩)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  exact hPa i


open Interfaces in
/-- **Named input (Finding A): Lemma 12.9's local shell at the face-straddling centres.**
`t21r5w2_localShell_interior` (from `0 < Q`) gives the constrained shell `zShell` (connectors
inside `cappedConstraint 0 1`) at every centre whose cubical `13·64^j`-ball lies in
`cappedConstraint 0 1`, and the shell is vacuous when its hole (the cubical `2·64^j`-ball) misses
`cappedConstraint 0 1` (`t21r5w2_zShell_vacuous`). The working labels must be dense around every
point of `cappedConstraint 0 1` (`T21R5DenseWorkingAt`), so working sites occur within `64^j/2` of
the faces `‖x‖_∞ = 1/4` and `‖x‖_∞ = 4`, and `S21UpperEnv` asks for the constrained all-arm event
about them at all scales below `ρm`. This input is the same local statement at the remaining
centres: those whose shell straddles a face of `cappedConstraint 0 1` (hole meets it, the
`13·64^j`-ball leaves it). There the region is a clipped annulus (half-space, orthant or
complement of an orthant near the inner cube's corners). Neither the paper (Lemma 12.9 is used
only where "every annulus used lies inside K") nor the formal library proves it. -/
def T21R5W2FaceShellInput (p : Parameters) : Prop :=
  ∀ q : ℝ, 0 < q → ∃ C : ℝ, 0 ≤ C ∧ ∀ E' : Rule p, Canonical p E' → PreStrong p E' →
    ∀ (z : Space p.d) (j : ℤ), (64 : ℝ) ^ j ≤ 1 / 128 →
      (∃ x : Space p.d, cubicalRadius (x - z) ≤ 2 * (64 : ℝ) ^ j ∧
        x ∈ cappedConstraint (0 : Space p.d) 1) →
      (∃ x : Space p.d, cubicalRadius (x - z) ≤ 13 * (64 : ℝ) ^ j ∧
        x ∉ cappedConstraint (0 : Space p.d) 1) →
      ∃ F : Set (Distribution p.d),
        MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
          (HigherDimLQGMetric.ann z ((1 : ℝ) * (64 : ℝ) ^ j)
            ((64 * (Real.sqrt p.d + 1)) * (64 : ℝ) ^ j))] F ∧
        i11Law p F ≤ ENNReal.ofReal q ∧
        ∀ᵐ h ∂(i11Law p), h ∉ F → S15.zShell (i11Metric E' h) C z j

open Interfaces in
/-- **Lemma 12.9's local shell at every centre** (with the premise `‖z‖_∞ ≤ 5` that the
environment carries): interior centres from `0 < Q` (`t21r5w2_localShell_interior`), centres
whose hole misses the constraint deterministically (`t21r5w2_zShell_vacuous`), and the
face-straddling centres from the named input; the coefficient is the larger one. -/
theorem t21r5w2_shellAll (p : Parameters) (hQ : 0 < Q p) (hface : T21R5W2FaceShellInput p) :
    ∀ q : ℝ, 0 < q → ∃ C : ℝ, 0 ≤ C ∧ ∀ E' : Rule p, Canonical p E' → PreStrong p E' →
      ∀ (z : Space p.d) (j : ℤ), cubicalRadius z ≤ 5 → (64 : ℝ) ^ j ≤ 1 / 128 →
      ∃ F : Set (Distribution p.d),
        MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
          (HigherDimLQGMetric.ann z ((1 : ℝ) * (64 : ℝ) ^ j)
            ((64 * (Real.sqrt p.d + 1)) * (64 : ℝ) ^ j))] F ∧
        i11Law p F ≤ ENNReal.ofReal q ∧
        ∀ᵐ h ∂(i11Law p), h ∉ F → S15.zShell (i11Metric E' h) C z j := by
  intro q hq
  obtain ⟨C₁, hC₁, h₁⟩ := t21r5w2_localShell_interior p hQ q hq
  obtain ⟨C₂, hC₂, h₂⟩ := hface q hq
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun E' hcan hpre z j _ hj => ?_⟩
  by_cases hin : ∀ x : Space p.d, cubicalRadius (x - z) ≤ 13 * (64 : ℝ) ^ j →
      x ∈ cappedConstraint (0 : Space p.d) 1
  · obtain ⟨F, hF, hFq, hFae⟩ := h₁ E' hcan hpre z j hj hin
    exact ⟨F, hF, hFq, hFae.mono fun h hh hF' =>
      t21r5w2_allArm_coef_mono (hh hF') (le_max_left _ _)⟩
  · by_cases hmeet : ∃ x : Space p.d, cubicalRadius (x - z) ≤ 2 * (64 : ℝ) ^ j ∧
        x ∈ cappedConstraint (0 : Space p.d) 1
    · push Not at hin
      obtain ⟨F, hF, hFq, hFae⟩ := h₂ E' hcan hpre z j hj hmeet hin
      exact ⟨F, hF, hFq, hFae.mono fun h hh hF' =>
        t21r5w2_allArm_coef_mono (hh hF') (le_max_right _ _)⟩
    · push Not at hmeet
      refine ⟨∅, @MeasurableSet.empty _ (restrictionSigma _ _), by simp, ?_⟩
      exact Eventually.of_forall fun h _ => t21r5w2_zShell_vacuous _ _ z j hmeet

/-! ### The environment: probability at one site and the union bound -/

open Classical in
/-- **One site**: with the shell failures `bad j'` local on `ann z (64^{j'}, 64(√d+1)·64^{j'})`
and of marginal `≤ φ^{4ℓ}` at the levels `j' ≤ -2`, at least `⌊N/2⌋` of the `N` annuli of a site
fail with probability `≤ 2^N φ^{N-1}` (E-24's colour bound, `t21r5w2_failure_bound`). -/
theorem t21r5w2_site_bound {d : ℕ} (hd : 1 ≤ d) :
    ∃ ℓ : ℕ, 0 < ℓ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsWholeSpaceLGF h P → ∀ (z : Space d) (bad : ℤ → Set Ω),
      (∀ j, ∃ E : Set Ω,
        MeasurableSet[restrictionSigma h (ann z ((1 : ℝ) * (64 : ℝ) ^ j)
          ((64 * (Real.sqrt d + 1)) * (64 : ℝ) ^ j))] E ∧ bad j =ᵐ[P] E) →
      ∀ φ : ℝ, 0 < φ → φ ≤ 1 → (∀ j : ℤ, j ≤ -2 → P (bad j) ≤ ENNReal.ofReal (φ ^ (4 * ℓ))) →
      ∀ (j : ℤ) (N : ℕ), P {ω | N / 2 ≤ ((Finset.range N).filter (fun k =>
          t21r5w2Lev j N k ≤ -2 ∧ ω ∈ bad (t21r5w2Lev j N k))).card} ≤
        ENNReal.ofReal (2 ^ N * φ ^ (N - 1)) := by
  have hs0 : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
  obtain ⟨ℓ, hℓ, hcol⟩ := e24_color_intersection_bound hd (a := 1)
    (b := 64 * (Real.sqrt d + 1)) one_pos (by nlinarith)
  refine ⟨ℓ, hℓ, ?_⟩
  intro Ω _ P _ h hh z bad hloc φ hφ0 hφ1 hmarg j N
  set Jz : Finset ℤ := ((Finset.range N).filter (fun k => t21r5w2Lev j N k ≤ -2)).image
    (t21r5w2Lev j N) with hJz
  have hcard : ∀ ω, ((Finset.range N).filter (fun k =>
      t21r5w2Lev j N k ≤ -2 ∧ ω ∈ bad (t21r5w2Lev j N k))).card =
      (Jz.filter (fun j' => ω ∈ bad j')).card := by
    intro ω
    rw [hJz, Finset.filter_image, Finset.card_image_of_injOn (t21r5w2Lev_injOn _ _ _),
      Finset.filter_filter]
  simp_rw [hcard]
  set q : ℝ≥0∞ := ENNReal.ofReal (φ ^ (4 * ℓ)) with hq
  have hq1 : q ≤ 1 := ENNReal.ofReal_le_one.2 (pow_le_one₀ hφ0.le hφ1)
  have hJzle : ∀ j' ∈ Jz, j' ≤ -2 := by
    intro j' hj'
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hj'
    exact (Finset.mem_filter.1 hk).2
  have hint : ∀ T ⊆ Jz, P (⋂ j' ∈ T, bad j') ≤ q ^ ((T.card : ℝ) / (2 * ℓ)) := fun T hT =>
    hcol P h hh z (-2) bad hloc q hq1 T (fun j' hj' => hJzle j' (hT hj'))
      (fun j' hj' => hmarg j' (hJzle j' (hT hj')))
  have hfail := t21r5w2_failure_bound P hℓ bad hq1 Jz hint (N / 2)
  have hpow : q ^ (((N / 2 : ℕ) : ℝ) / (2 * ℓ)) = ENNReal.ofReal (φ ^ (2 * (N / 2))) := by
    rw [hq, ENNReal.ofReal_pow hφ0.le, ENNReal.ofReal_pow hφ0.le, ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast]
    congr 1
    have : ((ℓ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne'
    push_cast
    field_simp
    ring
  have hJzcard : Jz.card ≤ N :=
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (Finset.card_range N).le)
  refine hfail.trans ?_
  rw [hpow]
  calc (2 : ℝ≥0∞) ^ Jz.card * ENNReal.ofReal (φ ^ (2 * (N / 2)))
      ≤ (2 : ℝ≥0∞) ^ N * ENNReal.ofReal (φ ^ (N - 1)) := by
        exact mul_le_mul' (pow_le_pow_right₀ one_le_two hJzcard)
          (ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one hφ0.le hφ1 (by omega)))
    _ = ENNReal.ofReal (2 ^ N * φ ^ (N - 1)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_ofNat]

/-- **The real bookkeeping at one site**: with `2φ = 4096^{-(2d+2)}` and
`N = ⌊log₄₀₉₆(ρm/(3x))⌋₊ - 1` annuli, `2^N φ^{N-1} ≤ (3x/ρm)^{2d+2}/φ³`. -/
theorem t21r5w2_site_real (d : ℕ) {ρm x : ℝ} (hρm : 0 < ρm) (hx : 0 < x) :
    2 ^ (⌊Real.logb 4096 (ρm / (3 * x))⌋₊ - 1) *
      ((4096 ^ (2 * d + 2) : ℝ)⁻¹ / 2) ^ ((⌊Real.logb 4096 (ρm / (3 * x))⌋₊ - 1) - 1) ≤
    (3 * x / ρm) ^ (2 * d + 2) / ((4096 ^ (2 * d + 2) : ℝ)⁻¹ / 2) ^ 3 := by
  set φ : ℝ := (4096 ^ (2 * d + 2) : ℝ)⁻¹ / 2 with hφ
  have hφ0 : 0 < φ := by positivity
  have hφ1 : φ ≤ 1 := by
    rw [hφ]
    have : (4096 ^ (2 * d + 2) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    linarith
  set y : ℝ := ρm / (3 * x) with hy
  have hy0 : 0 < y := by positivity
  set L := ⌊Real.logb 4096 y⌋₊ with hL
  have hyL : y < (4096 : ℝ) ^ (L + 1) := by
    have h1 : Real.logb 4096 y < ((L + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have := (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 4096) hy0).1 h1
    rwa [Real.rpow_natCast] at this
  have h2 : (2 : ℝ) ^ (L - 1) ≤ 2 ^ (L + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : φ ^ ((L - 1) - 1) * φ ^ 3 ≤ φ ^ (L + 1) := by
    rw [← pow_add]; exact pow_le_pow_of_le_one hφ0.le hφ1 (by omega)
  have h3' : φ ^ ((L - 1) - 1) ≤ φ ^ (L + 1) / φ ^ 3 := by
    rw [le_div_iff₀ (by positivity)]; exact h3
  have h4 : (2 : ℝ) ^ (L + 1) * φ ^ (L + 1) = (((4096 : ℝ) ^ (L + 1)) ^ (2 * d + 2))⁻¹ := by
    rw [← mul_pow, hφ, mul_div_cancel₀ _ (two_ne_zero), inv_pow, ← pow_mul, ← pow_mul,
      mul_comm (L + 1)]
  have h5 : (((4096 : ℝ) ^ (L + 1)) ^ (2 * d + 2))⁻¹ ≤ (3 * x / ρm) ^ (2 * d + 2) := by
    have e : (3 * x / ρm) = y⁻¹ := by rw [hy, inv_div]
    rw [e, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hy0.le hyL.le _)
  calc (2 : ℝ) ^ (L - 1) * φ ^ ((L - 1) - 1)
      ≤ 2 ^ (L + 1) * (φ ^ (L + 1) / φ ^ 3) := by
        apply mul_le_mul h2 h3' (by positivity) (by positivity)
    _ = (2 ^ (L + 1) * φ ^ (L + 1)) / φ ^ 3 := by ring
    _ ≤ (3 * x / ρm) ^ (2 * d + 2) / φ ^ 3 := by
        rw [h4]; exact div_le_div_of_nonneg_right h5 (by positivity)

open Classical Interfaces S15 in
/-- **Conjunct 4: the upper-range environment** (`λ = 4096`), for every crossing constant `a`,
certificate family `W₀`, `ρm > 0` and level family `Jf ε ⊆ Win(ε, 1)`, from Lemma 12.9's local
shell at every centre `‖z‖_∞ ≤ 5` (`hshell`; `t21r5w2_shellAll`). Proof: about a working site `z`
at level `j`, the annulus `k` of radius `3·64^j·4096^{N-k}` contains the shell of level
`j + 2(N-k) + 1` (`t21r5w2_env_annuli`); the own-region crossing is the label's own crossing
(`t21r5w2_ownRegion_of_middleShell`); a site fails only if `⌊N/2⌋` shells fail, probability
`≤ (3ε/ρm)^{2d+2}/φ³` (`t21r5w2_site_bound`, `t21r5w2_site_real`); a union bound over the
`≤ (37/ε²)^d` grid sites of the `≤ ε⁻¹` levels gives `≤ Kε`. -/
theorem t21r5w2_env (p : Parameters) {Ecan : Rule p} (hcanE : Canonical p Ecan)
    (hE : Strong p Ecan)
    (hballs : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (Ecan h).toExtMetric)
    (hshell : ∀ q : ℝ, 0 < q → ∃ C : ℝ, 0 ≤ C ∧ ∀ E' : Rule p, Canonical p E' → PreStrong p E' →
      ∀ (z : Space p.d) (j : ℤ), cubicalRadius z ≤ 5 → (64 : ℝ) ^ j ≤ 1 / 128 →
      ∃ F : Set (Distribution p.d),
        MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
          (HigherDimLQGMetric.ann z ((1 : ℝ) * (64 : ℝ) ^ j)
            ((64 * (Real.sqrt p.d + 1)) * (64 : ℝ) ^ j))] F ∧
        i11Law p F ≤ ENNReal.ofReal q ∧
        ∀ᵐ h ∂(i11Law p), h ∉ F → S15.zShell (i11Metric E' h) C z j)
    {C : ℝ} (hC : 0 < C) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (a : ℝ) (W₀ : Distribution p.d → Space p.d → ℤ → Prop) (ρm : ℝ),
      0 < ρm → ∀ Jf : ℝ → Set ℤ,
      (∀ ε : ℝ, 0 < ε → ε < 1 / 64 → Jf ε ⊆ HigherDimLQGMetric.scaleWin ε 1) →
      ∀ ηU : ℝ, 0 < ηU → ∃ εU : ℝ, 0 < εU ∧ ∀ ε ∈ Ioo 0 εU, normLGFLaw p.d
        {g | ¬ S21UpperEnv p (Ecan g).toExtMetric g (t21r5w2Work p Ecan a W₀ g) C κ 4096 a ρm
          (Jf ε)} ≤ ENNReal.ofReal ηU := by
  have hd : 1 ≤ p.d := by have := p.dimension; omega
  obtain ⟨ℓ, hℓ, hsite⟩ := t21r5w2_site_bound hd
  set φ : ℝ := (4096 ^ (2 * p.d + 2) : ℝ)⁻¹ / 2 with hφ
  have hφ0 : 0 < φ := by positivity
  have hφ1 : φ ≤ 1 := by
    rw [hφ]
    have : (4096 ^ (2 * p.d + 2) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    linarith
  obtain ⟨C₁, hC₁, hsh⟩ := hshell (φ ^ (4 * ℓ)) (by positivity)
  refine ⟨C * (C₁ + 1), by positivity, ?_⟩
  intro a W₀ ρm hρm Jf hJf ηU hηU
  have hcoef : C₁ ≤ C * (C₁ + 1) / C := by
    rw [mul_div_cancel_left₀ _ hC.ne']; linarith
  set K : ℝ := 37 ^ p.d * (3 / ρm) ^ (2 * p.d + 2) / φ ^ 3 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨min (1 / 64) (ηU / K), by positivity, ?_⟩
  rintro ε ⟨hε0, hεU⟩
  have hε64 : ε < 1 / 64 := lt_of_lt_of_le hεU (min_le_left _ _)
  have hεK : ε < ηU / K := lt_of_lt_of_le hεU (min_le_right _ _)
  have hε1 : ε ≤ 1 := by linarith
  have : IsProbabilityMeasure (i11Law p) := (normLGFLaw_spec_holds p.d (i11_two_le_dim p)).1
  have hid := (i11_isNormalizedLGF_id p).1
  have hsmall : ∀ j' : ℤ, j' ≤ -2 → (64 : ℝ) ^ j' ≤ 1 / 128 := by
    intro j' hj'
    calc (64 : ℝ) ^ j' ≤ 64 ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hj'
      _ ≤ 1 / 128 := by norm_num
  -- the shell failure events
  let Fz : Space p.d → ℤ → Set (Distribution p.d) := fun z j' =>
    if hc : cubicalRadius z ≤ 5 ∧ (64 : ℝ) ^ j' ≤ 1 / 128 then
      Classical.choose (hsh Ecan hcanE hE.2.1 z j' hc.1 hc.2) else ∅
  have hFloc : ∀ z j', ∃ E : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
        (ann z ((1 : ℝ) * (64 : ℝ) ^ j') ((64 * (Real.sqrt p.d + 1)) * (64 : ℝ) ^ j'))] E ∧
        Fz z j' =ᵐ[i11Law p] E := by
    intro z j'
    by_cases hc : cubicalRadius z ≤ 5 ∧ (64 : ℝ) ^ j' ≤ 1 / 128
    · refine ⟨Fz z j', ?_, EventuallyEq.rfl⟩
      simp only [Fz, dif_pos hc]
      exact (Classical.choose_spec (hsh Ecan hcanE hE.2.1 z j' hc.1 hc.2)).1
    · refine ⟨∅, @MeasurableSet.empty _ (restrictionSigma _ _), ?_⟩
      simp only [Fz, dif_neg hc]
      exact EventuallyEq.rfl
  have hFmarg : ∀ z, cubicalRadius z ≤ 5 → ∀ j' : ℤ, j' ≤ -2 →
      i11Law p (Fz z j') ≤ ENNReal.ofReal (φ ^ (4 * ℓ)) := by
    intro z hz j' hj'
    have hc : cubicalRadius z ≤ 5 ∧ (64 : ℝ) ^ j' ≤ 1 / 128 := ⟨hz, hsmall j' hj'⟩
    simp only [Fz, dif_pos hc]
    exact (Classical.choose_spec (hsh Ecan hcanE hE.2.1 z j' hc.1 hc.2)).2.1
  have hFae : ∀ z, cubicalRadius z ≤ 5 → ∀ j' : ℤ, j' ≤ -2 →
      ∀ᵐ g ∂i11Law p, g ∉ Fz z j' → zShell (i11Metric Ecan g) C₁ z j' := by
    intro z hz j' hj'
    have hc : cubicalRadius z ≤ 5 ∧ (64 : ℝ) ^ j' ≤ 1 / 128 := ⟨hz, hsmall j' hj'⟩
    have := (Classical.choose_spec (hsh Ecan hcanE hE.2.1 z j' hc.1 hc.2)).2.2
    simp only [Fz, dif_pos hc]
    exact this
  have hAE : ∀ᵐ g ∂i11Law p, (∀ j : ℤ, ∀ z ∈ t21r5wGrid p.d j, ∀ j' : ℤ,
      cubicalRadius z ≤ 5 → j' ≤ -2 → g ∉ Fz z j' → zShell (i11Metric Ecan g) C₁ z j') ∧
      (Ecan g).toExtMetric.IsLength ∧ MetricBallsBoundedInput (Ecan g).toExtMetric := by
    have h1 : ∀ᵐ g ∂i11Law p, ∀ j : ℤ, ∀ z ∈ t21r5wGrid p.d j, ∀ j' : ℤ,
        cubicalRadius z ≤ 5 → j' ≤ -2 → g ∉ Fz z j' → zShell (i11Metric Ecan g) C₁ z j' := by
      rw [ae_all_iff]
      intro j
      rw [Filter.eventually_all_finset]
      intro z _
      rw [ae_all_iff]
      intro j'
      by_cases hz : cubicalRadius z ≤ 5
      · by_cases hj' : j' ≤ -2
        · exact (hFae z hz j' hj').mono fun g hg _ _ => hg
        · exact Eventually.of_forall fun g _ hj'' => absurd hj'' hj'
      · exact Eventually.of_forall fun g hz' => absurd hz' hz
    filter_upwards [h1, hE.2.1.length (i11Law p) id hid.isLGFPlusCont, hballs] with g h1 h2 h3
    exact ⟨h1, h2, h3⟩
  -- the site failure events and the union
  let Bad : Space p.d → ℤ → Set (Distribution p.d) := fun z j =>
    {g | (⌊Real.logb 4096 (ρm / (3 * (64 : ℝ) ^ j))⌋₊ - 1) / 2 ≤
      ((Finset.range (⌊Real.logb 4096 (ρm / (3 * (64 : ℝ) ^ j))⌋₊ - 1)).filter (fun k =>
        t21r5w2Lev j (⌊Real.logb 4096 (ρm / (3 * (64 : ℝ) ^ j))⌋₊ - 1) k ≤ -2 ∧
        g ∈ Fz z (t21r5w2Lev j (⌊Real.logb 4096 (ρm / (3 * (64 : ℝ) ^ j))⌋₊ - 1) k))).card}
  have hWfin := s4c_scaleWin_finite hε0 (one_pos : (0 : ℝ) < 1)
  set Wf := hWfin.toFinset with hWf
  let Gz : ℤ → Finset (Space p.d) := fun j =>
    (t21r5wGrid p.d j).filter (fun z => cubicalRadius z ≤ 5)
  have hcont : {g | ¬ S21UpperEnv p (Ecan g).toExtMetric g (t21r5w2Work p Ecan a W₀ g) C
      (C * (C₁ + 1)) 4096 a ρm (Jf ε)} ≤ᵐ[i11Law p] (⋃ j ∈ Wf, ⋃ z ∈ Gz j, Bad z j) := by
    filter_upwards [hAE] with g hg hgs
    by_contra hnot
    refine hgs (fun j hj z hz5 hW => ?_)
    have hjW : j ∈ HigherDimLQGMetric.scaleWin ε 1 := hJf ε hε0 hε64 hj
    have hzg : z ∈ t21r5wGrid p.d j := hW.1
    have hnb : g ∉ Bad z j := fun hb => hnot (mem_iUnion₂.2 ⟨j, hWfin.mem_toFinset.2 hjW,
      mem_iUnion₂.2 ⟨z, Finset.mem_filter.2 ⟨hzg, hz5⟩, hb⟩⟩)
    simp only [Bad, mem_setOf_eq, not_le] at hnb
    set M := ⌊Real.logb 4096 (ρm / (3 * (64 : ℝ) ^ j))⌋₊ - 1 with hM
    have hle : ((Finset.range M).filter (fun k => t21r5w2Lev j M k ≤ -2 ∧
        ¬ zShell (i11Metric Ecan g) C₁ z (t21r5w2Lev j M k))).card ≤
        ((Finset.range M).filter (fun k => t21r5w2Lev j M k ≤ -2 ∧
          g ∈ Fz z (t21r5w2Lev j M k))).card := by
      apply Finset.card_le_card
      intro k hk
      simp only [Finset.mem_filter] at hk ⊢
      refine ⟨hk.1, hk.2.1, ?_⟩
      by_contra hF
      exact hk.2.2 (hg.1 j z hzg _ hz5 hk.2.1 hF)
    have hcount : 2 * ((Finset.range M).filter (fun k => t21r5w2Lev j M k ≤ -2 ∧
        ¬ zShell (i11Metric Ecan g) C₁ z (t21r5w2Lev j M k))).card + 2 ≤ M := by omega
    obtain ⟨good, hgood, hcnt⟩ := t21r5w2_env_annuli hz5 j M hcount
    have hR : (0 : ℝ) < (64 : ℝ) ^ j := zpow_pos (by norm_num) j
    have hval : Continuous (Ecan g).toExtMetric.val := by
      apply LSCMetric.continuous_val_of_bounded_balls
      intro x
      refine (hg.2.2 x 1 ENNReal.one_lt_top).subset ?_
      intro y hy
      simp only [mem_setOf_eq] at hy ⊢
      rwa [(Ecan g).toExtMetric.comm]
    refine ⟨good, fun _ => univ, fun k hk => t21r5w2_allArm_coef_mono (hgood k hk) hcoef, hcnt,
      ?_⟩
    intro x y hx hy
    exact t21r5w2_ownRegion_of_middleShell _ hg.2.1 hval z hR (not_not.1 hW.2.2) x y hx hy
  -- the per-site bound
  set c : ℝ := (3 * ε / ρm) ^ (2 * p.d + 2) / φ ^ 3 with hc
  have hc0 : 0 ≤ c := by positivity
  have hsite' : ∀ j ∈ Wf, ∀ z ∈ Gz j, i11Law p (Bad z j) ≤ ENNReal.ofReal c := by
    intro j hj z hz
    have hjW : j ∈ HigherDimLQGMetric.scaleWin ε 1 := hWfin.mem_toFinset.1 hj
    have hz5 : cubicalRadius z ≤ 5 := (Finset.mem_filter.1 hz).2
    have hx : (0 : ℝ) < 64 ^ j := zpow_pos (by norm_num) j
    refine (hsite (i11Law p) id hid z (Fz z) (hFloc z) φ hφ0 hφ1 (hFmarg z hz5) j _).trans ?_
    apply ENNReal.ofReal_le_ofReal
    refine (t21r5w2_site_real p.d hρm hx).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    have : (64 : ℝ) ^ j ≤ ε * 1 := hjW.2
    rw [mul_one] at this
    exact div_le_div_of_nonneg_right (by linarith) hρm.le
  -- the grid and window counts
  have hGz : ∀ j ∈ Wf, ((Gz j).card : ℝ) ≤ (37 / ε ^ 2) ^ p.d := by
    intro j hj
    have hjW : j ∈ HigherDimLQGMetric.scaleWin ε 1 := hWfin.mem_toFinset.1 hj
    have hlow : ε ^ 2 ≤ (64 : ℝ) ^ j := by have := hjW.1; linarith
    have hx : (0 : ℝ) < 64 ^ j := zpow_pos (by norm_num) j
    have h1 : (Gz j).card ≤ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).card :=
      (Finset.card_filter_le _ _).trans Finset.card_image_le
    have h2 := gridIndex_card p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)
    have h3 : (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ : ℝ) < 4 / ((64 : ℝ) ^ j / 4) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h4 : 4 / ((64 : ℝ) ^ j / 4) ≤ 16 / ε ^ 2 := by
      rw [div_div_eq_mul_div, show (4 : ℝ) * 4 = 16 by norm_num]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hlow
    have h5 : (1 : ℝ) ≤ 1 / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    calc ((Gz j).card : ℝ) ≤ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).card := by
          exact_mod_cast h1
      _ = (2 * ((⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1 : ℕ) : ℝ) + 1) ^ p.d := h2
      _ ≤ (37 / ε ^ 2) ^ p.d := by
          apply pow_le_pow_left₀ (by positivity)
          push_cast
          have e : 37 / ε ^ 2 = 2 * (16 / ε ^ 2) + 5 * (1 / ε ^ 2) := by ring
          rw [e]
          linarith
  have hWcard : (Wf.card : ℝ) ≤ ε⁻¹ := by
    have e : (Wf.card : ℝ) = ((HigherDimLQGMetric.scaleWin ε 1).ncard : ℝ) := by
      rw [Set.ncard_eq_toFinset_card _ hWfin]
    rw [e]
    refine (S15.ncard_scaleWin_le hε0 hε1 one_pos).trans ?_
    have hx : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).2 hε1
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.2 hε0)
    have hlog0 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg hx
    have hl64 : 1 ≤ Real.log 64 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have := Real.exp_one_lt_d9
      linarith
    have : Real.logb 64 ε⁻¹ ≤ Real.log ε⁻¹ := by
      rw [Real.logb]; exact div_le_self hlog0 hl64
    linarith
  set A : ℝ := (37 / ε ^ 2) ^ p.d with hA
  have hAc : A * c = K * ε ^ 2 := by
    have e1 : (3 * ε / ρm) ^ (2 * p.d + 2) =
        (3 / ρm) ^ (2 * p.d + 2) * ((ε ^ 2) ^ p.d * ε ^ 2) := by
      rw [show 3 * ε / ρm = 3 / ρm * ε by ring, mul_pow]
      ring
    rw [hA, hc, hK, e1, div_pow]
    generalize (3 / ρm) ^ (2 * p.d + 2) = t
    have hε2 : (ε ^ 2) ^ p.d ≠ 0 := by positivity
    field_simp
  calc normLGFLaw p.d {g | ¬ S21UpperEnv p (Ecan g).toExtMetric g (t21r5w2Work p Ecan a W₀ g) C
        (C * (C₁ + 1)) 4096 a ρm (Jf ε)}
      ≤ i11Law p (⋃ j ∈ Wf, ⋃ z ∈ Gz j, Bad z j) := measure_mono_ae hcont
    _ ≤ ∑ j ∈ Wf, i11Law p (⋃ z ∈ Gz j, Bad z j) := measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Wf, ∑ z ∈ Gz j, i11Law p (Bad z j) :=
        Finset.sum_le_sum fun j _ => measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Wf, ∑ z ∈ Gz j, ENNReal.ofReal c :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun z hz => hsite' j hj z hz
    _ = ∑ j ∈ Wf, ENNReal.ofReal ((Gz j).card * c) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ ∑ j ∈ Wf, ENNReal.ofReal (A * c) := Finset.sum_le_sum fun j hj =>
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hGz j hj) hc0)
    _ = ENNReal.ofReal (Wf.card * (A * c)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ηU := by
        apply ENNReal.ofReal_le_ofReal
        rw [hAc]
        calc (Wf.card : ℝ) * (K * ε ^ 2) ≤ ε⁻¹ * (K * ε ^ 2) :=
              mul_le_mul_of_nonneg_right hWcard (by positivity)
          _ = K * ε := by field_simp
          _ ≤ ηU := by
              rw [lt_div_iff₀ hK0] at hεK
              linarith

/-! ### Assembly: the working-field and environment conjuncts -/

open Interfaces in
/-- **T3 for `d < 64` (conditional on the face Lemma 12.9): the working-field and
environment conjuncts of `T21R5InputR2` / `T21R5InputR3`, for one shared `Work`.**
For a canonical strong rule `Ecan` and `C > 0` there are `q₀ > 0` and `κ, λ = 4096, a` (chosen
before `ρm`, as in the bundle) such that for every `ρm > 0`, every certificate family `W₀` of the
step part (failure local on `ann z (c_d 64^j) ((4√d+1) 64^j)`, marginal `≤ q₀` at grid sites) and
every level family `Jf` with `Jf ε ⊆ Win(ε,1)` and `|Jf ε| > |Win|/4`, the labels
`t21r5w2Work p Ecan a W₀` satisfy, with `G = univ`: the dense working field at radius one, the
`Jf` density, the grid support and the upper-range environment. `W₀ ≡ True` and
`Jf ε = Win(ε,1)` are admissible (`t21r5w2_workEnv_bundle_lt64`). For every `d` see
`t21r5w2_workEnv`. -/
theorem t21r5w2_workEnv_lt64 (p : Parameters) (hd64 : p.d < 64) {Ecan : Rule p}
    (hcanE : Canonical p Ecan) (hE : Strong p Ecan) (hface : T21R5W2FaceShellInput p)
    {C : ℝ} (hC : 0 < C) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∃ κ lam a : ℝ, 0 < κ ∧ 1 < lam ∧ 0 < a ∧
      ∀ ρm : ℝ, 0 < ρm → ∀ W₀ : Distribution p.d → Space p.d → ℤ → Prop,
      (∀ (z : Space p.d) (j : ℤ), ∃ E : Set (Distribution p.d),
        MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
          (ann z (t21r5w2InnerC p.d * (64 : ℝ) ^ j)
            ((4 * Real.sqrt p.d + 1) * (64 : ℝ) ^ j))] E ∧
          {g | ¬ W₀ g z j} =ᵐ[i11Law p] E) →
      (∀ (j : ℤ), ∀ z ∈ t21r5wGrid p.d j, i11Law p {g | ¬ W₀ g z j} ≤ ENNReal.ofReal q₀) →
      ∀ Jf : ℝ → Set ℤ, (∀ ε : ℝ, 0 < ε → ε < 1 / 64 →
        Jf ε ⊆ HigherDimLQGMetric.scaleWin ε 1 ∧
          (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε 1).ncard < (Jf ε).ncard) →
      T21R5DenseWorkingAt (normLGFLaw p.d) (t21r5w2Work p Ecan a W₀) univ 1 ∧
        (∀ ε : ℝ, 0 < ε → ε < 1 / 64 → Jf ε ⊆ HigherDimLQGMetric.scaleWin ε 1 ∧
          Jf ε ⊆ univ ∧ (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε 1).ncard < (Jf ε).ncard) ∧
        (∀ g z j, t21r5w2Work p Ecan a W₀ g z j →
          z ∈ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image
            (gridPoint ((64 : ℝ) ^ j / 4))) ∧
        (∀ ηU : ℝ, 0 < ηU → ∃ εU : ℝ, 0 < εU ∧ ∀ ε ∈ Ioo 0 εU, normLGFLaw p.d
          {g | ¬ S21UpperEnv p (Ecan g).toExtMetric g (t21r5w2Work p Ecan a W₀ g) C κ lam a ρm
            (Jf ε)} ≤ ENNReal.ofReal ηU) := by
  have hQ : 0 < Q p := hE.1
  have hs := S11.t08vu_stdCappedInput hQ (s09_uniformEstimates_holds p hQ)
  have hballs : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (Ecan h).toExtMetric :=
    I13CanonicalBoundedBallsInput_holdsA (S01.s09_xferS11InputsA_holds p hQ hs) Ecan hcanE
  obtain ⟨q₀, hq₀, a, ha, hdense⟩ := t21r5w2_dense p hd64 hE hballs
  obtain ⟨κ, hκ, henv⟩ := t21r5w2_env p hcanE hE hballs (t21r5w2_shellAll p hQ hface) hC
  refine ⟨q₀, hq₀, κ, 4096, a, hκ, by norm_num, ha, fun ρm hρm W₀ hW₀loc hW₀marg Jf hJf => ?_⟩
  refine ⟨hdense W₀ hW₀loc hW₀marg, fun ε hε hε64 => ⟨(hJf ε hε hε64).1, subset_univ _,
    (hJf ε hε hε64).2⟩, t21r5w2Work_grid p Ecan a W₀, ?_⟩
  exact henv a W₀ ρm hρm Jf (fun ε hε hε64 => (hJf ε hε hε64).1)

/-- `Win(ε, 1)` has more than a quarter of its own levels (it is finite and nonempty). -/
theorem t21r5w2_win_quarter {ε : ℝ} (hε : 0 < ε) (hε64 : ε < 1 / 64) :
    (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε 1).ncard <
      (HigherDimLQGMetric.scaleWin ε 1).ncard := by
  have hfin := s4c_scaleWin_finite hε (one_pos : (0 : ℝ) < 1)
  have hpos : 0 < (HigherDimLQGMetric.scaleWin ε 1).ncard :=
    (Set.ncard_pos hfin).2 (S15.scaleWin_nonempty hε hε64 one_pos)
  have : (0 : ℝ) < (HigherDimLQGMetric.scaleWin ε 1).ncard := by exact_mod_cast hpos
  linarith

/-- **The four conjuncts in the bundle's own shape** (`W₀ ≡ True`, `G = univ`,
`Jf ε = Win(ε, 1)`, `εS = 1/64`), for `d < 64`, on the face Lemma 12.9. -/
theorem t21r5w2_workEnv_bundle_lt64 (p : Parameters) (hd64 : p.d < 64) {Ecan : Rule p}
    (hcanE : Canonical p Ecan) (hE : Strong p Ecan) (hface : T21R5W2FaceShellInput p)
    {C : ℝ} (hC : 0 < C) :
    ∃ κ lam a : ℝ, 0 < κ ∧ 1 < lam ∧ 0 < a ∧ ∀ ρm : ℝ, 0 < ρm →
      ∃ (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Jf : ℝ → Set ℤ) (εS : ℝ),
        0 < εS ∧ T21R5DenseWorkingAt (normLGFLaw p.d) Work G 1 ∧
        (∀ ε : ℝ, 0 < ε → ε < 1 / 64 → Jf ε ⊆ HigherDimLQGMetric.scaleWin ε 1 ∧ Jf ε ⊆ G ∧
          (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε 1).ncard < (Jf ε).ncard) ∧
        (∀ g z j, Work g z j → z ∈ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image
          (gridPoint ((64 : ℝ) ^ j / 4))) ∧
        (∀ ηU : ℝ, 0 < ηU → ∃ εU : ℝ, 0 < εU ∧ ∀ ε ∈ Ioo 0 εU, normLGFLaw p.d
          {g | ¬ S21UpperEnv p (Ecan g).toExtMetric g (Work g) C κ lam a ρm (Jf ε)} ≤
            ENNReal.ofReal ηU) := by
  obtain ⟨q₀, hq₀, κ, lam, a, hκ, hlam, ha, hmain⟩ := t21r5w2_workEnv_lt64 p hd64 hcanE hE hface hC
  refine ⟨κ, lam, a, hκ, hlam, ha, fun ρm hρm => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hmain ρm hρm (fun _ _ _ => True)
    (fun z j => ⟨∅, @MeasurableSet.empty _ (restrictionSigma _ _), by simp⟩)
    (fun j z _ => by simp) (fun ε => HigherDimLQGMetric.scaleWin ε 1)
    (fun ε hε hε64 => ⟨subset_rfl, t21r5w2_win_quarter hε hε64⟩)
  exact ⟨t21r5w2Work p Ecan a (fun _ _ _ => True), univ, fun ε => HigherDimLQGMetric.scaleWin ε 1,
    1 / 64, by norm_num, h1, h2, h3, h4⟩

/-! ### All dimensions: a grid site whose unit sphere avoids the net point (repair of Finding B)

For `d ≥ 64` the nearest grid site `s` of a net point `g` can have `‖s - g‖ ≈ 64^j`, i.e. `g` on
the unit sphere `∂B(s, 64^j)` of the label. Moving the site by one or two steps of the grid in one
coordinate changes `‖s - g‖²` by more than `u²/4` (`u = 64^j/4`) and keeps it within cubical
distance `13u/8 < 64^j/2` of `g`; one of the two sites then has `‖s - g‖ ∉ [511/512, 513/512]·64^j`.
The label event is local on the cubical shell `64^j/2 < ‖·-s‖_∞ < 3·64^j` together with a thin
Euclidean shell about `∂B(s, 64^j)` (`t21r5w2V`); this set avoids `B(g, 64^j/1024)`. -/

/-- **One coordinate step** (arithmetic): for a grid index `kk` with `kk·u = g + a`, `|a| ≤ u/2`,
`|g| ≤ 4 + u/2` and `N ≥ 4/u + 1`, some `m` keeps `kk + m` in `[-N, N]`, moves by at most
`13u/8` from `g`, and increases the square distance by more than `u²/4`. -/
theorem t21r5w2_step1D {u g a : ℝ} {kk : ℤ} {N : ℕ} (hu : 0 < u) (hk : (kk : ℝ) * u = g + a)
    (ha : |a| ≤ u / 2) (hg : |g| ≤ 4 + u / 2) (hN : 4 / u + 1 ≤ (N : ℝ)) :
    ∃ m : ℤ, -(N : ℤ) ≤ kk + m ∧ kk + m ≤ N ∧ |a + m * u| ≤ 13 * u / 8 ∧
      u ^ 2 / 4 < (a + m * u) ^ 2 - a ^ 2 := by
  rw [abs_le] at ha hg
  have hk' : (kk : ℝ) = (g + a) / u := by rw [eq_div_iff hu.ne']; exact hk
  have h4u : 4 / u * u = 4 := by field_simp
  have hkhi : (kk : ℝ) ≤ 4 / u + 1 := by
    rw [hk', div_le_iff₀ hu, add_mul, h4u]; linarith
  have hklo : -(4 / u + 1) ≤ (kk : ℝ) := by
    rw [hk', le_div_iff₀ hu, neg_mul, add_mul, h4u]; linarith
  have h4pos : 0 < 4 / u := by positivity
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hNz : (1 : ℤ) ≤ (N : ℤ) := by
    have : (1 : ℕ) ≤ N := by exact_mod_cast hN1
    exact_mod_cast this
  -- integer bounds from real ones
  have toInt_le : ∀ (x : ℤ) (y : ℝ), (x : ℝ) < y + 1 → y ≤ (N : ℝ) → x ≤ N := by
    intro x y h1 h2
    have : (x : ℝ) < ((N : ℤ) : ℝ) + 1 := by push_cast; linarith
    have : x < (N : ℤ) + 1 := by exact_mod_cast this
    omega
  have toInt_ge : ∀ (x : ℤ) (y : ℝ), -y - 1 < (x : ℝ) → y ≤ (N : ℝ) → -(N : ℤ) ≤ x := by
    intro x y h1 h2
    have : -((N : ℤ) : ℝ) - 1 < (x : ℝ) := by push_cast; linarith
    have : -(N : ℤ) - 1 < x := by exact_mod_cast this
    omega
  by_cases hA : |a| < 3 * u / 8
  · rw [abs_lt] at hA
    by_cases ha0 : a ≤ 0
    · refine ⟨1, ?_, ?_, ?_, ?_⟩
      · exact toInt_ge _ (4 / u + 1) (by push_cast; linarith) hN
      · refine toInt_le _ (4 / u + 1) ?_ hN
        have : (kk : ℝ) ≤ 4 / u + 1 / 2 := by
          rw [hk', div_le_iff₀ hu, add_mul, h4u]; linarith
        push_cast; linarith
      · push_cast; rw [abs_le]; constructor <;> linarith
      · push_cast; nlinarith
    · push Not at ha0
      refine ⟨-1, ?_, ?_, ?_, ?_⟩
      · refine toInt_ge _ (4 / u + 1) ?_ hN
        have : -(4 / u + 1 / 2) ≤ (kk : ℝ) := by
          rw [hk', le_div_iff₀ hu, neg_mul, add_mul, h4u]; linarith
        push_cast; linarith
      · exact toInt_le _ (4 / u + 1) (by push_cast; linarith) hN
      · push_cast; rw [abs_le]; constructor <;> linarith
      · push_cast; nlinarith
  · push Not at hA
    rw [le_abs'] at hA
    by_cases hg0 : 0 ≤ g
    · rcases hA with hA | hA
      · -- a ≤ -3u/8 : step -1
        refine ⟨-1, ?_, ?_, ?_, ?_⟩
        · have : (0 : ℝ) < (kk : ℝ) + 1 := by
            have : -(1 / 2 : ℝ) ≤ kk := by
              rw [hk', le_div_iff₀ hu]; linarith
            linarith
          have : (0 : ℤ) < kk + 1 := by exact_mod_cast this
          omega
        · exact toInt_le _ (4 / u + 1) (by push_cast; linarith) hN
        · push_cast; rw [abs_le]; constructor <;> linarith
        · push_cast; nlinarith
      · -- a ≥ 3u/8 : step -2
        refine ⟨-2, ?_, ?_, ?_, ?_⟩
        · have : (0 : ℝ) < (kk : ℝ) := by
            rw [hk']; apply div_pos _ hu; linarith
          have : (0 : ℤ) < kk := by exact_mod_cast this
          omega
        · exact toInt_le _ (4 / u + 1) (by push_cast; linarith) hN
        · push_cast; rw [abs_le]; constructor <;> linarith
        · push_cast; nlinarith
    · push Not at hg0
      rcases hA with hA | hA
      · -- a ≤ -3u/8 : step 2
        refine ⟨2, ?_, ?_, ?_, ?_⟩
        · exact toInt_ge _ (4 / u + 1) (by push_cast; linarith) hN
        · have : (kk : ℝ) < 0 := by
            rw [hk']; apply div_neg_of_neg_of_pos _ hu; linarith
          have : kk < 0 := by exact_mod_cast this
          omega
        · push_cast; rw [abs_le]; constructor <;> linarith
        · push_cast; nlinarith
      · -- a ≥ 3u/8 : step 1
        refine ⟨1, ?_, ?_, ?_, ?_⟩
        · exact toInt_ge _ (4 / u + 1) (by push_cast; linarith) hN
        · have : (kk : ℝ) < 1 := by
            rw [hk', div_lt_iff₀ hu]; linarith
          have : kk < 1 := by exact_mod_cast this
          omega
        · push_cast; rw [abs_le]; constructor <;> linarith
        · push_cast; nlinarith

theorem t21r5w2_gridPoint_update {d : ℕ} (u : ℝ) (k : Fin d → ℤ) (i₀ : Fin d) (m : ℤ) :
    gridPoint u (Function.update k i₀ (k i₀ + m)) =
      gridPoint u k + ((m : ℝ) * u) • EuclideanSpace.single i₀ (1 : ℝ) := by
  ext i
  by_cases hi : i = i₀
  · subst hi
    simp [gridPoint]
    ring
  · simp [gridPoint, Function.update_of_ne hi, EuclideanSpace.single_apply, hi]

theorem t21r5w2_norm_sq_add_single {d : ℕ} (v : Space d) (i₀ : Fin d) (t : ℝ) :
    ‖v + t • EuclideanSpace.single i₀ (1 : ℝ)‖ ^ 2 = ‖v‖ ^ 2 + ((v i₀ + t) ^ 2 - (v i₀) ^ 2) := by
  rw [norm_add_sq_real, real_inner_smul_right, EuclideanSpace.inner_single_right, norm_smul,
    EuclideanSpace.norm_single]
  simp only [norm_one, mul_one, Real.norm_eq_abs, one_mul]
  rw [sq_abs]
  simp only [starRingEnd_apply, star_trivial]
  ring

/-- **A good level-`j` grid site of a point `g`** (all `d ≥ 1`): within cubical distance
`13·64^j/32` of `g`, with `‖s - g‖` outside `[511/512, 513/512]·64^j`. -/
theorem t21r5w2_exists_goodSite {d : ℕ} (hd : 1 ≤ d) (j : ℤ) {g : Space d}
    (hg : cubicalRadius g ≤ 4 + (64 : ℝ) ^ j / 8) :
    ∃ s ∈ t21r5wGrid d j, cubicalRadius (g - s) ≤ 13 * (64 : ℝ) ^ j / 32 ∧
      (‖s - g‖ < 511 / 512 * (64 : ℝ) ^ j ∨ 513 / 512 * (64 : ℝ) ^ j < ‖s - g‖) := by
  set u : ℝ := (64 : ℝ) ^ j / 4 with hu_def
  have hu : 0 < u := by positivity
  have hR : (64 : ℝ) ^ j = 4 * u := by rw [hu_def]; ring
  obtain ⟨k, hk, hkx⟩ := t21r5w2_exists_gridPoint_near hu (x := g) (by rw [hu_def]; linarith)
  have hs₀mem : gridPoint u k ∈ t21r5wGrid d j := Finset.mem_image_of_mem _ hk
  by_cases hgood : ‖gridPoint u k - g‖ < 511 / 512 * (64 : ℝ) ^ j ∨
      513 / 512 * (64 : ℝ) ^ j < ‖gridPoint u k - g‖
  · exact ⟨gridPoint u k, hs₀mem, by rw [hR]; linarith, hgood⟩
  push Not at hgood
  obtain ⟨hlo, -⟩ := hgood
  set i₀ : Fin d := ⟨0, hd⟩
  set a : ℝ := (gridPoint u k - g) i₀ with ha_def
  have hs₀i : ∀ i, (gridPoint u k) i = (k i : ℝ) * u := fun i => by simp [gridPoint]
  have hkeq : (k i₀ : ℝ) * u = g i₀ + a := by
    rw [ha_def, PiLp.sub_apply, hs₀i]; ring
  have ha : |a| ≤ u / 2 := by
    have h1 := t21r5w2_abs_le (g - gridPoint u k) i₀
    rw [PiLp.sub_apply] at h1
    rw [ha_def, PiLp.sub_apply, abs_sub_comm]
    linarith
  have hgi : |g i₀| ≤ 4 + u / 2 := by
    have := t21r5w2_abs_le g i₀
    rw [hu_def]; linarith
  have hN : 4 / u + 1 ≤ ((⌈4 / u⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.le_ceil (4 / u)]
  obtain ⟨m, hm1, hm2, hm3, hm4⟩ := t21r5w2_step1D hu hkeq ha hgi hN
  set k' := Function.update k i₀ (k i₀ + m) with hk'
  have hk'mem : k' ∈ gridIndex d (⌈4 / u⌉₊ + 1) := by
    rw [gridIndex, Fintype.mem_piFinset] at hk ⊢
    intro i
    by_cases hi : i = i₀
    · subst hi
      rw [hk', Function.update_self, Finset.mem_Icc]
      exact ⟨hm1, hm2⟩
    · rw [hk', Function.update_of_ne hi]
      exact hk i
  refine ⟨gridPoint u k', Finset.mem_image_of_mem _ hk'mem, ?_, Or.inr ?_⟩
  · unfold cubicalRadius
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Real.norm_eq_abs, PiLp.sub_apply, hk', t21r5w2_gridPoint_update, PiLp.add_apply,
      PiLp.smul_apply, EuclideanSpace.single_apply]
    by_cases hi : i = i₀
    · subst hi
      simp only [if_true, smul_eq_mul, mul_one]
      have e : g i₀ - ((gridPoint u k) i₀ + (m : ℝ) * u) = -(a + (m : ℝ) * u) := by
        rw [ha_def, PiLp.sub_apply]; ring
      rw [e, abs_neg, hR]
      linarith
    · simp only [hi, if_false, smul_eq_mul, mul_zero, add_zero]
      have h1 := t21r5w2_abs_le (g - gridPoint u k) i
      rw [PiLp.sub_apply] at h1
      rw [hR]
      linarith
  · have hsq : ‖gridPoint u k' - g‖ ^ 2 = ‖gridPoint u k - g‖ ^ 2 + ((a + (m : ℝ) * u) ^ 2 - a ^ 2) := by
      rw [hk', t21r5w2_gridPoint_update, show gridPoint u k + ((m : ℝ) * u) • EuclideanSpace.single i₀ (1 : ℝ) - g =
        (gridPoint u k - g) + ((m : ℝ) * u) • EuclideanSpace.single i₀ (1 : ℝ) by abel,
        t21r5w2_norm_sq_add_single]
    have hlo2 : (511 / 512 * (64 : ℝ) ^ j) ^ 2 ≤ ‖gridPoint u k - g‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlo 2
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    rw [hsq]
    rw [hR] at hlo2 ⊢
    nlinarith

/-- **The label's locality domain** about `s` at radius `R`: the open cubical shell
`R/2 < ‖y-s‖_∞ < 3R` together with the thin Euclidean shell `|‖y-s‖ - R| < R/2048`. -/
def t21r5w2V (d : ℕ) (s : Space d) (R : ℝ) : TopologicalSpace.Opens (Space d) :=
  ⟨{y | R / 2 < cubicalRadius (y - s) ∧ cubicalRadius (y - s) < 3 * R} ∪
    {y | |‖y - s‖ - R| < R / 2048}, by
    have hc : Continuous fun y : Space d => cubicalRadius (y - s) :=
      Interfaces.i11_cubicalRadius_continuous.comp (continuous_id.sub continuous_const)
    have hn : Continuous fun y : Space d => |‖y - s‖ - R| :=
      continuous_abs.comp ((continuous_norm.comp (continuous_id.sub continuous_const)).sub
        continuous_const)
    exact ((isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)).union
      (isOpen_lt hn continuous_const)⟩

theorem t21r5w2V_sphere {d : ℕ} (s : Space d) {R : ℝ} (hR : 0 < R) :
    Metric.sphere s R ⊆ (t21r5w2V d s R : Set (Space d)) := by
  intro y hy
  rw [Metric.mem_sphere, dist_eq_norm] at hy
  right
  change |‖y - s‖ - R| < R / 2048
  rw [hy, sub_self, abs_zero]
  positivity

theorem t21r5w2V_middle {d : ℕ} (s : Space d) {R : ℝ} (hR : 0 < R) :
    e24MiddleShell s R ⊆ (t21r5w2V d s R : Set (Space d)) := by
  intro y hy
  obtain ⟨h1, h2⟩ := hy
  left
  exact ⟨by linarith, by linarith⟩

/-- `t21r5w2V s R` avoids `B(g, R/1024)` when `g` is within cubical distance `13R/32` of `s` and
off the shell `‖s - g‖ ∈ [511/512, 513/512]·R`. -/
theorem t21r5w2V_subset_ann {d : ℕ} (hd : 1 ≤ d) {s g : Space d} {R : ℝ} (hR : 0 < R)
    (hc : cubicalRadius (g - s) ≤ 13 * R / 32)
    (hn : ‖s - g‖ < 511 / 512 * R ∨ 513 / 512 * R < ‖s - g‖) :
    (t21r5w2V d s R : Set (Space d)) ⊆ ann g (1 / 1024 * R) ((4 * Real.sqrt d + 1) * R) := by
  have hs1 : 1 ≤ Real.sqrt (d : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
  have hgs : ‖s - g‖ ≤ Real.sqrt d * (13 * R / 32) := by
    rw [norm_sub_rev]
    exact (norm_le_sqrt_mul_cubicalRadius (g - s)).trans
      (mul_le_mul_of_nonneg_left hc (by positivity))
  intro y hy
  change 1 / 1024 * R < ‖y - g‖ ∧ ‖y - g‖ < (4 * Real.sqrt d + 1) * R
  have t1 := norm_sub_le (y - g) (s - g)
  have t2 := norm_sub_le (y - s) (g - s)
  have e1 : y - g - (s - g) = y - s := by abel
  have e2 : y - s - (g - s) = y - g := by abel
  rw [e1] at t1
  rw [e2, norm_sub_rev g s] at t2
  have t3 := norm_sub_le_norm_sub_add_norm_sub s y g
  rw [norm_sub_rev s y] at t3
  rcases hy with ⟨h1, h2⟩ | h3
  · have hcub : cubicalRadius (y - s) ≤ cubicalRadius (y - g) + cubicalRadius (g - s) := by
      have := norm_add_le (fun i : Fin d => (y - g) i) (fun i : Fin d => (g - s) i)
      have e : (fun i : Fin d => (y - g) i) + (fun i : Fin d => (g - s) i) =
          fun i : Fin d => (y - s) i := by
        funext i; simp
      rw [e] at this
      exact this
    have hyg := cubicalRadius_le_norm (y - g)
    have hys : ‖y - s‖ ≤ Real.sqrt d * cubicalRadius (y - s) :=
      norm_le_sqrt_mul_cubicalRadius (y - s)
    have hys' : Real.sqrt d * cubicalRadius (y - s) ≤ Real.sqrt d * (3 * R) :=
      mul_le_mul_of_nonneg_left h2.le (by positivity)
    constructor
    · nlinarith
    · nlinarith
  · change |‖y - s‖ - R| < R / 2048 at h3
    rw [abs_lt] at h3
    obtain ⟨h3a, h3b⟩ := h3
    constructor
    · rcases hn with hn | hn <;> nlinarith
    · nlinarith

open Classical in
/-- The good level-`j` grid site attached to a point `g` (`t21r5w2_exists_goodSite`). -/
def t21r5w2SiteBad2 {d : ℕ} {Ω : Type*} (bad : Space d → ℤ → Set Ω) (g : Space d) (j : ℤ) :
    Set Ω :=
  if h : ∃ s ∈ t21r5wGrid d j, cubicalRadius (g - s) ≤ 13 * (64 : ℝ) ^ j / 32 ∧
      (‖s - g‖ < 511 / 512 * (64 : ℝ) ^ j ∨ 513 / 512 * (64 : ℝ) ^ j < ‖s - g‖)
  then bad h.choose j else ∅

theorem t21r5w2_siteBad2_local {d : ℕ} (hd : 1 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (h : Ω → DistRd d) (bad : Space d → ℤ → Set Ω)
    (hloc : ∀ z j, ∃ E : Set Ω,
      MeasurableSet[restrictionSigma h (t21r5w2V d z ((64 : ℝ) ^ j) : Set (Space d))] E ∧
        bad z j =ᵐ[P] E) (g : Space d) (j : ℤ) :
    ∃ E : Set Ω, MeasurableSet[restrictionSigma h
        (ann g (1 / 1024 * (64 : ℝ) ^ j) ((4 * Real.sqrt d + 1) * (64 : ℝ) ^ j))] E ∧
      t21r5w2SiteBad2 bad g j =ᵐ[P] E := by
  classical
  unfold t21r5w2SiteBad2
  split_ifs with hs
  · obtain ⟨E, hE, hEq⟩ := hloc hs.choose j
    refine ⟨E, restrictionSigma_mono h (t21r5w2V_subset_ann hd (by positivity)
      hs.choose_spec.2.1 hs.choose_spec.2.2) E hE, hEq⟩
  · exact ⟨∅, @MeasurableSet.empty _ (restrictionSigma h _), ae_eq_refl _⟩

theorem t21r5w2_siteBad2_marg {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (bad : Space d → ℤ → Set Ω) (j : ℤ) {q : ℝ≥0∞}
    (hmarg : ∀ z ∈ t21r5wGrid d j, P (bad z j) ≤ q) (g : Space d) :
    P (t21r5w2SiteBad2 bad g j) ≤ q := by
  classical
  unfold t21r5w2SiteBad2
  split_ifs with hs
  · exact hmarg _ hs.choose_spec.1
  · simp

open Classical in
/-- **Lemma 2.9's all-point form with labels on T21-R5's level grids, every `d ≥ 1`.** As
`t21r5w2_grid_dense`, for events `bad z j` a.e. measurable for the field on the label domain
`t21r5w2V z 64^j` (cubical shell `64^j/2 < ‖·-z‖_∞ < 3·64^j` and the thin Euclidean shell about
`∂B(z, 64^j)`) modulo constants. The label of a net point `g` is read at a good grid site
(`t21r5w2_exists_goodSite`), whose domain avoids `B(g, 64^j/1024)` (`t21r5w2V_subset_ann`); the
net is twice as fine (`τ = ε²/16`). -/
theorem t21r5w2_grid_dense2 {d : ℕ} (hd : 1 ≤ d) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ ≤ 1 ∧ ∃ Cc : ℝ, 0 < Cc ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∀ bad : Space d → ℤ → Set Ω,
      (∀ z j, ∃ E : Set Ω,
        MeasurableSet[restrictionSigma h (t21r5w2V d z ((64 : ℝ) ^ j) : Set (Space d))] E ∧
          bad z j =ᵐ[P] E) →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 64 → ∀ J : Set ℤ,
      J ⊆ scaleWin ε 1 →
      (1 / 4 : ℝ) * ((scaleWin ε 1).ncard : ℝ) < (J.ncard : ℝ) →
      (∀ j ∈ J, ∀ z ∈ t21r5wGrid d j, P (bad z j) ≤ ENNReal.ofReal q₀) →
      P {ω | ¬ ∀ x ∈ cappedConstraint (0 : Space d) 1,
        J.ncard ≤ 2 * {j ∈ J | ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
          (z ∈ t21r5wGrid d j ∧ ω ∉ bad z j)}.ncard} ≤
        ENNReal.ofReal (Cc * Real.exp (-(J.ncard : ℝ))) := by
  have hs0 : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
  have ha' : (0 : ℝ) < 1 / 1024 := by norm_num
  have hab' : (1 / 1024 : ℝ) < 4 * Real.sqrt d + 1 := by linarith
  obtain ⟨ℓ, hℓ, hcol⟩ := e24_color_intersection_bound hd ha' hab'
  set θ : ℝ := Real.exp (-1) / (2 * (64 : ℝ) ^ (8 * d)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by positivity)]
    have h1 := Real.exp_le_one_iff.2 (by norm_num : (-1 : ℝ) ≤ 0)
    have h2 : (1 : ℝ) ≤ (64 : ℝ) ^ (8 * d) := one_le_pow₀ (by norm_num)
    nlinarith
  have hq0 : θ ^ (4 * ℓ) ≤ 1 := pow_le_one₀ hθ0.le hθ1
  refine ⟨θ ^ (4 * ℓ), by positivity, hq0, (8 * (17 * 64 ^ 2)) ^ d, by positivity, ?_⟩
  intro Ω _ P _ h hh bad hloc ε hε hε64 J hJW hJcard hmarg
  have hR : (0 : ℝ) < 1 := one_pos
  have hWfin := s4c_scaleWin_finite hε hR
  have hJfin : J.Finite := hWfin.subset hJW
  set Jf := hJfin.toFinset with hJf
  have hJncard : J.ncard = Jf.card := Set.ncard_eq_toFinset_card J hJfin
  set jtop : ℤ := ⌊Real.logb 64 (ε * 1)⌋ with hjtop
  have hJtop : ∀ j ∈ Jf, j ≤ jtop := by
    intro j hj
    have hjW := hJW (hJfin.mem_toFinset.1 hj)
    rw [s4c_scaleWin_eq_Icc hε hR] at hjW
    exact hjW.2
  set τ : ℝ := ε ^ 2 / 16 with hτ
  have hτ0 : 0 < τ := by positivity
  set G := HigherDimLFPP.Osc.grid (0 : Space d) 4 τ with hG
  let bad' : Space d → ℤ → Set Ω := t21r5w2SiteBad2 bad
  let Fail : Space d → Set Ω := fun g =>
    {ω | ¬ (Jf.card ≤ 2 * (Jf.filter (fun j => ω ∉ bad' g j)).card)}
  have hcover : {ω | ¬ ∀ x ∈ cappedConstraint (0 : Space d) 1,
      J.ncard ≤ 2 * {j ∈ J | ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
        (z ∈ t21r5wGrid d j ∧ ω ∉ bad z j)}.ncard} ⊆ ⋃ g ∈ G, Fail g := by
    intro ω hω
    by_contra hnot
    apply hω
    intro x hx
    simp only [mem_iUnion₂, not_exists] at hnot
    have hx4 : cubicalRadius x ≤ 4 := by
      have := hx.2; rw [sub_zero, mul_one] at this; exact this
    have hxbox : x ∈ HigherDimLFPP.Osc.box (0 : Space d) 4 := by
      intro i
      have h1 : ‖(fun k : Fin d => x k) i‖ ≤ cubicalRadius x :=
        norm_le_pi_norm (fun k : Fin d => x k) i
      simp only [Real.norm_eq_abs] at h1
      simpa using h1.trans hx4
    set g := HigherDimLFPP.Osc.gridOf (0 : Space d) 4 τ x with hg
    have hgG : g ∈ G := HigherDimLFPP.Osc.gridOf_mem_grid _ hτ0 hxbox
    have hgood := hnot g hgG
    simp only [Fail, mem_ofPred_eq, not_not] at hgood
    have hclose : cubicalRadius (x - g) < τ := by
      unfold cubicalRadius
      rw [pi_norm_lt_iff hτ0]
      intro i
      obtain ⟨h1, h2⟩ := HigherDimLFPP.Osc.gridOf_coord _ hτ0 hxbox i
      rw [Real.norm_eq_abs, abs_lt]
      have e : (x - g) i = x i - g i := rfl
      constructor <;> linarith
    have hgρ : cubicalRadius g ≤ cubicalRadius x + τ := by
      have h1 := s21_cubicalRadius_sub_le' x (x - g)
      rw [show x - (x - g) = g by abel] at h1
      linarith
    have hsubset : ((Jf.filter (fun j => ω ∉ bad' g j) : Finset ℤ) : Set ℤ) ⊆
        {j ∈ J | ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
          (z ∈ t21r5wGrid d j ∧ ω ∉ bad z j)} := by
      intro j hj
      rw [Finset.coe_filter] at hj
      obtain ⟨hjJ, hjb⟩ := hj
      have hjJ' := hJfin.mem_toFinset.1 hjJ
      have hlow : ε ^ 2 * 1 ≤ (64 : ℝ) ^ j := (hJW hjJ').1
      have hτj : τ ≤ (64 : ℝ) ^ j / 16 := by rw [hτ]; linarith
      have hgle : cubicalRadius g ≤ 4 + (64 : ℝ) ^ j / 8 := by
        have : (0 : ℝ) < (64 : ℝ) ^ j := by positivity
        linarith
      have hsite : ∃ s ∈ t21r5wGrid d j, cubicalRadius (g - s) ≤ 13 * (64 : ℝ) ^ j / 32 ∧
          (‖s - g‖ < 511 / 512 * (64 : ℝ) ^ j ∨ 513 / 512 * (64 : ℝ) ^ j < ‖s - g‖) :=
        t21r5w2_exists_goodSite hd j hgle
      have hb' : bad' g j = bad hsite.choose j := by
        simp only [bad', t21r5w2SiteBad2, dif_pos hsite]
      rw [hb'] at hjb
      refine ⟨hjJ', hsite.choose, ?_, hsite.choose_spec.1, hjb⟩
      have h2 : cubicalRadius (x - hsite.choose) ≤
          cubicalRadius (x - g) + cubicalRadius (g - hsite.choose) := by
        have := norm_add_le (fun i : Fin d => (x - g) i) (fun i : Fin d => (g - hsite.choose) i)
        have e : (fun i : Fin d => (x - g) i) + (fun i : Fin d => (g - hsite.choose) i) =
            fun i : Fin d => (x - hsite.choose) i := by
          funext i; simp
        rw [e] at this
        exact this
      have h3 := hsite.choose_spec.2.1
      have hpos : (0 : ℝ) < (64 : ℝ) ^ j := by positivity
      linarith
    have hfin : {j ∈ J | ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
        (z ∈ t21r5wGrid d j ∧ ω ∉ bad z j)}.Finite := hJfin.subset fun j hj => hj.1
    have hle := Set.ncard_le_ncard hsubset hfin
    rw [Set.ncard_coe_finset] at hle
    rw [hJncard]
    omega
  have hq1 : ENNReal.ofReal (θ ^ (4 * ℓ)) ≤ 1 := ENNReal.ofReal_le_one.2 hq0
  have hcenter : ∀ g, P (Fail g) ≤
      2 ^ Jf.card * (ENNReal.ofReal (θ ^ (4 * ℓ))) ^ ((Jf.card : ℝ) / (4 * ℓ)) := by
    intro g
    apply e24_center_failure_bound P hℓ (bad' g) hq1 Jf
    intro T hT
    exact hcol P h hh g jtop (bad' g) (t21r5w2_siteBad2_local hd P h bad hloc g) _ hq1 T
      (fun j hj => hJtop j (hT hj))
      (fun j hj => t21r5w2_siteBad2_marg P bad j
        (fun z hz => hmarg j (hJfin.mem_toFinset.1 (hT hj)) z hz) g)
  have hpow : (ENNReal.ofReal (θ ^ (4 * ℓ))) ^ ((Jf.card : ℝ) / (4 * ℓ)) =
      ENNReal.ofReal θ ^ Jf.card := by
    rw [ENNReal.ofReal_pow hθ0.le, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_natCast]
    congr 1
    have : ((ℓ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne'
    push_cast
    field_simp
  have hGcard : (G.card : ℝ) ≤ 8 ^ d * (16 / ε ^ 2 + 1) ^ d := by
    have hc := HigherDimLFPP.Osc.card_grid_le (0 : Space d) (by positivity : (0 : ℝ) ≤ 4) hτ0
    have e : 2 * 4 / τ = 128 / ε ^ 2 := by
      rw [hτ]
      field_simp
      ring
    rw [e] at hc
    refine hc.trans ?_
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have : (0 : ℝ) < ε ^ 2 := by positivity
    rw [mul_add, mul_one, show (8 : ℝ) * (16 / ε ^ 2) = 128 / ε ^ 2 by ring]
    linarith
  have hreal := e24_grid_union_real (d := d) (n := Jf.card) hε (by linarith)
    (s4c_scaleWin_count hε hε64 hR) (by rw [← hJncard]; exact hJcard)
  calc P {ω | ¬ ∀ x ∈ cappedConstraint (0 : Space d) 1,
        J.ncard ≤ 2 * {j ∈ J | ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
          (z ∈ t21r5wGrid d j ∧ ω ∉ bad z j)}.ncard}
      ≤ P (⋃ g ∈ G, Fail g) := measure_mono hcover
    _ ≤ ∑ g ∈ G, P (Fail g) := measure_biUnion_finset_le G _
    _ ≤ ∑ _g ∈ G, 2 ^ Jf.card * ENNReal.ofReal θ ^ Jf.card :=
        Finset.sum_le_sum fun g _ => (hcenter g).trans_eq (by rw [hpow])
    _ = ENNReal.ofReal (G.card * (2 * θ) ^ Jf.card) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_pow, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_pow hθ0.le, ENNReal.ofReal_ofNat]
    _ ≤ ENNReal.ofReal ((8 * (17 * 64 ^ 2)) ^ d * Real.exp (-(J.ncard : ℝ))) := by
        apply ENNReal.ofReal_le_ofReal
        rw [hJncard, mul_pow (8 : ℝ) (17 * 64 ^ 2 : ℝ) d, mul_assoc]
        calc (G.card : ℝ) * (2 * θ) ^ Jf.card
            ≤ 8 ^ d * (16 / ε ^ 2 + 1) ^ d * (2 * θ) ^ Jf.card :=
              mul_le_mul_of_nonneg_right hGcard (by positivity)
          _ = 8 ^ d * ((16 / ε ^ 2 + 1) ^ d * (2 * θ) ^ Jf.card) := by ring
          _ ≤ 8 ^ d * ((17 * 64 ^ 2) ^ d * Real.exp (-(Jf.card : ℝ))) :=
              mul_le_mul_of_nonneg_left hreal (by positivity)

open Assembly Interfaces in
attribute [local instance] epigraphBorel in
/-- **Locality of the lower-crossing event on any open set containing the unit sphere
`∂B(z, R)` and the middle shell** (the proof of `t21r5w2_crossingEventLocal`). -/
theorem t21r5w2_crossingEventLocalOn (p : Parameters) {A : Rule p} (hApre : PreStrong p A)
    (hballs : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (A h).toExtMetric) (c : ℝ → ℝ)
    (m : ℝ) (z : Space p.d) {R : ℝ} (hR : 0 < R) (J : TopologicalSpace.Opens (Space p.d))
    (hS : Metric.sphere z R ⊆ (J : Set (Space p.d)))
    (hM : e24MiddleShell z R ⊆ (J : Set (Space p.d))) :
    ∃ F : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d) J] F ∧
      e24CrossingEvent p A c z R m =ᵐ[i11Law p] F := by
  let gf : Distribution p.d → Distribution p.d := fun ω =>
    HigherDimLQGMetric.addConst ω (-HigherDimLQGMetric.sphereAvg ω R z)
  have hid := (i11_isNormalizedLGF_id p).1
  have hgf : HigherDimLQGMetric.IsWholeSpaceLGF gf (i11Law p) :=
    hid.addConst (HigherDimLQGMetric.measurable_sphereAvg_left R z).neg
  obtain ⟨FA, -, hFA⟩ := hApre.locality (i11Law p) gf hgf.isLGFPlusCont J
  have hscale : ∀ᵐ h ∂i11Law p, ∀ κ : ℝ, (A (HigherDimLQGMetric.addConst h κ)).toExtMetric =
      (A h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _) := by
    filter_upwards [hApre.weyl (i11Law p) id hid.isLGFPlusCont,
      hApre.length (i11Law p) id hid.isLGFPlusCont] with h hW hL κ
    exact s18b2_addConst_eq_scale (fun g => (A g).toExtMetric) h (fun f x y => hW f x y) hL κ
  let Good : Distribution p.d → Prop := fun h =>
    (∀ κ : ℝ, (A (HigherDimLQGMetric.addConst h κ)).toExtMetric =
        (A h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _)) ∧
    (∀ q : J × J, internal (A (gf h)) J q.1 q.2 = FA (HigherDimLQGMetric.restrictTo J (gf h)) q) ∧
    (A (gf h)).toExtMetric.IsLength ∧ MetricBallsBoundedInput (A h).toExtMetric
  have hGood : ∀ᵐ h ∂i11Law p, Good h := by
    filter_upwards [hscale, hFA, hApre.length (i11Law p) gf hgf.isLGFPlusCont,
      hballs] with h h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hval : ∀ h, Good h → Continuous (A (gf h)).toExtMetric.val := by
    intro h hg
    set κ := HigherDimLQGMetric.sphereAvg h R z
    set l := Real.exp (p.ξ.1 * κ)
    have hl0 : 0 < l := Real.exp_pos _
    apply LSCMetric.continuous_val_of_bounded_balls
    intro x
    refine (hg.2.2.2 x (ENNReal.ofReal l) ENNReal.ofReal_lt_top).subset ?_
    intro y hy
    simp only [mem_ofPred_eq] at hy ⊢
    have hsc := congrArg (fun e : ExtMetric (Space p.d) => e (y, x)) (hg.1 (-κ))
    simp only [ExtMetric.scale_apply] at hsc
    have hsc' : (A (gf h)) (y, x) =
        ENNReal.ofReal l⁻¹ * (A h).toExtMetric (y, x) := by
      rw [show l⁻¹ = Real.exp (p.ξ.1 * -κ) by
        simp only [l]; rw [← Real.exp_neg]; ring_nf]
      exact hsc
    rw [hsc'] at hy
    rw [(A h).toExtMetric.comm]
    have hprod : ENNReal.ofReal l * (ENNReal.ofReal l⁻¹ * (A h).toExtMetric (y, x)) =
        (A h).toExtMetric (y, x) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hl0.le, mul_inv_cancel₀ hl0.ne', ENNReal.ofReal_one,
        one_mul]
    calc (A h).toExtMetric (y, x) = ENNReal.ofReal l * (ENNReal.ofReal l⁻¹ *
          (A h).toExtMetric (y, x)) := hprod.symm
      _ ≤ ENNReal.ofReal l * 1 := mul_le_mul' le_rfl hy
      _ = ENNReal.ofReal l := mul_one _
  refine e24_localVersion_of_fiber p (V := J) le_rfl z hR hS _
    (e24_crossingEvent_measurable p hApre.borel c z R m).nullMeasurableSet Good hGood ?_
  intro h h' hg hg' hrec
  rw [e24_crossingEvent_iff_recentered p A c z R m h hg.1,
    e24_crossingEvent_iff_recentered p A c z R m h' hg'.1]
  change ¬ MiddleShellLowerCrossing (i11Metric A (gf h)) z R (m * c R) ↔
    ¬ MiddleShellLowerCrossing (i11Metric A (gf h')) z R (m * c R)
  apply not_congr
  have k1 := e24_crossing_iff_internal (i11Metric A (gf h)) hg.2.2.1 (hval h hg) z hR
    hM (m * c R)
  have k2 := e24_crossing_iff_internal (i11Metric A (gf h')) hg'.2.2.1 (hval h' hg') z hR
    hM (m * c R)
  rw [k1, k2]
  have hrec' : HigherDimLQGMetric.restrictTo J (gf h) = HigherDimLQGMetric.restrictTo J (gf h') :=
    hrec
  refine forall_congr' fun x => forall_congr' fun y => imp_congr_right fun hx =>
    imp_congr_right fun hy => ?_
  have hxJ : x ∈ (J : Set (Space p.d)) := hM ⟨by rw [hx], by rw [hx]; linarith⟩
  have hyJ : y ∈ (J : Set (Space p.d)) := hM ⟨by rw [hy]; linarith, by rw [hy]⟩
  have e1 := hg.2.1 (⟨x, hxJ⟩, ⟨y, hyJ⟩)
  have e2 := hg'.2.1 (⟨x, hxJ⟩, ⟨y, hyJ⟩)
  rw [hrec'] at e1
  have : internal (A (gf h)) J x y = internal (A (gf h')) J x y := e1.trans e2.symm
  change ENNReal.ofReal (m * c R) ≤ internal (A (gf h)) J x y ↔
    ENNReal.ofReal (m * c R) ≤ internal (A (gf h')) J x y
  rw [this]

open Assembly Interfaces in
/-- **Conjunct 1 for every `d`**: as `t21r5w2_dense`, with the certificate failures local on the
label domain `t21r5w2V z 64^j` and `t21r5w2_grid_dense2` in place of `t21r5w2_grid_dense`. -/
theorem t21r5w2_dense2 (p : Parameters) {Ecan : Rule p} (hE : Strong p Ecan)
    (hballs : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (Ecan h).toExtMetric) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∃ a : ℝ, 0 < a ∧
      ∀ W₀ : Distribution p.d → Space p.d → ℤ → Prop,
      (∀ (z : Space p.d) (j : ℤ), ∃ E : Set (Distribution p.d),
        MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
          (t21r5w2V p.d z ((64 : ℝ) ^ j) : Set (Space p.d))] E ∧
          {g | ¬ W₀ g z j} =ᵐ[i11Law p] E) →
      (∀ (j : ℤ), ∀ z ∈ t21r5wGrid p.d j, i11Law p {g | ¬ W₀ g z j} ≤ ENNReal.ofReal q₀) →
      T21R5DenseWorkingAt (normLGFLaw p.d) (t21r5w2Work p Ecan a W₀) univ 1 := by
  have hd : 1 ≤ p.d := by have := p.dimension; omega
  obtain ⟨q₀', hq₀', -, Cc, hCc, hgrid⟩ := t21r5w2_grid_dense2 hd
  obtain ⟨a, ha, hmarg⟩ := t21r5w2_crossing_marg p hE (q := q₀' / 2) (by positivity)
  refine ⟨q₀' / 2, by positivity, a, ha, fun W₀ hW₀loc hW₀marg => ?_⟩
  have : IsProbabilityMeasure (i11Law p) := (normLGFLaw_spec_holds p.d (i11_two_le_dim p)).1
  have hid := (i11_isNormalizedLGF_id p).1
  let bad : Space p.d → ℤ → Set (Distribution p.d) := fun z j =>
    {g | ¬ W₀ g z j} ∪ e24CrossingEvent p Ecan (e24PowerProfile p) z ((64 : ℝ) ^ j) a
  have hloc : ∀ z j, ∃ E : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
        (t21r5w2V p.d z ((64 : ℝ) ^ j) : Set (Space p.d))] E ∧
        bad z j =ᵐ[i11Law p] E := by
    intro z j
    obtain ⟨E₁, hE₁, h₁⟩ := hW₀loc z j
    have hR : (0 : ℝ) < (64 : ℝ) ^ j := zpow_pos (by norm_num) j
    obtain ⟨E₂, hE₂, h₂⟩ := t21r5w2_crossingEventLocalOn p hE.2.1 hballs (e24PowerProfile p) a
      z hR (t21r5w2V p.d z ((64 : ℝ) ^ j)) (t21r5w2V_sphere z hR) (t21r5w2V_middle z hR)
    exact ⟨E₁ ∪ E₂, hE₁.union hE₂, h₁.union h₂⟩
  have hmarg' : ∀ j, ∀ z ∈ t21r5wGrid p.d j, i11Law p (bad z j) ≤ ENNReal.ofReal q₀' := by
    intro j z hz
    calc i11Law p (bad z j) ≤ i11Law p {g | ¬ W₀ g z j} +
          i11Law p (e24CrossingEvent p Ecan (e24PowerProfile p) z ((64 : ℝ) ^ j) a) :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (q₀' / 2) + ENNReal.ofReal (q₀' / 2) :=
          add_le_add (hW₀marg j z hz) (hmarg z _ (zpow_pos (by norm_num) j))
      _ = ENNReal.ofReal q₀' := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  refine ⟨Cc, 1, one_pos, fun ε hε hε64 J hJW _ hJcard => ?_⟩
  have key := hgrid (i11Law p) id hid bad hloc ε hε hε64 J hJW hJcard
    (fun j _ z hz => hmarg' j z hz)
  have hiff : ∀ (g : Distribution p.d) (z : Space p.d) (j : ℤ),
      (z ∈ t21r5wGrid p.d j ∧ g ∉ bad z j) ↔ t21r5w2Work p Ecan a W₀ g z j := by
    intro g z j
    simp only [bad, t21r5w2Work, mem_union, mem_setOf_eq, not_or, not_not]
  simp only [hiff] at key
  rw [neg_one_mul]
  exact key

/-! ### Assembly for every `d` -/

open Interfaces in
/-- **T3 (conditional on the face Lemma 12.9 `T21R5W2FaceShellInput`; every `d`): the
working-field and environment conjuncts of `T21R5InputR2` / `T21R5InputR3`, for one shared
`Work`.** For a canonical strong rule `Ecan` and `C > 0` there are `q₀ > 0` and `κ, λ = 4096, a`
(before `ρm`, as in the bundle) such that for every `ρm > 0`, every certificate family `W₀` of the
step part (failure local on the label domain `t21r5w2V z 64^j`, marginal `≤ q₀` at grid sites)
and every level family `Jf` with `Jf ε ⊆ Win(ε,1)` and `|Jf ε| > |Win|/4`, the shared labels
`t21r5w2Work p Ecan a W₀` satisfy, with `G = univ`: the dense working field at radius one, the
`Jf` density, the grid support and the upper-range environment. -/
theorem t21r5w2_workEnv (p : Parameters) {Ecan : Rule p}
    (hcanE : Canonical p Ecan) (hE : Strong p Ecan) (hface : T21R5W2FaceShellInput p)
    {C : ℝ} (hC : 0 < C) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∃ κ lam a : ℝ, 0 < κ ∧ 1 < lam ∧ 0 < a ∧
      ∀ ρm : ℝ, 0 < ρm → ∀ W₀ : Distribution p.d → Space p.d → ℤ → Prop,
      (∀ (z : Space p.d) (j : ℤ), ∃ E : Set (Distribution p.d),
        MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
          (t21r5w2V p.d z ((64 : ℝ) ^ j) : Set (Space p.d))] E ∧
          {g | ¬ W₀ g z j} =ᵐ[i11Law p] E) →
      (∀ (j : ℤ), ∀ z ∈ t21r5wGrid p.d j, i11Law p {g | ¬ W₀ g z j} ≤ ENNReal.ofReal q₀) →
      ∀ Jf : ℝ → Set ℤ, (∀ ε : ℝ, 0 < ε → ε < 1 / 64 →
        Jf ε ⊆ HigherDimLQGMetric.scaleWin ε 1 ∧
          (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε 1).ncard < (Jf ε).ncard) →
      T21R5DenseWorkingAt (normLGFLaw p.d) (t21r5w2Work p Ecan a W₀) univ 1 ∧
        (∀ ε : ℝ, 0 < ε → ε < 1 / 64 → Jf ε ⊆ HigherDimLQGMetric.scaleWin ε 1 ∧
          Jf ε ⊆ univ ∧ (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε 1).ncard < (Jf ε).ncard) ∧
        (∀ g z j, t21r5w2Work p Ecan a W₀ g z j →
          z ∈ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image
            (gridPoint ((64 : ℝ) ^ j / 4))) ∧
        (∀ ηU : ℝ, 0 < ηU → ∃ εU : ℝ, 0 < εU ∧ ∀ ε ∈ Ioo 0 εU, normLGFLaw p.d
          {g | ¬ S21UpperEnv p (Ecan g).toExtMetric g (t21r5w2Work p Ecan a W₀ g) C κ lam a ρm
            (Jf ε)} ≤ ENNReal.ofReal ηU) := by
  have hQ : 0 < Q p := hE.1
  have hs := S11.t08vu_stdCappedInput hQ (s09_uniformEstimates_holds p hQ)
  have hballs : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (Ecan h).toExtMetric :=
    I13CanonicalBoundedBallsInput_holdsA (S01.s09_xferS11InputsA_holds p hQ hs) Ecan hcanE
  obtain ⟨q₀, hq₀, a, ha, hdense⟩ := t21r5w2_dense2 p hE hballs
  obtain ⟨κ, hκ, henv⟩ := t21r5w2_env p hcanE hE hballs (t21r5w2_shellAll p hQ hface) hC
  refine ⟨q₀, hq₀, κ, 4096, a, hκ, by norm_num, ha, fun ρm hρm W₀ hW₀loc hW₀marg Jf hJf => ?_⟩
  refine ⟨hdense W₀ hW₀loc hW₀marg, fun ε hε hε64 => ⟨(hJf ε hε hε64).1, subset_univ _,
    (hJf ε hε hε64).2⟩, t21r5w2Work_grid p Ecan a W₀, ?_⟩
  exact henv a W₀ ρm hρm Jf (fun ε hε hε64 => (hJf ε hε hε64).1)

/-- **The four conjuncts in the bundle's own shape, every `d`** (`W₀ ≡ True`, `G = univ`,
`Jf ε = Win(ε, 1)`, `εS = 1/64`), on the face Lemma 12.9. -/
theorem t21r5w2_workEnv_bundle (p : Parameters) {Ecan : Rule p}
    (hcanE : Canonical p Ecan) (hE : Strong p Ecan) (hface : T21R5W2FaceShellInput p)
    {C : ℝ} (hC : 0 < C) :
    ∃ κ lam a : ℝ, 0 < κ ∧ 1 < lam ∧ 0 < a ∧ ∀ ρm : ℝ, 0 < ρm →
      ∃ (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Jf : ℝ → Set ℤ) (εS : ℝ),
        0 < εS ∧ T21R5DenseWorkingAt (normLGFLaw p.d) Work G 1 ∧
        (∀ ε : ℝ, 0 < ε → ε < 1 / 64 → Jf ε ⊆ HigherDimLQGMetric.scaleWin ε 1 ∧ Jf ε ⊆ G ∧
          (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε 1).ncard < (Jf ε).ncard) ∧
        (∀ g z j, Work g z j → z ∈ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image
          (gridPoint ((64 : ℝ) ^ j / 4))) ∧
        (∀ ηU : ℝ, 0 < ηU → ∃ εU : ℝ, 0 < εU ∧ ∀ ε ∈ Ioo 0 εU, normLGFLaw p.d
          {g | ¬ S21UpperEnv p (Ecan g).toExtMetric g (Work g) C κ lam a ρm (Jf ε)} ≤
            ENNReal.ofReal ηU) := by
  obtain ⟨q₀, hq₀, κ, lam, a, hκ, hlam, ha, hmain⟩ := t21r5w2_workEnv p hcanE hE hface hC
  refine ⟨κ, lam, a, hκ, hlam, ha, fun ρm hρm => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hmain ρm hρm (fun _ _ _ => True)
    (fun z j => ⟨∅, @MeasurableSet.empty _ (restrictionSigma _ _), by simp⟩)
    (fun j z _ => by simp) (fun ε => HigherDimLQGMetric.scaleWin ε 1)
    (fun ε hε hε64 => ⟨subset_rfl, t21r5w2_win_quarter hε hε64⟩)
  exact ⟨t21r5w2Work p Ecan a (fun _ _ _ => True), univ, fun ε => HigherDimLQGMetric.scaleWin ε 1,
    1 / 64, by norm_num, h1, h2, h3, h4⟩

end PositiveQMetric
