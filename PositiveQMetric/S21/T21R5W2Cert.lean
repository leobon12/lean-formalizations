import PositiveQMetric.S21.T21R5W2G

/-!
# T3c-CertDensity: the density of certified labels, generic in the certificate

QAUDIT-9 §G2.3 assigns to T3 the density of certified labels
`Work g z j := z ∈ grid ∧ Cert g z j ∧ <T3's own conjuncts>`. T3's guarded working field
(`t21r5w2g_workEnvG`, `S21/T21R5W2G.lean`) has a certificate slot `W₀`; this file fills it with an
arbitrary certificate `Cert` implied (at grid sites) by a finite conjunction of clauses, each local
on the label's domain (modulo constants) with marginal failure `≤ p_i` at grid sites, `Σ p_i ≤ q₀`.

* `t21r5DenseWorkingAt_mono` — the dense working field is monotone in `Work`;
* `t21r5w2VB d B s R` — the wide label domain (cubical shell `(R/2, B·R)` ∪ T3's thin shell about
  `∂B(s, R)`); `B = 3` is T3's `t21r5w2V` (`t21r5w2VB_three`, by `rfl`). T3's domain stays below
  cubical radius `3R` (`t21r5w2V_subset_cube`), while the certificate's thin shells sit at
  `3 < Rsh k < 15/4` and its working region reaches `4·64^j`: those clauses need `B > 4`
  (`t21r5w2VB_cubAnn`: closed annuli `[ρ₁, ρ₂]·R` with `1/2 < ρ₁`, `ρ₂ < B` lie inside);
* `t21r5w2b_grid_dense2`, `t21r5w2b_dense2` — T3's engine (`t21r5w2_grid_dense2`,
  `t21r5w2_dense2`) on the wide domain, any `B ≥ 3` (copies; only the domain and the colour
  annulus' outer constant `(B+1)√d+1` change; `q₀` depends on `d, B`);
* `T21R5W2LocalClause p B W q` — one clause: `0 ≤ q`, locality on `t21r5w2VB z 64^j` at grid sites,
  marginal `≤ q` at grid sites; closed under `∧` (`.and`, marginals add), finite conjunctions
  (`.finset_conj`), `True`, larger `q` (`.mono`), larger `B` (`.widen`), pointwise `↔` (`.congr`);
* **`t21r5w2g_certDensity`** (named target) — on T3's domain `t21r5w2V` (T3's own engine): for
  clauses `cl i`, `i ∈ s`, local with marginals `0 ≤ pr i`, `Σ pr i ≤ q₀`, and any `Cert` implied
  at grid sites by `∀ i ∈ s, cl i`, the conjuncts of T3's guarded working field (density, `Jf`,
  grid support, guarded environment) hold for `t21r5w2Work p Ecan a Cert`, with `Work → Cert`;
* `t21r5w2g_certDensityB` — the same on the wide domain, any `B ≥ 3` (needed by the label
  certificate's clauses (b), (c), which live up to cubical radius `4·64^j`);
* `…_of_clause` forms (one packaged clause; instantiation `(ha.and (ha'.and (hb.and hc)))`) and
  `t21r5w2g_certDensityB_bundle` (the R4 tail's working block with `hcert`).

`q₀, κ, λ = 4096, a` are chosen before the certificate and before `ρm`, so the certificate's
constants (quantiles giving `p_i`) may be chosen after `q₀`, as the R4 bundle's first existential
block allows.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter
open HigherDimLQGMetric
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces

/-! ### The dense working field is monotone in `Work` -/

/-- **Monotonicity of the dense working field**: more working labels, smaller failure event. -/
theorem t21r5DenseWorkingAt_mono {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W W' : Ω → Space d → ℤ → Prop} {G : Set ℤ} {R : ℝ}
    (h : T21R5DenseWorkingAt P W G R) (hWW' : ∀ ω z j, W ω z j → W' ω z j) :
    T21R5DenseWorkingAt P W' G R := by
  obtain ⟨Cw, aw, haw, hW⟩ := h
  refine ⟨Cw, aw, haw, fun ε hε hε64 J hJW hJG hJcard =>
    (measure_mono ?_).trans (hW ε hε hε64 J hJW hJG hJcard)⟩
  intro ω hω
  simp only [mem_ofPred_eq] at hω ⊢
  intro hall
  apply hω
  intro x hx
  by_cases hJ : J.Finite
  · refine (hall x hx).trans (Nat.mul_le_mul_left 2 ?_)
    refine Set.ncard_le_ncard ?_ (hJ.subset fun j hj => hj.1)
    intro j hj
    obtain ⟨hjJ, z, hz, hWz⟩ := hj
    exact ⟨hjJ, z, hz, hWW' ω z j hWz⟩
  · rw [Set.Infinite.ncard hJ]
    exact Nat.zero_le _

/-! ### The wide label domain (outer cubical radius `B·R`, `B ≥ 3`) -/

/-- **The wide label domain** about `s` at radius `R` with outer factor `B`: the open cubical shell
`R/2 < ‖y-s‖_∞ < B·R` together with the thin Euclidean shell `|‖y-s‖ - R| < R/2048`. For `B = 3`
it is T3's `t21r5w2V` (`t21r5w2VB_three`). The label certificate's thin shells (cubical radii in
`(3, 15/4)·64^j`) and working region (`‖·-z‖_∞ < 4·64^j`) need `B > 4`. -/
def t21r5w2VB (d : ℕ) (B : ℝ) (s : Space d) (R : ℝ) : TopologicalSpace.Opens (Space d) :=
  ⟨{y | R / 2 < cubicalRadius (y - s) ∧ cubicalRadius (y - s) < B * R} ∪
    {y | |‖y - s‖ - R| < R / 2048}, by
    have hc : Continuous fun y : Space d => cubicalRadius (y - s) :=
      Interfaces.i11_cubicalRadius_continuous.comp (continuous_id.sub continuous_const)
    have hn : Continuous fun y : Space d => |‖y - s‖ - R| :=
      continuous_abs.comp ((continuous_norm.comp (continuous_id.sub continuous_const)).sub
        continuous_const)
    exact ((isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)).union
      (isOpen_lt hn continuous_const)⟩

/-- At `B = 3` the wide domain is T3's domain. -/
theorem t21r5w2VB_three (d : ℕ) (s : Space d) (R : ℝ) : t21r5w2VB d 3 s R = t21r5w2V d s R := rfl

/-- The wide domain grows with `B`. -/
theorem t21r5w2VB_mono {d : ℕ} {B B' : ℝ} (hBB' : B ≤ B') {s : Space d} {R : ℝ} (hR : 0 ≤ R) :
    (t21r5w2VB d B s R : Set (Space d)) ⊆ t21r5w2VB d B' s R := by
  rintro y (⟨h1, h2⟩ | h3)
  · exact Or.inl ⟨h1, lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_right hBB' hR)⟩
  · exact Or.inr h3

/-- T3's domain lies in the wide domain for `B ≥ 3`. -/
theorem t21r5w2V_subset_VB {d : ℕ} {B : ℝ} (hB : 3 ≤ B) {s : Space d} {R : ℝ} (hR : 0 ≤ R) :
    (t21r5w2V d s R : Set (Space d)) ⊆ t21r5w2VB d B s R := by
  rw [← t21r5w2VB_three]; exact t21r5w2VB_mono hB hR

/-- **T3's domain stays below cubical radius `3R`.** So no event that reads the metric on the label
certificate's thin shells (cubical radii `64^j·Rsh k` with `3 < Rsh k`, `T21R5R4G.lean:221`) or on
its working region `‖·−z‖_∞ < 4·64^j` beyond `3·64^j` can be measurable for the field on
`t21r5w2V z 64^j` in general; those clauses need the wide domain `t21r5w2VB` with `B > 4`. -/
theorem t21r5w2V_subset_cube {d : ℕ} (s : Space d) {R : ℝ} (hR : 0 < R) :
    (t21r5w2V d s R : Set (Space d)) ⊆ {y | cubicalRadius (y - s) < 3 * R} := by
  rintro y (⟨-, h2⟩ | h3)
  · exact h2
  · change |‖y - s‖ - R| < R / 2048 at h3
    rw [abs_lt] at h3
    have := cubicalRadius_le_norm (y - s)
    change cubicalRadius (y - s) < 3 * R
    linarith [h3.2]

/-- The unit sphere `∂B(s, R)` (where the label's unit `s21Unit p R s` reads the field) lies in the
wide domain. -/
theorem t21r5w2VB_sphere {d : ℕ} (B : ℝ) (s : Space d) {R : ℝ} (hR : 0 < R) :
    Metric.sphere s R ⊆ (t21r5w2VB d B s R : Set (Space d)) := by
  intro y hy
  rw [Metric.mem_sphere, dist_eq_norm] at hy
  right
  change |‖y - s‖ - R| < R / 2048
  rw [hy, sub_self, abs_zero]
  positivity

/-- A closed cubical annulus `{ρ₁R ≤ ‖·−s‖_∞ ≤ ρ₂R}` with `1/2 < ρ₁`, `ρ₂ < B` lies in the wide
domain (the profile's annuli `[ρ₁', ρ₂']`, `[ρ₂, ρX]`, the thin shells `[Rsh k, Rsh (k+1)]` and the
path buffer's closure `[1, 15/4]`, for `B > 4`; the closed working region `[0, 4]` does not, its hole
must be avoided by an annular sufficient event). -/
theorem t21r5w2VB_cubAnn {d : ℕ} (B : ℝ) (s : Space d) {R ρ₁ ρ₂ : ℝ} (hR : 0 < R)
    (hρ₁ : 1 / 2 < ρ₁) (hρ₂ : ρ₂ < B) :
    {y | ρ₁ * R ≤ cubicalRadius (y - s) ∧ cubicalRadius (y - s) ≤ ρ₂ * R} ⊆
      (t21r5w2VB d B s R : Set (Space d)) := by
  rintro y ⟨h1, h2⟩
  left
  constructor
  · nlinarith
  · nlinarith

/-- `t21r5w2VB s R` avoids `B(g, R/1024)` and lies in `B(g, ((B+1)√d+1)R)` when `g` is within
cubical distance `13R/32` of `s` and off the shell `‖s - g‖ ∈ [511/512, 513/512]·R` (copy of
`t21r5w2V_subset_ann` with outer factor `B`). -/
theorem t21r5w2VB_subset_ann {d : ℕ} (hd : 1 ≤ d) {B : ℝ} (hB : 3 ≤ B) {s g : Space d} {R : ℝ}
    (hR : 0 < R) (hc : cubicalRadius (g - s) ≤ 13 * R / 32)
    (hn : ‖s - g‖ < 511 / 512 * R ∨ 513 / 512 * R < ‖s - g‖) :
    (t21r5w2VB d B s R : Set (Space d)) ⊆
      ann g (1 / 1024 * R) (((B + 1) * Real.sqrt d + 1) * R) := by
  have hs1 : 1 ≤ Real.sqrt (d : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
  have hgs : ‖s - g‖ ≤ Real.sqrt d * (13 * R / 32) := by
    rw [norm_sub_rev]
    exact (norm_le_sqrt_mul_cubicalRadius (g - s)).trans
      (mul_le_mul_of_nonneg_left hc (by positivity))
  have hBR : 0 ≤ (B - 3) * R * Real.sqrt d := by
    have : 0 ≤ B - 3 := by linarith
    positivity
  intro y hy
  change 1 / 1024 * R < ‖y - g‖ ∧ ‖y - g‖ < ((B + 1) * Real.sqrt d + 1) * R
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
    have hys' : Real.sqrt d * cubicalRadius (y - s) ≤ Real.sqrt d * (B * R) :=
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

/-- Locality of the good-site failure on an annulus about the net point (copy of
`t21r5w2_siteBad2_local` for the wide domain). -/
theorem t21r5w2b_siteBad2_local {d : ℕ} (hd : 1 ≤ d) {B : ℝ} (hB : 3 ≤ B) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → DistRd d) (bad : Space d → ℤ → Set Ω)
    (hloc : ∀ z j, ∃ E : Set Ω,
      MeasurableSet[restrictionSigma h (t21r5w2VB d B z ((64 : ℝ) ^ j) : Set (Space d))] E ∧
        bad z j =ᵐ[P] E) (g : Space d) (j : ℤ) :
    ∃ E : Set Ω, MeasurableSet[restrictionSigma h
        (ann g (1 / 1024 * (64 : ℝ) ^ j) (((B + 1) * Real.sqrt d + 1) * (64 : ℝ) ^ j))] E ∧
      t21r5w2SiteBad2 bad g j =ᵐ[P] E := by
  classical
  unfold t21r5w2SiteBad2
  split_ifs with hs
  · obtain ⟨E, hE, hEq⟩ := hloc hs.choose j
    refine ⟨E, restrictionSigma_mono h (t21r5w2VB_subset_ann hd hB (by positivity)
      hs.choose_spec.2.1 hs.choose_spec.2.2) E hE, hEq⟩
  · exact ⟨∅, @MeasurableSet.empty _ (restrictionSigma h _), ae_eq_refl _⟩

open Classical in
/-- (copy of `t21r5w2_grid_dense2` with the wide domain `t21r5w2VB d B`) -/
theorem t21r5w2b_grid_dense2 {d : ℕ} (hd : 1 ≤ d) {B : ℝ} (hB : 3 ≤ B) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ ≤ 1 ∧ ∃ Cc : ℝ, 0 < Cc ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∀ bad : Space d → ℤ → Set Ω,
      (∀ z j, ∃ E : Set Ω,
        MeasurableSet[restrictionSigma h (t21r5w2VB d B z ((64 : ℝ) ^ j) : Set (Space d))] E ∧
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
  have hab' : (1 / 1024 : ℝ) < (B + 1) * Real.sqrt d + 1 := by
    have := mul_nonneg (show (0 : ℝ) ≤ B + 1 by linarith) hs0
    linarith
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
    exact hcol P h hh g jtop (bad' g) (t21r5w2b_siteBad2_local hd hB P h bad hloc g) _ hq1 T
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
/-- (copy of `t21r5w2_dense2` with the wide domain `t21r5w2VB p.d B`) -/
theorem t21r5w2b_dense2 (p : Parameters) {Ecan : Rule p} (hE : Strong p Ecan) {B : ℝ} (hB : 3 ≤ B)
    (hballs : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (Ecan h).toExtMetric) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∃ a : ℝ, 0 < a ∧
      ∀ W₀ : Distribution p.d → Space p.d → ℤ → Prop,
      (∀ (z : Space p.d) (j : ℤ), ∃ E : Set (Distribution p.d),
        MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
          (t21r5w2VB p.d B z ((64 : ℝ) ^ j) : Set (Space p.d))] E ∧
          {g | ¬ W₀ g z j} =ᵐ[i11Law p] E) →
      (∀ (j : ℤ), ∀ z ∈ t21r5wGrid p.d j, i11Law p {g | ¬ W₀ g z j} ≤ ENNReal.ofReal q₀) →
      T21R5DenseWorkingAt (normLGFLaw p.d) (t21r5w2Work p Ecan a W₀) univ 1 := by
  have hd : 1 ≤ p.d := by have := p.dimension; omega
  obtain ⟨q₀', hq₀', -, Cc, hCc, hgrid⟩ := t21r5w2b_grid_dense2 hd hB
  obtain ⟨a, ha, hmarg⟩ := t21r5w2_crossing_marg p hE (q := q₀' / 2) (by positivity)
  refine ⟨q₀' / 2, by positivity, a, ha, fun W₀ hW₀loc hW₀marg => ?_⟩
  have : IsProbabilityMeasure (i11Law p) := (normLGFLaw_spec_holds p.d (i11_two_le_dim p)).1
  have hid := (i11_isNormalizedLGF_id p).1
  let bad : Space p.d → ℤ → Set (Distribution p.d) := fun z j =>
    {g | ¬ W₀ g z j} ∪ e24CrossingEvent p Ecan (e24PowerProfile p) z ((64 : ℝ) ^ j) a
  have hloc : ∀ z j, ∃ E : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
        (t21r5w2VB p.d B z ((64 : ℝ) ^ j) : Set (Space p.d))] E ∧
        bad z j =ᵐ[i11Law p] E := by
    intro z j
    obtain ⟨E₁, hE₁, h₁⟩ := hW₀loc z j
    have hR : (0 : ℝ) < (64 : ℝ) ^ j := zpow_pos (by norm_num) j
    obtain ⟨E₂, hE₂, h₂⟩ := t21r5w2_crossingEventLocalOn p hE.2.1 hballs (e24PowerProfile p) a
      z hR (t21r5w2VB p.d B z ((64 : ℝ) ^ j))
      ((t21r5w2V_sphere z hR).trans (t21r5w2V_subset_VB hB hR.le))
      ((t21r5w2V_middle z hR).trans (t21r5w2V_subset_VB hB hR.le))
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
    simp only [bad, t21r5w2Work, mem_union, mem_ofPred_eq, not_or, not_not]
  simp only [hiff] at key
  rw [neg_one_mul]
  exact key

/-! ### One local clause -/

/-- **A label clause local on the wide label domain with marginal at most `q`** (the slot `W₀` of
T3's engine, read at grid sites): `0 ≤ q`; at every grid site `z` of level `j` the failure
`{g | ¬ W g z j}` is a.e. equal to a set measurable for the field on `t21r5w2VB z 64^j` (cubical
shell `(64^j/2, B·64^j)` ∪ thin shell about `∂B(z, 64^j)`) modulo constants; and it has probability
at most `q`. `B = 3` is T3's domain `t21r5w2V`. -/
def T21R5W2LocalClause (p : Parameters) (B : ℝ) (W : Distribution p.d → Space p.d → ℤ → Prop)
    (q : ℝ) : Prop :=
  0 ≤ q ∧
  (∀ (j : ℤ), ∀ z ∈ t21r5wGrid p.d j, ∃ E : Set (Distribution p.d),
    MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
      (t21r5w2VB p.d B z ((64 : ℝ) ^ j) : Set (Space p.d))] E ∧
      {g | ¬ W g z j} =ᵐ[normLGFLaw p.d] E) ∧
  (∀ (j : ℤ), ∀ z ∈ t21r5wGrid p.d j, normLGFLaw p.d {g | ¬ W g z j} ≤ ENNReal.ofReal q)

namespace T21R5W2LocalClause

variable {p : Parameters} {B : ℝ}

/-- The trivial clause. -/
theorem true : T21R5W2LocalClause p B (fun _ _ _ => True) 0 :=
  ⟨le_rfl, fun _ _ _ => ⟨∅, @MeasurableSet.empty _ (restrictionSigma _ _), by simp⟩,
    fun _ _ _ => by simp⟩

/-- A larger marginal bound. -/
theorem mono {W : Distribution p.d → Space p.d → ℤ → Prop} {q q' : ℝ}
    (h : T21R5W2LocalClause p B W q) (hqq' : q ≤ q') : T21R5W2LocalClause p B W q' :=
  ⟨h.1.trans hqq', h.2.1, fun j z hz => (h.2.2 j z hz).trans (ENNReal.ofReal_le_ofReal hqq')⟩

/-- A larger domain. -/
theorem widen {W : Distribution p.d → Space p.d → ℤ → Prop} {q B' : ℝ}
    (h : T21R5W2LocalClause p B W q) (hBB' : B ≤ B') : T21R5W2LocalClause p B' W q := by
  refine ⟨h.1, fun j z hz => ?_, h.2.2⟩
  obtain ⟨E, hE, hEq⟩ := h.2.1 j z hz
  exact ⟨E, restrictionSigma_mono id (t21r5w2VB_mono hBB' (zpow_pos (by norm_num) j).le) E hE, hEq⟩

/-- Pointwise equivalent clauses. -/
theorem congr {W W' : Distribution p.d → Space p.d → ℤ → Prop} {q : ℝ}
    (h : T21R5W2LocalClause p B W q) (hWW' : ∀ g z j, W g z j ↔ W' g z j) :
    T21R5W2LocalClause p B W' q := by
  have e : ∀ z j, {g | ¬ W' g z j} = {g | ¬ W g z j} := fun z j => by
    ext g; simp only [mem_ofPred_eq, hWW']
  refine ⟨h.1, fun j z hz => ?_, fun j z hz => ?_⟩
  · rw [e]; exact h.2.1 j z hz
  · rw [e]; exact h.2.2 j z hz

/-- **Conjunction of two clauses**: the domains agree, the failures unite, the marginals add. -/
theorem and {W₁ W₂ : Distribution p.d → Space p.d → ℤ → Prop} {q₁ q₂ : ℝ}
    (h₁ : T21R5W2LocalClause p B W₁ q₁) (h₂ : T21R5W2LocalClause p B W₂ q₂) :
    T21R5W2LocalClause p B (fun g z j => W₁ g z j ∧ W₂ g z j) (q₁ + q₂) := by
  have e : ∀ z j, {g | ¬ (W₁ g z j ∧ W₂ g z j)} = {g | ¬ W₁ g z j} ∪ {g | ¬ W₂ g z j} :=
    fun z j => by ext g; simp only [mem_ofPred_eq, mem_union, not_and_or]
  refine ⟨add_nonneg h₁.1 h₂.1, fun j z hz => ?_, fun j z hz => ?_⟩
  · obtain ⟨E₁, hE₁, h₁'⟩ := h₁.2.1 j z hz
    obtain ⟨E₂, hE₂, h₂'⟩ := h₂.2.1 j z hz
    rw [e]
    exact ⟨E₁ ∪ E₂, hE₁.union hE₂, h₁'.union h₂'⟩
  · rw [e, ENNReal.ofReal_add h₁.1 h₂.1]
    exact (measure_union_le _ _).trans (add_le_add (h₁.2.2 j z hz) (h₂.2.2 j z hz))

/-- **A finite conjunction of clauses**: the marginals add. -/
theorem finset_conj {ι : Type*} (s : Finset ι)
    (cl : ι → Distribution p.d → Space p.d → ℤ → Prop) (pr : ι → ℝ)
    (h : ∀ i ∈ s, T21R5W2LocalClause p B (cl i) (pr i)) :
    T21R5W2LocalClause p B (fun g z j => ∀ i ∈ s, cl i g z j) (∑ i ∈ s, pr i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (true (p := p) (B := B)).congr (fun g z j => by simp)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine ((h a (Finset.mem_insert_self a s)).and
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).congr ?_
    intro g z j
    simp only [Finset.mem_insert, forall_eq_or_imp]

/-- The clause read only at grid sites (`z ∉ grid ∨ W`) satisfies T3's slot hypotheses (on the wide
domain) at every site: off the grid its failure is empty. -/
theorem slot {W : Distribution p.d → Space p.d → ℤ → Prop} {q : ℝ}
    (h : T21R5W2LocalClause p B W q) :
    (∀ (z : Space p.d) (j : ℤ), ∃ E : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
        (t21r5w2VB p.d B z ((64 : ℝ) ^ j) : Set (Space p.d))] E ∧
        {g | ¬ (z ∉ t21r5wGrid p.d j ∨ W g z j)} =ᵐ[i11Law p] E) ∧
    (∀ (j : ℤ), ∀ z ∈ t21r5wGrid p.d j,
      i11Law p {g | ¬ (z ∉ t21r5wGrid p.d j ∨ W g z j)} ≤ ENNReal.ofReal q) := by
  have e : ∀ z j, z ∈ t21r5wGrid p.d j →
      {g | ¬ (z ∉ t21r5wGrid p.d j ∨ W g z j)} = {g | ¬ W g z j} := fun z j hz => by
    ext g; simp only [mem_ofPred_eq, not_or, not_not, hz, true_and]
  refine ⟨fun z j => ?_, fun j z hz => ?_⟩
  · by_cases hz : z ∈ t21r5wGrid p.d j
    · rw [e z j hz]; exact h.2.1 j z hz
    · refine ⟨∅, @MeasurableSet.empty _ (restrictionSigma _ _), ?_⟩
      have : {g | ¬ (z ∉ t21r5wGrid p.d j ∨ W g z j)} = (∅ : Set (Distribution p.d)) := by
        ext g; simp only [mem_ofPred_eq, not_or, not_not, hz, false_and, mem_empty_iff_false]
      rw [this]
  · rw [e z j hz]; exact h.2.2 j z hz

end T21R5W2LocalClause

/-- The working labels of the slot `z ∉ grid ∨ W` are certified labels for any `Cert` implied by
`W` at grid sites. -/
theorem t21r5w2Work_slot_mono (p : Parameters) (Ecan : Rule p) (a : ℝ)
    {W Cert : Distribution p.d → Space p.d → ℤ → Prop}
    (himp : ∀ g z j, z ∈ t21r5wGrid p.d j → W g z j → Cert g z j) :
    ∀ g z j, t21r5w2Work p Ecan a (fun g z j => z ∉ t21r5wGrid p.d j ∨ W g z j) g z j →
      t21r5w2Work p Ecan a Cert g z j := by
  rintro g z j ⟨hz, hW₀, hcr⟩
  refine ⟨hz, ?_, hcr⟩
  rcases hW₀ with hz' | hWz
  · exact absurd hz hz'
  · exact himp g z j hz hWz

/-! ### The density of certified labels on T3's domain -/

open Interfaces in
/-- **The density of certified labels from one packaged clause, on T3's domain** (`B = 3`, T3's
own engine `t21r5w2_dense2` and environment `t21r5w2g_envG`). For a canonical strong rule `Ecan`
and `C > 0` there are `q₀ > 0` and `κ, λ, a` (before the certificate and before `ρm`) such that for
every clause `W` local on `t21r5w2V` with marginal `q ≤ q₀` at grid sites, every `Cert` implied by
`W` at grid sites, every `ρm > 0` and every admissible `Jf`, the labels `t21r5w2Work p Ecan a Cert`
satisfy: the dense working field at radius one, `Work → Cert`, the `Jf` density, the grid support
and the guarded upper environment. -/
theorem t21r5w2g_certDensity_of_clause (p : Parameters) {Ecan : Rule p}
    (hcanE : Canonical p Ecan) (hE : Strong p Ecan) {C : ℝ} (hC : 0 < C) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∃ κ lam a : ℝ, 0 < κ ∧ 1 < lam ∧ 0 < a ∧
      ∀ (W : Distribution p.d → Space p.d → ℤ → Prop) (q : ℝ),
      T21R5W2LocalClause p 3 W q → q ≤ q₀ →
      ∀ Cert : Distribution p.d → Space p.d → ℤ → Prop,
      (∀ g z j, z ∈ t21r5wGrid p.d j → W g z j → Cert g z j) →
      ∀ ρm : ℝ, 0 < ρm → ∀ Jf : ℝ → Set ℤ, (∀ ε : ℝ, 0 < ε → ε < 1 / 64 →
        Jf ε ⊆ HigherDimLQGMetric.scaleWin ε 1 ∧
          (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε 1).ncard < (Jf ε).ncard) →
      T21R5DenseWorkingAt (normLGFLaw p.d) (t21r5w2Work p Ecan a Cert) univ 1 ∧
        (∀ g z j, t21r5w2Work p Ecan a Cert g z j → Cert g z j) ∧
        (∀ ε : ℝ, 0 < ε → ε < 1 / 64 → Jf ε ⊆ HigherDimLQGMetric.scaleWin ε 1 ∧
          Jf ε ⊆ univ ∧ (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε 1).ncard < (Jf ε).ncard) ∧
        (∀ g z j, t21r5w2Work p Ecan a Cert g z j →
          z ∈ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image
            (gridPoint ((64 : ℝ) ^ j / 4))) ∧
        (∀ ηU : ℝ, 0 < ηU → ∃ εU : ℝ, 0 < εU ∧ ∀ ε ∈ Ioo 0 εU, normLGFLaw p.d
          {g | ¬ S21UpperEnvG p (Ecan g).toExtMetric g (t21r5w2Work p Ecan a Cert g) C κ lam a ρm
            (Jf ε)} ≤ ENNReal.ofReal ηU) := by
  have hQ : 0 < Q p := hE.1
  have hs := S11.t08vu_stdCappedInput hQ (s09_uniformEstimates_holds p hQ)
  have hballs : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (Ecan h).toExtMetric :=
    I13CanonicalBoundedBallsInput_holdsA (S01.s09_xferS11InputsA_holds p hQ hs) Ecan hcanE
  obtain ⟨q₀, hq₀, a, ha, hdense⟩ := t21r5w2_dense2 p hE hballs
  obtain ⟨κ, hκ, henv⟩ := t21r5w2g_envG p hcanE hE hballs (t21r5w2_localShell_interior p hQ) hC
  refine ⟨q₀, hq₀, κ, 4096, a, hκ, by norm_num, ha, ?_⟩
  intro W q hW hqq₀ Cert himp ρm hρm Jf hJf
  obtain ⟨hloc, hmarg⟩ := (hW.mono hqq₀).slot
  have hd0 := hdense (fun g z j => z ∉ t21r5wGrid p.d j ∨ W g z j) hloc hmarg
  refine ⟨t21r5DenseWorkingAt_mono hd0 (t21r5w2Work_slot_mono p Ecan a himp),
    fun g z j hw => hw.2.1, fun ε hε hε64 => ⟨(hJf ε hε hε64).1, subset_univ _,
    (hJf ε hε hε64).2⟩, t21r5w2Work_grid p Ecan a Cert, ?_⟩
  exact henv a Cert ρm hρm Jf (fun ε hε hε64 => (hJf ε hε hε64).1)

open Interfaces in
/-- **Named target (T3c-CertDensity): the density of certified labels, generic in the
certificate.** For a canonical strong rule `Ecan` and `C > 0` there are `q₀ > 0` and
`κ, λ = 4096, a` (before the certificate and `ρm`) such that: for every finite family of clauses
`cl i` (`i ∈ s`), each local on T3's label domain `t21r5w2V z 64^j` at grid sites (failure a.e.
equal to a set measurable for the field there modulo constants) with marginal failure
`≤ pr i` at grid sites, `0 ≤ pr i`, `Σ_{i ∈ s} pr i ≤ q₀`, and every certificate `Cert` implied at
grid sites by the conjunction `∀ i ∈ s, cl i` (e.g. `Cert` = the conjunction), T3's guarded working
field holds with the certificate slot `W₀ := Cert`, i.e. for
`Work g z j := t21r5w2Work p Ecan a Cert g z j = z ∈ grid ∧ Cert g z j ∧ <T3's crossing>`:
the R4 tail's density clause `T21R5DenseWorkingAt (normLGFLaw p.d) Work univ 1`, `hcert`'s shape
`Work → Cert`, the `Jf` density, the grid support and the guarded environment. -/
theorem t21r5w2g_certDensity (p : Parameters) {Ecan : Rule p}
    (hcanE : Canonical p Ecan) (hE : Strong p Ecan) {C : ℝ} (hC : 0 < C) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∃ κ lam a : ℝ, 0 < κ ∧ 1 < lam ∧ 0 < a ∧
      ∀ {ι : Type} (s : Finset ι) (cl : ι → Distribution p.d → Space p.d → ℤ → Prop)
        (pr : ι → ℝ),
      (∀ i ∈ s, ∀ (j : ℤ), ∀ z ∈ t21r5wGrid p.d j, ∃ E : Set (Distribution p.d),
        MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
          (t21r5w2V p.d z ((64 : ℝ) ^ j) : Set (Space p.d))] E ∧
          {g | ¬ cl i g z j} =ᵐ[normLGFLaw p.d] E) →
      (∀ i ∈ s, 0 ≤ pr i) →
      (∀ i ∈ s, ∀ (j : ℤ), ∀ z ∈ t21r5wGrid p.d j,
        normLGFLaw p.d {g | ¬ cl i g z j} ≤ ENNReal.ofReal (pr i)) →
      ∑ i ∈ s, pr i ≤ q₀ →
      ∀ Cert : Distribution p.d → Space p.d → ℤ → Prop,
      (∀ g z j, z ∈ t21r5wGrid p.d j → (∀ i ∈ s, cl i g z j) → Cert g z j) →
      ∀ ρm : ℝ, 0 < ρm → ∀ Jf : ℝ → Set ℤ, (∀ ε : ℝ, 0 < ε → ε < 1 / 64 →
        Jf ε ⊆ HigherDimLQGMetric.scaleWin ε 1 ∧
          (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε 1).ncard < (Jf ε).ncard) →
      T21R5DenseWorkingAt (normLGFLaw p.d) (t21r5w2Work p Ecan a Cert) univ 1 ∧
        (∀ g z j, t21r5w2Work p Ecan a Cert g z j → Cert g z j) ∧
        (∀ ε : ℝ, 0 < ε → ε < 1 / 64 → Jf ε ⊆ HigherDimLQGMetric.scaleWin ε 1 ∧
          Jf ε ⊆ univ ∧ (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε 1).ncard < (Jf ε).ncard) ∧
        (∀ g z j, t21r5w2Work p Ecan a Cert g z j →
          z ∈ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image
            (gridPoint ((64 : ℝ) ^ j / 4))) ∧
        (∀ ηU : ℝ, 0 < ηU → ∃ εU : ℝ, 0 < εU ∧ ∀ ε ∈ Ioo 0 εU, normLGFLaw p.d
          {g | ¬ S21UpperEnvG p (Ecan g).toExtMetric g (t21r5w2Work p Ecan a Cert g) C κ lam a ρm
            (Jf ε)} ≤ ENNReal.ofReal ηU) := by
  obtain ⟨q₀, hq₀, κ, lam, a, hκ, hlam, ha, hmain⟩ := t21r5w2g_certDensity_of_clause p hcanE hE hC
  refine ⟨q₀, hq₀, κ, lam, a, hκ, hlam, ha, ?_⟩
  intro ι s cl pr hloc hpr hmarg hsum Cert himp
  exact hmain (fun g z j => ∀ i ∈ s, cl i g z j) (∑ i ∈ s, pr i)
    (T21R5W2LocalClause.finset_conj s cl pr fun i hi =>
      ⟨hpr i hi, hloc i hi, hmarg i hi⟩) hsum Cert himp

/-! ### The density of certified labels on the wide domain (any `B ≥ 3`) -/

open Interfaces in
/-- **The density of certified labels from one packaged clause, on the wide domain** `t21r5w2VB B`
(any `B ≥ 3`; `q₀` and `a` depend on `d` and `B`). As `t21r5w2g_certDensity_of_clause`, with the
wide engine `t21r5w2b_dense2`. -/
theorem t21r5w2g_certDensityB_of_clause (p : Parameters) {Ecan : Rule p}
    (hcanE : Canonical p Ecan) (hE : Strong p Ecan) {C : ℝ} (hC : 0 < C) {B : ℝ} (hB : 3 ≤ B) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∃ κ lam a : ℝ, 0 < κ ∧ 1 < lam ∧ 0 < a ∧
      ∀ (W : Distribution p.d → Space p.d → ℤ → Prop) (q : ℝ),
      T21R5W2LocalClause p B W q → q ≤ q₀ →
      ∀ Cert : Distribution p.d → Space p.d → ℤ → Prop,
      (∀ g z j, z ∈ t21r5wGrid p.d j → W g z j → Cert g z j) →
      ∀ ρm : ℝ, 0 < ρm → ∀ Jf : ℝ → Set ℤ, (∀ ε : ℝ, 0 < ε → ε < 1 / 64 →
        Jf ε ⊆ HigherDimLQGMetric.scaleWin ε 1 ∧
          (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε 1).ncard < (Jf ε).ncard) →
      T21R5DenseWorkingAt (normLGFLaw p.d) (t21r5w2Work p Ecan a Cert) univ 1 ∧
        (∀ g z j, t21r5w2Work p Ecan a Cert g z j → Cert g z j) ∧
        (∀ ε : ℝ, 0 < ε → ε < 1 / 64 → Jf ε ⊆ HigherDimLQGMetric.scaleWin ε 1 ∧
          Jf ε ⊆ univ ∧ (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε 1).ncard < (Jf ε).ncard) ∧
        (∀ g z j, t21r5w2Work p Ecan a Cert g z j →
          z ∈ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image
            (gridPoint ((64 : ℝ) ^ j / 4))) ∧
        (∀ ηU : ℝ, 0 < ηU → ∃ εU : ℝ, 0 < εU ∧ ∀ ε ∈ Ioo 0 εU, normLGFLaw p.d
          {g | ¬ S21UpperEnvG p (Ecan g).toExtMetric g (t21r5w2Work p Ecan a Cert g) C κ lam a ρm
            (Jf ε)} ≤ ENNReal.ofReal ηU) := by
  have hQ : 0 < Q p := hE.1
  have hs := S11.t08vu_stdCappedInput hQ (s09_uniformEstimates_holds p hQ)
  have hballs : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (Ecan h).toExtMetric :=
    I13CanonicalBoundedBallsInput_holdsA (S01.s09_xferS11InputsA_holds p hQ hs) Ecan hcanE
  obtain ⟨q₀, hq₀, a, ha, hdense⟩ := t21r5w2b_dense2 p hE hB hballs
  obtain ⟨κ, hκ, henv⟩ := t21r5w2g_envG p hcanE hE hballs (t21r5w2_localShell_interior p hQ) hC
  refine ⟨q₀, hq₀, κ, 4096, a, hκ, by norm_num, ha, ?_⟩
  intro W q hW hqq₀ Cert himp ρm hρm Jf hJf
  obtain ⟨hloc, hmarg⟩ := (hW.mono hqq₀).slot
  have hd0 := hdense (fun g z j => z ∉ t21r5wGrid p.d j ∨ W g z j) hloc hmarg
  refine ⟨t21r5DenseWorkingAt_mono hd0 (t21r5w2Work_slot_mono p Ecan a himp),
    fun g z j hw => hw.2.1, fun ε hε hε64 => ⟨(hJf ε hε hε64).1, subset_univ _,
    (hJf ε hε hε64).2⟩, t21r5w2Work_grid p Ecan a Cert, ?_⟩
  exact henv a Cert ρm hρm Jf (fun ε hε hε64 => (hJf ε hε hε64).1)

open Interfaces in
/-- **The density of certified labels on the wide domain, Finset form** (`t21r5w2g_certDensity`
with `t21r5w2VB B` for `t21r5w2V`, any `B ≥ 3`). This is the form the label certificate needs: its
thin-shell clause (b) lives on cubical radii in `(3, 15/4)·64^j` and its working region on
`‖·−z‖_∞ < 4·64^j`, so `B > 4` (e.g. `B = 5`). -/
theorem t21r5w2g_certDensityB (p : Parameters) {Ecan : Rule p}
    (hcanE : Canonical p Ecan) (hE : Strong p Ecan) {C : ℝ} (hC : 0 < C) {B : ℝ} (hB : 3 ≤ B) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∃ κ lam a : ℝ, 0 < κ ∧ 1 < lam ∧ 0 < a ∧
      ∀ {ι : Type} (s : Finset ι) (cl : ι → Distribution p.d → Space p.d → ℤ → Prop)
        (pr : ι → ℝ),
      (∀ i ∈ s, ∀ (j : ℤ), ∀ z ∈ t21r5wGrid p.d j, ∃ E : Set (Distribution p.d),
        MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
          (t21r5w2VB p.d B z ((64 : ℝ) ^ j) : Set (Space p.d))] E ∧
          {g | ¬ cl i g z j} =ᵐ[normLGFLaw p.d] E) →
      (∀ i ∈ s, 0 ≤ pr i) →
      (∀ i ∈ s, ∀ (j : ℤ), ∀ z ∈ t21r5wGrid p.d j,
        normLGFLaw p.d {g | ¬ cl i g z j} ≤ ENNReal.ofReal (pr i)) →
      ∑ i ∈ s, pr i ≤ q₀ →
      ∀ Cert : Distribution p.d → Space p.d → ℤ → Prop,
      (∀ g z j, z ∈ t21r5wGrid p.d j → (∀ i ∈ s, cl i g z j) → Cert g z j) →
      ∀ ρm : ℝ, 0 < ρm → ∀ Jf : ℝ → Set ℤ, (∀ ε : ℝ, 0 < ε → ε < 1 / 64 →
        Jf ε ⊆ HigherDimLQGMetric.scaleWin ε 1 ∧
          (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε 1).ncard < (Jf ε).ncard) →
      T21R5DenseWorkingAt (normLGFLaw p.d) (t21r5w2Work p Ecan a Cert) univ 1 ∧
        (∀ g z j, t21r5w2Work p Ecan a Cert g z j → Cert g z j) ∧
        (∀ ε : ℝ, 0 < ε → ε < 1 / 64 → Jf ε ⊆ HigherDimLQGMetric.scaleWin ε 1 ∧
          Jf ε ⊆ univ ∧ (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε 1).ncard < (Jf ε).ncard) ∧
        (∀ g z j, t21r5w2Work p Ecan a Cert g z j →
          z ∈ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image
            (gridPoint ((64 : ℝ) ^ j / 4))) ∧
        (∀ ηU : ℝ, 0 < ηU → ∃ εU : ℝ, 0 < εU ∧ ∀ ε ∈ Ioo 0 εU, normLGFLaw p.d
          {g | ¬ S21UpperEnvG p (Ecan g).toExtMetric g (t21r5w2Work p Ecan a Cert g) C κ lam a ρm
            (Jf ε)} ≤ ENNReal.ofReal ηU) := by
  obtain ⟨q₀, hq₀, κ, lam, a, hκ, hlam, ha, hmain⟩ :=
    t21r5w2g_certDensityB_of_clause p hcanE hE hC hB
  refine ⟨q₀, hq₀, κ, lam, a, hκ, hlam, ha, ?_⟩
  intro ι s cl pr hloc hpr hmarg hsum Cert himp
  exact hmain (fun g z j => ∀ i ∈ s, cl i g z j) (∑ i ∈ s, pr i)
    (T21R5W2LocalClause.finset_conj s cl pr fun i hi =>
      ⟨hpr i hi, hloc i hi, hmarg i hi⟩) hsum Cert himp

open Interfaces in
/-- **The bundle-shaped instance with `hcert`, wide domain** (the R4 tail's working block in the
conjunct order of `T21R5R4TailG`: `0 < εS`, density, `hcert`, `Jf`, grid support, guarded
environment), with `G = univ`, `Jf ε = Win(ε, 1)`, `εS = 1/64`: for every packaged clause `W` on
`t21r5w2VB B` with marginal `q ≤ q₀` implying `Cert` at grid sites, and every `ρm > 0`, there are
`Work G Jf εS` with all six. -/
theorem t21r5w2g_certDensityB_bundle (p : Parameters) {Ecan : Rule p}
    (hcanE : Canonical p Ecan) (hE : Strong p Ecan) {C : ℝ} (hC : 0 < C) {B : ℝ} (hB : 3 ≤ B) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∃ κ lam a : ℝ, 0 < κ ∧ 1 < lam ∧ 0 < a ∧
      ∀ (W : Distribution p.d → Space p.d → ℤ → Prop) (q : ℝ),
      T21R5W2LocalClause p B W q → q ≤ q₀ →
      ∀ Cert : Distribution p.d → Space p.d → ℤ → Prop,
      (∀ g z j, z ∈ t21r5wGrid p.d j → W g z j → Cert g z j) →
      ∀ ρm : ℝ, 0 < ρm →
      ∃ (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Jf : ℝ → Set ℤ) (εS : ℝ),
        0 < εS ∧ T21R5DenseWorkingAt (normLGFLaw p.d) Work G 1 ∧
        (∀ g z j, Work g z j → Cert g z j) ∧
        (∀ ε : ℝ, 0 < ε → ε < 1 / 64 → Jf ε ⊆ HigherDimLQGMetric.scaleWin ε 1 ∧ Jf ε ⊆ G ∧
          (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε 1).ncard < (Jf ε).ncard) ∧
        (∀ g z j, Work g z j → z ∈ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image
          (gridPoint ((64 : ℝ) ^ j / 4))) ∧
        (∀ ηU : ℝ, 0 < ηU → ∃ εU : ℝ, 0 < εU ∧ ∀ ε ∈ Ioo 0 εU, normLGFLaw p.d
          {g | ¬ S21UpperEnvG p (Ecan g).toExtMetric g (Work g) C κ lam a ρm (Jf ε)} ≤
            ENNReal.ofReal ηU) := by
  obtain ⟨q₀, hq₀, κ, lam, a, hκ, hlam, ha, hmain⟩ :=
    t21r5w2g_certDensityB_of_clause p hcanE hE hC hB
  refine ⟨q₀, hq₀, κ, lam, a, hκ, hlam, ha, fun W q hW hq Cert himp ρm hρm => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hmain W q hW hq Cert himp ρm hρm
    (fun ε => HigherDimLQGMetric.scaleWin ε 1)
    (fun ε hε hε64 => ⟨subset_rfl, t21r5w2_win_quarter hε hε64⟩)
  exact ⟨t21r5w2Work p Ecan a Cert, univ, fun ε => HigherDimLQGMetric.scaleWin ε 1, 1 / 64,
    by norm_num, h1, h2, h3, h4, h5⟩

end PositiveQMetric

#print axioms PositiveQMetric.t21r5DenseWorkingAt_mono
#print axioms PositiveQMetric.t21r5w2VB_subset_ann
#print axioms PositiveQMetric.t21r5w2V_subset_cube
#print axioms PositiveQMetric.t21r5w2VB_cubAnn
#print axioms PositiveQMetric.t21r5w2b_grid_dense2
#print axioms PositiveQMetric.t21r5w2b_dense2
#print axioms PositiveQMetric.T21R5W2LocalClause.and
#print axioms PositiveQMetric.T21R5W2LocalClause.finset_conj
#print axioms PositiveQMetric.T21R5W2LocalClause.widen
#print axioms PositiveQMetric.T21R5W2LocalClause.slot
#print axioms PositiveQMetric.t21r5w2g_certDensity_of_clause
#print axioms PositiveQMetric.t21r5w2g_certDensity
#print axioms PositiveQMetric.t21r5w2g_certDensityB_of_clause
#print axioms PositiveQMetric.t21r5w2g_certDensityB
#print axioms PositiveQMetric.t21r5w2g_certDensityB_bundle
