import PositiveQMetric.S08.B_Borel
import PositiveQMetric.S08.FallbackBranch
import PositiveQMetric.S08.FallbackArithmetic
import PositiveQMetric.S08.FallbackMoments
import PositiveQMetric.S08.LowerCharge
import PositiveQMetric.S08.BandGeometry

/-!
# SV-08.9: the smooth fallback for the actual template and cutoff field (PR-SV-08-B)

Proposition 8.2, proof, (8.4), paper text lines 1720–1735 (PDF p. 32): "Work in a smaller middle
annular band with positive clearance from the determining region, and a larger buffer `Ω` still
outside that region. Write `S_N = sup_Ω X_N`, `I_N = inf_Ω X_N` and choose
`J = N + ⌈cL + ξ(S_N − I_N)/log 2⌉ + C₀`, `h = 2^{-J}`. Use the entire axis-aligned lattice annulus of
mesh `h` ... Every point of the middle band is within `Ch` of a vertex. Each old crossing arm has mass
at least `a e^{ξ I_N}`, while its short straight attachment costs at most `C h e^{ξ S_N}`. Their ratio
is at most `C 2^{-cL}`. The entire lattice graph has at most `C h^{-d}` edges and total mass at most
`C h^{1-d} e^{ξ S_N}`."

Template (interior case, centre `0`): test band `r₀ ≤ ‖x‖_∞ ≤ r₁` (`0 < r₀ < r₁`), buffer
`Ω̄ = cbox 0 r₁ \ obox 0 r₀` (the closed test band, compact), middle level `m = (r₀+r₁)/2`.
The deterministic pieces (`fbLattice`, `smoothFallback_core`, `fallback_attachment_le`,
`s08_terminal_lower_charge`) are the forward prover's; this file instantiates them:

* `s08FallbackCore r₀ r₁ J` — the lattice annulus `⌊m/h⌋-2 ≤ ‖z‖_∞ ≤ ⌈m/h⌉+1` at `h = 2^{-J}`; it
  depends on the outcome only through the integer `J`;
* `exists_mid_point` — every arm from the inner cube to the outside of the outer cube meets the
  middle level (intermediate value theorem for the max-norm);
* `s08_fallback_mesh` — for every mesh `h ≤ min((r₁-r₀)/8, r₀/4, 1)`: the core lies in the open test
  band, is connected, has mass `≤ 2d (r₀+r₁+5)^d h^{1-d} M_w`, and every middle-level point is joined
  to it by a straight segment inside the open test band of weighted cost `≤ M_w √d (3/2) h`;
* `s08_fallback_template` — with `f = X_N(ω)`, `S, I` the extrema on `Ω̄` and
  `J = armFallbackDepth N L J₀ b ξ S I`: mass `≤ B_N F_{N,L}` with
  `F_{N,L} = s08FallbackBudget (2d(r₀+r₁+5)^d) B d N L J₀ b ξ S I`, and every crossing arm of any
  metric `D ≥ D_{X_N}` attaches by a straight segment of cost `≤ C_a 2^{-bL} len_D(P)`,
  `C_a = (3/2)√d/(r₁-r₀)` (the arm's length is at least `e^{ξ I}(r₁-r₀)` by the terminal lower
  charge on the closed test band).
-/

noncomputable section
open Set MeasureTheory HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- The compact fallback buffer: the closed test band `r₀ ≤ ‖x‖_∞ ≤ r₁`. -/
def s08FbBuffer (r₀ r₁ : ℝ) : Set (Space d) := cbox 0 r₁ \ obox 0 r₀

theorem isCompact_s08FbBuffer (r₀ r₁ : ℝ) : IsCompact (s08FbBuffer (d := d) r₀ r₁) :=
  (HigherDimLQGMetric.DGZ.isCompact_cbox 0 r₁).diff (HigherDimLFPP.DGZ.isOpen_obox _ _)

/-- The middle level. -/
def s08FbMid (r₀ r₁ : ℝ) : ℝ := (r₀ + r₁) / 2

/-- Outer integer radius of the fallback lattice at mesh `h`. -/
def s08FbOuter (r₀ r₁ h : ℝ) : ℤ := ⌈s08FbMid r₀ r₁ / h⌉ + 1

/-- Inner integer radius of the fallback lattice at mesh `h`. -/
def s08FbInner (r₀ r₁ h : ℝ) : ℤ := ⌊s08FbMid r₀ r₁ / h⌋ - 2

/-- The fallback lattice at mesh `h > 0`. -/
def s08FallbackLattice (r₀ r₁ : ℝ) {h : ℝ} (hh : 0 < h) : PolygonalTrace (Space d) :=
  fbLattice 0 hh (fun _ => -s08FbOuter r₀ r₁ h) (fun _ => s08FbOuter r₀ r₁ h) (s08FbInner r₀ r₁ h)

/-- **The fallback core `𝒦^{fb}`** at the integer depth `J` (mesh `h = 2^{-J}`). -/
def s08FallbackCore (r₀ r₁ : ℝ) (J : ℕ) : PolygonalTrace (Space d) :=
  s08FallbackLattice r₀ r₁ (rscale_pos J)

/-- Middle-level points: `‖p‖_∞ = m`. -/
def s08FbMidSet (m : ℝ) : Set (Space d) := {p | (∀ i, |p i| ≤ m) ∧ ∃ j, m ≤ |p j|}

/-- **Every arm meets the middle level** (intermediate value theorem for `‖·‖_∞`). -/
theorem exists_mid_point {P : ℝ → Space d} (hP : ContinuousOn P (Icc 0 1)) {r₀ r₁ m : ℝ}
    (h0 : P 0 ∈ cbox 0 r₀) (h1 : P 1 ∉ obox 0 r₁) (hm0 : r₀ ≤ m) (hm1 : m ≤ r₁) (hm : 0 < m) :
    ∃ t ∈ Icc (0 : ℝ) 1, P t ∈ s08FbMidSet m := by
  let g : ℝ → ℝ := fun t => ‖(P t).ofLp‖
  have hg : ContinuousOn g (Icc 0 1) :=
    continuous_norm.comp_continuousOn ((PiLp.continuous_ofLp 2 _).comp_continuousOn hP)
  have hr₀ : 0 ≤ r₀ := by
    have := h0 ⟨0, by
      by_contra hd0
      push Not at hd0
      exact h1 (fun i => absurd i.2 (by omega))⟩
    exact (abs_nonneg _).trans this
  have hg0 : g 0 ≤ m := by
    refine ((pi_norm_le_iff_of_nonneg (x := (P 0).ofLp) hr₀).mpr fun i => ?_).trans hm0
    have := h0 i
    simpa [Real.norm_eq_abs] using this
  have hg1 : m ≤ g 1 := by
    have : ¬ ∀ i, |P 1 i - (0 : Space d) i| < r₁ := h1
    push Not at this
    obtain ⟨i, hi⟩ := this
    refine hm1.trans (hi.trans ?_)
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (P 1).ofLp i
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc zero_le_one hg ⟨hg0, hg1⟩
  refine ⟨t, ht, fun i => ?_, ?_⟩
  · have := norm_le_pi_norm (P t).ofLp i
    simp only [Real.norm_eq_abs] at this
    exact this.trans hgt.le
  · by_contra hlt
    push Not at hlt
    have : g t < m := (pi_norm_lt_iff (x := (P t).ofLp) hm).mpr fun i => by
      rw [Real.norm_eq_abs]; exact hlt i
    exact this.ne hgt

/-- **SV-08.9, deterministic fallback at a fine mesh.** -/
theorem s08_fallback_mesh (hd : 2 ≤ d) {r₀ r₁ h : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁)
    (hh : 0 < h) (hh1 : h ≤ (r₁ - r₀) / 8) (hh2 : h ≤ r₀ / 4) (hh3 : h ≤ 1)
    (w : Space d → ℝ≥0∞) (Mw : ℝ≥0∞) (hw : ∀ x ∈ s08FbBuffer (d := d) r₀ r₁, w x ≤ Mw) :
    (s08FallbackLattice (d := d) r₀ r₁ hh).trace ⊆ s08Band r₀ r₁ ∧
    IsConnected (s08FallbackLattice (d := d) r₀ r₁ hh).trace ∧
    (s08FallbackLattice (d := d) r₀ r₁ hh).mass w ≤
      ENNReal.ofReal (2 * d * (r₀ + r₁ + 5) ^ d * (1 / h) ^ (d - 1)) * Mw ∧
    ∀ p ∈ s08FbMidSet (d := d) (s08FbMid r₀ r₁),
      ∃ v ∈ (s08FallbackLattice (d := d) r₀ r₁ hh).trace, segment ℝ p v ⊆ s08Band r₀ r₁ ∧
        (∫⁻ x in segment ℝ p v, w x ∂(Measure.hausdorffMeasure 1)) ≤
          Mw * ENNReal.ofReal (Real.sqrt d * ((1 + 1 / 2) * h)) := by
  set m := s08FbMid r₀ r₁ with hm_def
  set U := s08FbOuter r₀ r₁ h with hU_def
  set Iin := s08FbInner r₀ r₁ h with hI_def
  have hm : m = (r₀ + r₁) / 2 := rfl
  have hmh : 4 ≤ m / h := by
    rw [le_div_iff₀ hh]; linarith
  have hU1 : (m / h : ℝ) + 1 ≤ U := by
    rw [hU_def, s08FbOuter]; push_cast; linarith [Int.le_ceil (m / h)]
  have hU2 : (U : ℝ) ≤ m / h + 2 := by
    rw [hU_def, s08FbOuter]; push_cast; linarith [Int.ceil_lt_add_one (m / h)]
  have hI1 : (Iin : ℝ) ≤ m / h - 2 := by
    rw [hI_def, s08FbInner]; push_cast; linarith [Int.floor_le (m / h)]
  have hI2 : m / h - 3 ≤ (Iin : ℝ) := by
    rw [hI_def, s08FbInner]; push_cast; linarith [Int.lt_floor_add_one (m / h)]
  have hIin : 1 ≤ Iin := by
    have : (1 : ℝ) ≤ Iin := by linarith
    exact_mod_cast this
  have hIU : Iin ≤ U := by
    have : (Iin : ℝ) ≤ U := by linarith
    exact_mod_cast this
  have hU0 : 1 ≤ U := hIin.trans hIU
  have hd0 : 0 < d := by omega
  let i0 : Fin d := ⟨0, hd0⟩
  let lower : Zd d := fun _ => -U
  let upper : Zd d := fun _ => U
  let anchor : Zd d := fun _ => U
  let z₀ : Zd d := Function.update anchor i0 (-U)
  have hanchor : ∀ i, lower i ≤ anchor i ∧ anchor i ≤ upper i := fun i =>
    ⟨(by simp only [lower, anchor]; omega), le_rfl⟩
  have houter : ∀ i, Iin ≤ |anchor i| := fun i => by
    simp only [anchor, abs_of_pos (show (0 : ℤ) < U by omega)]; exact hIU
  have hz₀ : z₀ ∈ armAnnularGrid lower upper Iin := by
    refine ⟨fun i => ?_, i0, ?_⟩
    · by_cases hi : i = i0
      · subst hi; simp [z₀, lower, upper]; omega
      · simp only [z₀, Function.update_of_ne hi, anchor, lower, upper]; omega
    · simp only [z₀, Function.update_self, abs_neg, abs_of_pos (show (0 : ℤ) < U by omega)]
      exact hIU
  have hne : z₀ ≠ anchor := by
    intro h
    have := congrFun h i0
    simp only [z₀, Function.update_self, anchor] at this
    omega
  set R : ℕ := U.toNat with hR_def
  have hRU : (R : ℤ) = U := Int.toNat_of_nonneg (by omega)
  have hR : ∀ i, -(R : ℤ) ≤ lower i ∧ upper i ≤ R := fun i => by
    simp only [lower, upper, hRU]; omega
  -- geometry of the lattice band and of the attachment cubes
  have hband_buf : ∀ x : Space d, (∀ i, h * lower i ≤ x i - (0 : Space d) i ∧
      x i - (0 : Space d) i ≤ h * upper i) → (∃ i, h * Iin ≤ |x i - (0 : Space d) i|) →
      (∀ i, |x i| ≤ m + 2 * h) ∧ ∃ i, m - 3 * h ≤ |x i| := by
    intro x hx1 hx2
    have hUh : h * (U : ℝ) ≤ m + 2 * h := by
      have := mul_le_mul_of_nonneg_left hU2 hh.le
      rw [mul_add, mul_div_cancel₀ _ hh.ne'] at this; linarith
    have hIh : m - 3 * h ≤ h * (Iin : ℝ) := by
      have := mul_le_mul_of_nonneg_left hI2 hh.le
      rw [mul_sub, mul_div_cancel₀ _ hh.ne'] at this; linarith
    refine ⟨fun i => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := hx1 i
      simp only [lower, upper, PiLp.zero_apply, sub_zero, Int.cast_neg] at h1 h2
      rw [abs_le]; constructor <;> nlinarith
    · obtain ⟨i, hi⟩ := hx2
      simp only [PiLp.zero_apply, sub_zero] at hi
      exact ⟨i, hIh.trans hi⟩
  have hin_buf : ∀ x : Space d, (∀ i, |x i| ≤ m + 2 * h) → (∃ i, m - 3 * h ≤ |x i|) →
      x ∈ s08FbBuffer (d := d) r₀ r₁ := by
    intro x h1 h2
    refine ⟨fun i => ?_, fun hx => ?_⟩
    · simp only [PiLp.zero_apply, sub_zero]; have := h1 i; linarith
    · obtain ⟨i, hi⟩ := h2
      have := hx i
      simp only [PiLp.zero_apply, sub_zero] at this
      linarith
  have hin_band : ∀ x : Space d, (∀ i, |x i| ≤ m + 2 * h) → (∃ i, m - 3 * h ≤ |x i|) →
      x ∈ s08Band (d := d) r₀ r₁ := by
    intro x h1 h2
    refine ⟨fun i => ?_, ?_⟩
    · have := h1 i; linarith
    · obtain ⟨i, hi⟩ := h2; exact ⟨i, by linarith⟩
  -- the middle level satisfies the rounding hypotheses with `K = 1`
  have hMid : ∀ p ∈ s08FbMidSet (d := d) m,
      (∀ i, (lower i : ℝ) - 1 ≤ (p i - (0 : Space d) i) / h ∧
        (p i - (0 : Space d) i) / h ≤ upper i + 1) ∧
      ∃ j, (Iin : ℝ) + 1 + 1 / 2 ≤ |(p j - (0 : Space d) j) / h| := by
    rintro p ⟨hp1, j, hj⟩
    refine ⟨fun i => ?_, j, ?_⟩
    · simp only [PiLp.zero_apply, sub_zero, lower, upper, Int.cast_neg]
      have hpi := hp1 i
      have hdiv : |p i / h| ≤ m / h := by
        rw [abs_div, abs_of_pos hh]; exact div_le_div_of_nonneg_right hpi hh.le
      rw [abs_le] at hdiv
      constructor <;> linarith
    · simp only [PiLp.zero_apply, sub_zero]
      rw [abs_div, abs_of_pos hh]
      have : m / h ≤ |p j| / h := div_le_div_of_nonneg_right hj hh.le
      linarith
  have hcube : ∀ p ∈ s08FbMidSet (d := d) m, ∀ x ∈ cbox p ((1 + 1 / 2) * h),
      (∀ i, |x i| ≤ m + 2 * h) ∧ ∃ i, m - 3 * h ≤ |x i| := by
    rintro p ⟨hp1, j, hj⟩ x hx
    refine ⟨fun i => ?_, j, ?_⟩
    · have h1 := hx i
      have := abs_sub_abs_le_abs_sub (x i) (p i)
      linarith [hp1 i]
    · have h1 := hx j
      have := abs_sub_abs_le_abs_sub (p j) (x j)
      rw [abs_sub_comm] at h1
      linarith
  obtain ⟨hconn, hband, hmass, hatt⟩ := smoothFallback_core hd 0 hh lower upper anchor Iin hIin
    hanchor houter hz₀ hne R hR (by norm_num : (0 : ℝ) ≤ 1) w Mw
    (fun x h1 h2 => by
      obtain ⟨a1, a2⟩ := hband_buf x h1 h2
      exact hw x (hin_buf x a1 a2))
    (s08FbMidSet m) hMid
    (fun p hp x hx => by
      obtain ⟨a1, a2⟩ := hcube p hp x hx
      exact hw x (hin_buf x a1 a2))
  refine ⟨fun x hx => ?_, hconn, ?_, fun p hp => ?_⟩
  · obtain ⟨h1, h2⟩ := hband x hx
    obtain ⟨a1, a2⟩ := hband_buf x h1 h2
    exact hin_band x a1 a2
  · refine hmass.trans (mul_le_mul' ?_ le_rfl)
    -- `2d (2R+1)^d h ≤ 2d (r₀+r₁+5)^d (1/h)^(d-1)`
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hR' : (2 * (R : ℝ) + 1) ≤ (r₀ + r₁ + 5) * (1 / h) := by
      have : (R : ℝ) = U := by exact_mod_cast hRU
      rw [this]
      have h5 : (5 : ℝ) ≤ 5 * (1 / h) := by
        rw [le_mul_iff_one_le_right (by norm_num)]; rw [le_div_iff₀ hh]; linarith
      have : 2 * (m / h) = (r₀ + r₁) * (1 / h) := by rw [hm]; field_simp
      nlinarith
    have hdd : d = (d - 1) + 1 := by omega
    push_cast
    calc 2 * (d : ℝ) * (2 * (R : ℝ) + 1) ^ d * h
        ≤ 2 * d * ((r₀ + r₁ + 5) * (1 / h)) ^ d * h := by
          gcongr
      _ = 2 * d * (r₀ + r₁ + 5) ^ d * (1 / h) ^ (d - 1) := by
          rw [mul_pow]
          conv_lhs => rw [hdd, pow_succ (1 / h)]
          rw [← hdd]
          field_simp
  · obtain ⟨v, hv, hseg, hcost⟩ := hatt p hp
    refine ⟨v, hv, fun x hx => ?_, hcost⟩
    obtain ⟨a1, a2⟩ := hcube p hp x (hseg hx)
    exact hin_band x a1 a2

/-! ### The template fallback at `J = armFallbackDepth` -/

/-- The fallback mass constant `2d (r₀+r₁+5)^d`. -/
def s08FbConst (d : ℕ) (r₀ r₁ : ℝ) : ℝ := 2 * d * (r₀ + r₁ + 5) ^ d

/-- The fallback integer depth of the field `f`: `J = N + ⌈bL + ξ(S−I)/log 2⌉ + J₀`, with `S, I`
the extrema of `f` on the closed test band. -/
def s08FbDepth (r₀ r₁ : ℝ) (N L J₀ : ℕ) (b ξ : ℝ) (f : C(Space d, ℝ)) : ℕ :=
  armFallbackDepth N L J₀ b ξ (sSup (f '' s08FbBuffer r₀ r₁)) (sInf (f '' s08FbBuffer r₀ r₁))

/-- The attachment constant `C_a = (3/2)√d/(r₁-r₀)`. -/
def s08FbAttConst (d : ℕ) (r₀ r₁ : ℝ) : ℝ := 3 / 2 * Real.sqrt d / (r₁ - r₀)

theorem s08FbBuffer_nonempty {r₀ r₁ : ℝ} (hd : 0 < d) (hr : r₀ < r₁) (hr₀ : 0 ≤ r₀) :
    (s08FbBuffer (d := d) r₀ r₁).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun _ => r₁), fun i => ?_, fun h => ?_⟩
  · simp [abs_of_nonneg (hr₀.trans hr.le)]
  · have := h ⟨0, hd⟩
    simp [abs_of_nonneg (hr₀.trans hr.le)] at this
    linarith

/-- **SV-08.9 for the template and the actual cutoff field.** -/
theorem s08_fallback_template (hd : 2 ≤ d) {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁)
    {J₀ : ℕ} (hJ₀1 : rscale J₀ ≤ (r₁ - r₀) / 8) (hJ₀2 : rscale J₀ ≤ r₀ / 4)
    (hJ₀3 : rscale J₀ ≤ 1) {ξ b : ℝ} (hξ : 0 < ξ) (hb : 0 ≤ b) (B : ℕ → ℝ) (hB : ∀ n, 0 < B n)
    (N L : ℕ) (f : C(Space d, ℝ)) :
    (s08FallbackCore (d := d) r₀ r₁ (s08FbDepth r₀ r₁ N L J₀ b ξ f)).trace ⊆ s08Band r₀ r₁ ∧
    IsConnected (s08FallbackCore (d := d) r₀ r₁ (s08FbDepth r₀ r₁ N L J₀ b ξ f)).trace ∧
    (s08FallbackCore (d := d) r₀ r₁ (s08FbDepth r₀ r₁ N L J₀ b ξ f)).mass
        (fun x => ENNReal.ofReal (Real.exp (ξ * f x))) ≤
      ENNReal.ofReal (B N) * ENNReal.ofReal (s08FallbackBudget (s08FbConst d r₀ r₁) B d N L J₀ b ξ
        (sSup (f '' s08FbBuffer r₀ r₁)) (sInf (f '' s08FbBuffer r₀ r₁))) ∧
    ∀ D : ExtMetric (Space d),
      (∀ x y, ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric ξ f x y) ≤ D (x, y)) →
      ∀ P : ℝ → Space d, ContinuousOn P (Icc 0 1) → P 0 ∈ cbox 0 r₀ → P 1 ∉ obox 0 r₁ →
        ∃ t ∈ Icc (0 : ℝ) 1, ∃ v ∈ (s08FallbackCore (d := d) r₀ r₁
            (s08FbDepth r₀ r₁ N L J₀ b ξ f)).trace,
          segment ℝ (P t) v ⊆ s08Band r₀ r₁ ∧
          (∫⁻ x in segment ℝ (P t) v, ENNReal.ofReal (Real.exp (ξ * f x))
              ∂(Measure.hausdorffMeasure 1)) ≤
            ENNReal.ofReal (s08FbAttConst d r₀ r₁ * (2 : ℝ) ^ (-(b * (L : ℝ)))) * D.len P 0 1 := by
  set K := s08FbBuffer (d := d) r₀ r₁ with hK
  set S := sSup (f '' K) with hS
  set I := sInf (f '' K) with hI
  set J := s08FbDepth r₀ r₁ N L J₀ b ξ f with hJ
  have hJdef : J = armFallbackDepth N L J₀ b ξ S I := rfl
  set h := rscale J with hh_def
  have hh : 0 < h := rscale_pos J
  have hJJ₀ : J₀ ≤ J := by rw [hJdef, armFallbackDepth]; omega
  have hhJ₀ : h ≤ rscale J₀ := rscale_le_of_le hJJ₀
  have hd0 : 0 < d := by omega
  have hKc : IsCompact K := isCompact_s08FbBuffer r₀ r₁
  have hbdd : BddAbove (f '' K) := (hKc.image f.continuous).bddAbove
  have hbddb : BddBelow (f '' K) := (hKc.image f.continuous).bddBelow
  have hfS : ∀ x ∈ K, f x ≤ S := fun x hx => le_csSup hbdd ⟨x, hx, rfl⟩
  have hfI : ∀ x ∈ K, I ≤ f x := fun x hx => csInf_le hbddb ⟨x, hx, rfl⟩
  have hIS : I ≤ S := by
    obtain ⟨x, hx⟩ := s08FbBuffer_nonempty (d := d) hd0 hr hr₀.le
    exact (hfI x hx).trans (hfS x hx)
  set w : Space d → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (ξ * f x)) with hw_def
  have hw : ∀ x ∈ K, w x ≤ ENNReal.ofReal (Real.exp (ξ * S)) := fun x hx =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hfS x hx) hξ.le))
  obtain ⟨htr, hconn, hmass, hatt⟩ := s08_fallback_mesh hd hr₀ hr hh (hhJ₀.trans hJ₀1)
    (hhJ₀.trans hJ₀2) (hhJ₀.trans hJ₀3) w _ hw
  have hG : s08FallbackCore (d := d) r₀ r₁ J = s08FallbackLattice r₀ r₁ hh := rfl
  refine ⟨hG ▸ htr, hG ▸ hconn, ?_, fun D hDlow P hP hP0 hP1 => ?_⟩
  · -- mass in the form `B_N F_{N,L}`
    rw [hG]
    refine hmass.trans (le_of_eq ?_)
    have hpow : (1 / h) ^ (d - 1) = (2 : ℝ) ^ ((d - 1) * J) := by
      rw [hh_def, rscale, one_div, ← inv_pow, inv_inv, ← pow_mul, mul_comm]
    have hc5 : 0 ≤ r₀ + r₁ + 5 := by linarith
    rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hc5 _))
        (by positivity)),
      ← ENNReal.ofReal_mul (hB N).le, hpow]
    congr 1
    unfold s08FallbackBudget s08FbConst
    rw [← hJdef]
    field_simp [(hB N).ne']
  · -- attachment of one arm
    have hm0 : r₀ ≤ s08FbMid r₀ r₁ := by unfold s08FbMid; linarith
    have hm1 : s08FbMid r₀ r₁ ≤ r₁ := by unfold s08FbMid; linarith
    obtain ⟨t, ht, hPt⟩ := exists_mid_point hP hP0 hP1 hm0 hm1 (by unfold s08FbMid; linarith)
    obtain ⟨v, hv, hseg, hcost⟩ := hatt (P t) hPt
    refine ⟨t, ht, v, hG ▸ hv, hseg, hcost.trans ?_⟩
    -- the arm is long: `e^{ξ I} (r₁ - r₀) ≤ len_D(P)`
    have hlow : ENNReal.ofReal (Real.exp (ξ * I) * (r₁ - r₀)) ≤ D.len P 0 1 :=
      s08_terminal_lower_charge hd0 D f.continuous hDlow (c := 0) hr₀.le hr
        (fun z hz => mul_le_mul_of_nonneg_left (hfI z hz) hξ.le) zero_le_one hP0 hP1
    set C : ℝ := 3 / 2 * Real.sqrt d with hC
    have hC0 : 0 ≤ C := by positivity
    have hdiff : 0 < r₁ - r₀ := by linarith
    have hkey := fallback_attachment_le (N := N) (L := L) (J₀ := J₀) (b := b) (ξ := ξ) (S := S)
      (I := I) (C := C) (w := r₁ - r₀) (upper := C * h * Real.exp (ξ * S))
      (old := Real.exp (ξ * I) * (r₁ - r₀)) hC0 hdiff (le_of_eq (by rw [hh_def, hJdef]))
      (le_of_eq (by ring))
    have hE : Real.exp (-((N : ℝ) + J₀ + b * L) * Real.log 2) ≤ (2 : ℝ) ^ (-(b * (L : ℝ))) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply Real.exp_le_exp.mpr
      have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
      nlinarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg _, show (0 : ℝ) ≤ J₀ from Nat.cast_nonneg _]
    calc ENNReal.ofReal (Real.exp (ξ * S)) * ENNReal.ofReal (Real.sqrt d * ((1 + 1 / 2) * h))
        = ENNReal.ofReal (C * h * Real.exp (ξ * S)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
          congr 1; rw [hC]; ring
      _ ≤ ENNReal.ofReal (C / (r₁ - r₀) * Real.exp (-((N : ℝ) + J₀ + b * L) * Real.log 2) *
            (Real.exp (ξ * I) * (r₁ - r₀))) := ENNReal.ofReal_le_ofReal hkey
      _ = ENNReal.ofReal (C / (r₁ - r₀) * Real.exp (-((N : ℝ) + J₀ + b * L) * Real.log 2)) *
            ENNReal.ofReal (Real.exp (ξ * I) * (r₁ - r₀)) :=
          ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal (s08FbAttConst d r₀ r₁ * (2 : ℝ) ^ (-(b * (L : ℝ)))) * D.len P 0 1 := by
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hlow
          unfold s08FbAttConst
          rw [← hC]
          exact mul_le_mul_of_nonneg_left hE (by positivity)

/-! ### Packaging for the assembly (inputs `S08Fallback…Input` of `B_Inputs.lean`) -/

/-- The fallback core of the cutoff field at `(N, L, ω)`. -/
def s08FbCoreField {Ω : Type*} (r₀ r₁ : ℝ) (J₀ : ℕ) (b ξ : ℝ) (X : ℕ → Ω → C(Space d, ℝ))
    (N L : ℕ) (ω : Ω) : PolygonalTrace (Space d) :=
  s08FallbackCore r₀ r₁ (s08FbDepth r₀ r₁ N L J₀ b ξ (X N ω))

/-- The normalized fallback budget `F_{N,L}` of the cutoff field. -/
def s08FbBudgetField {Ω : Type*} (r₀ r₁ : ℝ) (J₀ : ℕ) (b ξ : ℝ) (B : ℕ → ℝ)
    (X : ℕ → Ω → C(Space d, ℝ)) (N L : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (s08FallbackBudget (s08FbConst d r₀ r₁) B d N L J₀ b ξ
    (sSup (X N ω '' s08FbBuffer r₀ r₁)) (sInf (X N ω '' s08FbBuffer r₀ r₁)))

/-- **SV-08.9 discharges the fallback inputs of SV-08.13.** For any working region `V` containing the
open test band, any arm notion whose arms are continuous on `[0,1]` from the inner cube to the outside
of the outer cube, and any cutoff metrics `D_N(ω) ≥ D_{X_N(ω)}` measuring arm length, the template
fallback (with no crossing requirement) satisfies `S08FallbackGraphInput` and the polygonal
`S08FallbackCoreInput`. -/
theorem s08_fallback_inputs (hd : 2 ≤ d) {Ω : Type*} {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁)
    {J₀ : ℕ} (hJ₀1 : rscale J₀ ≤ (r₁ - r₀) / 8) (hJ₀2 : rscale J₀ ≤ r₀ / 4)
    (hJ₀3 : rscale J₀ ≤ 1) {ξ b : ℝ} (hξ : 0 < ξ) (hb : 0 < b) (B : ℕ → ℝ) (hB : ∀ n, 0 < B n)
    (X : ℕ → Ω → C(Space d, ℝ)) (D : ℕ → Ω → ExtMetric (Space d))
    (hDlow : ∀ N ω x y, ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric ξ (X N ω) x y) ≤
      D N ω (x, y))
    (V : Set (Space d)) (hV : s08Band r₀ r₁ ⊆ V) (Arm : ℕ → Ω → (ℝ → Space d) → Prop)
    (hArm : ∀ N ω P, Arm N ω P → ContinuousOn P (Icc 0 1) ∧ P 0 ∈ cbox 0 r₀ ∧ P 1 ∉ obox 0 r₁) :
    S08FallbackGraphInput V (fun _ => True) (fun N ω x => ENNReal.ofReal (Real.exp (ξ * X N ω x)))
      B (s08FbCoreField r₀ r₁ J₀ b ξ X) (s08FbBudgetField r₀ r₁ J₀ b ξ B X) ∧
    S08FallbackCoreInput V (fun _ => True) Arm (fun N ω P => (D N ω).len P 0 1)
      (fun N ω x => ENNReal.ofReal (Real.exp (ξ * X N ω x))) B
      (s08FbCoreField r₀ r₁ J₀ b ξ X) (s08FbBudgetField r₀ r₁ J₀ b ξ B X) := by
  have hd0 : 0 < d := by omega
  have hCa : 0 < s08FbAttConst d r₀ r₁ := by
    unfold s08FbAttConst
    have : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd0)
    have : (0 : ℝ) < r₁ - r₀ := by linarith
    positivity
  refine ⟨fun N L _ ω => ?_, ⟨s08FbAttConst d r₀ r₁, b, hCa, hb, fun N L _ ω => ?_⟩⟩
  · obtain ⟨h1, h2, h3, -⟩ := s08_fallback_template hd hr₀ hr hJ₀1 hJ₀2 hJ₀3 hξ hb.le B hB N L
      (X N ω)
    exact ⟨h1.trans hV, h2, trivial, h3⟩
  · obtain ⟨h1, h2, h3, h4⟩ := s08_fallback_template hd hr₀ hr hJ₀1 hJ₀2 hJ₀3 hξ hb.le B hB N L
      (X N ω)
    refine ⟨h1.trans hV, h2, trivial, h3, fun P hP => ?_⟩
    obtain ⟨hPc, hP0, hP1⟩ := hArm N ω P hP
    obtain ⟨t, ht, v, hv, hseg, hcost⟩ := h4 (D N ω) (hDlow N ω) P hPc hP0 hP1
    refine ⟨segmentTrace (P t) v, (segmentTrace_trace_subset _ _).trans (hseg.trans hV),
      ⟨t, ht, v, hv, ?_, ?_⟩, (segmentTrace_mass_le _ _ _).trans hcost⟩
    · -- `segment ∪ {v}` is the segment (or `{v}` when `P t = v`)
      have : (segmentTrace (P t) v).trace ∪ {v} = segment ℝ (P t) v := by
        unfold segmentTrace
        split_ifs with h
        · rw [h, segment_same]; simp
        · rw [PolygonalTrace.trace_single]
          exact union_eq_left.mpr (singleton_subset_iff.mpr (right_mem_segment ℝ _ _))
      rw [this]
      exact (convex_segment _ _).isConnected ⟨_, left_mem_segment ℝ _ _⟩
    · unfold segmentTrace
      split_ifs with h
      · exact Or.inr h
      · rw [PolygonalTrace.trace_single]; exact Or.inl (left_mem_segment ℝ _ _)

/-- **SV-08.10 for the template fallback (moments), and SV-08.12 for it (Borel, local).** With the
§2 and §7 inputs used by the forward prover's `fallback_budget_moment`, the template fallback budget
satisfies `S08FallbackMomentInput`; the fallback core is a countably Borel function of the outcome
(it depends on it only through the Borel integer `J`), and it and the budget are identical on two
outcomes where the cutoff field agrees on the closed test band. -/
theorem s08_fallback_moments_borel (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (J₀ : ℕ) {ξ b : ℝ} (hξ : 0 < ξ) (hb : 0 ≤ b)
    {B Cn : ℕ → ℝ} {χ η : ℝ} (hB : ∀ n, 0 < B n) (hratio : S08EnvelopeRatiosInput B Cn χ η)
    (X : ℕ → Ω → C(Space d, ℝ)) (hX : ∀ N x, Measurable fun ω => X N ω x)
    (hsup : S08AbsoluteSupMomentInput μ X) :
    S08FallbackMomentInput μ (s08FbBudgetField r₀ r₁ J₀ b ξ B X) ∧
    (∀ N L, CountablyBorel (s08FbCoreField (d := d) r₀ r₁ J₀ b ξ X N L)) ∧
    ∀ N L ω ω', (∀ x ∈ s08FbBuffer (d := d) r₀ r₁, X N ω x = X N ω' x) →
      s08FbCoreField r₀ r₁ J₀ b ξ X N L ω = s08FbCoreField r₀ r₁ J₀ b ξ X N L ω' ∧
      s08FbBudgetField r₀ r₁ J₀ b ξ B X N L ω = s08FbBudgetField r₀ r₁ J₀ b ξ B X N L ω' := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : 0 < d := by omega
  have hKc : IsCompact (s08FbBuffer (d := d) r₀ r₁) := isCompact_s08FbBuffer r₀ r₁
  have hSm : ∀ N, Measurable fun ω => sSup (X N ω '' s08FbBuffer (d := d) r₀ r₁) :=
    fun N => measurable_sSup_image hKc (hX N)
  have hIm : ∀ N, Measurable fun ω => sInf (X N ω '' s08FbBuffer (d := d) r₀ r₁) :=
    fun N => measurable_sInf_image hKc (hX N)
  have hJm : ∀ N L, Measurable fun ω => s08FbDepth (d := d) r₀ r₁ N L J₀ b ξ (X N ω) := by
    intro N L
    unfold s08FbDepth armFallbackDepth
    have : Measurable fun ω => ⌈b * L + ξ * (sSup (X N ω '' s08FbBuffer (d := d) r₀ r₁) -
        sInf (X N ω '' s08FbBuffer (d := d) r₀ r₁)) / Real.log 2⌉₊ :=
      (measurable_const.add ((measurable_const.mul ((hSm N).sub (hIm N))).div_const _)).nat_ceil
    exact (measurable_const.add this).add_const _
  have hc5 : 0 ≤ r₀ + r₁ + 5 := by linarith
  have hCf0 : 0 ≤ s08FbConst d r₀ r₁ := by
    unfold s08FbConst; exact mul_nonneg (by positivity) (pow_nonneg hc5 _)
  refine ⟨⟨fun N L => ?_, fun r hr' => ?_⟩, fun N L => ?_, fun N L ω ω' hagree => ?_⟩
  · -- measurability of `F_{N,L}`
    unfold s08FbBudgetField s08FallbackBudget
    refine ENNReal.measurable_ofReal.comp ?_
    have h2 : Measurable fun ω => (2 : ℝ) ^ ((d - 1) * armFallbackDepth N L J₀ b ξ
        (sSup (X N ω '' s08FbBuffer (d := d) r₀ r₁)) (sInf (X N ω '' s08FbBuffer (d := d) r₀ r₁))) :=
      (measurable_from_nat (f := fun n : ℕ => (2 : ℝ) ^ ((d - 1) * n))).comp (hJm N L)
    exact (measurable_const.mul h2).mul (Real.measurable_exp.comp (measurable_const.mul (hSm N)))
  · -- moments
    obtain ⟨A, hA, hmom⟩ := fallback_budget_moment hd1 μ X hsup hratio hB
      (Cf := s08FbConst d r₀ r₁) hCf0 hb hξ J₀ hKc
      (s08FbBuffer_nonempty hd0 hr hr₀.le) (R := r₁) (by linarith) (fun x hx => hx.1) (r / 2)
      (by linarith)
    refine ⟨A, hA.le, fun N L _ => ?_⟩
    have := hmom N L
    rwa [show 2 * (r / 2) = r by ring] at this
  · exact CountablyBorel.comp_nat (fun J => s08FallbackCore (d := d) r₀ r₁ J) (hJm N L)
  · obtain ⟨hS, hI⟩ := sSup_image_congr (K := s08FbBuffer (d := d) r₀ r₁) hagree
    refine ⟨?_, ?_⟩
    · unfold s08FbCoreField s08FbDepth; rw [hS, hI]
    · unfold s08FbBudgetField; rw [hS, hI]

end PositiveQMetric

#print axioms PositiveQMetric.s08_fallback_template
#print axioms PositiveQMetric.s08_fallback_inputs
#print axioms PositiveQMetric.s08_fallback_moments_borel
#print axioms PositiveQMetric.exists_mid_point
#print axioms PositiveQMetric.s08_fallback_mesh
