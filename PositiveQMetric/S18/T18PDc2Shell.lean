import PositiveQMetric.S18.PathInsertField

/-!
# T18-PDc2: what the repaired survivor core's `heligP` forces on the label's own middle shell

The repaired core `S18SurvivorLabelCoreRWSPc` (`S18/PathInsertCores.lean`, PR-SV-18 round 7) asks,
through `hinsE` and `heligP`, the insertion bound `< aI/2` between **every** two points
`Pc τ, Pc τ'` of the common path at interior times with both points in the contact ball
`s18CBall (z i) (gm · rad i)`. The core itself supplies a visit `Pc (τ₀ i)` within `rad i / 2` of
`z i` (`hvisit`), the middle-shell lower crossing `m i` (`hlow`), `aI i ≤ m i` (`hmcharge`) and
`0 < a q S ≤ m i` (`hmLB`). Pairing the deep visit with the first later time at which the path
reaches the outer sphere `ρ = 2 rad i` (still inside the contact ball, since `gm ≥ 2`), every
insertion route must cross the label's own middle shell, whose `D_h`-crossing costs `≥ m i`.

* `t18pdc2_weightedDistOn_shell_ge`: weight `≥ ω₀ ≥ 0` on the closed shell
  `{r ≤ ρ(· − z) ≤ 2r}` and the shell lower crossing `m` give `ω₀ · m ≤` the weighted internal
  distance (in any region) from a point with `ρ ≤ r` to a point with `ρ ≥ 2r`, for every extended
  metric whose identity map to `ℝ^d` is continuous.
* `t18pdc2_core_shell`: at every repaired core (common path from `x` to `y`, metric topology
  finer than the Euclidean one), every label `i ∈ S0` with `f_i ≤ F₀` on its own
  middle shell has `log 2 < ξ F₀`: **its own bump must be large on its own charge shell.**
* `t18pdc2_core_shell_good`: the same at a good realization with a selector, the hypotheses of the
  record's `hlabCR` (`s18GoodField`, the selector relation); the path facts come from the core's
  own `hθL` (positive common length).
* `t18pdc2_core_false_of_untouched`: **no repaired core has a label whose bump is `≤ 0` on its own
  middle shell** (the paper's untouched crossing charge, text lines 4419–4420 and 4475; blueprint
  SV-18.13/SV-18.18 "untouched confined shell").
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- **The weighted crossing of a middle shell.** If the identity of `D` is continuous into `ℝ^d`,
the weight is `≥ ω₀ ≥ 0` on the closed shell `{r ≤ ρ(· − z) ≤ 2r}` and every pair of points on its
two spheres is at `D`-distance `≥ m`, then the weighted internal distance (in any region `U`)
from a point with `ρ(u − z) ≤ r` to a point with `ρ(v − z) ≥ 2r` is at least `ω₀ · m`. -/
theorem t18pdc2_weightedDistOn_shell_ge {d : ℕ} (D : ExtMetric (Space d))
    (hD : Continuous D.val) (w : Space d → ℝ) (U : Set (Space d)) {z : Space d} {r m ω₀ : ℝ}
    (hr : 0 < r) (hω : 0 ≤ ω₀)
    (hw : ∀ u, r ≤ cubicalRadius (u - z) → cubicalRadius (u - z) ≤ 2 * r → ω₀ ≤ w u)
    (hlow : MiddleShellLowerCrossing D z r m) {u v : Space d}
    (hu : cubicalRadius (u - z) ≤ r) (hv : 2 * r ≤ cubicalRadius (v - z)) :
    ENNReal.ofReal (ω₀ * m) ≤ D.weightedDistOn w U (u, v) := by
  unfold ExtMetric.weightedDistOn
  refine le_weylDistOn fun P hc h0 h1 _ => ?_
  -- the Euclidean radius along the path
  set g : ℝ → ℝ := fun t => cubicalRadius (D.val (P t) - z) with hgdef
  have hgc : ContinuousOn g (Icc 0 1) :=
    (s18_continuous_cubicalRadius_sub z).comp_continuousOn (hD.comp_continuousOn hc)
  have hg0 : g 0 ≤ r := by simp only [hgdef, h0]; exact hu
  have hg1 : 2 * r ≤ g 1 := by simp only [hgdef, h1]; exact hv
  -- first time at the outer sphere
  set A : Set ℝ := Icc (0 : ℝ) 1 ∩ g ⁻¹' Ici (2 * r) with hAdef
  have hAc : IsClosed A := hgc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := 2 * r))
  have hAne : A.Nonempty := ⟨1, ⟨⟨zero_le_one, le_rfl⟩, hg1⟩⟩
  have hAbdd : BddBelow A := ⟨0, fun t ht => ht.1.1⟩
  set t₂ := sInf A with ht₂def
  have ht₂A : t₂ ∈ A := hAc.csInf_mem hAne hAbdd
  have ht₂0 : 0 ≤ t₂ := ht₂A.1.1
  have ht₂1 : t₂ ≤ 1 := ht₂A.1.2
  have hbefore : ∀ t ∈ Icc (0 : ℝ) 1, t < t₂ → g t < 2 * r := by
    intro t ht htt
    by_contra hge
    push Not at hge
    exact absurd (csInf_le hAbdd ⟨ht, hge⟩) (not_le.mpr htt)
  have hgt₂ : g t₂ = 2 * r := by
    have hsub : Icc (0 : ℝ) t₂ ⊆ Icc 0 1 := Icc_subset_Icc le_rfl ht₂1
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc ht₂0 (hgc.mono hsub)
      ⟨hg0.trans (by linarith), ht₂A.2⟩
    have hsA : s ∈ A := ⟨hsub hs, Set.mem_Ici.mpr hgs.ge⟩
    have hst : t₂ ≤ s := csInf_le hAbdd hsA
    have : s = t₂ := le_antisymm hs.2 hst
    rw [← this, hgs]
  -- last time at the inner sphere before `t₂`
  set B : Set ℝ := Icc (0 : ℝ) t₂ ∩ g ⁻¹' Iic r with hBdef
  have hBc : IsClosed B :=
    (hgc.mono (Icc_subset_Icc le_rfl ht₂1)).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := r))
  have hBne : B.Nonempty := ⟨0, ⟨⟨le_rfl, ht₂0⟩, hg0⟩⟩
  have hBbdd : BddAbove B := ⟨t₂, fun t ht => ht.1.2⟩
  set t₁ := sSup B with ht₁def
  have ht₁B : t₁ ∈ B := hBc.csSup_mem hBne hBbdd
  have ht₁0 : 0 ≤ t₁ := ht₁B.1.1
  have ht₁₂ : t₁ ≤ t₂ := ht₁B.1.2
  have hafter : ∀ t ∈ Icc (0 : ℝ) t₂, t₁ < t → r < g t := by
    intro t ht htt
    by_contra hle
    push Not at hle
    exact absurd (le_csSup hBbdd ⟨ht, hle⟩) (not_le.mpr htt)
  have hgt₁ : g t₁ = r := by
    have hsub : Icc t₁ t₂ ⊆ Icc 0 1 := Icc_subset_Icc ht₁0 ht₂1
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc ht₁₂ (hgc.mono hsub)
      ⟨ht₁B.2, by rw [hgt₂]; linarith⟩
    have hsB : s ∈ B := ⟨⟨ht₁0.trans hs.1, hs.2⟩, Set.mem_Iic.mpr hgs.le⟩
    have hst : s ≤ t₁ := le_csSup hBbdd hsB
    have : s = t₁ := le_antisymm hst hs.1
    rw [← this, hgs]
  -- on `[t₁, t₂]` the path stays in the closed shell
  have hshell : ∀ s ∈ Icc t₁ t₂, ω₀ ≤ (w ∘ D.val) (P s) := by
    intro s hs
    apply hw
    · rcases hs.1.eq_or_lt with h | h
      · rw [← h]; exact hgt₁.ge
      · exact (hafter s ⟨ht₁0.trans hs.1, hs.2⟩ h).le
    · rcases hs.2.eq_or_lt with h | h
      · rw [h]; exact hgt₂.le
      · exact (hbefore s ⟨ht₁0.trans hs.1, hs.2.trans ht₂1⟩ h).le
  have hcross : ENNReal.ofReal m ≤ edist (P t₁) (P t₂) := hlow _ _ hgt₁ hgt₂
  calc ENNReal.ofReal (ω₀ * m) = ENNReal.ofReal ω₀ * ENNReal.ofReal m := ENNReal.ofReal_mul hω
    _ ≤ ENNReal.ofReal ω₀ * edist (P t₁) (P t₂) := mul_le_mul' le_rfl hcross
    _ ≤ ENNReal.ofReal ω₀ * LQGMetric.MetricGeometry.curveLength P t₁ t₂ :=
        mul_le_mul' le_rfl (LQGMetric.MetricGeometry.edist_le_curveLength P ht₁₂)
    _ ≤ HigherDimLQGMetric.weightedLength (w ∘ D.val) P t₁ t₂ :=
        ofReal_mul_curveLength_le_weightedLength ht₁₂ hshell
    _ ≤ HigherDimLQGMetric.weightedLength (w ∘ D.val) P 0 1 := weightedLength_mono_interval ht₁0 ht₁₂ ht₂1

section Core

variable {p : Parameters} {Dr Er : Rule p} {α : Type*} [DecidableEq α]
    {h : Distribution p.d} {R : ℝ} {k r : ℕ} {q : ℝ} {f : α → Space p.d → ℝ}
    {Sel : Distribution p.d → C(unitInterval, Space p.d)}
    {x y : cappedConstraint (0 : Space p.d) R} {Fof : Finset α → C(Space p.d, ℝ)} {c : ℝ → ℝ}
    {θ : ℝ} {U : α → Set (Space p.d)} {b c1 κ C' δ' : ℝ}

/-- The common path is continuous (it is `Sel(pin h)` reparametrized linearly). -/
theorem t18pdc2_commonPath_continuous (Dr : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) (K : Set (Space p.d)) (x y : K)
    (h : Distribution p.d) : Continuous (s18CommonUnitPath Dr Sel K x y h) :=
  ((ContinuousMap.IccExtendCM (Sel (s18Pin h))).continuous).comp
    (continuous_id.div_const (s18CommonLength Dr K x y h))

open Classical in
/-- **The repaired core forces every label's bump to be large on its own middle shell.** At a
repaired survivor core whose common path runs from `x` to `y`, in a metric
whose identity map to `ℝ^d` is continuous: if `f_i ≤ F₀` on the closed middle shell
`{rad_i ≤ ρ(· − z_i) ≤ 2 rad_i}` of a label `i ∈ S0`, then `log 2 < ξ F₀`. The insertion pair is
the deep visit `τ₀ i` and the first later time at the outer sphere; both are interior times in the
contact ball, so `heligP` makes them eligible. -/
theorem t18pdc2_core_shell
    (L : S18SurvivorLabelCoreRWSPc p Dr Er h R k r q f Sel x y Fof c θ U b c1 κ C' δ')
    (hD : Continuous (Dr h).toExtMetric.val)
    (hP0 : s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h 0 = x)
    (hPL : s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h
      (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h) = y)
    {i : α} (hi : i ∈ L.S0) {F₀ : ℝ}
    (hF₀ : ∀ w, L.rad i ≤ cubicalRadius (w - L.z i) → cubicalRadius (w - L.z i) ≤ 2 * L.rad i →
      f i w ≤ F₀) :
    Real.log 2 < L.ξ * F₀ := by
  set P := s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h with hPdef
  set Lc := s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h with hLcdef
  have hPc : Continuous P := t18pdc2_commonPath_continuous Dr Sel _ x y h
  set g : ℝ → ℝ := fun t => cubicalRadius (P t - L.z i) with hgdef
  have hgc : Continuous g := (s18_continuous_cubicalRadius_sub (L.z i)).comp hPc
  have hrad : 0 < L.rad i := L.hrad i hi
  have hgm : 2 ≤ L.gm := L.hgm
  have hgmr : 2 * L.rad i ≤ L.gm * L.rad i := mul_le_mul_of_nonneg_right hgm hrad.le
  -- the deep visit
  set τ₀ := L.τ₀ i with hτ₀def
  have hτ₀ : τ₀ ∈ Icc 0 Lc := L.hτ₀ i hi
  have hv0 : g τ₀ < L.rad i / 2 := L.hvisit i hi
  have hx : L.gm * L.rad i < g 0 := by
    simp only [hgdef, hP0]; exact L.hxfar i hi
  have hy : max (L.gm * L.rad i) (3 * L.rad i) < g Lc := by
    simp only [hgdef, hPL]; exact L.hyfar i hi
  have hy3 : 3 * L.rad i < g Lc := lt_of_le_of_lt (le_max_right _ _) hy
  have hτ₀pos : 0 < τ₀ := by
    rcases hτ₀.1.eq_or_lt with h0 | h0
    · rw [← h0] at hv0; linarith
    · exact h0
  have hτ₀lt : τ₀ < Lc := by
    rcases hτ₀.2.eq_or_lt with h0 | h0
    · rw [h0] at hv0; linarith
    · exact h0
  -- the first later time at the outer sphere
  obtain ⟨τ₂, hτ₂, hgτ₂⟩ := intermediate_value_Icc hτ₀.2 hgc.continuousOn
    (show 2 * L.rad i ∈ Icc (g τ₀) (g Lc) from ⟨by linarith, by linarith⟩)
  have hτ₂ne0 : τ₂ ≠ τ₀ := by
    intro he; rw [he] at hgτ₂; linarith
  have hτ₂neL : τ₂ ≠ Lc := by
    intro he; rw [he] at hgτ₂; linarith
  have hτ₂I : τ₂ ∈ Ioo 0 Lc :=
    ⟨hτ₀pos.trans (lt_of_le_of_ne hτ₂.1 (Ne.symm hτ₂ne0)), lt_of_le_of_ne hτ₂.2 hτ₂neL⟩
  have hτ₀I : τ₀ ∈ Ioo 0 Lc := ⟨hτ₀pos, hτ₀lt⟩
  have hb0 : P τ₀ ∈ s18CBall (L.z i) (L.gm * L.rad i) := by
    show cubicalRadius (P τ₀ - L.z i) ≤ L.gm * L.rad i
    have : g τ₀ = cubicalRadius (P τ₀ - L.z i) := rfl
    linarith
  have hb2 : P τ₂ ∈ s18CBall (L.z i) (L.gm * L.rad i) := by
    show cubicalRadius (P τ₂ - L.z i) ≤ L.gm * L.rad i
    have : g τ₂ = cubicalRadius (P τ₂ - L.z i) := rfl
    linarith
  -- the insertion bound from `heligP` and `hinsE`
  have hins := L.hinsE i hi _ _ (L.heligP i hi τ₀ hτ₀I τ₂ hτ₂I hb0 hb2)
  -- the shell lower bound
  have hξ : 0 ≤ L.ξ := L.hξ
  have hlow := t18pdc2_weightedDistOn_shell_ge (Dr h).toExtMetric hD
    (fun z' => Real.exp (-L.ξ * f i z')) (s18CBall (L.z i) (L.wm * L.rad i)) hrad
    (Real.exp_pos (-(L.ξ * F₀))).le
    (fun u hu1 hu2 => by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left (hF₀ u hu1 hu2) hξ
      linarith)
    (L.hlow i hi) (u := P τ₀) (v := P τ₂)
    (by have : g τ₀ = cubicalRadius (P τ₀ - L.z i) := rfl; linarith)
    (by have : g τ₂ = cubicalRadius (P τ₂ - L.z i) := rfl; linarith)
  have hlt := (ENNReal.ofReal_lt_ofReal_iff'.mp (lt_of_le_of_lt hlow hins)).1
  -- the charge and the lower crossing
  have hm : 0 < L.m i := by
    have h1 := L.hmLB i hi
    have h2 : 0 < L.a * q * L.S := mul_pos (mul_pos L.ha L.hq) L.hS
    linarith
  have hmc : L.aI i ≤ L.m i := L.hmcharge i hi
  have hexp : Real.exp (-(L.ξ * F₀)) < 1 / 2 := by
    by_contra hge
    push Not at hge
    have : L.m i / 2 ≤ Real.exp (-(L.ξ * F₀)) * L.m i := by nlinarith
    linarith
  have hexp' : Real.exp (-(L.ξ * F₀)) < Real.exp (-Real.log 2) := by
    rw [Real.exp_neg (Real.log 2), Real.exp_log two_pos]
    simpa [one_div] using hexp
  have := Real.exp_lt_exp.mp hexp'
  linarith

/-- The path facts used by `t18pdc2_core_shell` hold at every repaired core at a good realization
with a selector: the core's own `hθL` makes the common length positive (so `x ≠ y` and the
constrained distance is finite), and the selected geodesic runs from `x` to `y`. -/
theorem t18pdc2_core_pathFacts
    (L : S18SurvivorLabelCoreRWSPc p Dr Er h R k r q f Sel x y Fof c θ U b c1 κ C' δ')
    (hg : h ∈ s18GoodField p Dr)
    (hSelRel : ∀ g, (∃ P', (g, P') ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed Dr (cappedConstraint (0 : Space p.d) R) x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed Dr (cappedConstraint (0 : Space p.d) R) x y)) :
    0 < s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h ∧
      s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h 0 = x ∧
      s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h
        (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h) = y := by
  have hKc : IsCompact (cappedConstraint (0 : Space p.d) R) := isCompact_cappedConstraint _ _
  -- positive common length from `hθL`
  have hθpos : 0 < θ * i11RawUnit p c R 0 h := by
    rw [L.hθ, ← L.hSu]
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast L.hk
    have : 0 < L.a / 2 * k * q := mul_pos (mul_pos (half_pos L.ha) (by linarith)) L.hq
    exact mul_pos this L.hS
  have hL : 0 < s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h :=
    lt_of_lt_of_le hθpos L.hθL
  have hfin0 : (Dr h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    have : s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h = 0 := by
      rw [s18CommonLength, htop, ENNReal.toReal_top]
    linarith
  have hxy : (x : Space p.d) ≠ y := by
    intro he
    have hxy' : x = y := Subtype.ext he
    have h0 : (Dr h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) = 0 := by
      rw [hxy']; exact (Dr h).toExtMetric.internal_self _ y
    have : s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h = 0 := by
      rw [s18CommonLength, h0, ENNReal.toReal_zero]
    linarith
  obtain ⟨L', hL'pos, hIL, hγc, hγK, hγ0, hγ1, hspeed⟩ :=
    i11_commonPath_speed p Dr Sel hKc x y hxy hSelRel h (Real.exp_pos _) (s18_pin_eq p Dr hg)
      hfin0
  have hLL' : (L' : ℝ) = s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h := by
    rw [s18CommonLength, hIL, ENNReal.coe_toReal]
  obtain ⟨-, -, -, hP0, hPL⟩ :=
    s18_unitPath_of_geodesic (Dr h).toExtMetric x y _ hγc hγK hγ0 hγ1 hLL' hL hspeed hIL
      (s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h) (fun _ => rfl)
  exact ⟨hL, hP0, hPL⟩

open Classical in
/-- **`t18pdc2_core_shell` in the record's context**: at a good realization (`s18GoodField`, part of
`s18GoodSet`) with the selector relation (what `S18RecordSelector` gives at the menu pair), every
label of every repaired core has `log 2 < ξ · F₀` for every upper bound `F₀` of its own bump on
its own middle shell. -/
theorem t18pdc2_core_shell_good
    (L : S18SurvivorLabelCoreRWSPc p Dr Er h R k r q f Sel x y Fof c θ U b c1 κ C' δ')
    (hg : h ∈ s18GoodField p Dr)
    (hSelRel : ∀ g, (∃ P', (g, P') ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed Dr (cappedConstraint (0 : Space p.d) R) x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed Dr (cappedConstraint (0 : Space p.d) R) x y))
    {i : α} (hi : i ∈ L.S0) {F₀ : ℝ}
    (hF₀ : ∀ w, L.rad i ≤ cubicalRadius (w - L.z i) → cubicalRadius (w - L.z i) ≤ 2 * L.rad i →
      f i w ≤ F₀) :
    Real.log 2 < L.ξ * F₀ := by
  obtain ⟨-, hP0, hPL⟩ := t18pdc2_core_pathFacts L hg hSelRel
  exact t18pdc2_core_shell L hg.2.2 hP0 hPL hi hF₀

/-- A label `i` has an **untouched charge shell** when its own bump is `≤ 0` on its own closed
middle shell `{rad ≤ ρ(· − z) ≤ 2 rad}` (the paper's "untouched confined crossing charge"). -/
def T18PDc2UntouchedShell {d : ℕ} {β : Type*} (f : β → Space d → ℝ) (z : β → Space d)
    (rad : β → ℝ) (i : β) : Prop :=
  ∀ w, rad i ≤ cubicalRadius (w - z i) → cubicalRadius (w - z i) ≤ 2 * rad i → f i w ≤ 0

open Classical in
/-- **No repaired core has a label with an untouched charge shell** (at a good realization with a
selector). So `hlabCR` of `S18PairPredecessorDataRP` cannot be supplied by cores built from labels
whose crossing charge is untouched by their own bump, which is the paper's label geometry. -/
theorem t18pdc2_core_false_of_untouched
    (L : S18SurvivorLabelCoreRWSPc p Dr Er h R k r q f Sel x y Fof c θ U b c1 κ C' δ')
    (hg : h ∈ s18GoodField p Dr)
    (hSelRel : ∀ g, (∃ P', (g, P') ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed Dr (cappedConstraint (0 : Space p.d) R) x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed Dr (cappedConstraint (0 : Space p.d) R) x y))
    (hU : ∃ i ∈ L.S0, T18PDc2UntouchedShell f L.z L.rad i) : False := by
  obtain ⟨i, hi, hUi⟩ := hU
  have := t18pdc2_core_shell_good L hg hSelRel hi (F₀ := 0) hUi
  rw [mul_zero] at this
  exact absurd this (not_lt.mpr (Real.log_nonneg one_le_two))

end Core

end PositiveQMetric

end

#print axioms PositiveQMetric.t18pdc2_weightedDistOn_shell_ge
#print axioms PositiveQMetric.t18pdc2_commonPath_continuous
#print axioms PositiveQMetric.t18pdc2_core_shell
#print axioms PositiveQMetric.t18pdc2_core_pathFacts
#print axioms PositiveQMetric.t18pdc2_core_shell_good
#print axioms PositiveQMetric.t18pdc2_core_false_of_untouched
