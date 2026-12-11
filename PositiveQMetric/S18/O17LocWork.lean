import PositiveQMetric.S18.O17LocDet
import PositiveQMetric.S18.O3C7
import PositiveQMetric.S18.C7Defs

/-!
# O17-Loc, locality: O17's shell-window event and the combined working predicate

* `o17loc_fiber`: on one conull set of fields (T18-WL's `t18wl_rule_good` and the constant Weyl
  scaling), for every label `(z, r)`, two fields whose recentred restrictions to O3C7's domain
  `o3c7V K z r = ann z (a_f r/2) ((√d b_f + 1) r)` (recentred on `∂B(z, r)`) agree have the same
  shell-window event `t18o17ShellWin (D h) C z r M₀`. Route: scale to the recentred metric
  (`o17loc_shellWin_scale`), the compact constraint `K_{z,r} = [r/4, 4r]` lies in the domain
  (`a_f < 1/2`, `8 ≤ b_f`), a finite union of basic opens between them (`t18wl_exists_FU`) carries
  equal internal distances (`t18wl_rule_good`), and the event transfers (`o17loc_shellWin_congr`).
* `o17loc_locality_of_meas`: `T18PDbWorkingLocality` at O3C7's `(a, b) = (a_f/128, 64(√d b_f + 1))` for the
  label predicate `t18o17ShellWin (D h) C z 64^{j+1} M₀`, given its null-measurability
  `O17LocShellWinNullMeas` (discharged in `O17Loc.lean` by `o17loc_shellWin_nullMeasurable`,
  `O17LocMeas.lean`; the unconditional form is `o17loc_locality`).
* `o17loc_locality_and`: the conjunction of two predicates local with the same `(a, b)` is local
  with that `(a, b)` (domain: the whole annulus `ann z (a 64^j) (b 64^j)`, recentring of the first;
  the second's recentring is recovered by the locality of sphere averages).
* `o17loc_work_locality_of_meas`: the combined predicate `t18WorkC7 ∧ t18o17ShellWin` is local with O3C7's
  `(a, b)` (from `o3c7_holds`), given the same hypothesis (unconditional form:
  `o17loc_work_locality`, `O17Loc.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory Filter Topology
open scoped _root_.ENNReal
open Assembly Interfaces HigherDimLQGMetric
open LQGMetric.MetricGeometry

/-! ## §1. The shell-window event in the recentred metric -/

/-- With the constant Weyl scaling, the shell-window event of `D h` is that of the recentred
`D (t18wlRec ρ w h)` (any recentring). -/
theorem o17loc_shellWin_rec_iff (p : Parameters) (D : Rule p) (h : Distribution p.d)
    (hAs : ∀ κ : ℝ, (D (addConst h κ)).toExtMetric =
      (D h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _))
    (ρ : ℝ) (w : Space p.d) (C : ℝ) (z : Space p.d) (r : ℝ) (M₀ : ℕ) :
    t18o17ShellWin (D h).toExtMetric C z r M₀ ↔
      t18o17ShellWin (D (t18wlRec ρ w h)).toExtMetric C z r M₀ := by
  set κ := sphereAvg h ρ w with hκ
  have e : (D (t18wlRec ρ w h)).toExtMetric =
      (D h).toExtMetric.scale (Real.exp (p.ξ.1 * -κ)) (Real.exp_pos _) := hAs (-κ)
  have hrec : ∀ x y, (D (t18wlRec ρ w h)).toExtMetric (x, y) =
      ENNReal.ofReal (Real.exp (p.ξ.1 * -κ)) * (D h).toExtMetric (x, y) := by
    intro x y
    rw [e]
    rfl
  constructor
  · exact o17loc_shellWin_scale (Real.exp_pos _) hrec
  · refine o17loc_shellWin_scale (κ := Real.exp (p.ξ.1 * κ)) (Real.exp_pos _) (fun x y => ?_)
    rw [hrec, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      show p.ξ.1 * κ + p.ξ.1 * -κ = 0 by ring, Real.exp_zero, ENNReal.ofReal_one, one_mul]

/-! ## §2. Fibre-constancy on O3C7's domain -/

/-- The label's capped constraint `[r/4, 4r]` lies in O3C7's domain. -/
theorem o17loc_capped_subset_V (K : T18C7Consts) {d : ℕ} (z : Space d) {r : ℝ} (hr : 0 < r) :
    cappedConstraint z r ⊆ (o3c7V K z r : Set (Space d)) := by
  have h := o3c7_cubAnn_subset_V K z (α := r / 4) (β := 4 * r) hr ?_ ?_
  · exact h
  · have := K.h_band.1; nlinarith
  · have := K.h_band.2.2.1; nlinarith

/-- **O17-Loc (1), fibre half, PROVED**: one conull set of good fields on which, for every label
`(z, r)` and every `C, M₀`, the shell-window event of `D h` is determined by the field restricted
to O3C7's domain `o3c7V K z r`, recentred on `∂B(z, r)`. -/
theorem o17loc_fiber (p : Parameters) {D : Rule p} (hDpre : PreStrong p D)
    (hBD : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric) (K : T18C7Consts) :
    ∃ Good : Distribution p.d → Prop, (∀ᵐ h ∂i11Law p, Good h) ∧
      ∀ (C : ℝ) (M₀ : ℕ) (z : Space p.d) (r : ℝ), 0 < r → ∀ h h', Good h → Good h' →
        e24Recentered (o3c7V K z r) z r h = e24Recentered (o3c7V K z r) z r h' →
        (t18o17ShellWin (D h).toExtMetric C z r M₀ ↔
          t18o17ShellWin (D h').toExtMetric C z r M₀) := by
  obtain ⟨GD, hGD, -, hfD⟩ := t18wl_rule_good p D hDpre hBD
  have hid := (i11_isNormalizedLGF_id p).1
  have hscale : ∀ᵐ h ∂i11Law p, ∀ κ : ℝ, (D (addConst h κ)).toExtMetric =
      (D h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _) := by
    filter_upwards [hDpre.weyl (i11Law p) id hid.isLGFPlusCont,
      hDpre.length (i11Law p) id hid.isLGFPlusCont] with h hW hL κ
    exact s18b2_addConst_eq_scale (fun g => (D g).toExtMetric) h (fun f x y => hW f x y) hL κ
  refine ⟨fun h => GD h ∧ ∀ κ : ℝ, (D (addConst h κ)).toExtMetric =
      (D h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _), hGD.and hscale, ?_⟩
  intro C M₀ z r hr h h' hg hg' hrec
  have hrec' : restrictTo (o3c7V K z r) (t18wlRec r z h) =
      restrictTo (o3c7V K z r) (t18wlRec r z h') := hrec
  obtain ⟨F, hKF, hFV⟩ := t18wl_exists_FU (t18o3_isCompact_cubAnn z (r / 4) (4 * r))
    (o3c7V K z r).isOpen (o17loc_capped_subset_V K z hr)
  have hs := hfD h h' hg.1 hg'.1 _ r z hrec' F hFV
  have hKF' : cappedConstraint z r ⊆ t18wlFU F := hKF
  rw [o17loc_shellWin_rec_iff p D h hg.2 r z C z r M₀,
    o17loc_shellWin_rec_iff p D h' hg'.2 r z C z r M₀]
  exact ⟨fun hW => o17loc_shellWin_congr hKF' hs hW, fun hW => o17loc_shellWin_congr hKF' hs.symm hW⟩

/-! ## §3. The locality statement -/

/-- **Named hypothesis (not proved here): the shell-window events at the labels are
null-measurable** for the law of the field. `t18o17ShellWin` quantifies over all pairs of
finite-length arms (actual curves, any parametrization) and asks actual connector curves; no
measurability of such events is in the libraries (the codes of `S14.ArmEvents` and the
universal measurability of S17's working event are for other events). -/
def O17LocShellWinNullMeas (p : Parameters) (D : Rule p) (C : ℝ) (M₀ : ℕ) : Prop :=
  ∀ (z : Space p.d) (j : ℤ),
    NullMeasurableSet {h | t18o17ShellWin (D h).toExtMetric C z ((64 : ℝ) ^ (j + 1)) M₀}
      (i11Law p)

/-- **O17-Loc (1), from `O17LocShellWinNullMeas`**: O17's shell-window event at the
label `(z, 64^{j+1})` is local in the form `T18PDbWorkingLocality` with O3C7's constants
`a = a_f/128`, `b = 64(√d b_f + 1)`, on O3C7's domain recentred on `∂B(z, 64^{j+1})`. -/
theorem o17loc_locality_of_meas (p : Parameters) {D : Rule p} (hDpre : PreStrong p D)
    (hBD : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric) (K : T18C7Consts)
    (C : ℝ) (M₀ : ℕ) (hmeas : O17LocShellWinNullMeas p D C M₀) :
    T18PDbWorkingLocality p (K.a_f / 128) (64 * (Real.sqrt p.d * K.b_f + 1))
      (fun h z j => t18o17ShellWin (D h).toExtMetric C z ((64 : ℝ) ^ (j + 1)) M₀) := by
  obtain ⟨Good, hGood, hfib⟩ := o17loc_fiber p hDpre hBD K
  have hd : 2 ≤ p.d := i11_two_le_dim p
  have hpos : ∀ j : ℤ, 0 < (64 : ℝ) ^ j := fun j => zpow_pos (by norm_num) j
  exact ⟨fun z j => o3c7V K z ((64 : ℝ) ^ (j + 1)), fun _ j => (64 : ℝ) ^ (j + 1), Good,
    hGood, fun z j => o3c7_V_subset_ann K z j, fun _ j => hpos (j + 1),
    fun z j => o3c7_sphere_subset_ann K z j (by omega), fun z j => hmeas z j,
    fun z j h h' hg hg' hrec => hfib C M₀ z _ (hpos (j + 1)) h h' hg hg' hrec⟩

/-- O17-Loc (1) for canonical rules (bounded balls from `0 < Q`). -/
theorem o17loc_locality_canonical_of_meas (p : Parameters) (hQ : 0 < Q p) {D : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (K : T18C7Consts) (C : ℝ) (M₀ : ℕ)
    (hmeas : O17LocShellWinNullMeas p D C M₀) :
    T18PDbWorkingLocality p (K.a_f / 128) (64 * (Real.sqrt p.d * K.b_f + 1))
      (fun h z j => t18o17ShellWin (D h).toExtMetric C z ((64 : ℝ) ^ (j + 1)) M₀) := by
  have hs := S11.t08vu_stdCappedInput hQ (s09_uniformEstimates_holds p hQ)
  have H := S01.s09_xferS11InputsA_holds p hQ hs
  exact o17loc_locality_of_meas p hDpre (I13CanonicalBoundedBallsInput_holdsA H D hD) K C M₀ hmeas

/-! ## §4. Conjunction of two local predicates -/

/-- Equal restrictions stay equal after adding the same constant. -/
theorem o17loc_restrictTo_addConst_congr {d : ℕ} {U : TopologicalSpace.Opens (Space d)}
    {g g' : Distribution d} (hg : restrictTo U g = restrictTo U g') (κ : ℝ) :
    restrictTo U (addConst g κ) = restrictTo U (addConst g' κ) := by
  ext φ
  rw [restrictTo_addConst_apply, restrictTo_addConst_apply, hg]

/-- **Locality is closed under conjunction at fixed `(a, b)`.** Domain: the whole annulus
`ann z (a 64^j) (b 64^j)`, recentred as the first predicate; the second predicate's recentring is
recovered on the conull set where sphere averages converge (sphere averages are local,
`t18wl_sphereAvg_congr`; `sphereAvg_addConst_of_tendsto`). -/
theorem o17loc_locality_and (p : Parameters) {a b : ℝ}
    {W₁ W₂ : Distribution p.d → Space p.d → ℤ → Prop}
    (h₁ : T18PDbWorkingLocality p a b W₁) (h₂ : T18PDbWorkingLocality p a b W₂) :
    T18PDbWorkingLocality p a b (fun h z j => W₁ h z j ∧ W₂ h z j) := by
  obtain ⟨V₁, ρ₁, G₁, hG₁, hV₁, hρ₁, hS₁, hN₁, hF₁⟩ := h₁
  obtain ⟨V₂, ρ₂, G₂, hG₂, hV₂, hρ₂, hS₂, hN₂, hF₂⟩ := h₂
  have hd : 2 ≤ p.d := i11_two_le_dim p
  have hd1 : 1 ≤ p.d := by omega
  have hid := (i11_isNormalizedLGF_id p).1
  obtain ⟨Y, -, -, hY⟩ := hid.exists_ae_tendsto_sphereAvgSeq hd
  let V : Space p.d → ℤ → TopologicalSpace.Opens (Space p.d) := fun z j =>
    ⟨ann z (a * (64 : ℝ) ^ j) (b * (64 : ℝ) ^ j), isOpen_ann z _ _⟩
  refine ⟨V, ρ₁, fun h => G₁ h ∧ G₂ h ∧
      (∀ r : ℝ, 0 < r → ∀ z, ∃ c, Tendsto (sphereAvgSeq h r z) atTop (𝓝 c)), ?_,
    fun z j => subset_rfl, hρ₁, hS₁, fun z j => (hN₁ z j).inter (hN₂ z j), ?_⟩
  · filter_upwards [hG₁, hG₂, hY] with h h1 h2 h3
    exact ⟨h1, h2, fun r hr z => ⟨_, h3 r hr z⟩⟩
  rintro z j h h' ⟨g1, g2, gc⟩ ⟨g1', g2', gc'⟩ hrec
  have hle₁ : V₁ z j ≤ V z j := hV₁ z j
  have hle₂ : V₂ z j ≤ V z j := hV₂ z j
  have hrec1 : e24Recentered (V₁ z j) z (ρ₁ z j) h = e24Recentered (V₁ z j) z (ρ₁ z j) h' :=
    restrictTo_eq_of_le hle₁ hrec
  -- the second recentring
  set g := addConst h (-sphereAvg h (ρ₁ z j) z) with hgdef
  set g' := addConst h' (-sphereAvg h' (ρ₁ z j) z) with hg'def
  have hrecV : restrictTo (V z j) g = restrictTo (V z j) g' := hrec
  have hSV : Metric.sphere z |ρ₂ z j| ⊆ (V z j : Set (Space p.d)) := by
    rw [abs_of_pos (hρ₂ z j)]
    exact hS₂ z j
  have havg : sphereAvg g (ρ₂ z j) z = sphereAvg g' (ρ₂ z j) z :=
    t18wl_sphereAvg_congr hrecV hSV
  have hshift : ∀ k : Distribution p.d,
      (∀ r : ℝ, 0 < r → ∀ z, ∃ c, Tendsto (sphereAvgSeq k r z) atTop (𝓝 c)) →
      addConst k (-sphereAvg k (ρ₂ z j) z) =
        addConst (addConst k (-sphereAvg k (ρ₁ z j) z))
          (-sphereAvg (addConst k (-sphereAvg k (ρ₁ z j) z)) (ρ₂ z j) z) := by
    intro k hk
    obtain ⟨c, hc⟩ := hk (ρ₂ z j) (hρ₂ z j) z
    rw [sphereAvg_addConst_of_tendsto hd1 hc, addConst_addConst]
    congr 1
    ring
  have hrec2 : e24Recentered (V₂ z j) z (ρ₂ z j) h = e24Recentered (V₂ z j) z (ρ₂ z j) h' := by
    show restrictTo (V₂ z j) (addConst h (-sphereAvg h (ρ₂ z j) z)) =
      restrictTo (V₂ z j) (addConst h' (-sphereAvg h' (ρ₂ z j) z))
    rw [hshift h gc, hshift h' gc', ← hgdef, ← hg'def, havg]
    exact o17loc_restrictTo_addConst_congr (restrictTo_eq_of_le hle₂ hrecV) _
  exact and_congr (hF₁ z j h h' g1 g1' hrec1) (hF₂ z j h h' g2 g2' hrec2)

/-! ## §5. The combined working predicate -/

/-- **The combined working predicate** at the label `(z, j)`, radius `64^{j+1}`: C7's
`t18WorkC7` and O17's shell-window event (constant `C`, window threshold `M₀`). -/
def o17locWork (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (aH aO : ℝ) (K : T18C7Consts)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (C : ℝ) (M₀ : ℕ) (h : Distribution p.d)
    (z : Space p.d) (j : ℤ) : Prop :=
  t18WorkC7 p D E c aH aO K Θ h z j ∧
    t18o17ShellWin (D h).toExtMetric C z ((64 : ℝ) ^ (j + 1)) M₀

/-- **O17-Loc (2), from `O17LocShellWinNullMeas`**: the combined predicate is local
with O3C7's `(a, b) = (a_f/128, 64(√d b_f + 1))` (O3C7's `o3c7_holds` and O17-Loc (1), joined
by `o17loc_locality_and`). -/
theorem o17loc_work_locality_of_meas (p : Parameters) (hQ : 0 < Q p) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (c : ℝ → ℝ) (aH aO : ℝ) (K : T18C7Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (hΘ : ∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f
      (Θ z J k).base.U (Θ z J k).base.c1)
    (C : ℝ) (M₀ : ℕ) (hmeas : O17LocShellWinNullMeas p D C M₀) :
    T18PDbWorkingLocality p (K.a_f / 128) (64 * (Real.sqrt p.d * K.b_f + 1))
      (fun h z j => o17locWork p D E c aH aO K Θ C M₀ h z j) :=
  o17loc_locality_and p (o3c7_holds p hQ hD hDpre hE hEpre c aH aO K Θ hΘ)
    (o17loc_locality_canonical_of_meas p hQ hD hDpre K C M₀ hmeas)

end PositiveQMetric

end

#print axioms PositiveQMetric.o17loc_shellWin_rec_iff
#print axioms PositiveQMetric.o17loc_capped_subset_V
#print axioms PositiveQMetric.o17loc_fiber
#print axioms PositiveQMetric.o17loc_locality_of_meas
#print axioms PositiveQMetric.o17loc_locality_canonical_of_meas
#print axioms PositiveQMetric.o17loc_restrictTo_addConst_congr
#print axioms PositiveQMetric.o17loc_locality_and
#print axioms PositiveQMetric.o17loc_work_locality_of_meas
