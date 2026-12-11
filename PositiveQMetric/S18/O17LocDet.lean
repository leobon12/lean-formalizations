import PositiveQMetric.S18.O17C6OccDet
import PositiveQMetric.Prelim.E24InternalTransfer
import PositiveQMetric.S18.T18PDc3aShell

/-!
# O17-Loc, deterministic half: the shell-window event is a function of the internal metric

O17's local sub-event `t18o17ShellWin A C z r M₀` (`S18/O17C6OccDet.lean:68`) asks all-arm annuli
`S15.AllArmAnnulus A hole outer univ (cappedConstraint z r) C` whose arms and connectors are
constrained to the closed cubical annulus `K_{z,r} = {r/4 ≤ |· − z|_∞ ≤ 4r}`. This file proves,
for one realization:

* `o17loc_continuousOn_transfer`: if `A` and `A'` have the same internal distances on `V`, a
  finite-length `A`-continuous curve in `V` is `A'`-continuous (length parametrization, which is
  unit speed hence `1`-Lipschitz for `A'` by E-24's `e24_lipschitz_of_unitSpeed`, composed with the
  continuous length function `σ`);
* `o17loc_allArm_congr`: an all-arm annulus with constraint `K ⊆ V` transfers from `A` to `A'`
  (arms, lengths and connectors all transfer; the hole and the outer region need not lie in `V`);
* `o17loc_shellWin_congr`: hence `t18o17ShellWin` transfers whenever `K_{z,r} ⊆ V`;
* `o17loc_shellWin_scale`: the event is invariant under multiplying the metric by a positive
  constant (`t18pdc3aSh_allArm_transport` along the identity), so it may be read in the
  recentred metric.
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory
open scoped _root_.ENNReal
open LQGMetric.MetricGeometry

section Transfer

variable {α : Type*}

/-- **Continuity transfers along equal internal distances**: a curve in `V` of finite `A`-length
that is `A`-continuous is `A'`-continuous, when `A`, `A'` have the same internal distances on
`V`. -/
theorem o17loc_continuousOn_transfer {A A' : ExtMetric α} {V : Set α}
    (h : E24SameInternal A A' V) {P : ℝ → α} {a b : ℝ} (hab : a ≤ b)
    (hP : ContinuousOn (A.pt ∘ P) (Icc a b)) (hfin : A.len P a b ≠ ∞)
    (hV : MapsTo P (Icc a b) V) : ContinuousOn (A'.pt ∘ P) (Icc a b) := by
  have hfin' : curveLength (A.pt ∘ P) a b ≠ ∞ := hfin
  have himg := variationOnFromTo_image_Icc hab hP hfin'
  have hGu := hasUnitSpeedOn_lengthParam hab hP hfin'
  have hGlip := lipschitzOnWith_lengthParam hab hP hfin'
  have hP'V : MapsTo (fun u => A.val (lengthParam (A.pt ∘ P) a b u))
      (Icc 0 (curveLength (A.pt ∘ P) a b).toReal) V := by
    intro u hu
    rw [← himg] at hu
    obtain ⟨t, ht, rfl⟩ := hu
    show A.val (lengthParam (A.pt ∘ P) a b (variationOnFromTo (A.pt ∘ P) (Icc a b) a t)) ∈ V
    rw [lengthParam_variationOnFromTo hfin' ht]
    exact hV ht
  have hlip' := e24_lipschitz_of_unitSpeed h (P := fun u => A.val (lengthParam (A.pt ∘ P) a b u))
    hGlip.continuousOn hGu hP'V
  have hbv : BoundedVariationOn (A.pt ∘ P) (Icc a b) := hfin'
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hσc : ContinuousOn (variationOnFromTo (A.pt ∘ P) (Icc a b) a) (Icc a b) := fun x hx =>
    (hbv.continuousWithinAt_variationOnFromTo_iff ha hx).2 (hP x hx)
  have hσmaps : MapsTo (variationOnFromTo (A.pt ∘ P) (Icc a b) a) (Icc a b)
      (Icc 0 (curveLength (A.pt ∘ P) a b).toReal) := by
    intro t ht
    rw [← himg]
    exact mem_image_of_mem _ ht
  have hcomp := hlip'.continuousOn.comp hσc hσmaps
  refine hcomp.congr fun t ht => ?_
  show A'.pt (P t) =
    A'.pt (A.val (lengthParam (A.pt ∘ P) a b (variationOnFromTo (A.pt ∘ P) (Icc a b) a t)))
  rw [lengthParam_variationOnFromTo hfin' ht]
  rfl

/-- **The all-arm property is a function of the internal metric on any set containing the
constraint.** -/
theorem o17loc_allArm_congr [TopologicalSpace α] {A A' : ExtMetric α}
    {V hole outer buffer K : Set α} (hKV : K ⊆ V) (h : E24SameInternal A A' V) {C : ℝ}
    (hA : S15.AllArmAnnulus A hole outer buffer K C) :
    S15.AllArmAnnulus A' hole outer buffer K C := by
  intro P Q a b c e hP hQ hPc hQc hPf hQf hPK hQK hPa hPb hQa hQb
  have hPV : MapsTo P (Icc a b) V := fun t ht => hKV (hPK ht)
  have hQV : MapsTo Q (Icc c e) V := fun t ht => hKV (hQK ht)
  have hPA : ContinuousOn (A.pt ∘ P) (Icc a b) :=
    o17loc_continuousOn_transfer h.symm hP.1 hP.2 hPf.ne hPV
  have hQA : ContinuousOn (A.pt ∘ Q) (Icc c e) :=
    o17loc_continuousOn_transfer h.symm hQ.1 hQ.2 hQf.ne hQV
  have hlenP : A'.len P a b = A.len P a b := e24_curveLength_eq h hPA hP.2 hPV
  have hlenQ : A'.len Q c e = A.len Q c e := e24_curveLength_eq h hQA hQ.2 hQV
  have hPf' : A.len P a b < ∞ := by rw [← hlenP]; exact hPf
  have hQf' : A.len Q c e < ∞ := by rw [← hlenQ]; exact hQf
  obtain ⟨u, hu, v, hv, γ, s, t, hγ, hγK, h1, h2, h3⟩ :=
    hA P Q a b c e ⟨hP.1, hPA⟩ ⟨hQ.1, hQA⟩ hPc hQc hPf' hQf' hPK hQK hPa hPb hQa hQb
  have hγV : MapsTo γ (Icc s t) V := fun τ hτ => hKV (hγK hτ).2
  have hγfin : A.len γ s t ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨hPf'.ne, hQf'.ne⟩)) h3
  have hγA' : ContinuousOn (A'.pt ∘ γ) (Icc s t) :=
    o17loc_continuousOn_transfer h hγ.1 hγ.2 hγfin hγV
  have hlenγ : A'.len γ s t = A.len γ s t := e24_curveLength_eq h hγ.2 hγA' hγV
  refine ⟨u, hu, v, hv, γ, s, t, ⟨hγ.1, hγA'⟩, hγK, h1, h2, ?_⟩
  rw [hlenγ, hlenP, hlenQ]
  exact h3

end Transfer

section ShellWin

variable {d : ℕ}

open Classical in
/-- **O17's shell-window event transfers along equal internal distances on any set containing
the label's capped constraint `K_{z,r} = {r/4 ≤ |· − z|_∞ ≤ 4r}`.** -/
theorem o17loc_shellWin_congr {A A' : ExtMetric (Space d)} {V : Set (Space d)} {z : Space d}
    {r : ℝ} (hKV : cappedConstraint z r ⊆ V) (h : E24SameInternal A A' V) {C : ℝ} {M₀ : ℕ}
    (hW : t18o17ShellWin A C z r M₀) : t18o17ShellWin A' C z r M₀ := by
  intro x hx1 hx2 M hM
  refine (hW x hx1 hx2 M hM).trans (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_))
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, o17loc_allArm_congr hKV h hi.2⟩

open Classical in
/-- **O17's shell-window event is invariant under positive constant multiples of the
metric.** -/
theorem o17loc_shellWin_scale {A B : ExtMetric (Space d)} {κ : ℝ} (hκ : 0 < κ)
    (hAB : ∀ x y : Space d, A (x, y) = ENNReal.ofReal κ * B (x, y)) {C : ℝ} {z : Space d}
    {r : ℝ} {M₀ : ℕ} (hW : t18o17ShellWin B C z r M₀) : t18o17ShellWin A C z r M₀ := by
  intro x hx1 hx2 M hM
  refine (hW x hx1 hx2 M hM).trans (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_))
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, t18pdc3aSh_allArm_transport A B (Homeomorph.refl _) hκ (fun x y => hAB x y)
    (fun _ hx => hx) (fun _ hx => hx) (fun _ hx => hx) (fun _ => Iff.rfl) hi.2⟩

end ShellWin

end PositiveQMetric

end

#print axioms PositiveQMetric.o17loc_continuousOn_transfer
#print axioms PositiveQMetric.o17loc_allArm_congr
#print axioms PositiveQMetric.o17loc_shellWin_congr
#print axioms PositiveQMetric.o17loc_shellWin_scale
