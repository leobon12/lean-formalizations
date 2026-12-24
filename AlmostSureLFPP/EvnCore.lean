import AlmostSureLFPP.EvnFine
import AlmostSureLFPP.EvnTest
import AlmostSureLFPP.EvfCore
import AlmostSureLFPP.NogDet

/-!
# Step B1 (noise model), part 5: two states with the same fine fields

A state is a triple `(h,c,k)`: the field, its cutoff at depth `v`, its coarse field. `GoodS X`: on `X` the metric `D_h` is locally regular, satisfies the Weyl rule at `h`, and the internal metric of `D_{h-k}` on the region is a function of `h - k` on the region.
`core_det`: if `s, s₀` are good and have the same fine fields (`obs`), and the hypothesis of the test holds for `s₀` with weights bounded by `B + B'`, then the loosened test holds for `s`, when the constant `k(0)` is taken out.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (addFun ofCont restrictTo IsNormalizedLGF)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Evn
open Skel Evf
variable {d : ℕ}

/-- `(h, c, k)` -/
abbrev St (d : ℕ) : Type := Distribution d × C(Space d, ℝ) × C(Space d, ℝ)

/-- the metric of `h` is regular and satisfies the Weyl rule -/
structure GoodD (ψ : ℝ) (D : Distribution d → LSCMetric (Space d)) (h : Distribution d) : Prop where
  reg : IsLocallyRegular (D h).toExtMetric
  weyl : ∀ g : C(Space d, ℝ), (D (addFun h g)).toExtMetric = Lcz.W ψ (D h).toExtMetric g

/-- a set of good states -/
def GoodS (ψ : ℝ) (D : Distribution d → LSCMetric (Space d)) (X : Set (St d)) : Prop :=
  (∀ s ∈ X, GoodD ψ D s.1) ∧ ∀ s ∈ X, ∀ s' ∈ X, restrictTo (rgn d) (s.1 - ofCont s.2.2) = restrictTo (rgn d) (s'.1 - ofCont s'.2.2) →
    Ag (rgn d) (D (s.1 - ofCont s.2.2)).toExtMetric (D (s'.1 - ofCont s'.2.2)).toExtMetric

theorem ae_goodD {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hLQG : IsLQGMetric ψ q D) (hD : IsStrongExpMetric ψ q D) {Z : Type} [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν] {h : Z → Distribution d} (hh : IsNormalizedLGF h ν) :
    ∀ᵐ s ∂ν, GoodD ψ D (h s) := by
  filter_upwards [Nog.ae_regular ν hLQG hh, hD.weyl ν h (ST.isLGFPlusCont_of_normalized hh)] with s h1 h2
  exact ⟨h1, fun g => ExtMetric.ext fun ⟨x, y⟩ => (h2 g x y).trans (h1.weylMet_apply (continuous_expW ψ g) (expW_pos ψ g) (x, y)).symm⟩

theorem sub_eq_addFun (h : Distribution d) (k : C(Space d, ℝ)) : h - ofCont k = addFun h (-k) := fineBelow_eq_addFun h k

theorem exists_goodS {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hLQG : IsLQGMetric ψ q D) (hD : IsStrongExpMetric ψ q D) (ν : Measure (St d)) [IsProbabilityMeasure ν] (hh : IsNormalizedLGF (fun s : St d => s.1) ν) :
    ∃ X : Set (St d), MeasurableSet X ∧ ν Xᶜ = 0 ∧ GoodS ψ D X := by
  have hη : HigherDimLQGMetric.IsLGFPlusCont (fun s : St d => s.1 - ofCont s.2.2) ν := by
    simp only [sub_eq_addFun]
    exact (ST.isLGFPlusCont_of_normalized hh).addFun (ContinuousMap.measurable_iff_eval.2 fun x => ((ContinuousMap.measurable_iff_eval.1 (measurable_snd.comp measurable_snd)) x).neg)
  obtain ⟨F, -, hF⟩ := hD.locality ν _ hη (rgn d)
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 ((ae_goodD hLQG hD ν hh).and hF))
  have key : ∀ s ∈ Nᶜ, GoodD ψ D s.1 ∧ ∀ p : rgn d × rgn d, (D (s.1 - ofCont s.2.2)).toExtMetric.internal (rgn d) p = F (restrictTo (rgn d) (s.1 - ofCont s.2.2)) p := fun s hs => by
    by_contra h0; exact hs (hN h0)
  refine ⟨Nᶜ, hNm.compl, by rwa [compl_compl], fun s hs => (key s hs).1, fun s hs s' hs' he => ag_of_mem fun x hx y hy => ?_⟩
  have h1 := (key s hs).2 (⟨x, hx⟩, ⟨y, hy⟩)
  have h2 := (key s' hs').2 (⟨x, hx⟩, ⟨y, hy⟩)
  rw [he, ← h2] at h1
  exact h1

/-! ### The weights -/

theorem wgt_sub {B B' : ℝ} {g g' : C(Space d, ℝ)} (h : g ∈ Wgt d B) (h' : g' ∈ Wgt d B') : g - g' ∈ Wgt d (B + B') :=
  ⟨fun x hx => (abs_sub _ _).trans (add_le_add (h.1 x hx) (h'.1 x hx)), fun x hx y hy => by
    have e : (g - g') x - (g - g') y = (g x - g y) - (g' x - g' y) := by simp only [ContinuousMap.sub_apply]; ring
    rw [e, add_mul]
    exact (abs_sub _ _).trans (add_le_add (h.2 x hx y hy) (h'.2 x hx y hy))⟩

theorem shell_80 {x y : Space d} (hx : x ∈ Evf.shell d) (hy : ‖y - x‖ ≤ 1 / 64) : y ∈ cbox (0 : Space d) 80 := fun i => by
  have h1 : |x i - (0 : Space d) i| < 79 := hx.1 i
  have h2 := (coord_le (y - x) i).trans hy
  rw [PiLp.sub_apply] at h2
  have h3 := abs_add_le (y i - x i) (x i - (0 : Space d) i)
  rw [sub_add_sub_cancel] at h3
  linarith

/-- **The deterministic core.** -/
theorem core_det [Nonempty (Evf.shell d)] {ψ B B' δ ρ₀ α v : ℝ} (hψ : 0 < ψ) (hB : 0 ≤ B) (hB' : 0 ≤ B') (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) {D : Distribution d → LSCMetric (Space d)} {X : Set (St d)} (hX : GoodS ψ D X)
    {o : Option (Mollifier d)} (ho : Sp o ρ₀) {ε : Scale} (hρ : max ρ₀ 0 * ε.1 ≤ 1 / 64) (hρδ : (B + B') * (max ρ₀ 0 * ε.1) ≤ δ) {s s₀ : St d} (hs : s ∈ X) (hs₀ : s₀ ∈ X) (he : obs o ε s = obs o ε s₀)
    (hk : s.2.2 - ContinuousMap.const _ (s.2.2 0) ∈ Wgt d B) (hk₀ : s₀.2.2 ∈ Wgt d B') {t : Tst} (ht : t.Ok) (hS : Slk t (Real.exp (ψ * δ)))
    (H : HypW t (B + B') v (fun g => Lcz.W ψ (D s₀.1).toExtMetric g) fun g => pathMet ψ (nfld ψ α s₀.2.1 + g)) :
    (t.loose (2 * (ψ * (B + B' + 1)))).On v (Lcz.W ψ (D s.1).toExtMetric (ContinuousMap.const _ (-s.2.2 0))) (pathMet ψ (nfld ψ α s.2.1 + ContinuousMap.const _ (-s.2.2 0))) := by
  obtain ⟨h, c, k⟩ := s
  obtain ⟨h₀, c₀, k₀⟩ := s₀
  simp only at hk hk₀ H ⊢
  set g : C(Space d, ℝ) := (k - ContinuousMap.const _ (k 0)) - k₀ with hgd
  have hg : g ∈ Wgt d (B + B') := wgt_sub hk hk₀
  have hsub : Evf.shell d ⊆ cbox 0 80 := fun x hx => shell_80 hx (by rw [sub_self, norm_zero]; norm_num)
  have heb : Real.exp (2 * (ψ * (B + B' + 1)) / 2) = Real.exp (ψ * (B + B' + 1)) := by congr 1; ring
  have hb : 0 ≤ 2 * (ψ * (B + B' + 1)) := by positivity
  -- the metrics of the fine fields
  have G : ∀ s ∈ X, IsLocallyRegular (D (s.1 - ofCont s.2.2)).toExtMetric ∧ (D s.1).toExtMetric = Lcz.W ψ (D (s.1 - ofCont s.2.2)).toExtMetric s.2.2 := fun s hs => by
    have h1 := hX.1 s hs
    rw [sub_eq_addFun, h1.weyl]
    exact ⟨Lcz.W_reg h1.reg _, by rw [Lcz.W_W h1.reg, neg_add_cancel, Lcz.W_zero h1.reg]⟩
  obtain ⟨hE, e1⟩ := G _ hs
  obtain ⟨hE₀, e2⟩ := G _ hs₀
  simp only at hE e1 hE₀ e2
  have hA := (hX.2 _ hs₀ _ hs (congrArg Prod.fst he).symm).mono shell_sub
  simp only at hA
  set E := (D (h - ofCont k)).toExtMetric
  set E₀ := (D (h₀ - ofCont k₀)).toExtMetric
  have eD : Lcz.W ψ (D h).toExtMetric (ContinuousMap.const _ (-k 0)) = Lcz.W ψ E (k₀ + g) := by
    rw [e1, Lcz.W_W hE]; congr 1
    ext x; simp only [hgd, ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.const_apply]; ring
  have eg : ∀ g' : C(Space d, ℝ), Lcz.W ψ (D h₀).toExtMetric g' = Lcz.W ψ E₀ (k₀ + g') := fun g' => by rw [e2, Lcz.W_W hE₀]
  have hc1 := cmp_W_congr (ψ := ψ) hE₀ hE hA (k₀ + g)
  have hc2 := cmp_W_congr (ψ := ψ) hE hE₀ hA.symm (k₀ + g)
  have h1δ : 1 ≤ Real.exp (ψ * δ) := Real.one_le_exp (by positivity)
  have hgx : ∀ x ∈ Evf.shell d, -(B + B') ≤ g x ∧ g x ≤ B + B' := fun x hx => abs_le.1 (hg.1 x (hsub hx))
  -- the cutoff fields
  have hu := eqOn_of_pts (f := c - cutF o ε k) (g := c₀ - cutF o ε k₀) fun i => congrFun (congrArg Prod.snd he) i
  have eT : ∀ x ∈ Evf.shell d, (nfld ψ α c + ContinuousMap.const _ (-k 0) : C(Space d, ℝ)) x = nfld ψ α c₀ x + cutF o ε g x := fun x hx => by
    have h1 := hu x hx
    have h2 : cutF o ε g = cutF o ε k + ContinuousMap.const _ (-k 0) - cutF o ε k₀ := by
      rw [hgd, cutF_sub, ← cutF_add_const]; congr 2
    rw [h2]
    simp only [nfld, ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.const_apply] at h1 ⊢
    linarith
  have hcl : ∀ x ∈ Evf.shell d, |cutF o ε g x - g x| ≤ δ := fun x hx => cutF_close ho ε fun y hy =>
    (hg.2 y (shell_80 hx (hy.trans hρ)) x (hsub hx)).trans ((mul_le_mul_of_nonneg_left hy (by positivity)).trans hρδ)
  refine transfer hb h1δ (Dg := fun g => Lcz.W ψ (D h₀).toExtMetric g) (Tg := fun g => pathMet ψ (nfld ψ α c₀ + g)) ?_ ?_ hg ?_ ?_ ht hS H
  · rw [heb]; simp only [eD, eg]
    constructor
    · have h1 := (cmp_W (V := Evf.shell d) (η := B + B') hψ hE₀ (k₀ + 0) (k₀ + g) fun x hx => by simpa using (hgx x hx).2).trans zero_le_one hc1
      exact h1.mono (by rw [one_mul]; exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hψ.le))
    · have h1 := hc2.trans (Real.exp_pos _).le (cmp_W (V := Evf.shell d) (η := B + B') hψ hE₀ (k₀ + g) (k₀ + 0) fun x hx => by simpa using (by linarith [(hgx x hx).1] : -g x ≤ B + B'))
      exact h1.mono (by rw [mul_one]; exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hψ.le))
  · rw [heb]; simp only [add_zero]
    constructor <;> refine cmp_pathMet hψ _ _ fun x hx => ?_ <;> rw [eT x hx] <;> have h1 := abs_le.1 (hcl x hx) <;> have h2 := hgx x hx <;> linarith
  · simp only [eD, eg]
    exact ⟨hc1.mono h1δ, hc2.mono h1δ⟩
  · constructor <;> refine cmp_pathMet hψ _ _ fun x hx => ?_ <;> rw [eT x hx, ContinuousMap.add_apply] <;> have h1 := abs_le.1 (hcl x hx) <;> linarith

end AlmostSureLFPP.Evn
