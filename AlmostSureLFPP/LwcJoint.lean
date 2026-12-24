import AlmostSureLFPP.LwcCmp
import AlmostSureLFPP.LwcGraph
import AlmostSureLFPP.LimBor
import AlmostSureLFPP.NerNear
import AlmostSureLFPP.DirWeyl

/-!
# Step C5 (`Lwc`), part 7: convergence to `D` on the space of another field with the same law

`joint`: let `Z_n` on `Ω'` be fields with `Z_n → h'` as distributions and `e^{ψ f_i}·(metric of Z_n - ℓ_n) → e^{ψ f_i}·D(h')`. If `F_n` on `Ω₁` has the law of `Z_n` up to constants and `F_n → h₁` as distributions, then along a subsequence `e^{ψ f_i}·(metric of F_n - ℓ_n) → e^{ψ f_i}·D(h₁)` almost surely.
The constants are fixed by `∫ θ X = 0`, `θ` the bump of the library; `D(h - h(θ) + f_i)` is a Borel function of the countably many numbers `h(φ_j) - h(θ)∫φ_j` (Doob–Dynkin), so `LwcGraph` applies.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open HigherDimLQGMetric (IsNormalizedLGF ofCont addFun addConst theta distGen)
open HigherDimLFPP.DGZ (cbox)
open scoped ENNReal

namespace AlmostSureLFPP.Lwc
variable {d : ℕ}

/-- `X + const c` changes the metric by the factor `e^{ψc}` -/
theorem epi_const {ψ : ℝ} (hψ : 0 < ψ) {φ : ℕ → C(Space d, ℝ)} {E : Space d × Space d → ℝ≥0∞} (h : Assembly.EpiConverges (fun n p => lfppDist ψ (φ n) p) E) {c : ℕ → ℝ} {c₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀)) :
    Assembly.EpiConverges (fun n p => lfppDist ψ (φ n + ContinuousMap.const _ (c n) : C(Space d, ℝ)) p) fun p => ENNReal.ofReal (Real.exp (ψ * c₀)) * E p := by
  refine Dir.epi_perturb ENNReal.ofReal_ne_top ?_ h
  have h1 := Dir.near_shift (l := atTop) (c := c₀) hψ (fun n => φ n + ContinuousMap.const _ (c n)) 0 (fun n => ContinuousMap.const _ (c₀ - c n)) fun η hη => by
    filter_upwards [Metric.tendsto_nhds.1 hc η hη] with n hn x
    rw [Real.dist_eq] at hn
    simp only [ContinuousMap.const_apply, ContinuousMap.zero_apply, sub_zero]
    rw [abs_sub_comm]; exact hn.le
  have e : ∀ n, (φ n + ContinuousMap.const _ (c n) + (ContinuousMap.const _ (c₀ - c n) - ContinuousMap.const _ c₀) : C(Space d, ℝ)) = φ n := fun n => by ext x; simp
  simp only [e, add_zero] at h1
  exact h1

theorem epi_iff {ψ : ℝ} {φ : ℕ → C(Space d, ℝ)} {E : LSC d} : Assembly.EpiConverges (fun n p => lfppDist ψ (φ n) p) E ↔ Tendsto (fun n => pLSC ψ (φ n)) atTop (𝓝 E) := by
  rw [lsc_tendsto_iff]
  simp only [pLSC_apply]
  rfl

theorem epi_sub {ψ : ℝ} {φ : ℕ → C(Space d, ℝ)} {E : Space d × Space d → ℝ≥0∞} (h : Assembly.EpiConverges (fun n p => lfppDist ψ (φ n) p) E) {t : ℕ → ℕ} (ht : Tendsto t atTop atTop) :
    Assembly.EpiConverges (fun n p => lfppDist ψ (φ (t n)) p) E := by
  have h1 := (epi_iff (E := ⟨E, Skel.lsc_of_epi h⟩)).1 h
  exact epi_iff.2 (h1.comp ht)

/-! ### The pin by the bump `θ` -/

/-- `∫ φ X` -/
def pr (φ : Test d) (X : C(Space d, ℝ)) : ℝ := ∫ x, φ x * X x

theorem measurable_pr (φ : Test d) : Measurable (pr φ) := by
  have : Measurable fun q : C(Space d, ℝ) × Space d => φ q.2 * q.1 q.2 := (φ.continuous.measurable.comp measurable_snd).mul (continuous_eval.measurable)
  exact this.stronglyMeasurable.integral_prod_right'.measurable

theorem pr_sub_const (φ : Test d) (X : C(Space d, ℝ)) (c : ℝ) : pr φ (X - ContinuousMap.const _ c) = pr φ X - c * ∫ x, φ x := by
  have h : ∀ f : C(Space d, ℝ), Integrable fun x => φ x * f x := fun f => (φ.continuous.mul f.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right
  have e : ∀ x, φ x * (X - ContinuousMap.const _ c : C(Space d, ℝ)) x = φ x * X x - φ x * (ContinuousMap.const (Space d) c) x := fun x => by simp only [ContinuousMap.sub_apply]; ring
  unfold pr
  simp only [e]
  rw [integral_sub (h _) (h _)]
  simp only [ContinuousMap.const_apply]
  rw [integral_mul_const, mul_comm c]

/-- `X - ∫θX` -/
def pinT (X : C(Space d, ℝ)) : C(Space d, ℝ) := X - ContinuousMap.const _ (pr (theta d) X)

theorem pinT_pin0 (X : C(Space d, ℝ)) : pinT (pin0 X) = pinT X := by
  have h : pr (theta d) (pin0 X) = pr (theta d) X - X 0 := by rw [pin0, pr_sub_const, HigherDimLQGMetric.integral_theta, mul_one]
  ext x
  simp only [pinT, h, ContinuousMap.sub_apply, ContinuousMap.const_apply, pin0_apply]; ring

theorem measurable_pinT : Measurable (pinT (d := d)) := ContinuousMap.measurable_iff_eval.2 fun x => (measurable_eval x).sub (measurable_pr _)

local instance lwcMeasurableSpaceLSC : MeasurableSpace (LSC d) := borel _
local instance lwcBorelSpaceLSC : BorelSpace (LSC d) := ⟨rfl⟩

/-- the data of a field: the pairings with the tests `φ_j`, and the weighted metrics -/
def dat (ψ : ℝ) (f : ℕ → C(Space d, ℝ)) (l : ℝ) (X : C(Space d, ℝ)) : (ℕ × ℕ → ℝ) × (ℕ → LSC d) :=
  (fun j => pr (distGen ⊤ j) (pinT X), fun i => pLSC ψ (pinT X - ContinuousMap.const _ l + f i))

theorem measurable_dat (ψ : ℝ) (f : ℕ → C(Space d, ℝ)) (l : ℝ) : Measurable (dat ψ f l) := by
  refine (measurable_pi_iff.2 fun j => (measurable_pr _).comp measurable_pinT).prodMk (measurable_pi_iff.2 fun i => (Ner.measurable_pLSC ψ).comp ?_)
  exact ContinuousMap.measurable_iff_eval.2 fun x => (((measurable_eval x).comp measurable_pinT).sub_const _).add_const _

theorem dat_pin0 (ψ : ℝ) (f : ℕ → C(Space d, ℝ)) (l : ℝ) (X : C(Space d, ℝ)) : dat ψ f l (pin0 X) = dat ψ f l X := by simp only [dat, pinT_pin0]

/-- `h - h(θ)` -/
def pinD (h : Distribution d) : Distribution d := addConst h (-h (theta d))

theorem measurable_pinD : Measurable (pinD (d := d)) := HigherDimLQGMetric.Measurable.addConst measurable_id (HigherDimLQGMetric.measurable_distOn_apply _).neg

theorem pinD_apply (h : Distribution d) (φ : Test d) : pinD h φ = h φ - h (theta d) * ∫ x, φ x := by
  rw [pinD, HigherDimLQGMetric.addConst_apply]; ring

theorem pinD_add (h : Distribution d) (f : C(Space d, ℝ)) : addFun (pinD h) f = addFun h (f - ContinuousMap.const _ (h (theta d))) := by
  ext φ
  rw [HigherDimLQGMetric.addFun_apply, pinD_apply, HigherDimLQGMetric.addFun_apply]
  have := pr_sub_const φ f (h (theta d))
  unfold pr at this
  rw [this]; ring

theorem tendsto_coord {X : ℕ → C(Space d, ℝ)} {h : Distribution d} (h1 : ∀ j, Tendsto (fun n => pr (distGen ⊤ j) (X n)) atTop (𝓝 (h (distGen ⊤ j)))) (h2 : Tendsto (fun n => pr (theta d) (X n)) atTop (𝓝 (h (theta d)))) :
    Tendsto (fun n (j : ℕ × ℕ) => pr (distGen ⊤ j) (pinT (X n))) atTop (𝓝 fun j => pinD h (distGen ⊤ j)) := by
  refine tendsto_pi_nhds.2 fun j => ?_
  simp only [pinT, pr_sub_const, pinD_apply]
  exact (h1 j).sub (h2.mul_const _)

variable {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)}

/-- **the transfer** -/
theorem joint (hd : 2 ≤ d) (hD : IsLQGMetric ψ q D) (f : ℕ → C(Space d, ℝ)) {Ω' Ω₁ : Type} [MeasurableSpace Ω'] [MeasurableSpace Ω₁] {P' : Measure Ω'} {P₁ : Measure Ω₁} [IsProbabilityMeasure P'] [IsProbabilityMeasure P₁]
    {h' : Ω' → Distribution d} (hh' : IsNormalizedLGF h' P') {h₁ : Ω₁ → Distribution d} (hh₁ : IsNormalizedLGF h₁ P₁) {Z : ℕ → Ω' → C(Space d, ℝ)} {F : ℕ → Ω₁ → C(Space d, ℝ)} (hZ : ∀ n, Measurable (Z n)) (hF : ∀ n, Measurable (F n))
    (hlaw : ∀ n, P'.map (fun ω => pin0 (Z n ω)) = P₁.map fun ω => pin0 (F n ω)) (pZ : ∀ φ : Test d, TendstoInMeasure P' (fun n ω => pr φ (Z n ω)) atTop fun ω => h' ω φ) (pF : ∀ φ : Test d, TendstoInMeasure P₁ (fun n ω => pr φ (F n ω)) atTop fun ω => h₁ ω φ)
    (l : ℕ → ℝ) {s : ℕ → ℕ} (hs : StrictMono s) (hconv : ∀ᵐ ω ∂P', ∀ i, Assembly.EpiConverges (fun n p => lfppDist ψ (Z (s n) ω - ContinuousMap.const _ (l (s n)) + f i : C(Space d, ℝ)) p) (expWeight ψ (f i) (D (h' ω)))) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ᵐ ω ∂P₁, ∀ i, Assembly.EpiConverges (fun n p => lfppDist ψ (F (t n) ω - ContinuousMap.const _ (l (t n)) + f i : C(Space d, ℝ)) p) (expWeight ψ (f i) (D (h₁ ω))) := by
  have : TopologicalSpace.MetrizableSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).2.1
  have : CompactSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).1
  have : PolishSpace (LSC d) := inferInstance
  have hψ := Dir.pos_of_isLQGMetric hD
  -- the tests: `φ_j` and `θ`
  let τ : ℕ → Test d := fun m => m.casesOn (theta d) fun m => distGen ⊤ m.unpair
  have hτ : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → C(Space d, ℝ)} {h : Ω → Distribution d}, (∀ φ : Test d, TendstoInMeasure P (fun n ω => pr φ (X n ω)) atTop fun ω => h ω φ) → ∀ {u : ℕ → ℕ}, Tendsto u atTop atTop →
      ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ ω ∂P, (∀ j, Tendsto (fun n => pr (distGen ⊤ j) (X (u (s n)) ω)) atTop (𝓝 (h ω (distGen ⊤ j)))) ∧ Tendsto (fun n => pr (theta d) (X (u (s n)) ω)) atTop (𝓝 (h ω (theta d))) := by
    intro Ω _ P X h hp u hu
    obtain ⟨s, hs, H⟩ := exists_common (X := fun j n ω => pr (τ j) (X n ω)) (W := fun j ω => h ω (τ j)) (fun j => hp _) hu
    refine ⟨s, hs, H.mono fun ω hω => ⟨fun j => ?_, hω 0⟩⟩
    have := hω (Nat.pair j.1 j.2 + 1)
    simpa [τ] using this
  obtain ⟨s₁, hs₁, H1⟩ := hτ pZ hs.tendsto_atTop
  obtain ⟨s₂, hs₂, H2⟩ := hτ pF (hs.comp hs₁).tendsto_atTop
  set u : ℕ → ℕ := fun n => s (s₁ (s₂ n)) with hu
  have hum : StrictMono u := (hs.comp hs₁).comp hs₂
  -- Doob–Dynkin
  let κ : Distribution d → ℕ × ℕ → ℝ := fun g j => g (distGen ⊤ j)
  let G : Distribution d → ℕ → LSC d := fun g i => (D (addFun g (f i))).toEpigraph
  have hA := (Appendix.lemmaA1_countable_test_coordinates (d := d) ⊤).1
  have hκ : Measurable κ := by
    have : Measurable[HigherDimLQGMetric.DistOn.measurableSpace ⊤] κ := by rw [hA]; exact Measurable.of_comap_le le_rfl
    exact this
  have hG : Measurable G := measurable_pi_iff.2 fun i => LSCMetric.isEmbedding_toEpigraph.continuous.measurable.comp ((Lim.measurable_D hD).comp ((Appendix.lemmaA1_continuous_perturbation (d := d)).1.comp (measurable_id.prodMk measurable_const)))
  have hG' : Measurable[MeasurableSpace.comap κ MeasurableSpace.pi] G := by rw [← hA]; exact hG
  have : Nonempty (ℕ → LSC d) := ⟨fun _ => pLSC 0 0⟩
  obtain ⟨Φ, hΦ, hGΦ⟩ := hG'.exists_eq_measurable_comp
  have hlawW : P₁.map (fun ω => κ (pinD (h₁ ω))) = P'.map fun ω => κ (pinD (h' ω)) := by
    have e1 := ST.map_eq_normLGFLaw hd hh₁
    have e2 := ST.map_eq_normLGFLaw hd hh'
    have m : Measurable fun g : Distribution d => κ (pinD g) := hκ.comp measurable_pinD
    calc _ = (P₁.map h₁).map fun g => κ (pinD g) := (Measure.map_map m hh₁.1.measurable).symm
      _ = (P'.map h').map fun g => κ (pinD g) := by rw [e1, e2]
      _ = _ := Measure.map_map m hh'.1.measurable
  have hdat : ∀ n, P₁.map (fun ω => dat ψ f (l (u n)) (F (u n) ω)) = P'.map fun ω => dat ψ f (l (u n)) (Z (u n) ω) := fun n => by
    have e : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) {X : Ω → C(Space d, ℝ)}, Measurable X → P.map (fun ω => dat ψ f (l (u n)) (X ω)) = (P.map fun ω => pin0 (X ω)).map (dat ψ f (l (u n))) := fun P X hX => by
      have hm : Measurable fun ω => pin0 (X ω) := measurable_pin0.comp hX
      rw [Measure.map_map (measurable_dat _ _ _) hm]
      refine congrArg (fun g => P.map g) (funext fun ω => (dat_pin0 _ _ _ _).symm)
    rw [e P₁ (hF _), e P' (hZ _), hlaw]
  obtain ⟨t, ht, H3⟩ := graph_ae (P₁ := P₁) (P' := P') hΦ (hκ.comp (measurable_pinD.comp hh₁.1.measurable)) (hκ.comp (measurable_pinD.comp hh'.1.measurable)) hlawW
    (X := fun n ω => (dat ψ f (l (u n)) (F (u n) ω)).1) (Y := fun n ω => (dat ψ f (l (u n)) (F (u n) ω)).2) (X' := fun n ω => (dat ψ f (l (u n)) (Z (u n) ω)).1) (Y' := fun n ω => (dat ψ f (l (u n)) (Z (u n) ω)).2)
    (fun n => (measurable_fst.comp (measurable_dat _ _ _)).comp (hF _)) (fun n => (measurable_snd.comp (measurable_dat _ _ _)).comp (hF _)) (fun n => (measurable_fst.comp (measurable_dat _ _ _)).comp (hZ _)) (fun n => (measurable_snd.comp (measurable_dat _ _ _)).comp (hZ _)) hdat
    (H2.mono fun ω hω => tendsto_coord hω.1 hω.2) (H1.mono fun ω hω => tendsto_coord (fun j => (hω.1 j).comp hs₂.tendsto_atTop) (hω.2.comp hs₂.tendsto_atTop)) (by
      filter_upwards [H1, hconv, Dir.ae_weyl hD hh'] with ω h1 h2 h3
      refine tendsto_pi_nhds.2 fun i => ?_
      have e1 : Φ (κ (pinD (h' ω))) i = (D (addFun (pinD (h' ω)) (f i))).toEpigraph := (congrFun (congrFun hGΦ (pinD (h' ω))) i).symm
      change Tendsto (fun n => pLSC ψ (pinT (Z (u n) ω) - ContinuousMap.const _ (l (u n)) + f i)) atTop (𝓝 (Φ (κ (pinD (h' ω))) i))
      rw [e1]
      have h4 := epi_const hψ (epi_sub (h2 i) (hs₁.comp hs₂).tendsto_atTop) ((h1.2.comp hs₂.tendsto_atTop).neg)
      refine epi_iff.1 ?_
      have e2 : ((D (addFun (pinD (h' ω)) (f i))).toEpigraph : Space d × Space d → ℝ≥0∞) = fun p => ENNReal.ofReal (Real.exp (ψ * -h' ω (theta d))) * expWeight ψ (f i) (D (h' ω)) p := by
        funext p
        change D (addFun (pinD (h' ω)) (f i)) p = _
        rw [pinD_add, h3, Dir.expWeight_shift ψ (h' ω (theta d)) (f i), ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_neg, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
      rw [e2]
      refine cast (congrArg (fun F => Assembly.EpiConverges F _) (funext fun n => funext fun p => ?_)) h4
      refine congrArg (fun X : C(Space d, ℝ) => lfppDist ψ X p) ?_
      ext x; simp only [pinT, ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.const_apply, Function.comp, u]; ring)
  refine ⟨fun n => u (t n), hum.comp ht, ?_⟩
  filter_upwards [H2, H3, Dir.ae_weyl hD hh₁] with ω h1 h2 h3 i
  have e1 : Φ (κ (pinD (h₁ ω))) i = (D (addFun (pinD (h₁ ω)) (f i))).toEpigraph := (congrFun (congrFun hGΦ (pinD (h₁ ω))) i).symm
  have h5 : Tendsto (fun n => pLSC ψ (pinT (F (u (t n)) ω) - ContinuousMap.const _ (l (u (t n))) + f i)) atTop (𝓝 (Φ (κ (pinD (h₁ ω))) i)) := (tendsto_pi_nhds.1 h2) i
  rw [e1] at h5
  have h4 := epi_const hψ (epi_iff.2 h5) (h1.2.comp ht.tendsto_atTop)
  have e2 : (fun p => ENNReal.ofReal (Real.exp (ψ * h₁ ω (theta d))) * (D (addFun (pinD (h₁ ω)) (f i))).toEpigraph p) = expWeight ψ (f i) (D (h₁ ω)) := by
    funext p
    change _ * D (addFun (pinD (h₁ ω)) (f i)) p = _
    rw [pinD_add, h3, ← Dir.expWeight_shift]
  rw [e2] at h4
  refine cast (congrArg (fun F => Assembly.EpiConverges F _) (funext fun n => funext fun p => ?_)) h4
  refine congrArg (fun X : C(Space d, ℝ) => lfppDist ψ X p) ?_
  ext x; simp only [pinT, ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.const_apply, Function.comp]; ring

end AlmostSureLFPP.Lwc
