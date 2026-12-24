import AlmostSureLFPP.RulLsc
import AlmostSureLFPP.RulMeas
import AlmostSureLFPP.RulPlane

/-!
# Step C12, sixth part: the values of the rule on one realization

`Rl` is the rule on `ℂ`. `Good g₀` is what holds for almost every normalized field `g₀` on `ℝ²`. If `Good g₀` and `g` on `ℂ` is `g₀ + f` on `ℝ²`, `f` any continuous function, then `Rl g` is `e^{ψf}·E(g₀)` in the coordinates of `ℂ` (`val`).
From this: length metric, internal metrics (`internal_val`), Weyl scaling (`weyl_val`), translations (`translate_val`); `exists_factor`: the internal metric on `U` as a Borel function of `g|_U`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs LQGMetric.MetricGeometry
open HigherDimLQGMetric (IsNormalizedLGF ofCont addFun)
open scoped ENNReal

namespace AlmostSureLFPP.Rul
open Skel Lcz

variable {ψ K : ℝ} {κ : ℕ → Mollifier 2} {ρ v b : ℕ → ℝ} {dir : ℕ → C(Space 2, ℝ)} {D E : Distribution 2 → LSCMetric (Space 2)}

/-- **the rule on `ℂ`** -/
def Rl (ψ : ℝ) (κ : ℕ → Mollifier 2) (v b : ℕ → ℝ) : LQGMetric.DistC → SupercriticalLQGUniqueness.LSCMetric := rule ψ fun n g => fl ψ κ v b n (back g)

theorem measurable_Rl (hψ : 0 ≤ ψ) : Measurable (Rl ψ κ v b) := measurable_rule hψ fun n => (measurable_fl n).comp measurable_back

/-- what holds for almost every normalized field -/
structure Good (ψ K : ℝ) (κ : ℕ → Mollifier 2) (v b : ℕ → ℝ) (dir : ℕ → C(Space 2, ℝ)) (D E : Distribution 2 → LSCMetric (Space 2)) (g : Distribution 2) : Prop where
  cmp : Cmp K (D g).toExtMetric (E g).toExtMetric
  lim : Lim ψ 1 dir (E g) fun n => fl ψ κ v b n g
  reg : IsLocallyRegular (D g).toExtMetric
  small : ∃ C, 0 ≤ C ∧ Small (D g).toExtMetric C
  lsc : ∀ f : C(Space 2, ℝ), LowerSemicontinuous fun p => W ψ (D g).toExtMetric f p

/-- the rule for the constants of the approximations -/
structure Scl (κ : ℕ → Mollifier 2) (ρ v : ℕ → ℝ) : Prop where
  supp : ∀ n, tsupport (κ n).1 ⊆ Metric.closedBall 0 (ρ n)
  small : Tendsto (fun n => ρ n * (2 : ℝ) ^ (-v n)) atTop (𝓝 0)

variable {g₀ : Distribution 2} {f : C(Space 2, ℝ)} {g : LQGMetric.DistC}

theorem obs_val (hs : Scl κ ρ v) (hG : Good ψ K κ v b dir D E g₀) (hg : back g = addFun g₀ f) {U : Set (Space 2)} {V : ℕ → Set (Space 2)} (hV : Exh U V) (p : Space 2 × Space 2) :
    ⨅ k, obs (fun n => pathMet ψ (fl ψ κ v b n (back g))) (V k) p = intDist (W ψ (E g₀).toExtMetric f) U p.1 p.2 := by
  rw [hg]; exact iInf_obs le_rfl hG.lim (pert hs.supp hs.small g₀ f) hV p

theorem reg_val (hG : Good ψ K κ v b dir D E g₀) : IsLocallyRegular (W ψ (E g₀).toExtMetric f) := W_reg (Lcz.reg hG.lim) f

/-- **the value of the rule** -/
theorem val (hK : 0 < K) (hs : Scl κ ρ v) (hG : Good ψ K κ v b dir D E g₀) (hg : back g = addFun g₀ f) (x y : ℂ) : Rl ψ κ v b g (x, y) = W ψ (E g₀).toExtMetric f (planeIso x, planeIso y) := by
  obtain ⟨C, hC, hsm⟩ := hG.small
  have hl := lsc_all hG.lim.pos hC hK hG.reg hsm (Lcz.reg hG.lim) hG.cmp f (hG.lsc f)
  let M : SupercriticalLQGUniqueness.LSCMetric := ⟨fun p => W ψ (E g₀).toExtMetric f (planeIso p.1, planeIso p.2),
    ⟨fun _ => ExtMetric.self _ _, fun _ _ h => planeIso.injective ((ExtMetric.eq_zero_iff _ _ _).1 h), fun _ _ => ExtMetric.comm _ _ _, fun _ _ _ => ExtMetric.triangle _ _ _ _⟩,
    hl.comp ((planeIso.continuous.comp continuous_fst).prodMk (planeIso.continuous.comp continuous_snd))⟩
  have h : Rl ψ κ v b g = M := rule_eq fun p => by
    rw [obs_val hs hG hg exh_bal]
    exact (W ψ (E g₀).toExtMetric f).internal_univ (reg_val hG).isLength _ _
  rw [h]

/-- the same on `ℝ²` -/
theorem ofPlane_val (hK : 0 < K) (hs : Scl κ ρ v) (hG : Good ψ K κ v b dir D E g₀) (hg : back g = addFun g₀ f) : (ofPlane (Rl ψ κ v b) (back g)).toExtMetric = W ψ (E g₀).toExtMetric f := by
  refine ExtMetric.ext fun ⟨x, y⟩ => ?_
  change Rl ψ κ v b (toPlane (back g)) (planeIso.symm x, planeIso.symm y) = _
  rw [toPlane_back, val hK hs hG hg, planeIso.apply_symm_apply, planeIso.apply_symm_apply]

/-- the isometry between the two forms of the metric -/
theorem internal_val (hK : 0 < K) (hs : Scl κ ρ v) (hG : Good ψ K κ v b dir D E g₀) (hg : back g = addFun g₀ f) (U : Set ℂ) (p : U × U) :
    (Rl ψ κ v b g).internal U p = intDist (W ψ (E g₀).toExtMetric f) (planeIso '' U) (planeIso p.1) (planeIso p.2) := by
  rw [← LSCMetric.ofPlanar_internal]
  let e : (LSCMetric.ofPlanar (Rl ψ κ v b g)).toExtMetric.Space ≃ (W ψ (E g₀).toExtMetric f).Space := planeIso.toEquiv
  have h1 := internalEDist_image_of_edist_eq e one_ne_zero ENNReal.one_ne_top (fun x y => by rw [one_mul]; exact (val hK hs hG hg _ _).symm) ((LSCMetric.ofPlanar (Rl ψ κ v b g)).toExtMetric.pt '' U)
    ((LSCMetric.ofPlanar (Rl ψ κ v b g)).toExtMetric.pt p.1) ((LSCMetric.ofPlanar (Rl ψ κ v b g)).toExtMetric.pt p.2)
  rw [one_mul] at h1
  unfold ExtMetric.internal intDist
  rw [← h1]
  congr 1
  rw [image_image, image_image]
  rfl

theorem length_val (hK : 0 < K) (hs : Scl κ ρ v) (hG : Good ψ K κ v b dir D E g₀) (hg : back g = addFun g₀ f) : (Rl ψ κ v b g).IsLengthSpace := by
  rw [SupercriticalLQGUniqueness.LSCMetric.isLengthSpace_iff_internal_univ]
  intro x y
  rw [internal_val hK hs hG hg, val hK hs hG hg, image_univ_of_surjective planeIso.surjective]
  exact ((W ψ (E g₀).toExtMetric f).internal_univ (reg_val hG).isLength (planeIso x) (planeIso y)).symm

theorem forget_val (hK : 0 < K) (hs : Scl κ ρ v) (hG : Good ψ K κ v b dir D E g₀) (hg : back g = addFun g₀ f) : Continuous (SupercriticalConformalCovariance.Domain.forget (Rl ψ κ v b g)) := by
  let e : (Rl ψ κ v b g).Space → (W ψ (E g₀).toExtMetric f).Space := planeIso
  have he : Isometry e := fun x y => (val hK hs hG hg _ _).symm
  have h1 : SupercriticalConformalCovariance.Domain.forget (Rl ψ κ v b g) = planeIso.symm ∘ (W ψ (E g₀).toExtMetric f).val ∘ e := funext fun z => (planeIso.symm_apply_apply _).symm
  rw [h1]
  exact planeIso.symm.continuous.comp ((reg_val hG).continuous_val.comp he.continuous)

/-- **Weyl scaling**, all functions at once -/
theorem weyl_val (hK : 0 < K) (hs : Scl κ ρ v) (hG : Good ψ K κ v b dir D E g₀) (hg : back g = addFun g₀ f) (f' : C(ℂ, ℝ)) :
    SupercriticalLQGUniqueness.weylScale ψ f' (Rl ψ κ v b g) = (Rl ψ κ v b (LQGMetric.addFun g f')).1 := by
  funext ⟨x, y⟩
  have h1 : back (LQGMetric.addFun g f') = addFun g₀ (f + bk f') := by rw [back_addFun, hg, Dir.addFun_add]
  have hc : Continuous (SupercriticalConformalCovariance.Domain.forget (Rl ψ κ v b (toPlane (back g)))) := by rw [toPlane_back]; exact forget_val hK hs hG hg
  have h2 := Dir.weylScale_eq hc ψ (bk f') (planeIso x) (planeIso y)
  rw [bk_comp, toPlane_back, planeIso.symm_apply_apply, planeIso.symm_apply_apply] at h2
  have hr : IsLocallyRegular (ofPlane (Rl ψ κ v b) (back g)).toExtMetric := by rw [ofPlane_val hK hs hG hg]; exact reg_val hG
  rw [h2, ← W_apply _ hr, ofPlane_val hK hs hG hg, W_W (Lcz.reg hG.lim)]
  exact (val hK hs hG h1 x y).symm

/-- **translations** -/
theorem translate_val (hK : 0 < K) (hs : Scl κ ρ v) (hG : Good ψ K κ v b dir D E g₀) (hg : back g = addFun g₀ f) (z : ℂ) {g₁ : Distribution 2} {f₁ : C(Space 2, ℝ)} (hG₁ : Good ψ K κ v b dir D E g₁)
    (hg₁ : back (SupercriticalLQGUniqueness.translateDist z g) = addFun g₁ f₁) (x y : ℂ) : (Rl ψ κ v b (SupercriticalLQGUniqueness.translateDist z g)).1 (x, y) = (Rl ψ κ v b g).1 (x + z, y + z) := by
  have h1 := obs_val hs hG₁ hg₁ exh_bal (planeIso x, planeIso y)
  have h2 := obs_val hs hG hg (exh_bal.translate (planeIso z)) (planeIso x + planeIso z, planeIso y + planeIso z)
  have h3 : ∀ k, obs (fun n => pathMet ψ (fl ψ κ v b n (back (SupercriticalLQGUniqueness.translateDist z g)))) (bal 2 k) (planeIso x, planeIso y) =
      obs (fun n => pathMet ψ (fl ψ κ v b n (back g))) ((· + planeIso z) '' bal 2 k) (planeIso x + planeIso z, planeIso y + planeIso z) := fun k =>
    obs_translate (planeIso z) (fun n => pathMet_translate ψ (planeIso z) (fl_translate n z g)) _ _
  simp only [h3] at h1
  rw [h1] at h2
  have e1 : intDist (W ψ (E g₁).toExtMetric f₁) univ (planeIso x) (planeIso y) = _ := (W ψ (E g₁).toExtMetric f₁).internal_univ (reg_val hG₁).isLength _ _
  have e2 : intDist (W ψ (E g₀).toExtMetric f) univ (planeIso x + planeIso z) (planeIso y + planeIso z) = _ := (W ψ (E g₀).toExtMetric f).internal_univ (reg_val hG).isLength _ _
  simp only at h2
  rw [e1, e2, ← map_add, ← map_add] at h2
  exact (val hK hs hG₁ hg₁ x y).trans (h2.trans (val hK hs hG hg _ _).symm)

/-! ### Locality -/

theorem exists_exh {d : ℕ} {U : Set (Space d)} (hU : IsOpen U) : ∃ V : ℕ → Set (Space d), Exh U V := by
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  let A := CompactExhaustion.choice U
  refine ⟨fun n => Subtype.val '' interior (A n), fun n => hU.isOpenMap_subtype_val _ isOpen_interior, fun n => ⟨Subtype.val '' A n, (A.isCompact n).image continuous_subtype_val, image_mono interior_subset, ?_⟩, fun K hK hKU => ?_⟩
  · rintro _ ⟨x, -, rfl⟩; exact x.2
  · have h1 : IsCompact (Subtype.val ⁻¹' K : Set U) := Topology.IsInducing.subtypeVal.isCompact_preimage_iff (by rwa [Subtype.range_coe]) |>.2 hK
    obtain ⟨n, hn⟩ := A.exists_superset_of_isCompact h1
    exact ⟨n + 1, fun x hx => ⟨⟨x, hKU hx⟩, A.subset_interior_succ n (hn hx), rfl⟩⟩

theorem intDist_congr (φ φ' : C(Space 2, ℝ)) {V : Set (Space 2)} (h : ∀ x ∈ V, φ x = φ' x) (x y : Space 2) : intDist (pathMet ψ φ) V x y = intDist (pathMet ψ φ') V x y := by
  have key : ∀ φ φ' : C(Space 2, ℝ), (∀ x ∈ V, φ x = φ' x) → intDist (pathMet ψ φ) V x y ≤ intDist (pathMet ψ φ') V x y := fun φ φ' h => by
    have h1 := Pfa.intDist_le (ψ := ψ) (φ := φ') (φ' := φ) (b := 0) (U := V) (fun x hx => by rw [h x hx, add_zero]) x y
    rwa [Real.exp_zero, ENNReal.ofReal_one, one_mul] at h1
  exact le_antisymm (key _ _ h) (key _ _ fun x hx => (h x hx).symm)

theorem obs_congr {T T' : ℕ → ExtMetric (Space 2)} {V : Set (Space 2)} (h : ∀ᶠ n in atTop, ∀ x y, intDist (T n) V x y = intDist (T' n) V x y) (p : Space 2 × Space 2) : obs T V p = obs T' V p := by
  unfold obs
  refine iSup_congr fun k => liminf_congr ?_
  filter_upwards [h] with n hn
  simp only [hn]

theorem measurable_obs (hψ : 0 ≤ ψ) {X : Type*} [MeasurableSpace X] {G : ℕ → X → C(Space 2, ℝ)} (hG : ∀ n, Measurable (G n)) (V : Set (Space 2)) (p : Space 2 × Space 2) : Measurable fun x => obs (fun n => pathMet ψ (G n x)) V p := by
  refine Measurable.iSup fun k => Measurable.liminf fun n => ?_
  refine measurable_of_Iio fun c => ?_
  have h : (fun x => ⨅ q ∈ Metric.ball p (1 / ((k : ℝ) + 1)), intDist (pathMet ψ (G n x)) V q.1 q.2) ⁻¹' Iio c = G n ⁻¹' ⋃ q ∈ Metric.ball p (1 / ((k : ℝ) + 1)), {φ | intDist (pathMet ψ φ) V q.1 q.2 < c} := by
    ext x
    simp only [mem_preimage, mem_Iio, iInf_lt_iff, mem_iUnion, mem_ofPred_eq]
  rw [h]
  exact hG n (IsOpen.measurableSet (isOpen_biUnion fun q _ => isOpen_intDist_lt hψ _ _ _ _))

/-- **the internal metric on `U` as a Borel function of `g|_U`**, the same for all fields -/
theorem exists_factor (hψ : 0 ≤ ψ) (hK : 0 < K) (hs : Scl κ ρ v) (U : Opens ℂ) : ∃ F : LQGMetric.DistOn U → (↥(U : Set ℂ) × ↥(U : Set ℂ) → ℝ≥0∞), Measurable F ∧
    ∀ (g₀ : Distribution 2) (f : C(Space 2, ℝ)) (g : LQGMetric.DistC), Good ψ K κ v b dir D E g₀ → back g = addFun g₀ f → (Rl ψ κ v b g).internal (U : Set ℂ) = F (LQGMetric.restrictTo U g) := by
  have hU : IsOpen (planeIso '' (U : Set ℂ)) := planeIso.toHomeomorph.isOpenMap _ U.isOpen
  obtain ⟨V, hV⟩ := exists_exh hU
  let Φ : ↥(U : Set ℂ) × ↥(U : Set ℂ) → LQGMetric.DistC → ℝ≥0∞ := fun p g => ⨅ k, obs (fun n => pathMet ψ (fl ψ κ v b n (back g))) (V k) (planeIso p.1, planeIso p.2)
  have hm : ∀ p, Measurable (Φ p) := fun p => Measurable.iInf fun k => measurable_obs hψ (fun n => (measurable_fl n).comp measurable_back) _ _
  have hl : ∀ p g g', LQGMetric.restrictTo U g = LQGMetric.restrictTo U g' → Φ p g = Φ p g' := fun p g g' h => iInf_congr fun k => by
    obtain ⟨S, hS, h1, h2⟩ := hV.cpt k
    refine obs_congr ?_ _
    filter_upwards [fl_local (ψ := ψ) (b := b) hs.supp hs.small h hS h2] with n hn x y
    exact intDist_congr _ _ (fun x hx => hn x (h1 hx)) x y
  have H : ∀ p, ∃ k : LQGMetric.DistOn U → ℝ≥0∞, Measurable k ∧ Φ p = k ∘ LQGMetric.restrictTo U := fun p => by
    have hc := LQGMetric.DFGPS.L217.comap_le_fieldSigma_of_local (Ω := LQGMetric.DistC) (hm p) U (hl p) id
    exact Measurable.exists_eq_measurable_comp (measurable_iff_comap_le.2 hc)
  choose k hk hkeq using H
  refine ⟨fun x p => k p x, Measurable.of_eval fun p => hk p, fun g₀ f g hG hg => funext fun p => ?_⟩
  rw [internal_val hK hs hG hg]
  exact (obs_val hs hG hg hV (planeIso p.1, planeIso p.2)).symm.trans (congrFun (hkeq p) g)

end AlmostSureLFPP.Rul
