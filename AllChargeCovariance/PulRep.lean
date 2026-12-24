import AllChargeCovariance.PulDefs
import AllChargeCovariance.AdmFinal
import AllChargeCovariance.GluSpace
import AllChargeCovariance.RotFinal

/-!
# Fields which represent `η^φ`: existence

* `exists_cut`: a cutoff near `φ(W)`.
* `IsRep.add_cont`: if `g'` represents `η^φ` then `g' + f'` represents `(η + f)^φ`, `f' = f ∘ φ⁻¹` on `φ(N)`.
* `exists_rep_whole`, `exists_rep`: the clauses of `PullTheory`, from `Adm.exists_coupling`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric HigherDimLQGMetric
open scoped Distributions ENNReal

namespace AllChargeCovariance.Pul

attribute [local instance] cylinder

variable {d : ℕ} {U V : Opens (Space d)}

theorem image_eq (φ : ConformalDiffeo U V) : (V : Set (Space d)) = φ.toFun '' U := by
  ext y; exact ⟨fun hy => ⟨_, φ.mapsTo_inv hy, φ.right_inv y hy⟩, fun ⟨x, hx, e⟩ => e ▸ φ.mapsTo hx⟩

/-- A cutoff near `φ(W)`: `χ = 1` on `φ(N)`, `N ⊇ W` open, and `χ` has support in `V`. -/
theorem exists_cut (φ : ConformalDiffeo U V) {W : Set (Space d)} (hW : IsCompact W) (hWU : W ⊆ U) :
    ∃ (N : Opens (Space d)) (χ : C(Space d, ℝ)), W ⊆ N ∧ N ≤ U ∧ tsupport χ ⊆ (V : Set (Space d)) ∧ ∀ y ∈ Glu.img φ N, χ y = 1 := by
  have hK : IsCompact (φ.toFun '' W) := hW.image_of_continuousOn (φ.smooth.continuousOn.mono hWU)
  have hKV : φ.toFun '' W ⊆ V := by rintro _ ⟨x, hx, rfl⟩; exact φ.mapsTo (hWU hx)
  obtain ⟨K₁, h1, h2, h3⟩ := exists_compact_between hK V.isOpen hKV
  obtain ⟨K₂, h4, h5, h6⟩ := exists_compact_between h1 V.isOpen h3
  obtain ⟨χ, hχ1, hχ0, -, -⟩ := exists_continuous_one_zero_of_isCompact h1 (isOpen_interior (s := K₂)).isClosed_compl (disjoint_compl_right_iff_subset.2 h5)
  let O : Opens (Space d) := ⟨interior K₁, isOpen_interior⟩
  refine ⟨Glu.img φ.symm O, χ, fun x hx => ⟨hWU hx, h2 (mem_image_of_mem _ hx)⟩, Glu.img_le φ.symm O, ?_, fun y hy => hχ1 (interior_subset ?_)⟩
  · refine (closure_minimal (fun x hx => ?_) h4.isClosed).trans h6
    by_contra hx'
    exact hx (hχ0 fun h => hx' (interior_subset h))
  · have h : φ.toFun (φ.invFun y) ∈ interior K₁ := hy.2.2
    rwa [φ.right_inv y hy.1] at h

/-- `f ∘ φ⁻¹`, cut off. -/
def pushCont (φ : ConformalDiffeo U V) (χ : C(Space d, ℝ)) (hχ : tsupport χ ⊆ (V : Set (Space d))) (f : C(Space d, ℝ)) : C(Space d, ℝ) :=
  ST.cutFun χ hχ ⟨fun v : V => f (φ.invFun v), f.continuous.comp (φ.smooth_inv.continuousOn.domRestrict)⟩

theorem measurable_pushCont (φ : ConformalDiffeo U V) (χ : C(Space d, ℝ)) (hχ : tsupport χ ⊆ (V : Set (Space d))) : Measurable (pushCont φ χ hχ) := by
  have : LocallyCompactSpace V := V.isOpen.locallyCompactSpace
  exact ST.measurable_cutFun χ hχ (ContinuousMap.measurable_iff_eval.2 fun v => ContinuousMap.measurable_eval (φ.invFun v))

theorem cutFun_apply {χ : C(Space d, ℝ)} (hχ : tsupport χ ⊆ (V : Set (Space d))) (k : C(V, ℝ)) {y : Space d} (hy : y ∈ V) (h1 : χ y = 1) : ST.cutFun χ hχ k y = k ⟨y, hy⟩ := by
  change χ y * Function.extend Subtype.val k 0 y = _
  rw [h1, one_mul]
  exact Subtype.val_injective.extend_apply k 0 (⟨y, hy⟩ : V)

theorem pushCont_apply (φ : ConformalDiffeo U V) {χ : C(Space d, ℝ)} (hχ : tsupport χ ⊆ (V : Set (Space d))) (f : C(Space d, ℝ)) {y : Space d} (hy : y ∈ V) (h1 : χ y = 1) :
    pushCont φ χ hχ f y = f (φ.invFun y) := cutFun_apply hχ _ hy h1

theorem restr_ofFun_congr (W : Opens (Space d)) (u : C(Space d, ℝ)) {w : Space d → ℝ} (h : ∀ y ∈ W, u y = w y) :
    restr W (Distribution.ofFun ⊤ u volume ⊤ : 𝓓'((⊤ : Opens (Space d)), ℝ)) = Distribution.ofFun W w volume ⊤ := by
  rw [show restr W (Distribution.ofFun ⊤ u volume ⊤ : 𝓓'((⊤ : Opens (Space d)), ℝ)) = _ from Glu.restr_dist W u]
  exact Distribution.ofFun_congr_ae ((ae_restrict_iff' W.isOpen.measurableSet).2 (Eventually.of_forall h))

theorem restr_add {U : Opens (Space d)} (W : Opens (Space d)) (h h' : 𝓓'(U, ℝ)) : restr W (h + h') = restr W h + restr W h' := rfl

section Rep
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {π : Ω' → Ω} {q : ℝ} {φ : ConformalDiffeo U V} {N : Opens (Space d)}
  {η : Ω → Distribution d} {g' : Ω' → Distribution d}

/-- **Sum with a continuous function.** -/
theorem IsRep.add_cont (h : IsRep q φ N P η P' π g') {f : Ω → C(Space d, ℝ)} {f' : Ω' → C(Space d, ℝ)} (hf' : Measurable f')
    (he : ∀ ω', ∀ y ∈ Glu.img φ N, f' ω' y = f (π ω') (φ.invFun y)) :
    IsRep q φ N P (fun ω => η ω + Distribution.ofFun ⊤ (f ω) volume ⊤) P' π fun ω' => g' ω' + Distribution.ofFun ⊤ (f' ω') volume ⊤ where
  mp := h.mp
  adm := ST.IsAdmissible.add_cont h.adm hf'
  eq := by
    filter_upwards [h.eq] with ω' h1
    have hV := Glu.img_le φ N
    have h2 := Glu.confPush_add q φ (restr U (η (π ω'))) (f (π ω')).continuous.continuousOn
    rw [restr_add, h1, restr_add, restr_ofFun_congr U (f (π ω')) (fun _ _ => rfl), h2, restr_add, restr_ofFun_congr _ (f' ω') (he ω')]
    congr 1
    have h3 : ContinuousOn (fun y => f (π ω') (φ.invFun y)) V := (f (π ω')).continuous.comp_continuousOn φ.smooth_inv.continuousOn
    ext ψ
    change _ = Distribution.ofFun V (fun y => f (π ω') (φ.invFun y)) volume ⊤ (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := Glu.img φ N) (Ω₂ := V) ψ)
    rw [Distribution.ofFun_apply (Glu.loc_int _ (h3.mono hV)), Distribution.ofFun_apply (Glu.loc_int _ h3), ST.coe_mono hV]

/-- A representation over an extension. -/
theorem IsRep.comp (h : IsRep q φ N P η P' π g') {Ω'' : Type} [MeasurableSpace Ω''] {P'' : Measure Ω''} {π' : Ω'' → Ω'} (hπ : MeasurePreserving π' P'' P') :
    IsRep q φ N P η P'' (π ∘ π') (fun ω => g' (π' ω)) :=
  ⟨h.mp.comp hπ, ST.IsAdmissible.comp hπ h.adm, hπ.quasiMeasurePreserving.ae h.eq⟩

/-- Change of the base. -/
theorem IsRep.of_base (h : IsRep q φ N P' (fun ω' => η (π ω')) P' id g') (hπ : MeasurePreserving π P' P) : IsRep q φ N P η P' π g' := ⟨hπ, h.adm, h.eq⟩

theorem IsRep.mono {N' : Opens (Space d)} (h : IsRep q φ N P η P' π g') (hN : N' ≤ N) : IsRep q φ N' P η P' π g' := by
  have hi : Glu.img φ N' ≤ Glu.img φ N := fun y hy => ⟨hy.1, hN hy.2⟩
  refine ⟨h.mp, h.adm, h.eq.mono fun ω' h1 => ?_⟩
  rw [← ST.restr_restr hi le_top, h1, ST.restr_restr hi (Glu.img_le φ N)]

end Rep

theorem continuousOn_loglam (φ : ConformalDiffeo U V) : ContinuousOn (fun y => Real.log (φ.symm.lam y)) V := by
  simpa using ST.continuousOn_log_lam 1 φ.symm

/-- `log λ_{φ⁻¹}`, cut off. -/
def lamCont (φ : ConformalDiffeo U V) (χ : C(Space d, ℝ)) (hχ : tsupport χ ⊆ (V : Set (Space d))) : C(Space d, ℝ) :=
  ST.cutFun χ hχ ⟨fun v : V => Real.log (φ.symm.lam v), (continuousOn_loglam φ).domRestrict⟩

/-- A copy space for a whole-space field exists over every space. -/
theorem exists_whole (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {η : Ω → Distribution d} (hη : IsWholeSpaceField (E := Space d) η P) :
    ∃ Q : Measure (Ω × Distribution d), IsProbabilityMeasure Q ∧ Plane.Descends P Q Prod.fst ∧ IsWholeSpaceField (E := Space d) Prod.snd Q := by
  obtain ⟨ρ, hρ⟩ := Adm.exists_test_one (B := (⊤ : Opens (Space d))) (y := 0) one_pos (subset_univ _)
  obtain ⟨Q, h1, h2, h3, -⟩ := Adm.exists_coupling hd isPreconnected_univ (ST.isoDiffeo (LinearIsometryEquiv.refl ℝ (Space d))) hρ hη
  exact ⟨Q, h1, h2, h3⟩

/-- With a given cutoff: the clause `exists_rep_whole`. -/
theorem rep_whole (hd : 3 ≤ d) (q : ℝ) (φ : ConformalDiffeo U V) (hU : IsPreconnected (U : Set (Space d))) {N : Opens (Space d)} {χ : C(Space d, ℝ)}
    (hχ : tsupport χ ⊆ (V : Set (Space d))) (h1 : ∀ y ∈ Glu.img φ N, χ y = 1) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (η : Ω → Distribution d)
    (hη : IsWholeSpaceField (E := Space d) η P) :
    ∃ (Q : Measure (Ω × Distribution d)) (c : Ω × Distribution d → ℝ), IsProbabilityMeasure Q ∧ Plane.Descends P Q Prod.fst ∧ IsWholeSpaceField (E := Space d) Prod.snd Q ∧ Measurable c ∧
      IsRep q φ N P η Q Prod.fst fun ω => ω.2 + Distribution.ofFun ⊤ (ContinuousMap.const _ (c ω) + q • lamCont φ χ hχ : C(Space d, ℝ)) volume ⊤ := by
  have hV := Glu.img_le φ N
  have hfm : ∀ {c : Ω × Distribution d → ℝ}, Measurable c → Measurable fun ω => (ContinuousMap.const _ (c ω) + q • lamCont φ χ hχ : C(Space d, ℝ)) := fun hc =>
    ContinuousMap.measurable_iff_eval.2 fun x => hc.add_const _
  rcases (V : Set (Space d)).eq_empty_or_nonempty with hV0 | ⟨y, hy⟩
  · obtain ⟨Q, hQ, hD, hG⟩ := exists_whole hd P hη
    refine ⟨Q, fun _ => 0, hQ, hD, hG, measurable_const, hD.1, ST.IsAdmissible.add_cont (Adm.isAdmissible_of_field hG) (hfm measurable_const), Eventually.of_forall fun ω => ?_⟩
    ext ψ
    have : ψ = 0 := by
      ext x
      exact image_eq_zero_of_notMem_tsupport fun hx => by
        have h2 : x ∈ (V : Set (Space d)) := hV (ψ.tsupport_subset hx)
        rw [hV0] at h2; exact h2
    rw [this, map_zero, map_zero]
  · obtain ⟨r, hr, hrV⟩ := ST.exists_ball (U := V) hy
    obtain ⟨ρ, hρ⟩ := Adm.exists_test_one (B := V) hr hrV
    have hVc : IsPreconnected (V : Set (Space d)) := by rw [image_eq φ]; exact hU.image _ φ.smooth.continuousOn
    obtain ⟨Q, hQ, hD, hG, he⟩ := Adm.exists_coupling hd hVc φ.symm hρ hη
    let c : Ω × Distribution d → ℝ := fun p => compDist φ.symm (restr U (η p.1)) ρ - restr V p.2 ρ
    have hc : Measurable c :=
      (ST.measurable_cylinder_iff.1 ((Adm.measurable_compDist φ.symm).comp ((ST.measurable_restr U hη.measurable).comp measurable_fst)) ρ).sub
        (ST.measurable_cylinder_iff.1 (ST.measurable_restr V measurable_snd) ρ)
    refine ⟨Q, c, hQ, hD, hG, hc, hD.1, ST.IsAdmissible.add_cont (Adm.isAdmissible_of_field hG) (hfm hc), ?_⟩
    filter_upwards [he] with p hp
    have h2 : ∀ y ∈ Glu.img φ N, (ContinuousMap.const _ (c p) + q • lamCont φ χ hχ : C(Space d, ℝ)) y = c p + q * Real.log (φ.symm.lam y) := fun y hy => by
      change c p + q * ST.cutFun χ hχ _ y = _
      rw [cutFun_apply hχ _ hy.1 (h1 y hy)]; rfl
    have hL : ContinuousOn (fun y => q * Real.log (φ.symm.lam y)) V := ST.continuousOn_log_lam q φ.symm
    have h3 : confPush q φ (restr U (η p.1)) = restr V p.2 + (Distribution.ofFun V (fun _ => c p) volume ⊤ + Distribution.ofFun V (fun y => q * Real.log (φ.symm.lam y)) volume ⊤) := by
      change compDist φ.symm (restr U (η p.1)) + _ = _
      rw [hp, add_assoc]
    rw [restr_add, restr_ofFun_congr _ _ h2, h3, restr_add, ST.restr_restr hV le_top]
    congr 1
    ext ψ
    change _ = (Distribution.ofFun V (fun _ => c p) volume ⊤ + Distribution.ofFun V (fun y => q * Real.log (φ.symm.lam y)) volume ⊤)
      (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := Glu.img φ N) (Ω₂ := V) ψ)
    rw [Distribution.ofFun_apply (Glu.loc_int (u := fun y => c p + q * Real.log (φ.symm.lam y)) _ (continuousOn_const.add (hL.mono hV)))]
    change _ = Distribution.ofFun V (fun _ => c p) volume ⊤ _ + Distribution.ofFun V (fun y => q * Real.log (φ.symm.lam y)) volume ⊤ _
    rw [Distribution.ofFun_apply (Glu.loc_int _ continuousOn_const), Distribution.ofFun_apply (Glu.loc_int _ hL), ST.coe_mono hV]
    simp only [smul_eq_mul, mul_add]
    exact integral_add (Adm.integrable_test_mul ψ continuousOn_const) (Adm.integrable_test_mul ψ (hL.mono hV))

theorem dist_add (a b : C(Space d, ℝ)) : (Distribution.ofFun ⊤ (a + b : C(Space d, ℝ)) volume ⊤ : 𝓓'((⊤ : Opens (Space d)), ℝ)) =
    Distribution.ofFun ⊤ a volume ⊤ + Distribution.ofFun ⊤ b volume ⊤ := by
  ext ψ
  change _ = Distribution.ofFun ⊤ a volume ⊤ ψ + Distribution.ofFun ⊤ b volume ⊤ ψ
  rw [Distribution.ofFun_apply (Glu.loc_int _ (a + b).continuous.continuousOn), Distribution.ofFun_apply (Glu.loc_int _ a.continuous.continuousOn),
    Distribution.ofFun_apply (Glu.loc_int _ b.continuous.continuousOn)]
  simp only [smul_eq_mul, ContinuousMap.add_apply, mul_add]
  exact integral_add (Adm.integrable_test_mul ψ a.continuous.continuousOn) (Adm.integrable_test_mul ψ b.continuous.continuousOn)

/-- The clause `exists_rep_whole`. -/
theorem exists_rep_whole (hd : 3 ≤ d) (q : ℝ) (φ : ConformalDiffeo U V) (hU : IsPreconnected (U : Set (Space d))) {W : Set (Space d)} (hW : IsCompact W) (hWU : W ⊆ U) :
    ∃ (N : Opens (Space d)) (u : C(Space d, ℝ)), W ⊆ N ∧ N ≤ U ∧ (∀ y ∈ Glu.img φ N, u y = Real.log (φ.symm.lam y)) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (η : Ω → Distribution d), IsWholeSpaceField (E := Space d) η P →
        ∃ (Q : Measure (Ω × Distribution d)) (c : Ω × Distribution d → ℝ), IsProbabilityMeasure Q ∧ Plane.Descends P Q Prod.fst ∧ IsWholeSpaceField (E := Space d) Prod.snd Q ∧ Measurable c ∧
          IsRep q φ N P η Q Prod.fst fun ω => ω.2 + Distribution.ofFun ⊤ (fun y => c ω + q * u y) volume ⊤ := by
  obtain ⟨N, χ, hWN, hN, hχ, h1⟩ := exists_cut φ hW hWU
  refine ⟨N, lamCont φ χ hχ, hWN, hN, fun y hy => ?_, fun P _ η hη => rep_whole hd q φ hU hχ h1 P η hη⟩
  change ST.cutFun χ hχ _ y = _
  rw [cutFun_apply hχ _ hy.1 (h1 y hy)]; rfl

/-- With a given cutoff: the clause `exists_rep`. -/
theorem rep_adm (hd : 3 ≤ d) (q : ℝ) (φ : ConformalDiffeo U V) (hU : IsPreconnected (U : Set (Space d))) {N : Opens (Space d)} {χ : C(Space d, ℝ)}
    (hχ : tsupport χ ⊆ (V : Set (Space d))) (h1 : ∀ y ∈ Glu.img φ N, χ y = 1) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (η : Ω → Distribution d)
    (hη : IsAdmissible (E := Space d) η P) :
    ∃ (Q : Measure (Ω × Distribution d)) (f : Ω × Distribution d → C(Space d, ℝ)), IsProbabilityMeasure Q ∧ Plane.Descends P Q Prod.fst ∧
      IsWholeSpaceField (E := Space d) Prod.snd Q ∧ Measurable f ∧ IsRep q φ N P η Q Prod.fst fun ω => ω.2 + Distribution.ofFun ⊤ (f ω) volume ⊤ := by
  obtain ⟨-, k, hk, hw⟩ := hη
  obtain ⟨Q, c, hQ, hD, hG, hc, hR⟩ := rep_whole hd q φ hU hχ h1 P _ hw
  have hm1 : Measurable fun ω : Ω × Distribution d => pushCont φ χ hχ (k ω.1) := (measurable_pushCont φ χ hχ).comp (hk.comp measurable_fst)
  have hR2 := hR.add_cont (f := k) (f' := fun ω => pushCont φ χ hχ (k ω.1)) hm1 fun ω' y hy => pushCont_apply φ hχ _ hy.1 (h1 y hy)
  refine ⟨Q, fun ω => (ContinuousMap.const _ (c ω) + q • lamCont φ χ hχ) + pushCont φ χ hχ (k ω.1), hQ, hD, hG, ?_, hR2.mp, ?_, ?_⟩
  · exact ContinuousMap.measurable_iff_eval.2 fun x => (hc.add_const _).add (ContinuousMap.measurable_iff_eval.1 hm1 x)
  · convert hR2.adm using 2 with ω
    rw [dist_add, add_assoc]
  · filter_upwards [hR2.eq] with ω hω
    rw [dist_add, ← add_assoc, hω, sub_add_cancel]

theorem exists_rep (hd : 3 ≤ d) (q : ℝ) (φ : ConformalDiffeo U V) (hU : IsPreconnected (U : Set (Space d))) {W : Set (Space d)} (hW : IsCompact W) (hWU : W ⊆ U)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (η : Ω → Distribution d) (hη : IsAdmissible (E := Space d) η P) :
    ∃ N : Opens (Space d), W ⊆ N ∧ N ≤ U ∧ ∃ (Q : Measure (Ω × Distribution d)) (f : Ω × Distribution d → C(Space d, ℝ)), IsProbabilityMeasure Q ∧ Plane.Descends P Q Prod.fst ∧
      IsWholeSpaceField (E := Space d) Prod.snd Q ∧ Measurable f ∧ IsRep q φ N P η Q Prod.fst fun ω => ω.2 + Distribution.ofFun ⊤ (f ω) volume ⊤ := by
  obtain ⟨N, χ, hWN, hN, hχ, h1⟩ := exists_cut φ hW hWU
  exact ⟨N, hWN, hN, rep_adm hd q φ hU hχ h1 P η hη⟩

end AllChargeCovariance.Pul
