import SupercriticalLQGUniqueness.B2.PfeLocal.L6Locality

/-!
# Step C11: the finite stage of the locality proof for a general compactly supported cutoff

The library proves locality of subsequential limits (`SupercriticalLQGUniqueness.B2.PfeLocal`) for the heat cutoff only. Here the localized heat field is replaced by a cutoff `J n : DistC → C(ℂ, ℝ)` whose value at `x` depends on the field near `x` (`Cutoff`). The text of the proofs is that of `L6Canon`, `L6Path`, `L6Rel`, `L6StageMain`, `L6Locality`.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory ProbabilityTheory Filter Topology Metric TopologicalSpace
open scoped ENNReal

namespace AlmostSureLFPP.Bor

open SupercriticalLQGUniqueness SupercriticalLQGUniqueness.B2 SupercriticalLQGUniqueness.B2.PfeLocal
open LQGMetric LQGMetric.Blueprint LQGMetric.DFGPS LQGMetric.DFGPS.L217 LQGMetric.GM.Bilip
open LQGMetric.LFPP PfeWeyl
open Uniqueness.Toolkit.CompactPathInfimum

/-- **A sequence of local linear cutoffs** `J n`, local at distance `√(e n)`. -/
structure Cutoff (J : ℕ → DistC → C(ℂ, ℝ)) (e : ℕ → Set.Ioi (0 : ℝ)) : Prop where
  meas : ∀ n, Measurable (J n)
  sub : ∀ n f (w : C(ℂ, ℝ)), J n (f - ofCont w) = J n f - J n (ofCont w)
  const : ∀ n f (c : ℝ), J n (addConst f c) = J n f + ContinuousMap.const ℂ c
  loc : ∀ n (U : Opens ℂ) (f f' : DistC), restrictTo U f = restrictTo U f' → ∀ x, closedBall x (Real.sqrt (e n)) ⊆ U → J n f x = J n f' x
  conv : ∀ w : C(ℂ, ℝ), Tendsto (fun n => J n (ofCont w)) atTop (𝓝 w)

/-- **Locality of the weighted localized observables.** -/
theorem b6_obs_congr_of_restrictTo (ξ : ℝ) (a : Set.Ioi (0 : ℝ)) {U : Opens ℂ} {ε : ℝ}
    (hε : 0 < ε) {j : DistC → C(ℂ, ℝ)} (hj : ∀ (f f' : DistC), restrictTo U f = restrictTo U f' → ∀ x, closedBall x (Real.sqrt ε) ⊆ U → j f x = j f' x) {d : L5Code} (h : l6Act U ε d) {f f' : DistC}
    (he : restrictTo U f = restrictTo U f') (W : C(ℂ, ℝ)) :
    l5Obs (PfeWeyl.normalizedLFPPMetric ξ a (j f + W)) d =
      l5Obs (PfeWeyl.normalizedLFPPMetric ξ a (j f' + W)) d := by
  unfold l5Obs
  refine (l6_compactPathInf_lfpp_congr ξ a isOpen_thickening (fun x hx => ?_)
    (self_subset_thickening (Real.sqrt_pos.2 hε) _)).symm
  simp only [ContinuousMap.add_apply]
  rw [hj f f' he x (l6Act_ball h hx)]

/-- The local functional behind `b6An`/`b6Bn`. -/
def b6ObsFn (ξ : ℝ) (a : Set.Ioi (0 : ℝ)) (U : Set ℂ) (ε : Set.Ioi (0 : ℝ)) (j : DistC → C(ℂ, ℝ)) (W : ℕ → C(ℂ, ℝ))
    (f : DistC) : L5Code × ℕ → ℝ≥0∞ := by
  classical
  exact fun dj => if l6Act U ε dj.1 then
    l5Obs (PfeWeyl.normalizedLFPPMetric ξ a (j f + W dj.2)) dj.1 else 0

theorem measurable_b6ObsFn (ξ : ℝ) (a : Set.Ioi (0 : ℝ)) (U : Set ℂ) (ε : Set.Ioi (0 : ℝ)) {j : DistC → C(ℂ, ℝ)} (hj : Measurable j)
    (W : ℕ → C(ℂ, ℝ)) : Measurable (b6ObsFn ξ a U ε j W) := by
  classical
  refine measurable_pi_iff.2 fun dj => ?_
  by_cases h : l6Act U ε dj.1
  · have e : (fun f => b6ObsFn ξ a U ε j W f dj) = fun f =>
        l5Obs (PfeWeyl.normalizedLFPPMetric ξ a (j f + W dj.2)) dj.1 := by
      funext f; simp only [b6ObsFn, h, ite_true]
    rw [e]
    refine (measurable_l5Obs dj.1).comp (PfeAxioms.measurable_normalizedLFPPMetric_comp ξ a ?_)
    intro z
    simp only [ContinuousMap.add_apply]
    exact ((continuous_eval_const z).measurable.comp hj).add_const _
  · have e : (fun f => b6ObsFn ξ a U ε j W f dj) = fun _ => 0 := by
      funext f; simp only [b6ObsFn, h, ite_false]
    rw [e]; exact measurable_const

theorem b6ObsFn_congr (ξ : ℝ) (a : Set.Ioi (0 : ℝ)) (U : Opens ℂ) (ε : Set.Ioi (0 : ℝ)) {j : DistC → C(ℂ, ℝ)} (hj : ∀ (f f' : DistC), restrictTo U f = restrictTo U f' → ∀ x, closedBall x (Real.sqrt ε) ⊆ U → j f x = j f' x)
    (W : ℕ → C(ℂ, ℝ)) {f f' : DistC} (he : restrictTo U f = restrictTo U f') :
    b6ObsFn ξ a U ε j W f = b6ObsFn ξ a U ε j W f' := by
  classical
  funext dj
  by_cases h : l6Act U ε dj.1
  · simp only [b6ObsFn, h, ite_true]
    exact b6_obs_congr_of_restrictTo ξ a ε.2 hj h he _
  · simp only [b6ObsFn, h, ite_false]

/-- The A-side functional (no weight). -/
def b6AFn (ξ : ℝ) (a : Set.Ioi (0 : ℝ)) (U : Set ℂ) (ε : Set.Ioi (0 : ℝ)) (j : DistC → C(ℂ, ℝ)) (f : DistC) : L6T1 :=
  fun d => b6ObsFn ξ a U ε j (fun _ => 0) f (d, 0)

theorem measurable_b6AFn (ξ : ℝ) (a : Set.Ioi (0 : ℝ)) (U : Set ℂ) (ε : Set.Ioi (0 : ℝ)) {j : DistC → C(ℂ, ℝ)} (hj : Measurable j) :
    Measurable (b6AFn ξ a U ε j) :=
  measurable_pi_iff.2 fun d => (measurable_pi_apply (d, 0)).comp (measurable_b6ObsFn _ _ _ _ hj _)

theorem b6AFn_congr (ξ : ℝ) (a : Set.Ioi (0 : ℝ)) (U : Opens ℂ) (ε : Set.Ioi (0 : ℝ)) {j : DistC → C(ℂ, ℝ)} (hj : ∀ (f f' : DistC), restrictTo U f = restrictTo U f' → ∀ x, closedBall x (Real.sqrt ε) ⊆ U → j f x = j f' x)
    {f f' : DistC} (he : restrictTo U f = restrictTo U f') :
    b6AFn ξ a U ε j f = b6AFn ξ a U ε j f' := by
  funext d; simp only [b6AFn, b6ObsFn_congr ξ a U ε hj (fun _ => 0) he]

/-- **A-side observables** at stage `n`. -/
def b6An (ξ : ℝ) (a : ℕ → Set.Ioi (0 : ℝ)) (J : ℕ → DistC → C(ℂ, ℝ)) (e : ℕ → Set.Ioi (0 : ℝ)) (S : L6Geo)
    (n : ℕ) (g : DistC) : L6T1 :=
  b6AFn ξ (a n) S.V₁ (e n) (J n) (S.ren g)

/-- **B-side observables** at stage `n` (weights `l6W R j`). -/
def b6Bn (ξ : ℝ) (a : ℕ → Set.Ioi (0 : ℝ)) (J : ℕ → DistC → C(ℂ, ℝ)) (e : ℕ → Set.Ioi (0 : ℝ)) (S : L6Geo)
    (g₀ : L6S → DistC) (n : ℕ) (g : DistC) : L6T2 :=
  b6ObsFn ξ (a n) S.U₁ (e n) (J n) (l6W S.R) (S.N2 g₀ g)

theorem b6An_apply {ξ : ℝ} {a : ℕ → Set.Ioi (0 : ℝ)} {J : ℕ → DistC → C(ℂ, ℝ)} {e : ℕ → Set.Ioi (0 : ℝ)}
    {S : L6Geo} {n : ℕ} {d : L5Code} (h : l6Act S.V₁ (e n) d) (g : DistC) :
    b6An ξ a J e S n g d = l5Obs (PfeWeyl.normalizedLFPPMetric ξ (a n)
      (J n (S.ren g) + 0)) d := by
  classical
  simp only [b6An, b6AFn, b6ObsFn, h, ite_true]

theorem b6Bn_apply {ξ : ℝ} {a : ℕ → Set.Ioi (0 : ℝ)} {J : ℕ → DistC → C(ℂ, ℝ)} {e : ℕ → Set.Ioi (0 : ℝ)}
    {S : L6Geo} {g₀ : L6S → DistC} {n : ℕ} {d : L5Code} (h : l6Act S.U₁ (e n) d) (j : ℕ)
    (g : DistC) :
    b6Bn ξ a J e S g₀ n g (d, j) = l5Obs (PfeWeyl.normalizedLFPPMetric ξ (a n)
      (J n (S.N2 g₀ g) + l6W S.R j)) d := by
  classical
  simp only [b6Bn, b6ObsFn, h, ite_true]

theorem measurable_b6An (ξ : ℝ) (a : ℕ → Set.Ioi (0 : ℝ)) (J : ℕ → DistC → C(ℂ, ℝ))
    {e : ℕ → Set.Ioi (0 : ℝ)} (hJ : Cutoff J e) (S : L6Geo) (n : ℕ) : Measurable (b6An ξ a J e S n) :=
  (measurable_b6AFn _ _ _ _ (hJ.meas n)).comp S.measurable_ren

/-- `σ(Aₙ) ≤ σ(ren|_{V₁})`. -/
theorem b6_comap_An_le (ξ : ℝ) (a : ℕ → Set.Ioi (0 : ℝ)) (J : ℕ → DistC → C(ℂ, ℝ)) {e : ℕ → Set.Ioi (0 : ℝ)} (hJ : Cutoff J e)
    (S : L6Geo) (n : ℕ) :
    MeasurableSpace.comap (b6An ξ a J e S n) inferInstance ≤ fieldSigma S.ren S.V₁ :=
  comap_le_fieldSigma_of_local (measurable_b6AFn ξ (a n) S.V₁ (e n) (hJ.meas n)) S.V₁
    (fun _ _ he => b6AFn_congr ξ (a n) S.V₁ (e n) (hJ.loc n S.V₁) he) S.ren

/-- **The finite stage on the canonical space** (DFGPS T:1220–1235). -/
theorem b6_canonical {μ : Measure DistC} [IsProbabilityMeasure μ] (hμ : IsNormalizedWPGFF id μ)
    (ξ : ℝ) (a : ℕ → Set.Ioi (0 : ℝ)) (J : ℕ → DistC → C(ℂ, ℝ)) {e : ℕ → Set.Ioi (0 : ℝ)} (hJ : Cutoff J e) (S : L6Geo) :
    ∃ g₀ : L6S → DistC, Measurable g₀ ∧
      (∀ n, Indep ((l6G S).comap (pairJ ⊤) ⊔
          MeasurableSpace.comap (b6An ξ a J e S n) inferInstance)
        ((l6H S g₀).comap (pairJ ⊤) ⊔ MeasurableSpace.comap (b6Bn ξ a J e S g₀ n) inferInstance)
        μ) ∧
      (l6G S).comap (pairJ ⊤) ≤ l6Germ S ∧
      MeasurableSpace.comap (normField (pairJInv ⊤) S.z S.r) inferInstance ≤
        l6G S ⊔ l6H S g₀ := by
  set X : DistC → L6S := pairJ ⊤ with hXdef
  have hrec := isNormalizedAt_recenter hμ.1 S.hr S.z
  have hrenwp : IsWholePlaneGFF S.ren μ := hrec.1
  have hrenn : ∀ᵐ g ∂μ, circleAvg (S.ren g) S.r S.z = 0 := hrec.2
  obtain ⟨hh, hz, hsum, hharm, ⟨G₀, hG₀m, hG₀ae⟩, -, -, -, hind⟩ :=
    markov_normAt MarkovFinal.lmLem2_1 μ S.ren hrenwp S.hr S.z hrenn S.Uc S.disjoint_Uc_sphere
  have hUcc : ((S.Uc : Set ℂ))ᶜ = closure (S.V₁ : Set ℂ) := compl_compl _
  rw [hUcc] at hG₀m hind
  set N : L6S → DistC := normField (pairJInv ⊤) S.z S.r with hNdef
  have hNX : ∀ g, N (X g) = S.ren g := fun g =>
    normField_pairJInv_pairJ (h := (id : DistC → DistC)) S.z S.r g
  have hNm : Measurable N := isGFFPlusBddCont_normField_pairJInv_measurable S
  -- the harmonic part as a function of the coordinates (Doob–Dynkin)
  have hGX : l6Germ S ≤ MeasurableSpace.comap X (l6G S) := by
    intro s hs
    have hle : MeasurableSpace.comap (fun g => pairJ ⊤ (S.ren g)) MeasurableSpace.pi ≤
        MeasurableSpace.comap X MeasurableSpace.pi := by
      rw [show (fun g => pairJ ⊤ (S.ren g)) = (fun x => pairJ ⊤ (N x)) ∘ X from
        funext fun g => by simp only [Function.comp, hNX], ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono ((measurable_pairJ ⊤).comp hNm).comap_le
    obtain ⟨t, ht, rfl⟩ := hle s (fieldSigmaClosed_le_comap_pairJ _ _ s hs)
    exact ⟨t, MeasurableSpace.measurableSet_inf.2 ⟨hs, ht⟩, rfl⟩
  obtain ⟨g₀, hg, hG₀eq⟩ := Measurable.exists_eq_measurable_comp (mY := l6G S)
    (hG₀m.mono hGX le_rfl)
  have hae : hh =ᵐ[μ] fun g => g₀ (X g) := hG₀ae.trans (EventuallyEq.of_eq hG₀eq)
  have hgm : Measurable g₀ := hg.mono (l6G_le S) le_rfl
  -- the zero-boundary part as a function of the coordinates
  set hz' : DistC → DistC := fun g => S.ren g - g₀ (X g) with hz'def
  have hz'ae : hz' =ᵐ[μ] hz := by
    filter_upwards [hae] with g hg'
    simp only [hz'def, hsum g]
    rw [show g₀ (X g) = hh g from hg'.symm]
    exact add_sub_cancel_left _ _
  have hind' : Indep (MeasurableSpace.comap hz' inferInstance) (l6Germ S) μ :=
    indep_of_le_aeClosure hind (L219.comap_le_aeClosure_of_ae_eq (comap_measurable hz) hz'ae)
      (le_aeClosure _)
  -- `ren − Fb = h̊` on `U₁`
  have hagree : ∀ᵐ g ∂μ, ∀ ψ : TestC, tsupport (ψ : ℂ → ℝ) ⊆ (S.U₁ : Set ℂ) →
      S.N2 g₀ g ψ = hz' g ψ := by
    have H := (exists_harmFun (P := μ) (h' := S.ren) (U := S.Uc) hsum hharm hae S.hφc S.hδ
      S.hφU S.hφ1).2
    filter_upwards [H, hz'ae] with g hg' hg''
    intro ψ hψ
    have := hg' ψ hψ
    simp only [L6Geo.N2, L6Geo.Fb]
    rw [this, hg'']
  -- Step 2: the stage independence
  have hL : ∀ n, (l6G S).comap X ⊔ MeasurableSpace.comap (b6An ξ a J e S n) inferInstance ≤
      l6Germ S :=
    fun n => sup_le ((MeasurableSpace.comap_mono inf_le_left).trans MeasurableSpace.comap_map_le)
      ((b6_comap_An_le ξ a J hJ S n).trans (fieldSigma_le_fieldSigmaClosed_of_subset _ subset_closure))
  have hR : ∀ n, (l6H S g₀).comap X ⊔ MeasurableSpace.comap (b6Bn ξ a J e S g₀ n) inferInstance ≤
      aeClosure μ (MeasurableSpace.comap hz' inferInstance) := by
    intro n
    refine sup_le ?_ ?_
    · refine le_trans ?_ (le_aeClosure _)
      unfold l6H
      rw [MeasurableSpace.comap_comp]
      have : (fun x => N x - g₀ x) ∘ X = hz' := funext fun g => by
        simp only [Function.comp, hNX, hz'def]
      rw [this]
    · have hloc := comap_le_fieldSigma_of_local (measurable_b6ObsFn ξ (a n) S.U₁ (e n) (hJ.meas n)
        (l6W S.R)) S.U₁ (fun f f' he => b6ObsFn_congr ξ (a n) S.U₁ (e n) (hJ.loc n S.U₁) (l6W S.R) he)
        (S.N2 g₀)
      refine hloc.trans (comap_le_aeClosure_of_restrictTo_ae_eq ?_)
      filter_upwards [hagree] with g hg'
      ext φ
      show S.N2 g₀ g (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := S.U₁) (Ω₂ := ⊤) φ) =
        hz' g (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := S.U₁) (Ω₂ := ⊤) φ)
      refine hg' _ ?_
      have e'' : ((TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := S.U₁) (Ω₂ := ⊤) φ :
          TestC) : ℂ → ℝ) = φ := by
        rw [TestFunction.monoCLM_apply]
        simp only [le_refl, le_top, and_self, ite_true]
      rw [e'']
      exact φ.tsupport_subset
  refine ⟨g₀, hgm, fun n => ?_,
    (MeasurableSpace.comap_mono inf_le_left).trans MeasurableSpace.comap_map_le, ?_⟩
  · exact indep_of_le_aeClosure hind'.symm ((hL n).trans (le_aeClosure _)) (hR n)
  · -- `N = g₀ + (N − g₀)`
    have hk : Measurable[l6G S ⊔ l6H S g₀] fun x => g₀ x + (N x - g₀ x) :=
      (@measurable_distOn_iff _ L6S (l6G S ⊔ l6H S g₀) _).2 fun ψ => by
        show Measurable[l6G S ⊔ l6H S g₀] fun x => g₀ x ψ + (N x - g₀ x) ψ
        exact (((measurable_distOn_apply ψ).comp hg).mono le_sup_left le_rfl).add
          (((measurable_distOn_apply ψ).comp (comap_measurable (fun x => N x - g₀ x))).mono
            le_sup_right le_rfl)
    have e' : (fun x => g₀ x + (N x - g₀ x)) = N := funext fun x => add_sub_cancel _ _
    rw [e'] at hk
    exact hk.comap_le

end AlmostSureLFPP.Bor
