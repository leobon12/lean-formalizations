import AlmostSureLFPP.BorStage

/-! # Step C11: locality of the observables of the limit, for a general cutoff (after `L6Locality`) -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory ProbabilityTheory Filter Topology Metric TopologicalSpace
open scoped ENNReal

namespace AlmostSureLFPP.Bor

open SupercriticalLQGUniqueness SupercriticalLQGUniqueness.B2 SupercriticalLQGUniqueness.B2.PfeLocal
open LQGMetric LQGMetric.Blueprint LQGMetric.DFGPS LQGMetric.DFGPS.L217 LQGMetric.GM.Bilip
open LQGMetric.LFPP PfeWeyl
open Uniqueness.Toolkit.CompactPathInfimum

/-- **`Inputs.L5ObsLocality` for the DG20 coupling, without `SubseqLimit`**. -/
theorem b6_obsLocality (ξ : Set.Ioi (0 : ℝ)) (a : ℕ → Set.Ioi (0 : ℝ)) (J : ℕ → DistC → C(ℂ, ℝ))
    (e : ℕ → Set.Ioi (0 : ℝ)) (hJ : Cutoff J e) (he : Tendsto (fun n => (e n : ℝ)) atTop (𝓝 0))
    {Ω' : Type} [MeasurableSpace Ω'] [StandardBorelSpace Ω']
    (P' : Measure Ω') [IsProbabilityMeasure P']
    (h' : Ω' → DistC) (hh' : IsNormalizedWholePlaneGFF h' P')
    (hN : ℕ → Ω' → DistC) (hNm : ∀ n, Measurable (hN n))
    (hNlaw : ∀ n, P'.map (hN n) = normGFFLaw)
    (hpair : ∀ φ : TestC, ∀ᵐ ω ∂P', Tendsto (fun n => hN n ω φ) atTop (𝓝 (h' ω φ)))
    (L : Ω' → LSCMetric) (hL : Measurable L)
    (hconv : ∀ᵐ ω ∂P', Tendsto (fun n =>
      PfeWeyl.normalizedLFPPMetric ξ (a n) (J n (hN n ω))) atTop (𝓝 (L ω)))
    (hsmall : ∀ᵐ ω ∂P', Sand (fun n => normalizedLFPPMetric ξ (a n) (J n (hN n ω))) (L ω)) :
    Inputs.L5ObsLocality P' h' L := by
  have hold := Uniqueness.Toolkit.AnnulusIteration.normalized_old_of_new hh'
  have hlaw : normGFFLaw = P'.map h' := GM.normGFFLaw_eq hold
  have hh'm : Measurable h' := hold.1.measurable
  have hμ : IsNormalizedWPGFF id normGFFLaw := by
    rw [hlaw]
    exact ⟨GM.isWholePlaneGFF_id_map hold.1, (ae_map_iff hh'm.aemeasurable
      (measurableSet_eq_fun (measurable_circleAvg_left 1 0) measurable_const)).2 hold.2⟩
  have : IsProbabilityMeasure (normGFFLaw : Measure DistC) := by
    rw [hlaw]; exact (Measure.isProbabilityMeasure_map_iff hh'm.aemeasurable).2 inferInstance
  have hξ : (0 : ℝ) ≤ ξ := le_of_lt ξ.2
  intro W
  change CondIndepEv (fieldSigma h' W) (l5ObsSigma L W) (l6σB' h' L W) P'
  have hG'm : fieldSigma h' W ≤ (inferInstance : MeasurableSpace Ω') :=
    (LM.fieldSigma_le_comapH h' W).trans hh'm.comap_le
  have hB'm : l6σB' h' L W ≤ (inferInstance : MeasurableSpace Ω') :=
    sup_le ((iInf₂_le 1 one_pos).trans ((LM.fieldSigma_le_comapH h' _).trans hh'm.comap_le))
      (l5ObsSigma_le hL _)
  by_cases hW0 : (W : Set ℂ) = ∅
  · -- the trivial case
    have hA : l5ObsSigma L W ≤ aeClosure P' (fieldSigma h' W) := by
      refine iSup₂_le fun c hc => ?_
      have hc' : l5Rect c.1 = ∅ := Set.subset_eq_empty hc hW0
      have : (fun ω => l5Obs (L ω) c) = fun _ => ⊤ := funext fun ω => l6_obs_empty (L ω) hc'
      rw [this, MeasurableSpace.comap_const]; exact bot_le
    exact condIndepEv_of_le_aeClosure hG'm hA (hB'm.trans (le_aeClosure _))
  obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.2 hW0
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 W.isOpen z hz
  have hρ : 0 < ε / 2 := half_pos hε
  obtain ⟨j₀, hj₀⟩ := exists_l6Exh_of_compact (isCompact_closedBall z (ε / 2)) W.isOpen
    ((closedBall_subset_ball (half_lt_self hε)).trans hεW)
  -- one exhaustion level
  have hj : ∀ j : ℕ, CondIndepEv (fieldSigma h' W) (l5ObsSigma L (l6Exh W (j₀ + j)))
      (l6σB' h' L W) P' := by
    intro j
    have hball : closedBall z (ε / 2) ⊆ l6Exh W (j₀ + j) :=
      hj₀.trans (l6Exh_mono W (Nat.le_add_right _ _))
    have hV₁W : closure (l6Exh W (j₀ + j)) ⊆ (W : Set ℂ) := closure_l6Exh_subset _ _
    have hV₁c : IsCompact (closure (l6Exh W (j₀ + j))) := isCompact_closure_l6Exh _ _
    have hUco : IsOpen (closure (l6Exh W (j₀ + j)))ᶜ := isClosed_closure.isOpen_compl
    -- the stage data
    have hstage : ∀ k : ℕ, ∃ S : L6Geo, S.z = z ∧ S.r = ε / 2 ∧
        (S.V₁ : Set ℂ) = l6Exh W (j₀ + j) ∧
        (S.U₁ : Set ℂ) = l6Exh (closure (l6Exh W (j₀ + j)))ᶜ k := by
      intro k
      obtain ⟨φ, U₁', δ, hφc, -, hKU₁', hφ1', hδ, hφU⟩ := exists_bump_of_isCompact
        (isCompact_closure_l6Exh (closure (l6Exh W (j₀ + j)))ᶜ k) hUco
        (closure_l6Exh_subset _ k)
      refine ⟨⟨z, ε / 2, hρ, ⟨l6Exh W (j₀ + j), isOpen_l6Exh _ _⟩, hball,
        ⟨l6Exh (closure (l6Exh W (j₀ + j)))ᶜ k, isOpen_l6Exh _ _⟩, φ, hφc, δ, hδ, hφU,
        fun x hx => hφ1' x (hKU₁' (subset_closure hx)), (j₀ + j : ℕ) + k, ?_, ?_⟩,
        rfl, rfl, rfl, rfl⟩
      · exact (l6Exh_subset_closedBall _ _).trans (closedBall_subset_closedBall (by
          push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))
      · exact (l6Exh_subset_closedBall _ _).trans (closedBall_subset_closedBall (by
          push_cast; linarith [(Nat.cast_nonneg (j₀ + j) : (0 : ℝ) ≤ (j₀ + j : ℕ))]))
    choose S hSz hSr hSV hSU using hstage
    have hGeq : ∀ k, l6G (S k) = l6G (S 0) := by
      intro k; unfold l6G l6Germ L6Geo.ren; rw [hSz, hSz, hSr, hSr, hSV, hSV]
    have hk : ∀ k, CondIndepEv (l6σG₀ (S 0) h') (l6σA₀ (ξ : ℝ) z (ε / 2) (l6Exh W (j₀ + j)) h' L)
        (l6σBk h' L (l6Exh (closure (l6Exh W (j₀ + j)))ᶜ k)) P' := by
      intro k
      have H := b6_stage hξ a J e hJ he hμ hh'm hlaw.symm hNm hNlaw hpair hL hconv hsmall (S k)
      rw [hGeq k] at H
      simp only [L6Geo.cA, hSz, hSr, hSV, hSU] at H
      exact H
    have hG₀m : l6σG₀ (S 0) h' ≤ (inferInstance : MeasurableSpace Ω') :=
      (MeasurableSpace.comap_mono (l6G_le _)).trans ((measurable_pairJ ⊤).comp hh'm).comap_le
    have hcA : Measurable fun ω => ENNReal.ofReal (Real.exp (-((ξ : ℝ) *
        circleAvg (h' ω) (ε / 2) z))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (((measurable_circleAvg_left (ε / 2) z).comp hh'm).const_mul _).neg)
    have hA₀m : l6σA₀ (ξ : ℝ) z (ε / 2) (l6Exh W (j₀ + j)) h' L ≤
        (inferInstance : MeasurableSpace Ω') :=
      iSup₂_le fun d _ => (hcA.mul ((measurable_l5Obs d).comp hL)).comap_le
    have hBkm : ∀ k, l6σBk h' L (l6Exh (closure (l6Exh W (j₀ + j)))ᶜ k) ≤
        (inferInstance : MeasurableSpace Ω') := fun k =>
      sup_le ((measurable_pairJ ⊤).comp hh'm).comap_le (l5ObsSigma_le hL _)
    have hBmono : Monotone fun k => l6σBk h' L (l6Exh (closure (l6Exh W (j₀ + j)))ᶜ k) :=
      fun k k' hkk' => sup_le_sup_left (l5ObsSigma_mono L (l6Exh_mono _ hkk')) _
    have hlim := condIndepEv_iSup_of_monotone hG₀m (fun _ => hA₀m) hBkm monotone_const hBmono hk
    rw [iSup_const] at hlim
    -- weak union to the field on `W`
    have hS0' : sphere (S 0).z (S 0).r ⊆ (W : Set ℂ) := by
      rw [hSz, hSr]
      exact sphere_subset_closedBall.trans (hball.trans (subset_closure.trans hV₁W))
    have h1 : l6σG₀ (S 0) h' ≤ aeClosure P' (fieldSigma h' W) :=
      (l6_G_le_fieldSigma (S 0) h' (by rw [hSV]; exact hV₁W) (by rw [hSV]; exact hV₁c)).trans
        (le_aeClosure _)
    have h2 : fieldSigma h' W ≤ aeClosure P'
        ((⨆ k, l6σBk h' L (l6Exh (closure (l6Exh W (j₀ + j)))ᶜ k)) ⊔ l6σG₀ (S 0) h') := by
      refine le_trans ?_ (le_aeClosure _)
      exact ((LM.fieldSigma_le_comapH h' W).trans (l6_comap_le_pairJ h')).trans
        ((le_sup_left.trans (le_iSup (fun k => l6σBk h' L
          (l6Exh (closure (l6Exh W (j₀ + j)))ᶜ k)) 0)).trans le_sup_left)
    have h3 : l5ObsSigma L (l6Exh W (j₀ + j)) ≤ aeClosure P'
        (l6σA₀ (ξ : ℝ) z (ε / 2) (l6Exh W (j₀ + j)) h' L ⊔ fieldSigma h' W) := by
      refine le_trans (iSup₂_le fun d hd => ?_) (le_aeClosure _)
      have hcm : Measurable[fieldSigma h' W] fun ω =>
          ENNReal.ofReal (Real.exp ((ξ : ℝ) * circleAvg (h' ω) (ε / 2) z)) := by
        have := l6_measurable_cA_fieldSigma (S 0) h' hS0'
        simp only [L6Geo.cA, hSz, hSr] at this
        exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (this.const_mul _))
      have hom : Measurable[l6σA₀ (ξ : ℝ) z (ε / 2) (l6Exh W (j₀ + j)) h' L] fun ω =>
          ENNReal.ofReal (Real.exp (-((ξ : ℝ) * circleAvg (h' ω) (ε / 2) z))) * l5Obs (L ω) d :=
        (comap_measurable _).mono (le_iSup₂_of_le (f := fun (d : L5Code)
          (_ : l5Rect d.1 ⊆ l6Exh W (j₀ + j)) => MeasurableSpace.comap (fun ω =>
            ENNReal.ofReal (Real.exp (-((ξ : ℝ) * circleAvg (h' ω) (ε / 2) z))) * l5Obs (L ω) d)
              (inferInstance : MeasurableSpace ℝ≥0∞)) d hd le_rfl) le_rfl
      have hprod : Measurable[l6σA₀ (ξ : ℝ) z (ε / 2) (l6Exh W (j₀ + j)) h' L ⊔ fieldSigma h' W]
          fun ω => ENNReal.ofReal (Real.exp ((ξ : ℝ) * circleAvg (h' ω) (ε / 2) z)) *
            (ENNReal.ofReal (Real.exp (-((ξ : ℝ) * circleAvg (h' ω) (ε / 2) z))) *
              l5Obs (L ω) d) :=
        (hcm.mono le_sup_right le_rfl).mul (hom.mono le_sup_left le_rfl)
      have e1 : (fun ω => ENNReal.ofReal (Real.exp ((ξ : ℝ) * circleAvg (h' ω) (ε / 2) z)) *
          (ENNReal.ofReal (Real.exp (-((ξ : ℝ) * circleAvg (h' ω) (ε / 2) z))) *
            l5Obs (L ω) d)) = fun ω => l5Obs (L ω) d := by
        funext ω
        rw [← mul_assoc, l6_ofReal_exp_mul, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one,
          one_mul]
      rw [e1] at hprod
      exact hprod.comap_le
    have h4 : l6σB' h' L W ≤ aeClosure P'
        ((⨆ k, l6σBk h' L (l6Exh (closure (l6Exh W (j₀ + j)))ᶜ k)) ⊔ fieldSigma h' W) := by
      refine le_trans (sup_le ?_ ?_) (le_aeClosure _)
      · exact ((iInf₂_le 1 one_pos).trans ((LM.fieldSigma_le_comapH h' _).trans
          (l6_comap_le_pairJ h'))).trans ((le_sup_left.trans (le_iSup (fun k => l6σBk h' L
            (l6Exh (closure (l6Exh W (j₀ + j)))ᶜ k)) 0)).trans le_sup_left)
      · refine (l5ObsSigma_mono L (compl_subset_compl.2 (closure_mono
          (subset_closure.trans hV₁W)))).trans ?_
        refine (exists_mem_l6Exh_iSup hUco).trans (iSup_le fun k => ?_)
        exact (le_sup_right.trans (le_iSup (fun k => l6σBk h' L
          (l6Exh (closure (l6Exh W (j₀ + j)))ᶜ k)) k)).trans le_sup_left
    exact L219.condIndepEv_transfer hG₀m hA₀m (iSup_le hBkm) hG'm hlim h1 h2 h3 h4
  -- the monotone limit in the exhaustion
  have hAjm : ∀ j, l5ObsSigma L (l6Exh W (j₀ + j)) ≤ (inferInstance : MeasurableSpace Ω') :=
    fun j => l5ObsSigma_le hL _
  have hAmono : Monotone fun j => l5ObsSigma L (l6Exh W (j₀ + j)) := fun j j' hjj' =>
    l5ObsSigma_mono L (l6Exh_mono W (Nat.add_le_add_left hjj' _))
  have hlim := condIndepEv_iSup_of_monotone hG'm hAjm (fun _ => hB'm) hAmono monotone_const hj
  rw [iSup_const] at hlim
  refine hlim.mono ?_ le_rfl
  refine (exists_mem_l6Exh_iSup W.isOpen).trans (iSup_le fun j => ?_)
  exact (l6ObsSigma_mono_l6Exh L W (Nat.le_add_left j j₀)).trans
    (le_iSup (fun j => l5ObsSigma L (l6Exh W (j₀ + j))) j)

end AlmostSureLFPP.Bor
