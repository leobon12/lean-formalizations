import AlmostSureLFPP.BorRun

/-!
# Step C11: the limit agrees on conditional copies

`Run.copy`: for two conditionally independent copies of the coupling with the same field `h'`, the limits `Z` agree. Locality (`b6_obsLocality`, `Cfg.sand`) and `l5_copy_eq_of_obsLocality`, after the change of normalization `sa`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open LQGMetric (DistC normGFFLaw)
open SupercriticalLQGUniqueness.B2.PfeLocal
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Bor

variable {ψ q : ℝ} {D : Distribution 2 → LSCMetric (Space 2)} {f : ℕ → C(Space 2, ℝ)} {κ : ℕ → Mollifier 2} {ε : ℕ → Scale} {a ρ : ℕ → ℝ} {CE Cs C : ℝ}
  {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {hN : ℕ → Ω' → DistC} {h' : Ω' → DistC} {Z : Ω' → ℕ → LSC 2}

local instance borMeasurableSpaceLSC2 : MeasurableSpace (LSC 2) := borel _
local instance borBorelSpaceLSC2 : BorelSpace (LSC 2) := ⟨rfl⟩

theorem Run.sub (r : Run ψ D f κ ε a C P' hN h' Z) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) : Run ψ D f (fun n => κ (s n)) (fun n => ε (s n)) (fun n => a (s n)) C P' (fun n => hN (s n)) h' Z :=
  ⟨r.coup.sub hs, r.nrm, r.mZ, r.lim.mono fun _ h => h.comp hs, r.cfg.mono fun _ h => h.sub hs, r.comp⟩

/-- the weighted limits are the weighted metrics -/
theorem Run.all (r : Run ψ D f κ ε a C P' hN h' Z) (hb : ∀ i, ∃ B, ∀ x, |f i x| ≤ B) : ∀ᵐ ω ∂P', ∃ M : LSCMetric (Space 2), (∀ p, M p = Z ω 0 p) ∧ ∀ i p, Z ω i p = expWeight ψ (wt f i) M p := by
  have : TopologicalSpace.MetrizableSpace (LSC 2) := (Appendix.epigraph_topology (Space 2 × Space 2)).2.1
  filter_upwards [r.lim, r.cfg] with ω h1 h2
  refine ⟨h2.met, fun _ => rfl, fun i => ?_⟩
  have hw : ∃ B, ∀ x, |wt f i x| ≤ B := by
    cases i with
    | zero => exact ⟨0, fun x => by change |(0 : ℝ)| ≤ 0; simp⟩
    | succ i => exact hb i
  obtain ⟨B, hB⟩ := hw
  obtain ⟨E, h3, h4⟩ := h2.all hB
  have h5 : Z ω i = E := tendsto_nhds_unique ((tendsto_pi_nhds.1 h1) i) h4
  intro p
  rw [h5]; exact h3 p

theorem eq_of_met {M M' : LSCMetric (Space 2)} (h : ∀ p, M p = M' p) : M = M' := LSCMetric.isEmbedding_toEpigraph.injective (Subtype.ext (funext h))

theorem Run.copy [StandardBorelSpace Ω'] [Nonempty Ω'] (r : Run ψ D f κ ε a C P' hN h' Z) (h : Dat ψ q D f κ ε a ρ CE Cs) (hC : 1 ≤ C) : ∀ᵐ p ∂(l4Copy P' h' r.coup.m'), Z p.1 = Z p.2 := by
  classical
  have : TopologicalSpace.MetrizableSpace (LSC 2) := (Appendix.epigraph_topology (Space 2 × Space 2)).2.1
  have : IsProbabilityMeasure normGFFLaw := isProb
  have hψ := h.pos
  obtain ⟨s, hs, hsa⟩ := r.coup.sub_real (f := fun _ => sa) fun _ => measurable_sa
  have r2 := r.sub hs.tendsto_atTop
  have hd := h.sub hs.tendsto_atTop
  -- the fields with the other normalization
  set χ : ℕ → DistC → C(Space 2, ℝ) := fun n g => nfld ψ (a (s n)) (mollifiedField (κ (s n)) (ε (s n)) (back g)) with hχ
  have hχm : ∀ n, Measurable (χ n) := fun n => ((measurable_mollifiedField _ _).comp measurable_back).sub_const _
  have hY0 : ∀ᵐ ω ∂P', ∃ Y : LSC 2, Cfg ψ (fun n => χ n (hN (s n) ω)) Y (D (kk (h' ω))) ∧ ∀ p, Y p = ENNReal.ofReal (Real.exp (ψ * sa (h' ω))) * Z ω 0 p := by
    filter_upwards [r2.cfg, hsa] with ω h1 h2
    obtain ⟨L', h3, h4⟩ := h1.consts (h2 0)
    refine ⟨L', ?_, h4⟩
    have e : (fun n => χ n (hN (s n) ω)) = fun n => fl ψ (fun n => κ (s n)) (fun n => ε (s n)) (fun n => a (s n)) n (hN (s n) ω) + ContinuousMap.const _ (sa (hN (s n) ω)) := funext fun n => by
      rw [fl, nfld_kk, add_assoc]
      ext x
      change _ = _ + (-sa (hN (s n) ω) + sa (hN (s n) ω))
      rw [neg_add_cancel, add_zero]
    rw [e]; exact h3
  obtain ⟨Y, hY⟩ : ∃ Y : Ω' → LSC 2, ∀ᵐ ω ∂P', Cfg ψ (fun n => χ n (hN (s n) ω)) (Y ω) (D (kk (h' ω))) ∧ ∀ p, Y ω p = ENNReal.ofReal (Real.exp (ψ * sa (h' ω))) * Z ω 0 p :=
    ⟨fun ω => if h : ∃ Y : LSC 2, Cfg ψ (fun n => χ n (hN (s n) ω)) Y (D (kk (h' ω))) ∧ ∀ p, Y p = ENNReal.ofReal (Real.exp (ψ * sa (h' ω))) * Z ω 0 p then h.choose else Z ω 0,
      hY0.mono fun ω h => by simp only [dite_eq_left h]; exact h.choose_spec⟩
  have hYm : AEMeasurable Y P' := aemeasurable_of_tendsto_metrizable_ae atTop (f := fun n ω => pLSC ψ (χ n (hN (s n) ω))) (fun n => ((Ner.measurable_pLSC ψ).comp ((hχm n).comp (r.coup.mN _))).aemeasurable) (hY.mono fun ω h => h.1.conv)
  obtain ⟨M, hM, hMe⟩ := lift hYm (hY.mono fun ω h => ⟨h.1.met, rfl⟩)
  have hMm : ∀ᵐ ω ∂P', ∃ h : Cfg ψ (fun n => χ n (hN (s n) ω)) (Y ω) (D (kk (h' ω))), M ω = h.met := by
    filter_upwards [hY, hMe] with ω h1 h2
    exact ⟨h1.1, LSCMetric.isEmbedding_toEpigraph.injective h2⟩
  have hMp : ∀ᵐ ω ∂P', ∀ p, M ω p = ENNReal.ofReal (Real.exp (ψ * sa (h' ω))) * Z ω 0 p := by
    filter_upwards [hY, hMm] with ω h1 ⟨h2, h3⟩ p
    rw [h3]; exact h1.2 p
  have hLm : Measurable fun ω => toPl (M ω) := continuous_toPl.measurable.comp hM
  -- locality
  have hq0 : ∀ n, 0 < (ε (s n)).1 * (1 + ρ (s n)) := fun n => mul_pos (ε (s n)).2 (by linarith [h.ρ0 (s n)])
  let e : ℕ → Ioi (0 : ℝ) := fun n => ⟨((ε (s n)).1 * (1 + ρ (s n))) ^ 2, by have := hq0 n; exact pow_pos this 2⟩
  have he0 : Tendsto (fun n => (e n : ℝ)) atTop (𝓝 0) := by simpa using hd.small.pow 2
  have hcut : Cutoff (fun n => J (κ (s n)) (ε (s n))) e := cutoff_J hd.supp (fun n => Real.sqrt_sq (hq0 n).le) he0
  have hloc := b6_obsLocality ⟨ψ, hψ⟩ (fun n => ⟨a (s n), h.a0 _⟩) _ e hcut he0 P' h' r.nrm (fun n => hN (s n)) r2.coup.mN r2.coup.lN
    (SupercriticalLQGUniqueness.B2.DG20Lim.ae_pairing_tendsto_of_ae_tendsto r2.coup.conv) (fun ω => toPl (M ω)) hLm
    (hMm.mono fun ω ⟨h1, h2⟩ => by
      have := tendsto_plM (M := M ω) (fun p => by rw [h2]; rfl) h1.conv
      exact this.congr fun n => toPl_plM hψ ⟨a (s n), h.a0 _⟩ _)
    (hMm.mono fun ω ⟨h1, h2⟩ => by
      have := h1.sand h.dir h.bdd
      rw [h2]
      refine Eq.mp (congrArg (fun T => Sand T (toPl h1.met)) (funext fun n => ?_)) this
      exact toPl_plM hψ ⟨a (s n), h.a0 _⟩ _)
  -- copies
  have hC0 : (0 : ℝ) < C := one_pos.trans_le hC
  have key : ∀ {w w' : Ω'}, h' w = h' w' → (∀ p, D (kk (h' w)) p ≤ ENNReal.ofReal C * Z w 0 p ∧ Z w 0 p ≤ ENNReal.ofReal C * D (kk (h' w)) p) → (∀ p, D (kk (h' w')) p ≤ ENNReal.ofReal C * Z w' 0 p ∧ Z w' 0 p ≤ ENNReal.ofReal C * D (kk (h' w')) p) →
      (∀ p, M w p = ENNReal.ofReal (Real.exp (ψ * sa (h' w))) * Z w 0 p) → (∀ p, M w' p = ENNReal.ofReal (Real.exp (ψ * sa (h' w'))) * Z w' 0 p) →
      ∀ p, (toPl (M w)).1 p ≤ ((C * C).toNNReal : ℝ≥0) * (toPl (M w')).1 p := fun {w w'} e h1 h2 h3 h4 p => by
    rw [toPl_apply, toPl_apply, h3, h4, e]
    have h5 := (h1 (planeIso p.1, planeIso p.2)).2
    have h6 := (h2 (planeIso p.1, planeIso p.2)).1
    rw [e] at h5
    calc _ ≤ ENNReal.ofReal (Real.exp (ψ * sa (h' w'))) * (ENNReal.ofReal C * (ENNReal.ofReal C * Z w' 0 (planeIso p.1, planeIso p.2))) := by gcongr; exact h5.trans (by gcongr)
      _ = _ := by
        change _ = ENNReal.ofReal (C * C) * _
        rw [ENNReal.ofReal_mul hC0.le]; ring
  have hCN : (1 : ℝ≥0) ≤ (C * C).toNNReal := by
    rw [← Real.toNNReal_one]; exact Real.toNNReal_le_toNNReal (by nlinarith)
  have hsame := l4Copy_same_field P' h' r.coup.m'
  have hcopy := l5_copy_eq_of_obsLocality P' r.nrm.1 hLm (hMm.mono fun ω ⟨h1, h2⟩ => by rw [h2]; exact h1.geo) (C * C).toNNReal hCN (by
    filter_upwards [hsame, l4Copy_ae_fst P' h' r.coup.m' (r.comp.and hMp), l4Copy_ae_snd P' h' r.coup.m' (r.comp.and hMp)] with p h1 h2 h3 q q'
    exact ⟨circDist_le (one_pos.trans_le hCN) (key h1 h3.1 h2.1 h3.2 h2.2) q q', circDist_le (one_pos.trans_le hCN) (key h1.symm h2.1 h3.1 h2.2 h3.2) q q'⟩) hloc
  filter_upwards [hcopy, hsame, l4Copy_ae_fst P' h' r.coup.m' (hMp.and (r.all h.bdd)), l4Copy_ae_snd P' h' r.coup.m' (hMp.and (r.all h.bdd))] with p h1 h2 h3 h4
  have h5 : M p.1 = M p.2 := by rw [← ofPl_toPl (M p.1), ← ofPl_toPl (M p.2)]; exact congrArg Lim.ofPl h1
  have h6 : ∀ x, Z p.1 0 x = Z p.2 0 x := fun x => by
    have h7 := h3.1 x
    rw [h5, h4.1 x, h2] at h7
    exact ((ENNReal.mul_right_inj (by simpa using Real.exp_pos _) ENNReal.ofReal_ne_top).1 h7).symm
  obtain ⟨M1, m1, m2⟩ := h3.2
  obtain ⟨M2, m3, m4⟩ := h4.2
  have h8 : M1 = M2 := eq_of_met fun x => by rw [m1, m3, h6]
  subst h8
  exact funext fun i => Subtype.ext (funext fun x => (m2 i x).trans (m4 i x).symm)

end AlmostSureLFPP.Bor
