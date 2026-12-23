import NonposCharge.Proofs.S08MeanLaw

/-!
# Proposition 8.5 (`prop:conc`), part 10: decomposition of the noise, stationarity

`map_split`: `(x, h^⊥ + ⟨V x, k⟩)` under `γ_N ⊗ law(h^⊥)` has the law of `(ξ, H)`, `ξ_i = W(e_i)`, `h^⊥ = H - ⟨V ξ, k⟩`. `map_sh`: `τ_u H` has the law of `H`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs.Mean

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}

/-- `h^⊥` -/
def perp (S : Setup K P) (e : Fin N → WhiteNoiseIndex d) (ω : Ω) : Fld d := lev S ω + kf K (-Vb e (xi S.W e ω))

theorem measurable_perp (S : Setup K P) (e : Fin N → WhiteNoiseIndex d) : Measurable (perp S e) := by
  refine measurable_pi_iff.2 fun j => ContinuousMap.measurable_iff_eval.2 fun y => ?_
  have h1 : Measurable fun ω => lev S ω j y := (ContinuousMap.measurable_iff_eval.1 (measurable_pi_iff.1 (measurable_lev S) j)) y
  have h2 : Continuous fun x : GSpace N => ⟪-Vb e x, bandKer K 0 (j : ℝ) y⟫ := (Vb e).continuous.neg.inner continuous_const
  exact h1.add (h2.measurable.comp (measurable_xi S.whiteNoise e))

omit [NeZero d] in
theorem measurable_ev (q : ℕ × Space d) : Measurable fun f : Fld d => f q.1 q.2 := ((continuous_apply q.1).eval continuous_const).measurable

omit [NeZero d] in
theorem measurable_addV (e : Fin N → WhiteNoiseIndex d) : Measurable fun p : GSpace N × Fld d => p.2 + kf K (Vb e p.1) := by
  have h : Continuous fun p : GSpace N × Fld d => p.2 + kf K (Vb e p.1) := continuous_snd.add ((continuous_kf K).comp ((Vb e).continuous.comp continuous_fst))
  exact h.measurable

theorem map_split (S : Setup K P) {e : Fin N → WhiteNoiseIndex d} (he : Orthonormal ℝ e) :
    ((stdGaussian (GSpace N)).prod (P.map (perp S e))).map (fun p => (p.1, p.2 + kf K (Vb e p.1))) = P.map fun ω => (xi S.W e ω, lev S ω) := by
  have hW := S.whiteNoise
  have := hW.isProbabilityMeasure
  have hpm := measurable_perp S e
  have hF : Measurable fun p : GSpace N × Fld d => (p.1, p.2 + kf K (Vb e p.1)) := measurable_fst.prodMk (measurable_addV e)
  have hG : Measurable fun ω => (xi S.W e ω, lev S ω) := (measurable_xi hW e).prodMk (measurable_lev S)
  have hI : Measurable (Prod.map id (perp S e) : GSpace N × Ω → GSpace N × Fld d) := measurable_id.prodMap hpm
  have h1 : (stdGaussian (GSpace N)).prod (P.map (perp S e)) = ((stdGaussian (GSpace N)).prod P).map (Prod.map id (perp S e)) := by
    rw [← Measure.map_prod_map _ _ measurable_id hpm, Measure.map_id]
  let Φ : GSpace N × Fld d → (Fin N ⊕ ℕ × Space d) → ℝ := fun p => Sum.elim (fun i => p.1 i) fun q => p.2 q.1 q.2
  have hΦ : Measurable Φ := by
    refine measurable_pi_iff.2 fun t => ?_
    rcases t with i | q
    · exact (measurable_pi_iff.1 (WithLp.measurable_ofLp 2 (Fin N → ℝ)) i).comp measurable_fst
    · exact (measurable_ev q).comp measurable_snd
  refine measure_ext_eval Φ hΦ (fun i => ⟨Sum.inl i, fun p => rfl⟩) (fun j y => ⟨Sum.inr (j, y), fun p => rfl⟩) ?_
  rw [h1, Measure.map_map hF hI, Measure.map_map hΦ (hF.comp hI), Measure.map_map hΦ hG]
  let F : (Fin N ⊕ ℕ × Space d) → WhiteNoiseIndex d := Sum.elim e fun q => bandKer K 0 (q.1 : ℝ) q.2
  refine (isWhiteNoise_W2 hW he).map_eq_of_ae_eq hW F (X := fun t p => Φ (p.1, perp S e p.2 + kf K (Vb e p.1)) t) (X' := fun t ω => Φ (xi S.W e ω, lev S ω) t)
    (fun t => (measurable_pi_iff.1 (hΦ.comp (hF.comp hI))) t) (fun t => (measurable_pi_iff.1 (hΦ.comp hG)) t) (fun t => ?_) fun t => ?_
  · rcases t with i | q
    · refine ae_of_all _ fun p => ?_
      change p.1 i = S.W (e i) p.2 + ⟪e i, Vb e p.1⟫ - ⟪e i, Vb e (xi S.W e p.2)⟫
      have h2 : ∀ x : GSpace N, ⟪e i, Vb e x⟫ = x i := fun x => by rw [Vb_apply, he.inner_right_fintype]
      rw [h2, h2]
      change p.1 i = S.W (e i) p.2 + p.1 i - S.W (e i) p.2
      ring
    · have h2 : ∀ᵐ ω ∂P, S.H 0 q.1 q.2 ω = S.W (bandKer K 0 (q.1 : ℝ) q.2) ω := (S.band_le (Nat.cast_nonneg q.1)).ae_eq q.2
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae h2] with p hp
      have h3 : lev S p.2 q.1 q.2 = S.H 0 q.1 q.2 p.2 := S.bandC_apply (Nat.cast_nonneg q.1) p.2 q.2
      change lev S p.2 q.1 q.2 + ⟪-Vb e (xi S.W e p.2), bandKer K 0 (q.1 : ℝ) q.2⟫ + ⟪Vb e p.1, bandKer K 0 (q.1 : ℝ) q.2⟫ =
        S.W (bandKer K 0 (q.1 : ℝ) q.2) p.2 + ⟪bandKer K 0 (q.1 : ℝ) q.2, Vb e p.1⟫ - ⟪bandKer K 0 (q.1 : ℝ) q.2, Vb e (xi S.W e p.2)⟫
      rw [h3, hp, inner_neg_left, real_inner_comm, real_inner_comm (Vb e p.1)]
      ring
  · rcases t with i | q
    · exact ae_of_all _ fun ω => rfl
    · have h2 : ∀ᵐ ω ∂P, S.H 0 q.1 q.2 ω = S.W (bandKer K 0 (q.1 : ℝ) q.2) ω := (S.band_le (Nat.cast_nonneg q.1)).ae_eq q.2
      filter_upwards [h2] with ω hω
      exact (S.bandC_apply (Nat.cast_nonneg q.1) ω q.2).trans hω

theorem map_xi (S : Setup K P) {e : Fin N → WhiteNoiseIndex d} (he : Orthonormal ℝ e) : P.map (xi S.W e) = stdGaussian (GSpace N) := by
  have := S.whiteNoise.isProbabilityMeasure
  have hpm := measurable_perp S e
  have : IsProbabilityMeasure (P.map (perp S e)) := by rw [isProbabilityMeasure_iff, Measure.map_apply hpm .univ, preimage_univ, measure_univ]
  have h := congrArg (Measure.map Prod.fst) (map_split S he)
  have hF : Measurable fun p : GSpace N × Fld d => (p.1, p.2 + kf K (Vb e p.1)) := measurable_fst.prodMk (measurable_addV e)
  rw [Measure.map_map measurable_fst hF, Measure.map_map measurable_fst ((measurable_xi S.whiteNoise e).prodMk (measurable_lev S))] at h
  have h2 : (Prod.fst ∘ fun p : GSpace N × Fld d => (p.1, p.2 + kf K (Vb e p.1))) = Prod.fst := rfl
  rw [h2, Measure.map_fst_prod, measure_univ, one_smul] at h
  exact h.symm

omit [NeZero d] in
theorem bandKer_add (K : NoiseKernel d) (u : Space d) (s t : ℝ) (x : Space d) : bandKer K s t (x + u) = (tr u).symm (bandKer K s t x) :=
  ext_inner_left ℝ fun v => by rw [← inner_tr, ← LinearIsometryEquiv.inner_map_map (tr u) v, LinearIsometryEquiv.apply_symm_apply]

/-- **Stationarity.** -/
theorem map_sh (S : Setup K P) (u : Space d) : P.map (fun ω => sh u (lev S ω)) = P.map (lev S) := by
  have hW := S.whiteNoise
  have := hW.isProbabilityMeasure
  have hs : Measurable fun f : Fld d => sh u f := (continuous_sh.comp (Continuous.prodMk_right u)).measurable
  have hl := measurable_lev S
  have hsl : Measurable fun ω => sh u (lev S ω) := hs.comp hl
  have hc : ∀ {g : Ω → Fld d}, Measurable g → Measurable fun ω => ((0 : GSpace 0), g ω) := fun h => measurable_const.prodMk h
  let Φ : GSpace 0 × Fld d → (ℕ × Space d) → ℝ := fun p q => p.2 q.1 q.2
  have hΦ : Measurable Φ := measurable_pi_iff.2 fun q => (measurable_ev q).comp measurable_snd
  have key : P.map (fun ω => ((0 : GSpace 0), sh u (lev S ω))) = P.map fun ω => ((0 : GSpace 0), lev S ω) := by
    refine measure_ext_eval Φ hΦ (fun i => i.elim0) (fun j y => ⟨(j, y), fun p => rfl⟩) ?_
    rw [Measure.map_map hΦ (hc hsl), Measure.map_map hΦ (hc hl)]
    refine (hW.comp_linearIsometryEquiv (tr u).symm).map_eq_of_ae_eq hW (fun q : ℕ × Space d => bandKer K 0 (q.1 : ℝ) q.2) (X := fun q ω => sh u (lev S ω) q.1 q.2)
      (X' := fun q ω => lev S ω q.1 q.2) (fun q => (measurable_pi_iff.1 (hΦ.comp (hc hsl))) q) (fun q => (measurable_pi_iff.1 (hΦ.comp (hc hl))) q) (fun q => ?_) fun q => ?_
    · have h2 : ∀ᵐ ω ∂P, S.H 0 q.1 (q.2 + u) ω = S.W (bandKer K 0 (q.1 : ℝ) (q.2 + u)) ω := (S.band_le (Nat.cast_nonneg q.1)).ae_eq (q.2 + u)
      filter_upwards [h2] with ω hω
      rw [bandKer_add] at hω
      exact (S.bandC_apply (Nat.cast_nonneg q.1) ω (q.2 + u)).trans hω
    · have h2 : ∀ᵐ ω ∂P, S.H 0 q.1 q.2 ω = S.W (bandKer K 0 (q.1 : ℝ) q.2) ω := (S.band_le (Nat.cast_nonneg q.1)).ae_eq q.2
      filter_upwards [h2] with ω hω
      exact (S.bandC_apply (Nat.cast_nonneg q.1) ω q.2).trans hω
  have h3 := congrArg (Measure.map Prod.snd) key
  rwa [Measure.map_map measurable_snd (hc hsl), Measure.map_map measurable_snd (hc hl)] at h3

end NonposCharge.Proofs.Mean
