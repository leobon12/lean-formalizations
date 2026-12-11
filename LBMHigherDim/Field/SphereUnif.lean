import LBMHigherDim.Field.SphPath

/-!
# Locally uniform convergence of the mollified sphere averages (blueprint L4, Lemma L4.4a; R3-L5B#11)

For a whole-space LGF `h` (any, possibly random, additive constant) and `d ≥ 2`, almost surely, for every compact
`K ⊆ (0,∞) × ℝ^d`, `sup_{(r,z) ∈ K} |h^{(n)}_r(z) − h_r(z)| → 0`, where `h^{(n)}_r(z) = sphereAvgSeq (h ω) r z n`
(**`IsWholeSpaceLGF.ae_tendstoUniformlyOn_sphereAvgSeq`**).

The proof is HigherDimLQGMetric's proof of `IsWholeSpaceLGF.exists_ae_tendsto_sphereAvgSeq` (`Sphere/Cont.lean`), read to
the end (blueprint steps (i)–(v)): the Kolmogorov process `kolmProc h` in `q = (ε, log r, z)` has a modification `Y`
continuous for every `ω` (`exists_meas_continuous_modification_N`, `momentBound_kolmProc`); a.s. `Y = Z` on the countable set
`{2^{−n}} × ℚ^{d+1}`, hence on each slice `ε = 2^{−n}` (both continuous); so `h^{(n)}_r(z) = Y(2^{−n}, log r, z)` for all
`n, r, z`, and `h_r(z) = Y(0, log r, z)`; uniform continuity of `Y` on `[0,1] × K'` gives the uniform convergence
(Mathlib `Continuous.tendstoUniformly` on the compact space `K`).

Also: **`ae_sphereAvg_continuous_lgf'`** (prototype `ae_sphereAvg_continuous_lgf`, `Prototype/Cone.lean`; SA#09), which is
HigherDimLQGMetric's `IsWholeSpaceLGF.ae_continuousOn_sphereAvg` restated.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

/-- Steps (i)–(iv): a process `Y`, continuous for every `ω`, with a.s. `h^{(n)}_r(z) = Y(2^{−n}, log r, z)` for ALL `n, r > 0, z`
and `h_r(z) = Y(0, log r, z)` for all `r > 0, z`. -/
theorem exists_kolm_version (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P) :
    ∃ Y : (Fin (d + 2) → ℝ) → Ω → ℝ, (∀ ω, Continuous fun q => Y q ω) ∧ (∀ q, Measurable (Y q)) ∧
      ∀ᵐ ω ∂P, ∀ r : ℝ, 0 < r → ∀ z : Rd d,
        (∀ n : ℕ, sphereAvgSeq (h ω) r z n = Y (qPar ((2 : ℝ) ^ n)⁻¹ (Real.log r) z) ω) ∧
        sphereAvg (h ω) r z = Y (qPar 0 (Real.log r) z) ω := by
  have hZm : ∀ q, Measurable (kolmProc h q) := fun q =>
    (measurable_sphProc _ _ _).comp hh.measurable
  have hpos : ((d + 2 : ℕ) : ℝ) < ((d + 3 : ℕ) : ℝ) := by push_cast; linarith
  obtain ⟨Y, hYc, hYm, hYZ⟩ := LQGMetric.WhiteNoise.exists_meas_continuous_modification_N
    (P := P) (Z := kolmProc h) hZm (p := 2 * (d + 3)) (by omega) hpos
    (hh.momentBound_kolmProc hd)
  refine ⟨Y, hYc, hYm, ?_⟩
  have hcount : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ s : Fin (d + 1) → ℚ,
      Y (consPar ((2 : ℝ) ^ n)⁻¹ fun i => (s i : ℝ)) ω =
        kolmProc h (consPar ((2 : ℝ) ^ n)⁻¹ fun i => (s i : ℝ)) ω := by
    rw [ae_all_iff]; intro n
    rw [ae_all_iff]; intro s
    exact hYZ _
  filter_upwards [hcount] with ω hω
  have hslice : ∀ n : ℕ, ∀ v : Fin (d + 1) → ℝ,
      Y (consPar ((2 : ℝ) ^ n)⁻¹ v) ω = kolmProc h (consPar ((2 : ℝ) ^ n)⁻¹ v) ω := by
    intro n
    have hdense : Dense (Set.pi univ fun _ : Fin (d + 1) => range ((↑) : ℚ → ℝ)) :=
      dense_pi univ fun i _ => Rat.denseRange_cast
    have hc1 : Continuous fun v : Fin (d + 1) → ℝ => Y (consPar ((2 : ℝ) ^ n)⁻¹ v) ω :=
      (hYc ω).comp (continuous_consPar.comp (continuous_const.prodMk continuous_id))
    have hc : Continuous fun v : Fin (d + 1) → ℝ =>
        ((Real.exp (v 0), WithLp.toLp 2 fun i => v i.succ) : ℝ × Rd d) :=
      (Real.continuous_exp.comp (continuous_apply 0)).prodMk
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_apply _))
    have e : (fun v : Fin (d + 1) → ℝ => kolmProc h (consPar ((2 : ℝ) ^ n)⁻¹ v) ω) =
        (fun p : ℝ × Rd d => sphereAvgSeq (h ω) p.1 p.2 n) ∘
          fun v : Fin (d + 1) → ℝ => ((Real.exp (v 0), WithLp.toLp 2 fun i => v i.succ) :
            ℝ × Rd d) := by
      funext v
      rw [Function.comp_apply, consPar_eq_qPar, kolmProc_qPar_two_pow_inv]
    have hc2 : Continuous fun v : Fin (d + 1) → ℝ =>
        kolmProc h (consPar ((2 : ℝ) ^ n)⁻¹ v) ω := by
      rw [e]
      exact (continuous_sphereAvgSeq (h ω) n).comp hc
    have hext := Continuous.ext_on hdense hc1 hc2 (fun v hv => by
      have hv' : ∀ i, ∃ q : ℚ, (q : ℝ) = v i := fun i => hv i (mem_univ i)
      choose s hs using hv'
      have ev : v = fun i => (s i : ℝ) := funext fun i => (hs i).symm
      subst ev
      exact hω n s)
    exact fun v => congrFun hext v
  intro r hr z
  have hseq : ∀ n : ℕ, sphereAvgSeq (h ω) r z n = Y (qPar ((2 : ℝ) ^ n)⁻¹ (Real.log r) z) ω := by
    intro n
    have h1 : Y (qPar ((2 : ℝ) ^ n)⁻¹ (Real.log r) z) ω =
        kolmProc h (qPar ((2 : ℝ) ^ n)⁻¹ (Real.log r) z) ω := hslice n _
    rw [h1, kolmProc_qPar_two_pow_inv, Real.exp_log hr]
  refine ⟨hseq, ?_⟩
  have htend : Tendsto (fun n : ℕ => qPar (d := d) ((2 : ℝ) ^ n)⁻¹ (Real.log r) z) atTop
      (𝓝 (qPar 0 (Real.log r) z)) := by
    have h1 : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
      simp_rw [← inv_pow]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2 : Continuous fun ε : ℝ => qPar (d := d) ε (Real.log r) z :=
      (continuous_qPar (d := d)).comp
        (continuous_id.prodMk (continuous_const (y := ((Real.log r, z) : ℝ × Rd d))))
    exact (h2.tendsto 0).comp h1
  have hlim : Tendsto (sphereAvgSeq (h ω) r z) atTop (𝓝 (Y (qPar 0 (Real.log r) z) ω)) :=
    (((hYc ω).tendsto _).comp htend).congr fun n => (hseq n).symm
  exact sphereAvg_eq_of_tendsto hlim

/-- **Lemma L4.4a**: a.s., for every compact `K ⊆ (0,∞) × ℝ^d`, `h^{(n)}_r(z) → h_r(z)` uniformly on `K`. -/
theorem _root_.HigherDimLQGMetric.IsWholeSpaceLGF.ae_tendstoUniformlyOn_sphereAvgSeq (hd : 2 ≤ d)
    (hh : IsWholeSpaceLGF h P) :
    ∀ᵐ ω ∂P, ∀ K : Set (ℝ × Rd d), IsCompact K → K ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set (Rd d)) →
      TendstoUniformlyOn (fun (n : ℕ) (p : ℝ × Rd d) => sphereAvgSeq (h ω) p.1 p.2 n)
        (fun p => sphereAvg (h ω) p.1 p.2) atTop K := by
  obtain ⟨Y, hYc, -, hY⟩ := exists_kolm_version hd hh
  filter_upwards [hY] with ω hω K hK hKsub
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  -- `f ε p = Y(ε, log p.1, p.2)` is continuous on `ℝ × K`
  set f : ℝ → K → ℝ := fun ε p => Y (qPar ε (Real.log (p : ℝ × Rd d).1) (p : ℝ × Rd d).2) ω with hf
  have hlog : Continuous fun p : K => Real.log (p : ℝ × Rd d).1 :=
    Real.continuousOn_log.comp_continuous (continuous_fst.comp continuous_subtype_val)
      fun p => (ne_of_gt (hKsub p.2).1)
  have hfc : Continuous (Function.uncurry f) := by
    have hin : Continuous fun a : ℝ × K =>
        ((a.1, Real.log (a.2 : ℝ × Rd d).1, (a.2 : ℝ × Rd d).2) : ℝ × ℝ × Rd d) :=
      continuous_fst.prodMk ((hlog.comp continuous_snd).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))
    exact (hYc ω).comp ((continuous_qPar (d := d)).comp hin)
  have hU := Continuous.tendstoUniformly f hfc 0
  have hseq0 : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
    simp_rw [← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  intro u hu
  filter_upwards [hseq0.eventually (hU u hu)] with n hn p
  have e1 : sphereAvg (h ω) (p : ℝ × Rd d).1 (p : ℝ × Rd d).2 = f 0 p := (hω _ (hKsub p.2).1 _).2
  have e2 : sphereAvgSeq (h ω) (p : ℝ × Rd d).1 (p : ℝ × Rd d).2 n = f ((2 : ℝ) ^ n)⁻¹ p :=
    (hω _ (hKsub p.2).1 _).1 n
  simp only [Function.comp_apply]
  rw [e1, e2]
  exact hn p

/-- **`ae_sphereAvg_continuous_lgf`** (prototype statement verbatim, `Prototype/Cone.lean`; SA#09): a.s. HD's `sphereAvg` is a
convergent limit at every `(r, x)`, `r > 0`, and is jointly continuous. -/
theorem ae_sphereAvg_continuous_lgf' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P) :
    ∀ᵐ ω ∂P, ContinuousOn (fun p : ℝ × Rd d => sphereAvg (h ω) p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) ∧
      ∀ r > 0, ∀ x, Tendsto (fun n : ℕ => ∫ u, h ω (bumpTest n (x + r • u)) ∂(unitSphereProb d)) atTop
        (𝓝 (sphereAvg (h ω) r x)) := by
  filter_upwards [hh.ae_continuousOn_sphereAvg hd] with ω hω
  exact ⟨hω.2, fun r hr x => hω.1 r hr x⟩

end LBMHigherDim
