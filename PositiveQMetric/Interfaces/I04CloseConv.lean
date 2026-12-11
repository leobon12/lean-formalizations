import PositiveQMetric.Interfaces.I04CloseStationary
import PositiveQMetric.S04.PointMomentsMain
import PositiveQMetric.S03.Unconditional
import PositiveQMetric.Prelim.E21StationaryMoment
import PositiveQMetric.Prelim.E21LocalSupMomentBridge
import HigherDimLFPP.Upper.LocalMeanShells

/-!
# IF-04-c: the stationary point-moment input of I04 is a theorem, hence I04 holds

`I04StationaryPointMomentsInput p` ((4.10) in the stationary convolution model) is derived from
PR-SV-04's SV-04.15 theorem `point_moment_upper_of_mesh` (`S04/PointMomentsMain.lean`), whose
hypotheses are all discharged here:

* the mesh event (3.4) on the working cube: §3's `good_mesh_event_unconditional` for F-0's source
  fields (`sourceSharp`, `sourceStationary`, `sourceFine`);
* Lemma 2.5(2), (2.13), sharp and stationary: E-21's `local_sup_moment_sharp_stationary`;
* Lemma 2.5(1) for the terminal field: E-21's `stationary_field_exp_sup_abs` (`i04c_terminal_global_sup`);
* a buffered point geometry `G` with `G.U = U` and preconnected route region
  (`i04c_buffered_geometry`, from the joining path and a compact clearance);
* the premises at a level `q ∈ (q₀,1)`: `(1+γ_p)/ξ = Q` (§3's `point_exponent_Q_unconditional`),
  so `1+γ_p = ξQ > 0` and `2(1+γ_p)/ξ² = 2Q/ξ`; boundedness of `log₂ b_n / n` from §3's
  `bufferedPointComparisonInput_source` and the I02 exponent.

Hence `i04_holds_unconditional : 0 < Q p → PointMomentsStatement p`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology TopologicalSpace MeasureTheory
open HigherDimLFPP.DGZ (obox cbox)
open scoped ENNReal NNReal

namespace PositiveQMetric.Interfaces

open Assembly

/-- Euclidean length of a closed-box displacement. -/
theorem i04c_norm_le_of_mem_cbox {d : ℕ} {z w : Space d} {r : ℝ} (hr : 0 ≤ r)
    (h : z ∈ cbox w r) : ‖z - w‖ ≤ Real.sqrt d * r := by
  refine (HigherDimLFPP.Upper.norm_le_sqrt_mul_sup (z - w)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  refine (pi_norm_le_iff_of_nonneg hr).2 fun i => ?_
  rw [Real.norm_eq_abs]
  exact h i

/-- **A buffered point geometry** (`S04.BufferedPointGeometry`) for a joined pair in a bounded open
set `U`, with `G.U = U` and a preconnected route region. -/
theorem i04c_buffered_geometry {d : ℕ} (U : Opens (Space d))
    (hUb : Bornology.IsBounded (U : Set (Space d))) {x y : Space d}
    (hj : HigherDimLFPP.PcwJoined U x y) :
    ∃ G : BufferedPointGeometry d, G.x = x ∧ G.y = y ∧ G.U = U ∧ IsPreconnected G.V := by
  obtain ⟨γ, hγ, hγU⟩ := hj
  obtain ⟨Kset, hK⟩ : ∃ Kset : Set (Space d), Kset = γ '' Icc (0 : ℝ) 1 := ⟨_, rfl⟩
  have hKc : IsCompact Kset := hK ▸ isCompact_Icc.image_of_continuousOn hγ.continuousOn
  have hKU : Kset ⊆ U := by rw [hK]; rintro _ ⟨t, ht, rfl⟩; exact hγU ht
  have hKconn : IsPreconnected Kset := hK ▸ isPreconnected_Icc.image _ hγ.continuousOn
  have hxK : x ∈ Kset := hK ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, hγ.source⟩
  have hyK : y ∈ Kset := hK ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, hγ.target⟩
  obtain ⟨ε, hε, hεU⟩ := hKc.exists_cthickening_subset_open U.isOpen hKU
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = ε / (3 * (Real.sqrt d + 1)) := ⟨_, rfl⟩
  have hβ : 0 < β := by rw [hβdef]; positivity
  have h3β : Real.sqrt d * (3 * β) ≤ ε := by
    rw [hβdef]
    have hs : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
    rw [show Real.sqrt d * (3 * (ε / (3 * (Real.sqrt d + 1)))) =
      ε * (Real.sqrt d / (Real.sqrt d + 1)) by field_simp]
    have : Real.sqrt d / (Real.sqrt d + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    nlinarith
  obtain ⟨V, hVdef⟩ : ∃ V : Set (Space d), V = ⋃ w ∈ Kset, obox w (2 * β) := ⟨_, rfl⟩
  have hVo : IsOpen V := hVdef ▸ isOpen_biUnion fun w _ => HigherDimLFPP.DGZ.isOpen_obox w _
  have hself : ∀ w : Space d, w ∈ obox w (2 * β) := fun w i => by
    rw [sub_self, abs_zero]; positivity
  have hKV : Kset ⊆ V := fun w hw => hVdef ▸ mem_biUnion hw (hself w)
  have hbuf : ∀ v ∈ V, cbox v β ⊆ U := by
    intro v hv z hz
    rw [hVdef] at hv
    obtain ⟨w, hwK, hvw⟩ := mem_iUnion₂.mp hv
    apply hεU
    apply Metric.mem_cthickening_of_dist_le z w ε Kset hwK
    rw [dist_eq_norm]
    have h3 : z ∈ cbox w (3 * β) := fun i => by
      have := abs_sub_le (z i) (v i) (w i)
      linarith [hz i, (hvw i).le]
    exact (i04c_norm_le_of_mem_cbox (by positivity) h3).trans h3β
  have hcself : ∀ v : Space d, v ∈ cbox v β := fun v i => by
    rw [sub_self, abs_zero]; exact hβ.le
  have hVU : V ⊆ U := fun v hv => hbuf v hv (hcself v)
  obtain ⟨R₀, hR₀⟩ := hUb.subset_closedBall 0
  have hUR : (U : Set (Space d)) ⊆ cbox 0 (max R₀ 1) := fun z hz i => by
    have h := hR₀ hz
    rw [Metric.mem_closedBall, dist_zero_right] at h
    calc |z i - (0 : Space d) i| = |z i| := by simp
      _ ≤ ‖z‖ := HigherDimLFPP.DGZ.abs_apply_le_norm _ i
      _ ≤ max R₀ 1 := h.trans (le_max_left _ _)
  have hJ : JoinedIn V x y :=
    JoinedIn.ofLine hγ.continuousOn hγ.source hγ.target (by rw [← hK]; exact hKV)
  have hVc : IsPreconnected V := by
    have hVeq : V = ⋃ w : Kset, (obox (w : Space d) (2 * β) ∪ Kset) := by
      ext z
      rw [hVdef, mem_iUnion₂, mem_iUnion]
      constructor
      · rintro ⟨w, hw, hz⟩
        exact ⟨⟨w, hw⟩, Or.inl hz⟩
      · rintro ⟨w, hz | hz⟩
        · exact ⟨w, w.2, hz⟩
        · have := hKV hz
          rw [hVdef, mem_iUnion₂] at this
          exact this
    rw [hVeq]
    refine isPreconnected_iUnion ⟨x, mem_iInter.mpr fun w => Or.inr hxK⟩ fun w => ?_
    exact IsPreconnected.union (w : Space d) (hself w) w.2
      (HigherDimLFPP.DGZ.convex_obox _ _).isPreconnected hKconn
  have hbox : ∀ w ∈ Kset, cbox w β ⊆ V := by
    intro w hw
    refine (HigherDimLQGMetric.DGZ.cbox_subset_obox (c := w) (r := β) (r' := 2 * β) (by linarith)).trans ?_
    rw [hVdef]
    exact subset_biUnion_of_mem (u := fun w => obox w (2 * β)) hw
  have hR1 : (0 : ℝ) < max R₀ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  exact ⟨⟨x, y, U, V, hVo, hJ, max R₀ 1, hR1, hUR, hVU.trans hUR, β, hβ, hbox x hxK,
    hbox y hyK, hbuf⟩, rfl, rfl, rfl, hVc⟩

/-- **Lemma 2.5(1) for the terminal stationary field** (`E21TerminalGlobalSupInput`), from E-21's
absolute-supremum moment `stationary_field_exp_sup_abs`. -/
theorem i04c_terminal_global_sup {d : ℕ} [NeZero d] (K : NoiseKernel d) (ρ : Mollifier d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) {F : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ F) :
    E21TerminalGlobalSupInput P (fun k z ω => (sourceStationary ρ F (k : ℝ≥0) ω) z) := by
  intro R hR u hu
  obtain ⟨C, hC, hb⟩ := stationary_field_exp_sup_abs K ρ hW hF
    (HigherDimLFPP.Osc.box (0 : Space d) R) (HigherDimLFPP.Osc.isCompact_box _ _).isBounded u hu
  refine ⟨C, hC, fun n => ?_⟩
  obtain ⟨hint, hle⟩ := hb n
  have hzm : ∀ z, Measurable fun ω => sourceStationary ρ F (n : ℝ≥0) ω z := fun z =>
    (ContinuousMap.measurable_eval z).comp (measurable_sourceStationary ρ hF.measurable _)
  have hmeas : Measurable (fun ω => Real.exp (u *
      ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) R, sourceStationary ρ F (n : ℝ≥0) ω z)) :=
    ((measurable_iSup_box (sourceStationary ρ F (n : ℝ≥0)) hzm 0 hR.le).const_mul u).exp
  have : CompactSpace (HigherDimLFPP.Osc.box (0 : Space d) R) :=
    isCompact_iff_compactSpace.mp (HigherDimLFPP.Osc.isCompact_box _ _)
  have : Nonempty (HigherDimLFPP.Osc.box (0 : Space d) R) :=
    ⟨⟨0, fun i => by simp [hR.le]⟩⟩
  have hdom : ∀ ω, Real.exp (u *
      ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) R, sourceStationary ρ F (n : ℝ≥0) ω z) ≤
      Real.exp (u * ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) R,
        |stationaryField ρ (n : ℝ≥0) (F ω) z|) := by
    intro ω
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hu.le
    have hbdd : BddAbove (Set.range fun z : HigherDimLFPP.Osc.box (0 : Space d) R =>
        |stationaryField ρ (n : ℝ≥0) (F ω) z|) :=
      (isCompact_range ((continuous_stationaryField ρ _ _).comp
        continuous_subtype_val).abs).bddAbove
    exact ciSup_mono hbdd fun z => le_abs_self _
  have hint' : Integrable (fun ω => Real.exp (u *
      ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) R, sourceStationary ρ F (n : ℝ≥0) ω z)) P :=
    hint.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hdom ω)
  exact ⟨hint', (integral_mono hint' hint hdom).trans hle⟩

/-- **`I04StationaryPointMomentsInput` holds**: SV-04.15 / (4.10) in the stationary convolution
model, for every parameter, from PR-SV-04's `point_moment_upper_of_mesh` with all of its
hypotheses discharged (§3 mesh event, E-21's Lemma 2.5, buffered geometry, (3.2)). -/
theorem I04StationaryPointMomentsInput_holds (p : Parameters) :
    I04StationaryPointMomentsInput p := by
  intro K Ω _ P W hW F hF U hUb x y hj hxy q hq hqQ δ hδ
  have := hW.isProbabilityMeasure
  have hd3 := p.dimension
  have : NeZero p.d := ⟨by omega⟩
  have hξ := p.ξ.2
  choose Hs hHs using fun t : ℝ≥0 => exists_sharpVersion hW K t
  have hc : ∀ k ω, Continuous fun z => Hs k z ω := fun k ω => (hHs k).continuous ω
  obtain ⟨RK, -, hK⟩ := K.2.exists_radius
  obtain ⟨Rρ0, hRρ0⟩ := (p.ρ.1.hasCompactSupport.isCompact.isBounded).subset_closedBall 0
  have hρ : tsupport p.ρ.1 ⊆ Metric.closedBall 0 (max Rρ0 0) :=
    hRρ0.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨G, hGx, hGy, hGU, hGc⟩ := i04c_buffered_geometry U hUb hj
  have hmesh := good_mesh_event_unconditional hd3 hW K hF p.ρ hHs hK (le_max_right _ _) hρ
    (0 : Space p.d) G.R
  obtain ⟨q₀, hq₀, hq₀1, hmain⟩ := point_moment_upper_of_mesh hd3 P hW K
    (H := sourceSharp Hs hc) (X := sourceStationary p.ρ F)
    (F := sourceFine p.ρ F Hs hc)
    (fun t => measurable_sourceStationary p.ρ hF.measurable t) (le_max_right _ _) hρ
    (fun k => hHs k)
    (local_sup_moment_sharp_stationary K p.ρ hW hF (H := fun k : ℕ => Hs k) (fun k => hHs k))
    (i04c_terminal_global_sup K p.ρ hW hF) hξ G hGc hmesh
  -- a quantile level above `q₀`
  obtain ⟨ql, hql⟩ : ∃ ql : ℝ, ql = (q₀ + 1) / 2 := ⟨_, rfl⟩
  have hql0 : q₀ < ql := by rw [hql]; linarith
  have hql1 : ql < 1 := by rw [hql]; linarith
  have hql0' : 0 < ql := hq₀.trans hql0
  -- (3.2): `(1 + γ_p)/ξ = Q`
  have hγQ := point_exponent_Q_unconditional p hW K hF hql0' hql1
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ,
      γ = upperPointExponent P (fun k => sourceStationary p.ρ F k) p.ξ.1 ql := ⟨_, rfl⟩
  rw [← hγ] at hγQ
  have h1γ : 1 + γ = p.ξ.1 * Q p := by
    rw [← hγQ]
    field_simp
  -- the normalized logarithms are bounded above
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun m : ℕ => Real.log (pointQuantile P
      (fun k : ℕ => sourceStationary p.ρ F (k : ℝ≥0)) p.ξ.1 ql m) / Real.log 2 / m) := by
    obtain ⟨Cb, hCb, hcb⟩ := bufferedPointComparisonInput_source hd3 hW K hF p.ρ hξ hql0' hql1
    have herr : ∀ n : ℕ, |Real.log (pointQuantile P
        (fun k : ℕ => sourceStationary p.ρ F (k : ℝ≥0)) p.ξ.1 ql n) -
        Real.log (a p (dyadicScale (n : ℝ≥0)))| ≤ (2 * Cb) * Real.sqrt ((n : ℝ) + 1) := by
      intro n
      have h := hcb n n le_rfl (lt_add_one _)
      have hs : (⟨(2 : ℝ) ^ (-(n : ℝ)), Real.rpow_pos_of_pos (by norm_num) _⟩ : Scale) =
          dyadicScale (n : ℝ≥0) := by
        apply Subtype.ext
        simp [dyadicScale]
      rw [hs] at h
      refine h.trans ?_
      have h1 : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
      have h2 : 1 ≤ Real.sqrt ((n : ℝ) + 1) :=
        Real.one_le_sqrt.mpr (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
      nlinarith
    exact (normalized_limit_of_sqrt_log_error herr
      (i04c_dyadic_normalizer_limit p)).isBoundedUnder_le
  have hQpos : 0 < Q p := by
    have h0 : 0 < 2 * Q p / p.ξ.1 := hq.trans hqQ
    have h2 : 0 < 2 * Q p := (div_pos_iff_of_pos_right hξ).mp h0
    linarith
  have hpos : 0 < 1 + γ := by rw [h1γ]; positivity
  have hqrange : q < 2 * (1 + γ) / p.ξ.1 ^ 2 := by
    have he : 2 * (1 + γ) / p.ξ.1 ^ 2 = 2 * Q p / p.ξ.1 := by
      rw [h1γ]
      field_simp
    rw [he]
    exact hqQ
  obtain ⟨C, hC, hCn⟩ := hmain ql hql0 hql1 hbdd (hγ ▸ hpos) q hq (hγ ▸ hqrange) δ hδ
  refine ⟨C, hC, fun n => ?_⟩
  have h := hCn n
  rw [hGU, hGx, hGy, ← hγ] at h
  have hexp : q * (γ + δ) * (n : ℝ) = -q * (χ p - δ) * n := by
    have : γ = p.ξ.1 * Q p - 1 := by linarith
    rw [this, χ]
    ring
  rw [hexp] at h
  exact h

/-- **Interface I04 holds** at every parameter with `Q > 0`, with no remaining input: the three
inputs of IF-04's `i04_holds` are theorems (`I04CloseExponent`, `I04CloseRegularization`, and the
point moments via `I04CloseStationary` and this file). -/
theorem i04_holds_unconditional (p : Parameters) (hQ : 0 < Q p) : PointMomentsStatement p :=
  i04_holds_of_stationaryMoments p hQ (I04StationaryPointMomentsInput_holds p)

/-- Interface I04 at **every** parameter: when `Q ≤ 0` no admissible order `0 < q < 2Q/ξ` exists,
so the statement is vacuous. -/
theorem i04_holds_all (p : Parameters) : PointMomentsStatement p := by
  by_cases hQ : 0 < Q p
  · exact i04_holds_unconditional p hQ
  · intro U _ x y _ _ q hq hqQ
    exfalso
    have hle : 2 * Q p / p.ξ.1 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.mp hQ]) p.ξ.2.le
    linarith

/-- `I04SharpPointMomentsInput` (IF-04's sharp-model SV-04.15 input) holds. -/
theorem I04SharpPointMomentsInput_holds (p : Parameters) : I04SharpPointMomentsInput p :=
  I04SharpPointMomentsInput_of_stationary p (I04StationaryPointMomentsInput_holds p)

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i04c_buffered_geometry
#print axioms PositiveQMetric.Interfaces.i04c_terminal_global_sup
#print axioms PositiveQMetric.Interfaces.I04StationaryPointMomentsInput_holds
#print axioms PositiveQMetric.Interfaces.I04SharpPointMomentsInput_holds
#print axioms PositiveQMetric.Interfaces.i04_holds_unconditional
#print axioms PositiveQMetric.Interfaces.i04_holds_all
