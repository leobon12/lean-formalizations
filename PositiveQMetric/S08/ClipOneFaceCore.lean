import PositiveQMetric.S08.ClipOrthCoreExcess
import PositiveQMetric.S21.T21R4
import PositiveQMetric.S12.WeightedRecovery

/-!
# One near face: the clipped core is dominated by a translated orthant template
(P2a-OneFace, finishing plan, field 2) — the deterministic half

For a near-face clip with exactly one near face, the buffered working set coincides, on a fixed
annulus around a suitable centre `c`, with a half-space whose face passes through `c`. This file
proves the two deterministic steps that turn this into a bound by the CENTRE-APEX orthant template
of Proposition 8.2 for a translated metric:

* `s08ExtComap E φ`: the pullback `(x, y) ↦ E (φ x, φ y)` of an extended metric by an equivalence;
  `s08_localRho_comap`: internal metrics are pulled back; **`s08_core_comap`**: S15's core excess of
  `(K, hole, outer)` for `E` equals that of the preimages for the pulled-back metric (from
  `t21r4_localCoreExcess_equiv`);
* `s08_trim_code_lip`: `s08_trim_code` with the speed bound kept (the trimmed arm is `M`-Lipschitz
  for `D` when the code is `M`-Lipschitz for an internal metric);
* `s08_curveLengthWith_localRho_le_len`: the length of a curve inside `T` measured with `T`'s
  internal metric is at most its `D`-length;
* **`s08_core_le_orth`** (monotonicity): if the template `T = s08BandK r₀ r₁ η ∩ s08Orthant S sg` lies
  in the working set `Kr`, every point of `Kr` in the test band `s08TestBand r₀ r₁` lies in the
  orthant, arms start in `cbox 0 r₀` and end outside `obox 0 r₁`, then the core excess of `Kr` is at
  most the template's.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15 S11 Interfaces
open Metric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)

variable {d : ℕ}

/-! ### Pulling a metric back by an equivalence -/

/-- The pullback `(x, y) ↦ E (φ x, φ y)` of an extended metric by an equivalence of space. -/
def s08ExtComap (E : ExtMetric (Space d)) (φ : Space d ≃ Space d) : ExtMetric (Space d) where
  dist p := E (φ p.1, φ p.2)
  isExtMetric := ⟨fun _ => E.self _, fun _ _ h => φ.injective ((E.eq_zero_iff _ _).mp h),
    fun _ _ => E.comm _ _, fun _ _ _ => E.triangle _ _ _⟩

theorem s08ExtComap_apply (E : ExtMetric (Space d)) (φ : Space d ≃ Space d) (x y : Space d) :
    s08ExtComap E φ (x, y) = E (φ x, φ y) := rfl

/-- Internal metrics are pulled back. -/
theorem s08_localRho_comap (E : ExtMetric (Space d)) (φ : Space d ≃ Space d) (K : Set (Space d))
    (x y : Space d) :
    localRho (s08ExtComap E φ) K x y = localRho E (φ '' K) (φ x) (φ y) := by
  rw [t21r2_localRho_eq_csi, t21r2_localRho_eq_csi, t21r4_constrainedSpeedInf_equiv]
  rfl

/-- **The core excess is pulled back by a homeomorphism of space.** -/
theorem s08_core_comap (E : ExtMetric (Space d)) (φ : Space d ≃ₜ Space d)
    (K hole outer : Set (Space d)) (ε s : ℝ) :
    localCoreExcess (localRho E K) K hole outer ε s =
      localCoreExcess (localRho (s08ExtComap E φ.toEquiv) (φ ⁻¹' K)) (φ ⁻¹' K) (φ ⁻¹' hole)
        (φ ⁻¹' outer) ε s := by
  have h := t21r4_localCoreExcess_equiv φ (localRho E K) (φ ⁻¹' K) (φ ⁻¹' hole) (φ ⁻¹' outer) ε s
  rw [φ.image_preimage, φ.image_preimage, φ.image_preimage] at h
  rw [h]
  congr 1
  funext a b
  rw [s08_localRho_comap]
  have hK : φ.toEquiv '' (φ ⁻¹' K) = K := φ.image_preimage K
  rw [hK]
  rfl

/-! ### Trimming with the speed bound kept -/

/-- **`s08_trim_code` with the speed bound kept.** The trimmed arm is moreover `M`-Lipschitz for
`D` on `[0, 1]` (it is an affine reparametrization of a sub-interval of the code). -/
theorem s08_trim_code_lip (D : ExtMetric (Space d)) {K : Set (Space d)} {r₀ r₁ : ℝ} (hr : r₀ < r₁)
    {P : CurveCode d} {M : ℕ} (hP0 : P code0 ∈ cbox (0 : Space d) r₀)
    (hP1 : P code1 ∉ obox (0 : Space d) r₁) (hlip : IsLipCode (localRho D K) M P) :
    ∃ Parm : ℝ → Space d, D.IsCurve Parm 0 1 ∧ D.len Parm 0 1 ≠ ⊤ ∧
      ContinuousOn Parm (Icc 0 1) ∧ MapsTo Parm (Icc 0 1) (s08TestBand r₀ r₁) ∧
      (∀ i, |Parm 0 i| ≤ r₀) ∧ (∃ i, r₁ ≤ |Parm 1 i|) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∃ t, Parm s = P t) ∧ D.len Parm 0 1 ≤ codeLen (localRho D K) P ∧
      LipschitzOnWith (M : ℝ≥0) (D.pt ∘ Parm) (Icc 0 1) := by
  set P' : ℝ → Space d := IccExtend zero_le_one P with hP'
  have hP'c : Continuous P' := P.continuous.Icc_extend'
  have hspeed : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      localRho D K (P' u) (P' v) ≤ ENNReal.ofReal ((M : ℝ) * (v - u)) := by
    intro u v hu huv hv
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu, huv.trans hv⟩
    have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hu.trans huv, hv⟩
    rw [hP', IccExtend_of_mem zero_le_one P hu', IccExtend_of_mem zero_le_one P hv']
    have h := hlip ⟨u, hu'⟩ ⟨v, hv'⟩
    have he : edist (⟨u, hu'⟩ : Icc (0 : ℝ) 1) ⟨v, hv'⟩ = ENNReal.ofReal (v - u) := by
      rw [Subtype.edist_eq, edist_dist, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (by linarith)]
    rw [he, ← ENNReal.ofReal_natCast] at h
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg M)]
    exact h
  have hcodeLen : codeLen (localRho D K) P ≤ M := by
    unfold codeLen
    refine (s6b_curveLengthWith_le_of_speed (Nat.cast_nonneg M) hspeed).trans (le_of_eq ?_)
    rw [sub_zero, mul_one, ENNReal.ofReal_natCast]
  have hlipD : LipschitzOnWith (M : ℝ≥0) (D.pt ∘ P') (Icc (0 : ℝ) 1) := by
    intro u hu v hv
    change D (P' u, P' v) ≤ _
    rw [hP', IccExtend_of_mem zero_le_one P hu, IccExtend_of_mem zero_le_one P hv]
    refine (le_localRho D K _ _).trans ((hlip ⟨u, hu⟩ ⟨v, hv⟩).trans (le_of_eq ?_))
    rw [Subtype.edist_eq]
    rfl
  have hlen01 : D.len P' 0 1 ≤ codeLen (localRho D K) P := by
    unfold codeLen ExtMetric.len
    rw [← curveLengthWith_edist]
    change curveLengthWith (fun x y : Space d => D (x, y)) P' 0 1 ≤ _
    exact curveLengthWith_mono fun u v _ _ _ => le_localRho D K _ _
  have hP'0 : P' 0 ∈ cbox (0 : Space d) r₀ := by
    rw [hP', IccExtend_of_mem zero_le_one P ⟨le_rfl, zero_le_one⟩]; exact hP0
  have hP'1 : P' 1 ∉ obox (0 : Space d) r₁ := by
    rw [hP', IccExtend_of_mem zero_le_one P ⟨zero_le_one, le_rfl⟩]; exact hP1
  obtain ⟨b, hb, hPb, hbefore⟩ := exists_first_exit hP'c.continuousOn
    (HigherDimLFPP.DGZ.isOpen_obox (0 : Space d) r₁) ⟨le_rfl, zero_le_one⟩ hP'1
  obtain ⟨a, ha, hPa, hafter⟩ := exists_last_exit hP'c.continuousOn
    (HigherDimLFPP.DGZ.isClosed_cbox (0 : Space d) r₀).isOpen_compl hb
    (by rw [mem_compl_iff, not_not]; exact hP'0)
  rw [mem_compl_iff, not_not] at hPa
  have hcb : cbox (0 : Space d) r₀ ⊆ obox (0 : Space d) r₁ := fun x hx i => (hx i).trans_lt hr
  have hab : a < b := by
    rcases ha.2.lt_or_eq with h | h
    · exact h
    · exfalso; rw [h] at hPa; exact hPb (hcb hPa)
  have hclo1 : ∀ τ ∈ Icc a b, P' τ ∈ cbox (0 : Space d) r₁ := by
    intro τ hτ
    have hτc : τ ∈ closure (Ico a b) := by rw [closure_Ico hab.ne]; exact hτ
    have hmaps : MapsTo P' (Ico a b) (cbox (0 : Space d) r₁) := fun u hu i =>
      (hbefore u ⟨ha.1.trans hu.1, hu.2⟩ i).le
    have := map_mem_closure hP'c hτc hmaps
    rwa [(HigherDimLFPP.DGZ.isClosed_cbox _ _).closure_eq] at this
  have hclo2 : ∀ τ ∈ Icc a b, P' τ ∉ obox (0 : Space d) r₀ := by
    intro τ hτ
    have hτc : τ ∈ closure (Ioc a b) := by rw [closure_Ioc hab.ne]; exact hτ
    have hmaps : MapsTo P' (Ioc a b) (obox (0 : Space d) r₀)ᶜ := fun u hu hin =>
      hafter u hu (fun i => (hin i).le)
    have := map_mem_closure hP'c hτc hmaps
    rwa [(HigherDimLFPP.DGZ.isOpen_obox _ _).isClosed_compl.closure_eq] at this
  have hnot_obox : ∀ {x : Space d} {r : ℝ}, x ∉ obox (0 : Space d) r → ∃ i, r ≤ |x i| := by
    intro x r hx
    simp only [HigherDimLFPP.DGZ.obox, mem_ofPred_eq, not_forall, not_lt] at hx
    obtain ⟨i, hi⟩ := hx
    exact ⟨i, by simpa using hi⟩
  have hcbox : ∀ {x : Space d} {r : ℝ}, x ∈ cbox (0 : Space d) r → ∀ i, |x i| ≤ r := by
    intro x r hx i
    simpa using hx i
  have hcurveP' : D.IsCurve P' a b :=
    ⟨hab.le, hlipD.continuousOn.mono (Icc_subset_Icc ha.1 hb.2)⟩
  obtain ⟨hcurve, hleneq⟩ := S11.isCurve_len_affine_to_unit D hcurveP' hab
  have hsub : ∀ s ∈ Icc (0 : ℝ) 1, a + s * (b - a) ∈ Icc a b := fun s hs =>
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hlen_ab : D.len P' a b ≤ D.len P' 0 1 := by
    have h1 := D.len_add P' ha.1 (hab.le.trans hb.2)
    have h2 := D.len_add P' hab.le hb.2
    rw [← h1, ← h2]
    exact le_add_left le_self_add
  have hlenle : D.len (fun s => P' (a + s * (b - a))) 0 1 ≤ codeLen (localRho D K) P := by
    rw [hleneq]; exact hlen_ab.trans hlen01
  have hba0 : 0 ≤ b - a := by linarith
  have hba1 : b - a ≤ 1 := by linarith [ha.1, hb.2]
  have hlipArm : LipschitzOnWith (M : ℝ≥0) (D.pt ∘ fun s => P' (a + s * (b - a))) (Icc 0 1) := by
    intro u hu v hv
    have hu' : a + u * (b - a) ∈ Icc (0 : ℝ) 1 :=
      ⟨ha.1.trans (hsub u hu).1, (hsub u hu).2.trans hb.2⟩
    have hv' : a + v * (b - a) ∈ Icc (0 : ℝ) 1 :=
      ⟨ha.1.trans (hsub v hv).1, (hsub v hv).2.trans hb.2⟩
    refine (hlipD hu' hv').trans ?_
    gcongr
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
    apply ENNReal.ofReal_le_ofReal
    have he : a + u * (b - a) - (a + v * (b - a)) = (u - v) * (b - a) := by ring
    rw [he, abs_mul, abs_of_nonneg hba0]
    exact mul_le_of_le_one_right (abs_nonneg _) hba1
  refine ⟨fun s => P' (a + s * (b - a)), hcurve,
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (hlenle.trans hcodeLen),
    (hP'c.comp (continuous_const.add (continuous_id.mul continuous_const))).continuousOn,
    fun s hs => ⟨hcbox (hclo1 _ (hsub s hs)), hnot_obox (hclo2 _ (hsub s hs))⟩, ?_, ?_,
    fun s hs => ⟨_, IccExtend_of_mem zero_le_one P (⟨ha.1.trans (hsub s hs).1,
      (hsub s hs).2.trans hb.2⟩)⟩, hlenle, hlipArm⟩
  · intro i
    have := hcbox hPa i
    simpa using this
  · simpa using hnot_obox hPb

/-! ### Lengths for an internal metric -/

/-- The length of a `D`-curve inside `T`, measured with `T`'s internal metric, is at most its
`D`-length. -/
theorem s08_curveLengthWith_localRho_le_len (D : ExtMetric (Space d)) {T : Set (Space d)}
    {γ : ℝ → Space d} {a b : ℝ} (hγ : D.IsCurve γ a b) (hT : MapsTo γ (Icc a b) T) :
    curveLengthWith (localRho D T) γ a b ≤ D.len γ a b := by
  have hstep : ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      localRho D T (γ u) (γ v) ≤ D.len γ u v := by
    intro u v hu huv hv
    have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hu hv
    exact D.internal_le_len T ⟨huv, hγ.2.mono hsub⟩ (hT.mono_left hsub)
  have hlen : ∀ u v, D.len γ u v =
      partitionSup (fun u' v' => D (γ u', γ v')) u v := fun u v => by
    rw [ExtMetric.len_eq_curveLengthWith]
    rfl
  calc curveLengthWith (localRho D T) γ a b
      ≤ partitionSup (fun u v => partitionSup (fun u' v' => D (γ u', γ v')) u v) a b := by
        unfold curveLengthWith
        refine partitionSup_mono fun u v hu huv hv => ?_
        rw [← hlen]
        exact hstep u v hu huv hv
    _ ≤ partitionSup (fun u' v' => D (γ u', γ v')) a b :=
        partitionSup_le fun p => p.sum_partitionSup_le _
    _ = D.len γ a b := (hlen a b).symm

/-! ### Monotonicity: clip core ≤ template core -/

/-- The test band lies in the enlarged band. -/
theorem s08TestBand_subset_BandK {r₀ r₁ η : ℝ} (hη : 0 < η) :
    s08TestBand (d := d) r₀ r₁ ⊆ s08BandK r₀ r₁ η := by
  rintro x ⟨hx1, i, hi⟩
  refine ⟨fun l => by simpa using (hx1 l).trans (by linarith : r₁ ≤ r₁ + η), fun h => ?_⟩
  have := h i
  simp only [PiLp.zero_apply, sub_zero] at this
  linarith

/-- A larger set and a smaller metric give a smaller constrained speed infimum. -/
theorem s08_csi_mono {ρ ρ' : Space d → Space d → ℝ≥0∞} {K K' : Set (Space d)} (hK : K ⊆ K')
    (hρ : ∀ x y, ρ x y ≤ ρ' x y) (x y : Space d) :
    Appendix.constrainedSpeedInf ρ K' x y ≤ Appendix.constrainedSpeedInf ρ' K x y := by
  unfold Appendix.constrainedSpeedInf
  refine le_iInf fun c => le_iInf fun P => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun hP => ?_
  exact iInf_le_of_le c (iInf_le_of_le (fun t => ⟨P t, hK (P t).2⟩) (iInf_le_of_le h0
    (iInf_le_of_le h1 (iInf_le_of_le (fun s t => (hρ _ _).trans (hP s t)) le_rfl))))

/-- **The clipped core is at most the template core (deterministic).** Let
`T = s08BandK r₀ r₁ η ∩ s08Orthant S sg`. If `T ⊆ Kr`, every point of `Kr` in the test band
`s08TestBand r₀ r₁` lies in the orthant, points of `Kr` in `hole` lie in `cbox 0 r₀` and points of `Kr`
outside `outer` lie outside `obox 0 r₁`, then S15's core excess of `(Kr, hole, outer)` is at most that
of `(T, cbox 0 r₀, obox 0 r₁)`: every admissible arm of `Kr` trims to an admissible arm of `T` (same
speed bound, smaller length, points among its points), and constrained distances only grow. -/
theorem s08_core_le_orth (D : ExtMetric (Space d)) {Kr hole outer : Set (Space d)} {r₀ r₁ η : ℝ}
    (hr : r₀ < r₁) (hη : 0 < η) {S : Finset (Fin d)} {sg : Fin d → ℤ} (ε : ℝ)
    (hT : s08BandK r₀ r₁ η ∩ s08Orthant S sg ⊆ Kr)
    (hband : ∀ x ∈ Kr, x ∈ s08TestBand r₀ r₁ → x ∈ s08Orthant S sg)
    (hhole : ∀ x ∈ Kr, x ∈ hole → x ∈ cbox (0 : Space d) r₀)
    (houter : ∀ x ∈ Kr, x ∉ outer → x ∉ obox (0 : Space d) r₁) :
    localCoreExcess (localRho D Kr) Kr hole outer ε 1 ≤
      localCoreExcess (localRho D (s08BandK r₀ r₁ η ∩ s08Orthant S sg))
        (s08BandK r₀ r₁ η ∩ s08Orthant S sg) (cbox (0 : Space d) r₀) (obox (0 : Space d) r₁)
        ε 1 := by
  set T := s08BandK r₀ r₁ η ∩ s08Orthant S sg with hTdef
  have hρ : ∀ x y, localRho D Kr x y ≤ localRho D T x y := fun x y =>
    internalEDist_anti (image_mono hT) _ _
  have htrim : ∀ (P : CurveCode d) (M : ℕ), IsArmCode Kr hole outer P →
      IsLipCode (localRho D Kr) M P →
      ∃ P' : CurveCode d, IsArmCode T (cbox (0 : Space d) r₀) (obox (0 : Space d) r₁) P' ∧
        IsLipCode (localRho D T) M P' ∧ (∀ t, ∃ t', P' t = P t') ∧
        codeLen (localRho D T) P' ≤ codeLen (localRho D Kr) P := by
    intro P M hP hlip
    obtain ⟨Parm, hcurve, -, hcont, hbandP, hstart, hend, hpts, hlenle, hlipP⟩ :=
      s08_trim_code_lip D hr (hhole _ (hP.1 code0) hP.2.1) (houter _ (hP.1 code1) hP.2.2) hlip
    have hmapsT : MapsTo Parm (Icc 0 1) T := by
      intro s hs
      refine ⟨s08TestBand_subset_BandK hη (hbandP hs), ?_⟩
      obtain ⟨t, ht⟩ := hpts s hs
      exact hband _ (by rw [ht]; exact hP.1 t) (hbandP hs)
    let P' : CurveCode d := ⟨fun t => Parm t, hcont.comp_continuous continuous_subtype_val
      fun t => t.2⟩
    have hP'apply : ∀ t : Icc (0 : ℝ) 1, P' t = Parm t := fun t => rfl
    refine ⟨P', ⟨fun t => hmapsT t.2, ?_, ?_⟩, ?_, ?_, ?_⟩
    · show Parm 0 ∈ cbox (0 : Space d) r₀
      intro i
      simpa using hstart i
    · show Parm 1 ∉ obox (0 : Space d) r₁
      intro h
      obtain ⟨i, hi⟩ := hend
      have := h i
      simp only [PiLp.zero_apply, sub_zero] at this
      change |Parm 1 i| < r₁ at this
      linarith
    · -- the speed bound for `T`'s internal metric
      have key : ∀ s t : Icc (0 : ℝ) 1, (s : ℝ) ≤ t →
          localRho D T (P' s) (P' t) ≤ (M : ℝ≥0∞) * edist s t := by
        intro s t hst
        have h := internalEDist_le_of_lipschitzOn (Y := D.pt '' T) hst
          (hlipP.mono (Icc_subset_Icc s.2.1 t.2.2))
          (fun u hu => ⟨Parm u, hmapsT ⟨s.2.1.trans hu.1, hu.2.trans t.2.2⟩, rfl⟩)
        have he : edist s t = ENNReal.ofReal ((t : ℝ) - s) := by
          rw [Subtype.edist_eq, edist_dist, Real.dist_eq, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr hst)]
        rw [he]
        exact h
      intro s t
      rcases le_total (s : ℝ) t with hst | hts
      · exact key s t hst
      · rw [edist_comm s t]
        change internalEDist (D.pt '' T) (D.pt (P' s)) (D.pt (P' t)) ≤ _
        rw [internalEDist_comm]
        exact key t s hts
    · intro t
      obtain ⟨t', ht'⟩ := hpts t t.2
      exact ⟨t', ht'⟩
    · -- lengths
      unfold codeLen
      have hcongr : curveLengthWith (localRho D T) (IccExtend zero_le_one P') 0 1 =
          curveLengthWith (localRho D T) Parm 0 1 := by
        unfold curveLengthWith
        refine partitionSup_congr fun u v hu huv hv => ?_
        rw [IccExtend_of_mem zero_le_one P' ⟨hu, huv.trans hv⟩,
          IccExtend_of_mem zero_le_one P' ⟨hu.trans huv, hv⟩]
        rfl
      rw [hcongr]
      refine (s08_curveLengthWith_localRho_le_len D hcurve hmapsT).trans ?_
      exact hlenle
  unfold localCoreExcess
  refine iSup₂_le fun x hx => ?_
  obtain ⟨hP, hQ, hPl, hQl⟩ := hx
  obtain ⟨P', hP'a, hP'l, hP'pts, hP'len⟩ := htrim _ _ hP hPl
  obtain ⟨Q', hQ'a, hQ'l, hQ'pts, hQ'len⟩ := htrim _ _ hQ hQl
  refine le_trans ?_ (le_iSup₂ (f := fun (y : (CurveCode d × CurveCode d) × ℕ)
    (_ : AdmissiblePair (localRho D T) T (cbox (0 : Space d) r₀) (obox (0 : Space d) r₁) y) =>
      coreExcessValue (localRho D T) T ε 1 y.1.1 y.1.2) ((P', Q'), x.2)
    ⟨hP'a, hQ'a, hP'l, hQ'l⟩)
  unfold coreExcessValue
  refine ENNReal.div_le_div_right (tsub_le_tsub ?_ ?_) _
  · unfold codeSetDist
    refine le_iInf fun uv => ?_
    obtain ⟨u, hu⟩ := hP'pts uv.1
    obtain ⟨v, hv⟩ := hQ'pts uv.2
    refine iInf_le_of_le (u, v) ?_
    rw [hu, hv]
    exact s08_csi_mono hT hρ _ _
  · exact mul_le_mul' le_rfl (add_le_add hP'len hQ'len)

end PositiveQMetric

#print axioms PositiveQMetric.s08_core_comap
#print axioms PositiveQMetric.s08_trim_code_lip
#print axioms PositiveQMetric.s08_curveLengthWith_localRho_le_len
#print axioms PositiveQMetric.s08_core_le_orth
