import AlmostSureLFPP.PdhBase
import AlmostSureLFPP.PdhDet
import AlmostSureLFPP.SqcHeat
import AlmostSureLFPP.KapMain

/-!
# D3 for the heat kernel, fourth file: the weights `kχ` along one subsequence

* `diag`: countably many sequences of random variables, each with almost sure convergence along a further subsequence of every subsequence, converge almost surely along one common subsequence.
* `Mdl m D`: for every pinned field the metrics of the heat kernel converge to `D` in the lsc topology, and at the pair `(0,e₁)`; `exists_mdl`: such `m`, `D` exist.
* `ae_wconv`: along one subsequence, for all bumps `χ_i` and all `k`, convergence at `(0,e₁)` for the weights `kχ_i`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF addFun)
open SupercriticalLQGUniqueness (IsLFPPExponent IsHeatSmoothing)
open AlmostSureLFPP.Skel
open scoped ENNReal BoundedContinuousFunction

namespace AlmostSureLFPP.Pdh

/-! ### One subsequence for countably many limits -/

theorem diag {C : ℕ → (ℕ → ℕ) → Prop} (hC : ∀ i u v (r : ℕ → ℕ), Tendsto r atTop atTop → (∀ᶠ n in atTop, v n = u (r n)) → C i u → C i v)
    (h : ∀ i u, StrictMono u → ∃ s : ℕ → ℕ, StrictMono s ∧ C i (u ∘ s)) : ∃ v : ℕ → ℕ, StrictMono v ∧ ∀ i, C i v := by
  choose! s hs hsC using h
  let U : ℕ → ℕ → ℕ := fun i => Nat.rec (s 0 id) (fun i u => u ∘ s (i + 1) u) i
  have hU0 : U 0 = s 0 id := rfl
  have hUs : ∀ i, U (i + 1) = U i ∘ s (i + 1) (U i) := fun _ => rfl
  have hUm : ∀ i, StrictMono (U i) := fun i => by
    induction i with
    | zero => exact hs 0 id strictMono_id
    | succ i ih => rw [hUs]; exact ih.comp (hs _ _ ih)
  have hUC : ∀ i, C i (U i) := fun i => by
    cases i with
    | zero => exact hsC 0 id strictMono_id
    | succ i => rw [hUs]; exact hsC _ _ (hUm i)
  have hr : ∀ i j, ∃ r : ℕ → ℕ, StrictMono r ∧ U (i + j) = U i ∘ r := fun i j => by
    induction j with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ j ih =>
      obtain ⟨r, h1, h2⟩ := ih
      exact ⟨r ∘ s (i + j + 1) (U (i + j)), h1.comp (hs _ _ (hUm _)), by rw [← add_assoc, hUs, h2]; rfl⟩
  refine ⟨fun n => U n n, strictMono_nat_of_lt_succ fun n => ?_, fun i => ?_⟩
  · rw [hUs]; exact (hUm n) ((Nat.lt_succ_self n).trans_le ((hs _ _ (hUm n)).id_le _))
  · choose r h1 h2 using hr i
    refine hC i (U i) _ (fun n => r (n - i) n) (tendsto_atTop_mono (fun n => (h1 (n - i)).id_le n) tendsto_id) ?_ (hUC i)
    filter_upwards [eventually_ge_atTop i] with n hn
    have h3 := congrFun (h2 (n - i)) n
    rwa [Nat.add_sub_cancel' hn] at h3

/-! ### The limit metric for the heat kernel -/

abbrev e1 : Space 2 := HigherDimLFPP.e₁ 2

theorem symm_e1 : planeIso.symm e1 = 1 := by
  rw [LinearIsometryEquiv.symm_apply_eq]
  change _ = Complex.orthonormalBasisOneI.repr 1
  ext i
  rw [Complex.orthonormalBasisOneI_repr_apply]
  fin_cases i <;> simp [e1, HigherDimLFPP.e₁]

/-- For every pinned field and its heat versions: convergence in the lsc topology and at the pair `(0,e₁)`, along subsequences. -/
structure Mdl (ψ : ℝ) (m : Scale → ℝ) (D : Distribution 2 → LSCMetric (Space 2)) : Prop where
  pos : ∀ ε, 0 < m ε
  epi : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution 2), IsNormalizedLGF h P → ∀ X : Scale → Ω → C(Space 2, ℝ), (∀ ε, Sqc.HV P h ε (X ε)) → ConvP P ψ m X fun ω => D (h ω)
  pt : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution 2), IsNormalizedLGF h P → ∀ X : Scale → Ω → C(Space 2, ℝ), (∀ ε, Sqc.HV P h ε (X ε)) →
    SeqConv P (fun ε ω => ENNReal.ofReal (m ε)⁻¹ * lfppDist ψ (X ε ω) (0, e1)) fun ω => D (h ω) (0, e1)

theorem exists_mdl {ψ : ℝ} (hψ : ψ ∈ Ioi (0 : ℝ)) {q : ℝ} (hq : IsLFPPExponent ⟨ψ, hψ⟩ q) : ∃ (m : Scale → ℝ) (D : LQGMetric.DistC → SupercriticalLQGUniqueness.LSCMetric), SupercriticalLQGUniqueness.IsStrongLQGMetric ⟨ψ, hψ⟩ q D ∧ Mdl ψ m (ofPlane D) := by
  choose mP hmP _ using fun ε : Ioi (0 : ℝ) => SupercriticalLQGUniqueness.existsUnique_isLFPPNormalizer ⟨ψ, hψ⟩ ε
  obtain ⟨D, hD, hlim⟩ := SupercriticalLQGUniqueness.exists_strongLQGMetric_lfppLimit ⟨ψ, hψ⟩ q hq
  refine ⟨fun ε => mP ⟨ε.1, ε.2⟩, D, hD, fun ε => (mP _).2, fun {Ω} _ P _ h hh X hX ε hε => ?_, fun {Ω} _ P _ h hh X hX ε hε => ?_⟩
  · obtain ⟨s, hs, H⟩ := hlim mP hmP P _ (isGFFPlusBddCont (ST.isWholePlaneGFF_toPlane hh.1)) (fun ε => fun ω => onC (X ⟨ε.1, ε.2⟩ ω)) (fun ε => hX ⟨ε.1, ε.2⟩) (fun n => ⟨(ε n).1, (ε n).2⟩) (ST.tendsto_smallScales.1 hε)
    exact ⟨s, hs, H.mono fun ω hω => epi_of_lsc hω⟩
  have hg := ST.isWholePlaneGFF_toPlane hh.1
  let c : Ω → ℝ := fun ω => -LQGMetric.circleAvg (toPlane (h ω)) 1 0
  have hc : Measurable c := ((LQGMetric.measurable_circleAvg_left 1 0).comp hg.measurable).neg
  have hg' := hg.addConst hc
  have hn : SupercriticalLQGUniqueness.IsNormalizedWholePlaneGFF (fun ω => LQGMetric.addConst (toPlane (h ω)) (c ω)) P := by
    refine ⟨hg', ?_⟩
    filter_upwards [SupercriticalLQGUniqueness.Uniqueness.Toolkit.AnnulusIteration.ae_isCircleAverage_circleAvg hg ⟨1, Set.mem_Ioi.mpr one_pos⟩ 0] with ω hω
    have h1 := SupercriticalLQGUniqueness.Uniqueness.EndSaving.Scaling.isCircleAverage_addConst _ _ _ _ (c ω) hω
    rwa [show LQGMetric.circleAvg (toPlane (h ω)) ((⟨1, Set.mem_Ioi.mpr one_pos⟩ : Ioi (0 : ℝ)) : ℝ) 0 + c ω = 0 from add_neg_cancel _] at h1
  have hX2 : ∀ ε : Ioi (0 : ℝ), IsHeatSmoothing P (fun ω => LQGMetric.addConst (toPlane (h ω)) (c ω)) ε fun ω => onC (X ⟨ε.1, ε.2⟩ ω + ContinuousMap.const _ (c ω)) := fun ε => heat_sub_const (hX ⟨ε.1, ε.2⟩) c
  obtain ⟨s, hs, H⟩ := base_plane ⟨ψ, hψ⟩ q hq mP hmP hD.1 P _ hn _ hX2 (hlim mP hmP P _ (isGFFPlusBddCont hg') _ hX2) (fun n => ⟨(ε n).1, (ε n).2⟩) (ST.tendsto_smallScales.1 hε)
  have hgc := ST.isGFFPlusCont_toPlane hh
  refine ⟨s, hs, ?_⟩
  filter_upwards [H, hD.2.1 P _ hgc, hD.2.2.2.1 P _ hgc] with ω h1 h2 h3
  have h4 : D (LQGMetric.addConst (toPlane (h ω)) (c ω)) (0, 1) = ENNReal.ofReal (Real.exp (ψ * c ω)) * D (toPlane (h ω)) (0, 1) := by
    have := congrFun (h3 (ContinuousMap.const ℂ (c ω))) (0, 1)
    rw [SupercriticalLQGUniqueness.weylScale_const _ _ _ h2] at this
    exact this.symm
  have h5 : ∀ n, SupercriticalLQGUniqueness.lfppDistance ψ (onC (X (ε (s n)) ω + ContinuousMap.const _ (c ω))) (0, 1) = ENNReal.ofReal (Real.exp (ψ * c ω)) * lfppDist ψ (X (ε (s n)) ω) (0, e1) := fun n => by
    rw [← lfppDist_add_const, ← lfppDistance_onC, symm_e1, map_zero]
  have h6 : ENNReal.ofReal (Real.exp (-(ψ * c ω))) * ENNReal.ofReal (Real.exp (ψ * c ω)) = 1 := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one]
  have h7 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (Real.exp (-(ψ * c ω)))) h1 (Or.inr ENNReal.ofReal_ne_top)
  rw [h4, ← mul_assoc, h6, one_mul] at h7
  have h8 : ofPlane D (h ω) (0, e1) = D (toPlane (h ω)) (0, 1) := by
    change D (toPlane (h ω)) (planeIso.symm 0, planeIso.symm e1) = _
    rw [symm_e1, map_zero]
  rw [h8]
  refine h7.congr fun n => ?_
  change _ * (_ * SupercriticalLQGUniqueness.lfppDistance ψ (onC (X (ε (s n)) ω + ContinuousMap.const _ (c ω))) (0, 1)) = _
  rw [h5, mul_left_comm (ENNReal.ofReal _) (ENNReal.ofReal _), ← mul_assoc (ENNReal.ofReal (Real.exp (-(ψ * c ω)))), h6, one_mul]

/-! ### The weights -/

section
variable {ψ q : ℝ} {m : Scale → ℝ} {D : Distribution 2 → LSCMetric (Space 2)}

theorem conv_shift (hD : IsLQGMetric ψ q D) (M : Mdl ψ m D) {f : C(Space 2, ℝ)} (hf : f ∈ Dir.Csm 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → Distribution 2} (hh : IsNormalizedLGF h P)
    {X : Scale → Ω → C(Space 2, ℝ)} (hX : ∀ ε, Sqc.HV P h ε (X ε)) :
    ∃ g : Scale → C(Space 2, ℝ), (∀ ε : ℕ → Scale, Tendsto ε atTop Assembly.smallScales → ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ z, |g (ε n) z - f z| ≤ η) ∧
      SeqConv P (fun ε ω => ENNReal.ofReal (m ε)⁻¹ * lfppDist ψ (X ε ω + g ε) (0, e1)) fun ω => expWeight ψ f (D (h ω)) (0, e1) := by
  obtain ⟨hfs, hfc⟩ := hf
  set c := Dir.sav f with hc
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous f.continuous
  let F : Space 2 →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => f x - c) (f.continuous.sub continuous_const) (B + ‖c‖) fun x => (norm_sub_le _ _).trans (add_le_add_left (hB x) _)
  have hFu : UniformContinuous F := (hfc.uniformContinuous_of_continuous f.continuous).sub uniformContinuous_const
  obtain ⟨P', _, h1, h2, h3⟩ := Dir.exists_field_shift le_rfl P hh f hfs hfc
  choose G hG hGv using fun ε => Sqc.version_add P (hX ε) F
  refine ⟨fun ε => G ε + ContinuousMap.const _ c, fun ε hε η hη => ?_, fun ε hε => ?_⟩
  · filter_upwards [Sqc.unif_heat F hFu (ST.tendsto_smallScales.1 hε) hη] with n hn x
    have e : (G (ε n) + ContinuousMap.const _ c : C(Space 2, ℝ)) x - f x = heatConv (ε n) F x - F x := by
      change G (ε n) x + c - f x = _ - (f x - c); rw [hG]; ring
    rw [e]; exact hn x
  · obtain ⟨s, hs, H⟩ := M.pt P' _ h3 (fun ε ω => X ε ω + G ε) (fun ε z => h1.ae_le (hGv ε z)) ε hε
    refine ⟨s, hs, ?_⟩
    filter_upwards [h2.ae_le H, Dir.ae_weyl hD hh] with ω h6 h7
    rw [h7] at h6
    rw [Dir.expWeight_shift ψ c]
    refine (ENNReal.Tendsto.const_mul h6 (Or.inr ENNReal.ofReal_ne_top)).congr fun n => ?_
    rw [mul_left_comm, ← lfppDist_add_const, add_assoc]

/-- **one subsequence for the lsc convergence and for countably many weights** -/
theorem ae_weights (hD : IsLQGMetric ψ q D) (M : Mdl ψ m D) {f : ℕ → C(Space 2, ℝ)} (hf : ∀ i, f i ∈ Dir.Csm 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → Distribution 2} (hh : IsNormalizedLGF h P)
    {X : Scale → Ω → C(Space 2, ℝ)} (hX : ∀ ε, Sqc.HV P h ε (X ε)) (ε : ℕ → Scale) (hε : Tendsto ε atTop Assembly.smallScales) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ ω ∂P, Assembly.EpiConverges (fun n p => ENNReal.ofReal (m (ε (s n)))⁻¹ * lfppDist ψ (X (ε (s n)) ω) p) (D (h ω)) ∧
      ∀ i, ∃ g : ℕ → C(Space 2, ℝ), (∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ z, |g n z - f i z| ≤ η) ∧ Tendsto (fun n => ENNReal.ofReal (m (ε (s n)))⁻¹ * lfppDist ψ (X (ε (s n)) ω + g n) (0, e1)) atTop (𝓝 (expWeight ψ (f i) (D (h ω)) (0, e1))) := by
  choose g hg hgc using fun i => conv_shift hD M (hf i) P hh hX
  obtain ⟨s₀, hs₀, H₀⟩ := M.epi P h hh X hX ε hε
  have hε₀ := hε.comp hs₀.tendsto_atTop
  obtain ⟨v, hv, H⟩ := diag (C := fun i u => ∀ᵐ ω ∂P, Tendsto (fun n => ENNReal.ofReal (m (ε (s₀ (u n))))⁻¹ * lfppDist ψ (X (ε (s₀ (u n))) ω + g i (ε (s₀ (u n)))) (0, e1)) atTop (𝓝 (expWeight ψ (f i) (D (h ω)) (0, e1))))
    (fun i u v r hr huv hu => hu.mono fun ω hω => (hω.comp hr).congr' (huv.mono fun n hn => by simp only [Function.comp, hn]))
    (fun i u hu => hgc i (fun n => ε (s₀ (u n))) (hε₀.comp hu.tendsto_atTop))
  refine ⟨s₀ ∘ v, hs₀.comp hv, ?_⟩
  filter_upwards [H₀, ae_all_iff.2 H] with ω h1 h2
  exact ⟨Skel.tendsto_scT.2 ((Skel.tendsto_scT.1 h1).comp hv.tendsto_atTop), fun i => ⟨fun n => g i (ε (s₀ (v n))), hg i _ (hε₀.comp hv.tendsto_atTop), h2 i⟩⟩

end

end AlmostSureLFPP.Pdh
