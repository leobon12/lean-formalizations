import NonposCharge.Proofs.S10CanB
import NonposCharge.Proofs.S11WinA
import NonposCharge.Proofs.S08Clo

/-!
# Proposition 10.5 (`prop:canonsystem`): (S1), (S2), and the images of an element of `𝔒_*` under exchange and doubling

`canon_cocycle` is (S1), `canon_cameronMartin` is (S2). `swapEnv ω = lim ω^{s_n,t_n}` is `ω^sw` in part (a); `diagEnv ω = lim ω^{t_n,t_n}` is the element whose law is that of `(W,D,D)`, used in part (b).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S10Can
open S10Loc S10Lim

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### (S1) -/

theorem shift_iterate (S : Setup K P) (k : ℕ → S.limitSet ξ → PosReal) (hk : k = (S.canon ξ).kD ∨ k = (S.canon ξ).kE)
    (h0 : ∀ ω, k 0 ω = 1) : ∀ (i j : ℕ) (ω : S.limitSet ξ), k (i + j) ω = k i ω * k j ((S.canon ξ).shift^[i] ω) := by
  have h1 : ∀ (j : ℕ) (ω : S.limitSet ξ), k j ((S.canon ξ).shift ω) = k (j + 1) ω * (k 1 ω)⁻¹ := by
    rcases hk with rfl | rfl <;> exact fun j ω => rfl
  intro i
  induction i with
  | zero => intro j ω; simp [h0]
  | succ i ih =>
    intro j ω
    rw [Function.iterate_succ_apply]
    have e1 := ih j ((S.canon ξ).shift ω)
    rw [h1, h1] at e1
    have e2 : k (i + 1 + j) ω = k (i + j + 1) ω := by rw [add_right_comm]
    rw [e2]
    calc k (i + j + 1) ω = k (i + j + 1) ω * (k 1 ω)⁻¹ * k 1 ω := by group
      _ = k (i + 1) ω * (k 1 ω)⁻¹ * k j ((S.canon ξ).shift^[i] ((S.canon ξ).shift ω)) * k 1 ω := by rw [e1]
      _ = _ := by rw [mul_right_comm, inv_mul_cancel_right]

/-- Both sequences are limits of `κ_j = a_{t-j}/a_t`. -/
theorem exists_kap_limit (S : Setup K P) (k : ℕ → S.limitSet ξ → PosReal) (hk : k = (S.canon ξ).kD ∨ k = (S.canon ξ).kE) (ω : S.limitSet ξ) :
    ∃ t : ℕ → ℝ≥0, Tendsto t atTop atTop ∧ ∀ j, Tendsto (fun n => S.kap ξ (t n) j) atTop (𝓝 (k j ω)) := by
  obtain ⟨t, s, ht, hs, h⟩ := ω.2
  rcases hk with rfl | rfl
  · exact ⟨t, ht, fun j => (((continuous_apply j).comp continuous_fst).tendsto ω.1).comp h⟩
  · exact ⟨s, hs, fun j => (((continuous_apply j).comp (continuous_fst.comp continuous_snd)).tendsto ω.1).comp h⟩

theorem canon_cocycle (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (S : Setup K P) :
    ∀ k : ℕ → S.limitSet ξ → PosReal, k = (S.canon ξ).kD ∨ k = (S.canon ξ).kE →
    (∀ ω, k 0 ω = 1) ∧ (∀ (i j : ℕ) (ω : S.limitSet ξ), k (i + j) ω = k i ω * k j ((S.canon ξ).shift^[i] ω)) ∧
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (ω : S.limitSet ξ),
      C⁻¹ * (2 : ℝ) ^ ((chi K ξ - δ) * j) ≤ k j ω ∧ (k j ω : ℝ) ≤ C * (2 : ℝ) ^ ((chi K ξ + δ) * j) := by
  intro k hk
  have h0 : ∀ ω, k 0 ω = 1 := fun ω => by
    obtain ⟨t, -, h⟩ := exists_kap_limit S k hk ω
    exact tendsto_nhds_unique (h 0) (by simp only [S.kap_zero]; exact tendsto_const_nhds)
  refine ⟨h0, shift_iterate S k hk h0, fun δ hδ => ?_⟩
  obtain ⟨C, hC, hr⟩ := Clo.exists_ratio hd K hξ hq hδ
  refine ⟨C, hC, fun j ω => ?_⟩
  obtain ⟨t, ht, h⟩ := exists_kap_limit S k hk ω
  have h1 : Tendsto (fun n => (S.kap ξ (t n) j : ℝ)) atTop (𝓝 (k j ω : ℝ)) := (continuous_subtype_val.tendsto _).comp (h j)
  have key : ∀ᶠ n in atTop, C⁻¹ * (2 : ℝ) ^ ((chi K ξ - δ) * j) ≤ (S.kap ξ (t n) j : ℝ) ∧ (S.kap ξ (t n) j : ℝ) ≤ C * (2 : ℝ) ^ ((chi K ξ + δ) * j) := by
    filter_upwards [ht.eventually (eventually_ge_atTop (j : ℝ≥0))] with n hn
    obtain ⟨h2, h3⟩ := hr S (t n - j) j
    rw [tsub_add_cancel_of_le hn] at h2 h3
    have ha := S.a_pos hξ (t n)
    have hb := S.a_pos hξ (t n - j)
    have e : (S.kap ξ (t n) j : ℝ) = (S.a ξ (t n) / S.a ξ (t n - j))⁻¹ := by rw [S.coe_kap hξ, inv_div]
    have hp : 0 < S.a ξ (t n) / S.a ξ (t n - j) := div_pos ha hb
    have e1 : ∀ x : ℝ, (2 : ℝ) ^ (-x * ((j : ℝ≥0) : ℝ)) = ((2 : ℝ) ^ (x * j))⁻¹ := fun x => by
      rw [← Real.rpow_neg zero_le_two, neg_mul]; rfl
    rw [e1] at h2 h3
    rw [e]
    have p1 : 0 < (2 : ℝ) ^ ((chi K ξ - δ) * j) := Real.rpow_pos_of_pos two_pos _
    have p2 : 0 < (2 : ℝ) ^ ((chi K ξ + δ) * j) := Real.rpow_pos_of_pos two_pos _
    constructor
    · have := inv_anti₀ hp h3
      rwa [mul_inv, inv_inv] at this
    · have := inv_anti₀ (by positivity) h2
      rwa [mul_inv, inv_inv, inv_inv] at this
  exact ⟨ge_of_tendsto h1 (key.mono fun n hn => hn.1), le_of_tendsto h1 (key.mono fun n hn => hn.2)⟩

/-! ### Exchange and doubling -/

/-- The image of an element of `𝔛` when the families are mapped by `g`. -/
def mapEnv (g : FamLSC d × FamLSC d → FamLSC d × FamLSC d) (κ κ' : ℕ → PosReal) (e : Env d) : Env d :=
  (κ, κ', fun j => ⟨(e.2.2 j).toMeasure.map (Prod.map id g)⟩)

theorem tendsto_mapEnv (hξ : 0 ≤ ξ) (S : Setup K P) {g : FamLSC d × FamLSC d → FamLSC d × FamLSC d} (hg : Continuous g) {t s t' s' : ℕ → ℝ≥0} {e : Env d}
    (h : Tendsto (fun n => S.env ξ (t n) (s n)) atTop (𝓝 e)) {κ κ' : ℕ → PosReal} (h1 : ∀ j, Tendsto (fun n => S.kap ξ (t' n) j) atTop (𝓝 (κ j)))
    (h2 : ∀ j, Tendsto (fun n => S.kap ξ (s' n) j) atTop (𝓝 (κ' j)))
    (h3 : ∀ n (j : ℕ) ω, g ((S.dMet ξ (t n - j) ω).fam, (S.dMet ξ (s n - j) ω).fam) = ((S.dMet ξ (t' n - j) ω).fam, (S.dMet ξ (s' n - j) ω).fam)) :
    Tendsto (fun n => S.env ξ (t' n) (s' n)) atTop (𝓝 (mapEnv g κ κ' e)) := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  have := S10Lim.secondCountable_of_compact (FamLSC d)
  refine (tendsto_pi_nhds.2 h1).prodMk_nhds ((tendsto_pi_nhds.2 h2).prodMk_nhds (tendsto_pi_nhds.2 fun j => ?_))
  have h4 := tendsto_map ((((continuous_apply j).comp (continuous_snd.comp continuous_snd)).tendsto e).comp h) hg hg.measurable
  refine h4.congr fun n => NoiseLaw.ext ?_
  have hX : Measurable fun ω => ((S.dMet ξ (t n - j) ω).fam, (S.dMet ξ (s n - j) ω).fam) :=
    (measurable_dMet_fam S hξ _).prodMk (measurable_dMet_fam S hξ _)
  refine (Measure.map_map (measurable_id.prodMap hg.measurable) ((measurable_noise S).prodMk hX)).trans ?_
  exact congrArg (Measure.map · P) (funext fun ω => Prod.ext rfl (h3 n j ω))

theorem exists_swap (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (S : Setup K P) (ω : S.limitSet ξ) :
    ∃ ω' : S.limitSet ξ, (S.canon ξ).law ω' = ((S.canon ξ).law ω).map (fun p => (p.1, p.2.2, p.2.1)) ∧
      ∀ j, (S.canon ξ).kD j ω' = (S.canon ξ).kE j ω ∧ (S.canon ξ).kE j ω' = (S.canon ξ).kD j ω := by
  obtain ⟨t, s, ht, hs, h⟩ := ω.2
  have hD : ∀ j, Tendsto (fun n => S.kap ξ (t n) j) atTop (𝓝 (ω.1.1 j)) := fun j => (((continuous_apply j).comp continuous_fst).tendsto ω.1).comp h
  have hE : ∀ j, Tendsto (fun n => S.kap ξ (s n) j) atTop (𝓝 (ω.1.2.1 j)) := fun j =>
    (((continuous_apply j).comp (continuous_fst.comp continuous_snd)).tendsto ω.1).comp h
  let ω' : S.limitSet ξ := ⟨mapEnv Prod.swap ω.1.2.1 ω.1.1 ω.1, s, t, hs, ht, tendsto_mapEnv hξ.le S continuous_swap h hE hD fun _ _ _ => rfl⟩
  refine ⟨ω', ?_, fun j => ⟨rfl, rfl⟩⟩
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  have := S10Lim.secondCountable_of_compact (FamLSC d)
  have h1 := aemeasurable_canon hd hξ hq S ω'.2
  have h2 := aemeasurable_canon hd hξ hq S ω.2
  have hm : Measurable (Prod.map id Prod.swap : Noise d × FamLSC d × FamLSC d → _) := measurable_id.prodMap measurable_swap
  have hs : Measurable fun p : Triple d => ((p.1, p.2.2, p.2.1) : Triple d) :=
    measurable_fst.prodMk ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))
  change ((ω.1.2.2 0).toMeasure.map (Prod.map id Prod.swap)).map _ = ((ω.1.2.2 0).toMeasure.map _).map _
  rw [AEMeasurable.map_map_of_aemeasurable h1 hm.aemeasurable, AEMeasurable.map_map_of_aemeasurable hs.aemeasurable h2]
  rfl

/-- The element of `𝔒_*` whose law is that of `(W,D,D)`. -/
theorem exists_diag (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (S : Setup K P) (ω : S.limitSet ξ) :
    ∃ ω' : S.limitSet ξ, (S.canon ξ).law ω' = ((S.canon ξ).law ω).map (fun p => (p.1, p.2.1, p.2.1)) ∧
      ∀ j, (S.canon ξ).kD j ω' = (S.canon ξ).kD j ω ∧ (S.canon ξ).kE j ω' = (S.canon ξ).kD j ω := by
  obtain ⟨t, s, ht, hs, h⟩ := ω.2
  have hD : ∀ j, Tendsto (fun n => S.kap ξ (t n) j) atTop (𝓝 (ω.1.1 j)) := fun j => (((continuous_apply j).comp continuous_fst).tendsto ω.1).comp h
  let g : FamLSC d × FamLSC d → FamLSC d × FamLSC d := fun q => (q.1, q.1)
  have hg : Continuous g := continuous_fst.prodMk continuous_fst
  let ω' : S.limitSet ξ := ⟨mapEnv g ω.1.1 ω.1.1 ω.1, t, t, ht, ht, tendsto_mapEnv hξ.le S hg h hD hD fun _ _ _ => rfl⟩
  refine ⟨ω', ?_, fun j => ⟨rfl, rfl⟩⟩
  have h1 := aemeasurable_canon hd hξ hq S ω'.2
  have h2 := aemeasurable_canon hd hξ hq S ω.2
  have hm : Measurable (Prod.map id g : Noise d × FamLSC d × FamLSC d → _) := measurable_id.prodMap (measurable_fst.prodMk measurable_fst)
  have hs : Measurable fun p : Triple d => ((p.1, p.2.1, p.2.1) : Triple d) :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))
  change ((ω.1.2.2 0).toMeasure.map (Prod.map id g)).map _ = ((ω.1.2.2 0).toMeasure.map _).map _
  rw [AEMeasurable.map_map_of_aemeasurable h1 hm.aemeasurable, AEMeasurable.map_map_of_aemeasurable hs.aemeasurable h2]
  rfl

/-! ### (S2) -/

theorem canon_cameronMartin (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (S : Setup K P) (ω : S.limitSet ξ) (v : TestNoise d) :
    ((S.canon ξ).law ω).map (fun p => (shiftNoise v.toL2 p.1, weylMet p.2.1 fun x => Real.exp (ξ * v.T K x),
      weylMet p.2.2 fun x => Real.exp (ξ * v.T K x))) = ((S.canon ξ).law ω).withDensity fun p => cmDensity v.toL2 p.1 := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  have := S10Lim.secondCountable_of_compact (FamLSC d)
  obtain ⟨t, s, ht, hs, h⟩ := ω.2
  have hF := aemeasurable_canon hd hξ hq S ω.2
  let g : FamLSC d × FamLSC d → Fin 2 → FamLSC d := fun q => ![q.1, q.2]
  have hg : Continuous g := continuous_pi fun i => by fin_cases i <;> [exact continuous_fst; exact continuous_snd]
  have h0 : Tendsto (fun n => S.lawWith fun ω => ((S.dMet ξ (t n) ω).fam, (S.dMet ξ (s n) ω).fam)) atTop (𝓝 (ω.1.2.2 0)) := by
    have h1 := (((continuous_apply 0).comp (continuous_snd.comp continuous_snd)).tendsto ω.1).comp h
    simpa only [Setup.env, Function.comp_def, Nat.cast_zero, tsub_zero] using h1
  have hX : ∀ n, Measurable fun ω => ((S.dMet ξ (t n) ω).fam, (S.dMet ξ (s n) ω).fam) := fun n =>
    (measurable_dMet_fam S hξ.le (t n)).prodMk (measurable_dMet_fam S hξ.le (s n))
  have hG : Measurable (Prod.map id g : Noise d × FamLSC d × FamLSC d → Noise d × (Fin 2 → FamLSC d)) := measurable_id.prodMap hg.measurable
  have h2 : Tendsto (fun n => S.lawWith fun ω (i : Fin 2) => (S.dMet ξ ((![t, s] : Fin 2 → ℕ → ℝ≥0) i n) ω).fam) atTop
      (𝓝 ⟨(ω.1.2.2 0).toMeasure.map (Prod.map id g)⟩) := by
    refine (tendsto_map h0 hg hg.measurable).congr fun n => NoiseLaw.ext ?_
    refine (Measure.map_map hG ((measurable_noise S).prodMk (hX n))).trans ?_
    refine congrArg (Measure.map · P) (funext fun ω => Prod.ext rfl (funext fun i => ?_))
    fin_cases i <;> rfl
  have h3 := local_c hd hξ hq S (t := ![t, s]) (fun i => by fin_cases i <;> [exact ht; exact hs]) h2 v
  dsimp only at h3
  -- back to pairs
  have hψ : ∀ i : Fin 2, ∀ᵐ p ∂((ω.1.2.2 0).toMeasure.map (Prod.map id g)), IsLocallyRegular (famMet (p.2 i)) ∧ (famMet (p.2 i)).fam = psi (p.2 i) := by
    have h4 := local_a hd hξ hq S (t := ![t, s]) (fun i => by fin_cases i <;> [exact ht; exact hs]) h2
    exact fun i => h4.mono fun p hp => ⟨(hp i).2.1, S10Loc.famMet_fam (hp i).2.1 (hp i).2.2⟩
  have hF1 : ∀ i : Fin 2, AEMeasurable (fun p : Noise d × (Fin 2 → FamLSC d) => famMet (p.2 i)) ((ω.1.2.2 0).toMeasure.map (Prod.map id g)) := fun i =>
    aemeasurable_famMet ((measurable_pi_apply i).comp measurable_snd) (hψ i)
  have hF2 : AEMeasurable (fun p : Noise d × (Fin 2 → FamLSC d) => (p.1, fun i => famMet (p.2 i))) ((ω.1.2.2 0).toMeasure.map (Prod.map id g)) :=
    measurable_fst.aemeasurable.prodMk (aemeasurable_pi_iff.2 hF1)
  let π : Noise d × (Fin 2 → ExtMetric (Space d)) → Triple d := fun p => (p.1, p.2 0, p.2 1)
  have hπ : Measurable π := measurable_fst.prodMk (((measurable_pi_apply 0).comp measurable_snd).prodMk ((measurable_pi_apply 1).comp measurable_snd))
  have hπD : Measurable fun p : Triple d => cmDensity v.toL2 p.1 := (measurable_cmDensity _).comp measurable_fst
  have e1 : (((ω.1.2.2 0).toMeasure.map (Prod.map id g)).map fun p => (p.1, fun i => famMet (p.2 i))).map π = (S.canon ξ).law ω := by
    rw [AEMeasurable.map_map_of_aemeasurable hπ.aemeasurable hF2, AEMeasurable.map_map_of_aemeasurable (hπ.comp_aemeasurable hF2) hG.aemeasurable]
    rfl
  have e2 := (congrArg (Measure.map π) h3).trans ((map_withDensity_ae (g := fun p : Triple d => cmDensity v.toL2 p.1) hπ.aemeasurable hπD).trans
    (congrArg (fun m : Measure (Triple d) => m.withDensity fun p => cmDensity v.toL2 p.1) e1))
  rw [← e2]
  -- measurability of the two maps
  have hL : AEMeasurable (fun p : Noise d × (Fin 2 → FamLSC d) => (shiftNoise v.toL2 p.1, fun i => weylMet (famMet (p.2 i)) fun x => Real.exp (ξ * v.T K x)))
      ((ω.1.2.2 0).toMeasure.map (Prod.map id g)) :=
    ((measurable_shiftNoise _).comp measurable_fst).aemeasurable.prodMk (aemeasurable_pi_iff.2 fun i =>
      Win.aemeasurable_tilt hξ.le (g := fun _ => TC v K) aemeasurable_const (hF1 i) ((hψ i).mono fun p hp => hp.1))
  have hreg := canon_regular hd hξ hq S ω
  have hR : AEMeasurable (fun p : Triple d => ((shiftNoise v.toL2 p.1, weylMet p.2.1 fun x => Real.exp (ξ * v.T K x), weylMet p.2.2 fun x => Real.exp (ξ * v.T K x)) : Triple d))
      ((S.canon ξ).law ω) :=
    ((measurable_shiftNoise _).comp measurable_fst).aemeasurable.prodMk
      ((Win.aemeasurable_tilt hξ.le (g := fun _ => TC v K) aemeasurable_const (measurable_fst.comp measurable_snd).aemeasurable (hreg.mono fun p hp => hp.1)).prodMk
        (Win.aemeasurable_tilt hξ.le (g := fun _ => TC v K) aemeasurable_const (measurable_snd.comp measurable_snd).aemeasurable (hreg.mono fun p hp => hp.2)))
  rw [AEMeasurable.map_map_of_aemeasurable hπ.aemeasurable hL, AEMeasurable.map_map_of_aemeasurable (hπ.comp_aemeasurable hL) hG.aemeasurable]
  change ((ω.1.2.2 0).toMeasure.map _).map _ = _
  rw [AEMeasurable.map_map_of_aemeasurable hR hF]
  rfl

end NonposCharge.Proofs.S10Can
