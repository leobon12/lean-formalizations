import AlmostSureLFPP.PfaLoc
import AlmostSureLFPP.PfaUnit
import AlmostSureLFPP.PfaUniv
import AlmostSureLFPP.NeaMain
import AlmostSureLFPP.SkelC3

/-!
# C3 (`d ≥ 3`), part 5: close cutoffs on `Q_3`

* `cell`: for `v ∈ [0,V]` and `k ≥ k₀(V,η)` the field `h_v ∗ ϱ_{2^{-v-k}}` is `η`-close to `h_v` on `Q_3` off probability `η` (J12(a) on `≤ C 2^{Vd}` cells).
* `Near1`: the event that `ψ` times the two fields differ by `≤ 1` on `Q_3`. `med_near`, `phi_near`: then the units are within `e(1+log L)` and the normalized fields within `2 + log L`.
* `pick`: for ONE cutoff, if a property holds at all depths `≤ T` and fails somewhere, there are depths `w < u` as close as one likes with: the property fails at `u`, holds at all depths `≤ w` and at `u-1,…,u-J`. (Continuity of the cutoffs in the depth.)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF ofCont addFun)
open scoped ENNReal

namespace AlmostSureLFPP.Pfa
open AlmostSureLFPP.Skel
variable {d : ℕ}

theorem support_resc (ϱ : Mollifier d) {ρ₀ : ℝ} (h : tsupport ϱ.1 ⊆ Metric.closedBall 0 ρ₀) (k : ℕ) : tsupport (resc k ϱ).1 ⊆ Metric.closedBall 0 ρ₀ := by
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  have h1 : ϱ.1 ((dep k).1⁻¹ • (0 - x)) ≠ 0 := fun e => hx (by
    change mollifierTest ϱ (dep k) 0 x = 0
    rw [mollifierTest_apply, e, mul_zero])
  have h2 := h (subset_tsupport _ h1)
  rw [mem_closedBall_zero_iff, zero_sub, smul_neg, norm_neg, norm_smul, norm_inv, Real.norm_of_nonneg (dep k).2.le] at h2
  rw [mem_closedBall_zero_iff]
  have h3 : 1 ≤ (dep k).1⁻¹ := (one_le_inv₀ (dep k).2).2 (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith [k.cast_nonneg (α := ℝ)]))
  exact (le_mul_of_one_le_left (norm_nonneg x) h3).trans h2

/-- `Q_3` is covered by boundedly many cubes of size `2^{-V}` -/
theorem cover (V : ℝ) : ∃ F : Finset (Space d), F.Nonempty ∧ ∀ v ≤ V, ∀ x ∈ cbox (0 : Space d) 3, ∃ y ∈ F, x ∈ cbox y ((2 : ℝ) ^ (-v)) := by
  classical
  have h2 : (0 : ℝ) < 2 ^ V := Real.rpow_pos_of_pos two_pos _
  let c : (Fin d → ℤ) → Space d := fun k => WithLp.toLp 2 fun i => k i * (2 : ℝ) ^ (-V)
  refine ⟨(Fintype.piFinset fun _ : Fin d => Finset.Icc (-(⌈3 * (2 : ℝ) ^ V⌉ + 1)) (⌈3 * (2 : ℝ) ^ V⌉ + 1)).image c, ?_, fun v hv x hx => ?_⟩
  · have h3 : (0 : ℤ) ≤ ⌈3 * (2 : ℝ) ^ V⌉ := Int.ceil_nonneg (by positivity)
    exact ⟨_, Finset.mem_image_of_mem c (Fintype.mem_piFinset.2 fun _ => (Finset.mem_Icc.2 ⟨by omega, by omega⟩ : (0 : ℤ) ∈ _))⟩
  · have hx' : ∀ i, |x i| ≤ 3 := fun i => by simpa using hx i
    have h4 : ∀ i, |x i * 2 ^ V - round (x i * (2 : ℝ) ^ V)| ≤ 1 / 2 := fun i => abs_sub_round _
    have h5 : ∀ i, |x i * 2 ^ V| ≤ 3 * 2 ^ V := fun i => by rw [abs_mul, abs_of_pos h2]; exact mul_le_mul_of_nonneg_right (hx' i) h2.le
    refine ⟨_, Finset.mem_image_of_mem c (a := fun i => round (x i * (2 : ℝ) ^ V)) (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_), fun i => ?_⟩
    · have h6 := Int.le_ceil (3 * (2 : ℝ) ^ V)
      have h7 := abs_le.1 (h4 i); have h8 := abs_le.1 (h5 i)
      constructor
      · have : (-(⌈3 * (2 : ℝ) ^ V⌉ + 1) : ℝ) ≤ round (x i * (2 : ℝ) ^ V) := by linarith
        exact_mod_cast this
      · have : (round (x i * (2 : ℝ) ^ V) : ℝ) ≤ ⌈3 * (2 : ℝ) ^ V⌉ + 1 := by linarith
        exact_mod_cast this
    · change |x i - round (x i * (2 : ℝ) ^ V) * (2 : ℝ) ^ (-V)| ≤ _
      have e : x i - round (x i * (2 : ℝ) ^ V) * (2 : ℝ) ^ (-V) = (x i * 2 ^ V - round (x i * (2 : ℝ) ^ V)) * 2 ^ (-V) := by
        rw [sub_mul, mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      rw [e, abs_mul, abs_of_pos (Real.rpow_pos_of_pos two_pos _)]
      refine (mul_le_of_le_one_left (Real.rpow_nonneg two_pos.le _) ((h4 i).trans (by norm_num))).trans ?_
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

section
variable [NeZero d]

/-- **the convolved field is close to the sharp one on `Q_3`, for the depths `0 ≤ v ≤ V`** -/
theorem cell (K : NoiseKernel d) (ϱ : Mollifier d) (V : ℝ) {η : ℝ} (hη : 0 < η) : ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ v ∈ Icc (0 : ℝ) V, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : World (d := d) P), W.ker = some K →
    P {ω | ¬ ∀ x ∈ cbox (0 : Space d) 3, |W.cut (some (resc k ϱ)) (dep v) ω x - W.cut none (dep v) ω x| ≤ η} ≤ ENNReal.ofReal η := by
  obtain ⟨F, hF, hc⟩ := cover (d := d) V
  have hN : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  have hN1 : (1 : ℝ) ≤ F.card := by exact_mod_cast hF.card_pos
  obtain ⟨k₀, h⟩ := Nea.main_a d K ϱ (η / F.card) (by positivity)
  refine ⟨k₀, fun k hk v hv Ω _ P W hW => ?_⟩
  cases W with
  | field h hh => exact absurd hW (by simp [World.ker])
  | noise hd K' S hS =>
    obtain rfl : K' = K := Option.some.inj hW
    calc _ ≤ P (⋃ y ∈ F, {ω | ∃ x ∈ cbox y ((2 : ℝ) ^ (-v)), η / F.card < |mollify ϱ ⟨(2 : ℝ) ^ (-(v + k)), Real.rpow_pos_of_pos two_pos _⟩ (ofCont (S.hcut .sphere ((2 : ℝ) ^ (-v)) ω)) x - S.hcut .sphere ((2 : ℝ) ^ (-v)) ω x|}) := by
          refine measure_mono fun ω hω => ?_
          simp only [mem_ofPred_eq, not_forall, not_le] at hω
          obtain ⟨x, hx, h1⟩ := hω
          obtain ⟨y, hy, hxy⟩ := hc v hv.2 x hx
          refine mem_iUnion₂.2 ⟨y, hy, x, hxy, (div_le_self hη.le hN1).trans_lt ?_⟩
          have e : (World.noise hd K' S hS).cut (some (resc k ϱ)) (dep v) ω = mollifiedField ϱ (dep (v + k)) (ofCont (S.hcut .sphere (dep v).1 ω)) := field_resc k v ϱ _
          rw [e] at h1; exact h1
      _ ≤ ∑ y ∈ F, ENNReal.ofReal (η / F.card) := (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun y _ => h k hk v hv.1 S y)
      _ = ENNReal.ofReal η := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_div_cancel₀ _ hN.ne']

/-! ### Close fields, units, normalized fields -/

/-- `ψ f` and `ψ g` differ by `≤ 1` on `Q_3` -/
def Near1 (ψ : ℝ) (f g : C(Space d, ℝ)) : Prop := ∀ x ∈ cbox (0 : Space d) 3, |ψ * f x - ψ * g x| ≤ 1

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **units of close cutoffs**; `W.cut o' (dep v')` is the new one, the cost at `(o,v)` is known -/
theorem med_near {W : World (d := d) P} {ψ s : ℝ} (hψ : 0 < ψ) (hs : 0 < s) (hs1 : s ≤ 1) {o o' : Option (Mollifier d)} {v v' L : ℝ} (hL : 1 ≤ L) (h0 : 0 < W.med o ψ s (dep v)) (h0' : 0 < W.med o' ψ s (dep v'))
    (h1 : P {ω | ¬ In L (cost ψ s (W.φ o ψ (W.med o ψ s) v ω))} ≤ 4⁻¹) (h2 : P {ω | ¬ Near1 ψ (W.cut o' (dep v') ω) (W.cut o (dep v) ω)} ≤ 8⁻¹) :
    |Real.log (W.med o' ψ s (dep v')) - Real.log (W.med o ψ s (dep v))| ≤ 1 + Real.log L := by
  simp only [World.φ, cost_nfld hψ h0] at h1
  obtain ⟨h3, h4⟩ := med_comp (X' := fun ω => cost ψ s (W.cut o' (dep v') ω)) h0 hL h1 (le_trans (measure_mono (t := {ω | ¬ Near1 ψ (W.cut o' (dep v') ω) (W.cut o (dep v) ω)}) fun ω hω h => hω (cost_close hs hs1 h)) h2)
  change _ ≤ Real.exp 1 * L * W.med o' ψ s (dep v') at h3
  change W.med o' ψ s (dep v') ≤ _ at h4
  have hL0 : 0 < L := by linarith
  have he : Real.log (Real.exp 1 * L) = 1 + Real.log L := by rw [Real.log_mul (Real.exp_pos _).ne' hL0.ne', Real.log_exp]
  have h5 := Real.log_le_log h0 h3
  have h6 := Real.log_le_log h0' h4
  rw [Real.log_mul (by positivity) h0'.ne', he] at h5
  rw [Real.log_mul (by positivity) h0.ne', he] at h6
  rw [abs_le]; constructor <;> linarith

omit [IsProbabilityMeasure P] in
/-- **normalized fields of close cutoffs** -/
theorem phi_near {W : World (d := d) P} {ψ s : ℝ} (hψ : 0 < ψ) {o o' : Option (Mollifier d)} {v v' L : ℝ} (h : |Real.log (W.med o' ψ s (dep v')) - Real.log (W.med o ψ s (dep v))| ≤ 1 + Real.log L) {ω : Ω}
    (h1 : Near1 ψ (W.cut o' (dep v') ω) (W.cut o (dep v) ω)) : ∀ x ∈ cbox (0 : Space d) 3, |ψ * W.φ o ψ (W.med o ψ s) v ω x - ψ * W.φ o' ψ (W.med o' ψ s) v' ω x| ≤ 2 + Real.log L := fun x hx => by
  have e : ∀ (a : ℝ) (φ : C(Space d, ℝ)), ψ * nfld ψ a φ x = ψ * φ x - Real.log a := fun a φ => by
    change ψ * (φ x - Real.log a / ψ) = _; field_simp
  rw [World.φ, World.φ, e, e]
  have h2 := abs_le.1 (h1 x hx); have h3 := abs_le.1 h
  rw [abs_le]; constructor <;> linarith

/-- **continuity in the depth** along sequences -/
theorem close_depths (hd : 2 ≤ d) (W : World (d := d) P) {o : Option (Mollifier d)} {ρ₀ : ℝ} (ho : W.Adm o ρ₀) (ψ : ℝ) (J : ℕ) {t : ℝ} {u w : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 t)) (hw : Tendsto w atTop (𝓝 t)) (hu0 : ∀ m, (J : ℝ) ≤ u m) (hw0 : ∀ m, (J : ℝ) ≤ w m) {θ : ℝ≥0∞} (hθ : 0 < θ) :
    ∃ m, P {ω | ¬ ∀ j ≤ J, Near1 ψ (W.cut o (dep (u m - j)) ω) (W.cut o (dep (w m - j)) ω)} ≤ θ := by
  have hC : IsClosed {p : C(Space d, ℝ) × C(Space d, ℝ) | Near1 ψ p.1 p.2} := by
    simp only [Near1, ofPred_forall]
    refine isClosed_biInter fun x _ => isClosed_le ?_ continuous_const
    fun_prop
  have h1 : Tendsto (fun m => P {ω | ¬ ∀ j ≤ J, Near1 ψ (W.cut o (dep (u m - j)) ω) (W.cut o (dep (w m - j)) ω)}) atTop (𝓝 0) := by
    refine Ner.tendsto_measure_zero (fun m => ?_) ?_
    · have e : {ω | ∀ j ≤ J, Near1 ψ (W.cut o (dep (u m - j)) ω) (W.cut o (dep (w m - j)) ω)} = ⋂ j : ℕ, ⋂ (_ : j ≤ J), (fun ω => (W.cut o (dep (u m - j)) ω, W.cut o (dep (w m - j)) ω)) ⁻¹' {p : C(Space d, ℝ) × C(Space d, ℝ) | Near1 ψ p.1 p.2} := by
        ext ω; simp
      refine NullMeasurableSet.compl (s := {ω | ∀ j ≤ J, Near1 ψ (W.cut o (dep (u m - j)) ω) (W.cut o (dep (w m - j)) ω)}) ?_
      rw [e]
      refine NullMeasurableSet.iInter fun j => NullMeasurableSet.iInter fun hj => ?_
      have hj' : (j : ℝ) ≤ J := by exact_mod_cast hj
      exact ((aemeas_cut hd W ho (by linarith [hu0 m])).prodMk (aemeas_cut hd W ho (by linarith [hw0 m]))).nullMeasurableSet_preimage hC.measurableSet
    · filter_upwards [Ner.ae_continuous_cut W o] with ω hω
      have h2 : ∀ j ∈ Finset.range (J + 1), ∀ᶠ m in atTop, Near1 ψ (W.cut o (dep (u m - j)) ω) (W.cut o (dep (w m - j)) ω) := fun j _ => by
        have hc : Continuous fun v : ℝ => W.cut o (dep (v - j)) ω := hω.comp (Ner.continuous_dep.comp (continuous_id.sub continuous_const))
        have hcp : IsCompact (cbox (0 : Space d) 3) := isCompact_cbox _ _
        obtain ⟨ε, hε, hε'⟩ : ∃ ε : ℝ, 0 < ε ∧ |ψ| * ε ≤ 1 / 2 := ⟨1 / (2 * (|ψ| + 1)), by positivity, by rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]; nlinarith [abs_nonneg ψ]⟩
        have h3 := fun (x : ℕ → ℝ) (hx : Tendsto x atTop (𝓝 t)) => (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 ((hc.tendsto t).comp hx)) _ hcp
        filter_upwards [Metric.tendstoUniformlyOn_iff.1 (h3 u hu) ε hε, Metric.tendstoUniformlyOn_iff.1 (h3 w hw) ε hε] with m h4 h5 x hx
        have h6 := h4 x hx; have h7 := h5 x hx
        rw [Real.dist_eq] at h6 h7
        simp only [Function.comp_apply] at h6 h7
        rw [← mul_sub, abs_mul]
        have h8 : |W.cut o (dep (u m - j)) ω x - W.cut o (dep (w m - j)) ω x| ≤ 2 * ε := by
          rw [abs_lt] at h6 h7; rw [abs_le]; constructor <;> linarith [h6.1, h6.2, h7.1, h7.2]
        nlinarith [abs_nonneg ψ]
      filter_upwards [(Finset.eventually_all _).2 h2] with m hm
      exact not_not.2 fun j hj => hm j (Finset.mem_range.2 (by omega))
  exact ((h1.eventually (gt_mem_nhds hθ)).exists).imp fun _ h => h.le

/-- **the first failing depth** of a property `G` -/
theorem pick (hd : 2 ≤ d) (W : World (d := d) P) {o : Option (Mollifier d)} {ρ₀ : ℝ} (ho : W.Adm o ρ₀) (ψ : ℝ) (J : ℕ) {θ : ℝ≥0∞} (hθ : 0 < θ) {G : ℝ → Prop} {T : ℝ} (hT : (J : ℝ) + 1 ≤ T) (hG : ∀ v ∈ Icc 0 T, G v) (hbad : ∃ v, 0 ≤ v ∧ ¬ G v) :
    ∃ u w : ℝ, T ≤ u ∧ T - 1 ≤ w ∧ ¬ G u ∧ (∀ v, 0 ≤ v → v ≤ w → G v) ∧ (∀ j : ℕ, 1 ≤ j → j ≤ J → G (u - j)) ∧
      P {ω | ¬ ∀ j ≤ J, Near1 ψ (W.cut o (dep (u - j)) ω) (W.cut o (dep (w - j)) ω)} ≤ θ := by
  have hJ : (0 : ℝ) ≤ J := J.cast_nonneg
  let F : Set ℝ := {v | 0 ≤ v ∧ ¬ G v}
  have hFT : ∀ v ∈ F, T < v := fun v hv => by by_contra h; exact hv.2 (hG v ⟨hv.1, not_lt.1 h⟩)
  have hb : BddBelow F := ⟨T, fun v hv => (hFT v hv).le⟩
  have hne : F.Nonempty := hbad
  have ht : T ≤ sInf F := le_csInf hne fun v hv => (hFT v hv).le
  have hlt : ∀ v, 0 ≤ v → v < sInf F → G v := fun v h0 h => by_contra fun h' => not_le.2 h (csInf_le hb ⟨h0, h'⟩)
  have h1 : ∀ m : ℕ, ∃ u ∈ F, u < sInf F + 1 / ((m : ℝ) + 1) := fun m => exists_lt_of_csInf_lt hne (by linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := m)])
  choose u hu hu' using h1
  have ha : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hle : ∀ m : ℕ, 1 / ((m : ℝ) + 1) ≤ 1 := fun m => by rw [div_le_one (by positivity)]; linarith [m.cast_nonneg (α := ℝ)]
  have h2 : Tendsto u atTop (𝓝 (sInf F)) := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using ha.const_add (sInf F)) (fun m => csInf_le hb (hu m)) fun m => (hu' m).le
  have h3 : Tendsto (fun m : ℕ => sInf F - 1 / ((m : ℝ) + 1)) atTop (𝓝 (sInf F)) := by simpa using ha.const_sub (sInf F)
  obtain ⟨m, hm⟩ := close_depths hd W ho ψ J h2 h3 (fun m => by linarith [hFT _ (hu m)]) (fun m => by linarith [hle m]) hθ
  refine ⟨u m, sInf F - 1 / ((m : ℝ) + 1), (hFT _ (hu m)).le, by linarith [hle m], (hu m).2, fun v h0 hv => hlt v h0 (hv.trans_lt (by linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := m)])), fun j h1 hj => ?_, hm⟩
  have hj' : (j : ℝ) ≤ J := by exact_mod_cast hj
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast h1
  exact hlt _ (by linarith [hFT _ (hu m)]) (by linarith [hu' m, hle m])

end

end AlmostSureLFPP.Pfa
