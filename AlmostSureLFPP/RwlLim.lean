import AlmostSureLFPP.RwlFld
import AlmostSureLFPP.RwlEvt
import AlmostSureLFPP.RwlPkg

/-!
# Step C6, limits of one coordinate of the rows

`coord`: `W = wld S hd hS θ`, a sequence of cutoffs with the package at the depths `≤ s n → ∞`. If the laws of `(W, D̄, T̄_n)` tend to `ν`, then almost every point of `ν` has the properties in C6.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs NonposCharge.Proofs.S10Loc AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Rwl
variable {d : ℕ}

/-- the conclusion of C6 for a pair of families -/
def Concl (C : ℝ) (p : FamLSC d × FamLSC d) : Prop :=
  SupercriticalLQGUniqueness.IsExtMetric (famInf p.1) ∧ SupercriticalLQGUniqueness.IsExtMetric (famInf p.2) ∧ IsLocallyRegular (famMet p.1) ∧ IsLocallyRegular (famMet p.2) ∧
    IsOuterLimit (famMet p.1) p.1 ∧ IsOuterLimit (famMet p.2) p.2 ∧ ∀ x, famMet p.2 x ≤ ENNReal.ofReal C * famMet p.1 x ∧ famMet p.1 x ≤ ENNReal.ofReal C * famMet p.2 x

theorem Concl.mono {C C' : ℝ} (h : C ≤ C') {p : FamLSC d × FamLSC d} (hp : Concl C p) : Concl C' p := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hp
  exact ⟨h1, h2, h3, h4, h5, h6, fun x => ⟨(h7 x).1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal h) le_rfl), (h7 x).2.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal h) le_rfl)⟩⟩

variable [NeZero d] {K : NoiseKernel d}

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- the metric of the row -/
def Tb (S : Setup K P) (θ : Bool) (ψ : ℝ) (o : Option (Mollifier d)) (a : Scale → ℝ) (t : ℝ≥0) (ω : Ω) : ExtMetric (Space d) := pathMet ψ (nfld ψ (a (dep t)) (finF S θ o t ω))

/-- the radius of the mollifier times the cutoff tends to `0` -/
theorem tendsto_radius {W : World (d := d) P} {o : ℕ → Option (Mollifier d)} {ψ : ℝ} {a : ℕ → Scale → ℝ} {D : Distribution d → LSCMetric (Space d)} {Λ p : ℝ} {ρ v : ℕ → ℝ} (h : W.Seq o ψ a D Λ p ρ v) :
    Tendsto (fun n => max (ρ n) 0 * (dep (v n)).1) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => (2 : ℝ) ^ (-(v n / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp (tendsto_neg_atTop_atBot.comp (h.top.atTop_div_const (by norm_num)))
  refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (le_max_right _ _) (dep (v n)).2.le) ?_ h1
  filter_upwards [seq_large h (zero_lt_two' ℝ) 0] with n hn
  have h2 : max (ρ n) 0 ≤ (2 : ℝ) ^ vk (ρ n) := by
    rw [vk, Real.rpow_logb two_pos (by norm_num) (by positivity)]; linarith [le_max_right (ρ n) 0]
  calc max (ρ n) 0 * (2 : ℝ) ^ (-v n) ≤ (2 : ℝ) ^ vk (ρ n) * (2 : ℝ) ^ (-v n) := by gcongr
    _ = (2 : ℝ) ^ (vk (ρ n) - v n) := by rw [← Real.rpow_add two_pos]; congr 1
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

variable [IsProbabilityMeasure P]

theorem adm_some {S : Setup K P} {hd : 3 ≤ d} {hS : HasJointSharpField S} {θ : Bool} {o : Option (Mollifier d)} {ρ₀ : ℝ} (h : (wld S hd hS θ).Adm o ρ₀) (κ : Mollifier d) (hκ : o = some κ) :
    tsupport κ.1 ⊆ Metric.closedBall 0 (max ρ₀ 0) := by
  subst hκ
  have h1 : tsupport κ.1 ⊆ Metric.closedBall 0 ρ₀ := by cases θ <;> exact h
  exact h1.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
end

/-- the theorem for the kernel `k` of the world -/
theorem coord_aux (hd : 3 ≤ d) (hM : StMANY d) (hB : StB6b d) (k : Option (NoiseKernel d)) : ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)) (Λ : ℝ), 0 < ψ → IsLQGMetric ψ q D → 1 ≤ Λ → ∃ C : ℝ, 1 ≤ C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (S : Setup K P) (hS : HasJointSharpField S) (θ : Bool), (wld S hd hS θ).ker = k → ∀ (o : ℕ → Option (Mollifier d)) (a : ℕ → Scale → ℝ) (ρ : ℕ → ℝ) (s : ℕ → ℝ≥0),
      (wld S hd hS θ).Seq o ψ a D Λ p₀ ρ (fun n => (s n : ℝ)) → ∀ ν : NoiseLaw d (FamLSC d × FamLSC d), Tendsto (fun n => S.lawWith fun ω => ((S.barMet D ω).fam, (Tb S θ ψ (o n) (a n) (s n) ω).fam)) atTop (𝓝 ν) →
        ∀ᵐ p ∂ν.toMeasure, Concl C p.2 := by
  obtain ⟨p₁, hp₁, H1⟩ := contacts hd hM k
  obtain ⟨p₂, hp₂, H2⟩ := parts hd hB k
  refine ⟨min p₁ p₂, lt_min hp₁ hp₂, fun ψ q D Λ hψ hD hΛ => ?_⟩
  obtain ⟨Cc, hCc, H1⟩ := H1 ψ q D Λ hψ hD hΛ
  obtain ⟨C₀, hC₀, H2⟩ := H2 ψ q D Λ hD hΛ
  refine ⟨C₀, hC₀, ?_⟩
  intro Ω _ P _ S hS θ hW o a ρ s hSeq ν hν
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  have := S10Lim.secondCountable_of_compact (FamLSC d)
  set W := wld S hd hS θ
  have hΛ0 : 0 < Λ := by linarith
  have H1 := H1 P W hW o a ρ _ (hSeq.mono hΛ0 (min_le_left _ _))
  have H2 := H2 P W hW o a ρ _ (hSeq.mono hΛ0 (min_le_right _ _))
  let good : Set Ω := {ω | IsLocallyRegular (S.barMet D ω) ∧ W.M D ω = weylMet (S.barMet D ω) (ew (ψ • S.G ω))}
  have hgood : P goodᶜ = 0 := ae_iff.1 ((ae_isLocallyRegular_barMet hd hψ (strong_of hd hD) S).and (ae_M_eq S hd hS hψ hD θ))
  let ℋ₀ : Unit → Set (ℕ → Set Ω) := fun _ => {H | ∃ A : Set C(Space d, ℝ), IsCompact A ∧ H = fun _ => good ∩ {ω | S.G ω ∈ A}}
  let ℋ₁ : ℕ × ℕ → Set (ℕ → Set Ω) := fun i => {H | ∃ k : ℕ, H = fun _ => {ω | (S.barMet D ω).fam ∈ escSet i.1 i.2 k}}
  let ℋ₂ : ℕ × ℕ → Set (ℕ → Set Ω) := fun i => {H | ∃ m : ℕ, i.2 ≤ m ∧ H = fun n => {ω | ConEv Cc i.1 m (W.M D ω) (W.T (o n) ψ (a n) (s n) ω)}}
  let ℋ₃ : ℕ × ℕ → Set (ℕ → Set Ω) := fun i => {H | H = fun n => {ω | AllPart (W.M D ω) (W.T (o n) ψ (a n) (s n) ω) i.1 i.2 C₀ (err (s n)) ∧ AllPart (W.T (o n) ψ (a n) (s n) ω) (W.M D ω) i.1 i.2 C₀ (err (s n))}}
  let ℋ := Sum.elim ℋ₀ (Sum.elim ℋ₁ (Sum.elim ℋ₂ ℋ₃))
  have hℋ : ∀ i, ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ H ∈ ℋ i, ∀ᶠ n in atTop, P (H n)ᶜ ≤ ε := by
    rintro (i | i | i | i) ε hε
    · obtain ⟨A, hA, h⟩ := tight (P := P) (Glo12.measurable_G S) hε
      refine ⟨_, ⟨A, hA, rfl⟩, Eventually.of_forall fun n => ?_⟩
      rw [compl_inter]
      exact (measure_union_le _ _).trans (by rw [hgood, zero_add]; exact h)
    · obtain ⟨k, h⟩ := esc_prob (measurable_bar S hd hD) (ae_isLocallyRegular_barMet hd hψ (strong_of hd hD) S) i.1 i.2 hε
      exact ⟨_, ⟨k, rfl⟩, Eventually.of_forall fun n => h⟩
    · obtain ⟨m, hm, h⟩ := H1 i.1 i.2 ε hε
      exact ⟨_, ⟨m, hm, rfl⟩, h⟩
    · exact ⟨_, rfl, H2 i.1 i.2 ε hε⟩
  have hmeas : ∀ n, Measurable fun ω => ((S.barMet D ω).fam, (Tb S θ ψ (o n) (a n) (s n) ω).fam) := fun n => (measurable_bar S hd hD).prodMk (measurable_finFam S hψ θ (o n) _ _)
  have key := ae_limit S hmeas hν (g := id) continuous_id measurable_id (𝒢 := evs ℋ) fun ε hε => events ℋ hℋ hε
  filter_upwards [key] with p hp
  obtain ⟨G, hG, n, ω, hkn, hωG, hlim⟩ := hp
  have hn : Tendsto n atTop atTop := tendsto_atTop_mono hkn tendsto_id
  -- one index after which the outcomes are regular and `G` is in a compact set
  obtain ⟨_, ⟨A, hA, rfl⟩, hev⟩ := hG (Sum.inl ())
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hn.eventually hev)
  have hbase : ∀ j, ω (j + k₀) ∈ good ∩ {ω | S.G ω ∈ A} := fun j => hk₀ _ (Nat.le_add_left _ _) (hωG _)
  obtain ⟨g₀, -, φ, hφ, hg₀⟩ := hA.tendsto_subseq fun j => (hbase j).2
  let κ : ℕ → ℕ := fun j => φ j + k₀
  have hκ : Tendsto κ atTop atTop := tendsto_atTop_mono (fun j => Nat.le_add_right _ _) hφ.tendsto_atTop
  have hN : Tendsto (fun j => n (κ j)) atTop atTop := hn.comp hκ
  -- transport of the events
  have tr : ∀ i, ∃ H ∈ ℋ i, ∀ᶠ j in atTop, ω (κ j) ∈ H (n (κ j)) := fun i => by
    obtain ⟨H, hH, h⟩ := hG i
    exact ⟨H, hH, (hN.eventually h).mono fun j hj => hj (hωG _)⟩
  set Db : ℕ → ExtMetric (Space d) := fun j => S.barMet D (ω (κ j)) with hDb
  set Tn : ℕ → ExtMetric (Space d) := fun j => Tb S θ ψ (o (n (κ j))) (a (n (κ j))) (s (n (κ j))) (ω (κ j)) with hTn
  set g : ℕ → C(Space d, ℝ) := fun j => ψ • S.G (ω (κ j)) with hgdef
  set g' : ℕ → C(Space d, ℝ) := fun j => ψ • cutF (o (n (κ j))) (dep (s (n (κ j)))) (S.G (ω (κ j))) with hgdef'
  have hreg : ∀ j, IsLocallyRegular (Db j) := fun j => (hbase _).1.1
  have hregT : ∀ j, IsLocallyRegular (Tn j) := fun j => pathMet_isLocallyRegular _ _
  have eM : ∀ j, W.M D (ω (κ j)) = weylMet (Db j) (ew (g j)) := fun j => (hbase _).1.2
  have eT : ∀ j, W.T (o (n (κ j))) ψ (a (n (κ j))) (s (n (κ j))) (ω (κ j)) = weylMet (Tn j) (ew (g' j)) := fun j => T_eq S hd hS (hSeq.fam _).adm ψ _ _ _
  have hg : Tendsto g atTop (𝓝 (ψ • g₀)) := hg₀.const_smul ψ
  have hg' : Tendsto g' atTop (𝓝 (ψ • g₀)) := (cutF_tendsto (r := fun j => max (ρ (n (κ j))) 0) (fun j κ' h => adm_some (hSeq.fam _).adm κ' h) ((tendsto_radius hSeq).comp hN) hg₀).const_smul ψ
  have hesc : Esc Db := esc_of_sets hreg fun N i => by
    obtain ⟨_, ⟨k, rfl⟩, h⟩ := tr (Sum.inr (Sum.inl (N, i)))
    exact ⟨k, h⟩
  have hcon : ∀ R N : ℕ, ∃ m, N ≤ m ∧ ∀ᶠ j in atTop, ConEv Cc R m (weylMet (Db j) (ew (g j))) (weylMet (Tn j) (ew (g' j))) := fun R N => by
    obtain ⟨_, ⟨m, hm, rfl⟩, h⟩ := tr (Sum.inr (Sum.inr (Sum.inl (R, N))))
    refine ⟨m, hm, h.mono fun j hj => ?_⟩
    rw [← eM, ← eT]; exact hj
  have hpart : ∀ R M : ℕ, ∀ᶠ j in atTop, AllPart (weylMet (Db j) (ew (g j))) (weylMet (Tn j) (ew (g' j))) R M C₀ (err (s (n (κ j)))) ∧ AllPart (weylMet (Tn j) (ew (g' j))) (weylMet (Db j) (ew (g j))) R M C₀ (err (s (n (κ j)))) := fun R M => by
    obtain ⟨_, rfl, h⟩ := tr (Sum.inr (Sum.inr (Sum.inr (R, M))))
    refine h.mono fun j hj => ?_
    rw [← eM, ← eT]; exact hj
  obtain ⟨gD, gT, hcmp⟩ := det hreg hregT hesc hg hg' (fun R => ⟨Cc, hCc, fun N => by obtain ⟨m, hm, h⟩ := hcon R N; exact ⟨m, hm, h.mono fun j hj z hz => (hj z hz).1⟩⟩)
    (fun R => ⟨Cc, hCc, fun N => by obtain ⟨m, hm, h⟩ := hcon R N; exact ⟨m, hm, h.mono fun j hj z hz => (hj z hz).2⟩⟩) (by linarith) ((tendsto_err hSeq.top).comp hN)
    (fun R M => (hpart R M).mono fun j h => h.1) fun R M => (hpart R M).mono fun j h => h.2
  have hlim' := hlim.comp hκ
  have lA : ∀ F, Tendsto (fun j => (Db j).fam F) atTop (𝓝 (p.2.1 F)) := tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp hlim')
  have lB : ∀ F, Tendsto (fun j => (Tn j).fam F) atTop (𝓝 (p.2.2 F)) := tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp hlim')
  exact ⟨gD.isExt lA, gT.isExt lB, gD.isLocallyRegular lA, gT.isLocallyRegular lB, gD.isOuterLimit lA, gT.isOuterLimit lB, fun ⟨x, y⟩ => hcmp _ _ lA lB x y⟩

theorem ker_wld {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (S : Setup K P) (hd : 3 ≤ d) (hS : HasJointSharpField S) (θ : Bool) : (wld S hd hS θ).ker = if θ then none else some K := by
  cases θ <;> rfl

/-- **One coordinate of the rows.** -/
theorem coord (hd : 3 ≤ d) (hM : StMANY d) (hB : StB6b d) (K : NoiseKernel d) : ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)) (Λ : ℝ), 0 < ψ → IsLQGMetric ψ q D → 1 ≤ Λ → ∃ C : ℝ, 1 ≤ C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (S : Setup K P) (hS : HasJointSharpField S) (θ : Bool) (o : ℕ → Option (Mollifier d)) (a : ℕ → Scale → ℝ) (ρ : ℕ → ℝ) (s : ℕ → ℝ≥0),
      (wld S hd hS θ).Seq o ψ a D Λ p₀ ρ (fun n => (s n : ℝ)) → ∀ ν : NoiseLaw d (FamLSC d × FamLSC d), Tendsto (fun n => S.lawWith fun ω => ((S.barMet D ω).fam, (Tb S θ ψ (o n) (a n) (s n) ω).fam)) atTop (𝓝 ν) →
        ∀ᵐ p ∂ν.toMeasure, Concl C p.2 := by
  obtain ⟨p₁, hp₁, H1⟩ := coord_aux (K := K) hd hM hB none
  obtain ⟨p₂, hp₂, H2⟩ := coord_aux (K := K) hd hM hB (some K)
  refine ⟨min p₁ p₂, lt_min hp₁ hp₂, fun ψ q D Λ hψ hD hΛ => ?_⟩
  obtain ⟨C₁, hC₁, H1⟩ := H1 ψ q D Λ hψ hD hΛ
  obtain ⟨C₂, hC₂, H2⟩ := H2 ψ q D Λ hψ hD hΛ
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), ?_⟩
  intro Ω _ P _ S hS θ o a ρ s hSeq ν hν
  have hΛ0 : 0 < Λ := by linarith
  cases θ with
  | true => exact (H1 P S hS true rfl o a ρ s (hSeq.mono hΛ0 (min_le_left _ _)) ν hν).mono fun p hp => hp.mono (le_max_left _ _)
  | false => exact (H2 P S hS false rfl o a ρ s (hSeq.mono hΛ0 (min_le_right _ _)) ν hν).mono fun p hp => hp.mono (le_max_right _ _)

end AlmostSureLFPP.Rwl
