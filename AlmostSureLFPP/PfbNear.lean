import AlmostSureLFPP.DirHeat
import AlmostSureLFPP.SlfMain
import AlmostSureLFPP.NerNear
import AlmostSureLFPP.ExqGauss
import AlmostSureLFPP.SkelD4
import AlmostSureLFPP.SkelC7

/-!
# C3 (`d = 2`), part 3: `Near` for the heat kernel and for sequences of kernels

`heat_near`: in a suitable unit `b` the heat fields satisfy `Near` with `C = 1` along every sequence of depths (planar theorem, uniqueness, J20h, NEAR).
`near_seq`: if the metrics of `κ_n` at the depths `v_n` converge in probability for EVERY field world, they satisfy `Near` with `C = 1`: J20g gives the weights `e^{ψ f_i}` as changes of measure, and a diagonal sequence serves all `i`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLQGMetric (IsNormalizedLGF normLGFLaw addFun ofCont)
open AlmostSureLFPP.Skel
open scoped ENNReal

namespace AlmostSureLFPP.Pfb

variable {d : ℕ}

theorem epi_comp {ψ : ℝ} {φ : ℕ → C(Space d, ℝ)} {E : Space d × Space d → ℝ≥0∞} (h : Assembly.EpiConverges (fun n p => lfppDist ψ (φ n) p) E) {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) :
    Assembly.EpiConverges (fun n p => lfppDist ψ (φ (u n)) p) E := by
  have hl := lsc_of_epi h
  have h1 : Tendsto (fun n => pLSC ψ (φ n)) atTop (𝓝 (⟨E, hl⟩ : LSC d)) := by
    refine (lsc_tendsto_iff _ _).2 ?_
    simp only [pLSC_apply]; exact h
  have h2 := (lsc_tendsto_iff _ _).1 (h1.comp hu)
  simp only [Function.comp_apply, pLSC_apply] at h2
  exact h2

theorem epi_congr {ψ : ℝ} {φ φ' : ℕ → C(Space d, ℝ)} {E : Space d × Space d → ℝ≥0∞} (h : Assembly.EpiConverges (fun n p => lfppDist ψ (φ n) p) E) {N : ℕ} (hN : ∀ n, N ≤ n → φ' n = φ n) :
    Assembly.EpiConverges (fun n p => lfppDist ψ (φ' n) p) E := by
  have hl := lsc_of_epi h
  have h1 : Tendsto (fun n => pLSC ψ (φ n)) atTop (𝓝 (⟨E, hl⟩ : LSC d)) := by
    refine (lsc_tendsto_iff _ _).2 ?_
    simp only [pLSC_apply]; exact h
  have h2 := (lsc_tendsto_iff _ _).1 (h1.congr' (f₂ := fun n => pLSC ψ (φ' n)) ((eventually_ge_atTop N).mono fun n hn => by simp only [hN n hn]))
  simp only [pLSC_apply] at h2
  exact h2

/-- **diagonal sequence** for properties of sequences which pass to sequences of indices `→ ∞` -/
theorem diag {q : ℕ → (ℕ → ℕ) → Prop} (hq : ∀ i t, q i t → ∀ u : ℕ → ℕ, Tendsto u atTop atTop → q i fun n => t (u n)) (hc : ∀ i t t' N, q i t → (∀ n, N ≤ n → t' n = t n) → q i t')
    (h : ∀ i, ∀ t : ℕ → ℕ, StrictMono t → ∃ t' : ℕ → ℕ, StrictMono t' ∧ q i fun n => t (t' n)) : ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ i, q i t := by
  choose g hg hgq using fun (i : ℕ) (t : {t : ℕ → ℕ // StrictMono t}) => h i t.1 t.2
  let T : ℕ → {t : ℕ → ℕ // StrictMono t} := fun i => Nat.rec ⟨fun n => g 0 ⟨id, strictMono_id⟩ n, hg _ _⟩ (fun i t => ⟨fun n => t.1 (g (i + 1) t n), t.2.comp (hg _ _)⟩) i
  have hT : ∀ i, T (i + 1) = ⟨fun n => (T i).1 (g (i + 1) (T i) n), (T i).2.comp (hg _ _)⟩ := fun i => rfl
  have hTq : ∀ i, q i (T i).1 := fun i => by
    cases i with
    | zero => exact hgq 0 ⟨id, strictMono_id⟩
    | succ i => rw [hT]; exact hgq (i + 1) (T i)
  -- later sequences are subsequences of earlier ones
  have hsub : ∀ i m, ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ n, (T (i + m)).1 n = (T i).1 (u n) := fun i m => by
    induction m with
    | zero => exact ⟨id, strictMono_id, fun _ => rfl⟩
    | succ m ih =>
      obtain ⟨u, hu, h1⟩ := ih
      refine ⟨fun n => u (g (i + m + 1) (T (i + m)) n), hu.comp (hg _ _), fun n => ?_⟩
      rw [← add_assoc, hT]; exact h1 _
  refine ⟨fun n => (T n).1 n, strictMono_nat_of_lt_succ fun n => ?_, fun i => ?_⟩
  · rw [hT]; exact (T n).2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (hg _ _).le_apply)
  · choose u hu hu' using hsub i
    have h1 := hq i _ (hTq i) (fun n => u (n - i) n) (tendsto_atTop_mono (fun n => (hu (n - i)).le_apply) tendsto_id)
    refine hc i _ _ i h1 fun n hn => ?_
    rw [← hu' (n - i) n, Nat.add_sub_cancel' hn]

/-- **`Near` for the heat kernel**, in a suitable unit -/
theorem heat_near {ψ q : ℝ} {D : Distribution 2 → LSCMetric (Space 2)} (hq : IsCh 2 ψ q) (hD : IsLQGMetric ψ q D) : ∃ (b : Scale → ℝ) (f : ℕ → C(Space 2, ℝ)), (∀ ε, 0 < b ε) ∧ IsDir f ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution 2), IsNormalizedLGF h P → ∀ X : Scale → Ω → C(Space 2, ℝ), IsHeatConvolution P h X →
      ∀ v : ℕ → ℝ, Tendsto v atTop atTop → Near P ψ 1 f (fun ω => D (h ω)) fun n ω => nfld ψ (b (dep (v n))) (X (dep (v n)) ω) := by
  have hq' : ∃ hψ' : ψ ∈ Ioi (0 : ℝ), SupercriticalLQGUniqueness.IsLFPPExponent ⟨ψ, hψ'⟩ q := by
    rcases hq with ⟨h, -⟩ | ⟨-, h⟩
    · omega
    · exact h
  obtain ⟨hψ', hq'⟩ := hq'
  have hψ : 0 < ψ := hψ'
  obtain ⟨m, hm, D₀, hD₀, H⟩ := heat_start hψ' hq'
  obtain ⟨c, hc, hu⟩ := ST.isLQGMetric_unique_two hψ' hq' hD₀ hD
  obtain ⟨f, hf, Hf⟩ := Dir.main_h
  have hb : ∀ ε, 0 < m ε / c := fun ε => div_pos (hm ε) hc
  refine ⟨fun ε => m ε / c, f, hb, hf, fun P _ h hh X hX v hv => Ner.main_a 2 ψ f hψ P _ _ (Eventually.of_forall fun n => (Nzr.heat_aemeasurable hh hX _).sub_const _) fun s hs => ⟨id, strictMono_id, ?_⟩⟩
  have h1 : ConvAS P ψ (fun ε ω => nfld ψ (m ε / c) (X ε ω)) fun ω => D (h ω) := by
    filter_upwards [(H P h hh X hX).2, hu P h hh] with ω h1 h2
    refine lscConverges_of_epi fun ε hε => ?_
    have h3 := epi_const_mul (epi_of_lscConverges h1 hε) (k := ENNReal.ofReal c) ENNReal.ofReal_ne_top
    have e1 : (fun p => ENNReal.ofReal c * D₀ (h ω) p) = D (h ω) := funext fun p => (h2 p.1 p.2).symm
    rw [e1] at h3
    simp only [Skel.lfppDist_nfld hψ (hb _)]
    convert h3 using 3 with n p
    rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le]
    congr 2; rw [inv_div]; rfl
  filter_upwards [Hf ψ q D hD P h hh X hX _ hb h1] with ω h2 i
  exact epi_of_lscConverges (h2 i) ((tendsto_dep hv).comp hs.tendsto_atTop)

/-- **`Near` for sequences of kernels** -/
theorem near_seq {ψ q : ℝ} {D : Distribution 2 → LSCMetric (Space 2)} {f : ℕ → C(Space 2, ℝ)} (hf : GirsDir 2 none f) (hD : IsLQGMetric ψ q D) {κ : ℕ → Mollifier 2} {ρ v a : ℕ → ℝ} (hv : Tendsto v atTop atTop)
    (hρ0 : ∀ n, 0 ≤ ρ n) (hρ : ∀ n, tsupport (κ n).1 ⊆ Metric.closedBall 0 (ρ n)) (hρv : Tendsto (fun n => (dep (v n)).1 * (1 + ρ n)) atTop (𝓝 0))
    (H : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := 2) P), W.ker = none → ConvSeq P ψ (fun n ω => nfld ψ (a n) (W.cut (some (κ n)) (dep (v n)) ω)) fun ω => D (W.h ω))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := 2) P) (hW : W.ker = none) :
    Near P ψ 1 f (fun ω => D (W.h ω)) fun n ω => nfld ψ (a n) (W.cut (some (κ n)) (dep (v n)) ω) := by
  have hψ := Dir.pos_of_isLQGMetric hD
  have hadm : ∀ n, W.Adm (some (κ n)) (ρ n) := fun n => by cases W <;> exact hρ n
  refine Ner.main_a 2 ψ f hψ P _ _ (Eventually.of_forall fun n => (measurable_snd.comp_aemeasurable (Slf.main_law 2 le_rfl P P W W rfl _ (ρ n) (hadm n) (dep (v n)) (.inl hW)).1).sub_const _) fun s hs => ?_
  have h1 : ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ i, ∀ᵐ ω ∂P, Assembly.EpiConverges (fun n p => lfppDist ψ (nfld ψ (a (s (t n))) (W.cut (some (κ (s (t n)))) (dep (v (s (t n)))) ω) + f i) p) (expWeight ψ (f i) (D (W.h ω))) := by
    refine diag (q := fun i t => ∀ᵐ ω ∂P, Assembly.EpiConverges (fun n p => lfppDist ψ (nfld ψ (a (s (t n))) (W.cut (some (κ (s (t n)))) (dep (v (s (t n)))) ω) + f i) p) (expWeight ψ (f i) (D (W.h ω))))
      (fun i t ht u hu => ht.mono fun ω h => epi_comp (φ := fun n => nfld ψ (a (s (t n))) (W.cut (some (κ (s (t n)))) (dep (v (s (t n)))) ω) + f i) h hu) (fun i t t' N ht he => ht.mono fun ω h => ?_) fun i t ht => ?_
    · exact epi_congr (φ := fun n => nfld ψ (a (s (t n))) (W.cut (some (κ (s (t n)))) (dep (v (s (t n)))) ω) + f i) h fun n hn => by rw [he n hn]
    · obtain ⟨c, fc, hr, hw⟩ := hf.girs i
      obtain ⟨P', hP', W', -, h2, h3, h4⟩ := hw P W hW
      obtain ⟨t', ht', h5⟩ := H P' W' h3 _ (hs.comp ht)
      refine ⟨t', ht', ?_⟩
      have hS : Tendsto (fun n => s (t (t' n))) atTop atTop := ((hs.comp ht).comp ht').tendsto_atTop
      filter_upwards [h4, Dir.ae_weyl hD W.isNormalizedLGF, h2.ae_le h5] with ω h6 h7 h8
      have hg : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ x, |fc (some (κ (s (t (t' n))))) (dep (v (s (t (t' n))))) x - f i x| ≤ η := fun η hη => by
        obtain ⟨δ, hδ, h⟩ := hr η hη
        filter_upwards [hS.eventually (hρv.eventually (ge_mem_nhds hδ))] with n hn
        exact h _ _ (hρ0 _) (fun κ' h => by obtain rfl : κ _ = κ' := Option.some.inj h; exact hρ _) _ hn
      have h9 := Dir.near_shift (c := c) hψ (fun n => nfld ψ (a (s (t (t' n)))) (W.cut (some (κ (s (t (t' n))))) (dep (v (s (t (t' n))))) ω)) (f i) _ hg
      have e : (fun p => ENNReal.ofReal (Real.exp (ψ * c)) * D (W'.h ω) p) = expWeight ψ (f i) (D (W.h ω)) := funext fun p => by rw [h6.1, h7, ← Dir.expWeight_shift]
      rw [← e]
      refine Dir.epi_perturb ENNReal.ofReal_ne_top (fun η hη => ?_) h8
      filter_upwards [h9 η hη, hS.eventually (hv.eventually_ge_atTop 0)] with n h10 h11 p
      have e2 : nfld ψ (a (s (t (t' n)))) (W'.cut (some (κ (s (t (t' n))))) (dep (v (s (t (t' n))))) ω) = nfld ψ (a (s (t (t' n)))) (W.cut (some (κ (s (t (t' n))))) (dep (v (s (t (t' n))))) ω) + (fc (some (κ (s (t (t' n))))) (dep (v (s (t (t' n))))) - ContinuousMap.const _ c) := by
        rw [h6.2 _ (ρ _) (hadm _) _ (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith))]; unfold nfld; abel
      have h12 := h10 p
      simp only [Function.comp_apply]
      rw [e2]; exact h12
  obtain ⟨t, ht, h1⟩ := h1
  exact ⟨t, ht, ae_all_iff.2 h1⟩

end AlmostSureLFPP.Pfb
