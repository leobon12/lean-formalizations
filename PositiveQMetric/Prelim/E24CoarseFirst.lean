import PositiveQMetric.Prelim.E24PrescribedLemma

/-!
# E-24: Lemma 2.9 with the coarse threshold chosen first

The proof of Lemma 2.9 chooses the coarse threshold `M` from the coarse
constants and the target `(q, B)` only, and the fine failure probability `p`
from `(q, B)` only. The fine parameter is needed only through "every fine
failure probability is at most `p`". This file re-exports Lemma 2.9 in that
order: `M` and `p` come first; afterwards **any** fine labels with failure
probability at most `p` and transfer at the threshold `M` satisfy the density
estimate. In particular the fine parameter may be chosen after `M`, as
Corollary 13.9 needs: restoring the coarse field multiplies the fine
coefficient by `e^{2ξM}` (PR-SV-14 finding F1).

Contents (no existing statement is changed):
* `e24_source_density_coarse_first_indep`, `e24_source_density_coarse_first`:
  finite estimate, explicit label data (independent, resp. permitted, labels);
* `e24_annular_density_coarse_first`: with κ, L from geometry first;
* `e24_many_good_annuli_every_point_coarse_first`: the every-point form;
* `e24_label_system_density_coarse_first`,
  `e24_label_system_every_point_coarse_first`: the same for an
  `E24LabelSystem`, in the form `∃ M p, ∀ θ, (failures of θ ≤ p) → …`.
All have a prescribed success fraction `1 - q`; `q = 1/2` is the printed case.
-/

noncomputable section

open MeasureTheory ProbabilityTheory HigherDimLFPP Set Classical Filter

namespace PositiveQMetric

/-- Finite estimate of Lemma 2.9 with the coarse threshold first, for jointly
independent fine bad events (the only property of the fine labels the proof
uses). For every failure fraction `q > 0` and rate `B` there are `M > 0` and
`p > 0` (depending only on `K, γ, R, q, B`) such that: for every finite family
of annuli with index-geometric radii, actual coarse increments, independent
fine bad events of probability at most `p`, and full events implied by a good
fine label plus coarse oscillation at most `M`, fewer than `(1-q)N` full
successes has probability at most `2e^{-BN}`. No independence between fine
labels and coarse fields is assumed. -/
theorem e24_source_density_coarse_first_indep {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : WN d → Ω → ℝ)
    (hW : HigherDimLFPP.IsWhiteNoise P W) (K : NoiseKernel d) (γ : Scale)
    {R : ℝ} (hR : 0 ≤ R) {q : ℝ} (hq : 0 < q) (B : ℝ) :
    ∃ M p : ℝ, 0 < M ∧ 0 < p ∧
      ∀ {N : ℕ} (r : Fin N → Scale) (z : Fin N → Rd d)
        (μ : Fin N → ProbabilityMeasure (Rd d)) (G : Fin N → Rd d → Ω → ℝ)
        (bad full : Fin N → Set Ω),
        (∀ i, E24IsCoarseIncrement P W K (e24SplitScale γ (r i)) (μ i) (z i) (G i)) →
        (∀ i j, i<j → (r j).1 ≤ (1/2:ℝ)^(j.val-i.val)*(r i).1) →
        iIndepSet bad P →
        (∀ i, P.real (bad i) ≤ p) →
        (∀ i ω, ω ∉ bad i →
          (∀ u v : Osc.box (0 : Rd d) R,
            |G i (z i+(r i).1 • (u : Rd d)) ω-G i (z i+(r i).1 • (v : Rd d)) ω| ≤ M) →
          ω ∈ full i) →
        P.real {ω | ((Finset.univ.filter (fun i => ω ∈ full i)).card : ℝ) <
          (1 - q) * N} ≤ 2*Real.exp (-B*N) := by
  obtain ⟨C,hC,hmean⟩ := e24_coarse_uniform_mean K γ hR
  obtain ⟨A,hA,hcov⟩ := e24_actual_covariance_decay K γ hR
  let B' := max B 0
  have hB' : 0 ≤ B' := le_max_right _ _
  let M₀ := (C+Real.sqrt (2*(4*A)*(B'+1)))/(q/2)
  have hM₀ : 0<M₀ := by dsimp [M₀]; positivity
  refine ⟨2*M₀, Real.exp (-((B'+1)/(q/2))), by positivity, Real.exp_pos _, ?_⟩
  intro N r z μ G bad full hG hdec hind hp htransfer
  let T := Osc.box (0 : Rd d) R
  have : Nonempty T := ⟨⟨0,by simpa [T,Osc.box] using fun _ : Fin d => hR⟩⟩
  have : CompactSpace T := isCompact_iff_compactSpace.mp (Osc.isCompact_box 0 R)
  let Y : Fin N × T → Ω → ℝ := fun p ω => G p.1 (z p.1+(r p.1).1 • (p.2 : Rd d)) ω
  let X : Fin N × (T ⊕ T) → Ω → ℝ := fun p ω => e24Signed (fun t => Y (p.1,t) ω) p.2
  have hY : IsGaussianProcess Y P :=
    (e24_coarse_joint_gaussian hW K (fun i => e24SplitScale γ (r i)) μ z G hG).comp_right
      (fun p : Fin N × T => (p.1,z p.1+(r p.1).1 • (p.2 : Rd d)))
  have hYc (i : Fin N) (ω : Ω) : Continuous (fun t : T => Y (i,t) ω) :=
    ((hG i).1 ω).comp
      ((continuous_const : Continuous (fun _ : T => z i)).add
        (continuous_subtype_val.const_smul (r i).1))
  have he (i : Fin N) (ω : Ω) : (⨆ t, X (i,t) ω) = ⨆ t : T, |Y (i,t) ω| :=
    e24_signed_sup _ (hYc i ω)
  have h0 (i : Fin N) (t : T ⊕ T) : ∫ ω, X (i,t) ω ∂P = 0 := by
    have hz (u : T) : ∫ ω, Y (i,u) ω ∂P = 0 :=
      (integral_congr_ae ((hG i).2.2.2 _)).trans (hW.integral_eq_zero _)
    cases t with
    | inl u => exact hz u
    | inr u => simpa [X,e24Signed,integral_neg] using congrArg Neg.neg (hz u)
  have hI (i : Fin N) : Integrable (fun ω => ⨆ t, X (i,t) ω) P := by
    simp_rw [he]
    exact (hmean P W hW (r i) (μ i) (z i) _ (hG i)).1
  have hm (i : Fin N) : ∫ ω, (⨆ t, X (i,t) ω) ∂P ≤ C := by
    simp_rw [he]
    exact (hmean P W hW (r i) (μ i) (z i) _ (hG i)).2
  have hn (i : Fin N) (ω : Ω) : 0 ≤ ⨆ t, X (i,t) ω := by
    rw [he]
    exact (abs_nonneg _).trans (le_ciSup (isCompact_range (hYc i ω).abs).bddAbove
      (Classical.choice inferInstance))
  have hc (i j : Fin N) (u v : T ⊕ T) :
      cov[X (i,u),X (j,v);P] ≤ A*(1/2:ℝ)^Nat.dist i.val j.val := by
    have hh (u v : T) := hcov P W hW r z μ G hG hdec i j u v
    have habs : |cov[X (i,u),X (j,v);P]| ≤ A*(1/2:ℝ)^Nat.dist i.val j.val := by
      cases u <;> cases v <;>
        simpa [X,Y,e24Signed,covariance_neg_left,covariance_neg_right] using hh _ _
    exact (le_abs_self _).trans habs
  have ht := e24_annular_density_frac P X (e24_signed_gaussian hY) h0
    (fun i ω => e24_signed_continuous (hYc i ω)) hI hn hC.le
    (by positivity : 0<4*A) hB' hq hm (fun i j => A*(1/2:ℝ)^Nat.dist i.val j.val) hc
    (fun i => e24_half_distance_fin_row i hA.le) bad full
    hind hp
    (fun i ω hb hs => htransfer i ω hb
      (fun u v => e24_oscillation_of_sup (hYc i ω) (by simpa only [← he] using hs) u v))
  simp only [Fintype.card_fin] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (by simpa only [neg_mul] using (neg_le_neg
      (mul_le_mul_of_nonneg_right (le_max_left B 0) (Nat.cast_nonneg N))))) (by norm_num))

/-- Finite estimate of Lemma 2.9 with the coarse threshold first, for the
source's permitted fine labels on disjoint footprints. -/
theorem e24_source_density_coarse_first {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : WN d → Ω → ℝ)
    (hW : HigherDimLFPP.IsWhiteNoise P W) (K : NoiseKernel d) (γ : Scale)
    {R : ℝ} (hR : 0 ≤ R) (U : Set (Rd d)) (δ : ℝ) {q : ℝ} (hq : 0 < q) (B : ℝ) :
    ∃ M p : ℝ, 0 < M ∧ 0 < p ∧
      ∀ {N : ℕ} (r : Fin N → Scale) (z : Fin N → Rd d)
        (μ : Fin N → ProbabilityMeasure (Rd d)) (G : Fin N → Rd d → Ω → ℝ)
        (bad full : Fin N → Set Ω),
        (∀ i, E24IsCoarseIncrement P W K (e24SplitScale γ (r i)) (μ i) (z i) (G i)) →
        (∀ i j, i<j → (r j).1 ≤ (1/2:ℝ)^(j.val-i.val)*(r i).1) →
        Pairwise (fun i j => Disjoint (e24Footprint U δ (z i) (r i))
          (e24Footprint U δ (z j) (r j))) →
        E24PermittedLabels P W (fun i => e24Footprint U δ (z i) (r i))
          (fun i => e24SplitScale γ (r i)) bad →
        (∀ i, P.real (bad i) ≤ p) →
        (∀ i ω, ω ∉ bad i →
          (∀ u v : Osc.box (0 : Rd d) R,
            |G i (z i+(r i).1 • (u : Rd d)) ω-G i (z i+(r i).1 • (v : Rd d)) ω| ≤ M) →
          ω ∈ full i) →
        P.real {ω | ((Finset.univ.filter (fun i => ω ∈ full i)).card : ℝ) <
          (1 - q) * N} ≤ 2*Real.exp (-B*N) := by
  obtain ⟨M,p,hM,hp,ht⟩ := e24_source_density_coarse_first_indep P W hW K γ hR hq B
  exact ⟨M,p,hM,hp,fun r z μ G bad full hG hdec hS hperm hb htr =>
    ht r z μ G bad full hG hdec (e24_permitted_labels_independent hW _ _ hS _ hperm) hb htr⟩

/-- First assertion of Lemma 2.9 with the coarse threshold first. κ and L
come from the annular geometry; then for every `q > 0` and `B` there are
`M, p > 0` before any family, center, label, coarse field or fine parameter.
The fine bad events need only be jointly independent; the theorem itself
proves the footprints disjoint, so permitted labels qualify by
`e24_permitted_labels_independent`. -/
theorem e24_annular_density_coarse_first {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : WN d → Ω → ℝ)
    (hW : HigherDimLFPP.IsWhiteNoise P W) (K : NoiseKernel d) (γ : Scale)
    {R a b δ : ℝ} (hR : 0≤R) (ha : 0<a) (hab : a<b) (hδ : 0≤δ) (hsmall : δ<a/8)
    (U : Set (Rd d)) (hU : ∀ u∈U, a<‖WithLp.ofLp u‖ ∧ ‖WithLp.ofLp u‖<b) :
    ∃ κ : ℝ, 0<κ ∧ κ<a/8 ∧ ∃ L : ℕ, 1≤L ∧ 0<a-δ-κ ∧ (b+δ+κ)*(1/2:ℝ)^L < a-δ-κ ∧
      ∀ q : ℝ, 0<q → ∀ B : ℝ, ∃ M p : ℝ, 0<M ∧ 0<p ∧
      ∀ {N : ℕ} (r : Fin N → Scale) (z : Fin N → Rd d) (x : Rd d),
        (∀ i j, i<j → (r j).1≤(1/2:ℝ)^L*(r i).1) →
        (∀ i, ‖WithLp.ofLp (z i-x)‖≤κ*(r i).1) →
        Pairwise (fun i j => Disjoint (e24Footprint U δ (z i) (r i))
          (e24Footprint U δ (z j) (r j))) ∧
        ∀ (μ : Fin N → ProbabilityMeasure (Rd d)) (G : Fin N → Rd d → Ω → ℝ)
          (bad full : Fin N → Set Ω),
          (∀ i, E24IsCoarseIncrement P W K (e24SplitScale γ (r i)) (μ i) (z i) (G i)) →
          iIndepSet bad P →
          (∀ i, P.real (bad i) ≤ p) →
          (∀ i ω, ω ∉ bad i →
            (∀ u v : Osc.box (0 : Rd d) R,
              |G i (z i+(r i).1 • (u : Rd d)) ω-G i (z i+(r i).1 • (v : Rd d)) ω| ≤ M) →
            ω ∈ full i) →
          P.real {ω | ((Finset.univ.filter (fun i => ω ∈ full i)).card : ℝ) <
            (1-q)*N} ≤ 2*Real.exp (-B*N) := by
  obtain ⟨κ,hκ,hκa,L,hL,hinner,hsep⟩ := e24_annular_parameters ha hab hδ hsmall
  refine ⟨κ,hκ,hκa,L,hL,hinner,hsep,fun q hq B => ?_⟩
  obtain ⟨M,p,hM,hp,ht⟩ := e24_source_density_coarse_first_indep P W hW K γ hR hq B
  refine ⟨M,p,hM,hp,fun r z x hgap hclose => ?_⟩
  have hS := e24_footprints_disjoint hU (by linarith : 0≤b+δ+κ) hsep.le r z x hclose hgap
  refine ⟨hS,fun μ G bad full hG hind hbad htr => ?_⟩
  exact ht r z μ G bad full hG (e24_decay_of_separation hL (fun i => (r i).1)
    (fun i => (r i).2.le) hgap) hind hbad htr

/-- The every-point assertion of Lemma 2.9 with the coarse threshold first.
One deterministic L, κ, C come from geometry. For every `q > 0` there are
`M, p > 0` such that for every assignment of labels to the stage candidates
(radius `2^-(s+Li)`, center z) with actual coarse increments, fine bad events
of probability at most `p` that are jointly independent within each stage
family (whose footprints are disjoint; permitted labels qualify by
`e24_permitted_labels_independent`), and transfer at `M`, one
probability-one event gives the every-point conclusion with at least
`(1-q)(s/L+1)` successes. The fine parameter can therefore depend on `M`. -/
theorem e24_many_good_annuli_every_point_coarse_first {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : WN d → Ω → ℝ)
    (hW : HigherDimLFPP.IsWhiteNoise P W) (K : NoiseKernel d) (γ : Scale)
    {R a b δ : ℝ} (hR : 0≤R) (ha : 0<a) (hab : a<b) (hδ : 0≤δ) (hsmall : δ<a/8)
    (U : Set (Rd d)) (hU : ∀ u∈U, a<‖WithLp.ofLp u‖ ∧ ‖WithLp.ofLp u‖<b) :
    ∃ (L : ℕ) (κ : ℝ) (C : ℝ), 1≤L ∧ 0<κ ∧ κ<a/8 ∧ 0<C ∧
      (∀ (x z z' : Rd d) (s s' : ℕ), 2*s+L ≤ s' →
        (∀ i : Fin (s/L+1), ‖WithLp.ofLp (z-x)‖ ≤ κ*(e24StageRadius L s i).1) →
        (∀ i : Fin (s'/L+1), ‖WithLp.ofLp (z'-x)‖ ≤ κ*(e24StageRadius L s' i).1) →
        ∀ i i', Disjoint (e24Footprint U δ z (e24StageRadius L s i))
          (e24Footprint U δ z' (e24StageRadius L s' i'))) ∧
      ∀ q : ℝ, 0<q → ∃ M p : ℝ, 0<M ∧ 0<p ∧
      ∀ (μ : ∀ s (_z : Rd d) (_i : Fin (s/L+1)), ProbabilityMeasure (Rd d))
        (G : ∀ s (_z : Rd d) (_i : Fin (s/L+1)), Rd d → Ω → ℝ)
        (bad full : ∀ s (_z : Rd d) (_i : Fin (s/L+1)), Set Ω),
        (∀ s z i, E24IsCoarseIncrement P W K (e24SplitScale γ (e24StageRadius L s i))
          (μ s z i) z (G s z i)) →
        (∀ s z, Pairwise (fun i j => Disjoint (e24Footprint U δ z (e24StageRadius L s i))
            (e24Footprint U δ z (e24StageRadius L s j))) →
          iIndepSet (bad s z) P) →
        (∀ s z i, P.real (bad s z i) ≤ p) →
        (∀ s z i ω, ω ∉ bad s z i →
          (∀ u v : Osc.box (0 : Rd d) R,
            |G s z i (z+(e24StageRadius L s i).1 • (u : Rd d)) ω-
              G s z i (z+(e24StageRadius L s i).1 • (v : Rd d)) ω| ≤ M) →
          ω ∈ full s z i) →
        ∀ᵐ ω ∂P, ∀ D : ℕ, ∀ᶠ s in atTop, ∀ x∈Osc.box (0 : Rd d) D,
          ∃ z∈Osc.grid 0 D ((1/2:ℝ)^(2*s)/C),
            (∀ i : Fin (s/L+1), ‖WithLp.ofLp (z-x)‖≤κ*(e24StageRadius L s i).1 ∧
              ‖WithLp.ofLp (x-z)‖<a*(e24StageRadius L s i).1) ∧
            Pairwise (fun i j => Disjoint (e24Footprint U δ z (e24StageRadius L s i))
              (e24Footprint U δ z (e24StageRadius L s j))) ∧
            (1-q)*((s/L+1:ℕ):ℝ) ≤
              ((Finset.univ.filter (fun i => ω∈full s z i)).card : ℝ) := by
  obtain ⟨κ,hκ,hκa,L,hL,hinner,hsep,hdensity⟩ :=
    e24_annular_density_coarse_first P W hW K γ hR ha hab hδ hsmall U hU
  let C := (Real.sqrt d+1)/κ
  have hC : 0<C := by dsimp [C]; positivity
  have hprox : Real.sqrt d/C ≤ κ := by
    rw [div_le_iff₀ hC]
    dsimp [C]
    field_simp
    nlinarith
  let B := (2*d*Real.log 2+1)*L
  have hB : 0≤B := by dsimp [B]; positivity
  have hgap : 2*d*Real.log 2 < B*(1/(L:ℝ)) := by
    have hLr : (L:ℝ)≠0 := by exact_mod_cast (by omega : L≠0)
    dsimp [B]
    field_simp
    nlinarith
  refine ⟨L,κ,C,hL,hκ,hκa,hC,?_,fun q hq => ?_⟩
  · intro x z z' s s' hss hz hz' i i'
    have hi := ((e24_logarithmic_candidates (by omega : 0<L) s).2.1 i).2
    apply e24_footprints_disjoint_pair hU (by linarith : 0≤b+δ+κ) hsep.le (hz i) (hz' i')
    change (1/2:ℝ)^(s'+L*i'.val) ≤ (1/2:ℝ)^L*(1/2:ℝ)^(s+L*i.val)
    rw [← pow_add]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  obtain ⟨M,p,hM,hp,ht⟩ := hdensity q hq B
  refine ⟨M,p,hM,hp,fun μ G bad full hG hperm hbad htr => ?_⟩
  have hclose0 (s : ℕ) (z : Rd d) (i : Fin (s/L+1)) :
      ‖WithLp.ofLp (z-z)‖ ≤ κ*(e24StageRadius L s i).1 := by
    simpa using mul_nonneg hκ.le (e24StageRadius L s i).2.le
  have htail (s : ℕ) (z : Rd d) :
      P.real {ω | ((Finset.univ.filter (fun i => ω∈full s z i)).card : ℝ)<
        (1-q)*((s/L+1:ℕ):ℝ)} ≤ 2*Real.exp (-B*(s/L+1:ℕ)) := by
    obtain ⟨hS,hb⟩ := ht (e24StageRadius L s) (fun _ => z) z
      (fun i j hij => e24_candidate_radius_gap s hij) (hclose0 s z)
    exact hb (μ s z) (G s z) (bad s z) (full s z) (hG s z) (hperm s z hS) (hbad s z) (htr s z)
  have hae := e24_every_point_all_boxes_frac P (by omega : 0<L) hC hB hgap full htail
  filter_upwards [hae] with ω hω
  intro D
  filter_upwards [hω D] with s hs
  intro x hx
  obtain ⟨z,hz,hclose,hcount⟩ := hs x hx
  have hpz (i : Fin (s/L+1)) : ‖WithLp.ofLp (z-x)‖≤κ*(e24StageRadius L s i).1 := by
    have hn := Osc.norm_ofLp_sub_le z x
    rw [norm_sub_rev z x] at hn
    exact hn.trans ((hclose i).trans (mul_le_mul_of_nonneg_right hprox
      (e24StageRadius L s i).2.le))
  refine ⟨z,hz,fun i => ⟨hpz i,?_⟩,?_,hcount⟩
  · have he : ‖WithLp.ofLp (x-z)‖=‖WithLp.ofLp (z-x)‖ := by
      rw [WithLp.ofLp_sub,WithLp.ofLp_sub,norm_sub_rev]
    rw [he]
    exact (hpz i).trans_lt (mul_lt_mul_of_pos_right (by linarith) (e24StageRadius L s i).2)
  · exact (ht (e24StageRadius L s) (fun _ => z) x
      (fun i j hij => e24_candidate_radius_gap s hij) hpz).1

/-- Lemma 2.9 for an `E24LabelSystem`, coarse threshold first: κ, L from
geometry; for every `q > 0` and `B` there are `M, p > 0` such that **every**
fine parameter θ whose failure probabilities are all at most `p` (such θ
exist by `fine_small`, and may be chosen after `M`) gives the finite
estimate for the full events `full θ M`. -/
theorem e24_label_system_density_coarse_first {d : ℕ} {Ω Θ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : WN d → Ω → ℝ)
    (hW : HigherDimLFPP.IsWhiteNoise P W) (K : NoiseKernel d) (γ : Scale)
    {R a b δ : ℝ} (hR : 0≤R) (ha : 0<a) (hab : a<b) (hδ : 0≤δ) (hsmall : δ<a/8)
    (U : Set (Rd d)) (hU : ∀ u∈U, a<‖WithLp.ofLp u‖ ∧ ‖WithLp.ofLp u‖<b)
    (E : E24LabelSystem (Θ := Θ) P W K γ R U δ) :
    ∃ κ : ℝ, 0<κ ∧ κ<a/8 ∧ ∃ L : ℕ, 1≤L ∧
      ∀ q : ℝ, 0<q → ∀ B : ℝ, ∃ M p : ℝ, 0<M ∧ 0<p ∧ (∃ θ, ∀ r η z, P.real (E.bad θ r η z) ≤ p) ∧
      ∀ θ, (∀ r η z, P.real (E.bad θ r η z) ≤ p) →
      ∀ {N : ℕ} (r : Fin N → Scale) (z : Fin N → Rd d)
        (η : ∀ i, E.Cutoff (r i)) (x : Rd d),
        (∀ i j, i<j → (r j).1≤(1/2:ℝ)^L*(r i).1) →
        (∀ i, ‖WithLp.ofLp (z i-x)‖≤κ*(r i).1) →
        Pairwise (fun i j => Disjoint (e24Footprint U δ (z i) (r i))
          (e24Footprint U δ (z j) (r j))) ∧
        P.real {ω | ((Finset.univ.filter (fun i => ω∈E.full θ M (r i) (η i) (z i))).card : ℝ)<
          (1-q)*N} ≤ 2*Real.exp (-B*N) := by
  obtain ⟨κ,hκ,hκa,L,hL,-,-,hdensity⟩ :=
    e24_annular_density_coarse_first P W hW K γ hR ha hab hδ hsmall U hU
  refine ⟨κ,hκ,hκa,L,hL,fun q hq B => ?_⟩
  obtain ⟨M,p,hM,hp,ht⟩ := hdensity q hq B
  refine ⟨M,p,hM,hp,E.fine_small p hp,fun θ hθ => fun r z η x hgap hclose => ?_⟩
  obtain ⟨hS,hbound⟩ := ht r z x hgap hclose
  refine ⟨hS,hbound (fun i => E.mollifier (r i) (η i))
    (fun i => E.coarse (r i) (η i) (z i)) (fun i => E.bad θ (r i) (η i) (z i))
    (fun i => E.full θ M (r i) (η i) (z i)) (fun i => E.coarse_version _ _ _)
    (e24_permitted_labels_independent hW _ _ hS _ (E.permitted θ r z η hS)) (fun i => hθ _ _ _)
    (fun i ω hb ho => E.transfer θ M _ _ _ ω hb ho)⟩

/-- The every-point assertion of Lemma 2.9 for an `E24LabelSystem` with a
prescribed cutoff schedule, coarse threshold first: one L, κ, C from
geometry; for every `q > 0` there are `M, p > 0` such that every fine
parameter θ with all failure probabilities at most `p` gives one
probability-one event with the every-point conclusion for `full θ M`. -/
theorem e24_label_system_every_point_coarse_first {d : ℕ} {Ω Θ : Type*}
    [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : WN d → Ω → ℝ)
    (hW : HigherDimLFPP.IsWhiteNoise P W) (K : NoiseKernel d) (γ : Scale)
    {R a b δ : ℝ} (hR : 0≤R) (ha : 0<a) (hab : a<b) (hδ : 0≤δ) (hsmall : δ<a/8)
    (U : Set (Rd d)) (hU : ∀ u∈U, a<‖WithLp.ofLp u‖ ∧ ‖WithLp.ofLp u‖<b)
    (E : E24LabelSystem (Θ := Θ) P W K γ R U δ)
    (cutoff : ∀ L s (_z : Rd d) (i : Fin (s/L+1)), E.Cutoff (e24StageRadius L s i)) :
    ∃ (L : ℕ) (κ : ℝ) (C : ℝ), 1≤L ∧ 0<κ ∧ κ<a/8 ∧ 0<C ∧
      ∀ q : ℝ, 0<q → ∃ M p : ℝ, 0<M ∧ 0<p ∧ (∃ θ, ∀ r η z, P.real (E.bad θ r η z) ≤ p) ∧
      ∀ θ, (∀ r η z, P.real (E.bad θ r η z) ≤ p) →
      ∀ᵐ ω ∂P, ∀ D : ℕ, ∀ᶠ s in atTop, ∀ x∈Osc.box (0 : Rd d) D,
        ∃ z∈Osc.grid 0 D ((1/2:ℝ)^(2*s)/C),
          (∀ i : Fin (s/L+1), ‖WithLp.ofLp (z-x)‖≤κ*(e24StageRadius L s i).1 ∧
            ‖WithLp.ofLp (x-z)‖<a*(e24StageRadius L s i).1) ∧
          Pairwise (fun i j => Disjoint (e24Footprint U δ z (e24StageRadius L s i))
            (e24Footprint U δ z (e24StageRadius L s j))) ∧
          (1-q)*((s/L+1:ℕ):ℝ) ≤ ((Finset.univ.filter (fun i =>
            ω∈E.full θ M (e24StageRadius L s i) (cutoff L s z i) z)).card : ℝ) := by
  obtain ⟨L,κ,C,hL,hκ,hκa,hC,-,hdensity⟩ :=
    e24_many_good_annuli_every_point_coarse_first P W hW K γ hR ha hab hδ hsmall U hU
  refine ⟨L,κ,C,hL,hκ,hκa,hC,fun q hq => ?_⟩
  obtain ⟨M,p,hM,hp,ht⟩ := hdensity q hq
  refine ⟨M,p,hM,hp,E.fine_small p hp,fun θ hθ => ?_⟩
  exact ht (fun s z i => E.mollifier _ (cutoff L s z i))
    (fun s z i => E.coarse _ (cutoff L s z i) z)
    (fun s z i => E.bad θ _ (cutoff L s z i) z)
    (fun s z i => E.full θ M _ (cutoff L s z i) z)
    (fun s z i => E.coarse_version _ _ _)
    (fun s z hS => e24_permitted_labels_independent hW _ _ hS _
      (E.permitted θ (e24StageRadius L s) (fun _ => z) (cutoff L s z) hS))
    (fun s z i => hθ _ _ _)
    (fun s z i ω hb ho => E.transfer θ M _ _ _ ω hb ho)

end PositiveQMetric
