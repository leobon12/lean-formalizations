import PositiveQMetric.Prelim.E24Source
import PositiveQMetric.Prelim.E24Simultaneous
import PositiveQMetric.Prelim.E24Dyadic

noncomputable section

open MeasureTheory ProbabilityTheory HigherDimLFPP Set Classical Filter

namespace PositiveQMetric

/-- Exactly the source label data and assumptions. `Cutoff r` is the family
of allowed cutoffs at radius r, so no small-failure bound is requested at
unallowed mollifications. The coarse object is the actual white-noise
increment, whose existence and estimates were proved in this packet. -/
structure E24LabelSystem {d : ℕ} {Ω Θ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : WN d → Ω → ℝ)
    (K : NoiseKernel d) (γ : Scale) (R : ℝ) (U : Set (Rd d)) (δ : ℝ) where
  Cutoff : Scale → Type*
  mollifier : ∀ r, Cutoff r → ProbabilityMeasure (Rd d)
  coarse : ∀ r, Cutoff r → Rd d → Rd d → Ω → ℝ
  coarse_version : ∀ r η z, E24IsCoarseIncrement P W K (e24SplitScale γ r)
    (mollifier r η) z (coarse r η z)
  bad : Θ → ∀ r, Cutoff r → Rd d → Set Ω
  full : Θ → ℝ → ∀ r, Cutoff r → Rd d → Set Ω
  fine_small : ∀ p : ℝ, 0<p → ∃ θ, ∀ r η z, P.real (bad θ r η z) ≤ p
  transfer : ∀ θ M r η z ω, ω ∉ bad θ r η z →
    (∀ u v : Osc.box (0 : Rd d) R,
      |coarse r η z (z+r.1 • (u : Rd d)) ω-coarse r η z (z+r.1 • (v : Rd d)) ω| ≤ M) →
    ω ∈ full θ M r η z
  permitted : ∀ θ {N : ℕ} (r : Fin N → Scale) (z : Fin N → Rd d) (η : ∀ i, Cutoff (r i)),
    Pairwise (fun i j => Disjoint (e24Footprint U δ (z i) (r i))
      (e24Footprint U δ (z j) (r j))) →
    E24PermittedLabels P W (fun i => e24Footprint U δ (z i) (r i))
      (fun i => e24SplitScale γ (r i)) (fun i => bad θ (r i) (η i) (z i))

/-- The first assertion of source Lemma 2.9, including shifted centers and
actual disjoint working footprints. The geometric constants κ,L are chosen
before B, which permits the spatial union bound in the second assertion. -/
theorem e24_annular_density_from_fine_blocks {d : ℕ} {Ω Θ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : WN d → Ω → ℝ)
    (hW : HigherDimLFPP.IsWhiteNoise P W) (K : NoiseKernel d) (γ : Scale)
    {R a b δ : ℝ} (hR : 0≤R) (ha : 0<a) (hab : a<b) (hδ : 0≤δ) (hsmall : δ<a/8)
    (U : Set (Rd d)) (hU : ∀ u∈U, a<‖WithLp.ofLp u‖ ∧ ‖WithLp.ofLp u‖<b)
    (E : E24LabelSystem (Θ := Θ) P W K γ R U δ) :
    ∃ κ : ℝ, 0<κ ∧ κ<a/8 ∧ ∃ L : ℕ, 1≤L ∧ ∀ B : ℝ,
      ∃ θ M, 0<M ∧ ∀ {N : ℕ} (r : Fin N → Scale) (z : Fin N → Rd d)
        (η : ∀ i, E.Cutoff (r i)) (x : Rd d),
        (∀ i j, i<j → (r j).1≤(1/2:ℝ)^L*(r i).1) →
        (∀ i, ‖WithLp.ofLp (z i-x)‖≤κ*(r i).1) →
        Pairwise (fun i j => Disjoint (e24Footprint U δ (z i) (r i))
          (e24Footprint U δ (z j) (r j))) ∧
        P.real {ω | ((Finset.univ.filter (fun i => ω∈E.full θ M (r i) (η i) (z i))).card : ℝ)<
          (N:ℝ)/2} ≤ 2*Real.exp (-B*N) := by
  obtain ⟨κ,hκ,hκa,L,hL,hinner,hsep⟩ := e24_annular_parameters ha hab hδ hsmall
  refine ⟨κ,hκ,hκa,L,hL,fun B => ?_⟩
  obtain ⟨θ,M,hM,ht⟩ := e24_source_density P W hW K γ hR U δ E.Cutoff E.mollifier
    E.coarse E.coarse_version E.bad E.full E.fine_small E.transfer B
  refine ⟨θ,M,hM,fun r z η x hgap hclose => ?_⟩
  have hS := e24_footprints_disjoint hU (by linarith : 0≤b+δ+κ) hsep.le r z x hclose hgap
  exact ⟨hS,ht r z η (e24_decay_of_separation hL (fun i => (r i).1)
    (fun i => (r i).2.le) hgap) hS (E.permitted θ r z η hS)⟩

/-- The explicit candidate radius in the logarithmic stage [a,2a]. -/
def e24StageRadius (L a : ℕ) (i : Fin (a/L+1)) : Scale :=
  ⟨(1/2:ℝ)^(a+L*i.val),pow_pos (by norm_num) _⟩

/-- The simultaneous every-point assertion of Lemma 2.9. One deterministic
set of parameters works in all integer-radius boxes on the same event.
At least half of a linearly large candidate family succeeds; each point is
in the inner region of every candidate annulus and all annular working
footprints are disjoint. The allowed cutoff can vary over the finite stage. -/
theorem e24_many_good_annuli_every_point {d : ℕ} {Ω Θ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : WN d → Ω → ℝ)
    (hW : HigherDimLFPP.IsWhiteNoise P W) (K : NoiseKernel d) (γ : Scale)
    {R a b δ : ℝ} (hR : 0≤R) (ha : 0<a) (hab : a<b) (hδ : 0≤δ) (hsmall : δ<a/8)
    (U : Set (Rd d)) (hU : ∀ u∈U, a<‖WithLp.ofLp u‖ ∧ ‖WithLp.ofLp u‖<b)
    (E : E24LabelSystem (Θ := Θ) P W K γ R U δ)
    (cutoff : ∀ L s (_z : Rd d) (i : Fin (s/L+1)), E.Cutoff (e24StageRadius L s i)) :
    ∃ (L : ℕ) (κ : ℝ) (C : ℝ) (θ : Θ) (M : ℝ), 1≤L ∧ 0<κ ∧ κ<a/8 ∧ 0<C ∧ 0<M ∧
      ∀ᵐ ω ∂P, ∀ D : ℕ, ∀ᶠ s in atTop, ∀ x∈Osc.box (0 : Rd d) D,
        ∃ z∈Osc.grid 0 D ((1/2:ℝ)^(2*s)/C),
          (∀ i : Fin (s/L+1), ‖WithLp.ofLp (z-x)‖≤κ*(e24StageRadius L s i).1 ∧
            ‖WithLp.ofLp (x-z)‖<a*(e24StageRadius L s i).1) ∧
          Pairwise (fun i j => Disjoint (e24Footprint U δ z (e24StageRadius L s i))
            (e24Footprint U δ z (e24StageRadius L s j))) ∧
          ((s/L+1:ℕ):ℝ)/2 ≤ ((Finset.univ.filter (fun i =>
            ω∈E.full θ M (e24StageRadius L s i) (cutoff L s z i) z)).card : ℝ) := by
  obtain ⟨κ,hκ,hκa,L,hL,hdensity⟩ :=
    e24_annular_density_from_fine_blocks P W hW K γ hR ha hab hδ hsmall U hU E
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
  obtain ⟨θ,M,hM,ht⟩ := hdensity B
  let full : ∀ s, Rd d → Fin (s/L+1) → Set Ω := fun s z i =>
    E.full θ M (e24StageRadius L s i) (cutoff L s z i) z
  have htail (s : ℕ) (z : Rd d) :
      P.real {ω | ((Finset.univ.filter (fun i => ω∈full s z i)).card : ℝ)<
        ((s/L+1:ℕ):ℝ)/2} ≤ 2*Real.exp (-B*(s/L+1:ℕ)) := by
    exact (ht (e24StageRadius L s) (fun _ => z) (cutoff L s z) z
      (fun i j hij => e24_candidate_radius_gap s hij)
      (fun i => by simpa using mul_nonneg hκ.le (e24StageRadius L s i).2.le)).2
  have hae := e24_every_point_all_boxes P (by omega : 0<L) hC hB hgap full htail
  refine ⟨L,κ,C,θ,M,hL,hκ,hκa,hC,hM,?_⟩
  filter_upwards [hae] with ω hω
  intro D
  filter_upwards [hω D] with s hs
  intro x hx
  obtain ⟨z,hz,hclose,hcount⟩ := hs x hx
  have hp (i : Fin (s/L+1)) : ‖WithLp.ofLp (z-x)‖≤κ*(e24StageRadius L s i).1 := by
    have hn := Osc.norm_ofLp_sub_le z x
    rw [norm_sub_rev z x] at hn
    exact hn.trans ((hclose i).trans (mul_le_mul_of_nonneg_right hprox
      (e24StageRadius L s i).2.le))
  refine ⟨z,hz,fun i => ⟨hp i,?_⟩,?_,hcount⟩
  · have he : ‖WithLp.ofLp (x-z)‖=‖WithLp.ofLp (z-x)‖ := by
      rw [WithLp.ofLp_sub,WithLp.ofLp_sub,norm_sub_rev]
    rw [he]
    exact (hp i).trans_lt (mul_lt_mul_of_pos_right (by linarith) (e24StageRadius L s i).2)
  · exact (ht (e24StageRadius L s) (fun _ => z) (cutoff L s z) x
      (fun i j hij => e24_candidate_radius_gap s hij) hp).1

end PositiveQMetric
