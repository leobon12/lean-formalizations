import PositiveQMetric.Prelim.E24Prescribed
import PositiveQMetric.Prelim.E24Lemma

/-!
# E-24: Lemma 2.9 with a prescribed success fraction, source-facing form

Both assertions of Lemma 2.9 for every prescribed success fraction `1 - q`,
`q > 0` (contract `lemma-2.9#prescribed-density` of the audit XR-1, used in
§13.4, Lemmas 13.14, 13.29, 13.44 and Proposition 13.40). The geometric
constants κ, L and the grid constant C are chosen before `q` and the rate;
only the fine parameter θ and the coarse threshold M depend on `q`.

The every-point statement also records the deterministic cross-stage
separation: annuli of two stages `s < s'` with `2s + L ≤ s'` around the same
point have disjoint footprints, so a sparse subsequence of stages gives
globally disjoint working buffers (SV-02.21).
-/

noncomputable section

open MeasureTheory ProbabilityTheory HigherDimLFPP Set Classical Filter

namespace PositiveQMetric

/-- Two annular footprints around a common point, at separated radii, are
disjoint; the centers may differ. -/
theorem e24_footprints_disjoint_pair {d : ℕ} {U : Set (Rd d)} {a b δ κ : ℝ} {L : ℕ}
    (hU : ∀ u ∈ U, a < ‖WithLp.ofLp u‖ ∧ ‖WithLp.ofLp u‖ < b)
    (hB : 0 ≤ b+δ+κ) (hsep : (b+δ+κ)*(1/2:ℝ)^L ≤ a-δ-κ)
    {r r' : Scale} {z z' x : Rd d}
    (hz : ‖WithLp.ofLp (z-x)‖ ≤ κ*r.1) (hz' : ‖WithLp.ofLp (z'-x)‖ ≤ κ*r'.1)
    (hstep : r'.1 ≤ (1/2:ℝ)^L*r.1) :
    Disjoint (e24Footprint U δ z r) (e24Footprint U δ z' r') := by
  apply Set.disjoint_left.2
  intro y hy hy'
  have h₁ := (e24_footprint_shell hU hz hy).1
  have h₂ := (e24_footprint_shell hU hz' hy').2
  have hs := mul_le_mul_of_nonneg_left hstep hB
  have ht := mul_le_mul_of_nonneg_right hsep r.2.le
  nlinarith

/-- The first assertion of Lemma 2.9 with a prescribed success fraction.
κ and L are chosen from the annular geometry alone (and satisfy the
displayed shell separation); then for every `q > 0` and every rate `B`
there are θ and M > 0, before N, radii, centers and allowed cutoffs, such
that fewer than `(1-q)N` full successes has probability at most `2e^{-BN}`. -/
theorem e24_annular_density_prescribed {d : ℕ} {Ω Θ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : WN d → Ω → ℝ)
    (hW : HigherDimLFPP.IsWhiteNoise P W) (K : NoiseKernel d) (γ : Scale)
    {R a b δ : ℝ} (hR : 0≤R) (ha : 0<a) (hab : a<b) (hδ : 0≤δ) (hsmall : δ<a/8)
    (U : Set (Rd d)) (hU : ∀ u∈U, a<‖WithLp.ofLp u‖ ∧ ‖WithLp.ofLp u‖<b)
    (E : E24LabelSystem (Θ := Θ) P W K γ R U δ) :
    ∃ κ : ℝ, 0<κ ∧ κ<a/8 ∧ ∃ L : ℕ, 1≤L ∧ 0<a-δ-κ ∧ (b+δ+κ)*(1/2:ℝ)^L < a-δ-κ ∧
      ∀ q : ℝ, 0<q → ∀ B : ℝ,
      ∃ θ M, 0<M ∧ ∀ {N : ℕ} (r : Fin N → Scale) (z : Fin N → Rd d)
        (η : ∀ i, E.Cutoff (r i)) (x : Rd d),
        (∀ i j, i<j → (r j).1≤(1/2:ℝ)^L*(r i).1) →
        (∀ i, ‖WithLp.ofLp (z i-x)‖≤κ*(r i).1) →
        Pairwise (fun i j => Disjoint (e24Footprint U δ (z i) (r i))
          (e24Footprint U δ (z j) (r j))) ∧
        P.real {ω | ((Finset.univ.filter (fun i => ω∈E.full θ M (r i) (η i) (z i))).card : ℝ)<
          (1-q)*N} ≤ 2*Real.exp (-B*N) := by
  obtain ⟨κ,hκ,hκa,L,hL,hinner,hsep⟩ := e24_annular_parameters ha hab hδ hsmall
  refine ⟨κ,hκ,hκa,L,hL,hinner,hsep,fun q hq B => ?_⟩
  obtain ⟨θ,M,hM,ht⟩ := e24_source_density_frac P W hW K γ hR U δ E.Cutoff E.mollifier
    E.coarse E.coarse_version E.bad E.full E.fine_small E.transfer hq B
  refine ⟨θ,M,hM,fun r z η x hgap hclose => ?_⟩
  have hS := e24_footprints_disjoint hU (by linarith : 0≤b+δ+κ) hsep.le r z x hclose hgap
  exact ⟨hS,ht r z η (e24_decay_of_separation hL (fun i => (r i).1)
    (fun i => (r i).2.le) hgap) hS (E.permitted θ r z η hS)⟩

/-- Borel–Cantelli over the concrete grids with a prescribed success fraction,
for all integer-radius boxes at once. -/
theorem e24_every_point_all_boxes_frac {Ω : Type*} [MeasurableSpace Ω] {d L : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (hL : 0 < L)
    {C B q : ℝ} (hC : 0 < C) (hB : 0 ≤ B)
    (hgap : 2 * d * Real.log 2 < B * (1 / (L : ℝ)))
    (full : ∀ a, Rd d → Fin (a / L + 1) → Set Ω)
    (htail : ∀ a z,
      P.real {ω | ((Finset.univ.filter (fun i => ω ∈ full a z i)).card : ℝ) <
        (1 - q) * ((a / L + 1 : ℕ) : ℝ)} ≤ 2 * Real.exp (-B * (a / L + 1 : ℕ))) :
    ∀ᵐ ω ∂P, ∀ R : ℕ, ∀ᶠ a in atTop, ∀ x ∈ Osc.box (0 : Rd d) R,
      ∃ z ∈ Osc.grid 0 R ((1 / 2 : ℝ) ^ (2 * a) / C),
        (∀ i : Fin (a / L + 1),
          ‖x - z‖ ≤ (Real.sqrt d / C) * (1 / 2 : ℝ) ^ (a + L * i.val)) ∧
        (1 - q) * ((a / L + 1 : ℕ) : ℝ) ≤
          ((Finset.univ.filter (fun i => ω ∈ full a z i)).card : ℝ) := by
  refine ae_all_iff.2 fun R => ?_
  have ht := e24_eventually_all_net_points P
    (fun a => Osc.grid (0 : Rd d) R ((1 / 2 : ℝ) ^ (2 * a) / C)) (fun a => a / L + 1)
    (fun a z => {ω | ((Finset.univ.filter (fun i => ω ∈ full a z i)).card : ℝ) <
      (1 - q) * ((a / L + 1 : ℕ) : ℝ)})
    (D := (2 * R * C + 1) ^ d) (k := 2 * d * Real.log 2) (by positivity) hB hgap
    (e24_grid_card 0 (Nat.cast_nonneg R) hC) (fun a => (e24_logarithmic_candidates hL a).1)
    (fun a z _ => htail a z)
  filter_upwards [ht] with ω hω
  filter_upwards [hω] with a ha x hx
  obtain ⟨z, hz, hs⟩ := e24_grid_covers_candidates (L := L) 0 hC a hx
  exact ⟨z, hz, hs, not_lt.1 (ha z hz)⟩

/-- The every-point assertion of Lemma 2.9 with a prescribed success fraction.
One deterministic L, κ, C (from geometry alone) work for every `q > 0`; for
each `q` one θ, M and one probability-one event work for all integer boxes,
all sufficiently large stages s and every point x of the box: a grid center z
puts x in the inner region of every candidate annulus, the annular working
footprints are pairwise disjoint, and at least `(1-q)(s/L+1)` candidates
succeed. The deterministic first clause gives disjoint footprints across
stages `s, s'` with `2s+L ≤ s'`. -/
theorem e24_many_good_annuli_every_point_prescribed {d : ℕ} {Ω Θ : Type*}
    [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : WN d → Ω → ℝ)
    (hW : HigherDimLFPP.IsWhiteNoise P W) (K : NoiseKernel d) (γ : Scale)
    {R a b δ : ℝ} (hR : 0≤R) (ha : 0<a) (hab : a<b) (hδ : 0≤δ) (hsmall : δ<a/8)
    (U : Set (Rd d)) (hU : ∀ u∈U, a<‖WithLp.ofLp u‖ ∧ ‖WithLp.ofLp u‖<b)
    (E : E24LabelSystem (Θ := Θ) P W K γ R U δ)
    (cutoff : ∀ L s (_z : Rd d) (i : Fin (s/L+1)), E.Cutoff (e24StageRadius L s i)) :
    ∃ (L : ℕ) (κ : ℝ) (C : ℝ), 1≤L ∧ 0<κ ∧ κ<a/8 ∧ 0<C ∧
      (∀ (x z z' : Rd d) (s s' : ℕ), 2*s+L ≤ s' →
        (∀ i : Fin (s/L+1), ‖WithLp.ofLp (z-x)‖ ≤ κ*(e24StageRadius L s i).1) →
        (∀ i : Fin (s'/L+1), ‖WithLp.ofLp (z'-x)‖ ≤ κ*(e24StageRadius L s' i).1) →
        ∀ i i', Disjoint (e24Footprint U δ z (e24StageRadius L s i))
          (e24Footprint U δ z' (e24StageRadius L s' i'))) ∧
      ∀ q : ℝ, 0<q → ∃ (θ : Θ) (M : ℝ), 0<M ∧
      ∀ᵐ ω ∂P, ∀ D : ℕ, ∀ᶠ s in atTop, ∀ x∈Osc.box (0 : Rd d) D,
        ∃ z∈Osc.grid 0 D ((1/2:ℝ)^(2*s)/C),
          (∀ i : Fin (s/L+1), ‖WithLp.ofLp (z-x)‖≤κ*(e24StageRadius L s i).1 ∧
            ‖WithLp.ofLp (x-z)‖<a*(e24StageRadius L s i).1) ∧
          Pairwise (fun i j => Disjoint (e24Footprint U δ z (e24StageRadius L s i))
            (e24Footprint U δ z (e24StageRadius L s j))) ∧
          (1-q)*((s/L+1:ℕ):ℝ) ≤ ((Finset.univ.filter (fun i =>
            ω∈E.full θ M (e24StageRadius L s i) (cutoff L s z i) z)).card : ℝ) := by
  obtain ⟨κ,hκ,hκa,L,hL,hinner,hsep,hdensity⟩ :=
    e24_annular_density_prescribed P W hW K γ hR ha hab hδ hsmall U hU E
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
  obtain ⟨θ,M,hM,ht⟩ := hdensity q hq B
  let full : ∀ s, Rd d → Fin (s/L+1) → Set Ω := fun s z i =>
    E.full θ M (e24StageRadius L s i) (cutoff L s z i) z
  have htail (s : ℕ) (z : Rd d) :
      P.real {ω | ((Finset.univ.filter (fun i => ω∈full s z i)).card : ℝ)<
        (1-q)*((s/L+1:ℕ):ℝ)} ≤ 2*Real.exp (-B*(s/L+1:ℕ)) := by
    exact (ht (e24StageRadius L s) (fun _ => z) (cutoff L s z) z
      (fun i j hij => e24_candidate_radius_gap s hij)
      (fun i => by simpa using mul_nonneg hκ.le (e24StageRadius L s i).2.le)).2
  have hae := e24_every_point_all_boxes_frac P (by omega : 0<L) hC hB hgap full htail
  refine ⟨θ,M,hM,?_⟩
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
