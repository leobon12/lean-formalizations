import PositiveQMetric.Prelim.E24Covariance
import PositiveQMetric.Prelim.E24Signed
import PositiveQMetric.Prelim.E24LocalLabels
import PositiveQMetric.Prelim.E24Annuli
import PositiveQMetric.Prelim.E24Density

noncomputable section

open MeasureTheory ProbabilityTheory HigherDimLFPP Set Classical

namespace PositiveQMetric

/-- An anchored absolute bound controls oscillation with the factor two
needed in source assumption 2. -/
theorem e24_oscillation_of_sup {T : Type*} [TopologicalSpace T] [CompactSpace T]
    [Nonempty T] {f : T → ℝ} (hf : Continuous f) {M : ℝ}
    (hM : (⨆ t, |f t|) ≤ M) (u v : T) : |f u-f v| ≤ 2*M := by
  have hb := (isCompact_range hf.abs).bddAbove
  have hu := (le_ciSup hb u).trans hM
  have hv := (le_ciSup hb v).trans hM
  exact (abs_sub _ _).trans (by linarith)

/-- Lemma 2.9, finite-family estimate for the actual source white-noise
coarse field. The two probabilistic assumptions are precisely small fine
failure probability and transfer under a bounded deleted-field oscillation.
Local conditional randomness is allowed by `E24PermittedLabels`. Covariance,
mean, continuity, and label independence are proved here, rather than assumed.
Parameters θ and M are selected before the number, radii, centers and cutoffs. -/
theorem e24_source_density {d : ℕ} {Ω Θ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : WN d → Ω → ℝ)
    (hW : HigherDimLFPP.IsWhiteNoise P W) (K : NoiseKernel d) (γ : Scale)
    {R : ℝ} (hR : 0 ≤ R) (U : Set (Rd d)) (δ : ℝ)
    (Cutoff : Scale → Type*) (mollifier : ∀ r, Cutoff r → ProbabilityMeasure (Rd d))
    (G : ∀ r, Cutoff r → Rd d → Rd d → Ω → ℝ)
    (hG : ∀ r η z, E24IsCoarseIncrement P W K (e24SplitScale γ r) (mollifier r η) z (G r η z))
    (bad : Θ → ∀ r, Cutoff r → Rd d → Set Ω)
    (full : Θ → ℝ → ∀ r, Cutoff r → Rd d → Set Ω)
    (hquant : ∀ p : ℝ, 0<p → ∃ θ, ∀ r μ z, P.real (bad θ r μ z) ≤ p)
    (htransfer : ∀ θ M r μ z ω, ω ∉ bad θ r μ z →
      (∀ u v : Osc.box (0 : Rd d) R,
        |G r μ z (z+r.1 • (u : Rd d)) ω-G r μ z (z+r.1 • (v : Rd d)) ω| ≤ M) →
      ω ∈ full θ M r μ z)
    (B : ℝ) :
    ∃ θ M, 0<M ∧ ∀ {N : ℕ} (r : Fin N → Scale) (z : Fin N → Rd d)
      (μ : ∀ i, Cutoff (r i)),
      (∀ i j, i<j → (r j).1 ≤ (1/2:ℝ)^(j.val-i.val)*(r i).1) →
      Pairwise (fun i j => Disjoint (e24Footprint U δ (z i) (r i))
        (e24Footprint U δ (z j) (r j))) →
      E24PermittedLabels P W (fun i => e24Footprint U δ (z i) (r i))
        (fun i => e24SplitScale γ (r i)) (fun i => bad θ (r i) (μ i) (z i)) →
      P.real {ω | ((Finset.univ.filter (fun i => ω ∈ full θ M (r i) (μ i) (z i))).card : ℝ) <
        (N : ℝ)/2} ≤ 2*Real.exp (-B*N) := by
  obtain ⟨C,hC,hmean⟩ := e24_coarse_uniform_mean K γ hR
  obtain ⟨A,hA,hcov⟩ := e24_actual_covariance_decay K γ hR
  let B' := max B 0
  have hB' : 0 ≤ B' := le_max_right _ _
  obtain ⟨θ,hθ⟩ := hquant (Real.exp (-4*(B'+1))) (Real.exp_pos _)
  let M := 4*(C+Real.sqrt (2*(4*A)*(B'+1)))
  have hM : 0<M := by dsimp [M]; positivity
  refine ⟨θ,2*M,by positivity,?_⟩
  intro N r z μ hdec hS hperm
  let T := Osc.box (0 : Rd d) R
  have : Nonempty T := ⟨⟨0,by simpa [T,Osc.box] using fun _ : Fin d => hR⟩⟩
  have : CompactSpace T := isCompact_iff_compactSpace.mp (Osc.isCompact_box 0 R)
  let Y : Fin N × T → Ω → ℝ := fun p ω =>
    G (r p.1) (μ p.1) (z p.1) (z p.1+(r p.1).1 • (p.2 : Rd d)) ω
  let X : Fin N × (T ⊕ T) → Ω → ℝ := fun p ω => e24Signed (fun t => Y (p.1,t) ω) p.2
  have hY : IsGaussianProcess Y P :=
    (e24_coarse_joint_gaussian hW K (fun i => e24SplitScale γ (r i)) (fun i => mollifier (r i) (μ i)) z
      (fun i => G (r i) (μ i) (z i)) (fun i => hG _ _ _)).comp_right
        (fun p : Fin N × T => (p.1,z p.1+(r p.1).1 • (p.2 : Rd d)))
  have hYc (i : Fin N) (ω : Ω) : Continuous (fun t : T => Y (i,t) ω) :=
    ((hG (r i) (μ i) (z i)).1 ω).comp
      ((continuous_const : Continuous (fun _ : T => z i)).add
        (continuous_subtype_val.const_smul (r i).1))
  have he (i : Fin N) (ω : Ω) : (⨆ t, X (i,t) ω) = ⨆ t : T, |Y (i,t) ω| :=
    e24_signed_sup _ (hYc i ω)
  have h0 (i : Fin N) (t : T ⊕ T) : ∫ ω, X (i,t) ω ∂P = 0 := by
    have hz (u : T) : ∫ ω, Y (i,u) ω ∂P = 0 :=
      (integral_congr_ae ((hG _ _ _).2.2.2 _)).trans (hW.integral_eq_zero _)
    cases t with
    | inl u => exact hz u
    | inr u => simpa [X,e24Signed,integral_neg] using congrArg Neg.neg (hz u)
  have hI (i : Fin N) : Integrable (fun ω => ⨆ t, X (i,t) ω) P := by
    simp_rw [he]
    exact (hmean P W hW (r i) (mollifier (r i) (μ i)) (z i) _ (hG _ _ _)).1
  have hm (i : Fin N) : ∫ ω, (⨆ t, X (i,t) ω) ∂P ≤ C := by
    simp_rw [he]
    exact (hmean P W hW (r i) (mollifier (r i) (μ i)) (z i) _ (hG _ _ _)).2
  have hn (i : Fin N) (ω : Ω) : 0 ≤ ⨆ t, X (i,t) ω := by
    rw [he]
    exact (abs_nonneg _).trans (le_ciSup (isCompact_range (hYc i ω).abs).bddAbove
      (Classical.choice inferInstance))
  have hc (i j : Fin N) (u v : T ⊕ T) :
      cov[X (i,u),X (j,v);P] ≤ A*(1/2:ℝ)^Nat.dist i.val j.val := by
    have hh (u v : T) := hcov P W hW r z (fun i => mollifier (r i) (μ i)) (fun i => G (r i) (μ i) (z i))
      (fun i => hG _ _ _) hdec i j u v
    have habs : |cov[X (i,u),X (j,v);P]| ≤ A*(1/2:ℝ)^Nat.dist i.val j.val := by
      cases u <;> cases v <;>
        simpa [X,Y,e24Signed,covariance_neg_left,covariance_neg_right] using hh _ _
    exact (le_abs_self _).trans habs
  have ht := e24_annular_density P X (e24_signed_gaussian hY) h0
    (fun i ω => e24_signed_continuous (hYc i ω)) hI hn hC.le
    (by positivity : 0<4*A) hB' hm (fun i j => A*(1/2:ℝ)^Nat.dist i.val j.val) hc
    (fun i => e24_half_distance_fin_row i hA.le)
    (fun i => bad θ (r i) (μ i) (z i)) (fun i => full θ (2*M) (r i) (μ i) (z i))
    (e24_permitted_labels_independent hW _ _ hS _ hperm) (fun i => hθ _ _ _)
    (fun i ω hb hs => htransfer θ (2*M) _ _ _ ω hb
      (fun u v => e24_oscillation_of_sup (hYc i ω) (by simpa only [← he] using hs) u v))
  simp only [Fintype.card_fin] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (by simpa only [neg_mul] using (neg_le_neg
      (mul_le_mul_of_nonneg_right (le_max_left B 0) (Nat.cast_nonneg N))))) (by norm_num))

end PositiveQMetric
