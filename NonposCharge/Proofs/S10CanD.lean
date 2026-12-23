import NonposCharge.Proofs.S10CanC

/-!
# Proposition 10.5 (`prop:canonsystem`): the parts

`EpiLim D_k D` is what remains of "`(d_{t_k}^F)_F → (M^F)_F` and `D = inf_F M^F`" for deterministic arguments. `GRec η_k η` are the recovery sequences for the functions `g_ℓ` of (9.3).
The parts of the proof are the propositions
* `PartKey`: limits in law, together with functions of the noise, as a statement on sequences of outcomes;
* `PartScaling`: (S3); `PartLocal`: (S4);
* `PartCert`: certificates with margins pass to the limit (deterministic);
* `PartShell`: the inequality `lim D(∂C_{1-ε},∂C_{2+ε}) ≤ 𝖳_D`, in the form in which it is used (deterministic).
`S10CanG` derives the proposition from them.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S10Can
open S10Loc S10Lim

variable {d : ℕ}

/-- Convergence of metrics as in Theorem 10.1: `up` bounds the internal metrics of the limit on compact connected sets
(a bound for infinitely many `k` is enough, so it can be used along subsequences), `lo` gives recovery sequences. -/
structure EpiLim (D : ℕ → ExtMetric (Space d)) (E : ExtMetric (Space d)) : Prop where
  up : ∀ V : Set (Space d), IsCompact V → IsConnected V → ∀ (x y : ℕ → Space d) (x₀ y₀ : Space d) (c : ℕ → ℝ≥0∞) (c₀ : ℝ≥0∞),
    Tendsto x atTop (𝓝 x₀) → Tendsto y atTop (𝓝 y₀) → Tendsto c atTop (𝓝 c₀) → (∃ᶠ k in atTop, intDist (D k) V (x k) (y k) ≤ c k) →
      intDist E V x₀ y₀ ≤ c₀
  lo : ∀ (x₀ y₀ : Space d) (c : ℝ≥0∞), E (x₀, y₀) < c → ∃ x y : ℕ → Space d, Tendsto x atTop (𝓝 x₀) ∧ Tendsto y atTop (𝓝 y₀) ∧
    ∀ᶠ k in atTop, D k (x k, y k) < c

/-- Recovery for `g_0[η_k] → g_0[η]`. As `g_0 - g_ℓ` is a finite sum of continuous functions which converge locally uniformly, the same points can be used for all `g_ℓ`. -/
def GRec (ξ q : ℝ) (η : ℕ → ℕ → Space d → ℝ) (η₀ : ℕ → Space d → ℝ) : Prop :=
  ∀ (x : Space d) (c : ℝ≥0∞), gFun ξ q η₀ ⊤ 0 x < c → ∀ r : ℝ, 0 < r → ∀ᶠ k in atTop, ∃ y ∈ cbox x r, gFun ξ q (η k) ⊤ 0 y < c

/-- **Part `PartKey`.** The limit law `P_ω`, `ω = lim ω^{t_n,s_n}`: let `Ψ` be a Borel function of the noise with values in a Polish space and `G_n` events with `P(G_nᶜ) ≤ ε` for infinitely many `n`. If `Q(Ψ(w),D,E)` holds
whenever there are outcomes `o_k ∈ G_{n_k}` with `Ψ(W(o_k)) → Ψ(w)`, `d_{t_{n_k}}(o_k) → D`, `d_{s_{n_k}}(o_k) → E`, then `P_ω[¬ Q(Ψ(W),D,E)] ≤ ε`. `Q` need not be measurable. -/
def PartKey.{u} [NeZero d] (K : NoiseKernel d) (ξ : ℝ) : Prop :=
  3 ≤ d → 0 < ξ → charge K ξ ≤ 0 →
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ω : S.limitSet ξ) (t s : ℕ → ℝ≥0), Tendsto t atTop atTop → Tendsto s atTop atTop →
    Tendsto (fun n => S.env ξ (t n) (s n)) atTop (𝓝 ω.1) →
    ∀ {Z : Type} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z] (Ψ : Noise d → Z), Measurable Ψ →
    ∀ (ε : ℝ≥0∞) (G : ℕ → Set Ω), (∃ᶠ n in atTop, P (G n)ᶜ ≤ ε) → ∀ Q : Z → ExtMetric (Space d) → ExtMetric (Space d) → Prop,
    (∀ (n : ℕ → ℕ) (o : ℕ → Ω) (w : Noise d) (D E : ExtMetric (Space d)), Tendsto n atTop atTop → (∀ k, o k ∈ G (n k)) →
      Tendsto (fun k => Ψ fun v => S.W v (o k)) atTop (𝓝 (Ψ w)) → IsLocallyRegular D → IsLocallyRegular E →
      EpiLim (fun k => S.dMet ξ (t (n k)) (o k)) D → EpiLim (fun k => S.dMet ξ (s (n k)) (o k)) E → Q (Ψ w) D E) →
    (S.canon ξ).law ω {p | ¬ Q (Ψ p.1) p.2.1 p.2.2} ≤ ε

/-- **Part `PartScaling`**: the field (S3) for the canonical family. -/
def PartScaling.{u} [NeZero d] (K : NoiseKernel d) (ξ : ℝ) : Prop :=
  3 ≤ d → 0 < ξ → charge K ξ ≤ 0 →
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ω : S.limitSet ξ) (V : (S.canon ξ).Field K ω) (j : ℕ) (z : Space d), IsDyadic z →
    let X : Triple d → LowNoise d × ExtMetric (Space d) × ExtMetric (Space d) := fun p =>
      (zoomNoise z j p.1, zoomMet ξ ((S.canon ξ).kD j ω) (fun x => V.1.H 0 j x p) z j p.2.1,
        zoomMet ξ ((S.canon ξ).kE j ω) (fun x => V.1.H 0 j x p) z j p.2.2)
    IndepFun X (fullNoiseRestriction V.1.W (Ioi ((2 : ℝ) ^ (-(j : ℝ))) ×ˢ univ)) ((S.canon ξ).law ω) ∧
      ((S.canon ξ).law ω).map X = ((S.canon ξ).law ((S.canon ξ).shift^[j] ω)).map fun p => (lowNoise p.1, p.2)

/-- **Part `PartLocal`**: the field (S4) for the canonical family. -/
def PartLocal.{u} [NeZero d] (K : NoiseKernel d) (ξ : ℝ) : Prop :=
  3 ≤ d → 0 < ξ → charge K ξ ≤ 0 →
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ω : S.limitSet ξ) (V : (S.canon ξ).Field K ω) (R : ℝ), IsKernelRadius K R →
    ∀ (m : ℕ) (U : Fin m → Set (Space d)) (j : Fin m → ℕ), (∀ i, IsOpen (U i) ∧ Bornology.IsBounded (U i)) →
    Pairwise (fun i i' => Disjoint (noiseBox (U i) (R * (2 : ℝ) ^ (-(j i : ℝ))) 0 ((2 : ℝ) ^ (-(j i : ℝ))))
      (noiseBox (U i') (R * (2 : ℝ) ^ (-(j i' : ℝ))) 0 ((2 : ℝ) ^ (-(j i' : ℝ))))) →
    iIndep (fun o : Option (Fin m) => o.elim
      (noiseBlockSigma ((S.canon ξ).law ω) V.1.W ((Ioi (0 : ℝ) ×ˢ univ) \
        ⋃ i, noiseBox (U i) (R * (2 : ℝ) ^ (-(j i : ℝ))) 0 ((2 : ℝ) ^ (-(j i : ℝ)))))
      fun i => noiseBlockSigma ((S.canon ξ).law ω) V.1.W (noiseBox (U i) (R * (2 : ℝ) ^ (-(j i : ℝ))) 0 ((2 : ℝ) ^ (-(j i : ℝ)))) ⊔
        ⨆ (F : Polycube d) (_ : (F : Set (Space d)) ⊆ U i),
          MeasurableSpace.comap (fun p => (weylMet p.2.1 fun x => Real.exp (-ξ * V.1.H 0 (j i) x p)).fam F) inferInstance ⊔
          MeasurableSpace.comap (fun p => (weylMet p.2.2 fun x => Real.exp (-ξ * V.1.H 0 (j i) x p)).fam F) inferInstance)
      ((S.canon ξ).law ω)

/-- **Part `PartCert`** (deterministic, text: Step 2, (C1)-(C5)). The certificates with margins at the label `(0,b)` for `(d_k,d_k)` and for `(e_k,e_k)`, up to levels `n_k → ∞`, pass to the limit. -/
def PartCert (d : ℕ) (ξ : ℝ) : Prop :=
  3 ≤ d → 0 < ξ →
  ∀ (q : ℝ) (L b : ℕ) (κ κ' : ℕ → ℕ → PosReal) (κ₀ κ₀' : ℕ → PosReal) (f : ℕ → ℕ → C(Space d, ℝ)) (f₀ : ℕ → C(Space d, ℝ))
    (D E : ℕ → ExtMetric (Space d)) (D₀ E₀ : ExtMetric (Space d)) (n n' : ℕ → ℕ),
    Tendsto (fun k => κ k b) atTop (𝓝 (κ₀ b)) → Tendsto (fun k => κ' k b) atTop (𝓝 (κ₀' b)) → (∀ i, Tendsto (fun k => f k i) atTop (𝓝 (f₀ i))) →
    GRec ξ q (fun k => labelEta (fun i => f k i) 0 b) (labelEta (fun i => f₀ i) 0 b) →
    (∀ k, IsLocallyRegular (D k)) → (∀ k, IsLocallyRegular (E k)) → IsLocallyRegular D₀ → IsLocallyRegular E₀ → EpiLim D D₀ → EpiLim E E₀ →
    Tendsto n atTop atTop → Tendsto n' atTop atTop →
    (∀ k, LabelCertifiedM ξ q (κ k) (κ k) (fun i => f k i) (D k) (D k) L (n k) 0 b) →
    (∀ k, LabelCertifiedM ξ q (κ' k) (κ' k) (fun i => f k i) (E k) (E k) L (n' k) 0 b) →
    LabelCertified ξ q κ₀ κ₀' (fun i => f₀ i) D₀ E₀ L ⊤ 0 b

/-- **Part `PartShell`** (deterministic, text: Step 3, the proof of (b)). If `D_k → D` and every point of `C_2` is in infinitely many certified labels for `(D,D)`, then `𝖳_D ≥ c` as soon as `𝖳_{D_k} ≥ c` for all `k`. -/
def PartShell (d : ℕ) (ξ : ℝ) : Prop :=
  3 ≤ d → 0 < ξ →
  ∀ (q : ℝ) (L : ℕ) (κ : ℕ → PosReal) (f : ℕ → C(Space d, ℝ)) (D : ℕ → ExtMetric (Space d)) (D₀ : ExtMetric (Space d)) (c : ℝ≥0∞),
    (∀ k, IsLocallyRegular (D k)) → IsLocallyRegular D₀ → EpiLim D D₀ →
    (∀ x ∈ cbox (0 : Space d) 2, ∃ᶠ j : ℕ in atTop, LabelCertified ξ q κ κ (fun i => f i) D₀ D₀ L ⊤ (centerAt j x) j) →
    (∀ k, c ≤ shellDist (D k)) → c ≤ shellDist D₀

/-! ### Fields as functions of the noise -/

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

/-- Two setups whose noises correspond have the same fields almost surely. -/
theorem ae_levels {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} (S₁ : Setup K P₁) (S₂ : Setup K P₂)
    {e : Ω₁ → Ω₂} (he : AEMeasurable e P₁) (hP : P₁.map e = P₂) (hW : ∀ v ω, S₂.W v (e ω) = S₁.W v ω) :
    ∀ᵐ ω ∂P₁, ∀ i : ℕ, S₁.sharp i ω = S₂.sharp i (e ω) := by
  subst hP
  have h1 : ∀ᵐ ω ∂P₁, ∀ (i n : ℕ), S₁.H 0 ((i : ℝ≥0) : ℝ) (denseSeq (Space d) n) ω = S₂.H 0 ((i : ℝ≥0) : ℝ) (denseSeq (Space d) n) (e ω) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun n => ?_
    have h2 := (S₂.band_le (NNReal.coe_nonneg (i : ℝ≥0))).ae_eq (denseSeq (Space d) n)
    filter_upwards [(S₁.band_le (NNReal.coe_nonneg (i : ℝ≥0))).ae_eq (denseSeq (Space d) n), ae_of_ae_map he h2] with ω h3 h4
    rw [h3, h4, hW]
  filter_upwards [h1] with ω h i
  refine ContinuousMap.coe_injective (Continuous.ext_on (denseRange_denseSeq (Space d)) (S₁.sharp i ω).continuous (S₂.sharp i (e ω)).continuous ?_)
  rintro _ ⟨n, rfl⟩
  exact h i n

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem noiseLaw_isWhiteNoise (S : Setup K P) : IsWhiteNoise (noiseLaw S) fun v (w : Noise d) => w v := by
  refine ⟨fun f => measurable_pi_apply f, fun {ι} _ f c => ?_⟩
  have hs : Measurable fun w : Noise d => ∑ i, c i * w (f i) := Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply (f i))
  refine ⟨hs.aemeasurable, ?_⟩
  rw [noiseLaw, Measure.map_map hs (measurable_noise S)]
  exact (S.whiteNoise.hasLaw f c).map_eq

/-- The setup on the space of noises. -/
def setup₀ (S : Setup K P) : Setup K (noiseLaw S) := (Setup.exists_setup (noiseLaw_isWhiteNoise S) K).choose

theorem setup₀_W (S : Setup K P) : (setup₀ S).W = fun v w => w v := (Setup.exists_setup (noiseLaw_isWhiteNoise S) K).choose_spec

/-- The fields `H_i`, `i ∈ ℕ₀`, as functions of the noise. -/
def lev (S : Setup K P) (w : Noise d) (i : ℕ) : C(Space d, ℝ) := (setup₀ S).sharp i w

theorem measurable_lev (S : Setup K P) : Measurable (lev S) := measurable_pi_iff.2 fun i => (setup₀ S).measurable_sharp i

theorem ae_lev (S : Setup K P) : ∀ᵐ o ∂P, S.levels o = fun i => (lev S (fun v => S.W v o) i : Space d → ℝ) := by
  filter_upwards [ae_levels S (setup₀ S) (measurable_noise S).aemeasurable rfl fun v ω => by rw [setup₀_W]] with o h
  funext i x
  exact congrArg (fun g : C(Space d, ℝ) => g x) (h i)

theorem canon_fst (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (S : Setup K P) (ω : S.limitSet ξ) : ((S.canon ξ).law ω).map Prod.fst = noiseLaw S := by
  change ((ω.1.2.2 0).toMeasure.map _).map Prod.fst = _
  rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (aemeasurable_canon hd hξ hq S ω.2)]
  exact snd_mem_of_mem_limitSet S hξ.le ω.2 0

theorem ae_lev_field (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (S : Setup K P) (ω : S.limitSet ξ) (V : (S.canon ξ).Field K ω) :
    ∀ᵐ p ∂(S.canon ξ).law ω, V.1.levels p = fun i => (lev S p.1 i : Space d → ℝ) := by
  filter_upwards [ae_levels V.1 (setup₀ S) measurable_fst.aemeasurable (canon_fst hd hξ hq S ω) fun v p => by rw [setup₀_W, V.2]] with p h
  funext i x
  exact congrArg (fun g : C(Space d, ℝ) => g x) (h i)

end NonposCharge.Proofs.S10Can
