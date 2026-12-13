import SmallParameterAllDim.Conformal.SmallScale.CoreTools
import SmallParameterAllDim.Conformal.LawInvariance
import SmallGammaGeodesics.CC.LawEqCont

/-!
# The one-sided near-similarity comparison along a sequence (packet C9; [C] Prop 3.4, p. 9)

Let `ϕ_n` be Möbius neighbourhood maps on a fixed bounded open `A` (`IsMobNbhd (ϕ n) (σ n) (W n) A`) converging uniformly
on `A` to a similarity `S = λ•O` with scales `σ_n → λ`, let `B` be open with `closure B ⊆ A` and `S(closure B) ⊆ ϕ_n(A)`
for all `n`, and let `(h_n, h̄_n, f_n)` be couplings for `ϕ_n` (on any probability spaces, `h_n` normalized). Then for a
compact `K ⊆ B` and `δ > 0` (`core_seq`):

  `P_n(∃ u, v ∈ K : D^{ϕ_n}(u, v; A) > D_{h_n}(u, v; B) + δ) → 0`.

**Proof** (a fixed-domain form of [C]'s argument which needs neither one probability space nor [C] Lemma 3.3):
all comparisons are made on the fixed image domain `T = S(B)`.
1. `D^{ϕ_n}(u, v; A) = D_{h̄+f}(ϕ_n u, ϕ_n v; ϕ_n(A)) ≤ D_{h̄+f}(ϕ_n u, ϕ_n v; T)` (internal metrics decrease with the
   domain).
2. *Drift.* `G_n = h̄_n + f_n + q_n` with `q_n = Q log σ_n∘ψ_n` on `S(closure B)` (Tietze, `exists_drift`) pairs as
   `⟨G_n, g⟩ = ⟨h_n, τ_n g⟩` on `T` (`IsMobCoupling.addFun_drift_apply`); since `q_n → Q log λ` uniformly, Weyl scaling
   gives `D_{h̄+f}(·,·;T) ≤ λ^{−ξQ} e^{|ξ| ε_n} D_{G_n}(·,·;T)`.
3. *Recentring.* `G'_n = G_n − ⟨G_n, ρ⟩` and `G''_n = ĥ_n − ⟨ĥ_n, ρ⟩` for the similarity field `ĥ_n = h_n∘S⁻¹`
   (`simInvField`); their coordinates `Y_n k = ⟨h_n, τ_n e⁰_k⟩`, `Y'_n k = ⟨h_n, τ_S e⁰_k⟩` (`e⁰_k` the recentred
   `pairJ T` test functions) have one law `μ` (C3 `map_mobPull_eq_family`, HDM `map_pairProc_eq`), and `Y_n k − Y'_n k → 0`
   in probability (`mobPull_sub_simPull`, `tendsto_prob_pairing'`).
4. *One functional.* Universal locality (PR-C7) gives one `F` with `D_{G'_n}(·,·;T) = F(G'_n|_T)` and
   `D_{G''_n}(·,·;T) = F(G''_n|_T)` a.s.; in coordinates `dd y = F(pairJInv T (y∘s⁻¹))`.
5. *LawEqCont* (SGG `lawEqCont_restrictPair`) for the bounded transform `thetaD dd` restricted to a compact
   neighbourhood `K₁ = S(cthickening r K)` of `S(K)`: the two restricted functionals are close in probability. Three
   fixed-law events (law `μ`, or `normLGFLaw d`) have small probability: oscillation of `θ ∘ D_{G''_n}` at small distance
   (`modSet`), a value of `θ ∘ D_{G''_n}` in `(1 − κ, 1)` (`nearOneSet`; null intersection by
   `exists_thetaE_internal_le`), and a large `⟨h_n, τ_S ρ⟩`.
6. *Back.* `D_{ĥ_n}(S u, S v; T) = λ^{ξQ} D_{h_n}(u, v; B)` (similarity covariance with rotation part,
   `ae_internal_simInvField`), and the deterministic `core_pointwise`, `core_real` conclude.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace SmallParameterAllDim.Mob

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open SmallGammaGeodesics.CC (restrictPair lawEqCont_restrictPair measurable_restrictPair)

variable {d : ℕ}

/-- `tendsto_prob_pairing` with the smallness of the test functions in `ε`-form. -/
theorem tendsto_prob_pairing' (hd : 1 ≤ d) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {h : ∀ n, Ω n → DistRd d} (hh : ∀ n, IsWholeSpaceLGF (h n) (P n))
    {R : ℝ} {φ : ℕ → TestRd d} (hφ0 : ∀ n, ∫ x, φ n x = 0) (hsupp : ∀ n x, R < ‖x‖ → φ n x = 0)
    (hsmall : ∀ ε' > 0, ∀ᶠ n in atTop, ∀ x, |φ n x| ≤ ε') {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P n {ω | ε ≤ |h n ω (φ n)|}) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := abs_logCovRd_le_sq hd R
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨a, ha0, haη⟩ := exists_between hη
  have hat : a ≠ ⊤ := ne_top_of_lt haη
  have har : 0 < a.toReal := ENNReal.toReal_pos ha0.ne' hat
  set ε' : ℝ := Real.sqrt (a.toReal * ε ^ 2 / (C + 1)) with hε'def
  have hε' : 0 < ε' := Real.sqrt_pos.2 (by positivity)
  have hε'2 : ε' ^ 2 = a.toReal * ε ^ 2 / (C + 1) := Real.sq_sqrt (by positivity)
  filter_upwards [hsmall ε' hε'] with n hn
  refine (prob_le_logCovRd (hh n) ⟨φ n, hφ0 n⟩ hε).trans ?_
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (le_of_eq_of_le (ENNReal.ofReal_toReal hat) haη.le)
  have h1 := hC (φ n) ε' (φ n).continuous.measurable
    ((φ n).continuous.integrable_of_hasCompactSupport (φ n).hasCompactSupport) hε'.le hn (hsupp n)
  have h2 : logCovRd (φ n : Rd d → ℝ) (φ n) ≤ C * ε' ^ 2 := (le_abs_self _).trans h1
  rw [div_le_iff₀ (by positivity)]
  calc logCovRd (φ n : Rd d → ℝ) (φ n) ≤ C * ε' ^ 2 := h2
    _ = C * (a.toReal * ε ^ 2 / (C + 1)) := by rw [hε'2]
    _ ≤ a.toReal * ε ^ 2 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [mul_pos har (pow_pos hε 2)]

variable {ξ Q : ℝ} {D : DistRd d → ContMetric d}

set_option maxHeartbeats 1000000 in
/-- **[C] Prop 3.4, one-sided, along a sequence of maps** (with the cover `S(closure B) ⊆ ϕ_n(A)` for every `n`). -/
theorem core_seq (hd : 2 ≤ d) (hD : IsStrongExpMetric d ξ Q D) (hsim : SimCovRd d ξ Q D) {lam : ℝ}
    (hlam : 0 < lam) (O : Rd d ≃ₗᵢ[ℝ] Rd d) {A B K : Set (Rd d)} (hA : IsOpen A)
    (hAb : Bornology.IsBounded A) (hB : IsOpen B) (hBA : closure B ⊆ A) (hK : IsCompact K) (hKB : K ⊆ B)
    {ϕ : ℕ → Rd d → Rd d} {σ : ℕ → Rd d → ℝ} {W : ℕ → Set (Rd d)} (hϕ : ∀ n, IsMobNbhd (ϕ n) (σ n) (W n) A)
    (hconv : TendstoUniformlyOn ϕ (simS lam O) atTop A) (hσ : TendstoUniformlyOn σ (fun _ => lam) atTop A)
    (hcov : ∀ n, simS lam O '' closure B ⊆ ϕ n '' A)
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {h hbar : ∀ n, Ω n → DistRd d} {f : ∀ n, Ω n → C(Rd d, ℝ)} (hh : ∀ n, IsNormalizedLGF (h n) (P n))
    (hhb : ∀ n, IsWholeSpaceLGF (hbar n) (P n)) (hf : ∀ n, Measurable (f n))
    (hc : ∀ n, ∀ᵐ ω ∂(P n), IsMobCoupling Q (ϕ n) (σ n) (W n) A (h n ω) (hbar n ω) (f n ω))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => P n {ω | ¬ ∀ u ∈ K, ∀ v ∈ K,
      mobMetric D (ϕ n) A (hbar n ω) (f n ω) u v ≤ (D (h n ω)).internal B u v + ENNReal.ofReal δ})
      atTop (𝓝 0) := by
  -- the trivial case `K = ∅`
  rcases K.eq_empty_or_nonempty with hK0 | ⟨u₀, hu₀⟩
  · subst hK0
    simp
  have hlam0 : lam ≠ 0 := hlam.ne'
  have hKA : K ⊆ A := hKB.trans (subset_closure.trans hBA)
  ------------------------------------------------------------------ geometry
  have hSimg : ∀ U : Set (Rd d), simS lam O '' U = simSInv lam O ⁻¹' U := fun U =>
    congrFun (image_eq_preimage_of_inverse (simSInv_simS hlam0 O) (simS_simSInv hlam0 O)) U
  obtain ⟨T, hTdef⟩ : ∃ T : Set (Rd d), T = simS lam O '' B := ⟨_, rfl⟩
  have hTo : IsOpen T := by rw [hTdef, hSimg]; exact hB.preimage (continuous_simSInv lam O)
  let TO : TopologicalSpace.Opens (Rd d) := ⟨T, hTo⟩
  have hclB : IsCompact (closure B) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure (hAb.subset hBA)
  obtain ⟨Cs, hCsdef⟩ : ∃ Cs : Set (Rd d), Cs = simS lam O '' closure B := ⟨_, rfl⟩
  have hCs : IsCompact Cs := hCsdef ▸ hclB.image (continuous_simS lam O)
  have hTCs : T ⊆ Cs := by rw [hTdef, hCsdef]; exact image_mono subset_closure
  have hCsA : ∀ n, Cs ⊆ ϕ n '' A := fun n => hCsdef ▸ hcov n
  obtain ⟨r, hr, hrB⟩ := hK.exists_cthickening_subset_open hB hKB
  obtain ⟨K₁, hK₁def⟩ : ∃ K₁ : Set (Rd d), K₁ = simS lam O '' cthickening r K := ⟨_, rfl⟩
  have hK₁c : IsCompact K₁ := hK₁def ▸ hK.cthickening.image (continuous_simS lam O)
  have : CompactSpace K₁ := isCompact_iff_compactSpace.1 hK₁c
  have hK₁T : K₁ ⊆ T := by rw [hK₁def, hTdef]; exact image_mono hrB
  obtain ⟨R, hR⟩ : ∃ R, A ⊆ closedBall (0 : Rd d) R := hAb.subset_closedBall 0
  have hTne : T.Nonempty := ⟨simS lam O u₀, hTdef ▸ mem_image_of_mem _ (hKB hu₀)⟩
  obtain ⟨ρ, hρT, hρ1⟩ := exists_testRd_integral_eq_one hTo hTne
  ------------------------------------------------------------------ coordinates
  obtain ⟨s, hs⟩ := exists_surjective_nat CoordJ
  obtain ⟨e0, he0def⟩ : ∃ e0 : ℕ → TestRd d,
      e0 = fun k => combRd TO (s k) - (∫ x, combRd TO (s k) x) • ρ := ⟨_, rfl⟩
  have he0T : ∀ k, tsupport (e0 k : Rd d → ℝ) ⊆ T := fun k => by
    have e : ((e0 k : TestRd d) : Rd d → ℝ) =
        (combRd TO (s k) : Rd d → ℝ) - (∫ x, combRd TO (s k) x) • (ρ : Rd d → ℝ) := by rw [he0def]; rfl
    rw [e]
    exact (tsupport_sub_smul_subsetRd _ _ _).trans (union_subset (tsupport_combRd_subset TO (s k)) hρT)
  have he0int : ∀ k, ∫ x, e0 k x = 0 := fun k => by rw [he0def]; exact integral_sub_smul_eq_zero hρ1 _
  have hsuppW : ∀ n (g : TestRd d), tsupport (g : Rd d → ℝ) ⊆ T → tsupport (g : Rd d → ℝ) ⊆ ϕ n '' W n :=
    fun n g hg => (hg.trans hTCs).trans ((hCsA n).trans (hϕ n).image_subset)
  ------------------------------------------------------------------ left inverses, drifts, pullbacks
  choose ψ hψ using fun n => (hϕ n).exists_leftInverse
  choose q hq using fun n => exists_drift (hϕ n) (hψ n) hCs.isClosed (hCsA n) Q
  choose τe hτe using fun n k => exists_mobPull_of_subset (hϕ n) (e0 k) (hsuppW n _ (he0T k))
  choose τρ hτρ using fun n => exists_mobPull_of_subset (hϕ n) ρ (hsuppW n _ hρT)
  ------------------------------------------------------------------ fields
  obtain ⟨G, hGdef⟩ : ∃ G : ∀ n, Ω n → DistRd d, G = fun n ω => addFun (addFun (hbar n ω) (f n ω)) (q n) :=
    ⟨_, rfl⟩
  have hG : ∀ n, IsLGFPlusCont (G n) (P n) := fun n => by
    rw [hGdef]; exact ((hhb n).isLGFPlusCont.addFun (hf n)).addFun measurable_const
  obtain ⟨G', hG'def⟩ : ∃ G' : ∀ n, Ω n → DistRd d, G' = fun n ω => recenter ρ (G n ω) := ⟨_, rfl⟩
  have hG' : ∀ n, IsLGFPlusCont (G' n) (P n) := fun n => by
    rw [hG'def]; exact (hG n).addConst ((measurable_distOn_apply ρ).comp (hG n).1).neg
  obtain ⟨hs', hs'def⟩ : ∃ hs' : ∀ n, Ω n → DistRd d, hs' = fun n ω => simInvField lam O (h n ω) := ⟨_, rfl⟩
  have hhs : ∀ n, IsWholeSpaceLGF (hs' n) (P n) := fun n => by
    rw [hs'def]; exact isWholeSpaceLGF_simInvField (hh n).1 hlam O
  obtain ⟨G'', hG''def⟩ : ∃ G'' : ∀ n, Ω n → DistRd d, G'' = fun n ω => recenter ρ (hs' n ω) := ⟨_, rfl⟩
  have hG'' : ∀ n, IsLGFPlusCont (G'' n) (P n) := fun n => by
    rw [hG''def]; exact (hhs n).isLGFPlusCont.addConst ((measurable_distOn_apply ρ).comp (hhs n).1).neg
  ------------------------------------------------------------------ one locality functional
  obtain ⟨F, hFm, hF⟩ := universalLocalityRd hD TO (ℕ × Bool) (fun i => Ω i.1) (fun i => P i.1)
    (fun i => cond i.2 (G' i.1) (G'' i.1)) (fun i => by
      rcases i with ⟨n, b⟩
      cases b
      · exact hG'' n
      · exact hG' n)
  have hF' : ∀ n, ∀ᵐ ω ∂(P n), ∀ z ∈ T, ∀ w ∈ T,
      (D (G' n ω)).internal T z w = F (restrictTo TO (G' n ω)) z w := fun n => hF (n, true)
  have hF'' : ∀ n, ∀ᵐ ω ∂(P n), ∀ z ∈ T, ∀ w ∈ T,
      (D (G'' n ω)).internal T z w = F (restrictTo TO (G'' n ω)) z w := fun n => hF (n, false)
  obtain ⟨dd, hdddef⟩ : ∃ dd : (ℕ → ℝ) → Rd d → Rd d → ℝ≥0∞,
      dd = fun y => F (pairJInv TO (fun c => y (Function.surjInv hs c))) := ⟨_, rfl⟩
  have hdd : ∀ u v, Measurable fun y => dd y u v := by
    intro u v
    rw [hdddef]
    have h1 : Measurable fun y : ℕ → ℝ => (fun c => y (Function.surjInv hs c)) :=
      measurable_pi_iff.2 fun c => measurable_pi_apply _
    exact (measurable_pi_apply v).comp ((measurable_pi_apply u).comp (hFm.comp ((measurable_pairJInv TO).comp h1)))
  have hddY : ∀ x : DistRd d, dd (fun k => x (combRd TO (s k))) = F (restrictTo TO x) := by
    intro x
    have e : (fun c => (fun k => x (combRd TO (s k))) (Function.surjInv hs c)) = pairJ TO (restrictTo TO x) := by
      funext c
      show x (combRd TO (s (Function.surjInv hs c))) = _
      rw [Function.surjInv_eq hs c]
      rfl
    rw [hdddef]
    simp only
    rw [e, pairJInv_pairJ]
  ------------------------------------------------------------------ the coordinate vectors and their law
  obtain ⟨Y, hYdef⟩ : ∃ Y : ∀ n, Ω n → ℕ → ℝ, Y = fun n ω k => h n ω (τe n k) := ⟨_, rfl⟩
  obtain ⟨Y', hY'def⟩ : ∃ Y' : ∀ n, Ω n → ℕ → ℝ, Y' = fun n ω k => h n ω (simPull lam O (e0 k)) := ⟨_, rfl⟩
  have hYm : ∀ n, Measurable (Y n) := fun n => by
    rw [hYdef]; exact measurable_pi_iff.2 fun k => (measurable_distOn_apply _).comp (hh n).1.measurable
  have hY'm : ∀ n, Measurable (Y' n) := fun n => by
    rw [hY'def]; exact measurable_pi_iff.2 fun k => (measurable_distOn_apply _).comp (hh n).1.measurable
  set μ : Measure (ℕ → ℝ) := (P 0).map (fun ω k => h 0 ω (e0 k)) with hμdef
  have hlaw0 : ∀ n, (P n).map (fun ω k => h n ω (e0 k)) = μ := by
    intro n
    let Φ : (TestRd0 d → ℝ) → (ℕ → ℝ) := fun X k => X ⟨e0 k, he0int k⟩
    have hΦ : Measurable Φ := measurable_pi_iff.2 fun k => measurable_pi_apply _
    have e1 : ∀ m, (fun ω k => h m ω (e0 k)) = Φ ∘ pairProc (h m) := fun m => rfl
    rw [hμdef, e1 n, e1 0, ← Measure.map_map hΦ (measurable_pairProc (hh n).1.measurable),
      ← Measure.map_map hΦ (measurable_pairProc (hh 0).1.measurable), (hh n).1.map_pairProc_eq (hh 0).1]
  have : IsProbabilityMeasure μ := by
    rw [hμdef]
    infer_instance
  have hlawY : ∀ n, (P n).map (Y n) = μ := fun n => by
    rw [hYdef]
    exact (map_mobPull_eq_family (hϕ n) e0 (τe n) (fun k => hsuppW n _ (he0T k)) he0int (hτe n) (hh n).1).trans
      (hlaw0 n)
  have hSuniv : simS lam O '' (univ : Set (Rd d)) = univ :=
    image_univ_of_surjective fun y => ⟨simSInv lam O y, simS_simSInv hlam0 O y⟩
  have hlawY' : ∀ n, (P n).map (Y' n) = μ := fun n => by
    rw [hY'def]
    exact (map_mobPull_eq_family (isMobNbhd_simS hlam O hA hAb) e0 (fun k => simPull lam O (e0 k))
      (fun k => by rw [hSuniv]; exact subset_univ _) he0int (fun k => isMobPull_simPull hlam0 O (e0 k))
      (hh n).1).trans (hlaw0 n)
  ------------------------------------------------------------------ closeness in probability
  have hclose : ∀ g : TestRd d, tsupport (g : Rd d → ℝ) ⊆ T → ∀ τ : ℕ → TestRd d,
      (∀ n, IsMobPull (ϕ n) (σ n) (W n) g (τ n)) → ∀ ε > 0,
      Tendsto (fun n => P n {ω | ε ≤ |h n ω (τ n) - h n ω (simPull lam O g)|}) atTop (𝓝 0) := by
    intro g hgT τ hτ ε hε
    obtain ⟨hoff, hsm⟩ := mobPull_sub_simPull hlam O (subset_closure.trans hBA) hϕ hconv hσ g
      (hTdef ▸ hgT) (fun n => (hgT.trans hTCs).trans (hCsA n)) hτ
    have hmean : ∀ n, ∫ x, (τ n - simPull lam O g) x = 0 := fun n => by
      rw [integral_sub_testRd, (hτ n).integral_eq (hϕ n) (hsuppW n g hgT), integral_simPull hlam, sub_self]
    have hsupp : ∀ n x, R < ‖x‖ → (τ n - simPull lam O g) x = 0 := fun n x hx => by
      refine hoff n x fun hxA => ?_
      have := hR hxA
      rw [mem_closedBall, dist_zero_right] at this
      linarith
    refine (tendsto_prob_pairing' (by omega) (fun n => (hh n).1) hmean hsupp (fun ε' hε' => ?_) hε).congr
      fun n => ?_
    · filter_upwards [hsm ε' hε'] with n hn x
      exact hn x
    · congr 1
      ext ω
      simp only [mem_ofPred_eq, map_sub]
  have hYclose : ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P n {ω | ε ≤ |Y n ω k - Y' n ω k|}) atTop (𝓝 0) := fun k ε hε => by
    rw [hYdef, hY'def]
    exact hclose (e0 k) (he0T k) (fun n => τe n k) (fun n => hτe n k) ε hε
  have hΔ : ∀ Δ₀ : ℝ, 0 < Δ₀ → Tendsto (fun n => P n {ω | Δ₀ ≤
      dist (restrictPair (thetaD dd) K₁ (Y n ω)) (restrictPair (thetaD dd) K₁ (Y' n ω))}) atTop (𝓝 0) :=
    fun Δ₀ hΔ₀ => lawEqCont_restrictPair (measurable_thetaD hdd) K₁ μ Ω P Y Y' hYm hY'm hlawY hlawY' hYclose hΔ₀
  ------------------------------------------------------------------ identities on the coupling event
  have hidY : ∀ n, ∀ᵐ ω ∂(P n), (fun k => G' n ω (combRd TO (s k))) = Y n ω ∧ G n ω ρ = h n ω (τρ n) := by
    intro n
    filter_upwards [hc n] with ω hω
    have hcoup : ∀ (g : TestRd d), tsupport (g : Rd d → ℝ) ⊆ T → ∀ τg : TestRd d,
        IsMobPull (ϕ n) (σ n) (W n) g τg → G n ω g = h n ω τg := fun g hgT τg hτg => by
      rw [hGdef]
      exact hω.addFun_drift_apply (hϕ n) (hψ n) (hq n) (hgT.trans hTCs) ((hgT.trans hTCs).trans (hCsA n)) hτg
    refine ⟨funext fun k => ?_, hcoup ρ hρT _ (hτρ n)⟩
    rw [hG'def, hYdef]
    simp only
    rw [recenter_apply]
    have := hcoup (e0 k) (he0T k) _ (hτe n k)
    rw [he0def] at this
    exact this
  have hidY' : ∀ n ω, (fun k => G'' n ω (combRd TO (s k))) = Y' n ω ∧ hs' n ω ρ = h n ω (simPull lam O ρ) := by
    intro n ω
    refine ⟨funext fun k => ?_, ?_⟩
    · rw [hG''def, hY'def, he0def]
      simp only
      rw [recenter_apply, hs'def]
      exact simInvField_apply lam O _ _
    · rw [hs'def]
      exact simInvField_apply lam O _ _
  ------------------------------------------------------------------ the fixed-law events
  have hgood0 : ∀ᵐ ω ∂(P 0), restrictPair (thetaD dd) K₁ (Y' 0 ω) ∉
      ⋂ m : ℕ, nearOneSet (Y := K₁ × K₁) (1 / ((m : ℝ) + 1)) := by
    filter_upwards [hF'' 0, hD.length (P 0) (G'' 0) (hG'' 0)] with ω hFω hlω
    have hdy' : ∀ z ∈ T, ∀ w ∈ T, dd (Y' 0 ω) z w = (D (G'' 0 ω)).internal T z w := by
      intro z hz w hw
      rw [← (hidY' 0 ω).1, hddY]
      exact (hFω z hz w hw).symm
    exact notMem_iInter_nearOneSet (restrictPair_thetaD_good hlω hTo hK₁T hdy')
  have hRPm : Measurable (restrictPair (thetaD dd) K₁) := measurable_restrictPair (measurable_thetaD hdd)
  have hE3 : ∀ η : ℝ≥0∞, 0 < η → ∃ κ : ℝ, 0 < κ ∧
      μ (restrictPair (thetaD dd) K₁ ⁻¹' nearOneSet κ) < η := by
    intro η hη
    have hnull : μ (⋂ m : ℕ, restrictPair (thetaD dd) K₁ ⁻¹' nearOneSet (1 / ((m : ℝ) + 1))) = 0 := by
      rw [← hlawY' 0, Measure.map_apply (hY'm 0)
        (MeasurableSet.iInter fun m => hRPm (measurableSet_nearOneSet _))]
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hgood0)
      simp only [mem_preimage, mem_iInter] at hω
      simp only [mem_ofPred_eq, not_not]
      exact mem_iInter.2 hω
    obtain ⟨m, hm⟩ := exists_measure_lt_of_antitone μ (fun m => hRPm (measurableSet_nearOneSet _))
      (fun m m' hmm' => preimage_mono (nearOneSet_antitone hmm')) hnull hη
    exact ⟨1 / ((m : ℝ) + 1), by positivity, hm⟩
  have hE2 : ∀ ωm : ℝ, 0 < ωm → ∀ η : ℝ≥0∞, 0 < η → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
      μ (restrictPair (thetaD dd) K₁ ⁻¹' modSet ρ₀ ωm) < η := by
    intro ωm hωm η hη
    have hnull : μ (⋂ m : ℕ, restrictPair (thetaD dd) K₁ ⁻¹' modSet (1 / ((m : ℝ) + 1)) ωm) = 0 := by
      rw [← preimage_iInter, iInter_modSet_eq_empty hωm, preimage_empty, measure_empty]
    obtain ⟨m, hm⟩ := exists_measure_lt_of_antitone μ (fun m => hRPm (measurableSet_modSet _ _))
      (fun m m' hmm' => preimage_mono (modSet_antitone ωm hmm')) hnull hη
    exact ⟨1 / ((m : ℝ) + 1), by positivity, hm⟩
  ------------------------------------------------------------------ the estimate
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  set ε' : ℝ≥0∞ := η / 2 / 2 with hε'def
  have hε' : 0 < ε' := ENNReal.half_pos (ENNReal.half_pos hη.ne').ne'
  obtain ⟨κ, hκ, hκμ⟩ := hE3 ε' hε'
  obtain ⟨L, hL⟩ := exists_prob_lt_normalized hd (simPull lam O ρ) ξ hε'
  set Λ : ℝ := lam ^ (-(ξ * Q)) * Real.exp L with hΛdef
  have hΛ : 0 < Λ := by positivity
  set ε₁₀ : ℝ := δ / (4 * Λ) with hε₁₀def
  have hε₁₀ : 0 < ε₁₀ := by positivity
  set τ₀ : ℝ := min (Real.log 2) (Real.log (1 + δ * κ / (2 * Λ))) with hτ₀def
  have hτ₀ : 0 < τ₀ := lt_min (Real.log_pos (by norm_num)) (Real.log_pos (by
    have : 0 < δ * κ / (2 * Λ) := by positivity
    linarith))
  have hexpτ₀2 : Real.exp τ₀ ≤ 2 := by
    calc Real.exp τ₀ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (min_le_left _ _)
      _ = 2 := Real.exp_log (by norm_num)
  have hexpτ₀1 : Real.exp τ₀ - 1 ≤ δ * κ / (2 * Λ) := by
    have : Real.exp τ₀ ≤ 1 + δ * κ / (2 * Λ) := by
      calc Real.exp τ₀ ≤ Real.exp (Real.log (1 + δ * κ / (2 * Λ))) := Real.exp_le_exp.2 (min_le_right _ _)
        _ = 1 + δ * κ / (2 * Λ) := Real.exp_log (by positivity)
    linarith
  set Δ₀ : ℝ := min (κ / 4) (κ ^ 2 * ε₁₀ / 4) with hΔ₀def
  have hΔ₀ : 0 < Δ₀ := lt_min (by positivity) (by positivity)
  obtain ⟨ρ₀, hρ₀, hρ₀μ⟩ := hE2 Δ₀ hΔ₀ ε' hε'
  set τ₁ : ℝ := τ₀ / (2 * (|ξ| + 1)) with hτ₁def
  have hτ₁ : 0 < τ₁ := by positivity
  have hξτ₁ : |ξ| * (2 * τ₁) ≤ τ₀ := by
    rw [hτ₁def]
    have h1 : 0 < |ξ| + 1 := by positivity
    rw [show |ξ| * (2 * (τ₀ / (2 * (|ξ| + 1)))) = τ₀ * (|ξ| / (|ξ| + 1)) by field_simp]
    have : |ξ| / (|ξ| + 1) ≤ 1 := by rw [div_le_one h1]; linarith
    nlinarith
  -- the final constant
  have hfinal : Λ * ((Real.exp τ₀ - 1) / κ + Real.exp τ₀ * (2 * (Δ₀ + Δ₀) / κ ^ 2)) ≤ δ := by
    have h1 : (Real.exp τ₀ - 1) / κ ≤ δ / (2 * Λ) := by
      rw [div_le_iff₀ hκ]
      calc Real.exp τ₀ - 1 ≤ δ * κ / (2 * Λ) := hexpτ₀1
        _ = δ / (2 * Λ) * κ := by ring
    have h2 : 2 * (Δ₀ + Δ₀) / κ ^ 2 ≤ ε₁₀ := by
      rw [div_le_iff₀ (by positivity)]
      have : Δ₀ ≤ κ ^ 2 * ε₁₀ / 4 := min_le_right _ _
      linarith
    have h3 : Real.exp τ₀ * (2 * (Δ₀ + Δ₀) / κ ^ 2) ≤ 2 * ε₁₀ :=
      mul_le_mul hexpτ₀2 h2 (by positivity) (by norm_num)
    have h4 : Λ * (δ / (2 * Λ) + 2 * ε₁₀) = δ := by
      rw [hε₁₀def]
      field_simp
      ring
    calc Λ * ((Real.exp τ₀ - 1) / κ + Real.exp τ₀ * (2 * (Δ₀ + Δ₀) / κ ^ 2))
        ≤ Λ * (δ / (2 * Λ) + 2 * ε₁₀) := mul_le_mul_of_nonneg_left (by linarith) hΛ.le
      _ = δ := h4
  have hsmallκ : Δ₀ + Δ₀ ≤ κ / 2 := by
    have : Δ₀ ≤ κ / 4 := min_le_left _ _
    linarith
  -- deterministic eventualities
  have hD1 := Metric.tendstoUniformlyOn_iff.1 hconv (min ρ₀ (lam * r)) (lt_min hρ₀ (by positivity))
  have hD2 := eventually_abs_log_sub_le hlam hσ (τ₁ / (|Q| + 1)) (by positivity)
  -- the two events tending to `0`
  have hsum := (hΔ Δ₀ hΔ₀).add (hclose ρ hρT τρ hτρ τ₁ hτ₁)
  rw [add_zero] at hsum
  filter_upwards [hD1, hD2, ENNReal.tendsto_nhds_zero.1 hsum ε' hε'] with n hn1 hn2 hn3
  -- the a.s. inclusion of the bad event
  have hincl : {ω | ¬ ∀ u ∈ K, ∀ v ∈ K,
      mobMetric D (ϕ n) A (hbar n ω) (f n ω) u v ≤ (D (h n ω)).internal B u v + ENNReal.ofReal δ} ≤ᵐ[P n]
      ((Y' n ⁻¹' (restrictPair (thetaD dd) K₁ ⁻¹' modSet ρ₀ Δ₀) ∪
        Y' n ⁻¹' (restrictPair (thetaD dd) K₁ ⁻¹' nearOneSet κ)) ∪
        {ω | L < ξ * h n ω (simPull lam O ρ)}) ∪
        ({ω | Δ₀ ≤ dist (restrictPair (thetaD dd) K₁ (Y n ω)) (restrictPair (thetaD dd) K₁ (Y' n ω))} ∪
          {ω | τ₁ ≤ |h n ω (τρ n) - h n ω (simPull lam O ρ)|}) := by
    filter_upwards [hidY n, hF' n, hF'' n, hD.length (P n) (G' n) (hG' n), hD.length (P n) (G'' n) (hG'' n),
      hD.ae_internal_eq_weylScaleOn (hG n), hD.ae_internal_eq_weylScaleOn (hG' n),
      hD.ae_internal_eq_weylScaleOn (hG'' n), ae_internal_simInvField hD hsim (hh n).1 hlam O]
      with ω hidω hF'ω hF''ω hlω' hlω'' hwG hwG' hwG'' hsimω hbad
    by_contra hnot
    simp only [mem_union, mem_preimage, mem_ofPred_eq, not_or, not_lt, not_le] at hnot
    obtain ⟨⟨⟨hmodω, hnearω⟩, hLω⟩, hΔω, hcω⟩ := hnot
    apply hbad
    intro u hu v hv
    -- points
    have hmemK₁ : ∀ x ∈ K, ϕ n x ∈ K₁ := by
      intro x hx
      rw [hK₁def]
      refine ⟨simSInv lam O (ϕ n x), ?_, simS_simSInv hlam0 O _⟩
      refine mem_cthickening_of_dist_le _ x _ _ hx ?_
      have h1 := norm_simS_sub hlam O (simSInv lam O (ϕ n x)) x
      rw [simS_simSInv hlam0] at h1
      have h2 : ‖ϕ n x - simS lam O x‖ < lam * r := by
        have := hn1 x (hKA hx)
        rw [dist_comm, dist_eq_norm] at this
        exact this.trans_le (min_le_right _ _)
      rw [dist_eq_norm]
      by_contra hcon
      rw [not_le] at hcon
      have : lam * r < lam * ‖simSInv lam O (ϕ n x) - x‖ := mul_lt_mul_of_pos_left hcon hlam
      linarith
    have hSK₁ : ∀ x ∈ K, simS lam O x ∈ K₁ := fun x hx => by
      rw [hK₁def]; exact mem_image_of_mem _ (self_subset_cthickening K hx)
    have hd1 : ∀ x ∈ K, dist (ϕ n x) (simS lam O x) ≤ ρ₀ := fun x hx => by
      have := hn1 x (hKA hx)
      rw [dist_comm] at this
      exact this.le.trans (min_le_left _ _)
    -- the internal metrics of `G'`, `G''` are the functional
    have hdy : ∀ z ∈ T, ∀ w ∈ T, dd (Y n ω) z w = (D (G' n ω)).internal T z w := by
      intro z hz w hw
      rw [← hidω.1, hddY]
      exact (hF'ω z hz w hw).symm
    have hdy' : ∀ z ∈ T, ∀ w ∈ T, dd (Y' n ω) z w = (D (G'' n ω)).internal T z w := by
      intro z hz w hw
      rw [← (hidY' n ω).1, hddY]
      exact (hF''ω z hz w hw).symm
    -- step 1: smaller domain
    have hE1 : mobMetric D (ϕ n) A (hbar n ω) (f n ω) u v ≤
        (D (addFun (hbar n ω) (f n ω))).internal T (ϕ n u) (ϕ n v) := by
      rw [mobMetric_def]
      exact (D _).internal_anti (hTCs.trans (hCsA n)) _ _
    -- step 2: the drift
    set bq : ℝ := -(ξ * (Q * Real.log lam)) + |ξ| * τ₁ with hbqdef
    have hE2 : (D (addFun (hbar n ω) (f n ω))).internal T (ϕ n u) (ϕ n v) ≤
        ENNReal.ofReal (Real.exp bq) * (D (G n ω)).internal T (ϕ n u) (ϕ n v) := by
      have hfield : addFun (hbar n ω) (f n ω) = addFun (G n ω) (-q n) := by
        rw [hGdef]; exact (addFun_neg _ _).symm
      rw [hfield, hwG (-q n) T hTo]
      refine weylScaleOn_le_of_le fun x hx => ?_
      have hxC : x ∈ Cs := hTCs hx
      obtain ⟨a, haA, hax⟩ := hCsA n hxC
      have hψx : ψ n x = a := by rw [← hax]; exact hψ n a ((hϕ n).subset haA)
      have hqx : q n x = Q * Real.log (σ n a) := by rw [hq n x hxC, hψx]
      have hla : |Real.log (σ n a) - Real.log lam| ≤ τ₁ / (|Q| + 1) := hn2 a haA
      have hqb : |q n x - Q * Real.log lam| ≤ τ₁ := by
        rw [hqx, ← mul_sub, abs_mul]
        calc |Q| * |Real.log (σ n a) - Real.log lam| ≤ |Q| * (τ₁ / (|Q| + 1)) :=
              mul_le_mul_of_nonneg_left hla (abs_nonneg _)
          _ ≤ τ₁ := by
              rw [mul_div_assoc', div_le_iff₀ (by positivity)]
              nlinarith [abs_nonneg Q]
      have : ξ * (-q n) x = -(ξ * (Q * Real.log lam)) - ξ * (q n x - Q * Real.log lam) := by
        simp only [ContinuousMap.neg_apply]
        ring
      rw [this, hbqdef]
      have : -(ξ * (q n x - Q * Real.log lam)) ≤ |ξ| * τ₁ := by
        calc -(ξ * (q n x - Q * Real.log lam)) ≤ |ξ * (q n x - Q * Real.log lam)| := neg_le_abs _
          _ = |ξ| * |q n x - Q * Real.log lam| := abs_mul _ _
          _ ≤ |ξ| * τ₁ := mul_le_mul_of_nonneg_left hqb (abs_nonneg _)
      linarith
    -- step 3: recentring
    have hconst : ∀ (X : DistRd d) (c : ℝ),
        (∀ (g : C(Rd d, ℝ)) (U : Set (Rd d)), IsOpen U → ∀ z w : Rd d,
          (D (addFun X g)).internal U z w = weylScaleOn ξ g (D X) U z w) →
        ∀ z w, (D (addConst X c)).internal T z w = ENNReal.ofReal (Real.exp (ξ * c)) * (D X).internal T z w :=
      fun X c hw z w => by
        rw [← addFun_const, hw _ T hTo z w]
        exact weylScaleOn_of_eq_const fun _ _ => rfl
    have hE3 : (D (G n ω)).internal T (ϕ n u) (ϕ n v) =
        ENNReal.ofReal (Real.exp (ξ * h n ω (τρ n))) * (D (G' n ω)).internal T (ϕ n u) (ϕ n v) := by
      have e : G n ω = addConst (G' n ω) (G n ω ρ) := by rw [hG'def]; exact (addConst_recenterRd ρ _).symm
      rw [← hidω.2]
      conv_lhs => rw [e]
      exact hconst _ _ hwG' _ _
    -- the comparison side
    have hE4 : ENNReal.ofReal (Real.exp (ξ * h n ω (simPull lam O ρ))) *
        (D (G'' n ω)).internal T (simS lam O u) (simS lam O v) =
        ENNReal.ofReal (lam ^ (ξ * Q)) * (D (h n ω)).internal B u v := by
      have e : hs' n ω = addConst (G'' n ω) (hs' n ω ρ) := by rw [hG''def]; exact (addConst_recenterRd ρ _).symm
      have h1 := hconst (G'' n ω) (hs' n ω ρ) hwG'' (simS lam O u) (simS lam O v)
      rw [← e, (hidY' n ω).2] at h1
      rw [← h1, hs'def, hTdef]
      exact hsimω B u v
    -- the pointwise comparison
    by_cases hfin : (D (G'' n ω)).internal T (simS lam O u) (simS lam O v) = ⊤
    · have htop : (D (h n ω)).internal B u v = ⊤ := by
        have h1 : ENNReal.ofReal (lam ^ (ξ * Q)) * (D (h n ω)).internal B u v = ⊤ := by
          rw [← hE4, hfin, ENNReal.mul_top (by simp [Real.exp_pos])]
        rcases ENNReal.mul_eq_top.1 h1 with h2 | h2
        · exact h2.2
        · exact absurd h2.1 ENNReal.ofReal_ne_top
      rw [htop, top_add]
      exact le_top
    obtain ⟨hbκ, hcmp⟩ := core_pointwise hlω' hlω'' hTo hK₁T hdy hdy' hκ hΔ₀.le hΔ₀.le hsmallκ hΔω.le hmodω
      hnearω (hmemK₁ u hu) (hmemK₁ v hv) (hSK₁ u hu) (hSK₁ v hv) (hd1 u hu) (hd1 v hv) hfin
    -- real arithmetic
    set bR : ℝ := ((D (G'' n ω)).internal T (simS lam O u) (simS lam O v)).toReal with hbRdef
    have hbR0 : 0 ≤ bR := ENNReal.toReal_nonneg
    have hXb : (D (G'' n ω)).internal T (simS lam O u) (simS lam O v) = ENNReal.ofReal bR :=
      (ENNReal.ofReal_toReal hfin).symm
    set c : ℝ := h n ω (τρ n) with hcdef
    set c' : ℝ := h n ω (simPull lam O ρ) with hc'def
    have hlamp : 0 < lam ^ (ξ * Q) := Real.rpow_pos_of_pos hlam _
    have hDB : (D (h n ω)).internal B u v = ENNReal.ofReal (lam ^ (-(ξ * Q)) * Real.exp (ξ * c') * bR) := by
      have hne : (D (h n ω)).internal B u v ≠ ⊤ := by
        intro htop
        rw [htop, ENNReal.mul_top (by simp [hlamp])] at hE4
        rw [hXb, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hE4
        exact ENNReal.ofReal_ne_top hE4
      rw [hXb, ← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul hlamp.le, ENNReal.ofReal_eq_ofReal_iff (by positivity)
          (mul_nonneg hlamp.le ENNReal.toReal_nonneg)] at hE4
      rw [← ENNReal.ofReal_toReal hne]
      congr 1
      have hinv : lam ^ (-(ξ * Q)) * lam ^ (ξ * Q) = 1 := by
        rw [Real.rpow_neg hlam.le, inv_mul_cancel₀ hlamp.ne']
      calc ((D (h n ω)).internal B u v).toReal
          = lam ^ (-(ξ * Q)) * (lam ^ (ξ * Q) * ((D (h n ω)).internal B u v).toReal) := by
            rw [← mul_assoc, hinv, one_mul]
        _ = lam ^ (-(ξ * Q)) * Real.exp (ξ * c') * bR := by rw [← hE4]; ring
    -- the chain
    have hchain : mobMetric D (ϕ n) A (hbar n ω) (f n ω) u v ≤
        ENNReal.ofReal (Real.exp bq * Real.exp (ξ * c) * (bR + 2 * (Δ₀ + Δ₀) / κ ^ 2)) := by
      calc mobMetric D (ϕ n) A (hbar n ω) (f n ω) u v
          ≤ ENNReal.ofReal (Real.exp bq) * (D (G n ω)).internal T (ϕ n u) (ϕ n v) := hE1.trans hE2
        _ = ENNReal.ofReal (Real.exp bq) * (ENNReal.ofReal (Real.exp (ξ * c)) *
              (D (G' n ω)).internal T (ϕ n u) (ϕ n v)) := by rw [hE3]
        _ ≤ ENNReal.ofReal (Real.exp bq) * (ENNReal.ofReal (Real.exp (ξ * c)) *
              (ENNReal.ofReal bR + ENNReal.ofReal (2 * (Δ₀ + Δ₀) / κ ^ 2))) := by
            gcongr
            rw [← hXb]
            exact hcmp
        _ = ENNReal.ofReal (Real.exp bq * Real.exp (ξ * c) * (bR + 2 * (Δ₀ + Δ₀) / κ ^ 2)) := by
            rw [← ENNReal.ofReal_add hbR0 (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
              ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
    refine hchain.trans ?_
    rw [hDB, ← ENNReal.ofReal_add (by positivity) hδ.le]
    refine ENNReal.ofReal_le_ofReal ?_
    -- `e^{bq} e^{ξ c} = e^{β + t}` with `β = −ξ Q log λ + ξ c'`
    set β : ℝ := -(ξ * (Q * Real.log lam)) + ξ * c' with hβdef
    set t : ℝ := |ξ| * τ₁ + ξ * (c - c') with htdef
    have hexp : Real.exp bq * Real.exp (ξ * c) = Real.exp (β + t) := by
      rw [← Real.exp_add]
      congr 1
      rw [hbqdef, hβdef, htdef]
      ring
    have hβ : Real.exp β = lam ^ (-(ξ * Q)) * Real.exp (ξ * c') := by
      rw [hβdef, Real.exp_add, Real.rpow_def_of_pos hlam]
      congr 2
      ring
    have hβΛ : Real.exp β ≤ Λ := by
      rw [hβ, hΛdef]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hLω) (Real.rpow_pos_of_pos hlam _).le
    have ht : t ≤ τ₀ := by
      have h1 : ξ * (c - c') ≤ |ξ| * τ₁ := by
        calc ξ * (c - c') ≤ |ξ * (c - c')| := le_abs_self _
          _ = |ξ| * |c - c'| := abs_mul _ _
          _ ≤ |ξ| * τ₁ := mul_le_mul_of_nonneg_left hcω.le (abs_nonneg _)
      rw [htdef]
      linarith
    rw [hexp, ← hβ]
    exact core_real hbR0 hbκ hκ (by positivity) ht hτ₀.le hβΛ hfinal
  -- the measure of the union
  calc P n {ω | ¬ ∀ u ∈ K, ∀ v ∈ K,
        mobMetric D (ϕ n) A (hbar n ω) (f n ω) u v ≤ (D (h n ω)).internal B u v + ENNReal.ofReal δ}
      ≤ P n (((Y' n ⁻¹' (restrictPair (thetaD dd) K₁ ⁻¹' modSet ρ₀ Δ₀) ∪
        Y' n ⁻¹' (restrictPair (thetaD dd) K₁ ⁻¹' nearOneSet κ)) ∪
        {ω | L < ξ * h n ω (simPull lam O ρ)}) ∪
        ({ω | Δ₀ ≤ dist (restrictPair (thetaD dd) K₁ (Y n ω)) (restrictPair (thetaD dd) K₁ (Y' n ω))} ∪
          {ω | τ₁ ≤ |h n ω (τρ n) - h n ω (simPull lam O ρ)|})) := measure_mono_ae hincl
    _ ≤ ((P n (Y' n ⁻¹' (restrictPair (thetaD dd) K₁ ⁻¹' modSet ρ₀ Δ₀)) +
        P n (Y' n ⁻¹' (restrictPair (thetaD dd) K₁ ⁻¹' nearOneSet κ))) +
        P n {ω | L < ξ * h n ω (simPull lam O ρ)}) +
        (P n {ω | Δ₀ ≤ dist (restrictPair (thetaD dd) K₁ (Y n ω)) (restrictPair (thetaD dd) K₁ (Y' n ω))} +
          P n {ω | τ₁ ≤ |h n ω (τρ n) - h n ω (simPull lam O ρ)|}) :=
        (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) le_rfl)) (measure_union_le _ _))
    _ ≤ ((ε' + ε') + ε') + ε' := by
        gcongr
        · rw [← Measure.map_apply (hY'm n) (hRPm (measurableSet_modSet _ _)), hlawY' n]
          exact hρ₀μ.le
        · rw [← Measure.map_apply (hY'm n) (hRPm (measurableSet_nearOneSet _)), hlawY' n]
          exact hκμ.le
        · exact (hL (hh n)).le
    _ = η := by
        rw [hε'def, add_assoc, ENNReal.add_halves, ENNReal.add_halves]

end SmallParameterAllDim.Mob
