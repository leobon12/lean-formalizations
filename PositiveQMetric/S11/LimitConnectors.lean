import PositiveQMetric.S11.PathRecovery
import PositiveQMetric.S11.B_22

/-!
# SV-11.20: passing all-arm success connectors to the limit

Lemma 12.9 (connector clause), paper §12.4 p. 45, text lines 2375–2395.

Fix a retained annulus whose limit bit is one, with a narrower test band `(inner0, outer0)` for
the prelimit success event and a strictly wider band `(inner1, outer1)` for limiting arms:
`closure inner1 ⊆ inner0`, `closure inner0 ⊆ outer0`, `closure outer0 ⊆ outer1`. Let `P, R` be
finite limiting `D`-arms of the wider band. Recover them (SV-11.19); by uniform convergence and
the strict buffers the recoveries contain crossings of the narrower band, whose lengths are at
most the full recovered lengths. The prelimit success event (eventually in force because the
retained bit is eventually one) supplies a connector in the compact working set at cost at most
`C0` times the two crossing lengths plus `1/(n+1)`. A subsequence fixes limiting contact
parameters on the actual arms, and `B_networkConnection_limit` (compact Lipschitz extraction,
SV-11.12) passes the confined connectors to the limit with the limiting budget.

The output is `B_ActualConnectorInput` for the wider band, used by SV-11.23 (Lemma 12.10). It is
deterministic on the fixed realization and universal over arm pairs.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S11

/-- The two endpoint roles of an arm, independent of its orientation. -/
theorem B_IsArm.exists_ends {d : ℕ} {E : ExtMetric (Space d)} {I O : RationalCube d}
    {P : ℝ → Space d} {a b : ℝ} (h : B_IsArm E I O P a b) :
    ∃ u ∈ Icc a b, ∃ v ∈ Icc a b, P u ∈ frontier I.openSet ∧ P v ∈ frontier O.openSet := by
  have hab := h.1.1
  rcases h.2.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨a, ⟨le_rfl, hab⟩, b, ⟨hab, le_rfl⟩, h1, h2⟩
  · exact ⟨b, ⟨hab, le_rfl⟩, a, ⟨le_rfl, hab⟩, h1, h2⟩

/-- SV-11.20: retained success connectors pass to the limit, for every pair of finite limiting
arms of the wider band, given full path recovery (SV-11.19). -/
theorem retained_success_actual_connector {d : ℕ} {A : Type*}
    (D : LSCMetric (Space d)) (Dn : ℕ → ExtMetric (Space d))
    (hD : SupercriticalLQGUniqueness.LSCTendsto
      (fun n p => (Dn n p : EReal)) (fun p => (D p : EReal)))
    (hval : ∀ n, Continuous (Dn n).val)
    (hbounded : ∀ x : Space d, Bornology.IsBounded {y : Space d | D (y, x) ≤ 1})
    (hrec : B_FinitePathRecoveryInput D.toExtMetric Dn)
    (inner0 outer0 inner1 outer1 : A → RationalCube d) (work : A → Set (Space d))
    (success : A → Prop) (C0 : ℝ≥0)
    (hwork : ∀ ann, IsCompact (work ann))
    (h10 : ∀ ann, closure (inner1 ann).openSet ⊆ (inner0 ann).openSet)
    (h00 : ∀ ann, closure (inner0 ann).openSet ⊆ (outer0 ann).openSet)
    (h01 : ∀ ann, closure (outer0 ann).openSet ⊆ (outer1 ann).openSet)
    (hConn : ∀ ann, success ann → ∀ᶠ n in atTop,
      S11PrelimitConnectorEvent (Dn n) (inner0 ann) (outer0 ann) (work ann) C0) :
    B_ActualConnectorInput D.toExtMetric inner1 outer1 work success C0 := by
  classical
  intro ann hs P R a b c e hPa hRa
  obtain ⟨uP, huP, vP, hvP, hPu, hPv⟩ := hPa.exists_ends
  obtain ⟨uR, huR, vR, hvR, hRu, hRv⟩ := hRa.exists_ends
  have hPe : ContinuousOn P (Icc a b) := D.finite_path_euclidean_continuous hbounded hPa.1
  have hRe : ContinuousOn R (Icc c e) := D.finite_path_euclidean_continuous hbounded hRa.1
  obtain ⟨Pn, hPall, hPunif, hPlen, -, -⟩ := hrec P a b hPa.1 hPa.2.1 univ isOpen_univ
    (mapsTo_univ _ _)
  obtain ⟨Rn, hRall, hRunif, hRlen, -, -⟩ := hrec R c e hRa.1 hRa.2.1 univ isOpen_univ
    (mapsTo_univ _ _)
  -- Strict buffers: endpoint conditions for the narrower band, eventually.
  have hin (z : Space d) (hz : z ∈ frontier (inner1 ann).openSet) : z ∈ (inner0 ann).openSet :=
    h10 ann (frontier_subset_closure hz)
  have hout (z : Space d) (hz : z ∈ frontier (outer1 ann).openSet) :
      z ∉ closure (outer0 ann).openSet := fun h => by
    have hz' := hz
    rw [(outer1 ann).isOpen.frontier_eq] at hz'
    exact hz'.2 (h01 ann h)
  have hev : ∀ᶠ n in atTop, Pn n uP ∈ (inner0 ann).openSet ∧
      Pn n vP ∉ closure (outer0 ann).openSet ∧ Rn n uR ∈ (inner0 ann).openSet ∧
      Rn n vR ∉ closure (outer0 ann).openSet ∧
      S11PrelimitConnectorEvent (Dn n) (inner0 ann) (outer0 ann) (work ann) C0 := by
    filter_upwards [(hPunif.tendsto_at huP).eventually ((inner0 ann).isOpen.mem_nhds (hin _ hPu)),
      (hPunif.tendsto_at hvP).eventually (isClosed_closure.isOpen_compl.mem_nhds (hout _ hPv)),
      (hRunif.tendsto_at huR).eventually ((inner0 ann).isOpen.mem_nhds (hin _ hRu)),
      (hRunif.tendsto_at hvR).eventually (isClosed_closure.isOpen_compl.mem_nhds (hout _ hRv)),
      hConn ann hs] with n h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  -- Budgets.
  let cn : ℕ → ℝ≥0∞ := fun n => (C0 : ℝ≥0∞) * ((Dn n).len (Pn n) a b + (Dn n).len (Rn n) c e) +
    ENNReal.ofReal (1 / ((n : ℝ) + 1))
  let cl : ℝ≥0∞ := (C0 : ℝ≥0∞) * (D.toExtMetric.len P a b + D.toExtMetric.len R c e)
  have hzero : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have hcn : Tendsto cn atTop (𝓝 (cl + 0)) :=
    (ENNReal.Tendsto.const_mul (hPlen.add hRlen) (Or.inr ENNReal.coe_ne_top)).add hzero
  rw [add_zero] at hcn
  have hclfin : cl ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.add_ne_top.mpr ⟨hPa.2.1.ne, hRa.2.1.ne⟩)
  let Cb : ℝ≥0 := (cl + 1).toNNReal
  have hcnb : ∀ᶠ n in atTop, cn n ≤ Cb := by
    filter_upwards [hcn.eventually (gt_mem_nhds (ENNReal.lt_add_right hclfin one_ne_zero))]
      with n hn
    rw [ENNReal.coe_toNNReal (ENNReal.add_ne_top.mpr ⟨hclfin, ENNReal.one_ne_top⟩)]
    exact hn.le
  -- Prelimit connectors between the recovered arms.
  have hstep : ∀ᶠ n in atTop, cn n ≤ Cb ∧ ∃ σ ∈ Icc a b, ∃ τ ∈ Icc c e,
      NetworkConnection (Dn n) (work ann) (Pn n σ) (Rn n τ) (cn n) := by
    filter_upwards [hev, hcnb] with n hn hb
    refine ⟨hb, ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hn
    obtain ⟨hPc, hPf, -⟩ := hPall n
    obtain ⟨hRc, hRf, -⟩ := hRall n
    obtain ⟨s, t, has, hst, htb, harmP⟩ := B_extract_arm (Dn n) hPc
      ((hval n).comp_continuousOn hPc.2) hPf (inner0 ann) (outer0 ann) (h00 ann) huP hvP h1
      (fun h => h2 (subset_closure h))
    obtain ⟨s', t', hcs, hst', hte, harmR⟩ := B_extract_arm (Dn n) hRc
      ((hval n).comp_continuousOn hRc.2) hRf (inner0 ann) (outer0 ann) (h00 ann) huR hvR h3
      (fun h => h4 (subset_closure h))
    obtain ⟨σ, hσ, τ, hτ, γ, hγK, hγ⟩ := h5 (Pn n) (Rn n) s t s' t' harmP harmR _
      (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
    refine ⟨σ, ⟨has.trans hσ.1, hσ.2.trans htb⟩, τ, ⟨hcs.trans hτ.1, hτ.2.trans hte⟩, γ,
      hγK, hγ.trans ?_⟩
    show _ ≤ (C0 : ℝ≥0∞) * ((Dn n).len (Pn n) a b + (Dn n).len (Rn n) c e) +
      ENNReal.ofReal (1 / ((n : ℝ) + 1))
    gcongr
    · exact curveLength_mono _ has htb
    · exact curveLength_mono _ hcs hte
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hstep
  choose hbound σ hσ τ hτ hnet using fun k => hN0 (k + N0) (Nat.le_add_left _ _)
  -- Limiting contact parameters.
  obtain ⟨⟨σs, τs⟩, ⟨hσs, hτs⟩, ψ, hψ, hconv⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
    (x := fun k => (σ k, τ k)) (fun k => ⟨hσ k, hτ k⟩)
  let m : ℕ → ℕ := fun k => ψ k + N0
  have hm : StrictMono m := fun i j hij => Nat.add_lt_add_right (hψ hij) N0
  have hσconv : Tendsto (fun k => σ (ψ k)) atTop (𝓝 σs) := (hconv.fst_nhds)
  have hτconv : Tendsto (fun k => τ (ψ k)) atTop (𝓝 τs) := (hconv.snd_nhds)
  have hPm : TendstoUniformlyOn (fun k => Pn (m k)) P atTop (Icc a b) := fun u hu =>
    hm.tendsto_atTop.eventually (hPunif u hu)
  have hRm : TendstoUniformlyOn (fun k => Rn (m k)) R atTop (Icc c e) := fun u hu =>
    hm.tendsto_atTop.eventually (hRunif u hu)
  have hx : Tendsto (fun k => Pn (m k) (σ (ψ k))) atTop (𝓝 (P σs)) :=
    hPm.tendsto_comp (hPe σs hσs)
      (tendsto_nhdsWithin_iff.mpr ⟨hσconv, Eventually.of_forall fun k => hσ (ψ k)⟩)
  have hy : Tendsto (fun k => Rn (m k) (τ (ψ k))) atTop (𝓝 (R τs)) :=
    hRm.tendsto_comp (hRe τs hτs)
      (tendsto_nhdsWithin_iff.mpr ⟨hτconv, Eventually.of_forall fun k => hτ (ψ k)⟩)
  obtain ⟨γ, hγK, hγlen⟩ := B_networkConnection_limit D (fun k => Dn (m k))
    (hD.comp_strictMono hm) (fun k => hval (m k)) (hwork ann) hx hy
    (hcn.comp hm.tendsto_atTop) Cb (fun k => hbound (ψ k)) (fun k => hnet (ψ k))
  exact ⟨σs, hσs, τs, hτs, γ, hγK, hγlen⟩

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.retained_success_actual_connector
