import PositiveQMetric.S20.S20CoreDefs
import PositiveQMetric.S20.S20ChainAS
import PositiveQMetric.S21.ShiftInvariance

/-!
# S20-CoreSplit, piece 3: the connectors (proved)

Paper: Lemma 13.39's proof, text 4751–4762.

* `s20c_subarc_len`: a simple arc containing the image of an injective continuous curve on
  `[u, v]` traverses it on a parameter interval `[u', v'] ⊆ [0, 1]` with the same length and the
  same endpoints. This turns PR-SV-20's replacement (which only records that the protected middle
  lies in its carrier) into the mark test of `S20LocalDetours`, in the replacement's own
  parameters.
* `s20c_ae_sample`: the a.s. sample inputs of the connectors for a canonical strong rule.
* `s20cConnectorInput_holds`: piece 3, from PR-SV-20's `S20ObstacleFamily.exists_adm` and
  `S20ObstacleFamily.replacement_of_adm`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (obox)

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- **Piece 3 of Lemma 13.39's core: the connectors** (text 4751–4762). For every frame and
mark slots with a valid routing region, almost surely:
* every obstacle of the window fibre that misses a filled mark has an admissible certificate (a
  filled mark and two disjoint open connector tubes with positive clearance from the forbidden
  trace portions: Theorem B.8 nonseparation and intrinsic rational density, PR-SV-20's
  `S20ObstacleFamily.exists_adm`);
* if its certified cost is `< K`, every relevant geodesic piece it covers has a replacement of
  cost `≤ K + 2` in the form of `S20LocalDetours` (`S20cRep`): simple, in `obox 0 4`, from the
  incoming to the outgoing side of the inner visit, interior off the whole old trace, through the
  full protected mark.

**Status: proved** (`s20cConnectorInput_holds`). -/
def S20cConnectorInput (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → ∀ Dcomp : Rule p, ∀ c₀ : ℝ,
  ∀ (Fr : S20cFrame p Ecan) (Mk : S20cMarkSys p Ecan Dcomp c₀ Fr.Ω), S20cFrameValid Fr →
    ∀ᵐ g ∂normLGFLaw p.d,
      (∀ o ∈ S20cFibM Fr Mk g, S20cAdmExists Fr Mk g o) ∧
      ∀ o ∈ S20cFibM Fr Mk g, ∀ K : ℝ, S20cCertCost Fr Mk g o < K →
        ∀ J c e t, S20cRelevant (Ecan g).toExtMetric J c e t →
          S20cCovers Fr.Ω (Fr.Tr o) (Fr.Wm o) (Fr.Wp o) J c e t →
            S20cRep (Ecan g).toExtMetric (Dcomp g).toExtMetric c₀ (K + 2) J c e t

/-- **A traced sub-arc has the traced length.** If a simple arc `R` contains the image of an
injective continuous curve `m` on `[u, v]`, then `R` traverses it on some `[u', v'] ⊆ [0, 1]`, with
the same length and the same endpoints (in some order). -/
theorem s20c_subarc_len {d : ℕ} (E : ExtMetric (Space d)) (hE : Continuous E.val)
    (R : S16JoiningArc E) {m : ℝ → Space d} {u v : ℝ} (huv : u ≤ v)
    (hmc : ContinuousOn m (Icc u v)) (hminj : InjOn m (Icc u v))
    (hsub : m '' Icc u v ⊆ R.carrier) :
    ∃ u' v' : ℝ, 0 ≤ u' ∧ u' ≤ v' ∧ v' ≤ 1 ∧ E.len R.curve u' v' = E.len m u v ∧
      ((R.curve u' = m u ∧ R.curve v' = m v) ∨ (R.curve u' = m v ∧ R.curve v' = m u)) := by
  classical
  have hfc : ContinuousOn R.curve (Icc 0 1) := hE.comp_continuousOn R.isCurve.2
  have : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let F : Icc (0 : ℝ) 1 → R.curve '' Icc 0 1 := fun s => ⟨R.curve s, s, s.2, rfl⟩
  have hFc : Continuous F := hfc.domRestrict.subtype_mk _
  have hFinj : Function.Injective F := fun s s' h =>
    Subtype.ext (R.injective s.2 s'.2 (congrArg Subtype.val h))
  have hFsurj : Function.Surjective F := by
    rintro ⟨y, s, hs, rfl⟩
    exact ⟨⟨s, hs⟩, rfl⟩
  let H : Icc (0 : ℝ) 1 ≃ₜ R.curve '' Icc 0 1 :=
    (show Continuous (Equiv.ofBijective F ⟨hFinj, hFsurj⟩) from hFc).homeoOfEquivCompactToT2
  have hmem : ∀ s ∈ Icc u v, m s ∈ R.curve '' Icc 0 1 := fun s hs => hsub ⟨s, hs, rfl⟩
  let φ : ℝ → ℝ := fun s =>
    if hs : s ∈ Icc u v then (H.symm ⟨m s, hmem s hs⟩ : Icc (0 : ℝ) 1).1 else 0
  have hφspec : ∀ s ∈ Icc u v, φ s ∈ Icc (0 : ℝ) 1 ∧ R.curve (φ s) = m s := by
    intro s hs
    simp only [φ, hs, ↓reduceDIte]
    refine ⟨(H.symm _).2, ?_⟩
    exact congrArg Subtype.val (H.apply_symm_apply ⟨m s, hmem s hs⟩)
  have hφc : ContinuousOn φ (Icc u v) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hg : Continuous (fun s : Icc u v => (⟨m s, hmem s s.2⟩ : R.curve '' Icc 0 1)) :=
      hmc.domRestrict.subtype_mk _
    have hres : (Icc u v).domRestrict φ =
        fun s : Icc u v => (H.symm ⟨m s, hmem s s.2⟩ : Icc (0 : ℝ) 1).1 := by
      funext s
      simp only [Set.domRestrict_apply, φ, s.2, ↓reduceDIte]
    rw [hres]
    exact continuous_subtype_val.comp (H.symm.continuous.comp hg)
  have hφi : InjOn φ (Icc u v) := fun s hs s' hs' h =>
    hminj hs hs' (by rw [← (hφspec s hs).2, ← (hφspec s' hs').2, h])
  have heq : EqOn (E.pt ∘ m) ((E.pt ∘ R.curve) ∘ φ) (Icc u v) := fun s hs => by
    simp only [Function.comp_apply, (hφspec s hs).2]
  have hu : u ∈ Icc u v := ⟨le_rfl, huv⟩
  have hv : v ∈ Icc u v := ⟨huv, le_rfl⟩
  rcases hφc.strictMonoOn_of_injOn_Icc' huv hφi with hmono | hanti
  · refine ⟨φ u, φ v, (hφspec u hu).1.1, hmono.monotoneOn hu hv huv, (hφspec v hv).1.2, ?_,
      Or.inl ⟨(hφspec u hu).2, (hφspec v hv).2⟩⟩
    unfold ExtMetric.len
    rw [curveLength_congr heq,
      curveLength_comp_of_continuousOn_monotoneOn (E.pt ∘ R.curve) huv hφc hmono.monotoneOn]
  · refine ⟨φ v, φ u, (hφspec v hv).1.1, hanti.antitoneOn hu hv huv, (hφspec u hu).1.2, ?_,
      Or.inr ⟨(hφspec v hv).2, (hφspec u hu).2⟩⟩
    unfold ExtMetric.len
    rw [curveLength_congr heq,
      curveLength_comp_of_continuousOn_antitoneOn (E.pt ∘ R.curve) huv hφc hanti.antitoneOn]

/-- The a.s. sample inputs of PR-SV-20's connectors for a canonical strong rule: Euclidean
continuity of the identity, SV-12.2's buffered rational boxes, Proposition 12.7's density. -/
theorem s20c_ae_sample (p : Parameters) {Ecan : Rule p} (hCan : Canonical p Ecan)
    (hE : Strong p Ecan) :
    ∀ᵐ g ∂normLGFLaw p.d, Continuous (Ecan g).toExtMetric.val ∧
      S16RationalBufferedBoxInput (Ecan g).toExtMetric ∧
      S16LocalRationalDensityInput (Ecan g).toExtMetric := by
  have H := t18pdbc_xferA p hE.1
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨-, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  filter_upwards [s21_continuous_val_ae p Ecan hE _ id hnorm, s20ch_ae_rationalBufferedBox H hCan,
    s20ch_ae_density16 H hCan] with g h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- **Piece 3 is proved**: PR-SV-20's connectors (`exists_adm`: Theorem B.8 nonseparation and
rational density, SV-20.6; `replacement_of_adm`: the tube replacement, SV-20.7) give, for every
obstacle that misses a filled mark, an admissible certificate; a certificate of cost `< K` gives a
replacement of the covered relevant geodesic of cost `≤ K + 2`, through the protected mark
(traversed by the replacement with its own length, `s20c_subarc_len`). -/
theorem s20cConnectorInput_holds (p : Parameters) : S20cConnectorInput p := by
  intro Ecan hCan hE Dcomp c₀ Fr Mk hval
  obtain ⟨hΩo, hΩc, hΩbox, -⟩ := hval
  filter_upwards [s20c_ae_sample p hCan hE] with g ⟨hcont, hbox, hdense⟩
  set F := S20cFam Fr Mk g with hFdef
  set Mk' := Mk.cat Fr g with hMk'
  have hadm : ∀ o ∈ S20cFibM Fr Mk g, ∃ c, F.Adm Mk' c o :=
    F.exists_adm Mk' (d' := p.dimension) hcont hbox hdense hΩo hΩc
  refine ⟨hadm, ?_⟩
  intro o ho K hK J c e t _hrel hcov
  have hK' : 0 < K - S20cCertCost Fr Mk g o := sub_pos.mpr hK
  obtain ⟨cert, hcert, hlt⟩ := s20_exists_cert_lt (cost := F.cost Mk') (hadm o ho) hK'
  have hcostK : F.cost Mk' cert o < K := by
    have : s20CertifiedCost (F.Adm Mk') (F.cost Mk') o = S20cCertCost Fr Mk g o := rfl
    linarith
  rcases cert with ⟨⟨j, hj⟩, T₁, T₂⟩
  obtain ⟨R, zm, hzm, zp, hzp, hR0, hR1, hRΩ, hRavoid, hRmid, hRlen⟩ :=
    F.replacement_of_adm Mk' hcont ho hcert
  obtain ⟨hmcurve, hminj, -, hu0, huv, hv1, -, ha0, hshort, hfar⟩ := Mk.valid g j hj
  -- the mark misses the obstacle's trace
  obtain ⟨-, -, -, -, -, -, -, -, -, ⟨δ, hδ, hcl⟩, -⟩ := hcert
  have hmT : ∀ s ∈ Icc (0 : ℝ) 1, Mk.m g j s ∉ Fr.Tr o := fun s hs hT => by
    have := hcl (Mk.m g j s) ⟨s, hs, rfl⟩ (Mk.m g j s) hT
    rw [dist_self] at this
    linarith
  have hIcc : Icc (Mk.u g j) (Mk.v g j) ⊆ Icc 0 1 := Icc_subset_Icc hu0.le hv1.le
  have hmc : ContinuousOn (Mk.m g j) (Icc (Mk.u g j) (Mk.v g j)) :=
    (hcont.comp_continuousOn hmcurve.2).mono hIcc
  obtain ⟨u', v', hu', huv', hv', hlen, hends⟩ :=
    s20c_subarc_len _ hcont R huv.le hmc (hminj.mono hIcc) hRmid
  have hoE : o ∈ Fr.Env := Fr.Fib_sub g ho.1
  have hR0T : R.curve 0 ∈ Fr.Tr o := hR0 ▸ Fr.hWm o hoE hzm
  have hR1T : R.curve 1 ∈ Fr.Tr o := hR1 ▸ Fr.hWp o hoE hzp
  have hmu : Mk.m g j (Mk.u g j) ∉ Fr.Tr o := hmT _ (hIcc ⟨le_rfl, huv.le⟩)
  have hmv : Mk.m g j (Mk.v g j) ∉ Fr.Tr o := hmT _ (hIcc ⟨huv.le, le_rfl⟩)
  have hmuv : Mk.m g j (Mk.u g j) ≠ Mk.m g j (Mk.v g j) := fun h =>
    huv.ne (hminj (hIcc ⟨le_rfl, huv.le⟩) (hIcc ⟨huv.le, le_rfl⟩) h)
  have hRu' : R.curve u' ∉ Fr.Tr o := by
    rcases hends with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> assumption
  have hRv' : R.curve v' ∉ Fr.Tr o := by
    rcases hends with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2] <;> assumption
  have hRuv : R.curve u' ≠ R.curve v' := by
    rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact hmuv
    · exact hmuv.symm
  have hu'pos : 0 < u' := by
    rcases eq_or_lt_of_le hu' with h | h
    · exact absurd (h ▸ hR0T) hRu'
    · exact h
  have hv'1 : v' < 1 := by
    rcases eq_or_lt_of_le hv' with h | h
    · exact absurd (h ▸ hR1T) hRv'
    · exact h
  have hu'v' : u' < v' := lt_of_le_of_ne huv' fun h => hRuv (by rw [h])
  -- the covering places the contacts on the two sides of `t`
  obtain ⟨hcovT, hcovm, hcovp⟩ := hcov
  obtain ⟨sm, ⟨hcsm, hsmt⟩, hJsm⟩ := hcovm hzm
  obtain ⟨sp, ⟨htsp, hspe⟩, hJsp⟩ := hcovp hzp
  refine ⟨R.curve, sm, sp, u', v', Mk.a g j, hcsm, hsmt, htsp, hspe, R.isCurve,
    hcont.comp_continuousOn R.isCurve.2, R.injective, by rw [hR0, hJsm], by rw [hR1, hJsp],
    ?_, ?_, ?_, hu'pos, hu'v', hv'1, ha0, ?_, ?_⟩
  · intro σ hσ hσJ
    have hσΩ : R.curve σ ∈ Fr.Ω := hRΩ ⟨σ, Ioo_subset_Icc_self hσ, rfl⟩
    exact hRavoid σ hσ (hcovT ⟨hσJ, hσΩ⟩)
  · intro σ hσ
    rw [mul_one]
    exact hΩbox (hRΩ ⟨σ, hσ, rfl⟩)
  · refine hRlen.trans (ENNReal.ofReal_le_ofReal ?_)
    linarith
  · rw [hlen]
    exact hshort
  · rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      exact hfar
    · rw [h1, h2, ExtMetric.comm]
      exact hfar

end PositiveQMetric
