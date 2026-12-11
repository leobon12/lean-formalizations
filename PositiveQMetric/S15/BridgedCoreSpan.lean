import PositiveQMetric.S15.BridgedCappedOccupation
import PositiveQMetric.S15.CoreExcessProps
import PositiveQMetric.S15.Affine
import PositiveQMetric.S15.CoreField

/-!
# Lemma 13.14's span recurrence for constrained geodesics, with the intrinsic cores

The span-envelope input of S18 (Lemma 13.14) is consumed on constrained geodesics of the capped
constraint `K_{0,R}`. The paper's proof (text lines 3424–3445) runs the additive recurrence
`T_j ≤ ε(T_{j+1} - T_j) + H_j`, `H_j = s_j Y_j`, from the (13.1) core shortcut. This file proves
that recurrence for **constrained** geodesics with S15's intrinsic local cores
(`localCoreExcess`, the XR-F03 repair), and its iteration over nested shells:

* `elapsed_le_internalEDist`: along a constrained geodesic in time form, the elapsed time is at
  most the `U`-internal distance for any `U ⊆ K`.
* `exists_last_exit`, `exists_first_exit`: arms between the last exit before, and the first exit
  after, an inner visit window stay in the closed working box.
* **`constrained_core_shell`**: if the core of the shell `cbox x r ⊆ obox x R` (working box
  `cbox x R ⊆ U ⊆ K`, unit `s`) is at most `Y`, then
  `span(cbox x r) ≤ ε (span(cbox x R) - span(cbox x r)) + s Y`.
* **`constrained_core_nested`**: over nested boxes `ρ_0 ≥ ρ_1 ≥ …` with units `s_k` and cores
  `≤ Y_k`, `span(cbox x ρ_n) ≤ q^n span(cbox x ρ_0) + Σ_{j<n} q^{n-1-j} s_j Y_j`,
  `q = ε/(1+ε)`. With SV-15.15's chain density for the same cores
  (`capped_envelope_chain_density_intrinsic`) this is the deterministic half of Lemma 13.14 on
  constrained geodesics.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

variable {d : ℕ}

/-- Along a constrained geodesic in time form, the elapsed time is at most the internal
distance in any `U ⊆ K` containing both points. -/
theorem elapsed_le_internalEDist {A : ExtMetric (Space d)} {K U : Set (Space d)} (hUK : U ⊆ K)
    {P : ℝ → Space d} {L : ℝ} (hgeo : ConstrainedTimeGeodesic A K P L) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ L) (hPu : P u ∈ U) (hPv : P v ∈ U) :
    ENNReal.ofReal (v - u) ≤ internalEDist (A.pt '' U) (A.pt (P u)) (A.pt (P v)) := by
  have h : internalEDist (A.pt '' U) (A.pt (P u)) (A.pt (P v)) =
      A.internal U (⟨P u, hPu⟩, ⟨P v, hPv⟩) := rfl
  rw [h, A.internal_eq_iInf_len]
  refine le_iInf fun γ => le_iInf fun e => le_iInf fun f => le_iInf fun hγ =>
    le_iInf fun hγU => le_iInf fun hγe => le_iInf fun hγf => ?_
  exact hgeo u v hu huv hv γ e f hγ (fun z hz => hUK (hγU hz)) hγe hγf

/-- The last time in `[0,s]` outside an open set; after it the path stays inside. -/
theorem exists_last_exit {P : ℝ → Space d} {L s : ℝ} (hP : ContinuousOn P (Icc 0 L))
    {V : Set (Space d)} (hV : IsOpen V) (hs : s ∈ Icc 0 L) (h0 : P 0 ∉ V) :
    ∃ a' ∈ Icc 0 s, P a' ∉ V ∧ ∀ τ ∈ Ioc a' s, P τ ∈ V := by
  set S := Icc 0 s ∩ P ⁻¹' Vᶜ with hSdef
  have hSc : IsClosed S := (hP.mono (Icc_subset_Icc le_rfl hs.2)).preimage_isClosed_of_isClosed
    isClosed_Icc hV.isClosed_compl
  have hSne : S.Nonempty := ⟨0, ⟨le_rfl, hs.1⟩, h0⟩
  have hSb : BddAbove S := ⟨s, fun τ hτ => hτ.1.2⟩
  have hmem : sSup S ∈ S := hSc.csSup_mem hSne hSb
  refine ⟨sSup S, hmem.1, hmem.2, fun τ hτ => ?_⟩
  by_contra hτV
  have hτS : τ ∈ S := ⟨⟨le_trans hmem.1.1 hτ.1.le, hτ.2⟩, hτV⟩
  have := le_csSup hSb hτS
  linarith [hτ.1]

/-- The first time in `[t,L]` outside an open set; before it the path stays inside. -/
theorem exists_first_exit {P : ℝ → Space d} {L t : ℝ} (hP : ContinuousOn P (Icc 0 L))
    {V : Set (Space d)} (hV : IsOpen V) (ht : t ∈ Icc 0 L) (hL : P L ∉ V) :
    ∃ b' ∈ Icc t L, P b' ∉ V ∧ ∀ τ ∈ Ico t b', P τ ∈ V := by
  set S := Icc t L ∩ P ⁻¹' Vᶜ with hSdef
  have hSc : IsClosed S := (hP.mono (Icc_subset_Icc ht.1 le_rfl)).preimage_isClosed_of_isClosed
    isClosed_Icc hV.isClosed_compl
  have hSne : S.Nonempty := ⟨L, ⟨ht.2, le_rfl⟩, hL⟩
  have hSb : BddBelow S := ⟨t, fun τ hτ => hτ.1.1⟩
  have hmem : sInf S ∈ S := hSc.csInf_mem hSne hSb
  refine ⟨sInf S, hmem.1, hmem.2, fun τ hτ => ?_⟩
  by_contra hτV
  have hτS : τ ∈ S := ⟨⟨hτ.1, le_trans hτ.2.le hmem.1.2⟩, hτV⟩
  have := csInf_le hSb hτS
  linarith [hτ.2]

/-- **Lemma 13.14, one shell, constrained geodesic, intrinsic core.** -/
theorem constrained_core_shell {A : ExtMetric (Space d)} (hval : Continuous A.val)
    {Kg U : Set (Space d)} (hUK : U ⊆ Kg) (x : Space d) {r R ε sU Y : ℝ} (hrR : r ≤ R)
    (hε : 0 ≤ ε) (hsU : 0 < sU) (hY : 0 ≤ Y)
    (hKU : HigherDimLFPP.DGZ.cbox x R ⊆ U)
    (hcore : localCoreExcess (localRho A U) (HigherDimLFPP.DGZ.cbox x R)
      (HigherDimLFPP.DGZ.cbox x r) (HigherDimLFPP.DGZ.obox x R) ε sU ≤ ENNReal.ofReal Y)
    {P : ℝ → Space d} {L : ℝ} (hP : A.IsCurve P 0 L) (hambient : ContinuousOn P (Icc 0 L))
    (hspd : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ L → A.len P u v = ENNReal.ofReal (v - u))
    (hgeo : ConstrainedTimeGeodesic A Kg P L)
    (hstart : P 0 ∉ HigherDimLFPP.DGZ.obox x R) (hend : P L ∉ HigherDimLFPP.DGZ.obox x R) :
    visitSpan P L (HigherDimLFPP.DGZ.cbox x r) ≤
      ε * (visitSpan P L (HigherDimLFPP.DGZ.cbox x R) -
        visitSpan P L (HigherDimLFPP.DGZ.cbox x r)) + sU * Y := by
  classical
  have hnest := HigherDimLQGMetric.DGZ.cbox_mono (c := x) hrR
  have hcl : closure (HigherDimLFPP.DGZ.obox x R) ⊆ HigherDimLFPP.DGZ.cbox x R :=
    closure_minimal (HigherDimLFPP.DGZ.obox_subset_cbox x R) (HigherDimLFPP.DGZ.isClosed_cbox x R)
  have hsYnn : 0 ≤ sU * Y := mul_nonneg hsU.le hY
  by_cases hin : (visitTimes P L (HigherDimLFPP.DGZ.cbox x r)).Nonempty
  · have hout : (visitTimes P L (HigherDimLFPP.DGZ.cbox x R)).Nonempty :=
      hin.mono (fun _ ht => ⟨ht.1, hnest ht.2⟩)
    obtain ⟨a, b, ha, hb, hab, hspanOut, hlastOut⟩ := visitSpan_attained hambient
      (HigherDimLFPP.DGZ.isClosed_cbox x R) hout
    obtain ⟨s, t, hs, ht, hst, hspanIn, -⟩ := visitSpan_attained hambient
      (HigherDimLFPP.DGZ.isClosed_cbox x r) hin
    -- arms inside the working box
    obtain ⟨a', ha', hPa', hafter⟩ := exists_last_exit hambient
      (HigherDimLFPP.DGZ.isOpen_obox x R) hs.1 hstart
    obtain ⟨b', hb', hPb', hbefore⟩ := exists_first_exit hambient
      (HigherDimLFPP.DGZ.isOpen_obox x R) ht.1 hend
    have hL0 : 0 ≤ L := hP.1
    have hsL : s ≤ L := hs.1.2
    have harm1 : MapsTo P (Icc a' s) (HigherDimLFPP.DGZ.cbox x R) := by
      intro τ hτ
      rcases eq_or_lt_of_le hτ.1 with hτa | hτa
      · rw [← hτa]
        rcases eq_or_lt_of_le ha'.2 with has | has
        · rw [has]; exact hnest hs.2
        · have hcw : ContinuousWithinAt P (Ioc a' s) a' :=
            (hambient a' ⟨ha'.1, has.le.trans hsL⟩).mono
              (fun z hz => ⟨ha'.1.trans hz.1.le, hz.2.trans hsL⟩)
          have hmem : a' ∈ closure (Ioc a' s) := by
            rw [closure_Ioc has.ne]; exact left_mem_Icc.mpr has.le
          have h1 := hcw.mem_closure_image hmem
          have h2 : P '' Ioc a' s ⊆ HigherDimLFPP.DGZ.obox x R := by
            rintro _ ⟨z, hz, rfl⟩; exact hafter z hz
          exact hcl (closure_mono h2 h1)
      · exact HigherDimLFPP.DGZ.obox_subset_cbox x R (hafter τ ⟨hτa, hτ.2⟩)
    have harm2 : MapsTo P (Icc t b') (HigherDimLFPP.DGZ.cbox x R) := by
      intro τ hτ
      rcases eq_or_lt_of_le hτ.2 with hτb | hτb
      · rw [hτb]
        rcases eq_or_lt_of_le hb'.1 with htb | htb
        · rw [← htb]; exact hnest ht.2
        · have hcw : ContinuousWithinAt P (Ico t b') b' :=
            (hambient b' ⟨ht.1.1.trans htb.le, hb'.2⟩).mono
              (fun z hz => ⟨ht.1.1.trans hz.1, hz.2.le.trans hb'.2⟩)
          have hmem : b' ∈ closure (Ico t b') := by
            rw [closure_Ico htb.ne]; exact right_mem_Icc.mpr htb.le
          have h1 := hcw.mem_closure_image hmem
          have h2 : P '' Ico t b' ⊆ HigherDimLFPP.DGZ.obox x R := by
            rintro _ ⟨z, hz, rfl⟩; exact hbefore z hz
          exact hcl (closure_mono h2 h1)
      · exact HigherDimLFPP.DGZ.obox_subset_cbox x R (hbefore τ ⟨hτ.1, hτb⟩)
    -- the outer window contains both arms
    have haa' : a ≤ a' := (hlastOut a' ⟨⟨ha'.1, ha'.2.trans hsL⟩,
      harm1 (left_mem_Icc.mpr ha'.2)⟩).1
    have hb'b : b' ≤ b := (hlastOut b' ⟨⟨ht.1.1.trans hb'.1, hb'.2⟩,
      harm2 (right_mem_Icc.mpr hb'.1)⟩).2
    -- the reversed incoming arm and the outgoing arm
    let A₁ : ℝ → Space d := fun τ => P (a' + s - τ)
    have hmaps : MapsTo (fun τ => a' + s - τ) (Icc a' s) (Icc 0 L) := by
      intro τ hτ
      constructor <;> linarith [ha'.1, hτ.1, hτ.2]
    have hmaps' : MapsTo (fun τ => a' + s - τ) (Icc a' s) (Icc a' s) := by
      intro τ hτ
      constructor <;> linarith [hτ.1, hτ.2]
    have hA₁ : A.IsCurve A₁ a' s := ⟨ha'.2, hP.2.comp (by fun_prop) hmaps⟩
    have hsub₂ : Icc t b' ⊆ Icc 0 L := Icc_subset_Icc ht.1.1 hb'.2
    have hA₂ : A.IsCurve P t b' := ⟨hb'.1, hP.2.mono hsub₂⟩
    have hlenA₁ : A.len A₁ a' s = A.len P a' s := A.len_reverse P ha'.2
    have hlen1 : A.len P a' s = ENNReal.ofReal (s - a') := hspd a' s ha'.1 ha'.2 hsL
    have hlen2 : A.len P t b' = ENNReal.ofReal (b' - t) := hspd t b' ht.1.1 hb'.1 hb'.2
    have hf₁ : A.len A₁ a' s < ∞ := by rw [hlenA₁, hlen1]; exact ENNReal.ofReal_lt_top
    have hf₂ : A.len P t b' < ∞ := by rw [hlen2]; exact ENNReal.ofReal_lt_top
    have hK₁ : MapsTo A₁ (Icc a' s) (HigherDimLFPP.DGZ.cbox x R) := fun τ hτ => harm1 (hmaps' hτ)
    have hs₁ : A₁ a' ∈ HigherDimLFPP.DGZ.cbox x r := by simpa [A₁] using hs.2
    have ho₁ : A₁ s ∉ HigherDimLFPP.DGZ.obox x R := by simpa [A₁] using hPa'
    have hshort := shortcut_of_localCoreExcess A hval hKU (ε := ε) hsU hA₁ hA₂ hf₁ hf₂ hK₁ harm2 hs₁ ho₁
      ht.2 hPb'
    -- lower bound for the left side
    have hlow : ENNReal.ofReal (t - s) ≤ ⨅ (τ : Icc a' s) (τ' : Icc t b'),
        internalEDist (A.pt '' U) (A.pt (A₁ τ)) (A.pt (P τ')) := by
      refine le_iInf fun τ => le_iInf fun τ' => ?_
      have hσ := hmaps' τ.2
      have hle := elapsed_le_internalEDist hUK hgeo (hmaps τ.2).1
        (show a' + s - (τ : ℝ) ≤ τ' by linarith [hσ.2, τ'.2.1, hst])
        (hsub₂ τ'.2).2 (hKU (harm1 hσ)) (hKU (harm2 τ'.2))
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) hle
      linarith [hσ.2, τ'.2.1]
    have hrhs : ENNReal.ofReal ε * (A.len A₁ a' s + A.len P t b') +
        ENNReal.ofReal sU * localCoreExcess (localRho A U) (HigherDimLFPP.DGZ.cbox x R)
          (HigherDimLFPP.DGZ.cbox x r) (HigherDimLFPP.DGZ.obox x R) ε sU ≤
        ENNReal.ofReal (ε * ((s - a') + (b' - t)) + sU * Y) := by
      rw [hlenA₁, hlen1, hlen2, ← ENNReal.ofReal_add (sub_nonneg.mpr ha'.2)
        (sub_nonneg.mpr hb'.1), ← ENNReal.ofReal_mul hε]
      calc _ ≤ ENNReal.ofReal (ε * ((s - a') + (b' - t))) + ENNReal.ofReal sU * ENNReal.ofReal Y :=
            add_le_add le_rfl (mul_le_mul_right hcore _)
        _ = _ := by
            rw [← ENNReal.ofReal_mul hsU.le, ← ENNReal.ofReal_add
              (mul_nonneg hε (by linarith [ha'.2, hb'.1])) hsYnn]
    have hreal : t - s ≤ ε * ((s - a') + (b' - t)) + sU * Y :=
      (ENNReal.ofReal_le_ofReal_iff (by nlinarith [ha'.2, hb'.1])).mp
        ((hlow.trans hshort).trans hrhs)
    rw [hspanIn, hspanOut]
    have harms : (s - a') + (b' - t) ≤ (b - a) - (t - s) := by linarith
    nlinarith
  · simp only [visitSpan, ite_eq_right hin, sub_zero]
    exact add_nonneg (mul_nonneg hε (visitSpan_nonneg P L _)) hsYnn

/-- **Lemma 13.14, nested shells, constrained geodesic, intrinsic cores.** Over nested
boxes `cbox x ρ_k`, with working sets `cbox x ρ_k ⊆ U_k ⊆ K`, units `s_k > 0` and cores at
most `Y_k`, the first-to-last visit span satisfies
`span(cbox x ρ_n) ≤ q^n span(cbox x ρ_0) + Σ_{j<n} q^{n-1-j} s_j Y_j`, `q = ε/(1+ε)`. -/
theorem constrained_core_nested {A : ExtMetric (Space d)} (hval : Continuous A.val)
    {Kg : Set (Space d)} (U : ℕ → Set (Space d)) (hUK : ∀ k, U k ⊆ Kg) (x : Space d)
    (ρ : ℕ → ℝ) (hρ : ∀ k, ρ (k + 1) ≤ ρ k) {ε : ℝ} (hε : 0 ≤ ε) (sU Y : ℕ → ℝ)
    (hsU : ∀ k, 0 < sU k) (hY : ∀ k, 0 ≤ Y k)
    (hKU : ∀ k, HigherDimLFPP.DGZ.cbox x (ρ k) ⊆ U k)
    (hcore : ∀ k, localCoreExcess (localRho A (U k)) (HigherDimLFPP.DGZ.cbox x (ρ k))
      (HigherDimLFPP.DGZ.cbox x (ρ (k + 1))) (HigherDimLFPP.DGZ.obox x (ρ k)) ε (sU k) ≤
        ENNReal.ofReal (Y k))
    {P : ℝ → Space d} {L : ℝ} (hP : A.IsCurve P 0 L) (hambient : ContinuousOn P (Icc 0 L))
    (hspd : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ L → A.len P u v = ENNReal.ofReal (v - u))
    (hgeo : ConstrainedTimeGeodesic A Kg P L)
    (hend : ∀ k, P 0 ∉ HigherDimLFPP.DGZ.obox x (ρ k) ∧ P L ∉ HigherDimLFPP.DGZ.obox x (ρ k))
    (n : ℕ) :
    visitSpan P L (HigherDimLFPP.DGZ.cbox x (ρ n)) ≤
      (ε / (1 + ε)) ^ n * visitSpan P L (HigherDimLFPP.DGZ.cbox x (ρ 0)) +
        ∑ j ∈ Finset.range n, (ε / (1 + ε)) ^ (n - 1 - j) * (sU j * Y j) := by
  set q := ε / (1 + ε) with hq
  have hq0 : 0 ≤ q := div_nonneg hε (by linarith)
  have hq1 : q ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  set T : ℕ → ℝ := fun k => visitSpan P L (HigherDimLFPP.DGZ.cbox x (ρ k)) with hT
  have hstep : ∀ k, T (k + 1) ≤ q * T k + sU k * Y k := by
    intro k
    have h := constrained_core_shell hval (hUK k) x (hρ k) hε (hsU k) (hY k) (hKU k) (hcore k)
      hP hambient hspd hgeo (hend k).1 (hend k).2
    have h2 := affine_of_shortcut hε h
    have h3 : (1 - ε / (1 + ε)) * (sU k * Y k) ≤ sU k * Y k := by
      have : 0 ≤ ε / (1 + ε) := hq0
      nlinarith [mul_nonneg (hsU k).le (hY k)]
    linarith
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := hstep n
    calc T (n + 1) ≤ q * T n + sU n * Y n := hn
      _ ≤ q * (q ^ n * T 0 + ∑ j ∈ Finset.range n, q ^ (n - 1 - j) * (sU j * Y j)) +
          sU n * Y n := by
          have := mul_le_mul_of_nonneg_left ih hq0
          linarith
      _ = q ^ (n + 1) * T 0 + ∑ j ∈ Finset.range (n + 1), q ^ (n + 1 - 1 - j) * (sU j * Y j) := by
          rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul,
            mul_add, Finset.mul_sum, pow_succ]
          have hsum : ∑ j ∈ Finset.range n, q * (q ^ (n - 1 - j) * (sU j * Y j)) =
              ∑ j ∈ Finset.range n, q ^ (n - j) * (sU j * Y j) := by
            apply Finset.sum_congr rfl
            intro j hj
            have hjn : j < n := Finset.mem_range.mp hj
            have he : n - j = (n - 1 - j) + 1 := by omega
            rw [he, pow_succ]
            ring
          rw [hsum]
          ring

/-- **Envelope comparison.** If the spans obey `T_{k+1} ≤ q T_k + u_k Y_{k+1}` and the envelope
obeys SV-15.15's recursion `A_{k+1} = Y_{k+1} + q R_{k+1} A_k`, with units `v` satisfying
`u_k ≤ v_{k+1}` and `v_k ≤ v_{k+1} R_{k+1}`, then `T_n ≤ v_n A_n` for every `n`. -/
theorem span_le_unit_mul_envelope {T u v Y A R : ℕ → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (hrec : ∀ k, T (k + 1) ≤ q * T k + u k * Y (k + 1))
    (hY : ∀ k, 0 ≤ Y k) (hvu : ∀ k, u k ≤ v (k + 1)) (hvR : ∀ k, v k ≤ v (k + 1) * R (k + 1))
    (hA : ∀ k, A (k + 1) = Y (k + 1) + q * R (k + 1) * A k) (hAnn : ∀ k, 0 ≤ A k)
    (hA0 : T 0 ≤ v 0 * A 0) : ∀ n, T n ≤ v n * A n := by
  intro n
  induction n with
  | zero => exact hA0
  | succ n ih =>
    have h1 : q * T n ≤ q * (v n * A n) := mul_le_mul_of_nonneg_left ih hq
    have h2 : q * (v n * A n) ≤ q * (v (n + 1) * R (n + 1) * A n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hvR n) (hAnn n)) hq
    have h3 : u n * Y (n + 1) ≤ v (n + 1) * Y (n + 1) :=
      mul_le_mul_of_nonneg_right (hvu n) (hY _)
    rw [hA n]
    nlinarith [hrec n]

/-- SV-15.15 with intrinsic local cores, exporting the nonnegativity of the cores and the
envelope (same hypotheses and proof as `capped_envelope_chain_density_intrinsic`). -/
theorem capped_envelope_chain_density_intrinsic_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (localSigma : ℕ → MeasurableSpace Ω)
    (hSigma : ∀ i, localSigma i ≤ ‹MeasurableSpace Ω›)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (color : ℕ → Fin ℓ)
    {p a δ κV : ℝ} (hp : 0 < p) (ha : 0 < a)
    (hblock : ∀ (I : Finset ℕ) (c : Fin ℓ) (F : ℕ → Ω → ℝ≥0∞),
      (∀ i ∈ I.filter (fun i => color i = c), Measurable[localSigma i] (F i)) →
      (∫⁻ ω, ∏ i ∈ I.filter (fun i => color i = c), F i ω ∂μ) ≤
        ∏ i ∈ I.filter (fun i => color i = c),
          (∫⁻ ω, (F i ω) ^ p ∂μ) ^ (1 / p))
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (ev : S → Space d → Space d → ℝ≥0∞)
    (hev : LowerSemicontinuous (fun q : S × (Space d × Space d) => ev q.1 q.2.1 q.2.2))
    (D : Ω → ExtMetric (Space d)) (ξ ε : ℝ) (avg : ℕ → Ω → ℝ) (c : ℕ → ℝ)
    (hc : ∀ k, 0 < c k) (K U hole outer : ℕ → Set (Space d))
    (hK : ∀ k, IsCompact (K k)) (hhole : ∀ k, IsClosed (hole k)) (houter : ∀ k, IsOpen (outer k))
    (F : ℕ → Ω → S) (hF : ∀ k, Measurable[localSigma k] (F k))
    (hloc : ∀ k, ∀ᵐ ω ∂μ, ∀ x ∈ K k, ∀ y ∈ K k,
      ev (F k ω) x y = ENNReal.ofReal (Real.exp (-ξ * avg k ω)) * localRho (D ω) (U k) x y)
    (Yret : ℕ → Ω → ℝ≥0∞)
    (hdom : ∀ k, ∀ᵐ ω ∂μ, localCoreExcess (localRho (D ω) (U k)) (K k) (hole k) (outer k) ε
      (c k * Real.exp (ξ * avg k ω)) ≤ Yret k ω)
    (hret : ∀ u : ℝ, 1 ≤ u → ∃ M : ℝ≥0∞, M < ∞ ∧ ∀ k, ∫⁻ ω, Yret k ω ^ u ∂μ ≤ M)
    (R : ℕ → Ω → ℝ) (hR : ∀ k, Measurable (R k)) (hR0 : ∀ k ω, 0 < R k ω)
    (hVlocal : ∀ k, Measurable[localSigma k]
      (fun ω => Real.log (R (k + 1) ω) + Real.log 2))
    (hgauss : ∀ k,
      ∫⁻ ω, ENNReal.ofReal (Real.exp
        (p * (ℓ : ℝ) * 3 * max (Real.log (R (k + 1) ω) + Real.log 2) 0)) ∂μ ≤
          ENNReal.ofReal (Real.exp (p * (ℓ : ℝ) * κV)))
    (A₀ : Ω → ℝ) (hA₀ : Measurable A₀) (hA₀0 : ∀ ω, 0 ≤ A₀ ω) {Cinit : ℝ≥0∞}
    (hinit : ∫⁻ ω, ENNReal.ofReal (Real.exp (3 * Real.log (1 + A₀ ω))) ∂μ ≤ Cinit) :
    ∃ Y A : ℕ → Ω → ℝ,
      (∀ k ω, 0 ≤ Y k ω) ∧ (∀ k ω, 0 ≤ A k ω) ∧
      (∀ k, Measurable[localSigma k] (Y (k + 1))) ∧
      (∀ k, ∀ᵐ ω ∂μ, ENNReal.ofReal (Y (k + 1) ω) =
        localCoreExcess (localRho (D ω) (U k)) (K k) (hole k) (outer k) ε
          (c k * Real.exp (ξ * avg k ω)) ∨ Yret k ω = ∞) ∧
      A 0 = A₀ ∧ (∀ ω k, A (k + 1) ω = Y (k + 1) ω + Real.exp (-a) * R (k + 1) ω * A k ω) ∧
      ∃ b : ℝ, 0 ≤ b ∧ ∀ n : ℕ,
        μ {ω | δ * n < (((Finset.range n).filter
          (fun k => Real.exp (b + a) - 1 < A (k + 1) ω)).card : ℝ)} ≤
          Cinit ^ ((1 : ℝ) / 3) * ENNReal.ofReal (Real.exp a) *
            ENNReal.ofReal (Real.exp (-(a * δ - (κV + 1) / 3) * n)) := by
  classical
  choose Yh hYhm hYheq using fun k => exists_local_core_version μ localSigma k (hSigma k)
    ev hev D (avg k) ξ (hK k) (hhole k) (houter k) ε (c k) (hc k) (F k) (hF k) (hloc k)
  let Y : ℕ → Ω → ℝ := fun j ω => if j = 0 then 0 else (Yh (j - 1) ω).toReal
  have hYs : ∀ k, Y (k + 1) = fun ω => (Yh k ω).toReal := fun k => by
    funext ω; simp [Y]
  let A : ℕ → Ω → ℝ := fun k => Nat.rec A₀ (fun k Ak ω => Y (k + 1) ω +
    Real.exp (-a) * R (k + 1) ω * Ak ω) k
  have hA0 : A 0 = A₀ := rfl
  have hAs : ∀ ω k, A (k + 1) ω = Y (k + 1) ω + Real.exp (-a) * R (k + 1) ω * A k ω :=
    fun ω k => rfl
  have hYloc : ∀ k, Measurable[localSigma k] (Y (k + 1)) := fun k => by
    rw [hYs k]; exact (hYhm k).ennreal_toReal
  have hYm : ∀ k, Measurable (Y k) := by
    intro k
    rcases k with _ | k
    · change Measurable fun ω => if (0 : ℕ) = 0 then (0 : ℝ) else _
      simp
    · exact (hYloc k).mono (hSigma k) le_rfl
  have hY0 : ∀ k ω, 0 ≤ Y k ω := by
    intro k ω; simp only [Y]; split_ifs <;> simp
  have hAm : ∀ k, Measurable (A k) := by
    intro k
    induction k with
    | zero => exact hA₀
    | succ k ih =>
        change Measurable fun ω => Y (k + 1) ω + Real.exp (-a) * R (k + 1) ω * A k ω
        exact (hYm (k + 1)).add ((measurable_const.mul (hR (k + 1))).mul ih)
  have hAnn : ∀ k ω, 0 ≤ A k ω := by
    intro k ω
    induction k with
    | zero => exact hA₀0 ω
    | succ k ih =>
        rw [hAs]
        exact add_nonneg (hY0 _ _) (mul_nonneg (mul_nonneg (Real.exp_pos _).le
          (hR0 _ _).le) ih)
  have hcore : ∀ (u : ℝ), 1 ≤ u → ∃ M : ℝ≥0∞, M < ∞ ∧ ∀ k,
      ∫⁻ ω, (ENNReal.ofReal |Y k ω|) ^ u ∂μ ≤ M := by
    intro u hu
    obtain ⟨M, hMfin, hM⟩ := hret u hu
    refine ⟨M, hMfin, fun k => ?_⟩
    rcases k with _ | k
    · have hz : (fun ω => (ENNReal.ofReal |Y 0 ω|) ^ u) = fun _ => 0 := by
        funext ω
        simp only [Y, ite_eq_left rfl, abs_zero, ENNReal.ofReal_zero]
        exact ENNReal.zero_rpow_of_pos (by linarith)
      rw [hz, lintegral_zero]; exact bot_le
    · refine (lintegral_mono_ae ?_).trans (hM k)
      filter_upwards [hYheq k, hdom k] with ω heq hd
      rw [hYs k]
      simp only [abs_of_nonneg ENNReal.toReal_nonneg]
      refine ENNReal.rpow_le_rpow ?_ (by linarith)
      exact ENNReal.ofReal_toReal_le.trans (heq ▸ hd)
  obtain ⟨b, hb, hbound⟩ := capped_envelope_chain_density (δ := δ) (Cinit := Cinit)
    localSigma hSigma hℓ color hp ha
    hblock A Y R hAm hYm hR hAnn hY0 hR0 (fun ω k => (hAs ω k).le) hYloc hVlocal hcore
    hgauss hinit
  refine ⟨Y, A, hY0, hAnn, hYloc, fun k => ?_, hA0, hAs, b, hb, hbound⟩
  filter_upwards [hYheq k, hdom k] with ω heq hd
  by_cases htop : Yret k ω = ∞
  · exact Or.inr htop
  · left
    rw [hYs k]
    simp only
    rw [ENNReal.ofReal_toReal (heq ▸ ne_top_of_le_ne_top htop hd), heq]

/-- Admissible constrained geodesics for the shell chain about `x`: unit-speed constrained
geodesics in `Kg` (time form), with both endpoints outside every outer box and an initial span
at most `v₀ A₀`. -/
def ChainAdmissible (A : ExtMetric (Space d)) (Kg : Set (Space d)) (x : Space d) (ρ : ℕ → ℝ)
    (top : ℝ) (P : ℝ → Space d) (L : ℝ) : Prop :=
  A.IsCurve P 0 L ∧ ContinuousOn P (Icc 0 L) ∧
    (∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ L → A.len P u v = ENNReal.ofReal (v - u)) ∧
    ConstrainedTimeGeodesic A Kg P L ∧
    (∀ k, P 0 ∉ HigherDimLFPP.DGZ.obox x (ρ k) ∧ P L ∉ HigherDimLFPP.DGZ.obox x (ρ k)) ∧
    visitSpan P L (HigherDimLFPP.DGZ.cbox x (ρ 0)) ≤ top ∧ MapsTo P (Icc 0 L) Kg

open Classical in
/-- **Lemma 13.14 on one shell chain, for constrained geodesics (deterministic half + SV-15.15).**
For the nested boxes `cbox x ρ_k` about a fixed centre, with S15's intrinsic local cores, outside
probability `C e^{-c n}` at most `δ n` of the first `n` shells fail the span envelope
`span(cbox x ρ_{k+1}) ≤ (e^{b+a} - 1) v_{k+1}` for **every** admissible constrained geodesic.
The hypotheses are exactly those of `capped_envelope_chain_density_intrinsic` (owners: Lemma 2.3
`hblock`; §12 local Borel rule `F, hloc`; (13.1) retained cores `Yret` and their moments
§10/SV-13.2; Gaussian unit ratios `R, hgauss` §2/F-0; initial envelope `A₀`), the geometry of
the chain, and the unit relations `u_k ≤ v_{k+1}`, `v_k ≤ v_{k+1} R_{k+1}`. -/
theorem constrained_lemma_13_14_chain {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (localSigma : ℕ → MeasurableSpace Ω)
    (hSigma : ∀ i, localSigma i ≤ ‹MeasurableSpace Ω›)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (color : ℕ → Fin ℓ)
    {p a δ κV : ℝ} (hp : 0 < p) (ha : 0 < a)
    (hblock : ∀ (I : Finset ℕ) (c : Fin ℓ) (F : ℕ → Ω → ℝ≥0∞),
      (∀ i ∈ I.filter (fun i => color i = c), Measurable[localSigma i] (F i)) →
      (∫⁻ ω, ∏ i ∈ I.filter (fun i => color i = c), F i ω ∂μ) ≤
        ∏ i ∈ I.filter (fun i => color i = c),
          (∫⁻ ω, (F i ω) ^ p ∂μ) ^ (1 / p))
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (ev : S → Space d → Space d → ℝ≥0∞)
    (hev : LowerSemicontinuous (fun q : S × (Space d × Space d) => ev q.1 q.2.1 q.2.2))
    (D : Ω → ExtMetric (Space d)) (hval : ∀ ω, Continuous (D ω).val)
    (ξ ε : ℝ) (hε : 0 ≤ ε) (hqa : ε / (1 + ε) ≤ Real.exp (-a))
    (avg : ℕ → Ω → ℝ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k)
    (x : Space d) (ρ : ℕ → ℝ) (hρ : ∀ k, ρ (k + 1) ≤ ρ k)
    (Kg : Set (Space d)) (U : ℕ → Set (Space d)) (hUK : ∀ k, U k ⊆ Kg)
    (hKU : ∀ k, HigherDimLFPP.DGZ.cbox x (ρ k) ⊆ U k)
    (F : ℕ → Ω → S) (hF : ∀ k, Measurable[localSigma k] (F k))
    (hloc : ∀ k, ∀ᵐ ω ∂μ, ∀ y ∈ HigherDimLFPP.DGZ.cbox x (ρ k),
      ∀ z ∈ HigherDimLFPP.DGZ.cbox x (ρ k),
        ev (F k ω) y z = ENNReal.ofReal (Real.exp (-ξ * avg k ω)) * localRho (D ω) (U k) y z)
    (Yret : ℕ → Ω → ℝ≥0∞) (hYretm : ∀ k, AEMeasurable (Yret k) μ)
    (hdom : ∀ k, ∀ᵐ ω ∂μ, localCoreExcess (localRho (D ω) (U k))
      (HigherDimLFPP.DGZ.cbox x (ρ k)) (HigherDimLFPP.DGZ.cbox x (ρ (k + 1)))
      (HigherDimLFPP.DGZ.obox x (ρ k)) ε (c k * Real.exp (ξ * avg k ω)) ≤ Yret k ω)
    (hret : ∀ u : ℝ, 1 ≤ u → ∃ M : ℝ≥0∞, M < ∞ ∧ ∀ k, ∫⁻ ω, Yret k ω ^ u ∂μ ≤ M)
    (R : ℕ → Ω → ℝ) (hR : ∀ k, Measurable (R k)) (hR0 : ∀ k ω, 0 < R k ω)
    (hVlocal : ∀ k, Measurable[localSigma k]
      (fun ω => Real.log (R (k + 1) ω) + Real.log 2))
    (hgauss : ∀ k,
      ∫⁻ ω, ENNReal.ofReal (Real.exp
        (p * (ℓ : ℝ) * 3 * max (Real.log (R (k + 1) ω) + Real.log 2) 0)) ∂μ ≤
          ENNReal.ofReal (Real.exp (p * (ℓ : ℝ) * κV)))
    (A₀ : Ω → ℝ) (hA₀ : Measurable A₀) (hA₀0 : ∀ ω, 0 ≤ A₀ ω) {Cinit : ℝ≥0∞}
    (hinit : ∫⁻ ω, ENNReal.ofReal (Real.exp (3 * Real.log (1 + A₀ ω))) ∂μ ≤ Cinit)
    (v : ℕ → Ω → ℝ) (hv0 : ∀ k ω, 0 ≤ v k ω)
    (hvu : ∀ k ω, c k * Real.exp (ξ * avg k ω) ≤ v (k + 1) ω)
    (hvR : ∀ k ω, v k ω ≤ v (k + 1) ω * R (k + 1) ω) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ n : ℕ,
      μ {ω | δ * n < (((Finset.range n).filter (fun k => ¬ ∀ (P : ℝ → Space d) (L : ℝ),
          ChainAdmissible (D ω) Kg x ρ (v 0 ω * A₀ ω) P L →
          visitSpan P L (HigherDimLFPP.DGZ.cbox x (ρ (k + 1))) ≤
            v (k + 1) ω * (Real.exp (b + a) - 1))).card : ℝ)} ≤
        Cinit ^ ((1 : ℝ) / 3) * ENNReal.ofReal (Real.exp a) *
          ENNReal.ofReal (Real.exp (-(a * δ - (κV + 1) / 3) * n)) := by
  classical
  obtain ⟨Y, A, hY0, hAnn, -, hYeq, hA0, hAs, b, hb, hbound⟩ :=
    capped_envelope_chain_density_intrinsic_nonneg (δ := δ) (Cinit := Cinit) localSigma hSigma hℓ
      color hp ha hblock ev hev D ξ ε avg c hc
      (fun k => HigherDimLFPP.DGZ.cbox x (ρ k)) U (fun k => HigherDimLFPP.DGZ.cbox x (ρ (k + 1)))
      (fun k => HigherDimLFPP.DGZ.obox x (ρ k))
      (fun k => HigherDimLQGMetric.DGZ.isCompact_cbox x (ρ k))
      (fun k => HigherDimLFPP.DGZ.isClosed_cbox x (ρ (k + 1)))
      (fun k => HigherDimLFPP.DGZ.isOpen_obox x (ρ k)) F hF hloc Yret hdom hret R hR hR0 hVlocal
      hgauss A₀ hA₀ hA₀0 hinit
  refine ⟨b, hb, fun n => ?_⟩
  -- the retained cores are a.s. finite, so the cores are a.s. the `ofReal` of `Y`
  have hfin : ∀ k, ∀ᵐ ω ∂μ, Yret k ω < ∞ := by
    intro k
    obtain ⟨M, hM, hMb⟩ := hret 1 le_rfl
    refine ae_lt_top' (hYretm k) (ne_top_of_le_ne_top hM.ne ?_)
    simpa using hMb k
  set good : Ω → Prop := fun ω => ∀ k, ENNReal.ofReal (Y (k + 1) ω) =
      localCoreExcess (localRho (D ω) (U k)) (HigherDimLFPP.DGZ.cbox x (ρ k))
        (HigherDimLFPP.DGZ.cbox x (ρ (k + 1))) (HigherDimLFPP.DGZ.obox x (ρ k)) ε
        (c k * Real.exp (ξ * avg k ω)) with hgooddef
  have hgoodω : ∀ᵐ ω ∂μ, good ω := by
    rw [hgooddef, ae_all_iff]
    intro k
    filter_upwards [hYeq k, hfin k] with ω h1 h2
    exact h1.resolve_right h2.ne
  have hsub : {ω | δ * n < (((Finset.range n).filter (fun k => ¬ ∀ (P : ℝ → Space d) (L : ℝ),
          ChainAdmissible (D ω) Kg x ρ (v 0 ω * A₀ ω) P L →
          visitSpan P L (HigherDimLFPP.DGZ.cbox x (ρ (k + 1))) ≤
            v (k + 1) ω * (Real.exp (b + a) - 1))).card : ℝ)} ⊆
      {ω | δ * n < (((Finset.range n).filter
          (fun k => Real.exp (b + a) - 1 < A (k + 1) ω)).card : ℝ)} ∪ {ω | ¬ good ω} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω
    by_cases hg : good ω
    · left
      rw [Set.mem_ofPred_eq]
      refine lt_of_lt_of_le hω ?_
      have hfilt : ((Finset.range n).filter (fun k => ¬ ∀ (P : ℝ → Space d) (L : ℝ),
          ChainAdmissible (D ω) Kg x ρ (v 0 ω * A₀ ω) P L →
          visitSpan P L (HigherDimLFPP.DGZ.cbox x (ρ (k + 1))) ≤
            v (k + 1) ω * (Real.exp (b + a) - 1))) ⊆
          (Finset.range n).filter (fun k => Real.exp (b + a) - 1 < A (k + 1) ω) := by
        intro k hk
        rw [Finset.mem_filter] at hk ⊢
        refine ⟨hk.1, ?_⟩
        by_contra hA
        push Not at hA
        apply hk.2
        intro P L hadm
        obtain ⟨hP, hamb, hspd, hgeo, hend, htop, -⟩ := hadm
        have hrec : ∀ j, visitSpan P L (HigherDimLFPP.DGZ.cbox x (ρ (j + 1))) ≤
            Real.exp (-a) * visitSpan P L (HigherDimLFPP.DGZ.cbox x (ρ j)) +
              c j * Real.exp (ξ * avg j ω) * Y (j + 1) ω := by
          intro j
          have hu : 0 < c j * Real.exp (ξ * avg j ω) := mul_pos (hc j) (Real.exp_pos _)
          have h1 := constrained_core_shell (hval ω) (hUK j) x (hρ j) hε hu (hY0 (j + 1) ω)
            (hKU j) (hg j).ge hP hamb hspd hgeo (hend j).1 (hend j).2
          have h2 := affine_of_shortcut hε h1
          have hTs0 : 0 ≤ visitSpan P L (HigherDimLFPP.DGZ.cbox x (ρ j)) := visitSpan_nonneg P L _
          have hq0 : 0 ≤ ε / (1 + ε) := div_nonneg hε (by linarith)
          have h3 : (1 - ε / (1 + ε)) * (c j * Real.exp (ξ * avg j ω) * Y (j + 1) ω) ≤
              c j * Real.exp (ξ * avg j ω) * Y (j + 1) ω := by
            nlinarith [mul_nonneg hu.le (hY0 (j + 1) ω)]
          have h4 : ε / (1 + ε) * visitSpan P L (HigherDimLFPP.DGZ.cbox x (ρ j)) ≤
              Real.exp (-a) * visitSpan P L (HigherDimLFPP.DGZ.cbox x (ρ j)) :=
            mul_le_mul_of_nonneg_right hqa hTs0
          linarith
        have h0 : visitSpan P L (HigherDimLFPP.DGZ.cbox x (ρ 0)) ≤ v 0 ω * A 0 ω := by
          rw [hA0]; exact htop
        have hspan := span_le_unit_mul_envelope
          (T := fun j => visitSpan P L (HigherDimLFPP.DGZ.cbox x (ρ j)))
          (u := fun j => c j * Real.exp (ξ * avg j ω)) (v := fun j => v j ω)
          (Y := fun j => Y j ω) (A := fun j => A j ω) (R := fun j => R j ω) (q := Real.exp (-a))
          (Real.exp_pos _).le hrec (fun j => hY0 j ω) (fun j => hvu j ω) (fun j => hvR j ω)
          (fun j => hAs ω j) (fun j => hAnn j ω) h0 (k + 1)
        exact hspan.trans (mul_le_mul_of_nonneg_left hA (hv0 _ _))
      exact_mod_cast Finset.card_le_card hfilt
    · exact Or.inr hg
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ + _ := measure_union_le _ _
    _ = μ {ω | δ * n < (((Finset.range n).filter
          (fun k => Real.exp (b + a) - 1 < A (k + 1) ω)).card : ℝ)} := by
        rw [show μ {ω | ¬ good ω} = 0 from ae_iff.mp hgoodω, add_zero]
    _ ≤ _ := hbound n

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.elapsed_le_internalEDist
#print axioms PositiveQMetric.S15.exists_last_exit
#print axioms PositiveQMetric.S15.exists_first_exit
#print axioms PositiveQMetric.S15.constrained_core_shell
#print axioms PositiveQMetric.S15.constrained_core_nested
#print axioms PositiveQMetric.S15.span_le_unit_mul_envelope
#print axioms PositiveQMetric.S15.capped_envelope_chain_density_intrinsic_nonneg
#print axioms PositiveQMetric.S15.constrained_lemma_13_14_chain
