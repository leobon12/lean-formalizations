import PositiveQMetric.S17.CutShortcut
import PositiveQMetric.S17.ContactCharts

/-!
# SV-17.12: the gate-chart universal conclusion from recorded annuli

Definition 13.24(4) and Lemma 13.25, paper pp. 73–74, text lines 3896–3900
and 3944–3947: "For each gate, finitely many successful annuli with disjoint
buffers and short reference germs, certifying actual-contact access below `δ`
to the corresponding leaf or cut arc for every local arm of the prescribed
length bound." The universal conclusion `GateAccessProperty` is *proved* here
from the literal all-arm successes (`S15.AllArmAnnulus`) of the recorded
annuli and an actual reference germ, as in SV-17.10: the arm and the reference
cross every annulus; their crossing subarms lie in disjoint buffers, so some
annulus has combined crossing mass at most `(ref + T)/N`; its connector and the
initial reference piece give access `≤ ref + C₀ (ref + T)/N ≤ δ₀` inside the
compact connector constraint. The contact set is the closed test
`closedGateAccessSet` (compact by A.2).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric.S17

/-- A reversed curve has the same metric length and is again a curve. -/
theorem isCurve_reverse {X : Type*} (E : ExtMetric X) {P : ℝ → X} {a b : ℝ}
    (hP : E.IsCurve P a b) : E.IsCurve (fun t => P (a + b - t)) a b := by
  refine ⟨hP.1, ?_⟩
  have hmap : MapsTo (fun t : ℝ => a + b - t) (Icc a b) (Icc a b) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  exact hP.2.comp (by fun_prop) hmap

theorem len_reverse {X : Type*} (E : ExtMetric X) (P : ℝ → X) {a b : ℝ} (hab : a ≤ b) :
    E.len (fun t => P (a + b - t)) a b = E.len P a b :=
  curveLength_reverse (E.pt ∘ P) hab

/-- One orientation (hole to outside) of the gate-chart conclusion. -/
theorem gateAccess_of_annuli_forward {d N : ℕ} (E : ExtMetric (Space d)) (hN : 0 < N)
    (geometry : Fin N → S16ClippedAnnulusGeometry d)
    (hdisj : Pairwise (fun i j => Disjoint (geometry i).working (geometry j).working))
    {outer hole K J H : Set (Space d)} {C0 ref T δ₀ : ℝ} (hC0 : 0 ≤ C0)
    (hholeIn : ∀ i, hole ⊆ {z | (geometry i).radial z ≤ (geometry i).innerRadius})
    (houterIn : ∀ i, (geometry i).outerFill ⊆ outer)
    (hworkJ : ∀ i, (geometry i).working ⊆ J) (hJK : J ⊆ K)
    (hsucc : ∀ i, S15.AllArmAnnulus E {z | (geometry i).radial z ≤ (geometry i).innerRadius}
      {z | (geometry i).radial z < (geometry i).outerRadius} (geometry i).working univ C0)
    (R : ℝ → Space d) {tR : ℝ} (hR : E.IsCurve R 0 tR) (hRc : ContinuousOn R (Icc 0 tR))
    (hR0 : ∀ i, (geometry i).radial (R 0) < (geometry i).innerRadius)
    (hRexit : ∀ i, R tR ∉ {z | (geometry i).radial z < (geometry i).outerRadius})
    (hRK : MapsTo R (Icc 0 tR) K) (hRH : R 0 ∈ H) (hHK : H ⊆ K)
    (hRlen : E.len R 0 tR ≤ ENNReal.ofReal ref) (href : 0 ≤ ref)
    (hnum : ref + C0 * (ref + T) / N ≤ δ₀)
    (P : ℝ → Space d) {a b : ℝ} (hab : a ≤ b) (hPc : ContinuousOn P (Icc a b))
    (hP : E.IsCurve P a b) (hPlen : E.len P a b ≤ ENNReal.ofReal T) (hT : 0 ≤ T)
    (hPa : P a ∈ hole) (hPb : P b ∉ outer) :
    ∃ s ∈ Icc a b, P s ∈ closedGateAccessSet E K J H δ₀ := by
  classical
  let g : FiniteAnnularGateChart d univ (R 0) N :=
    ⟨geometry, hR0, fun _ => subset_univ _, hdisj⟩
  have hPout : ∀ i, P b ∉ g.outer i := by
    intro i h
    apply hPb
    apply houterIn i
    simp only [FiniteAnnularGateChart.outer, S16ClippedAnnulusGeometry.outerFill,
      mem_ofPred_eq] at h ⊢
    exact h.le
  have hRcross (i : Fin N) := g.extract_crossing i E hR hRc
    (show R 0 ∈ g.hole i from (hR0 i).le) (hRexit i)
  have hPcross (i : Fin N) := g.extract_crossing i E hP hPc (hholeIn i hPa) (hPout i)
  choose rs rt hrs using hRcross
  choose ps pt hps using hPcross
  have hRfin : E.len R 0 tR < ∞ := hRlen.trans_lt ENNReal.ofReal_lt_top
  have hPfin : E.len P a b < ∞ := hPlen.trans_lt ENNReal.ofReal_lt_top
  have hRifin (i : Fin N) : E.len R (rs i) (rt i) ≠ ∞ :=
    ne_of_lt ((curveLength_mono (E.pt ∘ R) (hrs i).1 (hrs i).2.2.1).trans_lt hRfin)
  have hPifin (i : Fin N) : E.len P (ps i) (pt i) ≠ ∞ :=
    ne_of_lt ((curveLength_mono (E.pt ∘ P) (hps i).1 (hps i).2.2.1).trans_lt hPfin)
  have hRsum : ∑ i, E.len R (rs i) (rt i) ≤ E.len R 0 tR :=
    S11.B_sum_disjoint_lengths_le (E.pt ∘ R) Finset.univ rs rt
      (fun i _ => ⟨(hrs i).1, (hrs i).2.1.le, (hrs i).2.2.1⟩)
      (fun i _ j _ hij => Set.disjoint_left.mpr fun t hti htj => Set.disjoint_left.mp
        (hdisj hij) ((hrs i).2.2.2.2.1 hti) ((hrs j).2.2.2.2.1 htj))
  have hPsum : ∑ i, E.len P (ps i) (pt i) ≤ E.len P a b :=
    S11.B_sum_disjoint_lengths_le (E.pt ∘ P) Finset.univ ps pt
      (fun i _ => ⟨(hps i).1, (hps i).2.1.le, (hps i).2.2.1⟩)
      (fun i _ j _ hij => Set.disjoint_left.mpr fun t hti htj => Set.disjoint_left.mp
        (hdisj hij) ((hps i).2.2.2.2.1 hti) ((hps j).2.2.2.2.1 htj))
  let mass : Fin N → ℝ := fun i =>
    (E.len R (rs i) (rt i)).toReal + (E.len P (ps i) (pt i)).toReal
  have hRreal : ∑ i, (E.len R (rs i) (rt i)).toReal ≤ ref := by
    rw [← ENNReal.toReal_sum (fun i _ => hRifin i)]
    simpa only [ENNReal.toReal_ofReal href] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hRsum.trans hRlen)
  have hPreal : ∑ i, (E.len P (ps i) (pt i)).toReal ≤ T := by
    rw [← ENNReal.toReal_sum (fun i _ => hPifin i)]
    simpa only [ENNReal.toReal_ofReal hT] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hPsum.trans hPlen)
  have hsum : ∑ i, mass i ≤ ref + T := by
    simpa only [mass, Finset.sum_add_distrib] using add_le_add hRreal hPreal
  obtain ⟨i, hi⟩ := S15.exists_arm_le_average hN mass hsum
  obtain ⟨u, hu, v, hv, γ, e, f, hγ, hγin, hγe, hγf, hγlen⟩ :=
    hsucc i R P (rs i) (rt i) (ps i) (pt i) (hrs i).2.2.2.1 (hps i).2.2.2.1
      (hRc.mono (Icc_subset_Icc (hrs i).1 (hrs i).2.2.1))
      (hPc.mono (Icc_subset_Icc (hps i).1 (hps i).2.2.1))
      (lt_top_iff_ne_top.mpr (hRifin i)) (lt_top_iff_ne_top.mpr (hPifin i))
      (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
      (hrs i).2.2.2.2.2.1 (hrs i).2.2.2.2.2.2 (hps i).2.2.2.2.2.1 (hps i).2.2.2.2.2.2
  have hvI : v ∈ Icc a b := Icc_subset_Icc (hps i).1 (hps i).2.2.1 hv
  have huI : u ∈ Icc (0 : ℝ) tR := Icc_subset_Icc (hrs i).1 (hrs i).2.2.1 hu
  have hγK : MapsTo γ (Icc e f) K := fun r hr => hJK (hworkJ i (hγin hr).1)
  have hPvJ : P v ∈ J := by rw [← hγf]; exact hworkJ i (hγin (right_mem_Icc.mpr hγ.1)).1
  -- the two actual pieces of the access path
  have h1 : internalEDist (E.pt '' K) (E.pt (R 0)) (E.pt (R u)) ≤ ENNReal.ofReal ref := by
    have := E.internal_le_len K (P := R) (a := 0) (b := u) ⟨huI.1, hR.2.mono
      (Icc_subset_Icc le_rfl huI.2)⟩ (hRK.mono_left (Icc_subset_Icc le_rfl huI.2))
    exact this.trans ((curveLength_mono (E.pt ∘ R) le_rfl huI.2).trans hRlen)
  have h2 : internalEDist (E.pt '' K) (E.pt (R u)) (E.pt (P v)) ≤
      ENNReal.ofReal (C0 * mass i) := by
    have this : internalEDist (E.pt '' K) (E.pt (γ e)) (E.pt (γ f)) ≤ E.len γ e f :=
      E.internal_le_len K hγ hγK
    rw [hγe, hγf] at this
    refine this.trans (hγlen.trans ?_)
    rw [ENNReal.ofReal_mul hC0]
    refine mul_le_mul' le_rfl ?_
    dsimp [mass]
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hRifin i), ENNReal.ofReal_toReal (hPifin i)]
  have hmass0 : 0 ≤ mass i := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have htotal : internalEDist (E.pt '' K) (E.pt (P v)) (E.pt (R 0)) ≤ ENNReal.ofReal δ₀ := by
    rw [internalEDist_comm]
    refine (internalEDist_triangle _ _ (E.pt (R u)) _).trans ((add_le_add h1 h2).trans ?_)
    rw [← ENNReal.ofReal_add href (mul_nonneg hC0 hmass0)]
    apply ENNReal.ofReal_le_ofReal
    have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have : C0 * mass i ≤ C0 * (ref + T) / N := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hi hC0
    linarith
  refine ⟨v, hvI, hPvJ, R 0, hRH, ?_⟩
  rw [constrainedSpeedInf_eq_internal E K ⟨P v, hJK hPvJ⟩ ⟨R 0, hHK hRH⟩]
  exact htotal

/-- SV-17.12: the gate-chart universal conclusion (`GateAccessProperty`) at
cutoff `T` follows from the recorded successful annuli, the reference germ and
the numerical choice `ref + C₀ (ref + T)/N ≤ δ₀`. Both orientations: the
second is the first applied to the reversed actual arm. -/
theorem gateAccess_of_annuli {d N : ℕ} (E : ExtMetric (Space d)) (hN : 0 < N)
    (geometry : Fin N → S16ClippedAnnulusGeometry d)
    (hdisj : Pairwise (fun i j => Disjoint (geometry i).working (geometry j).working))
    {outer hole K J H : Set (Space d)} {C0 ref T δ₀ : ℝ} (hC0 : 0 ≤ C0)
    (hholeIn : ∀ i, hole ⊆ {z | (geometry i).radial z ≤ (geometry i).innerRadius})
    (houterIn : ∀ i, (geometry i).outerFill ⊆ outer)
    (hworkJ : ∀ i, (geometry i).working ⊆ J) (hJK : J ⊆ K)
    (hsucc : ∀ i, S15.AllArmAnnulus E {z | (geometry i).radial z ≤ (geometry i).innerRadius}
      {z | (geometry i).radial z < (geometry i).outerRadius} (geometry i).working univ C0)
    (R : ℝ → Space d) {tR : ℝ} (hR : E.IsCurve R 0 tR) (hRc : ContinuousOn R (Icc 0 tR))
    (hR0 : ∀ i, (geometry i).radial (R 0) < (geometry i).innerRadius)
    (hRexit : ∀ i, R tR ∉ {z | (geometry i).radial z < (geometry i).outerRadius})
    (hRK : MapsTo R (Icc 0 tR) K) (hRH : R 0 ∈ H) (hHK : H ⊆ K)
    (hRlen : E.len R 0 tR ≤ ENNReal.ofReal ref) (href : 0 ≤ ref) (hT : 0 ≤ T)
    (hnum : ref + C0 * (ref + T) / N ≤ δ₀) :
    GateAccessProperty E outer hole (closedGateAccessSet E K J H δ₀) T := by
  intro P a b hab hPc hP hPlen hcase
  rcases hcase with ⟨hPa, hPb, -⟩ | ⟨hPa, hPb, -⟩
  · -- reverse the actual arm
    have hPc' : ContinuousOn (fun t => P (a + b - t)) (Icc a b) := by
      have hmap : MapsTo (fun t : ℝ => a + b - t) (Icc a b) (Icc a b) := fun t ht =>
        ⟨by linarith [ht.2], by linarith [ht.1]⟩
      exact hPc.comp (by fun_prop) hmap
    obtain ⟨s, hs, hsΓ⟩ := gateAccess_of_annuli_forward E hN geometry hdisj hC0 hholeIn
      houterIn hworkJ hJK hsucc R hR hRc hR0 hRexit hRK hRH hHK hRlen href hnum
      (fun t => P (a + b - t)) hab hPc' (isCurve_reverse E hP)
      (by rw [len_reverse E P hab]; exact hPlen) hT
      (by simpa only [add_sub_cancel_left] using hPb)
      (by simpa only [add_sub_cancel_right] using hPa)
    exact ⟨a + b - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, hsΓ⟩
  · exact gateAccess_of_annuli_forward E hN geometry hdisj hC0 hholeIn houterIn hworkJ hJK
      hsucc R hR hRc hR0 hRexit hRK hRH hHK hRlen href hnum P hab hPc hP hPlen hT hPa hPb

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.gateAccess_of_annuli_forward
#print axioms PositiveQMetric.S17.gateAccess_of_annuli
