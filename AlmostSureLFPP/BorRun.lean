import AlmostSureLFPP.BorCouple
import AlmostSureLFPP.BorStep
import AlmostSureLFPP.BorGeom

/-!
# Step C11: the coupled limit

`Dat`: the sequence of cutoffs `fl n g = φ_n(kk g)` on the canonical space `(𝒟'(ℂ), normGFFLaw)`, close to `D` (`near`), with contact in small shells (`sh`).
`Dat.run`: along a subsequence there is a coupling `hN n → h'` with `e^{ψ w_i} T_n(hN n) → Z_i` for all weights `w_i`, and `Z_0` has all properties of `Cfg` and is comparable with `D(kk h')` with a fixed constant.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open LQGMetric (DistC normGFFLaw)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Bor

/-- the normalized cutoff field as a function of the planar field -/
def fl (ψ : ℝ) (κ : ℕ → Mollifier 2) (ε : ℕ → Scale) (a : ℕ → ℝ) (n : ℕ) (g : DistC) : C(Space 2, ℝ) := nfld ψ (a n) (mollifiedField (κ n) (ε n) (kk g))

theorem measurable_fl (ψ : ℝ) (κ : ℕ → Mollifier 2) (ε : ℕ → Scale) (a : ℕ → ℝ) (n : ℕ) : Measurable (fl ψ κ ε a n) := ((measurable_mollifiedField _ _).comp measurable_kk).sub_const _

/-- the pairs `(A,E)` with `C⁻¹A ≤ E ≤ CA` -/
def K1 (C : ℝ) : Set (LSC 2 × LSC 2) := {p | ∀ x, ENNReal.ofReal C⁻¹ * p.1 x ≤ p.2 x ∧ p.2 x ≤ ENNReal.ofReal C * p.1 x}

theorem isClosed_K1 (C : ℝ) : IsClosed (K1 C) := by
  have e : K1 C = (fun p : LSC 2 × LSC 2 => (fun _ : ℕ => p)) ⁻¹' KComp 2 C := by ext p; exact ⟨fun h _ => h, fun h => h 0⟩
  rw [e]
  exact (Bct.isClosed_KComp C).preimage (continuous_pi fun _ => continuous_id)

structure Dat (ψ q : ℝ) (D : Distribution 2 → LSCMetric (Space 2)) (f : ℕ → C(Space 2, ℝ)) (κ : ℕ → Mollifier 2) (ε : ℕ → Scale) (a ρ : ℕ → ℝ) (CE Cs : ℝ) : Prop where
  pos : 0 < ψ
  ch : IsCh 2 ψ q
  lqg : IsLQGMetric ψ q D
  a0 : ∀ n, 0 < a n
  ρ0 : ∀ n, 0 ≤ ρ n
  supp : ∀ n, tsupport (κ n).1 ⊆ Metric.closedBall 0 (ρ n)
  small : Tendsto (fun n => (ε n).1 * (1 + ρ n)) atTop (𝓝 0)
  dir : IsDir f
  bdd : ∀ i, ∃ B, ∀ x, |f i x| ≤ B
  C1 : 1 ≤ CE
  Cs0 : 0 ≤ Cs
  near : ∀ V : Set (LSC 2 × LSC 2), IsOpen V → K1 CE ⊆ V → Tendsto (fun n => normGFFLaw {g | (A0 D (f 0) g, pLSC ψ (fl ψ κ ε a n g + f 0)) ∉ V}) atTop (𝓝 0)
  sh : ∃ c : ℕ → ℝ, ∀ R m : ℕ, 2 ≤ m → ∀ᶠ n in atTop, normGFFLaw {g | ¬ Prt.Shells (pathMet ψ (fl ψ κ ε a n g)) m R Cs} ≤ ENNReal.ofReal (c R * rad m)

variable {ψ q : ℝ} {D : Distribution 2 → LSCMetric (Space 2)} {f : ℕ → C(Space 2, ℝ)} {κ : ℕ → Mollifier 2} {ε : ℕ → Scale} {a ρ : ℕ → ℝ} {CE Cs : ℝ}

theorem Dat.sub (h : Dat ψ q D f κ ε a ρ CE Cs) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) : Dat ψ q D f (fun n => κ (s n)) (fun n => ε (s n)) (fun n => a (s n)) (fun n => ρ (s n)) CE Cs where
  pos := h.pos
  ch := h.ch
  lqg := h.lqg
  a0 _ := h.a0 _
  ρ0 _ := h.ρ0 _
  supp _ := h.supp _
  small := h.small.comp hs
  dir := h.dir
  bdd := h.bdd
  C1 := h.C1
  Cs0 := h.Cs0
  near V hV hK := (h.near V hV hK).comp hs
  sh := let ⟨c, hc⟩ := h.sh; ⟨c, fun R m hm => hs.eventually (hc R m hm)⟩

/-- the weights `0, f_0, f_1, …` -/
def wt (f : ℕ → C(Space 2, ℝ)) (i : ℕ) : C(Space 2, ℝ) := Nat.casesOn i 0 f

local instance borMeasurableSpaceLSC' : MeasurableSpace (LSC 2) := borel _
local instance borBorelSpaceLSC' : BorelSpace (LSC 2) := ⟨rfl⟩

/-- the weighted cutoff metrics -/
def XX (ψ : ℝ) (f : ℕ → C(Space 2, ℝ)) (κ : ℕ → Mollifier 2) (ε : ℕ → Scale) (a : ℕ → ℝ) (n : ℕ) (g : DistC) : ℕ → LSC 2 := fun i => pLSC ψ (fl ψ κ ε a n g + wt f i)

theorem measurable_XX (n : ℕ) : Measurable (XX ψ f κ ε a n) := measurable_pi_iff.2 fun _ => (Ner.measurable_pLSC ψ).comp ((measurable_fl ψ κ ε a n).add_const _)

/-- **the coupled limit** -/
structure Run (ψ : ℝ) (D : Distribution 2 → LSCMetric (Space 2)) (f : ℕ → C(Space 2, ℝ)) (κ : ℕ → Mollifier 2) (ε : ℕ → Scale) (a : ℕ → ℝ) (C : ℝ) {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') (hN : ℕ → Ω' → DistC) (h' : Ω' → DistC) (Z : Ω' → ℕ → LSC 2) : Prop where
  coup : Coup P' normGFFLaw hN h'
  nrm : SupercriticalLQGUniqueness.IsNormalizedWholePlaneGFF h' P'
  mZ : Measurable Z
  lim : ∀ᵐ ω ∂P', Tendsto (fun n => XX ψ f κ ε a n (hN n ω)) atTop (𝓝 (Z ω))
  cfg : ∀ᵐ ω ∂P', Cfg ψ (fun n => fl ψ κ ε a n (hN n ω)) (Z ω 0) (D (kk (h' ω)))
  comp : ∀ᵐ ω ∂P', ∀ p, D (kk (h' ω)) p ≤ ENNReal.ofReal C * Z ω 0 p ∧ Z ω 0 p ≤ ENNReal.ofReal C * D (kk (h' ω)) p

theorem Dat.run (h : Dat ψ q D f κ ε a ρ CE Cs) {B : ℝ} (hB : ∀ x, |f 0 x| ≤ B) : ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (_ : StandardBorelSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P') (hN : ℕ → Ω' → DistC) (h' : Ω' → DistC) (Z : Ω' → ℕ → LSC 2),
    Run ψ D f (fun n => κ (s n)) (fun n => ε (s n)) (fun n => a (s n)) (Real.exp (ψ * B) * CE * Real.exp (ψ * B)) P' hN h' Z := by
  classical
  have : IsProbabilityMeasure normGFFLaw := isProb
  have : CompactSpace (LSC 2) := (Appendix.epigraph_topology (Space 2 × Space 2)).1
  have : TopologicalSpace.MetrizableSpace (LSC 2) := (Appendix.epigraph_topology (Space 2 × Space 2)).2.1
  let bad : ℕ → ℕ × ℕ → Set DistC := fun n p => toMeasurable normGFFLaw {g | ¬ Prt.Shells (pathMet ψ (fl ψ κ ε a n g)) p.1 p.2 Cs}
  have hbad : ∀ n p, MeasurableSet (bad n p) := fun n p => measurableSet_toMeasurable _ _
  obtain ⟨s, hs, Ω', i1, i2, P', i3, hN, h', Z, c1, c2, c3, c4, c5, c6⟩ := couple (T := (ℕ → LSC 2) × (ℕ × ℕ → Bool)) (fun n g => (XX ψ f κ ε a n g, fun p => decide (g ∈ bad n p)))
    fun n => (measurable_XX n).prodMk (measurable_pi_iff.2 fun p => measurable_to_bool (by
      have e : (fun g => decide (g ∈ bad n p)) ⁻¹' {true} = bad n p := by ext g; simp
      rw [e]; exact hbad n p))
  have hc : Coup P' normGFFLaw hN h' := ⟨c1, c4.1.measurable, c3, by
    have := SupercriticalLQGUniqueness.map_eq_of_candidate_normalized c4 isNorm_id
    rwa [Measure.map_id] at this, c5⟩
  have hd := h.sub hs.tendsto_atTop
  have hlim : ∀ᵐ ω ∂P', Tendsto (fun n => XX ψ f κ ε a (s n) (hN n ω)) atTop (𝓝 (Z ω).1) := c6.mono fun ω hω => hω.fst_nhds
  obtain ⟨c, hsh⟩ := hd.sh
  have hshell : ∀ᵐ ω ∂P', ∀ R : ℕ, ∀ᶠ m in atTop, ∀ᶠ n in atTop, hN n ω ∉ bad (s n) (m, R) :=
    shells_limit hc (bad := fun n => bad (s n)) (fun n => hbad _) (c := c) (fun R m hm => (hsh R m hm).mono fun n hn => by
      change normGFFLaw (toMeasurable _ _) ≤ _
      rw [measure_toMeasurable]; exact hn) (b := fun ω p => (Z ω).2 p = true) (c6.mono fun ω hω p => by
        have h0 := (tendsto_pi_nhds.1 hω.snd_nhds) p
        rw [nhds_discrete] at h0
        have h1 : ∀ᶠ n in atTop, decide (hN n ω ∈ bad (s n) p) = (Z ω).2 p := tendsto_pure.1 h0
        exact h1.mono fun n hn => by rw [← hn, decide_eq_true_iff])
  -- comparison
  have hK : ∀ᵐ ω ∂P', (A0 D (f 0) (h' ω), (Z ω).1 1) ∈ K1 CE :=
    hc.near_limit (measurable_A0 h.lqg (f 0)) (Y := fun n g => XX ψ f κ ε a (s n) g 1) (fun n => (measurable_pi_apply 1).comp (measurable_XX _)) (isClosed_K1 CE) hd.near (Z := fun ω => (Z ω).1 1) (hlim.mono fun ω hω => (tendsto_pi_nhds.1 hω) 1)
  have hgeo : ∀ᵐ ω ∂P', _ := ae_of_ae_map hc.m'.aemeasurable (by rw [hc.l']; exact ae_geom h.pos h.ch h.lqg)
  have hA0 : ∀ᵐ ω ∂P', _ := ae_of_ae_map hc.m'.aemeasurable (by rw [hc.l']; exact ae_A0 h.lqg (f 0))
  have hlim0 : ∀ᵐ ω ∂P', Tendsto (fun n => pLSC ψ (fl ψ κ ε a (s n) (hN n ω))) atTop (𝓝 ((Z ω).1 0)) := hlim.mono fun ω hω => by
    have := (tendsto_pi_nhds.1 hω) 0
    simpa only [XX, show wt f 0 = 0 from rfl, add_zero] using this
  have hcomp : ∀ᵐ ω ∂P', ∀ p, D (kk (h' ω)) p ≤ ENNReal.ofReal (Real.exp (ψ * B) * CE * Real.exp (ψ * B)) * (Z ω).1 0 p ∧ (Z ω).1 0 p ≤ ENNReal.ofReal (Real.exp (ψ * B) * CE * Real.exp (ψ * B)) * D (kk (h' ω)) p := by
    filter_upwards [hK, hgeo, hA0, hlim, hlim0] with ω k1 k2 k3 k4 k5
    exact comp_final h.pos (Lcz.regular_of_curves _ k2.1 k2.2.1) h.C1 hB k5 ((tendsto_pi_nhds.1 k4) 1) fun p => by rw [← k3.1 p]; exact k1 p
  refine ⟨s, hs, Ω', i1, i2, P', i3, hN, h', fun ω => (Z ω).1, hc, c4, measurable_fst.comp c2, hlim, ?_, hcomp⟩
  filter_upwards [hcomp, hgeo, hlim0, hshell] with ω k1 k2 k3 k4
  refine ⟨h.pos, k3, ⟨Real.exp (ψ * B) * CE * Real.exp (ψ * B), by have := h.C1; positivity, k1⟩, k2.2.1, k2.2.2.1, ⟨Cs, h.Cs0, fun R => (k4 R).mono fun m hm => hm.mono fun n hn => ?_⟩⟩
  by_contra hno
  exact hn (subset_toMeasurable _ _ hno)

end AlmostSureLFPP.Bor
