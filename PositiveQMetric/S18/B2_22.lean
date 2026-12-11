import PositiveQMetric.S18.B2_Inputs
import PositiveQMetric.S18.B_23
import PositiveQMetric.S01.Scaling
import PositiveQMetric.Metric.Length
import PositiveQMetric.Metric.Weighted
import PositiveQMetric.Assembly.Vocab
import HigherDimLQGMetric.Sec8b.CMFinite
import HigherDimLQGMetric.Field.LGFPlusCont
import HigherDimLQGMetric.Sphere.Conv
import HigherDimLQGMetric.CM.Holder

/-!
# SV-18.22: Gaussian/Hölder estimate including pinning (second backward prover)

Blueprint `SV-18.22`, Proposition 13.31, the displayed unnumbered Gaussian
bound after (13.31), paper text lines 4482–4497 (PDF p. 84):

> Each of the fixed finite smooth compact profiles has a common Cameron–Martin
> bound `M₀` under every translation and dilation. For `|Z| ≤ k` the sum `f_Z`
> has bound `kM₀`, even for varying radii, by `IsCMBounded.sum`. [...]
> Completed-field events `A_Z` use Borel representatives; Gaussian equivalence
> transfers all null exceptions under the finitely many shifts. The library's
> pinned shift is `f_Z` minus its unit-sphere mean. All normalized events,
> units and selector inputs are invariant under the resulting common constant
> Weyl factor, so its shifted count is `B_m`.

The Gaussian/Hölder arithmetic itself is already checked (forward prover's
`cm_holder_count_alpha`, `gaussian_count_power_decay`; PR-SV-18-B's
`s18_actual_output_count_moment`, `s18_output_moment_of_pinned_count`). This
file proves the remaining clauses quoted above:

* `s18b2_profile_sum_cmBounded` — one CM bound `kM₀` for every sum of at most
  `k` translated/dilated profiles from a fixed finite smooth compact family,
  with independent radii and centres;
* `s18b2_ae_mem_iff_of_null`, `s18b2_ae_shiftNorm_mem_iff_of_null` — a
  completed event and its Borel representative agree almost surely both at `h`
  and at every CM shift of `h` (Gaussian equivalence, `map_shiftNorm_ac`);
* `s18b2_addConst_eq_scale`, `s18b2_preStrong_addConst_scale` — the constant
  Weyl factor: `D_{g+c} = e^{ξc} D_g` from the Weyl identity and the length
  property, almost surely at every shifted field `h+F` for a Definition 1.1
  pre-strong rule;
* `s18b2_sphereUnit_addConst`, `s18b2_ae_unit_addConst` — sphere-average
  units scale by the same factor;
* `s18b2_event_addConst_iff`, `s18b2_hinv_of_normalized` — every event that is
  a jointly scale-invariant predicate of the two metrics and the units is
  invariant under adding a constant, hence pinned and unpinned shifted events
  agree almost surely;
* `s18b2_pinned_count_of_unpinned` — SV-18.21's unpinned count of completed
  events (`S18UnpinnedShiftedCountInput`) gives PR-SV-18-B's
  `S18PinnedShiftedCountInput` for the Borel representatives;
* `s18b2_output_moment_completed` — SV-18.22's conclusion
  `q^m E A_m ≤ C ε^(γm)` for the literal completed counts
  `A_m(h) = #{Z : h ∈ A_Z}` (`S18OutputMomentInput`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open HigherDimLQGMetric
open scoped ENNReal

namespace PositiveQMetric

/-! ## Cameron–Martin bound of the summed profiles -/

/-- SV-18.22: a fixed finite family of smooth compactly supported (signed)
profiles has one Cameron–Martin bound `M₀` after every translation and
dilation, and any sum of at most `k` such placed profiles, with arbitrary
independent radii and centres, has bound `k M₀`. -/
theorem s18b2_profile_sum_cmBounded {d : ℕ} (hd : 1 ≤ d) {J : ℕ}
    (prof : ℕ → C(Space d, ℝ))
    (hprof : ∀ j < J, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (prof j) ∧
      HasCompactSupport (prof j)) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ {L : Type*} (Z : Finset L) (j : L → ℕ) (ρ : L → ℝ)
      (z : L → Space d) (k : ℕ), (∀ i ∈ Z, j i < J) → (∀ i ∈ Z, 0 < ρ i) →
      Z.card ≤ k →
      IsCMBounded (⇑(∑ i ∈ Z, bumpAt (prof (j i)) (ρ i) (z i))) ((k : ℝ) * M₀) := by
  obtain ⟨M₀, hM₀, hcm⟩ := s7b_exists_cm_uniform hd prof hprof
  refine ⟨M₀, hM₀, ?_⟩
  intro L Z j ρ z k hj hρ hk
  have hsum : IsCMBounded (fun x => ∑ i ∈ Z, bumpAt (prof (j i)) (ρ i) (z i) x)
      (∑ _i ∈ Z, M₀) :=
    IsCMBounded.sum Z (fun i _ => (bumpAt (prof (j i)) (ρ i) (z i)).continuous)
      (fun i hi => hcm (j i) (hj i hi) (ρ i) (hρ i hi) (z i))
  have hcard : (∑ _i ∈ Z, M₀) = Z.card * M₀ := by simp
  have heq : (⇑(∑ i ∈ Z, bumpAt (prof (j i)) (ρ i) (z i)) : Space d → ℝ) =
      fun x => ∑ i ∈ Z, bumpAt (prof (j i)) (ρ i) (z i) x := by
    funext x
    simp only [ContinuousMap.coe_sum, Finset.sum_apply]
  rw [heq]
  rw [hcard] at hsum
  exact hsum.mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hM₀)

/-! ## Borel representatives under the finitely many shifts -/

/-- A set and a representative differing inside a null set agree almost surely
along any random point. -/
theorem s18b2_ae_mem_iff_of_null {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : Ω → Distribution d} (A A' N : Set (Distribution d))
    (hdiff : symmDiff A A' ⊆ N) (hnull : P {ω | g ω ∈ N} = 0) :
    ∀ᵐ ω ∂P, (g ω ∈ A ↔ g ω ∈ A') := by
  have hout : ∀ᵐ ω ∂P, g ω ∉ N := by
    rw [ae_iff]
    simpa only [not_not] using hnull
  filter_upwards [hout] with ω hω
  have hn : g ω ∉ symmDiff A A' := fun hm => hω (hdiff hm)
  rw [Set.mem_symmDiff] at hn
  tauto

/-- SV-18.22, "Gaussian equivalence transfers all null exceptions": if a
completed event `A` differs from its Borel representative `A'` inside a
measurable `h`-null set, the two also agree almost surely at the
Cameron–Martin shift `shiftNorm h F` (mutual absolute continuity,
`map_shiftNorm_ac`). -/
theorem s18b2_ae_shiftNorm_mem_iff_of_null {d : ℕ} (hd : 2 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → Distribution d} (hh : IsNormalizedLGF h P)
    (F : C(Space d, ℝ)) {M : ℝ} (hF : IsCMBounded F M)
    (A A' N : Set (Distribution d)) (hN : MeasurableSet N)
    (hdiff : symmDiff A A' ⊆ N) (hnull : P {ω | h ω ∈ N} = 0) :
    ∀ᵐ ω ∂P, (shiftNorm (h ω) F ∈ A ↔ shiftNorm (h ω) F ∈ A') := by
  have hmShift : Measurable (fun ω => shiftNorm (h ω) F) :=
    (measurable_addConst_left _).comp ((measurable_addFun_left F).comp hh.1.measurable)
  have hmap : P.map h N = 0 := by
    rw [Measure.map_apply hh.1.measurable hN]
    exact hnull
  have hshift0 : P.map (fun ω => shiftNorm (h ω) F) N = 0 :=
    (map_shiftNorm_ac hd hh F hF).1 hmap
  rw [Measure.map_apply hmShift hN] at hshift0
  exact s18b2_ae_mem_iff_of_null (g := fun ω => shiftNorm (h ω) F) A A' N hdiff hshift0

/-! ## The common constant Weyl factor -/

/-- `D_{g+c} = e^{ξc} D_g` from the Weyl identity at `g` (Definition 1.1(iii))
and the length property of `D_g`: a constant weight multiplies the internal
metric of `univ`, which is `D_g` itself for a length metric. -/
theorem s18b2_addConst_eq_scale {d : ℕ} {ξ : ℝ}
    (D : Distribution d → ExtMetric (Space d)) (g : Distribution d)
    (hW : ∀ (f : C(Space d, ℝ)) (x y : Space d),
      D (addFun g f) (x, y) =
        (D g).weightedDistOn (fun z => Real.exp (ξ * f z)) univ (x, y))
    (hL : (D g).IsLength) (c : ℝ) :
    D (addConst g c) = (D g).scale (Real.exp (ξ * c)) (Real.exp_pos _) := by
  ext ⟨x, y⟩
  rw [ExtMetric.scale_apply]
  have h1 := hW (ContinuousMap.const (Space d) c) x y
  simp only [ContinuousMap.const_apply] at h1
  have h2 := (D g).weightedDistOn_const univ (Real.exp_pos (ξ * c))
    ⟨x, mem_univ x⟩ ⟨y, mem_univ y⟩
  change D (addFun g (ContinuousMap.const (Space d) c)) (x, y) = _
  rw [h1]
  calc (D g).weightedDistOn (fun _ => Real.exp (ξ * c)) univ (x, y)
      = ENNReal.ofReal (Real.exp (ξ * c)) *
          (D g).internal univ (⟨x, mem_univ x⟩, ⟨y, mem_univ y⟩) := h2
    _ = ENNReal.ofReal (Real.exp (ξ * c)) * D g (x, y) := by
        rw [(D g).internal_univ hL x y]

/-- For a Definition 1.1 pre-strong rule, almost surely at the shifted field
`h + F` (an LGF plus a deterministic continuous function), adding any constant
multiplies the metric by the common Weyl factor. -/
theorem s18b2_preStrong_addConst_scale {p : Assembly.Parameters} {D : Assembly.Rule p}
    (hD : Assembly.PreStrong p D)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → Distribution p.d} (hh : IsNormalizedLGF h P) (F : C(Space p.d, ℝ)) :
    ∀ᵐ ω ∂P, ∀ c : ℝ, (D (addConst (addFun (h ω) F) c)).toExtMetric =
      (D (addFun (h ω) F)).toExtMetric.scale (Real.exp (p.ξ.1 * c)) (Real.exp_pos _) := by
  have hg : IsLGFPlusCont (fun ω => addFun (h ω) F) P :=
    hh.1.isLGFPlusCont.addFun (measurable_const (a := F))
  filter_upwards [hD.weyl P _ hg, hD.length P _ hg] with ω hW hL c
  exact s18b2_addConst_eq_scale (fun g => (D g).toExtMetric) (addFun (h ω) F)
    (fun f x y => hW f x y) hL c

/-- The literal unit `c_r exp(ξ h_r(z))` (for a strong assignment
`c_r = r^(ξQ)`, i.e. `S13.crossingUnit`) scales by `e^{ξc}` when the constant
`c` is added, wherever the sphere averages converge. -/
theorem s18b2_sphereUnit_addConst {d : ℕ} (hd : 1 ≤ d) {ξ κ r : ℝ}
    {g : Distribution d} {z : Space d}
    (hconv : ∃ a, Tendsto (sphereAvgSeq g r z) atTop (𝓝 a)) (c : ℝ) :
    κ * Real.exp (ξ * sphereAvg (addConst g c) r z) =
      Real.exp (ξ * c) * (κ * Real.exp (ξ * sphereAvg g r z)) := by
  obtain ⟨a, ha⟩ := hconv
  rw [sphereAvg_addConst_of_tendsto hd ha c, mul_add, Real.exp_add]
  ring

/-- Units of the form `κ_j exp(ξ h_{ρ_j}(z_j))` at countably many sites, at the
shifted field `h + F`: almost surely, adding any constant multiplies every unit
by `e^{ξc}`. -/
theorem s18b2_ae_unit_addConst {d : ℕ} (hd : 2 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → Distribution d} (hh : IsNormalizedLGF h P) (F : C(Space d, ℝ))
    {J : Type*} [Countable J] (ξ : ℝ) (κ ρ : J → ℝ) (z : J → Space d)
    (hρ : ∀ j, 0 < ρ j) :
    ∀ᵐ ω ∂P, ∀ (c : ℝ) (j : J),
      κ j * Real.exp (ξ * sphereAvg (addConst (addFun (h ω) F) c) (ρ j) (z j)) =
        Real.exp (ξ * c) *
          (κ j * Real.exp (ξ * sphereAvg (addFun (h ω) F) (ρ j) (z j))) := by
  have hd1 : 1 ≤ d := by omega
  have hall : ∀ᵐ ω ∂P, ∀ j : J, ∃ a, Tendsto (sphereAvgSeq (h ω) (ρ j) (z j)) atTop (𝓝 a) :=
    ae_all_iff.2 fun j => hh.1.ae_exists_tendsto_sphereAvgSeq hd (hρ j) (z j)
  filter_upwards [hall] with ω hω c j
  obtain ⟨a, ha⟩ := hω j
  have ha' := (tendsto_sphereAvgSeq_addFun_iff (h ω) F (ρ j) (z j) a).2 ha
  rw [sphereAvg_addConst_of_tendsto hd1 ha' c, mul_add, Real.exp_add]
  ring

/-- Joint positive rescaling of both metrics and of every unit leaves the
predicate unchanged. Every SV-18.19 output event (near-maximality, caps,
working certificates, span bounds, visits, active counts, distance drop) is an
inequality between distances, lengths and units that is homogeneous of degree
one in them, hence of this form. -/
def S18B2JointScaleInvariant {d : ℕ} {J : Type*}
    (Φ : ExtMetric (Space d) → ExtMetric (Space d) → (J → ℝ) → Prop) : Prop :=
  ∀ (D E : ExtMetric (Space d)) (u : J → ℝ) (c : ℝ) (hc : 0 < c),
    Φ (D.scale c hc) (E.scale c hc) (fun j => c * u j) ↔ Φ D E u

/-- SV-18.22: a jointly scale-invariant event of the two metrics and the
units is invariant under adding a constant to the field, at every field where
both metrics and all units carry the common constant Weyl factor. -/
theorem s18b2_event_addConst_iff {d : ℕ} {J : Type*} {ξ : ℝ}
    (D E : Distribution d → ExtMetric (Space d)) (unit : Distribution d → J → ℝ)
    (Φ : ExtMetric (Space d) → ExtMetric (Space d) → (J → ℝ) → Prop)
    (hΦ : S18B2JointScaleInvariant Φ) (g : Distribution d) (c : ℝ)
    (hD : D (addConst g c) = (D g).scale (Real.exp (ξ * c)) (Real.exp_pos _))
    (hE : E (addConst g c) = (E g).scale (Real.exp (ξ * c)) (Real.exp_pos _))
    (hu : ∀ j, unit (addConst g c) j = Real.exp (ξ * c) * unit g j) :
    Φ (D (addConst g c)) (E (addConst g c)) (unit (addConst g c)) ↔
      Φ (D g) (E g) (unit g) := by
  have hu' : unit (addConst g c) = fun j => Real.exp (ξ * c) * unit g j := funext hu
  rw [hD, hE, hu']
  exact hΦ _ _ _ _ _

/-- SV-18.22, the pinning clause, almost surely at one shifted field `h + F`:
if both metrics carry the constant Weyl factor and all units scale with it
(almost surely at `h + F`), every normalized event is invariant under adding
constants there. This is the hypothesis `hinv` of
`s18b2_pinned_count_of_unpinned`. -/
theorem s18b2_hinv_of_normalized {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {h : Ω → Distribution d} (F : C(Space d, ℝ))
    {J : Type*} {ξ : ℝ}
    (D E : Distribution d → ExtMetric (Space d)) (unit : Distribution d → J → ℝ)
    (Φ : ExtMetric (Space d) → ExtMetric (Space d) → (J → ℝ) → Prop)
    (hΦ : S18B2JointScaleInvariant Φ)
    (hD : ∀ᵐ ω ∂P, ∀ c : ℝ, D (addConst (addFun (h ω) F) c) =
      (D (addFun (h ω) F)).scale (Real.exp (ξ * c)) (Real.exp_pos _))
    (hE : ∀ᵐ ω ∂P, ∀ c : ℝ, E (addConst (addFun (h ω) F) c) =
      (E (addFun (h ω) F)).scale (Real.exp (ξ * c)) (Real.exp_pos _))
    (hu : ∀ᵐ ω ∂P, ∀ (c : ℝ) (j : J), unit (addConst (addFun (h ω) F) c) j =
      Real.exp (ξ * c) * unit (addFun (h ω) F) j) :
    ∀ᵐ ω ∂P, ∀ c : ℝ,
      addConst (addFun (h ω) F) c ∈ {g | Φ (D g) (E g) (unit g)} ↔
        addFun (h ω) F ∈ {g | Φ (D g) (E g) (unit g)} := by
  filter_upwards [hD, hE, hu] with ω h1 h2 h3 c
  exact s18b2_event_addConst_iff D E unit Φ hΦ _ c (h1 c) (h2 c) (h3 c)

/-! ## From the unpinned count of completed events to the moment bound -/

open Classical in
/-- SV-18.22, pinning and Borel representatives: SV-18.21's unpinned count of
the completed output events gives PR-SV-18-B's pinned count of their Borel
representatives. `hinv` is the invariance of the completed events under the
common constant Weyl factor at the shifted fields
(`s18b2_hinv_of_normalized`). -/
theorem s18b2_pinned_count_of_unpinned {d : ℕ} (hd : 2 ≤ d)
    {Ω ι β L : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → Distribution d} (hh : IsNormalizedLGF h P)
    {menu : Finset ι} {bins : Finset β} {r k : ℕ} {U : ι → β → ℕ → Finset L}
    {A Ev N : ι → β → ℕ → L → Set (Distribution d)}
    (hN : ∀ e b m Z, MeasurableSet (N e b m Z))
    (hdiff : ∀ e b m Z, symmDiff (A e b m Z) (Ev e b m Z) ⊆ N e b m Z)
    (hnull : ∀ e b m Z, P {ω | h ω ∈ N e b m Z} = 0)
    {F : ι → β → ℕ → L → C(Space d, ℝ)} {M : ℝ}
    (hF : ∀ e b m Z, IsCMBounded (F e b m Z) M)
    (hinv : ∀ e b m Z, ∀ᵐ ω ∂P, ∀ c : ℝ,
      addConst (addFun (h ω) (F e b m Z)) c ∈ A e b m Z ↔
        addFun (h ω) (F e b m Z) ∈ A e b m Z)
    {q : β → ℝ} {active : ℕ → ℕ} {K : ℝ}
    (hcount : S18UnpinnedShiftedCountInput P h menu bins r k U A F q active K) :
    S18PinnedShiftedCountInput P h menu bins r k U Ev F q active K := by
  intro e he b hb m hm
  have hfin : ∀ᵐ ω ∂P, ∀ Z ∈ U e b m,
      (shiftNorm (h ω) (F e b m Z) ∈ Ev e b m Z ↔
        addFun (h ω) (F e b m Z) ∈ A e b m Z) := by
    refine (eventually_all_finset (U e b m)).2 fun Z _ => ?_
    filter_upwards [s18b2_ae_shiftNorm_mem_iff_of_null hd hh (F e b m Z) (hF e b m Z)
        (A e b m Z) (Ev e b m Z) (N e b m Z) (hN e b m Z) (hdiff e b m Z) (hnull e b m Z),
      hinv e b m Z] with ω h1 h2
    rw [← h1]
    exact h2 _
  filter_upwards [hfin, hcount e he b hb m hm] with ω hω hc
  have hfilt : (U e b m).filter (fun Z => shiftNorm (h ω) (F e b m Z) ∈ Ev e b m Z) =
      (U e b m).filter (fun Z => addFun (h ω) (F e b m Z) ∈ A e b m Z) :=
    Finset.filter_congr fun Z hZ => hω Z hZ
  rw [hfilt]
  exact hc

open Classical in
/-- SV-18.22, conclusion for the literal completed counts
`A_m(h) = #{Z ∈ U : h ∈ A_Z}`: integrability and
`q^m E A_m ≤ C_(α,k) ε^(γm)`, `γ = ακθ − 2d(1−α)`, from SV-18.21's unpinned
count, the CM bound, the label-universe cardinality and the unit bound
`q ≤ ε^θ`. -/
theorem s18b2_output_moment_completed {d : ℕ} (hd : 2 ≤ d)
    {Ω ι β L : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → Distribution d} (hh : IsNormalizedLGF h P)
    {menu : Finset ι} {bins : Finset β} {r k : ℕ} {U : ι → β → ℕ → Finset L}
    {A Ev N : ι → β → ℕ → L → Set (Distribution d)}
    (hEv : ∀ e b m Z, MeasurableSet (Ev e b m Z))
    (hN : ∀ e b m Z, MeasurableSet (N e b m Z))
    (hdiff : ∀ e b m Z, symmDiff (A e b m Z) (Ev e b m Z) ⊆ N e b m Z)
    (hnull : ∀ e b m Z, P {ω | h ω ∈ N e b m Z} = 0)
    {F : ι → β → ℕ → L → C(Space d, ℝ)} {M : ℝ}
    (hF : ∀ e b m Z, IsCMBounded (F e b m Z) M)
    (hinv : ∀ e b m Z, ∀ᵐ ω ∂P, ∀ c : ℝ,
      addConst (addFun (h ω) (F e b m Z)) c ∈ A e b m Z ↔
        addFun (h ω) (F e b m Z) ∈ A e b m Z)
    {q : β → ℝ} {active : ℕ → ℕ} {α H K ε κ θ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hH : 1 ≤ H) (hK : 0 ≤ K) (hε : 0 < ε)
    (hκ : 0 ≤ κ) (hθ : 0 ≤ θ) (hactive : ∀ m : ℕ, κ * (m : ℝ) ≤ active m)
    (hq : ∀ b ∈ bins, 0 < q b ∧ q b ≤ 1 ∧ q b ≤ ε ^ θ)
    (hcard : S18LabelUniverseCardInput d menu bins r k U H ε)
    (hcount : S18UnpinnedShiftedCountInput P h menu bins r k U A F q active K) :
    S18OutputMomentInput P menu bins
      (fun e b m ω => (((U e b m).filter (fun Z => h ω ∈ A e b m Z)).card : ℝ))
      q r k
      (Real.exp (α / (2 * (1 - α)) * M ^ 2) * H ^ ((k : ℝ) * (1 - α)) * K ^ α) ε
      (α * κ * θ - 2 * (d : ℝ) * (1 - α)) := by
  have hpin := s18b2_pinned_count_of_unpinned hd hh hN hdiff hnull hF hinv hcount
  have hBorel := s18_output_moment_of_pinned_count hd P h hh menu bins r k U Ev hEv F q
    active hF hα0 hα1 hH hK hε hκ hθ hactive hq hcard hpin
  intro e he b hb m hm
  obtain ⟨hint, hbound⟩ := hBorel e he b hb m hm
  have hae : (fun ω => (((U e b m).filter (fun Z => h ω ∈ Ev e b m Z)).card : ℝ)) =ᵐ[P]
      (fun ω => (((U e b m).filter (fun Z => h ω ∈ A e b m Z)).card : ℝ)) := by
    have hall : ∀ᵐ ω ∂P, ∀ Z ∈ U e b m, (h ω ∈ Ev e b m Z ↔ h ω ∈ A e b m Z) :=
      (eventually_all_finset (U e b m)).2 fun Z _ =>
        (s18b2_ae_mem_iff_of_null (A e b m Z) (Ev e b m Z) (N e b m Z) (hdiff e b m Z)
          (hnull e b m Z)).mono fun ω hω => hω.symm
    filter_upwards [hall] with ω hω
    rw [Finset.filter_congr fun Z hZ => hω Z hZ]
  refine ⟨hint.congr hae, ?_⟩
  rw [← integral_congr_ae hae]
  exact hbound

end PositiveQMetric

#print axioms PositiveQMetric.s18b2_profile_sum_cmBounded
#print axioms PositiveQMetric.s18b2_ae_mem_iff_of_null
#print axioms PositiveQMetric.s18b2_ae_shiftNorm_mem_iff_of_null
#print axioms PositiveQMetric.s18b2_addConst_eq_scale
#print axioms PositiveQMetric.s18b2_preStrong_addConst_scale
#print axioms PositiveQMetric.s18b2_sphereUnit_addConst
#print axioms PositiveQMetric.s18b2_ae_unit_addConst
#print axioms PositiveQMetric.s18b2_event_addConst_iff
#print axioms PositiveQMetric.s18b2_hinv_of_normalized
#print axioms PositiveQMetric.s18b2_pinned_count_of_unpinned
#print axioms PositiveQMetric.s18b2_output_moment_completed
