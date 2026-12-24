import StrongConfluence.LemCode
import StrongConfluence.LemStrip
import PositiveQMetric.S11.NoiseKeepingWN
import NonposCharge.Proofs.S10SysG

/-!
# The stripped structure on a compact set is a function of the noise near it

`S : Setup K P` is any setup, `𝓛_r = strip ξ q ρ D S r ω`, `𝒲(F,r) = region c F r`, `c` a radius of the kernel; "function of the noise in `E`" is `Measurable[noiseBlockSigma P S.W E]`, `E` a Borel set (completed `σ`-algebra).

* `code_local`, `code_local_one`: (b) and (a), the codes of `(w𝓛_r)^{[F]}` and of `𝓛_r^{[F]}`; `code_strip_apply`: the code has the values `(w𝓛_r)^{[F]}(x,y)`.
* `dist_local`: `(w𝓛_r)^{[F]}(a,b)` for random points `a`, `b`, functions of the noise in `V ⊇ 𝒲(F,r)`.
* `finite_local`: (c), the event `{𝓛_r^{[F]}(a,b) < ∞}` for `a`, `b` functions of the noise in ANY Borel set `V`. That `a, b ∈ F` is not needed.
* `exists_local_gen`: the general form, for functions of `(D(h), H_r, α)` which are invariant under the shifts.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric NonposCharge StrongConfluence.Noi StrongConfluence.Nrm
open AllChargeCovariance hiding intDist
open scoped ENNReal

namespace StrongConfluence.Lem

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)}

/-! ### Functions of the noise in `V` -/

theorem measurable_restr (S : Setup K P) (V : Set (ℝ × Space d)) : Measurable (fullNoiseRestriction S.W V) := measurable_pi_iff.2 fun v => S.whiteNoise.measurable v

theorem measurable_restr_sigma (S : Setup K P) (V : Set (ℝ × Space d)) : Measurable[noiseBlockSigma P S.W V] (fullNoiseRestriction S.W V) :=
  fun C hC => ⟨measurable_restr S V hC, _, ⟨C, hC, rfl⟩, EventuallyEq.rfl⟩

theorem sigma_le (S : Setup K P) (V : Set (ℝ × Space d)) : noiseBlockSigma P S.W V ≤ ‹MeasurableSpace Ω› := HigherDimLQGMetric.wnsComplete_le _ P

/-- A function of the noise in `V` is almost surely a Borel function of the values `W(v)`, `v = 0` off `V`. -/
theorem exists_factor (S : Setup K P) {V : Set (ℝ × Space d)} {A : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A] {α : Ω → A} (hα : Measurable[noiseBlockSigma P S.W V] α) :
    ∃ α' : (supportedNoiseVectors V → ℝ) → A, Measurable α' ∧ ∀ᵐ ω ∂P, α ω = α' (fullNoiseRestriction S.W V ω) := by
  have := isProb S
  have he := measurableEmbedding_embeddingReal A
  obtain ⟨Γ, hΓ, h1⟩ := S11.exists_ae_eq_comp_of_wnsComplete_real (P := P) (measurable_restr S V) (Z := fun ω => embeddingReal A (α ω)) (he.measurable.comp hα)
  obtain ⟨f, hf, hfe⟩ := he.exists_measurable_extend measurable_id fun _ => inferInstance
  refine ⟨f ∘ Γ, hf.comp hΓ, h1.mono fun ω h => ?_⟩
  change α ω = f ((Γ ∘ fullNoiseRestriction S.W V) ω)
  rw [← h]; exact (congrFun hfe (α ω)).symm

/-- It is unchanged by the shifts which vanish on `V`. -/
theorem comp_shift_eq {S : Setup K P} {u : WhiteNoiseIndex d} {θ : Ω → Ω} (hθ : IsShift S u θ) {V : Set (ℝ × Space d)} (hu : Null V u) {A : Type*} [MeasurableSpace A] [MeasurableSpace.CountablySeparated A] {α : Ω → A}
    (hα : Measurable[noiseBlockSigma P S.W V] α) : ∀ᵐ ω ∂P, α (θ ω) = α ω :=
  Filter.EventuallyEq.of_forall_separating_preimage (f := α ∘ θ) (g := α) MeasurableSet fun _ hU => preimage_ae_eq hθ hu (hα hU)

/-! ### From the canonical setup to every setup -/

/-- A Borel function of `(W, h, H, X)` which is a function of the noise in `V` for one setup is so for every setup. -/
theorem measurable_transfer {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} (S : Setup K P) (S' : Setup K P') {V : Set (ℝ × Space d)} {Y : Type*} [MeasurableSpace Y] {Λ : All d → Y} (hΛ : Measurable Λ)
    (h : Measurable[noiseBlockSigma P' S'.W V] fun ω => Λ (all S' ω)) : Measurable[noiseBlockSigma P S.W V] fun ω => Λ (all S ω) := by
  intro B hB
  obtain ⟨-, -, ⟨C, hC, rfl⟩, h1⟩ := h hB
  have hres : Measurable fun p : All d => fun v : supportedNoiseVectors V => p.1 v := measurable_pi_iff.2 fun v => (measurable_pi_apply (v : WhiteNoiseIndex d)).comp measurable_fst
  refine ⟨(hΛ.comp (measurable_all S)) hB, _, ⟨C, hC, rfl⟩, eventuallyEqSet_iff.2 ?_⟩
  exact (ae_all_iff_all S S' (p := fun p => p ∈ Λ ⁻¹' B ↔ p ∈ (fun p : All d => fun v : supportedNoiseVectors V => p.1 v) ⁻¹' C) ((hΛ hB).iff (hres hC))).2 (eventuallyEqSet_iff.1 h1)

theorem map_field_eq {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} (S : Setup K P) (S' : Setup K P') : P.map (field S) = P'.map (field S') := by
  have h := congrArg (Measure.map fun p : All d => p.2.1) (map_all_eq S S')
  rwa [Measure.map_map measurable_snd.fst (measurable_all S), Measure.map_map measurable_snd.fst (measurable_all S')] at h

/-- one Borel version of `g ↦ D̃(g)` for all setups -/
theorem exists_version (hD : IsExponentialMetric ξ q ρ D) (K : NoiseKernel d) : ∃ ν : Dist (Space d) → LSCMetric (Space d), Measurable ν ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ᵐ ω ∂P, nrm ξ ρ D (field S ω) = ν (field S ω) := by
  have := isProb (canon K)
  have := (Measure.isProbabilityMeasure_map_iff (μ := P₀ d) (measurable_field (canon K)).aemeasurable).2 inferInstance
  have h1 : IsWholeSpaceField id ((P₀ d).map (field (canon K))) := Pin.field_iff.2 (Pin.field_iff.1 (isWholeSpaceField (canon K))).map_id
  obtain ⟨ν, hν, h3⟩ := aemeasurable_nrm_field hD _ id h1
  refine ⟨ν, hν, fun {Ω} _ {P} S => ?_⟩
  rw [map_field_eq (canon K) S] at h3
  exact ae_of_ae_map (measurable_field S).aemeasurable h3

/-! ### The general form -/

/-- **Locality for the noise, general form.** `Ψ` a Borel function, `G` continuous, `α` a function of the noise in `V`. If `Z = Ψ(D(h), G(H_r), α)` is almost surely unchanged by the shifts which vanish on `V` (it is enough to check this on the
canonical space, for all `α` of this kind), then `Z` is a function of the noise in `V`. -/
theorem exists_local_gen (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) {r : ℝ} (hr : 0 < r) {V : Set (ℝ × Space d)} (hV : MeasurableSet V) {A Y : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A] [MeasurableSpace Y]
    {α : Ω → A} (hα : Measurable[noiseBlockSigma P S.W V] α) {G : C(Space d, ℝ) → C(Space d, ℝ)} (hG : Continuous G) {Ψ : (LSCMetric (Space d) × C(Space d, ℝ)) × A → Y} (hΨ : Measurable Ψ)
    (hinv : ∀ α' : Ω₀ → A, Measurable[noiseBlockSigma (P₀ d) (canon K).W V] α' → ∀ u θ, Null V u → IsShift (canon K) u θ →
      ∀ᵐ ω ∂P₀ d, Ψ ((nrm ξ ρ D (field (canon K) (θ ω)), G (H (canon K) r (θ ω))), α' (θ ω)) = Ψ ((nrm ξ ρ D (field (canon K) ω), G (H (canon K) r ω)), α' ω)) :
    ∃ Z : Ω → Y, Measurable[noiseBlockSigma P S.W V] Z ∧ ∀ᵐ ω ∂P, Ψ ((nrm ξ ρ D (field S ω), G (H S r ω)), α ω) = Z ω := by
  obtain ⟨ν, hν, hνe⟩ := exists_version hD K
  obtain ⟨α', hα', hαe⟩ := exists_factor S hα
  let Λ : All d → Y := fun p => Ψ ((ν p.2.1, G (p.2.2.1 ⟨r, hr⟩)), α' fun v => p.1 v)
  have hΛ : Measurable Λ := hΨ.comp (((hν.comp measurable_snd.fst).prodMk (hG.measurable.comp ((measurable_pi_apply (⟨r, hr⟩ : PositiveQMetric.Scale)).comp measurable_snd.snd.fst))).prodMk
    (hα'.comp (measurable_pi_iff.2 fun v => (measurable_pi_apply (v : WhiteNoiseIndex d)).comp measurable_fst)))
  refine ⟨fun ω => Λ (all S ω), measurable_transfer S (canon K) hΛ ?_, ?_⟩
  · have m1 : noiseBlockSigma (P₀ d) (canon K).W (pos d) ≤ noiseBlockSigma (P₀ d) (canon K).W (V ∪ pos d) := NonposCharge.Proofs.Sys.noise_mono subset_union_right
    have m2 : noiseBlockSigma (P₀ d) (canon K).W V ≤ noiseBlockSigma (P₀ d) (canon K).W (V ∪ pos d) := NonposCharge.Proofs.Sys.noise_mono subset_union_left
    refine measurable_of_invariant (hasShifts_canon K) hV ?_ fun u θ hu hθ => ?_
    · exact hΨ.comp (((hν.comp ((measurable_field_pos (canon K)).mono m1 le_rfl)).prodMk (hG.measurable.comp ((measurable_H_pos (canon K) hr).mono m1 le_rfl))).prodMk
        (hα'.comp ((measurable_restr_sigma (canon K) V).mono m2 le_rfl)))
    · filter_upwards [hinv (fun ω => α' (fullNoiseRestriction (canon K).W V ω)) (hα'.comp (measurable_restr_sigma (canon K) V)) u θ hu hθ, hνe (canon K), hθ.ae (hνe (canon K))] with ω h1 h2 h3
      have h3' : nrm ξ ρ D (field (canon K) (θ ω)) = ν (field (canon K) (θ ω)) := h3
      rw [h2, h3'] at h1; exact h1
  · filter_upwards [hνe S, hαe] with ω h1 h2
    rw [h1, h2]; rfl

/-! ### The weights -/

/-- `log(w r^{-ξq} e^{-ξg})` -/
def lw (ξ q r : ℝ) (w : C(Space d, ℝ)) (g : C(Space d, ℝ)) : C(Space d, ℝ) := w + ContinuousMap.const _ (Real.log r * -(ξ * q)) + (-ξ) • g

omit [NeZero d] in
theorem continuous_lw (ξ q r : ℝ) (w : C(Space d, ℝ)) : Continuous (lw ξ q r w) := continuous_const.add (continuous_const_smul _)

/-- the logarithm of the weight `w` -/
def lg {w : Space d → ℝ} (hw : Continuous w) (hpos : ∀ x, 0 < w x) : C(Space d, ℝ) := ⟨fun x => Real.log (w x), hw.log fun x => (hpos x).ne'⟩

/-- `w𝓛_r = e^φ·D(h)`, `φ = log w - ξq log r - ξH_r` -/
theorem weyl_strip (S : Setup K P) {r : ℝ} (hr : 0 < r) {w : Space d → ℝ} (hw : Continuous w) (hpos : ∀ x, 0 < w x) {ω : Ω} (h : Tkt.Reg (nrm ξ ρ D (field S ω)).toExtMetric) :
    weylMet (strip ξ q ρ D S r ω) w = weylMet (nrm ξ ρ D (field S ω)).toExtMetric fun x => Real.exp (lw ξ q r (lg hw hpos) (H S r ω) x) := by
  rw [strip, Tkt.weylMet_mul h (continuous_wt ξ q S r ω) (wt_pos ξ q S hr ω) hw hpos]
  congr 1; funext x
  change _ = Real.exp (Real.log (w x) + Real.log r * -(ξ * q) + -ξ * H S r ω x)
  rw [Real.exp_add, Real.exp_add, Real.exp_log (hpos x), ← Real.rpow_def_of_pos hr, wt, mul_assoc]

theorem code_strip (S : Setup K P) {r : ℝ} (hr : 0 < r) (F : Closeds (Space d)) {w : Space d → ℝ} (hw : Continuous w) (hpos : ∀ x, 0 < w x) {ω : Ω} (h : Tkt.Reg (nrm ξ ρ D (field S ω)).toExtMetric) :
    code F (weylMet (strip ξ q ρ D S r ω) w) = wcode F (nrm ξ ρ D (field S ω), lw ξ q r (lg hw hpos) (H S r ω)) := by rw [weyl_strip S hr hw hpos h, code_exp h]

/-- **The code has the values `(w𝓛_r)^{[F]}(x,y)`.** -/
theorem code_strip_apply (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) {r : ℝ} (hr : 0 < r) {F : Closeds (Space d)} (hF : IsCompact (F : Set (Space d))) {w : Space d → ℝ} (hw : Continuous w) (hpos : ∀ x, 0 < w x) :
    ∀ᵐ ω ∂P, ∀ x : F × F, code F (weylMet (strip ξ q ρ D S r ω) w) x = intDist (weylMet (strip ξ q ρ D S r ω) w) F x.1 x.2 := by
  filter_upwards [nrm_reg hD S] with ω h x
  rw [weyl_strip S hr hw hpos h, code_apply_exp hF h]

omit [NeZero d] in
theorem code_congr {F : Closeds (Space d)} {E E' : ExtMetric (Space d)} (h : Tkt.inMet E F = Tkt.inMet E' F) : code F E = code F E' := by
  rw [code, code]; congr 1; funext x
  rw [← Tkt.inMet_of_mem x.1.2, ← Tkt.inMet_of_mem x.1.2, h]

/-! ### Locality of the stripped structure -/

/-- **Locality with a weight**: the code of `(w𝓛_r)^{[F]}` is almost surely a function of the noise in `𝒲(F,r)`. -/
theorem code_local (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {c : ℝ} (hc : IsKernelRadius K c) (S : Setup K P) {r : ℝ} (hr : 0 < r) {F : Closeds (Space d)} (hF : IsCompact (F : Set (Space d)))
    {w : Space d → ℝ} (hw : Continuous w) (hpos : ∀ x, 0 < w x) :
    ∃ G : Ω → LSCOn F, Measurable[noiseBlockSigma P S.W (region c F r)] G ∧ ∀ᵐ ω ∂P, code F (weylMet (strip ξ q ρ D S r ω) w) = G ω := by
  obtain ⟨Z, h1, h2⟩ := exists_local_gen (V := region c F r) (α := fun _ => ()) hD S hr (measurableSet_region c hF r) measurable_const (continuous_lw ξ q r (lg hw hpos))
    ((measurable_wcode hF).comp measurable_fst) fun α' _ u θ hu hθ => by
      obtain ⟨⟨a, b, R, hu1⟩, hu2⟩ := hu
      filter_upwards [strip_shift_eq hd hD hc hr hθ hu1 hu2 hw hpos, nrm_reg hD (canon K), hθ.ae (nrm_reg hD (canon K))] with ω h1 h2 h3
      exact (code_strip (canon K) hr F hw hpos h3).symm.trans ((code_congr h1).trans (code_strip (canon K) hr F hw hpos h2))
  refine ⟨Z, h1, ?_⟩
  filter_upwards [h2, nrm_reg hD S] with ω h3 h4
  rw [code_strip S hr F hw hpos h4]; exact h3

/-- **Locality of the stripped structure**: the code of `𝓛_r^{[F]}` is almost surely a function of the noise in `𝒲(F,r)`. -/
theorem code_local_one (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {c : ℝ} (hc : IsKernelRadius K c) (S : Setup K P) {r : ℝ} (hr : 0 < r) {F : Closeds (Space d)} (hF : IsCompact (F : Set (Space d))) :
    ∃ G : Ω → LSCOn F, Measurable[noiseBlockSigma P S.W (region c F r)] G ∧ ∀ᵐ ω ∂P, code F (strip ξ q ρ D S r ω) = G ω := by
  obtain ⟨G, h1, h2⟩ := code_local hd hD hc S hr hF (w := fun _ => 1) continuous_const fun _ => one_pos
  refine ⟨G, h1, ?_⟩
  filter_upwards [h2, strip_reg hD S hr] with ω h3 h4
  rw [← h3]; exact (code_congr (Tkt.inMet_weylMet_of_eq_one h4 continuous_const (fun _ => one_pos) fun _ _ => rfl)).symm

/-- `(e^φ M)^{[F]}(x,y)`, `∞` off `F` -/
def wdF (F : Set (Space d)) (p : (LSCMetric (Space d) × C(Space d, ℝ)) × (Space d × Space d)) : ℝ≥0∞ := by
  classical exact if p.2.1 ∈ F ∧ p.2.2 ∈ F then wd F p.1.1 p.1.2 p.2 else ∞

omit [NeZero d] in
theorem measurable_wdF {F : Set (Space d)} (hF : IsCompact F) : Measurable (wdF F) := by
  unfold wdF
  exact Measurable.ite ((hF.isClosed.measurableSet.preimage measurable_snd.fst).inter (hF.isClosed.measurableSet.preimage measurable_snd.snd)) (measurable_wd hF) measurable_const

theorem intDist_strip (S : Setup K P) {r : ℝ} (hr : 0 < r) (F : Set (Space d)) {w : Space d → ℝ} (hw : Continuous w) (hpos : ∀ x, 0 < w x) {ω : Ω} (h : Tkt.Reg (nrm ξ ρ D (field S ω)).toExtMetric) (x y : Space d) :
    intDist (weylMet (strip ξ q ρ D S r ω) w) F x y = wdF F ((nrm ξ ρ D (field S ω), lw ξ q r (lg hw hpos) (H S r ω)), (x, y)) := by
  unfold wdF
  split_ifs with h1
  · rw [weyl_strip S hr hw hpos h]; exact (wd_eq h _ h1.1 h1.2).symm
  · by_contra h2
    exact h1 (NonposCharge.Proofs.Sys.mem_of_intDist_lt (lt_top_iff_ne_top.2 h2))

omit [NeZero d] in
theorem intDist_congr {F : Set (Space d)} {E E' : ExtMetric (Space d)} (h : Tkt.inMet E F = Tkt.inMet E' F) (x y : Space d) : intDist E F x y = intDist E' F x y := by
  by_cases hx : x ∈ F
  · rw [← Tkt.inMet_of_mem hx, h, Tkt.inMet_of_mem hx]
  · have : ∀ E'' : ExtMetric (Space d), intDist E'' F x y = ∞ := fun E'' => by_contra fun h2 => hx (NonposCharge.Proofs.Sys.mem_of_intDist_lt (lt_top_iff_ne_top.2 h2)).1
    rw [this, this]

/-- **The cost `(w𝓛_r)^{[F]}(a,b)` between random points**: a function of the noise in `V`, if `V ⊇ 𝒲(F,r)` and `a`, `b` are functions of the noise in `V`. -/
theorem dist_local (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {c : ℝ} (hc : IsKernelRadius K c) (S : Setup K P) {r : ℝ} (hr : 0 < r) {F : Set (Space d)} (hF : IsCompact F)
    {w : Space d → ℝ} (hw : Continuous w) (hpos : ∀ x, 0 < w x) {V : Set (ℝ × Space d)} (hV : MeasurableSet V) (hFV : region c F r ⊆ V) {a b : Ω → Space d}
    (ha : Measurable[noiseBlockSigma P S.W V] a) (hb : Measurable[noiseBlockSigma P S.W V] b) :
    ∃ G : Ω → ℝ≥0∞, Measurable[noiseBlockSigma P S.W V] G ∧ ∀ᵐ ω ∂P, intDist (weylMet (strip ξ q ρ D S r ω) w) F (a ω) (b ω) = G ω := by
  obtain ⟨Z, h1, h2⟩ := exists_local_gen (α := fun ω => (a ω, b ω)) hD S hr hV (ha.prodMk hb) (continuous_lw ξ q r (lg hw hpos)) (measurable_wdF hF) fun α' hα' u θ hu hθ => by
      obtain ⟨⟨a, b, R, hu1⟩, hu2⟩ := hu.mono hFV
      filter_upwards [strip_shift_eq hd hD hc hr hθ hu1 hu2 hw hpos, nrm_reg hD (canon K), hθ.ae (nrm_reg hD (canon K)), comp_shift_eq hθ hu hα'] with ω h1 h2 h3 h4
      rw [h4]
      exact (intDist_strip (canon K) hr F hw hpos h3 _ _).symm.trans ((intDist_congr h1 _ _).trans (intDist_strip (canon K) hr F hw hpos h2 _ _))
  refine ⟨Z, h1, ?_⟩
  filter_upwards [h2, nrm_reg hD S] with ω h3 h4
  rw [intDist_strip S hr F hw hpos h4]; exact h3

theorem strip_one (S : Setup K P) {r : ℝ} {F : Set (Space d)} {ω : Ω} (h : Tkt.Reg (strip ξ q ρ D S r ω)) (x y : Space d) :
    intDist (weylMet (strip ξ q ρ D S r ω) fun _ => 1) F x y = intDist (strip ξ q ρ D S r ω) F x y :=
  intDist_congr (Tkt.inMet_weylMet_of_eq_one h continuous_const (fun _ => one_pos) fun _ _ => rfl) x y

/-- **Finiteness of distances is local**: `a`, `b` functions of the noise in a Borel set `V`; then `{𝓛_r^{[F]}(a,b) < ∞}` is almost surely an event of the noise in `V`, for EVERY compact `F`. -/
theorem finite_local (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) {r : ℝ} (hr : 0 < r) {F : Set (Space d)} (hF : IsCompact F) {V : Set (ℝ × Space d)} (hV : MeasurableSet V) {a b : Ω → Space d}
    (ha : Measurable[noiseBlockSigma P S.W V] a) (hb : Measurable[noiseBlockSigma P S.W V] b) :
    ∃ B, MeasurableSet[noiseBlockSigma P S.W V] B ∧ ∀ᵐ ω ∂P, intDist (strip ξ q ρ D S r ω) F (a ω) (b ω) < ∞ ↔ ω ∈ B := by
  have h1w : ∀ x : Space d, (0 : ℝ) < (fun _ => 1) x := fun _ => one_pos
  obtain ⟨Z, h1, h2⟩ := exists_local_gen (α := fun ω => (a ω, b ω)) (Ψ := fun p => wdF F p < ∞) hD S hr hV (ha.prodMk hb) (continuous_lw ξ q r (lg (w := fun _ => 1) continuous_const h1w))
    (measurableSet_setOfPred.1 (measurableSet_lt (measurable_wdF hF) measurable_const)) fun α' hα' u θ hu hθ => by
      obtain ⟨⟨a, b, R, hu1⟩, -⟩ := id hu
      filter_upwards [strip_shift_top hd hD hr hθ hu1 hF, nrm_reg hD (canon K), hθ.ae (nrm_reg hD (canon K)), comp_shift_eq hθ hu hα', strip_reg hD (canon K) hr, hθ.ae (strip_reg hD (canon K) hr)] with ω h1 h2 h3 h4 h5 h6
      rw [h4]
      refine propext (Iff.trans ?_ ((h1 (α' ω).1 (α' ω).2).trans ?_))
      · rw [← strip_one (canon K) h6, intDist_strip (canon K) hr F continuous_const h1w h3]
      · rw [← strip_one (canon K) h5, intDist_strip (canon K) hr F continuous_const h1w h2]
  refine ⟨{ω | Z ω}, (@measurableSet_setOfPred Ω (noiseBlockSigma P S.W V) Z).2 h1, ?_⟩
  filter_upwards [h2, nrm_reg hD S, strip_reg hD S hr] with ω h3 h4 h5
  rw [← strip_one S h5, intDist_strip S hr F continuous_const h1w h4]
  exact iff_of_eq h3

/-- The stripped metric has the same finite distances as `D(h)`, on compact sets. -/
theorem strip_lt_top (hD : IsExponentialMetric ξ q ρ D) (S : Setup K P) {r : ℝ} (hr : 0 < r) : ∀ᵐ ω ∂P, ∀ F : Set (Space d), IsCompact F → ∀ x y,
    (intDist (strip ξ q ρ D S r ω) F x y < ∞ ↔ intDist (nrm ξ ρ D (field S ω)).toExtMetric F x y < ∞) := by
  filter_upwards [nrm_reg hD S] with ω h F hF x y
  have hb := continuous_wt ξ q S r ω
  have hp := wt_pos ξ q S hr ω
  obtain ⟨Λ, hΛ⟩ := hF.bddAbove_image hb.continuousOn
  obtain ⟨l, hl, hl'⟩ := S17.exists_pos_le_on_compact hb hp hF
  constructor <;> intro h1
  · have h3 := (Tkt.le_intDist_weylMet h hb hp hl hl' x y).trans_lt h1
    exact lt_top_iff_ne_top.2 fun h4 => by rw [h4, ENNReal.mul_top (ENNReal.ofReal_pos.2 hl).ne'] at h3; exact lt_irrefl _ h3
  · exact (Tkt.intDist_weylMet_le h hb hp (Λ := max Λ 1) (by positivity) (fun z hz => (hΛ (mem_image_of_mem _ hz)).trans (le_max_left _ _)) x y).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1)

end StrongConfluence.Lem
