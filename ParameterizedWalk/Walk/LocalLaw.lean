import ParameterizedWalk.Walk.LocalResolvent
import ParameterizedWalk.Walk.LocalInversion

/-!
# The law of the stopped walk only depends on the local data (Paper Lemma 2.22) (PW-WP3C)

Two reflected walks on graphs `G`, `G'` with `LocalIso G G' e e' W`, the same rates on `W`, and `∑ π/w < ∞`: the walks stopped at the
first visit to the complement of `e '' W` (resp. `e' '' W`) have the same law. The route differs from the blueprint's (traces on
finite sets of the skeleton):

1. `setLIntegral_discount_eq_ofReal`, `setLIntegral_discount_local`: the hitting laws are local, by Paper Lemma 2.18 for infinite
   boundaries (`LocalHit`) and the locality of minimisers (`LocalMinimizer`);
2. `lintegral_occupation_local`: the resolvent of the stopped walk is local, by the renewal formulas (`LocalResolvent`);
3. `margin_local`: the one-time marginals are local, by Laplace inversion (`LocalInversion`) and right continuity;
4. `law_stoppedEvent_local`: all finite-dimensional distributions are local, by the Markov property at fixed times;
5. `map_stoppedLocal_eq`: equality of the laws of the stopped trajectories, relabelled by the common vertices.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

universe u

namespace ParameterizedWalk

open ReflectedWalk Theorem16

/-! ## Hitting laws -/

section Hit

variable {V : Type u} [Countable V] [Nontrivial V] {G : ConductanceGraph V} {w : V → ℝ} {hmin : G.EnergyMinimizer}
  {𝓧 : ProcessFamily V}

/-- The killing `c = λ π/w` of Paper Lemma 2.18. -/
noncomputable def killOf (G : ConductanceGraph V) (w : V → ℝ) (lam : ℝ) (v : V) : ℝ≥0 :=
  (lam * G.pi v / w v).toNNReal

omit [Countable V] [Nontrivial V] in
lemma coe_killOf {lam : ℝ} (hlam : 0 ≤ lam) (hw : ∀ x, 0 < w x) (v : V) :
    (killOf G w lam v : ℝ) = lam * G.pi v / w v :=
  Real.coe_toNNReal _ (div_nonneg (mul_nonneg hlam (G.pi_nonneg v)) (hw v).le)

open Classical in
omit [Countable V] [Nontrivial V] in
lemma exists_isKilledMinimizer_indicator (hG : G.toSimpleGraph.Connected) (b : V → ℝ≥0) {A : Set V} (hA : A.Nonempty)
    (p : V) : ∃ u, IsKilledMinimizer G b A (fun v => if v = p then 1 else 0) u := by
  refine exists_isKilledMinimizer hG hA ⟨vertexBump p, fun v _ => ?_, killedEnergy_vertexBump_lt_top p⟩
  by_cases hv : v = p
  · subst hv
    simp [vertexBump_same]
  · simp [vertexBump_of_ne hv, hv]

open Classical in
/-- The hitting law in terms of the minimiser: `E_z[1_{X_T = p} e^{-λT}] = u(z)`. -/
theorem setLIntegral_discount_eq_ofReal (hG : G.toSimpleGraph.Connected) (hw : ∀ x, 0 < w x)
    (hsum : Summable fun x => G.pi x / w x) (h : IsReflectedWalk G w hmin 𝓧) {lam : ℝ} (hlam : 0 ≤ lam) {A : Set V}
    (hA : A.Nonempty) (p : V) {u : V → ℝ}
    (hu : IsKilledMinimizer G (killOf G w lam) A (fun v => if v = p then 1 else 0) u) (z : V) :
    ∫⁻ ω in stopEvent 𝓧.X (fun ω => hitT A (𝓧.trajectory ω)) p,
      discountAt lam (fun ω => hitT A (𝓧.trajectory ω)) ω ∂𝓧.P z = ENNReal.ofReal (u z) := by
  set τ : 𝓧.Ω → WithTop ℝ≥0 := fun ω => hitT A (𝓧.trajectory ω) with hτ
  have hτm : AEMeasurable τ (𝓧.P z) := aemeasurable_hitT h z A
  have hE := nullMeasurableSet_stopEvent' h z hτm p
  have hdm : AEMeasurable (discountAt lam τ) (𝓧.P z) := (measurable_discountFn lam).comp_aemeasurable hτm
  set g : V → ℝ := fun v => if v = p then 1 else 0 with hg
  set f : 𝓧.Ω → ℝ := fun ω => hitFunctional A g lam (𝓧.trajectory ω) with hf
  have hrep : u z = ∫ ω, f ω ∂𝓧.P z :=
    eq_integral_hitFunctional_indicator hG hw hsum h hlam (coe_killOf hlam hw) hA p hu z
  -- `f` is the indicator of the event times the discount
  have hpt : ∀ ω, ENNReal.ofReal (f ω) = (stopEvent 𝓧.X τ p).indicator (discountAt lam τ) ω := by
    intro ω
    by_cases hm : ω ∈ stopEvent 𝓧.X τ p
    · rw [indicator_of_mem hm]
      obtain ⟨hne, hv⟩ := hm
      have hv' : 𝓧.trajectory ω (hitT A (𝓧.trajectory ω)).untopA = some p := hv
      cases hs : τ ω with
      | top => exact absurd hs hne
      | coe a =>
        have hs' : hitT A (𝓧.trajectory ω) = a := hs
        have hun : (τ ω).untopA = a := by rw [hs]; rfl
        have hfval : f ω = Real.exp (-lam * a) := by
          show (𝓧.trajectory ω (hitT A (𝓧.trajectory ω)).untopA).elim 0 g *
            laplaceTop lam (hitT A (𝓧.trajectory ω)) = _
          rw [hv', hs', laplaceTop_coe]
          simp [hg]
        rw [hfval]
        simp only [discountAt, hun]
    · rw [indicator_of_notMem hm]
      have hzero : f ω = 0 := by
        cases hs : τ ω with
        | top =>
          have hs' : hitT A (𝓧.trajectory ω) = ⊤ := hs
          simp [hf, hitFunctional, hs']
        | coe a =>
          have hval : 𝓧.trajectory ω (hitT A (𝓧.trajectory ω)).untopA ≠ some p := fun hc =>
            hm ⟨by rw [hs]; exact WithTop.coe_ne_top, hc⟩
          simp only [hf, hitFunctional]
          cases hγ : 𝓧.trajectory ω (hitT A (𝓧.trajectory ω)).untopA with
          | none => simp
          | some v =>
            have hvp : v ≠ p := fun hc => hval (by rw [hγ, hc])
            simp [hg, hvp]
      simp [hzero]
  have hnn : 0 ≤ᵐ[𝓧.P z] f := ae_of_all _ fun ω => by
    refine mul_nonneg ?_ (laplaceTop_nonneg _ _)
    cases 𝓧.trajectory ω (hitT A (𝓧.trajectory ω)).untopA with
    | none => simp
    | some v =>
      simp only [Option.elim, hg]
      split_ifs <;> norm_num
  have hfm : AEStronglyMeasurable f (𝓧.P z) := by
    have h1 : f = fun ω => ((stopEvent 𝓧.X τ p).indicator (discountAt lam τ) ω).toReal := by
      funext ω
      rw [← hpt, ENNReal.toReal_ofReal]
      · refine mul_nonneg ?_ (laplaceTop_nonneg _ _)
        cases 𝓧.trajectory ω (hitT A (𝓧.trajectory ω)).untopA with
        | none => simp
        | some v =>
          simp only [Option.elim, hg]
          split_ifs <;> norm_num
    rw [h1]
    exact ((hdm.indicator₀ hE).ennreal_toReal).aestronglyMeasurable
  have hbound : ∫⁻ ω in stopEvent 𝓧.X τ p, discountAt lam τ ω ∂𝓧.P z ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.one_ne_top) ?_
    calc ∫⁻ ω in stopEvent 𝓧.X τ p, discountAt lam τ ω ∂𝓧.P z
        ≤ ∫⁻ _ in stopEvent 𝓧.X τ p, 1 ∂𝓧.P z := by
          refine lintegral_mono fun ω => ?_
          rw [discountAt, ENNReal.ofReal_le_one, Real.exp_le_one_iff]
          nlinarith [mul_nonneg hlam ((τ ω).untopA : ℝ≥0).coe_nonneg]
      _ ≤ 1 := by
          simp only [lintegral_const, one_mul, Measure.restrict_apply_univ]
          exact prob_le_one
  rw [hrep, integral_eq_lintegral_of_nonneg_ae hnn hfm, ENNReal.ofReal_toReal]
  · rw [← lintegral_indicator₀ hE]
    exact (lintegral_congr hpt).symm
  · rw [lintegral_congr hpt, lintegral_indicator₀ hE]
    exact hbound

end Hit

/-! ## Local data -/

section Local

variable {L V V' : Type u} [Countable V] [Nontrivial V] [Countable V'] [Nontrivial V']
  {G : ConductanceGraph V} {G' : ConductanceGraph V'} {w : V → ℝ} {w' : V' → ℝ}
  {hmin : G.EnergyMinimizer} {hmin' : G'.EnergyMinimizer} {𝓧 : ProcessFamily V} {𝓧' : ProcessFamily V'}
  {e : L → V} {e' : L → V'} {W : Set L}

/-- The data of Paper Lemma 2.22: two reflected walks on two graphs which agree around `W`. -/
structure LocalWalks (G : ConductanceGraph V) (G' : ConductanceGraph V') (w : V → ℝ) (w' : V' → ℝ)
    (hmin : G.EnergyMinimizer) (hmin' : G'.EnergyMinimizer) (𝓧 : ProcessFamily V) (𝓧' : ProcessFamily V')
    (e : L → V) (e' : L → V') (W : Set L) : Prop where
  iso : LocalIso G G' e e' W
  conn : G.toSimpleGraph.Connected
  conn' : G'.toSimpleGraph.Connected
  pos : ∀ x, 0 < w x
  pos' : ∀ x, 0 < w' x
  summable : Summable fun x => G.pi x / w x
  summable' : Summable fun x => G'.pi x / w' x
  rate_eq : ∀ l ∈ W, w (e l) = w' (e' l)
  walk : IsReflectedWalk G w hmin 𝓧
  walk' : IsReflectedWalk G' w' hmin' 𝓧'

variable (D : LocalWalks G G' w w' hmin hmin' 𝓧 𝓧' e e' W)

include D

omit [Countable V] [Nontrivial V] [Countable V'] [Nontrivial V'] in
lemma LocalWalks.killOf_eq {lam : ℝ} {W₀ : Set L} (hW₀ : W₀ ⊆ W) : ∀ l ∈ W₀,
    killOf G w lam (e l) = killOf G' w' lam (e' l) := fun l hl => by
  simp only [killOf, D.iso.pi_eq (hW₀ hl), D.rate_eq l (hW₀ hl)]

/-- **The hitting laws are local.** -/
theorem LocalWalks.setLIntegral_discount_local {lam : ℝ} (hlam : 0 ≤ lam) {W₀ : Set L} (hW₀ : W₀ ⊆ W) {l : L}
    (hl : l ∉ W₀) (z : L) :
    ∫⁻ ω in stopEvent 𝓧.X (fun ω => hitT (e '' W₀)ᶜ (𝓧.trajectory ω)) (e l),
      discountAt lam (fun ω => hitT (e '' W₀)ᶜ (𝓧.trajectory ω)) ω ∂𝓧.P (e z) =
    ∫⁻ ω in stopEvent 𝓧'.X (fun ω => hitT (e' '' W₀)ᶜ (𝓧'.trajectory ω)) (e' l),
      discountAt lam (fun ω => hitT (e' '' W₀)ᶜ (𝓧'.trajectory ω)) ω ∂𝓧'.P (e' z) := by
  classical
  have hne : ((e '' W₀)ᶜ : Set V).Nonempty := ⟨e l, fun hc => hl (D.iso.inj.mem_set_image.1 hc)⟩
  have hne' : ((e' '' W₀)ᶜ : Set V').Nonempty := ⟨e' l, fun hc => hl (D.iso.inj'.mem_set_image.1 hc)⟩
  obtain ⟨u, hu⟩ := exists_isKilledMinimizer_indicator D.conn (killOf G w lam) hne (e l)
  obtain ⟨u', hu'⟩ := exists_isKilledMinimizer_indicator D.conn' (killOf G' w' lam) hne' (e' l)
  rw [setLIntegral_discount_eq_ofReal D.conn D.pos D.summable D.walk hlam hne _ hu,
    setLIntegral_discount_eq_ofReal D.conn' D.pos' D.summable' D.walk' hlam hne' _ hu']
  have hcomp := IsKilledMinimizer.comp_eq_of_localIso (D.iso.mono hW₀) D.conn' hne' (D.killOf_eq hW₀) hu hu'
    (fun m _ => by simp [D.iso.inj.eq_iff, D.iso.inj'.eq_iff])
  have := congrFun hcomp z
  simp only [Function.comp_apply] at this
  rw [this]

omit D in
/-- A solution of `R = A + κ R` in `(0, ∞)` is unique. -/
lemma eq_of_eq_add_mul {R R' A κ : ℝ≥0∞} (hR : R = A + κ * R) (hR' : R' = A + κ * R') (hA : A ≠ 0) (htop : R ≠ ⊤)
    (htop' : R' ≠ ⊤) : R = R' := by
  have hAtop : A ≠ ⊤ := fun h => htop (by rw [hR, h, top_add])
  have hpos : R ≠ 0 := fun h => hA (by
    rw [h] at hR
    simpa using hR.symm)
  have hκ : κ ≠ ⊤ := fun h => htop (by rw [hR, h, ENNReal.top_mul hpos, add_top])
  have hr := congrArg ENNReal.toReal hR
  have hr' := congrArg ENNReal.toReal hR'
  rw [ENNReal.toReal_add hAtop (ENNReal.mul_ne_top hκ htop), ENNReal.toReal_mul] at hr
  rw [ENNReal.toReal_add hAtop (ENNReal.mul_ne_top hκ htop'), ENNReal.toReal_mul] at hr'
  have ha : 0 < A.toReal := ENNReal.toReal_pos hA hAtop
  have hk : κ.toReal ≠ 1 := fun hk => by
    rw [hk] at hr
    linarith
  have hsub : (1 - κ.toReal) * (R.toReal - R'.toReal) = 0 := by linarith
  have hk' : 1 - κ.toReal ≠ 0 := sub_ne_zero.2 (Ne.symm hk)
  have heq : R.toReal = R'.toReal := by
    have := (mul_eq_zero.1 hsub).resolve_left hk'
    linarith
  exact (ENNReal.toReal_eq_toReal_iff' htop htop').1 heq

/-- **The resolvent of the stopped walk is local.** -/
theorem LocalWalks.lintegral_occupation_local {lam : ℝ} (hlam : 0 < lam) (z l : L) :
    ∫⁻ γ, stoppedOccupation (e '' W) lam (e l) γ ∂𝓧.law (e z) =
      ∫⁻ γ, stoppedOccupation (e' '' W) lam (e' l) γ ∂𝓧'.law (e' z) := by
  classical
  have hinj := D.iso.inj
  have hinj' := D.iso.inj'
  by_cases hl : l ∈ W
  · -- the expected occupation from `l`
    obtain ⟨R, hRdef⟩ : ∃ R : L → ℝ≥0∞, ∀ m, R m = ∫⁻ γ, stoppedOccupation (e '' W) lam (e l) γ ∂𝓧.law (e m) :=
      ⟨_, fun _ => rfl⟩
    obtain ⟨R', hRdef'⟩ : ∃ R' : L → ℝ≥0∞, ∀ m, R' m =
        ∫⁻ γ, stoppedOccupation (e' '' W) lam (e' l) γ ∂𝓧'.law (e' m) := ⟨_, fun _ => rfl⟩
    have hy : e l ∈ e '' W := mem_image_of_mem e hl
    have hy' : e' l ∈ e' '' W := mem_image_of_mem e' hl
    have himg : e '' W \ {e l} = e '' (W \ {l}) := by rw [image_sdiff hinj, image_singleton]
    have himg' : e' '' W \ {e' l} = e' '' (W \ {l}) := by rw [image_sdiff hinj', image_singleton]
    -- the hitting factor
    have hnotin : l ∉ W \ {l} := fun h => h.2 rfl
    obtain ⟨a, ha, haeq⟩ : ∃ a : L → ℝ≥0∞,
        (∀ m, a m = ∫⁻ ω in stopEvent 𝓧.X (fun ω => hitT (e '' (W \ {l}))ᶜ (𝓧.trajectory ω)) (e l),
          discountAt lam (fun ω => hitT (e '' (W \ {l}))ᶜ (𝓧.trajectory ω)) ω ∂𝓧.P (e m)) ∧
        ∀ m, a m = ∫⁻ ω in stopEvent 𝓧'.X (fun ω => hitT (e' '' (W \ {l}))ᶜ (𝓧'.trajectory ω)) (e' l),
          discountAt lam (fun ω => hitT (e' '' (W \ {l}))ᶜ (𝓧'.trajectory ω)) ω ∂𝓧'.P (e' m) :=
      ⟨_, fun _ => rfl, fun m => D.setLIntegral_discount_local hlam.le sdiff_subset hnotin m⟩
    have hR1 : ∀ m, R m = a m * R l := fun m => by
      have := lintegral_occupation_hit D.walk lam (e m) hy
      rw [himg] at this
      rw [hRdef, hRdef, ha]
      exact this
    have hR1' : ∀ m, R' m = a m * R' l := fun m => by
      have := lintegral_occupation_hit D.walk' lam (e' m) hy'
      rw [himg'] at this
      rw [hRdef', hRdef', haeq]
      exact this
    -- the coefficient
    obtain ⟨κ, hκ⟩ : ∃ κ : ℝ≥0∞, κ = ∑' m, if m ∈ W then exitDiscount (w (e l)) lam *
      ENNReal.ofReal (G.c (e l) (e m) / G.pi (e l)) * a m else 0 := ⟨_, rfl⟩
    have hsum : ∀ (ρ : L → ℝ≥0∞) (hρ : ∀ m, ρ m = a m * ρ l) (F : V → ℝ≥0∞) (hF : ∀ m, F (e m) = ρ m),
        (∑' v, if v ∈ e '' W then exitDiscount (w (e l)) lam * ENNReal.ofReal (G.c (e l) v / G.pi (e l)) * F v
          else 0) = κ * ρ l := by
      intro ρ hρ F hF
      rw [← hinj.tsum_eq (f := fun v => if v ∈ e '' W then
        exitDiscount (w (e l)) lam * ENNReal.ofReal (G.c (e l) v / G.pi (e l)) * F v else 0)]
      · rw [hκ, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun m => ?_
        by_cases hm : m ∈ W
        · simp only [hinj.mem_set_image, hm, ↓reduceIte, hF, hρ m]
          ring
        · simp [hinj.mem_set_image, hm]
      · intro v hv
        by_contra hne
        apply hv
        have : v ∉ e '' W := fun ⟨m, _, hm⟩ => hne ⟨m, hm⟩
        simp [this]
    have hsum' : ∀ (ρ : L → ℝ≥0∞) (hρ : ∀ m, ρ m = a m * ρ l) (F : V' → ℝ≥0∞) (hF : ∀ m, F (e' m) = ρ m),
        (∑' v, if v ∈ e' '' W then exitDiscount (w' (e' l)) lam * ENNReal.ofReal (G'.c (e' l) v / G'.pi (e' l)) * F v
          else 0) = κ * ρ l := by
      intro ρ hρ F hF
      rw [← hinj'.tsum_eq (f := fun v => if v ∈ e' '' W then
        exitDiscount (w' (e' l)) lam * ENNReal.ofReal (G'.c (e' l) v / G'.pi (e' l)) * F v else 0)]
      · rw [hκ, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun m => ?_
        by_cases hm : m ∈ W
        · simp only [hinj'.mem_set_image, hm, ↓reduceIte, hF, hρ m, ← D.rate_eq l hl, ← D.iso.pi_eq hl,
            ← D.iso.c_eq l hl m]
          ring
        · simp [hinj'.mem_set_image, hm]
      · intro v hv
        by_contra hne
        apply hv
        have : v ∉ e' '' W := fun ⟨m, _, hm⟩ => hne ⟨m, hm⟩
        simp [this]
    have hexit : R l = exitUpTo (w (e l)) lam + κ * R l := by
      have := lintegral_occupation_exit D.conn D.walk lam hy
      rw [hsum R hR1 (fun v => ∫⁻ γ, stoppedOccupation (e '' W) lam (e l) γ ∂𝓧.law v)
        (fun m => (hRdef m).symm)] at this
      rw [hRdef l]
      rw [hRdef l] at this
      exact this
    have hexit' : R' l = exitUpTo (w (e l)) lam + κ * R' l := by
      have := lintegral_occupation_exit D.conn' D.walk' lam hy'
      rw [hsum' R' hR1' (fun v => ∫⁻ γ, stoppedOccupation (e' '' W) lam (e' l) γ ∂𝓧'.law v)
        (fun m => (hRdef' m).symm), ← D.rate_eq l hl] at this
      rw [hRdef' l]
      rw [hRdef' l] at this
      exact this
    have hfin : R l ≠ ⊤ := by
      rw [hRdef, lintegral_stoppedOccupation D.walk]
      exact (laplaceInt_lt_top hlam (margin_le_one _ _ _ _)).ne
    have hfin' : R' l ≠ ⊤ := by
      rw [hRdef', lintegral_stoppedOccupation D.walk']
      exact (laplaceInt_lt_top hlam (margin_le_one _ _ _ _)).ne
    have hRl := eq_of_eq_add_mul hexit hexit' (exitUpTo_ne_zero D.walk (e l) lam) hfin hfin'
    rw [← hRdef, ← hRdef', hR1 z, hR1' z, hRl]
  · -- the stopped value
    have hv : e l ∉ e '' W := fun hc => hl (hinj.mem_set_image.1 hc)
    have hv' : e' l ∉ e' '' W := fun hc => hl (hinj'.mem_set_image.1 hc)
    rw [lintegral_occupation_of_notMem D.walk hlam (e z) hv, lintegral_occupation_of_notMem D.walk' hlam (e' z) hv',
      D.setLIntegral_discount_local hlam.le subset_rfl hl z]

end Local

end ParameterizedWalk
