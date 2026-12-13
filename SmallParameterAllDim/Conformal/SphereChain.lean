import HigherDimLQGMetric.Shell.Chain
import HigherDimLQGMetric.Shell.Defs

/-!
# The sphere-chain comparison on a domain of `ℝ^d` (packet C11 of `blueprint/C.md`; [C] Lemma 4.2)

Source: the website note [C] = `source/inputs/refC-website-higher-dimensional-conformal-covariance.pdf`, Lemma 4.2
(sphere-chain comparison), p. 12: for continuous length metrics `D₁, D₂` on `U`, if the events (4.7)
`sup_{u,v ∈ ∂B_r(z)} D₂(u, v; A(z, r)) ≤ C · D₁(∂B_{r/2}(z), ∂B_r(z); U)` satisfy the covering conclusion of Lemma 4.1, then
a.s. `D₂ ≤ C D₁` on `U × U`. This file proves the **deterministic content** of the lemma (the probabilistic part is the
covering Lemma 4.1, packet C10): given, for every compact `K ⊆ U` and every `ε > 0`, a cover of `K` by half-balls
`B_{r/2}(w)` of good balls with `ρ ≤ r ≤ ε` (some `ρ > 0`), and on every good ball the sphere bound
`D₂(u, v) ≤ C · D₁(∂B_{r/2}(w), ∂B_r(w); U)` for `u, v ∈ ∂B_r(w)`, we get `D₂(x, y) ≤ C · D₁(x, y; U)` for **all** `x, y`.

Generality, as needed by the consumer C12 (`D₁ = D_U = D_h(·,·;U)`, `D₂ = E = mobMetric …`, which is `∞` off the domain):
* `D₂ : Rd d → Rd d → ℝ≥0∞` is any function with the triangle inequality; neither symmetry, nor finiteness, nor
  `D₂ x x = 0`, nor the length property is needed. Continuity is needed only at the diagonal of `U`, in the weak form
  `D₂ x y → 0` and `D₂ y x → 0` as `y → x ∈ U` (`IsDiagContOn`; it follows from continuity on `U × U` and zero diagonal,
  `isDiagContOn_of_continuousOn`). The chain is run with `diagZeroRd D₂` (diagonal set to `0`), as in the planar
  `SmallGammaGeodesics.CC.diagZero` (`SmallGammaGeodesics/CC/BiLipChain.lean:39`).
* The sphere bound is assumed for the plain values `D₂ u v` (weaker than for the internal values `D₂(u, v; A)` of (4.7),
  since `D₂ ≤ D₂(·,·;A)` for every internal metric), against the **internal** crossing distance
  `acrossDistOn D₁ U w (r/2) r = inf_{u ∈ ∂B_{r/2}, v ∈ ∂B_r} D₁(u, v; U)` (≥ the whole-space crossing distance
  `HigherDimLQGMetric.acrossDist`, so the variant `le_mul_of_sphereChainOn_acrossDist` with `acrossDist` follows). By [C]
  (4.3) the two agree when the shell lies in `U` for a length metric `D₁`, but this is not needed.
* `D₁ : ContMetric d` is any continuous metric (the length property is not used: the conclusion is stated for the internal
  metric `D₁(·,·;U)`, the infimum of `D₁`-lengths of paths in `U`, which is what [C] Lemma 4.2's proof bounds).
* `U` is any set (openness is not used), and `0 < C`. (For `C = 0` the "all `x, y`" form is false when `D₁(x, y; U) = ∞`,
  since `0 · ∞ = 0` in `ℝ≥0∞`: take `U = ∅` and `D₂ = 1` off the diagonal.)

Main results:
* `le_mul_len_of_sphereChain`: along one path `P : [0,1] → U`, `D₂(P 0, P 1) ≤ C · len(P; D₁)`;
* `le_mul_of_sphereChainOn` (**C11**): `D₂ x y ≤ C · D₁(x, y; U)` for all `x, y`;
* `le_mul_of_sphereChainOn_acrossDist`: the same with the whole-space crossing distance in the sphere bound;
* `sphereChainCoverOn_of_eventually`: the cover hypothesis from Lemma 4.1's form (every compact `K ⊆ U`, eventually along
  scales `ε_n → 0`, radii in `[ε_n², ε_n]`).

Proof (as in [C], via `HigherDimLQGMetric.sphere_chain`, `HigherDimLQGMetric/Shell/Chain.lean:24`): for a path `P` in `U`
of finite `D₁`-length, the image `P([0,1])` is a compact subset of `U`; its cover at scale `ε` and the exit-time chain of
`sphere_chain` (with `ℓ(s) = len(P|[0,s]; D₁)`) give `x', y'` within `2ε` of `P 0`, `P 1` with
`D₂(x', y') ≤ C · len(P)` — each good ball's bound is charged to a sub-crossing of `P` from `∂B_{r/2}` to `∂B_r` (found by the
intermediate value theorem), whose length dominates the internal crossing distance since the sub-path lies in `U`. Then
`D₂(P 0, P 1) ≤ D₂(P 0, x') + D₂(x', y') + D₂(y', P 1)` and continuity at the diagonal; finally the infimum over paths.
This is the port of `HigherDimLQGMetric.bilip_compare_of_path_cover` (`HigherDimLQGMetric/Bilip/CompareDet.lean:16`) and
`bilip_compare_of_eventual_grids` (`Bilip/CompareCover.lean:57`) from whole-space `ContMetric`s to a domain and an
extended-valued `D₂`; the planar domain model is `SmallGammaGeodesics.CC.local_le_of_covers` + `le_mul_internal_of_local`
(`SmallGammaGeodesics/CC/BiLipChain.lean:230`, `LocalGlobal.lean:146`), which needs geodesics; near-minimal paths suffice
here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Metric Filter Topology
open scoped ENNReal

namespace SmallParameterAllDim.Mob

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ## 1. The function with zero diagonal -/

/-- `δ` with the diagonal set to `0` (the `Rd d` copy of `SmallGammaGeodesics.CC.diagZero`). -/
def diagZeroRd (δ : Rd d → Rd d → ℝ≥0∞) (x y : Rd d) : ℝ≥0∞ := if x = y then 0 else δ x y

lemma diagZeroRd_self (δ : Rd d → Rd d → ℝ≥0∞) (x : Rd d) : diagZeroRd δ x x = 0 := by
  simp [diagZeroRd]

lemma diagZeroRd_le (δ : Rd d → Rd d → ℝ≥0∞) (x y : Rd d) : diagZeroRd δ x y ≤ δ x y := by
  unfold diagZeroRd
  split_ifs
  · exact bot_le
  · exact le_rfl

lemma diagZeroRd_triangle {δ : Rd d → Rd d → ℝ≥0∞} (htri : ∀ x y z, δ x z ≤ δ x y + δ y z)
    (x y z : Rd d) : diagZeroRd δ x z ≤ diagZeroRd δ x y + diagZeroRd δ y z := by
  by_cases hxz : x = z
  · subst hxz; rw [diagZeroRd_self]; exact bot_le
  by_cases hxy : x = y
  · subst hxy; rw [diagZeroRd_self, zero_add]
  by_cases hyz : y = z
  · subst hyz; rw [diagZeroRd_self, add_zero]
  simp only [diagZeroRd, hxz, hxy, hyz, ite_false]
  exact htri x y z

/-- `δ x y ≤ δ x x' + diagZeroRd δ x' y' + δ y' y` (no assumption on the diagonal of `δ`). -/
lemma le_add_diagZeroRd_add {δ : Rd d → Rd d → ℝ≥0∞} (htri : ∀ x y z, δ x z ≤ δ x y + δ y z)
    (x y x' y' : Rd d) : δ x y ≤ δ x x' + diagZeroRd δ x' y' + δ y' y := by
  by_cases h : x' = y'
  · subst h
    rw [diagZeroRd_self, add_zero]
    exact htri x x' y
  · simp only [diagZeroRd, h, ite_false]
    calc δ x y ≤ δ x x' + δ x' y := htri _ _ _
      _ ≤ δ x x' + (δ x' y' + δ y' y) := by gcongr; exact htri _ _ _
      _ = δ x x' + δ x' y' + δ y' y := (add_assoc _ _ _).symm

/-! ## 2. Continuity at the diagonal -/

/-- **Continuity at the diagonal of `U`**: `δ x y → 0` and `δ y x → 0` as `y → x`, for every `x ∈ U`. -/
def IsDiagContOn (δ : Rd d → Rd d → ℝ≥0∞) (U : Set (Rd d)) : Prop :=
  ∀ x ∈ U, Tendsto (fun y => δ x y) (𝓝 x) (𝓝 0) ∧ Tendsto (fun y => δ y x) (𝓝 x) (𝓝 0)

/-- Continuity on `U × U` with zero diagonal gives continuity at the diagonal (`U` open). -/
theorem isDiagContOn_of_continuousOn {δ : Rd d → Rd d → ℝ≥0∞} {U : Set (Rd d)} (hU : IsOpen U)
    (hc : ContinuousOn (fun p : Rd d × Rd d => δ p.1 p.2) (U ×ˢ U)) (h0 : ∀ x ∈ U, δ x x = 0) :
    IsDiagContOn δ U := by
  intro x hx
  have hcx : ContinuousAt (fun p : Rd d × Rd d => δ p.1 p.2) (x, x) :=
    hc.continuousAt ((hU.prod hU).mem_nhds ⟨hx, hx⟩)
  have h1 : Tendsto (fun y : Rd d => ((x, y) : Rd d × Rd d)) (𝓝 x) (𝓝 (x, x)) :=
    (continuous_const.prodMk continuous_id).tendsto x
  have h2 : Tendsto (fun y : Rd d => ((y, x) : Rd d × Rd d)) (𝓝 x) (𝓝 (x, x)) :=
    (continuous_id.prodMk continuous_const).tendsto x
  refine ⟨?_, ?_⟩
  · have := hcx.tendsto.comp h1
    rwa [h0 x hx] at this
  · have := hcx.tendsto.comp h2
    rwa [h0 x hx] at this

/-- **Passing to the limit**: if `δ` is continuous at the diagonal at `x` and `y` and, for every `ε > 0`,
`diagZeroRd δ x' y' ≤ c` for some `x', y'` within `ε` of `x, y`, then `δ x y ≤ c`. -/
theorem le_of_forall_near_diagZeroRd {δ : Rd d → Rd d → ℝ≥0∞} (htri : ∀ x y z, δ x z ≤ δ x y + δ y z)
    {x y : Rd d} (hx : Tendsto (fun x' => δ x x') (𝓝 x) (𝓝 0))
    (hy : Tendsto (fun y' => δ y' y) (𝓝 y) (𝓝 0)) {c : ℝ≥0∞}
    (hnear : ∀ ε : ℝ, 0 < ε → ∃ x' y', ‖x' - x‖ ≤ ε ∧ ‖y' - y‖ ≤ ε ∧ diagZeroRd δ x' y' ≤ c) :
    δ x y ≤ c := by
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  have hη2 : (0 : ℝ≥0∞) < (η : ℝ≥0∞) / 2 := by
    apply ENNReal.div_pos_iff.2
    exact ⟨by exact_mod_cast hη.ne', by simp⟩
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.eventually_nhds_iff.1 (hx (Iio_mem_nhds hη2))
  obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.eventually_nhds_iff.1 (hy (Iio_mem_nhds hη2))
  obtain ⟨x', y', hx', hy', hxy⟩ := hnear (min ε₁ ε₂ / 2) (by positivity)
  have h1 : δ x x' < η / 2 := hb₁ (by
    rw [dist_eq_norm]
    linarith [min_le_left ε₁ ε₂])
  have h2 : δ y' y < η / 2 := hb₂ (by
    rw [dist_eq_norm]
    linarith [min_le_right ε₁ ε₂])
  calc δ x y ≤ δ x x' + diagZeroRd δ x' y' + δ y' y := le_add_diagZeroRd_add htri x y x' y'
    _ ≤ η / 2 + c + η / 2 := by gcongr
    _ = c + η := by rw [add_comm (η / 2 : ℝ≥0∞) c, add_assoc, ENNReal.add_halves]

/-! ## 3. The internal crossing distance and the cover hypothesis -/

/-- **The internal crossing distance** `D(∂B_a(z), ∂B_b(z); U)` of [C] (4.7): the infimum of `D(u, v; U)` over
`u ∈ ∂B_a(z)`, `v ∈ ∂B_b(z)`. -/
def acrossDistOn (D : ContMetric d) (U : Set (Rd d)) (z : Rd d) (a b : ℝ) : ℝ≥0∞ :=
  ⨅ (u ∈ sphere z a) (v ∈ sphere z b), D.internal U u v

/-- the whole-space crossing distance is at most the internal one -/
theorem acrossDist_le_acrossDistOn (D : ContMetric d) (U : Set (Rd d)) (z : Rd d) (a b : ℝ) :
    acrossDist D z a b ≤ acrossDistOn D U z a b := by
  unfold acrossDist acrossDistOn
  exact iInf₂_mono fun u _ => iInf₂_mono fun v _ => D.ofReal_le_internal U u v

/-- **The cover hypothesis** (the conclusion of [C] Lemma 4.1, in the form used by Lemma 4.2): for every compact
`K ⊆ U` and every `ε > 0` there is `ρ > 0` such that every point of `K` lies in `B_{r/2}(w)` for some good `(w, r)` with
`ρ ≤ r ≤ ε`. -/
def SphereChainCoverOn (U : Set (Rd d)) (good : Rd d → ℝ → Prop) : Prop :=
  ∀ K : Set (Rd d), IsCompact K → K ⊆ U → ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ x ∈ K, ∃ w r, ρ ≤ r ∧ r ≤ ε ∧ ‖x - w‖ < r / 2 ∧ good w r

/-- **The cover hypothesis from Lemma 4.1's form**: if for every compact `K ⊆ U`, eventually along positive scales
`ε_n → 0`, every point of `K` lies in a good `B_{r/2}(w)` with `ε_n² ≤ r ≤ ε_n`, then `SphereChainCoverOn U good`. -/
theorem sphereChainCoverOn_of_eventually {U : Set (Rd d)} {good : Rd d → ℝ → Prop} (εs : ℕ → ℝ)
    (hεs : ∀ n, 0 < εs n) (hlim : Tendsto εs atTop (𝓝 0))
    (hcov : ∀ K : Set (Rd d), IsCompact K → K ⊆ U → ∀ᶠ n in atTop,
      ∀ x ∈ K, ∃ w r, εs n ^ 2 ≤ r ∧ r ≤ εs n ∧ ‖x - w‖ < r / 2 ∧ good w r) :
    SphereChainCoverOn U good := by
  intro K hK hKU ε hε
  obtain ⟨n, hn, hnε⟩ := ((hcov K hK hKU).and (hlim.eventually (Iio_mem_nhds hε))).exists
  refine ⟨εs n ^ 2, pow_pos (hεs n) 2, fun x hx => ?_⟩
  obtain ⟨w, r, h1, h2, h3, h4⟩ := hn x hx
  exact ⟨w, r, h1, h2.trans (le_of_lt hnε), h3, h4⟩

/-! ## 4. Along one path -/

/-- **The sphere-chain comparison along one path in `U`**: for a continuous `P : [0,1] → U`,
`D₂(P 0, P 1) ≤ C · len(P; D₁)`. -/
theorem le_mul_len_of_sphereChain (hd : 2 ≤ d) (D₁ : ContMetric d) {D₂ : Rd d → Rd d → ℝ≥0∞}
    (htri : ∀ x y z, D₂ x z ≤ D₂ x y + D₂ y z) {U : Set (Rd d)} (hcont : IsDiagContOn D₂ U)
    {C : ℝ} (hC : 0 < C) (good : Rd d → ℝ → Prop)
    (hgood : ∀ w r, good w r → ∀ u ∈ sphere w r, ∀ v ∈ sphere w r,
      D₂ u v ≤ ENNReal.ofReal C * acrossDistOn D₁ U w (r / 2) r)
    (hcov : SphereChainCoverOn U good)
    (P : ℝ → Rd d) (hP : ContinuousOn P (Icc 0 1)) (hPU : MapsTo P (Icc 0 1) U) :
    D₂ (P 0) (P 1) ≤ ENNReal.ofReal C * D₁.len P 0 1 := by
  by_cases hLfin : D₁.len P 0 1 = ∞
  · rw [hLfin, ENNReal.mul_top (by simpa using hC)]
    exact le_top
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let ℓ : ℝ → ℝ := fun s => (D₁.len P 0 s).toReal
  have hfin : ∀ a b, 0 ≤ a → b ≤ 1 → D₁.len P a b ≠ ∞ := by
    intro a b ha hb
    exact ne_top_of_le_ne_top hLfin (D₁.len_mono P ha hb)
  have hsub : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 →
      (D₁.len P a b).toReal = ℓ b - ℓ a := by
    intro a b ha hab hb
    have hadd := D₁.len_add P ha hab
    have he : ℓ b = (D₁.len P 0 a).toReal + (D₁.len P a b).toReal := by
      simp only [ℓ]
      rw [← hadd, ENNReal.toReal_add (hfin 0 a le_rfl (hab.trans hb)) (hfin a b ha hb)]
    linarith
  have hℓ : MonotoneOn ℓ (Icc 0 1) := by
    intro a ha b hb hab
    have h := hsub a b ha.1 hab hb.2
    linarith [ENNReal.toReal_nonneg (a := D₁.len P a b)]
  have hK : IsCompact (P '' Icc (0 : ℝ) 1) := isCompact_Icc.image_of_continuousOn hP
  have hKU : P '' Icc (0 : ℝ) 1 ⊆ U := by
    rintro _ ⟨s, hs, rfl⟩
    exact hPU hs
  -- the chain at every scale `ε`
  have hnear : ∀ ε : ℝ, 0 < ε → ∃ x' y', ‖x' - P 0‖ ≤ ε ∧ ‖y' - P 1‖ ≤ ε ∧
      diagZeroRd D₂ x' y' ≤ ENNReal.ofReal C * D₁.len P 0 1 := by
    intro ε hε
    obtain ⟨ρ, hρ, hcovK⟩ := hcov _ hK hKU (ε / 2) (by positivity)
    obtain ⟨x', y', hx', hy', hxy⟩ := sphere_chain hd (diagZeroRd D₂) (diagZeroRd_self D₂)
      (diagZeroRd_triangle htri) hρ P hP ℓ hℓ good
      (fun s hs => hcovK (P s) ⟨s, hs, rfl⟩) (ENNReal.ofReal C) (by
        intro w r hg a ha b hb hab ha' hb' u hu v hv
        have hr0 : 0 ≤ r := hb' ▸ norm_nonneg _
        have hcontab : ContinuousOn (fun t => ‖P t - w‖) (Icc a b) :=
          ((hP.mono (Icc_subset_Icc ha.1 hb.2)).sub continuousOn_const).norm
        obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc hab hcontab
          (show r / 2 ∈ Icc ‖P a - w‖ ‖P b - w‖ from ⟨ha'.le, by rw [hb']; linarith⟩)
        have hsSphere : P s ∈ sphere w (r / 2) := by
          rw [mem_sphere, dist_eq_norm]; exact hfs
        have hbSphere : P b ∈ sphere w r := by
          rw [mem_sphere, dist_eq_norm]; exact hb'
        have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩
        have hacross : acrossDistOn D₁ U w (r / 2) r ≤ D₁.internal U (P s) (P b) := by
          unfold acrossDistOn
          exact iInf₂_le_of_le (P s) hsSphere (iInf₂_le (P b) hbSphere)
        have hint : D₁.internal U (P s) (P b) ≤ D₁.len P s b :=
          D₁.internal_le_len hs.2 (hP.mono (Icc_subset_Icc hs01.1 hb.2))
            (hPU.mono_left (Icc_subset_Icc hs01.1 hb.2))
        have hlenAB : D₁.len P s b ≤ D₁.len P a b := D₁.len_mono P hs.1 le_rfl
        have hto : D₁.len P a b = ENNReal.ofReal (ℓ b - ℓ a) := by
          rw [← hsub a b ha.1 hab hb.2]
          exact (ENNReal.ofReal_toReal (hfin a b ha.1 hb.2)).symm
        calc diagZeroRd D₂ u v ≤ D₂ u v := diagZeroRd_le D₂ u v
          _ ≤ ENNReal.ofReal C * acrossDistOn D₁ U w (r / 2) r := hgood w r hg u hu v hv
          _ ≤ ENNReal.ofReal C * D₁.len P a b := by
            gcongr
            exact hacross.trans (hint.trans hlenAB)
          _ = ENNReal.ofReal C * ENNReal.ofReal (ℓ b - ℓ a) := by rw [hto])
    refine ⟨x', y', by linarith, by linarith, hxy.trans (le_of_eq ?_)⟩
    have h01 : ℓ 1 - ℓ 0 = (D₁.len P 0 1).toReal := by
      simp only [ℓ, D₁.len_of_ge P le_rfl, ENNReal.toReal_zero, sub_zero]
    rw [h01, ENNReal.ofReal_toReal hLfin]
  exact le_of_forall_near_diagZeroRd htri (hcont _ (hPU h0I)).1 (hcont _ (hPU h1I)).2 hnear

/-! ## 5. The domain comparison (C11) -/

/-- **[C] Lemma 4.2, deterministic form (packet C11)**: let `D₁` be a continuous metric on `ℝ^d` (`d ≥ 2`), `U ⊆ ℝ^d`,
and `D₂ : ℝ^d → ℝ^d → [0, ∞]` with the triangle inequality, continuous at the diagonal of `U`. If every compact subset of
`U` is covered, at arbitrarily small scales, by half-balls `B_{r/2}(w)` of good balls (`SphereChainCoverOn U good`), and
every good ball satisfies `D₂(u, v) ≤ C · D₁(∂B_{r/2}(w), ∂B_r(w); U)` for `u, v ∈ ∂B_r(w)`, then
`D₂(x, y) ≤ C · D₁(x, y; U)` for all `x, y` (both sides `∞`-valued; the right side is `∞` unless `x, y ∈ U` are joined by
a path of finite `D₁`-length in `U`). -/
theorem le_mul_of_sphereChainOn (hd : 2 ≤ d) (D₁ : ContMetric d) {D₂ : Rd d → Rd d → ℝ≥0∞}
    (htri : ∀ x y z, D₂ x z ≤ D₂ x y + D₂ y z) {U : Set (Rd d)} (hcont : IsDiagContOn D₂ U)
    {C : ℝ} (hC : 0 < C) (good : Rd d → ℝ → Prop)
    (hgood : ∀ w r, good w r → ∀ u ∈ sphere w r, ∀ v ∈ sphere w r,
      D₂ u v ≤ ENNReal.ofReal C * acrossDistOn D₁ U w (r / 2) r)
    (hcov : SphereChainCoverOn U good) (x y : Rd d) :
    D₂ x y ≤ ENNReal.ofReal C * D₁.internal U x y := by
  rw [ContMetric.internal_eq_iInf_len,
    ENNReal.mul_iInf_of_ne (by simpa using hC) ENNReal.ofReal_ne_top]
  refine le_iInf fun P => ?_
  rw [ENNReal.mul_iInf_of_ne (by simpa using hC) ENNReal.ofReal_ne_top]
  refine le_iInf fun hP => ?_
  rw [ENNReal.mul_iInf_of_ne (by simpa using hC) ENNReal.ofReal_ne_top]
  refine le_iInf fun h0 => ?_
  rw [ENNReal.mul_iInf_of_ne (by simpa using hC) ENNReal.ofReal_ne_top]
  refine le_iInf fun h1 => ?_
  rw [ENNReal.mul_iInf_of_ne (by simpa using hC) ENNReal.ofReal_ne_top]
  refine le_iInf fun hPU => ?_
  subst h0 h1
  exact le_mul_len_of_sphereChain hd D₁ htri hcont hC good hgood hcov P hP hPU

/-- **C11 with the whole-space crossing distance** `HigherDimLQGMetric.acrossDist` in the sphere bound (a stronger
hypothesis, since `acrossDist ≤ acrossDistOn`; by [C] (4.3) the two agree when the shell lies in `U` and `D₁` is a length
metric). -/
theorem le_mul_of_sphereChainOn_acrossDist (hd : 2 ≤ d) (D₁ : ContMetric d) {D₂ : Rd d → Rd d → ℝ≥0∞}
    (htri : ∀ x y z, D₂ x z ≤ D₂ x y + D₂ y z) {U : Set (Rd d)} (hcont : IsDiagContOn D₂ U)
    {C : ℝ} (hC : 0 < C) (good : Rd d → ℝ → Prop)
    (hgood : ∀ w r, good w r → ∀ u ∈ sphere w r, ∀ v ∈ sphere w r,
      D₂ u v ≤ ENNReal.ofReal C * acrossDist D₁ w (r / 2) r)
    (hcov : SphereChainCoverOn U good) (x y : Rd d) :
    D₂ x y ≤ ENNReal.ofReal C * D₁.internal U x y :=
  le_mul_of_sphereChainOn hd D₁ htri hcont hC good
    (fun w r hg u hu v hv => (hgood w r hg u hu v hv).trans
      (by gcongr; exact acrossDist_le_acrossDistOn D₁ U w _ _)) hcov x y

end SmallParameterAllDim.Mob

end
