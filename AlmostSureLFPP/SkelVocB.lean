import AlmostSureLFPP.SkelVoc
import AlmostSureLFPP.StatementCheckField
import NonposCharge.Defs.Epigraph
import PositiveQMetric.Bridges.F0.Common

/-!
# Cutoff models, units, the package

**Normalized cutoff metrics are path metrics.** `a^{-1} D^{φ}` is the path metric of the field `φ - ψ⁻¹ log a` (`pathMet_nfld`). So a normalized cutoff metric is always `pathMet ψ φ` for a random `φ : Ω → C(Space d, ℝ)`, and its weight `e^{ψf}·` is `pathMet ψ (φ + f)`.

**Worlds.** `World P` is what the cutoffs are made from: a pinned field `h` (model (H)), or a white noise `S` in dimension `d ≥ 3` with the pinned field `h = S.hp .sphere` (model (W)).
`W.cut o ε` is the cutoff field: `h ∗ κ_ε` for a field world and `o = some κ`; for a noise world the sharp field `S.hcut .sphere ε` (`o = none`) or `S.hcut .sphere ε ∗ κ_ε` (`o = some κ`).
`W.Adm o ρ₀`: the case (field world, `none`) is excluded and `supp κ ⊆ B_{ρ₀}`. All constants depend on the noise kernel `W.ker` (`none` for a field world), on `ρ₀`, `d`, `ψ`, `q`, never on the probability space, `κ`, or the normalizer.
The heat kernel is not a world (no compact support, so its shells are not local): its package comes from the tightness of [DG] in the plane, where loops cross arms.

**Units at `(z,r)`, `r = 2^{-j}`, depth `v`**: `s_D = r^{ψq}e^{ψc}`, `s_T = (a_{v-j}/a_v) r e^{ψc}` with the same random `c`; the ratio `κ_v(j) = s_T/s_D` is the number `kap ψ q a v j`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open HigherDimLQGMetric (IsNormalizedLGF addFun ofCont addConst affineComp)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Skel
variable {d : ℕ}

/-! ### Depths, normalized fields, epigraphs -/

/-- the cutoff `ε = 2^{-v}` of depth `v` -/
def dep (v : ℝ) : Scale := ⟨(2 : ℝ) ^ (-v), Real.rpow_pos_of_pos two_pos _⟩

/-- the depth `v = log₂(1/ε)` -/
def dpt (ε : Scale) : ℝ := -Real.logb 2 ε.1

theorem dep_dpt (ε : Scale) : dep (dpt ε) = ε := Subtype.ext (by rw [dep, dpt]; simp only [neg_neg]; exact Real.rpow_logb two_pos (by norm_num) ε.2)

theorem dpt_dep (v : ℝ) : dpt (dep v) = v := by rw [dep, dpt]; simp only [Real.logb_rpow two_pos (by norm_num : (2 : ℝ) ≠ 1), neg_neg]

/-- `φ - ψ⁻¹ log a`, so that `e^{ψ(φ - ψ⁻¹ log a)} = a⁻¹ e^{ψφ}` -/
def nfld (ψ a : ℝ) (φ : C(Space d, ℝ)) : C(Space d, ℝ) := φ - ContinuousMap.const _ (Real.log a / ψ)

/-- the path metric of `e^{ψφ}` as an element of the space of lsc functions -/
def pLSC (ψ : ℝ) (φ : C(Space d, ℝ)) : LSC d := ⟨pathMet ψ φ, by
  have h : (pathMet ψ φ : Space d × Space d → ℝ≥0∞) = lfppDist ψ φ := funext fun p => pathMet_apply ψ φ p.1 p.2
  rw [h]; exact (ST.continuous_lfppDist ψ φ.continuous).lowerSemicontinuous⟩

theorem pLSC_apply (ψ : ℝ) (φ : C(Space d, ℝ)) (p : Space d × Space d) : pLSC ψ φ p = lfppDist ψ φ p := pathMet_apply ψ φ p.1 p.2

/-- **`a⁻¹ D^φ` is the path metric of the normalized field.** -/
theorem pathMet_nfld {ψ a : ℝ} (hψ : 0 < ψ) (ha : 0 < a) (φ : C(Space d, ℝ)) (p : Space d × Space d) : pathMet ψ (nfld ψ a φ) p = ENNReal.ofReal a⁻¹ * lfppDist ψ φ p := by
  have h := PositiveQMetric.Bridges.weightedDistanceIn_add_const ψ φ.continuous (-(Real.log a / ψ)) univ p.1 p.2
  have h1 : Real.exp (ψ * -(Real.log a / ψ)) = a⁻¹ := by rw [mul_neg, mul_div_cancel₀ _ hψ.ne', Real.exp_neg, Real.exp_log ha]
  rw [h1] at h
  exact (pathMet_apply ψ _ p.1 p.2).trans h

/-! ### Worlds and their cutoffs -/

variable [NeZero d]

/-- What the cutoffs are made from: the pinned field `h` itself, or a white noise with jointly continuous sharp fields (`d ≥ 3`). -/
inductive World {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) : Type
  | field (h : Ω → Distribution d) (hh : IsNormalizedLGF h P) : World P
  | noise (hd : 3 ≤ d) (K : NoiseKernel d) (S : Setup K P) (hS : HasJointSharpField S) : World P

section World
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- the kernel of the noise; `none` for a field world -/
def World.ker : World (d := d) P → Option (NoiseKernel d)
  | .field _ _ => none
  | .noise _ K _ _ => some K

/-- the pinned field of the world -/
def World.h : World (d := d) P → Ω → Distribution d
  | .field h _ => h
  | .noise _ _ S _ => S.hp .sphere

theorem World.isNormalizedLGF (W : World (d := d) P) : IsNormalizedLGF W.h P := by
  cases W with
  | field h hh => exact hh
  | noise hd K S hS => exact S.isNormalizedLGF_h hd

/-- the cutoff field at the cutoff `ε`; the value `0` in the case (field world, no mollifier) is excluded by `World.Adm` -/
def World.cut : World (d := d) P → Option (Mollifier d) → Scale → Ω → C(Space d, ℝ)
  | .field h _, some κ, ε, ω => mollifiedField κ ε (h ω)
  | .field _ _, none, _, _ => 0
  | .noise _ _ S _, none, ε, ω => S.hcut .sphere ε.1 ω
  | .noise _ _ S _, some κ, ε, ω => mollifiedField κ ε (ofCont (S.hcut .sphere ε.1 ω))

/-- the cutoffs of a deterministic function `f`, the change of `W.cut o ε` when `f` is added to `h`: `f ∗ κ_ε`, or `f` for the sharp cutoff ("add `f` directly") -/
def cutF (o : Option (Mollifier d)) (ε : Scale) (f : C(Space d, ℝ)) : C(Space d, ℝ) :=
  match o with
  | none => f
  | some κ => mollifiedField κ ε (ofCont f)

/-- `(W, o)` is an admissible model and the support of the mollifier is in the ball of radius `ρ₀` -/
def World.Adm : World (d := d) P → Option (Mollifier d) → ℝ → Prop
  | .field _ _, none, _ => False
  | .noise _ _ _ _, none, _ => True
  | _, some κ, ρ₀ => tsupport κ.1 ⊆ Metric.closedBall 0 ρ₀

/-- the normalized cutoff field `φ = W.cut - ψ⁻¹ log a_ε`, `ε = 2^{-v}` -/
def World.φ (W : World (d := d) P) (o : Option (Mollifier d)) (ψ : ℝ) (a : Scale → ℝ) (v : ℝ) (ω : Ω) : C(Space d, ℝ) := nfld ψ (a (dep v)) (W.cut o (dep v) ω)

/-- the normalized cutoff metric `T_ε / a_ε`, `ε = 2^{-v}` -/
def World.T (W : World (d := d) P) (o : Option (Mollifier d)) (ψ : ℝ) (a : Scale → ℝ) (v : ℝ) (ω : Ω) : ExtMetric (Space d) := pathMet ψ (W.φ o ψ a v ω)

/-- the limit metric `D_h` -/
def World.M (W : World (d := d) P) (D : Distribution d → LSCMetric (Space d)) (ω : Ω) : ExtMetric (Space d) := (D (W.h ω)).toExtMetric

end World

/-! ### The package -/

omit [NeZero d] in
/-- the centres `w ∈ (1/16)ℤ^d` of the solid cubes `Q_{1/16}(w) ⊆ A°_1(0)`: a finite set, not empty for `d ≥ 1` -/
def solidCtr (d : ℕ) : Set (Space d) := {w | (∃ k : Fin d → ℤ, ∀ i, w i = k i / 16) ∧ cbox w (1 / 16) ⊆ buf 0 1}

omit [NeZero d] in
/-- The part of the package about one metric, on `A_1(0)`: (a) crossing cost in `[1/Λ, Λ]`, distances of solid cubes in the buffer `≤ Λ`; (b) contact with the constant `Λ`. -/
structure Half (F : ExtMetric (Space d)) (Λ : ℝ) : Prop where
  cross_lower : ENNReal.ofReal Λ⁻¹ ≤ intSetDist F (shl 0 1) (lsph 0 1) (lsph 0 2)
  cross_upper : intSetDist F (shl 0 1) (lsph 0 1) (lsph 0 2) ≤ ENNReal.ofReal Λ
  solid : ∀ w ∈ solidCtr d, ∀ w' ∈ solidCtr d, intSetDist F (buf 0 1) (cbox w (1 / 16)) (cbox w' (1 / 16)) ≤ ENNReal.ofReal Λ
  contact : Contact F 0 1 Λ

omit [NeZero d] in
/-- **The package event** for the pair `(D,T)` on `A_1(0)`, constant `Λ`, gap `ρ`: (a), (b) for both metrics and (c) mixed contact in both directions. -/
structure PkgEv (D T : ExtMetric (Space d)) (Λ ρ : ℝ) : Prop where
  half_D : Half D Λ
  half_T : Half T Λ
  toT : MixedContact D T 1 0 1 Λ ρ
  toD : MixedContact T D 1 0 1 Λ ρ

omit [NeZero d] in
theorem Half.mono {F : ExtMetric (Space d)} {Λ Λ' : ℝ} (h : Half F Λ) (h0 : 0 < Λ) (hΛ : Λ ≤ Λ') : Half F Λ' :=
  ⟨(ENNReal.ofReal_le_ofReal (inv_anti₀ h0 hΛ)).trans h.1, h.2.trans (ENNReal.ofReal_le_ofReal hΛ), fun w hw w' hw' => (h.3 w hw w' hw').trans (ENNReal.ofReal_le_ofReal hΛ), h.4.mono hΛ⟩

omit [NeZero d] in
theorem PkgEv.mono {D T : ExtMetric (Space d)} {Λ Λ' ρ ρ' : ℝ} (h : PkgEv D T Λ ρ) (h0 : 0 < Λ) (hΛ : Λ ≤ Λ') (hρ : ρ ≤ ρ') : PkgEv D T Λ' ρ' :=
  ⟨h.half_D.mono h0 hΛ, h.half_T.mono h0 hΛ, h.toT.mono hΛ hρ, h.toD.mono hΛ hρ⟩

/-- the gap `2^{-v/2}` of the mixed contact at depth `v` (`c₀ = 1/2`; every `c₀ ∈ (0,1]` would do) -/
def gap (v : ℝ) : ℝ := (2 : ℝ) ^ (-(v / 2))

theorem gap_pos (v : ℝ) : 0 < gap v := Real.rpow_pos_of_pos two_pos _

/-- `2^{-j} · gap (v-j) ≤ gap v`: the gap at the level `j` is not larger than the gap at the scale one (step (c) of B3). -/
theorem gap_level {v : ℝ} {j : ℕ} : (2 : ℝ) ^ (-(j : ℝ)) * gap (v - j) ≤ gap v := by
  rw [gap, gap, ← Real.rpow_add two_pos]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by have : (0 : ℝ) ≤ j := j.cast_nonneg; linarith)

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- **`Pkg_v(Λ,p)`**: off an event of (outer) probability `≤ p` the package event holds at depth `v`. -/
def World.Pkg (W : World (d := d) P) (o : Option (Mollifier d)) (ψ : ℝ) (a : Scale → ℝ) (D : Distribution d → LSCMetric (Space d)) (Λ p v : ℝ) : Prop :=
  P {ω | ¬ PkgEv (W.M D ω) (W.T o ψ a v ω) Λ (gap v)} ≤ ENNReal.ofReal p

theorem World.Pkg.mono {W : World (d := d) P} {o : Option (Mollifier d)} {ψ : ℝ} {a : Scale → ℝ} {D : Distribution d → LSCMetric (Space d)} {Λ Λ' p p' v : ℝ}
    (h : W.Pkg o ψ a D Λ p v) (h0 : 0 < Λ) (hΛ : Λ ≤ Λ') (hp : p ≤ p') : W.Pkg o ψ a D Λ' p' v :=
  (measure_mono (show {ω | ¬ PkgEv (W.M D ω) (W.T o ψ a v ω) Λ' (gap v)} ⊆ {ω | ¬ PkgEv (W.M D ω) (W.T o ψ a v ω) Λ (gap v)} from fun _ hω (h' : PkgEv _ _ _ _) => hω (h'.mono h0 hΛ le_rfl))).trans (h.trans (ENNReal.ofReal_le_ofReal hp))

end

/-! ### Units and ratios -/

/-- `r = 2^{-j}` -/
def rad (j : ℕ) : PosReal := ⟨(2 : ℝ) ^ (-(j : ℝ)), Real.rpow_pos_of_pos two_pos _⟩

/-- the unit `s_D = r^{ψq} e^{ψc}` of `D` at the level `j`, `r = 2^{-j}` -/
def uD (ψ q : ℝ) (j : ℕ) (c : ℝ) : PosReal := ⟨(rad j : ℝ) ^ (ψ * q) * Real.exp (ψ * c), mul_pos (Real.rpow_pos_of_pos (rad j).2 _) (Real.exp_pos _)⟩

/-- the unit `s_T = (a_{v-j}/a_v) r e^{ψc}` of `T_ε/a_ε` at the level `j`, `ε = 2^{-v}` (`toPos` loses nothing for `a > 0`) -/
def uT (ψ : ℝ) (a : Scale → ℝ) (v : ℝ) (j : ℕ) (c : ℝ) : PosReal := toPos (a (dep (v - j)) / a (dep v) * (rad j * Real.exp (ψ * c)))

/-- **`κ_v(j) = s_T/s_D = r^{1-ψq} a_{v-j}/a_v`**, `r = 2^{-j}`: a deterministic number -/
def kap (ψ q : ℝ) (a : Scale → ℝ) (v : ℝ) (j : ℕ) : ℝ := (rad j : ℝ) ^ (1 - ψ * q) * (a (dep (v - j)) / a (dep v))

theorem uT_div_uD {ψ q v c : ℝ} {a : Scale → ℝ} (ha : ∀ ε, 0 < a ε) (j : ℕ) : (uT ψ a v j c : ℝ) / uD ψ q j c = kap ψ q a v j := by
  have h1 := ha (dep (v - j))
  have h2 := ha (dep v)
  have h3 : (0 : ℝ) < rad j := (rad j).2
  have h4 := Real.exp_pos (ψ * c)
  rw [uT, coe_toPos (by positivity), kap, uD, Real.rpow_sub h3, Real.rpow_one]
  field_simp

theorem kap_pos {ψ q v : ℝ} {a : Scale → ℝ} (ha : ∀ ε, 0 < a ε) (j : ℕ) : 0 < kap ψ q a v j :=
  mul_pos (Real.rpow_pos_of_pos (rad j).2 _) (div_pos (ha _) (ha _))

theorem kap_zero {ψ q v : ℝ} {a : Scale → ℝ} (ha : ∀ ε, 0 < a ε) : kap ψ q a v 0 = 1 := by
  simp [kap, rad, div_self (ha _).ne']

/-- **the ratios at the levels `j ≤ J` are in `[e^{-B}, e^{B}]`**, at depth `v` -/
def RatB (ψ q : ℝ) (a : Scale → ℝ) (B : ℝ) (J : ℕ) (v : ℝ) : Prop := ∀ j : ℕ, j ≤ J → (j : ℝ) ≤ v → |Real.log (kap ψ q a v j)| ≤ B

/-- the level `j` of the pair `(D,T)` at `(z,2^{-j})`, in its units, for the random number `c` -/
def lvl (ψ q : ℝ) (a : Scale → ℝ) (v : ℝ) (D T : ExtMetric (Space d)) (z : Space d) (j : ℕ) (c : ℝ) : ExtMetric (Space d) × ExtMetric (Space d) :=
  (affMet (uD ψ q j c)⁻¹ (rad j) z D, affMet (uT ψ a v j c)⁻¹ (rad j) z T)

/-- the mesh `(2^{-m}/100) ℤ^d` -/
def mesh (d m : ℕ) : Set (Space d) := {z | ∃ k : Fin d → ℤ, ∀ i, z i = k i * ((2 : ℝ) ^ (-(m : ℝ)) / 100)}

end AlmostSureLFPP.Skel
