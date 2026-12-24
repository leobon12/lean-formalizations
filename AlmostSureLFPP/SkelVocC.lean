import AlmostSureLFPP.SkelVocB
import AlmostSureLFPP.SkelD1

/-!
# Tests on a shell, joint limits, geodesics and partners

* `Tst`: the kinds of events which are used at many levels: `pkg Λ` (the package), `tau H τ` (joining at the cost `H + τ·lengths`), `root H τ` (what J3 needs), `junc η C N` (many small shells, for the junctions of J4), `lm cap η ζ` (local match), and conjunctions. `t.On v D T` = the test holds on `A_1(0)` at depth `v`;
  `t.At … z j` = it holds at `(z, 2^{-j})` in the units of that level. `t.Hyp ψ B v D φ` is what has to be known at the scale one: for `lm` it has to hold for all weights `e^{ψg}`, `g` bounded by `B` and `B`-Lipschitz on `Q_80`, because in the noise model the level `j` sees the coarse field. For the other tests the coarse weights only change the constants (`Tst.loose`).
* `IsDir f`: `f_0, f_1, …` is dense in the continuous functions for locally uniform convergence.
* `Near P ψ C f D φ`: with probability `→ 1` the sequence `(e^{ψ f_i} T_n)_i`, `T_n` the path metric of `φ_n`, is close (in the lsc topology) to sequences `E_i` with `C⁻¹ e^{ψ f_i}·D ≤ E_i ≤ C e^{ψ f_i}·D`. This is the hypothesis of B2. It is equivalent to "every joint limit in law satisfies these inequalities" (`LSC d` is compact, `KComp` is closed), but needs no null sets on the space of limits. No Weyl rule and no metric property of `E_i` is asked.
* `NearPkg D T C δ`: the package without scale: contact up to `δ`, with a constant which does not depend on `δ` (conclusion of B2).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open HigherDimLQGMetric (IsNormalizedLGF addFun ofCont)
open scoped ENNReal NNReal BoundedContinuousFunction

namespace AlmostSureLFPP.Skel
variable {d : ℕ}

/-! ### Joining at small multiples of the lengths -/

/-- the shell `{1/4 < |x| < 9/4}`; it contains the solid cube `Q_{1/8}(e_1/2)` -/
def bufS (d : ℕ) : Set (Space d) := obox 0 (9 / 4) \ cbox 0 (1 / 4)

/-- `(1/2, 0, …, 0)` -/
def halfPt (d : ℕ) : Space d := WithLp.toLp 2 fun i => if i.1 = 0 then 1 / 2 else 0

/-- **F2/F3 form of joining**: from every `G`-arm `A` of `A_1(0)` a `G`-curve in the buffer leads to the `ρ`-neighbourhood of every `F`-arm `P`, at cost `≤ H + τ len_G A + σ len_F P`. (`ρ = 0`: to `P` itself.) -/
def Tau (F G : ExtMetric (Space d)) (H τ σ ρ : ℝ) : Prop :=
  ∀ (P : ℝ → Space d) (a b : ℝ) (A : ℝ → Space d) (a' b' : ℝ), IsArm F 0 1 P a b → IsArm G 0 1 A a' b' →
    intSetDist G (buf 0 1) (tr A a' b') (nb ρ (tr P a b)) ≤ ENNReal.ofReal H + ENNReal.ofReal τ * G.len A a' b' + ENNReal.ofReal σ * F.len P a b

/-- **Start**: from the solid cube `Q_{1/8}(e_1/2)` a `G`-curve in `{1/4 < |x| < 9/4}` leads to the `ρ`-neighbourhood of every `F`-arm `P` of `A_1(0)`, at cost `≤ H + H len_F P`. -/
def Start (F G : ExtMetric (Space d)) (H ρ : ℝ) : Prop :=
  ∀ (P : ℝ → Space d) (a b : ℝ), IsArm F 0 1 P a b → intSetDist G (bufS d) (cbox (halfPt d) (1 / 8)) (nb ρ (tr P a b)) ≤ ENNReal.ofReal H + ENNReal.ofReal H * F.len P a b

/-- the conclusion of B4 at `A_1(0)`. For two arms of one metric both coefficients are small. For a mixed pair only the coefficient of the target arm is small: the other one contains the ratio of the units at a smaller level. -/
structure TauEv (D T : ExtMetric (Space d)) (H τ ρ : ℝ) : Prop where
  dd : Tau D D H τ τ 0
  tt : Tau T T H τ τ 0
  dt : Tau D T H τ H ρ
  td : Tau T D H τ H ρ
  sdt : Start D T H ρ
  std : Start T D H ρ

/-! ### The tests -/

/-- roots of J3 for one metric, in one unit for both shells: arms of `A_1(0)` have length `≥ 1/H`, and arms of `A_32(0)` are joined at cost `≤ H + τ·lengths` -/
def RootOK (F : ExtMetric (Space d)) (H τ : ℝ) : Prop :=
  (∀ (P : ℝ → Space d) (a b : ℝ), IsArm F 0 1 P a b → ENNReal.ofReal H⁻¹ ≤ F.len P a b) ∧
  ∀ (P : ℝ → Space d) (a b : ℝ) (A : ℝ → Space d) (a' b' : ℝ), IsArm F 0 32 P a b → IsArm F 0 32 A a' b' →
    intSetDist F (buf 0 32) (tr A a' b') (tr P a b) ≤ ENNReal.ofReal H + ENNReal.ofReal τ * (F.len A a' b' + F.len P a b)

/-- around every point of `A_1(0)` there are `N` shells with disjoint buffers in the `1/40`-ball, inner radii `≥ 3η`, and contact with constant `C`; the centres and radii are rational, so that this is a measurable condition on the metric -/
def JuncOK (F : ExtMetric (Space d)) (η C : ℝ) (N : ℕ) : Prop :=
  ∀ x ∈ shl (0 : Space d) 1, ∃ (w : Fin N → Space d) (ρ : Fin N → ℝ), (∀ i, 3 * η ≤ ρ i ∧ x ∈ cbox (w i) (ρ i / 10) ∧ buf (w i) (ρ i) ⊆ cbox x (1 / 40) ∧ Contact F (w i) (ρ i) C) ∧
    (Pairwise fun i k => Disjoint (buf (w i) (ρ i)) (buf (w k) (ρ k))) ∧ ∀ i, (∀ k, ∃ s : ℚ, w i k = s) ∧ ∃ s : ℚ, ρ i = s

/-- the kinds of events which are used at many levels; `and` is needed because two tests at one level have to hold with the same unit -/
inductive Tst
  | pkg (Λ : ℝ)
  | tau (H τ : ℝ)
  | root (H τ : ℝ)
  | junc (η C : ℝ) (N : ℕ)
  | lm (cap η ζ : ℝ)
  | and (t t' : Tst)

/-- the test holds on `A_1(0)` at depth `v` -/
def Tst.On : Tst → ℝ → ExtMetric (Space d) → ExtMetric (Space d) → Prop
  | .pkg Λ, v, D, T => PkgEv D T Λ (gap v)
  | .tau H τ, v, D, T => TauEv D T H τ (gap (v / 2))
  | .root H τ, _, D, T => RootOK D H τ ∧ RootOK T H τ
  | .junc η C N, _, D, T => JuncOK D η C N ∧ JuncOK T η C N
  | .lm cap η ζ, _, D, T => LocalMatch D T 1 1 0 1 cap η ζ ∧ LocalMatch T D 1 1 0 1 cap η ζ
  | .and t t', v, D, T => t.On v D T ∧ t'.On v D T

/-- the weights of the coarse field: bounded by `B` and `B`-Lipschitz on `Q_80(0)` (Euclidean distance) -/
def Wgt (d : ℕ) (B : ℝ) : Set C(Space d, ℝ) := {g | (∀ x ∈ cbox 0 80, |g x| ≤ B) ∧ ∀ x ∈ cbox 0 80, ∀ y ∈ cbox 0 80, |g x - g y| ≤ B * ‖x - y‖}

/-- what has to be known at the scale one -/
def Tst.Hyp : Tst → ℝ → ℝ → ℝ → ExtMetric (Space d) → C(Space d, ℝ) → Prop
  | .lm cap η ζ, ψ, B, v, D, φ => ∀ g ∈ Wgt d B, (Tst.lm cap η ζ).On v (weylMet D fun x => Real.exp (ψ * g x)) (pathMet ψ (φ + g))
  | .and t t', ψ, B, v, D, φ => t.Hyp ψ B v D φ ∧ t'.Hyp ψ B v D φ
  | t, ψ, _, v, D, φ => t.On v D (pathMet ψ φ)

/-- the weaker test which holds at a level where the coarse field is bounded; `b` is `ψ` times a bound of the coarse field, up to a factor -/
def Tst.loose : Tst → ℝ → Tst
  | .pkg Λ, b => .pkg (Λ * Real.exp b)
  | .tau H τ, b => .tau (H * Real.exp b) (τ * Real.exp b)
  | .root H τ, b => .root (H * Real.exp b) (τ * Real.exp b)
  | .junc η C N, b => .junc η (C * Real.exp b) N
  | .lm cap η ζ, _ => .lm (cap / 2) η (2 * ζ)
  | .and t t', b => .and (t.loose b) (t'.loose b)

/-- admissible constants of a test -/
def Tst.Ok : Tst → Prop
  | .pkg Λ => 1 ≤ Λ
  | .tau H τ => 0 < H ∧ 0 < τ
  | .root H τ => 0 < H ∧ 0 < τ
  | .junc η C _ => 0 < η ∧ 0 < C
  | .lm cap η ζ => 0 < cap ∧ 0 < η ∧ 0 < ζ
  | .and t t' => t.Ok ∧ t'.Ok

/-- **the test at `(z, 2^{-j})`** for a pair at depth `v`, in the units of the level `j`, for some unit factor `c` (the same for `D` and `T`) -/
def Tst.At (t : Tst) (ψ q : ℝ) (a : Scale → ℝ) (v : ℝ) (D T : ExtMetric (Space d)) (z : Space d) (j : ℕ) : Prop :=
  ∃ c : ℝ, t.On (v - j) (lvl ψ q a v D T z j c).1 (lvl ψ q a v D T z j c).2

theorem Tst.At.left {t t' : Tst} {ψ q v : ℝ} {a : Scale → ℝ} {D T : ExtMetric (Space d)} {z : Space d} {j : ℕ} (h : (t.and t').At ψ q a v D T z j) : t.At ψ q a v D T z j :=
  let ⟨c, h⟩ := h; ⟨c, h.1⟩

/-! ### Curves, geodesics and partners of bounded length -/

/-- every curve of finite length is Euclidean continuous -/
def EucCont (F : ExtMetric (Space d)) : Prop := ∀ (P : ℝ → Space d) (a b : ℝ), F.IsCurve P a b → F.len P a b ≠ ∞ → ContinuousOn P (Icc a b)

/-- `P : [0,L] → ℝ^d` is parametrized by `F`-length -/
def LenPar (F : ExtMetric (Space d)) (P : ℝ → Space d) (L : ℝ) : Prop := ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ L → F.len P s t = ENNReal.ofReal (t - s)

/-- `P` on `[a,b]` has diameter `≥ ℓ` (maximum norm) -/
def Wide (P : ℝ → Space d) (a b ℓ : ℝ) : Prop := ∃ s ∈ Icc a b, ∃ t ∈ Icc a b, P t ∉ obox (P s) ℓ

/-- `P` on `[a,b]`, or `P` run backwards, contains an arm of `A_r(z)` -/
def HasArm (F : ExtMetric (Space d)) (z : Space d) (r : ℝ) (P : ℝ → Space d) (a b : ℝ) : Prop :=
  ∃ s t : ℝ, a ≤ s ∧ s ≤ t ∧ t ≤ b ∧ (IsArm F z r P s t ∨ IsArm F z r (fun u => P (s + t - u)) s t)

/-- all `F`-curves in `Q_R` of length `≤ M` have a `G`-partner with factor `C`, errors `δ` -/
def AllPart (F G : ExtMetric (Space d)) (R M C δ : ℝ) : Prop :=
  ∀ (P : ℝ → Space d) (a b : ℝ), FinCurve F (cbox 0 R) P a b → F.len P a b ≤ ENNReal.ofReal M → Partner G P a b δ (ENNReal.ofReal C * F.len P a b)

/-- the same for the `F`-geodesics among the curves in `Q_{R+1}` which lie in `Q_R` -/
def GeoPart (F G : ExtMetric (Space d)) (R M C δ : ℝ) : Prop :=
  ∀ (P : ℝ → Space d) (a b : ℝ), IsGeod F (cbox 0 (R + 1)) P a b → MapsTo P (Icc a b) (cbox 0 R) → F.len P a b ≤ ENNReal.ofReal M → Partner G P a b δ (ENNReal.ofReal C * F.len P a b)

theorem AllPart.geo {F G : ExtMetric (Space d)} {R M C δ : ℝ} (h : AllPart F G R M C δ) : GeoPart F G R M C δ :=
  fun P a b hP hR hM => h P a b ⟨hP.curve, hP.finite, hR⟩ hM

/-- **local comparison of all curves** (B10): for every `F`-curve in `Q_R` of length `≤ M` there is a `G`-curve in `Q_{R+4}` with ends within `ρ` and length `≤ (1+ρ) len_F P + ρ` (nothing is said about its trace) -/
def LCon (F G : ExtMetric (Space d)) (R M ρ : ℝ) : Prop :=
  ∀ (P : ℝ → Space d) (a b : ℝ), FinCurve F (cbox 0 R) P a b → F.len P a b ≤ ENNReal.ofReal M → ∃ (Q : ℝ → Space d) (a' b' : ℝ), FinCurve G (cbox 0 (R + 4)) Q a' b' ∧ Q a' ∈ cbox (P a) ρ ∧ Q b' ∈ cbox (P b) ρ ∧
    G.len Q a' b' ≤ ENNReal.ofReal (1 + ρ) * F.len P a b + ENNReal.ofReal ρ

/-! ### Joint limits -/

/-- `f_0, f_1, …` is dense in `C(ℝ^d)` for locally uniform convergence -/
def IsDir (f : ℕ → C(Space d, ℝ)) : Prop := ∀ (g : C(Space d, ℝ)) (R η : ℝ), 0 < η → ∃ i, ∀ x ∈ cbox 0 R, |f i x - g x| ≤ η

/-- `C⁻¹ e^{ψ f_i}·M ≤ E_i ≤ C e^{ψ f_i}·M` for all `i` and all pairs of points -/
def CompAll (ψ C : ℝ) (f : ℕ → C(Space d, ℝ)) (M : LSCMetric (Space d)) (E : ℕ → LSC d) : Prop :=
  ∀ i p, ENNReal.ofReal C⁻¹ * expWeight ψ (f i) M p ≤ E i p ∧ E i p ≤ ENNReal.ofReal C * expWeight ψ (f i) M p

open Classical in
/-- `e^{ψf}·M` as an element of the space of lsc functions (if it is lsc; for `M = D_h` it is, almost surely) -/
def ewLSC (ψ : ℝ) (f : C(Space d, ℝ)) (M : LSCMetric (Space d)) : LSC d := if h : LowerSemicontinuous (expWeight ψ f M) then ⟨_, h⟩ else M.toEpigraph

/-- the topology of the library on `LSC d`, named to keep the instance search short -/
instance instTopLSC : TopologicalSpace (LSC d) := Appendix.EpigraphFun.instTopologicalSpace

/-- the closed set of sequences of pairs `(A_i, E_i)` with `C⁻¹ A_i ≤ E_i ≤ C A_i` -/
def KComp (d : ℕ) (C : ℝ) : Set (ℕ → LSC d × LSC d) := {p | ∀ i x, ENNReal.ofReal C⁻¹ * (p i).1 x ≤ (p i).2 x ∧ (p i).2 x ≤ ENNReal.ofReal C * (p i).1 x}

section
variable {Ω : Type} [MeasurableSpace Ω]

/-- **NEAR**: with probability `→ 1` the sequence of pairs `(e^{ψ f_i}·D, e^{ψ f_i} T_n)`, `T_n` the path metric of `φ_n`, is in any given neighbourhood of `KComp d C`. -/
structure Near (P : Measure Ω) (ψ C : ℝ) (f : ℕ → C(Space d, ℝ)) (D : Ω → LSCMetric (Space d)) (φ : ℕ → Ω → C(Space d, ℝ)) : Prop where
  meas : ∀ᶠ n in atTop, AEMeasurable (φ n) P
  near : ∀ U : Set (ℕ → LSC d × LSC d), IsOpen U → KComp d C ⊆ U → Tendsto (fun n => P {ω | (fun i => (ewLSC ψ (f i) (D ω), pLSC ψ (φ n ω + f i))) ∉ U}) atTop (𝓝 0)

theorem Near.comp {P : Measure Ω} {ψ C : ℝ} {f : ℕ → C(Space d, ℝ)} {D : Ω → LSCMetric (Space d)} {φ : ℕ → Ω → C(Space d, ℝ)} (h : Near P ψ C f D φ) {t : ℕ → ℕ} (ht : Tendsto t atTop atTop) :
    Near P ψ C f D fun n => φ (t n) := ⟨ht.eventually h.meas, fun U hU hK => (h.near U hU hK).comp ht⟩

theorem Near.mono {P : Measure Ω} {ψ C C' : ℝ} {f : ℕ → C(Space d, ℝ)} {D : Ω → LSCMetric (Space d)} {φ : ℕ → Ω → C(Space d, ℝ)} (h : Near P ψ C f D φ) (h0 : 0 < C) (hC : C ≤ C') : Near P ψ C' f D φ :=
  have hs : KComp d C ⊆ KComp d C' := fun _ hp i x => ⟨(mul_le_mul_left (ENNReal.ofReal_le_ofReal (inv_anti₀ h0 hC)) _).trans (hp i x).1, (hp i x).2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC) _)⟩
  ⟨h.meas, fun U hU hK => h.near U hU (hs.trans hK)⟩

end

/-! ### The package without scale -/

/-- Contact up to `δ`: from the `δ`-neighbourhood of any `G`-arm `A` of `A_1(0)` a `G`-curve in the buffer leads to the `δ`-neighbourhood of any `F`-arm `P`, at cost `≤ C(len_G A + len_F P)`. -/
def NearContact (F G : ExtMetric (Space d)) (C δ : ℝ) : Prop :=
  ∀ (P : ℝ → Space d) (a b : ℝ) (A : ℝ → Space d) (a' b' : ℝ), IsArm F 0 1 P a b → IsArm G 0 1 A a' b' →
    intSetDist G (buf 0 1) (nb δ (tr A a' b')) (nb δ (tr P a b)) ≤ ENNReal.ofReal C * (G.len A a' b' + F.len P a b)

/-- the conclusion of B2: part (a) of the package for both metrics, true contact for `D`, contact up to `δ` for `T` and for mixed pairs -/
structure NearPkg (D T : ExtMetric (Space d)) (C δ : ℝ) : Prop where
  half_D : Half D C
  cross_lower : ENNReal.ofReal C⁻¹ ≤ intSetDist T (shl 0 1) (lsph 0 1) (lsph 0 2)
  cross_upper : intSetDist T (shl 0 1) (lsph 0 1) (lsph 0 2) ≤ ENNReal.ofReal C
  solid : ∀ w ∈ solidCtr d, ∀ w' ∈ solidCtr d, intSetDist T (buf 0 1) (cbox w (1 / 16)) (cbox w' (1 / 16)) ≤ ENNReal.ofReal C
  tt : NearContact T T C δ
  dt : NearContact D T C δ
  td : NearContact T D C δ

/-! ### Hypotheses on a family of cutoffs at one depth -/

/-- **The first depth at which the events are local**: `vk ρ₀ = log₂(16ρ₀ + 16) ≥ 4`; for `v ≥ vk ρ₀` the mollifier of radius `ρ₀` has radius `≤ 1/16` at the cutoff `2^{-v}`. "`v` large" always means `v ≥ v₀ · vk ρ₀` with `v₀` independent of `ρ₀`; so the radius may grow with the depth like a power of `v` (Part C, `d = 2`). -/
def vk (ρ₀ : ℝ) : ℝ := Real.logb 2 (16 * max ρ₀ 0 + 16)

theorem four_le_vk (ρ₀ : ℝ) : 4 ≤ vk ρ₀ := by
  rw [vk, Real.le_logb_iff_rpow_le one_lt_two (by positivity)]
  have : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
  linarith [le_max_right ρ₀ 0]

section
variable [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- **What the comparison theorems need of a cutoff at depth `v`**: an admissible model with radius `ρ₀`, a normalizer, and the package at all depths in `[vk ρ₀, v]`. -/
structure World.Fam (W : World (d := d) P) (o : Option (Mollifier d)) (ψ : ℝ) (a : Scale → ℝ) (D : Distribution d → LSCMetric (Space d)) (ρ₀ Λ p v : ℝ) : Prop where
  adm : W.Adm o ρ₀
  nrm : ∀ ε, 0 < a ε
  pkg : ∀ w ∈ Icc (vk ρ₀) v, W.Pkg o ψ a D Λ p w

theorem World.Fam.mono {W : World (d := d) P} {o : Option (Mollifier d)} {ψ : ℝ} {a : Scale → ℝ} {D : Distribution d → LSCMetric (Space d)} {ρ₀ Λ p Λ' p' v v' : ℝ} (h : W.Fam o ψ a D ρ₀ Λ p v) (h0 : 0 < Λ) (hΛ : Λ ≤ Λ') (hp : p ≤ p') (hv : v' ≤ v) :
    W.Fam o ψ a D ρ₀ Λ' p' v' := ⟨h.adm, h.nrm, fun w hw => (h.pkg w ⟨hw.1, hw.2.trans hv⟩).mono h0 hΛ hp⟩

/-- **No gain** along `v_n → ∞`: with a factor `k < 1` it is impossible that for all `R, M` the geodesics have partners with errors `→ 0` and probability `→ 1`, in either direction. -/
def NoGain (P : Measure Ω) (D : Ω → LSCMetric (Space d)) (T : ℕ → Ω → ExtMetric (Space d)) : Prop :=
  ∀ k < 1, ∀ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) → ∀ s : ℕ → ℕ, StrictMono s →
    (¬ ∀ R M : ℝ, Tendsto (fun n => P {ω | ¬ GeoPart (D ω).toExtMetric (T (s n) ω) R M k (δ n)}) atTop (𝓝 0)) ∧
    ¬ ∀ R M : ℝ, Tendsto (fun n => P {ω | ¬ GeoPart (T (s n) ω) (D ω).toExtMetric R M k (δ n)}) atTop (𝓝 0)

end

end AlmostSureLFPP.Skel
