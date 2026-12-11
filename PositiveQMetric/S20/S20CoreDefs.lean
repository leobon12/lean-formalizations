import PositiveQMetric.S20.CertifiedCost
import PositiveQMetric.S20.S20L1339A
import PositiveQMetric.S20.S20L1339B

/-!
# S20-CoreSplit: the vocabulary of Lemma 13.39's construction core

Paper: Lemma 13.39's proof, p. 89–90, text 4718–4777. The core `S20L1339ACore`
(`S20/S20L1339A.lean`) is split into five pieces (`S20Core{Compact,Catalog,Connect,USC,Meas}.lean`),
assembled in `S20CoreAssembly.lean`. This file fixes the shared objects.

* `S20cCL p a b Ev`: a **completed-local event** (null measurable, and on an a.s. set a function of
  the field modulo constants on an open `V ⊆ ann 0 a b`), the output form of `S20L1339ACore`.
* `S20cRelevant`, `S20cRep`: the hypothesis and the conclusion of `S20LocalDetours … 1 0 1` for one
  geodesic piece (`s20c_localDetours_iff`).
* `S20cFrame p Ecan`: the **obstacle frame** of one choice of span cap, moduli and windows: a
  routing region `Ω` (the paper's trial region `O`), a space `Ob` of obstacle codes with a
  deterministic geometric class `Env` (the class (13.34) with its closed window conditions), the
  code's trace, windows and anchors (deterministic functions of the code, as `s20CodeTrace`,
  `s20CodeWindow`, `s20CodeAnchor` of PR-SV-20), and for every sample its window fibre `Fib g ⊆ Env`
  (the subfamily cut out by the Lipschitz tests of the actual internal metric on the windows) with
  the sample-dependent axioms of `S20ObstacleFamily` (nonsingular anchors, Lemma 13.38 at the
  anchors). `S20cFrame.family` turns it into PR-SV-20's `S20ObstacleFamily` over any subset of the
  fibre.
* `S20cMarkSys`: a finite deterministic catalog of mark slots (box × trial), each filled on some
  samples by a protected mark of ratio `c₀` (`S20cIsMark`); `S20cMarkSys.cat` is PR-SV-20's
  `S20MarkCatalog` over the obstacles that miss a filled mark (`S20cFibM`).
* `S20cCertCost`: PR-SV-20's certified cost (`S20ObstacleFamily.certifiedCost`) of the sample;
  `S20cCostLE Fr Mk g K`: every obstacle of the fibre misses a filled mark, has an admissible
  certificate, and has certified cost `≤ K` (the event "the cost supremum is `≤ K`").
* `S20cCovers`: an obstacle covers a relevant geodesic piece (the old trace in `Ω` lies in the
  obstacle's trace; the windows lie on the incoming and outgoing sides of the inner visit).
* `S20cFrameLocal`, `S20cMarksLocal`: locality and Borel structure of the frame's fibre and of the
  mark slots ("All tests defining this subfamily are therefore measurable from the fixed local
  annular field", text 4745; "Mark curves can be retained by a universally measurable selector …
  take a Borel version", 4770–4772).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (obox)

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ### Completed-local events -/

/-- **Completed-local event** at the annulus `ann 0 a b`: null measurable for the pinned law, and
outside a null set a function of the field modulo additive constants on an open `V ⊆ ann 0 a b`
(recentred on the unit sphere). This is the output form of `S20L1339ACore`. -/
def S20cCL (p : Parameters) (a b : ℝ) (Ev : Set (Distribution p.d)) : Prop :=
  ∃ (V : TopologicalSpace.Opens (Space p.d)) (Good : Distribution p.d → Prop),
    (V : Set (Space p.d)) ⊆ ann 0 a b ∧ NullMeasurableSet Ev (normLGFLaw p.d) ∧
    (∀ᵐ h ∂normLGFLaw p.d, Good h) ∧
    ∀ h h', Good h → Good h' → e24Recentered V 0 1 h = e24Recentered V 0 1 h' →
      (h ∈ Ev ↔ h' ∈ Ev)

/-! ### Relevant geodesic pieces and their replacements at `(0, 1)` -/

/-- A relevant geodesic piece at centre `0`, scale `1`: a finite canonical geodesic `J` on
`[c, e]` visiting `obox 0 1` at time `t`, with endpoints outside `obox 0 4`. -/
def S20cRelevant {d : ℕ} (E : ExtMetric (Space d)) (J : ℝ → Space d) (c e t : ℝ) : Prop :=
  S20GeodesicPiece E J c e ∧ t ∈ Ioo c e ∧ J t ∈ obox (0 : Space d) 1 ∧
    J c ∉ obox (0 : Space d) (4 * 1) ∧ J e ∉ obox (0 : Space d) (4 * 1)

/-- The conclusion of `S20LocalDetours E D c₀ K 1 0 1` for one relevant piece: a simple
replacement arc in `obox 0 4` between ordered contacts straddling `t`, whose interior misses the
whole old trace, of cost `≤ K`, through a protected mark of ratio `c₀`. -/
def S20cRep {d : ℕ} (E D : ExtMetric (Space d)) (c₀ K : ℝ) (J : ℝ → Space d) (c e t : ℝ) :
    Prop :=
  ∃ (R : ℝ → Space d) (sm sp u v a : ℝ), c ≤ sm ∧ sm < t ∧ t < sp ∧ sp ≤ e ∧
    E.IsCurve R 0 1 ∧ ContinuousOn R (Icc 0 1) ∧ InjOn R (Icc 0 1) ∧
    R 0 = J sm ∧ R 1 = J sp ∧ (∀ σ ∈ Ioo (0 : ℝ) 1, R σ ∉ J '' Icc c e) ∧
    MapsTo R (Icc 0 1) (obox (0 : Space d) (4 * 1)) ∧ E.len R 0 1 ≤ ENNReal.ofReal (K * 1) ∧
    0 < u ∧ u < v ∧ v < 1 ∧ 0 < a ∧
    E.len R u v < ENNReal.ofReal (c₀ * a) ∧ ENNReal.ofReal a < D (R u, R v)

/-- `S20LocalDetours … 1 0 1` is exactly "every relevant piece has a replacement". -/
theorem s20c_localDetours_iff {d : ℕ} (E D : ExtMetric (Space d)) (c₀ K : ℝ) :
    S20LocalDetours E D c₀ K 1 0 1 ↔
      ∀ J c e t, S20cRelevant E J c e t → S20cRep E D c₀ K J c e t := by
  constructor
  · rintro h J c e t ⟨hJ, ht, hin, hc, he⟩
    exact h J c e hJ t ht hin hc he
  · intro h J c e hJ t ht hin hc he
    exact h J c e t ⟨hJ, ht, hin, hc, he⟩

/-- Covering of a relevant piece by an obstacle: the old trace in the routing region lies in the
obstacle's trace, and the two windows lie on the incoming side `J[c, t)` and the outgoing side
`J(t, e]` of the inner visit. -/
def S20cCovers {d : ℕ} (Ω Tr Wm Wp : Set (Space d)) (J : ℝ → Space d) (c e t : ℝ) : Prop :=
  J '' Icc c e ∩ Ω ⊆ Tr ∧ Wm ⊆ J '' Ico c t ∧ Wp ⊆ J '' Ioc t e

/-! ### The obstacle frame -/

/-- **The obstacle frame** of Lemma 13.39's proof for one choice of span cap, moduli, window size
and routing region (text 4724–4746). The geometric data (`Env`, traces, windows, anchors, the
embedded-interval sets `Z`) are deterministic functions of the obstacle code; only the window
fibre `Fib g ⊆ Env` depends on the sample, through the Lipschitz tests of the actual internal
metric on the windows. The axioms are those of `S20ObstacleFamily`, split into the deterministic
ones (on `Env`) and the sample-dependent ones (on `Fib g`). -/
structure S20cFrame (p : Parameters) (Ecan : Rule p) where
  /-- The routing (trial) region `O`. -/
  Ω : Set (Space p.d)
  /-- The obstacle codes. -/
  Ob : Type
  [top : TopologicalSpace Ob]
  [ms : MeasurableSpace Ob]
  /-- The deterministic geometric class (13.34) with its closed window conditions. -/
  Env : Set Ob
  Tr : Ob → Set (Space p.d)
  Wm : Ob → Set (Space p.d)
  Wp : Ob → Set (Space p.d)
  am : Ob → Space p.d
  ap : Ob → Space p.d
  Z : Ob → Set (Space p.d)
  margin : ℝ
  margin_pos : 0 < margin
  hTr : ∀ o ∈ Env, IsClosed (Tr o)
  hZ : ∀ o ∈ Env, Appendix.IsEmbeddedIntervalSubset (Z o)
  hTrZ : ∀ o ∈ Env, Tr o ∩ Ω ⊆ Z o
  hWm : ∀ o ∈ Env, Wm o ⊆ Tr o
  hWp : ∀ o ∈ Env, Wp o ⊆ Tr o
  hFm : ∀ o ∈ Env, IsClosed (Tr o \ Wm o)
  hFp : ∀ o ∈ Env, IsClosed (Tr o \ Wp o)
  hWmWp : ∀ o ∈ Env, Disjoint (Wm o) (Wp o)
  ham : ∀ o ∈ Env, am o ∈ Wm o
  hap : ∀ o ∈ Env, ap o ∈ Wp o
  hamΩ : ∀ o ∈ Env, am o ∈ Ω
  hapΩ : ∀ o ∈ Env, ap o ∈ Ω
  trace_usc : ∀ o ∈ Env, ∀ δ > 0, ∀ᶠ o' in 𝓝[Env] o, ∀ x ∈ Tr o',
    (∃ y ∈ Tr o, dist x y < δ) ∨ ∀ z ∈ Ω, margin ≤ dist x z
  forbm_usc : ∀ o ∈ Env, ∀ δ > 0, ∀ᶠ o' in 𝓝[Env] o,
    ∀ x ∈ Tr o' \ Wm o', (∃ y ∈ Tr o \ Wm o, dist x y < δ) ∨ ∀ z ∈ Ω, margin ≤ dist x z
  forbp_usc : ∀ o ∈ Env, ∀ δ > 0, ∀ᶠ o' in 𝓝[Env] o,
    ∀ x ∈ Tr o' \ Wp o', (∃ y ∈ Tr o \ Wp o, dist x y < δ) ∨ ∀ z ∈ Ω, margin ≤ dist x z
  /-- The sample's window fibre. -/
  Fib : Distribution p.d → Set Ob
  Fib_sub : ∀ g, Fib g ⊆ Env
  hnsm : ∀ g, ∀ o ∈ Fib g, (Ecan g).toExtMetric.Nonsingular (am o)
  hnsp : ∀ g, ∀ o ∈ Fib g, (Ecan g).toExtMetric.Nonsingular (ap o)
  anchor_m : ∀ g, ∀ o ∈ Fib g, ∀ T : Set (Space p.d), IsOpen T → ∀ h : am o ∈ T, ∀ ε > 0,
    ∀ᶠ o' in 𝓝[Fib g] o, ∃ h' : am o' ∈ T,
      (Ecan g).toExtMetric.internal T (⟨am o', h'⟩, ⟨am o, h⟩) < ENNReal.ofReal ε
  anchor_p : ∀ g, ∀ o ∈ Fib g, ∀ T : Set (Space p.d), IsOpen T → ∀ h : ap o ∈ T, ∀ ε > 0,
    ∀ᶠ o' in 𝓝[Fib g] o, ∃ h' : ap o' ∈ T,
      (Ecan g).toExtMetric.internal T (⟨ap o, h⟩, ⟨ap o', h'⟩) < ENNReal.ofReal ε

attribute [instance] S20cFrame.top S20cFrame.ms

variable {p : Parameters}

/-- PR-SV-20's obstacle family of the sample `g` over a subset `S` of its window fibre. -/
def S20cFrame.family {Ecan : Rule p} (Fr : S20cFrame p Ecan) (g : Distribution p.d)
    (S : Set Fr.Ob) (hS : S ⊆ Fr.Fib g) :
    S20ObstacleFamily (Ecan g).toExtMetric Fr.Ω Fr.Ob S where
  Tr := Fr.Tr
  Wm := Fr.Wm
  Wp := Fr.Wp
  am := Fr.am
  ap := Fr.ap
  Z := Fr.Z
  hTr := fun o ho => Fr.hTr o (Fr.Fib_sub g (hS ho))
  hZ := fun o ho => Fr.hZ o (Fr.Fib_sub g (hS ho))
  hTrZ := fun o ho => Fr.hTrZ o (Fr.Fib_sub g (hS ho))
  hWm := fun o ho => Fr.hWm o (Fr.Fib_sub g (hS ho))
  hWp := fun o ho => Fr.hWp o (Fr.Fib_sub g (hS ho))
  hFm := fun o ho => Fr.hFm o (Fr.Fib_sub g (hS ho))
  hFp := fun o ho => Fr.hFp o (Fr.Fib_sub g (hS ho))
  hWmWp := fun o ho => Fr.hWmWp o (Fr.Fib_sub g (hS ho))
  ham := fun o ho => Fr.ham o (Fr.Fib_sub g (hS ho))
  hap := fun o ho => Fr.hap o (Fr.Fib_sub g (hS ho))
  hamΩ := fun o ho => Fr.hamΩ o (Fr.Fib_sub g (hS ho))
  hapΩ := fun o ho => Fr.hapΩ o (Fr.Fib_sub g (hS ho))
  hnsm := fun o ho => Fr.hnsm g o (hS ho)
  hnsp := fun o ho => Fr.hnsp g o (hS ho)
  margin := Fr.margin
  margin_pos := Fr.margin_pos
  trace_usc := fun o ho δ hδ => (Fr.trace_usc o (Fr.Fib_sub g (hS ho)) δ hδ).filter_mono
    (nhdsWithin_mono o (hS.trans (Fr.Fib_sub g)))
  forbm_usc := fun o ho δ hδ => (Fr.forbm_usc o (Fr.Fib_sub g (hS ho)) δ hδ).filter_mono
    (nhdsWithin_mono o (hS.trans (Fr.Fib_sub g)))
  forbp_usc := fun o ho δ hδ => (Fr.forbp_usc o (Fr.Fib_sub g (hS ho)) δ hδ).filter_mono
    (nhdsWithin_mono o (hS.trans (Fr.Fib_sub g)))
  anchor_m := fun o ho T hT h ε hε => (Fr.anchor_m g o (hS ho) T hT h ε hε).filter_mono
    (nhdsWithin_mono o hS)
  anchor_p := fun o ho T hT h ε hε => (Fr.anchor_p g o (hS ho) T hT h ε hε).filter_mono
    (nhdsWithin_mono o hS)

/-! ### Marks -/

/-- A protected mark of ratio `c₀` in the routing region: a simple finite `E` arc on `[0, 1]` in
`Ω` whose middle `[u, v]` satisfies the strict test `len_E < c₀ a < c₀ D(·,·)` ((13.13)). -/
def S20cIsMark {d : ℕ} (E D : ExtMetric (Space d)) (c₀ : ℝ) (Ω : Set (Space d))
    (m : ℝ → Space d) (u v a : ℝ) : Prop :=
  E.IsCurve m 0 1 ∧ InjOn m (Icc 0 1) ∧ E.len m 0 1 ≠ ∞ ∧ 0 < u ∧ u < v ∧ v < 1 ∧
    m '' Icc 0 1 ⊆ Ω ∧ 0 < a ∧ E.len m u v < ENNReal.ofReal (c₀ * a) ∧
    ENNReal.ofReal a < D (m u, m v)

/-- **Mark slots** (SV-20.4/.5): a finite deterministic index set (catalog box × amplification
trial); on the samples where slot `j` is filled (`ok g j`) it carries a protected mark of ratio
`c₀` in `Ω`. -/
structure S20cMarkSys (p : Parameters) (Ecan Dcomp : Rule p) (c₀ : ℝ) (Ω : Set (Space p.d)) where
  ι : Type
  [fin : Fintype ι]
  ok : Distribution p.d → ι → Prop
  m : Distribution p.d → ι → ℝ → Space p.d
  u : Distribution p.d → ι → ℝ
  v : Distribution p.d → ι → ℝ
  a : Distribution p.d → ι → ℝ
  valid : ∀ g j, ok g j →
    S20cIsMark (Ecan g).toExtMetric (Dcomp g).toExtMetric c₀ Ω (m g j) (u g j) (v g j) (a g j)

attribute [instance] S20cMarkSys.fin

/-- The obstacle `o` misses a filled mark slot of the sample with positive clearance. -/
def S20cMissed {Ecan Dcomp : Rule p} {c₀ : ℝ} {Ω : Set (Space p.d)} {Ob : Type}
    (Tr : Ob → Set (Space p.d)) (Mk : S20cMarkSys p Ecan Dcomp c₀ Ω) (g : Distribution p.d)
    (o : Ob) : Prop :=
  ∃ j, Mk.ok g j ∧ ∃ δ > 0, ∀ x ∈ Mk.m g j '' Icc 0 1, ∀ y ∈ Tr o, δ ≤ dist x y

/-- The obstacles of the sample's window fibre that miss a filled mark. -/
def S20cFibM {Ecan Dcomp : Rule p} {c₀ : ℝ} (Fr : S20cFrame p Ecan)
    (Mk : S20cMarkSys p Ecan Dcomp c₀ Fr.Ω) (g : Distribution p.d) : Set Fr.Ob :=
  {o | o ∈ Fr.Fib g ∧ S20cMissed Fr.Tr Mk g o}

theorem s20cFibM_sub {Ecan Dcomp : Rule p} {c₀ : ℝ} (Fr : S20cFrame p Ecan)
    (Mk : S20cMarkSys p Ecan Dcomp c₀ Fr.Ω) (g : Distribution p.d) :
    S20cFibM Fr Mk g ⊆ Fr.Fib g := fun _ ho => ho.1

/-- The filled slot `j` as a joining arc of the sample. -/
def S20cMarkSys.arc {Ecan Dcomp : Rule p} {c₀ : ℝ} {Ω : Set (Space p.d)}
    (Mk : S20cMarkSys p Ecan Dcomp c₀ Ω) (g : Distribution p.d) (j : Mk.ι) (hj : Mk.ok g j) :
    S16JoiningArc (Ecan g).toExtMetric :=
  ⟨Mk.m g j, (Mk.valid g j hj).1, (Mk.valid g j hj).2.1, (Mk.valid g j hj).2.2.1⟩

/-- PR-SV-20's mark catalog of the sample: the filled slots, over the obstacles that miss one. -/
def S20cMarkSys.cat {Ecan Dcomp : Rule p} {c₀ : ℝ} (Fr : S20cFrame p Ecan)
    (Mk : S20cMarkSys p Ecan Dcomp c₀ Fr.Ω) (g : Distribution p.d) :
    S20MarkCatalog (Ecan g).toExtMetric Fr.Ω Fr.Ob (S20cFibM Fr Mk g) Fr.Tr where
  ι := {j // Mk.ok g j}
  fin := Fintype.ofFinite _
  m := fun j => Mk.arc g j.1 j.2
  u := fun j => Mk.u g j.1
  v := fun j => Mk.v g j.1
  hu := fun j => (Mk.valid g j.1 j.2).2.2.2.1
  huv := fun j => (Mk.valid g j.1 j.2).2.2.2.2.1
  hv := fun j => (Mk.valid g j.1 j.2).2.2.2.2.2.1
  hmΩ := fun j => (Mk.valid g j.1 j.2).2.2.2.2.2.2.1
  missed := fun o ho => by
    obtain ⟨-, j, hj, δ, hδ, h⟩ := ho
    exact ⟨⟨j, hj⟩, δ, hδ, h⟩

/-! ### The certified cost and its sublevel events -/

/-- The sample's obstacle family over the obstacles that miss a filled mark. -/
abbrev S20cFam {Ecan Dcomp : Rule p} {c₀ : ℝ} (Fr : S20cFrame p Ecan)
    (Mk : S20cMarkSys p Ecan Dcomp c₀ Fr.Ω) (g : Distribution p.d) :
    S20ObstacleFamily (Ecan g).toExtMetric Fr.Ω Fr.Ob (S20cFibM Fr Mk g) :=
  Fr.family g (S20cFibM Fr Mk g) (s20cFibM_sub Fr Mk g)

/-- **The certified cost** of the sample at an obstacle (SV-20.7): the infimum over admissible
certificates (filled mark, two disjoint open tubes with positive clearances) of the two actual
internal endpoint distances plus the mark length (`S20ObstacleFamily.certifiedCost`). -/
def S20cCertCost {Ecan Dcomp : Rule p} {c₀ : ℝ} (Fr : S20cFrame p Ecan)
    (Mk : S20cMarkSys p Ecan Dcomp c₀ Fr.Ω) (g : Distribution p.d) (o : Fr.Ob) : ℝ :=
  (S20cFam Fr Mk g).certifiedCost (Mk.cat Fr g) o

/-- Some admissible certificate exists at the obstacle. -/
def S20cAdmExists {Ecan Dcomp : Rule p} {c₀ : ℝ} (Fr : S20cFrame p Ecan)
    (Mk : S20cMarkSys p Ecan Dcomp c₀ Fr.Ω) (g : Distribution p.d) (o : Fr.Ob) : Prop :=
  ∃ c, (S20cFam Fr Mk g).Adm (Mk.cat Fr g) c o

/-- **"The cost supremum is at most `K`"**: every obstacle of the sample's window fibre misses a
filled mark, has an admissible certificate, and has certified cost `≤ K`. -/
def S20cCostLE {Ecan Dcomp : Rule p} {c₀ : ℝ} (Fr : S20cFrame p Ecan)
    (Mk : S20cMarkSys p Ecan Dcomp c₀ Fr.Ω) (g : Distribution p.d) (K : ℝ) : Prop :=
  ∀ o ∈ Fr.Fib g, o ∈ S20cFibM Fr Mk g ∧ S20cAdmExists Fr Mk g o ∧ S20cCertCost Fr Mk g o ≤ K

theorem s20cCostLE_mono {Ecan Dcomp : Rule p} {c₀ : ℝ} {Fr : S20cFrame p Ecan}
    {Mk : S20cMarkSys p Ecan Dcomp c₀ Fr.Ω} {g : Distribution p.d} {K K' : ℝ} (hK : K ≤ K')
    (h : S20cCostLE Fr Mk g K) : S20cCostLE Fr Mk g K' :=
  fun o ho => ⟨(h o ho).1, (h o ho).2.1, (h o ho).2.2.trans hK⟩

/-! ### Validity, locality and Borel structure -/

/-- The routing region is open, connected and inside the outer buffer `obox 0 4`, and the
geometric class is compact (SV-20.3, `isCompact_obstacleClass`). -/
def S20cFrameValid {Ecan : Rule p} (Fr : S20cFrame p Ecan) : Prop :=
  IsOpen Fr.Ω ∧ IsConnected Fr.Ω ∧ Fr.Ω ⊆ obox (0 : Space p.d) 4 ∧ IsCompact Fr.Env

/-- **Locality and Borel structure of the frame** at the annulus `ann 0 a b`.
(1) The routing region lies in an open `V ⊆ ann 0 a b`, and outside a null set the window fibre is
a function of the field modulo constants on `V`. (2) The codes form a Polish Borel space; the
fibre has a Borel version of its graph; the deterministic traces and windows have Borel graphs and
the anchors are Borel. -/
def S20cFrameLocal {Ecan : Rule p} (Fr : S20cFrame p Ecan) (a b : ℝ) : Prop :=
  (∃ (V : TopologicalSpace.Opens (Space p.d)) (Good : Distribution p.d → Prop),
    (V : Set (Space p.d)) ⊆ ann 0 a b ∧ Fr.Ω ⊆ V ∧ (∀ᵐ h ∂normLGFLaw p.d, Good h) ∧
    ∀ h h', Good h → Good h' → e24Recentered V 0 1 h = e24Recentered V 0 1 h' →
      Fr.Fib h = Fr.Fib h') ∧
  BorelSpace Fr.Ob ∧ PolishSpace Fr.Ob ∧
  (∃ S : Set (Distribution p.d × Fr.Ob), MeasurableSet S ∧
    ∀ᵐ h ∂normLGFLaw p.d, ∀ o, o ∈ Fr.Fib h ↔ (h, o) ∈ S) ∧
  MeasurableSet {q : Fr.Ob × Space p.d | q.2 ∈ Fr.Tr q.1} ∧
  MeasurableSet {q : Fr.Ob × Space p.d | q.2 ∈ Fr.Wm q.1} ∧
  MeasurableSet {q : Fr.Ob × Space p.d | q.2 ∈ Fr.Wp q.1} ∧
  Measurable Fr.am ∧ Measurable Fr.ap

/-- **Locality and Borel structure of the mark slots** at the annulus `ann 0 a b`: outside a null
set the filled slots and their marks are functions of the field modulo constants on an open
`V ⊆ ann 0 a b`, and they agree almost surely with Borel versions. -/
def S20cMarksLocal {Ecan Dcomp : Rule p} {c₀ : ℝ} {Ω : Set (Space p.d)}
    (Mk : S20cMarkSys p Ecan Dcomp c₀ Ω) (a b : ℝ) : Prop :=
  (∃ (V : TopologicalSpace.Opens (Space p.d)) (Good : Distribution p.d → Prop),
    (V : Set (Space p.d)) ⊆ ann 0 a b ∧ (∀ᵐ h ∂normLGFLaw p.d, Good h) ∧
    ∀ h h', Good h → Good h' → e24Recentered V 0 1 h = e24Recentered V 0 1 h' →
      ∀ j, (Mk.ok h j ↔ Mk.ok h' j) ∧ Mk.m h j = Mk.m h' j ∧ Mk.u h j = Mk.u h' j ∧
        Mk.v h j = Mk.v h' j ∧ Mk.a h j = Mk.a h' j) ∧
  ∃ (ok' : Distribution p.d → Mk.ι → Prop) (m' : Distribution p.d → Mk.ι → ℝ → Space p.d)
    (u' v' a' : Distribution p.d → Mk.ι → ℝ),
    (∀ j, MeasurableSet {h | ok' h j}) ∧
    (∀ j, Measurable (fun q : Distribution p.d × ℝ => m' q.1 j q.2)) ∧
    (∀ j, Measurable (fun h => u' h j)) ∧ (∀ j, Measurable (fun h => v' h j)) ∧
    (∀ j, Measurable (fun h => a' h j)) ∧
    ∀ᵐ h ∂normLGFLaw p.d, ∀ j, (Mk.ok h j ↔ ok' h j) ∧ Mk.m h j = m' h j ∧
      Mk.u h j = u' h j ∧ Mk.v h j = v' h j ∧ Mk.a h j = a' h j

end PositiveQMetric
