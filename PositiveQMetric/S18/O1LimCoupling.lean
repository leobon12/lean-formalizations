import PositiveQMetric.S18.O1LimHolds
import PositiveQMetric.S18.O1LimCfg
import PositiveQMetric.Appendix.A56

/-!
# O1-Lim, part 5 (N4.4): the coupling with retained success bits (Lemma 13.22(3), Lemma A.6; QAUDIT-9 §N)

Paper 3805–3808 ("it is not inferred by recovering one chosen limiting arm") and 4158–4161: the approximants'
success bits must be retained through the limit. They are `{0,1}`-valued functions of the field with no reason to
converge in probability; only their joint law with the field is tight. So Lemma A.6 (Prokhorov + Skorokhod) is used
once, on the coordinates

  `field X_k`, `rescaled field T_k X_k`, `code of D'_k (T_k X_k)`, `code of E'_k (T_k X_k)`, `bits of X_k`,

and N4.3 (`o1lim_closure_code`) identifies the limits of the metric coordinates as `D∞, E∞` of the limiting rescaled
field: both the Skorokhod limit and the pinned a.s. limit are limits in law of the same pinned sequence
`(h, code F_k h)`, and limits in law are unique (`tendstoInDistribution_unique`); the graph of the Borel map
`code ∘ F∞` is a measurable set of full measure.

* `o1lim_identify` — the identification step, abstractly.
* `o1lim_coupling_of` — **N4.4 for any per-level configuration map** `cfg k` of the placement form: a.e.
  `(cfg k h).A = θ_k · D'_k (T_k h)`, `(cfg k h).B = E'_k (T_k h)` with `T_k` measurable and law-preserving, `D'_k, E'_k`
  canonical, `θ_k ∈ [θlo, θhi] ⊂ (0, ∞)`, and measurable bits. The conclusion is §N's, with `θ • D∞` read as
  `o1limSmul θ D∞`. `o1lim_coupling_of_ae`: the same with bits only `AEMeasurable` for the field law.
* `O1LimPlacementInput` and `o1lim_coupling` — §N's statement over a placement map `cfgAt r w` (N4.1's `o1cfgAt p D E c
  ann E0 a C₀ H`), at the levels `r_k = 64^(j_k+σ)` and centres `w_k = z_k + v (j_k+σ)`; the placement form is the
  named input (N4.1's affine identity with Proposition 13.11's rescaled canonical rules and Corollary 13.9's ratio
  bounds; bits a.e.-measurable).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces S11

local instance o1limCEpiMeasurableSpace {α : Type*} [TopologicalSpace α] [LocallyCompactSpace α]
    [SecondCountableTopology α] : MeasurableSpace (Appendix.EpigraphFun α) := borel _

local instance o1limCEpiBorelSpace {α : Type*} [TopologicalSpace α] [LocallyCompactSpace α]
    [SecondCountableTopology α] : BorelSpace (Appendix.EpigraphFun α) := ⟨rfl⟩

/-! ## §1. The Skorokhod coordinates -/

/-- Coordinates of N4.4's array: field, rescaled field, the two codes, the bits. -/
inductive O1LimCoord : Type
  | fld | tfld | cD | cE | bits

instance : Countable O1LimCoord := by
  refine ⟨⟨fun i => match i with | .fld => 0 | .tfld => 1 | .cD => 2 | .cE => 3 | .bits => 4, ?_⟩⟩
  intro x y h
  cases x <;> cases y <;> simp_all

/-- Value carriers of the coordinates (the field carrier with A.1's Polish topology). -/
def O1LimCoordVal (d : ℕ) : O1LimCoord → Type
  | .fld => S11FieldModel d
  | .tfld => S11FieldModel d
  | .cD => O1LimVal d
  | .cE => O1LimVal d
  | .bits => ℕ → Bool

instance o1limCoord_top (d : ℕ) (i : O1LimCoord) : TopologicalSpace (O1LimCoordVal d i) := by
  cases i <;> dsimp [O1LimCoordVal] <;> infer_instance

instance o1limCoord_meas (d : ℕ) (i : O1LimCoord) : MeasurableSpace (O1LimCoordVal d i) := by
  cases i
  · exact inferInstanceAs (MeasurableSpace (S11FieldModel d))
  · exact inferInstanceAs (MeasurableSpace (S11FieldModel d))
  · exact inferInstanceAs (MeasurableSpace (O1LimVal d))
  · exact inferInstanceAs (MeasurableSpace (O1LimVal d))
  · exact inferInstanceAs (MeasurableSpace (ℕ → Bool))

instance o1limCoord_borel (d : ℕ) (i : O1LimCoord) : BorelSpace (O1LimCoordVal d i) := by
  cases i
  · exact inferInstanceAs (BorelSpace (S11FieldModel d))
  · exact inferInstanceAs (BorelSpace (S11FieldModel d))
  · exact inferInstanceAs (BorelSpace (O1LimVal d))
  · exact inferInstanceAs (BorelSpace (O1LimVal d))
  · exact inferInstanceAs (BorelSpace (ℕ → Bool))

instance o1limCoord_polish (d : ℕ) (i : O1LimCoord) : PolishSpace (O1LimCoordVal d i) := by
  cases i
  · exact inferInstanceAs (PolishSpace (S11FieldModel d))
  · exact inferInstanceAs (PolishSpace (S11FieldModel d))
  · exact inferInstanceAs (PolishSpace (O1LimVal d))
  · exact inferInstanceAs (PolishSpace (O1LimVal d))
  · exact inferInstanceAs (PolishSpace (ℕ → Bool))

/-- A field read in the Polish model of A.1 (the identity on the carrier). -/
def o1limW {d : ℕ} (h : Distribution d) : S11FieldModel d := h

theorem o1lim_measurable_W (d : ℕ) : Measurable (o1limW (d := d)) := measurable_id

/-- The array of coordinates. -/
abbrev O1LimArr (d : ℕ) := ∀ i : O1LimCoord, O1LimCoordVal d i

/-- The array built from a field: the field, its rescaling, the two codes at the rescaled field, the bits. -/
def o1limBuild {p : Parameters} (T : Distribution p.d → Distribution p.d) (D E : Rule p)
    (b : Distribution p.d → ℕ → Bool) (h : Distribution p.d) : O1LimArr p.d
  | .fld => h
  | .tfld => T h
  | .cD => o1limCode (D (T h))
  | .cE => o1limCode (E (T h))
  | .bits => b h

theorem o1lim_measurable_build {p : Parameters} {T : Distribution p.d → Distribution p.d}
    (hT : Measurable T) {D E : Rule p} (hD : BorelRule D) (hE : BorelRule E)
    {b : Distribution p.d → ℕ → Bool} (hb : Measurable b) : Measurable (o1limBuild T D E b) := by
  refine measurable_pi_iff.mpr fun i => ?_
  cases i
  · exact (measurable_id : Measurable fun h : Distribution p.d => h)
  · exact hT
  · exact (o1lim_measurable_code hD).comp hT
  · exact (o1lim_measurable_code hE).comp hT
  · exact hb

/-! ## §2. Identification of a limit code by N4.3 -/

/-- **Identification.** Let `U_k` be copies of the field on `P`, `c_k = code (F_k U_k)` a.s., and
`(U_k, c_k) → (g, cl)` a.s. If `code (F_k h) → code (F∞ h)` for a.e. field `h` (N4.3), then `g` has the field law
and `cl = code (F∞ g)` a.s. -/
theorem o1lim_identify {p : Parameters} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Fk : ℕ → Rule p) (hFk : ∀ k, BorelRule (Fk k)) (Finf : Rule p)
    (hFinf : BorelRule Finf)
    (hpin : ∀ᵐ h ∂i11Law p, Tendsto (fun k => o1limCode (Fk k h)) atTop (𝓝 (o1limCode (Finf h))))
    (U : ℕ → Ω → Distribution p.d) (hU : ∀ k, Measurable (U k)) (hUlaw : ∀ k, P.map (U k) = i11Law p)
    (c : ℕ → Ω → O1LimVal p.d) (hcm : ∀ k, Measurable (c k))
    (hc : ∀ k, ∀ᵐ ω ∂P, c k ω = o1limCode (Fk k (U k ω)))
    (g : Ω → Distribution p.d) (hg : Measurable g) (cl : Ω → O1LimVal p.d) (hcl : Measurable cl)
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun k => (o1limW (U k ω), c k ω)) atTop
      (𝓝 (o1limW (g ω), cl ω))) :
    P.map g = i11Law p ∧ ∀ᵐ ω ∂P, cl ω = o1limCode (Finf (g ω)) := by
  haveI : IsProbabilityMeasure (i11Law p) := by exact fieldLaw_probability p
  let W : Distribution p.d → S11FieldModel p.d := o1limW
  have hWm : Measurable W := o1lim_measurable_W p.d
  let V : ℕ → Distribution p.d → S11FieldModel p.d × O1LimVal p.d := fun k h => (W h, o1limCode (Fk k h))
  have hV : ∀ k, Measurable (V k) := fun k => hWm.prodMk (o1lim_measurable_code (hFk k))
  let Vinf : Distribution p.d → S11FieldModel p.d × O1LimVal p.d := fun h => (W h, o1limCode (Finf h))
  have hVinf : Measurable Vinf := hWm.prodMk (o1lim_measurable_code hFinf)
  -- (a) the pinned limit in law
  have ha : TendstoInDistribution V atTop Vinf (fun _ => i11Law p) (i11Law p) := by
    refine tendstoInDistribution_of_ae_tendsto (fun k => (hV k).aemeasurable) hVinf.aemeasurable ?_
    filter_upwards [hpin] with h hh
    rw [nhds_prod_eq]
    exact tendsto_const_nhds.prodMk hh
  -- (b) the coupled limit in law of the same pinned sequence
  have hmk : ∀ k, Measurable fun ω => (W (U k ω), c k ω) := fun k =>
    (hWm.comp (hU k)).prodMk (hcm k)
  have hml : Measurable fun ω => (W (g ω), cl ω) := (hWm.comp hg).prodMk hcl
  have hTS := tendstoInDistribution_of_ae_tendsto (μ' := P)
    (fun k => (hmk k).aemeasurable) hml.aemeasurable hconv
  have hlawk : ∀ k, (i11Law p).map (V k) = P.map (fun ω => (W (U k ω), c k ω)) := by
    intro k
    have e1 : P.map (fun ω => (W (U k ω), c k ω)) =
        P.map (fun ω => V k (U k ω)) := by
      apply Measure.map_congr
      filter_upwards [hc k] with ω hω
      simp only [V, hω]
    rw [e1, ← hUlaw k, Measure.map_map (hV k) (hU k)]
    rfl
  have hb : TendstoInDistribution V atTop (fun ω => (W (g ω), cl ω))
      (fun _ => i11Law p) P := by
    refine ⟨fun k => (hV k).aemeasurable, hml.aemeasurable, ?_⟩
    have e1 : (fun k => (⟨(i11Law p).map (V k), inferInstance⟩ :
        ProbabilityMeasure (S11FieldModel p.d × O1LimVal p.d))) =
        fun k => ⟨P.map (fun ω => (W (U k ω), c k ω)), inferInstance⟩ := by
      funext k
      exact Subtype.ext (hlawk k)
    rw [e1]
    exact hTS.tendsto
  have hlaw : (i11Law p).map Vinf = P.map (fun ω => (W (g ω), cl ω)) :=
    tendstoInDistribution_unique V ha hb
  -- the field law and the graph
  refine ⟨?_, ?_⟩
  · have h1 := congrArg (fun m : Measure (S11FieldModel p.d × O1LimVal p.d) => m.map Prod.fst) hlaw
    rw [Measure.map_map measurable_fst hVinf, Measure.map_map measurable_fst hml] at h1
    have h2 : P.map g = (i11Law p).map id := h1.symm
    rwa [Measure.map_id] at h2
  · let G : Set (S11FieldModel p.d × O1LimVal p.d) := {x | x.2 = o1limCode (Finf x.1)}
    have hG : MeasurableSet G :=
      measurableSet_eq_fun measurable_snd ((o1lim_measurable_code hFinf).comp measurable_fst)
    have h1 : ∀ᵐ x ∂(i11Law p).map Vinf, x ∈ G :=
      (ae_map_iff hVinf.aemeasurable hG).mpr (Eventually.of_forall fun h => rfl)
    rw [hlaw] at h1
    exact (ae_map_iff hml.aemeasurable hG).mp h1

/-! ## §3. N4.4 for a configuration map of the placement form -/

/-- Coordinate readers with their carrier types. -/
def o1limGetF {d : ℕ} (x : O1LimArr d) : S11FieldModel d := x .fld
def o1limGetT {d : ℕ} (x : O1LimArr d) : S11FieldModel d := x .tfld
def o1limGetD {d : ℕ} (x : O1LimArr d) : O1LimVal d := x .cD
def o1limGetE {d : ℕ} (x : O1LimArr d) : O1LimVal d := x .cE
def o1limGetB {d : ℕ} (x : O1LimArr d) : ℕ → Bool := x .bits

theorem o1lim_measurable_getF (d : ℕ) : Measurable (o1limGetF (d := d)) := measurable_pi_apply _
theorem o1lim_measurable_getT (d : ℕ) : Measurable (o1limGetT (d := d)) := measurable_pi_apply _
theorem o1lim_measurable_getD (d : ℕ) : Measurable (o1limGetD (d := d)) := measurable_pi_apply _
theorem o1lim_measurable_getE (d : ℕ) : Measurable (o1limGetE (d := d)) := measurable_pi_apply _
theorem o1lim_measurable_getB (d : ℕ) : Measurable (o1limGetB (d := d)) := measurable_pi_apply _

/-- A relation that holds for every built array holds almost surely for a copy with the built law. -/
theorem o1lim_ae_of_build {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → O1LimArr d} (hZ : Measurable Z) {μ : Measure (Distribution d)}
    {build : Distribution d → O1LimArr d} (hbuild : Measurable build) (hlaw : P.map Z = μ.map build)
    {S : Set (O1LimArr d)} (hS : MeasurableSet S) (hall : ∀ h, build h ∈ S) : ∀ᵐ ω ∂P, Z ω ∈ S := by
  have h1 : ∀ᵐ x ∂μ.map build, x ∈ S :=
    (ae_map_iff hbuild.aemeasurable hS).mpr (Eventually.of_forall hall)
  rw [← hlaw] at h1
  exact (ae_map_iff hZ.aemeasurable hS).mp h1

/-- **N4.4 for a configuration map of the placement form** (Lemma 13.22(3), Lemma A.6). The per-level configuration
`cfg k h` has, for a.e. field `h`, `A = θ_k · D'_k (T_k h)` and `B = E'_k (T_k h)`, with `T_k` measurable and
law-preserving, `D'_k, E'_k` canonical and `θ_k ∈ [θlo, θhi] ⊂ (0, ∞)`; its bits are measurable. Then along a
subsequence there are canonical `PreStrong` limits `D∞, E∞`, a coupling with copies `X_k` of the field and a limiting
field `g`, and a limit configuration `Y = (θ · D∞ g, E∞ g, bits)` to which the configurations of the copies converge
(`O1CfgConv`: epigraph, rational pairs, every bit eventually equal), almost surely. -/
theorem o1lim_coupling_of (p : Parameters) (hQ : 0 < Q p)
    (T : ℕ → Distribution p.d → Distribution p.d) (hT : ∀ k, Measurable (T k))
    (hTlaw : ∀ k, (i11Law p).map (T k) = i11Law p)
    (D' E' : ℕ → Rule p) (hD' : ∀ k, Canonical p (D' k)) (hE' : ∀ k, Canonical p (E' k))
    (θk : ℕ → ℝ) (θlo θhi : ℝ) (hθlo : 0 < θlo) (hθk : ∀ k, θlo ≤ θk k ∧ θk k ≤ θhi)
    (cfg : ℕ → Distribution p.d → O1Cfg p.d) (hbit : ∀ k, Measurable fun h => (cfg k h).bit)
    (hA : ∀ k, ∀ᵐ h ∂i11Law p, (cfg k h).A = o1limSmul (θk k) (D' k (T k h)))
    (hB : ∀ k, ∀ᵐ h ∂i11Law p, (cfg k h).B = E' k (T k h)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Dinf Einf : Rule p, Canonical p Dinf ∧ PreStrong p Dinf ∧
      Canonical p Einf ∧ PreStrong p Einf ∧
      ∃ (Ω : Type) (mΩ : MeasurableSpace Ω), letI := mΩ; ∃ P : Measure Ω, IsProbabilityMeasure P ∧
      ∃ (X : ℕ → Ω → Distribution p.d) (g : Ω → Distribution p.d) (Y : Ω → O1Cfg p.d) (θ : ℝ),
        (∀ k, Measurable (X k)) ∧ (∀ k, P.map (X k) = i11Law p) ∧ Measurable g ∧ P.map g = i11Law p ∧
        0 < θ ∧
        ∀ᵐ ω ∂P, (Y ω).A = o1limSmul θ (Dinf (g ω)) ∧ (Y ω).B = Einf (g ω) ∧
          O1CfgConv (fun k => cfg (φ k) (X k ω)) (Y ω) := by
  haveI : IsProbabilityMeasure (i11Law p) := by exact fieldLaw_probability p
  -- N4.3 for `E'`, then for `D'` along it
  obtain ⟨φ₁, hφ₁, Einf, hEinf, hEinfpre, hE1⟩ := o1lim_closure_code p hQ E' hE'
  obtain ⟨φ₂, hφ₂, Dinf, hDinf, hDinfpre, hD2⟩ :=
    o1lim_closure_code p hQ (fun k => D' (φ₁ k)) (fun k => hD' _)
  -- the normalizing ratios
  obtain ⟨θ, hθmem, φ₃, hφ₃, hθlim⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc θlo θhi)
    (x := fun k => θk (φ₁ (φ₂ k))) (fun k => hθk _)
  rw [isClosed_Icc.closure_eq] at hθmem
  have hθ : 0 < θ := lt_of_lt_of_le hθlo hθmem.1
  set ψ : ℕ → ℕ := fun k => φ₁ (φ₂ (φ₃ k)) with hψdef
  have hψ : StrictMono ψ := hφ₁.comp (hφ₂.comp hφ₃)
  have hEψ : ∀ᵐ h ∂i11Law p, Tendsto (fun k => o1limCode (E' (ψ k) h)) atTop
      (𝓝 (o1limCode (Einf h))) :=
    hE1.mono fun h hh => hh.comp (hφ₂.comp hφ₃).tendsto_atTop
  have hDψ : ∀ᵐ h ∂i11Law p, Tendsto (fun k => o1limCode (D' (ψ k) h)) atTop
      (𝓝 (o1limCode (Dinf h))) :=
    hD2.mono fun h hh => hh.comp hφ₃.tendsto_atTop
  have hθψ : Tendsto (fun k => θk (ψ k)) atTop (𝓝 θ) := hθlim
  -- Lemma A.6 on the array
  let build : ℕ → Distribution p.d → O1LimArr p.d := fun n =>
    o1limBuild (T (ψ n)) (D' (ψ n)) (E' (ψ n)) (fun h => (cfg (ψ n) h).bit)
  have hbuild : ∀ n, Measurable (build n) := fun n =>
    o1lim_measurable_build (hT _) (hD' _).1 (hE' _).1 (hbit _)
  let μ : ℕ → ProbabilityMeasure (O1LimArr p.d) := fun n =>
    ⟨(i11Law p).map (build n), inferInstance⟩
  have hcoord : ∀ n (i : O1LimCoord), (μ n : Measure (O1LimArr p.d)).map (fun x => x i) =
      (i11Law p).map (fun h => build n h i) := by
    intro n i
    change ((i11Law p).map (build n)).map _ = _
    rw [Measure.map_map (measurable_pi_apply i) (hbuild n)]
    rfl
  have htight : ∀ i : O1LimCoord, IsTightMeasureSet
      (range fun n => (μ n : Measure (O1LimArr p.d)).map (fun x => x i)) := by
    intro i
    cases i
    · have hfix : ∀ n, (μ n : Measure (O1LimArr p.d)).map (fun x => x .fld) =
          (i11Law p).map (fun h => build 0 h .fld) := fun n => (hcoord n .fld).trans rfl
      refine (isTightMeasureSet_singleton
        (μ := (i11Law p).map (fun h => build 0 h .fld))).subset ?_
      rintro _ ⟨n, rfl⟩
      exact Set.mem_singleton_iff.mpr (hfix n)
    · have hfix : ∀ n, (μ n : Measure (O1LimArr p.d)).map (fun x => x .tfld) =
          (i11Law p).map (fun h => build 0 h .tfld) := by
        intro n
        rw [hcoord n .tfld]
        exact (hTlaw (ψ n)).trans (hTlaw (ψ 0)).symm
      refine (isTightMeasureSet_singleton
        (μ := (i11Law p).map (fun h => build 0 h .tfld))).subset ?_
      rintro _ ⟨n, rfl⟩
      exact Set.mem_singleton_iff.mpr (hfix n)
    · haveI : CompactSpace (O1LimCoordVal p.d .cD) := inferInstanceAs (CompactSpace (O1LimVal p.d))
      exact IsTightMeasureSet.of_compactSpace
    · haveI : CompactSpace (O1LimCoordVal p.d .cE) := inferInstanceAs (CompactSpace (O1LimVal p.d))
      exact IsTightMeasureSet.of_compactSpace
    · haveI : CompactSpace (O1LimCoordVal p.d .bits) := inferInstanceAs (CompactSpace (ℕ → Bool))
      exact IsTightMeasureSet.of_compactSpace
  obtain ⟨φ₄, hφ₄, Ω, mΩ, P, hP, Zk, Z, hZk, hZ, hlaw, hconv⟩ :=
    Appendix.lemmaA6_coupledSubsequence_pi μ htight
  letI := mΩ
  set n : ℕ → ℕ := fun k => ψ (φ₄ k) with hndef
  have hn : StrictMono n := hψ.comp hφ₄
  have hlawZ : ∀ k, P.map (Zk k) = (i11Law p).map (build (φ₄ k)) := fun k => hlaw k
  -- the coordinates
  let X : ℕ → Ω → Distribution p.d := fun k ω => o1limGetF (Zk k ω)
  let U : ℕ → Ω → Distribution p.d := fun k ω => o1limGetT (Zk k ω)
  let cD : ℕ → Ω → O1LimVal p.d := fun k ω => o1limGetD (Zk k ω)
  let cE : ℕ → Ω → O1LimVal p.d := fun k ω => o1limGetE (Zk k ω)
  let bk : ℕ → Ω → ℕ → Bool := fun k ω => o1limGetB (Zk k ω)
  let g : Ω → Distribution p.d := fun ω => o1limGetT (Z ω)
  let clD : Ω → O1LimVal p.d := fun ω => o1limGetD (Z ω)
  let clE : Ω → O1LimVal p.d := fun ω => o1limGetE (Z ω)
  let bl : Ω → ℕ → Bool := fun ω => o1limGetB (Z ω)
  have hXm : ∀ k, Measurable (X k) := fun k => (o1lim_measurable_getF p.d).comp (hZk k)
  have hUm : ∀ k, Measurable (U k) := fun k => (o1lim_measurable_getT p.d).comp (hZk k)
  have hcDm : ∀ k, Measurable (cD k) := fun k => (o1lim_measurable_getD p.d).comp (hZk k)
  have hcEm : ∀ k, Measurable (cE k) := fun k => (o1lim_measurable_getE p.d).comp (hZk k)
  have hgm : Measurable g := (o1lim_measurable_getT p.d).comp hZ
  have hclDm : Measurable clD := (o1lim_measurable_getD p.d).comp hZ
  have hclEm : Measurable clE := (o1lim_measurable_getE p.d).comp hZ
  -- laws of the field copies
  have hXlaw : ∀ k, P.map (X k) = i11Law p := by
    intro k
    change P.map (o1limGetF ∘ Zk k) = _
    rw [← Measure.map_map (o1lim_measurable_getF p.d) (hZk k), hlawZ k,
      Measure.map_map (o1lim_measurable_getF p.d) (hbuild _)]
    exact Measure.map_id
  have hUlaw : ∀ k, P.map (U k) = i11Law p := by
    intro k
    change P.map (o1limGetT ∘ Zk k) = _
    rw [← Measure.map_map (o1lim_measurable_getT p.d) (hZk k), hlawZ k,
      Measure.map_map (o1lim_measurable_getT p.d) (hbuild _)]
    exact hTlaw _
  -- the relations of the built arrays, almost surely
  have hR1 : ∀ k, ∀ᵐ ω ∂P, U k ω = T (n k) (X k ω) := fun k =>
    o1lim_ae_of_build (hZk k) (hbuild _) (hlawZ k)
      (measurableSet_eq_fun (o1lim_measurable_getT p.d) ((hT _).comp (o1lim_measurable_getF p.d)))
      (fun h => rfl)
  have hR2 : ∀ k, ∀ᵐ ω ∂P, cD k ω = o1limCode (D' (n k) (U k ω)) := fun k =>
    o1lim_ae_of_build (hZk k) (hbuild _) (hlawZ k)
      (measurableSet_eq_fun (o1lim_measurable_getD p.d)
        ((o1lim_measurable_code (hD' _).1).comp (o1lim_measurable_getT p.d)))
      (fun h => rfl)
  have hR3 : ∀ k, ∀ᵐ ω ∂P, cE k ω = o1limCode (E' (n k) (U k ω)) := fun k =>
    o1lim_ae_of_build (hZk k) (hbuild _) (hlawZ k)
      (measurableSet_eq_fun (o1lim_measurable_getE p.d)
        ((o1lim_measurable_code (hE' _).1).comp (o1lim_measurable_getT p.d)))
      (fun h => rfl)
  have hR4 : ∀ k, ∀ᵐ ω ∂P, bk k ω = (cfg (n k) (X k ω)).bit := fun k =>
    o1lim_ae_of_build (hZk k) (hbuild _) (hlawZ k)
      (measurableSet_eq_fun (o1lim_measurable_getB p.d) ((hbit _).comp (o1lim_measurable_getF p.d)))
      (fun h => rfl)
  have hR5 : ∀ k, ∀ᵐ ω ∂P, (cfg (n k) (X k ω)).A = o1limSmul (θk (n k)) (D' (n k) (T (n k) (X k ω))) :=
    fun k => ae_of_ae_map (hXm k).aemeasurable (by rw [hXlaw k]; exact hA (n k))
  have hR6 : ∀ k, ∀ᵐ ω ∂P, (cfg (n k) (X k ω)).B = E' (n k) (T (n k) (X k ω)) :=
    fun k => ae_of_ae_map (hXm k).aemeasurable (by rw [hXlaw k]; exact hB (n k))
  -- coordinatewise convergence
  have hconvT : ∀ᵐ ω ∂P, Tendsto (fun k => o1limW (U k ω)) atTop (𝓝 (o1limW (g ω))) :=
    hconv.mono fun ω h => tendsto_pi_nhds.mp h .tfld
  have hconvD : ∀ᵐ ω ∂P, Tendsto (fun k => cD k ω) atTop (𝓝 (clD ω)) :=
    hconv.mono fun ω h => tendsto_pi_nhds.mp h .cD
  have hconvE : ∀ᵐ ω ∂P, Tendsto (fun k => cE k ω) atTop (𝓝 (clE ω)) :=
    hconv.mono fun ω h => tendsto_pi_nhds.mp h .cE
  have hconvB : ∀ᵐ ω ∂P, Tendsto (fun k => bk k ω) atTop (𝓝 (bl ω)) :=
    hconv.mono fun ω h => tendsto_pi_nhds.mp h .bits
  -- identification of the limiting codes (N4.3)
  have hpinE : ∀ᵐ h ∂i11Law p, Tendsto (fun k => o1limCode (E' (n k) h)) atTop
      (𝓝 (o1limCode (Einf h))) := hEψ.mono fun h hh => hh.comp hφ₄.tendsto_atTop
  have hpinD : ∀ᵐ h ∂i11Law p, Tendsto (fun k => o1limCode (D' (n k) h)) atTop
      (𝓝 (o1limCode (Dinf h))) := hDψ.mono fun h hh => hh.comp hφ₄.tendsto_atTop
  obtain ⟨hglaw, hidE⟩ := o1lim_identify P (fun k => E' (n k)) (fun k => (hE' _).1) Einf hEinf.1 hpinE
    U hUm hUlaw cE hcEm hR3 g hgm clE hclEm
    (by filter_upwards [hconvT, hconvE] with ω h1 h2
        rw [nhds_prod_eq]; exact h1.prodMk h2)
  obtain ⟨-, hidD⟩ := o1lim_identify P (fun k => D' (n k)) (fun k => (hD' _).1) Dinf hDinf.1 hpinD
    U hUm hUlaw cD hcDm hR2 g hgm clD hclDm
    (by filter_upwards [hconvT, hconvD] with ω h1 h2
        rw [nhds_prod_eq]; exact h1.prodMk h2)
  -- the limit configuration
  let Y : Ω → O1Cfg p.d := fun ω => ⟨o1limSmul θ (Dinf (g ω)), Einf (g ω), bl ω⟩
  refine ⟨n, hn, Dinf, Einf, hDinf, hDinfpre, hEinf, hEinfpre, Ω, mΩ, P, hP, X, g, Y, θ, hXm, hXlaw,
    hgm, hglaw, hθ, ?_⟩
  filter_upwards [ae_all_iff.mpr hR1, ae_all_iff.mpr hR2, ae_all_iff.mpr hR3, ae_all_iff.mpr hR4,
    ae_all_iff.mpr hR5, ae_all_iff.mpr hR6, hconvD, hconvE, hconvB, hidE, hidD] with
    ω r1 r2 r3 r4 r5 r6 cvD cvE cvB idE idD
  refine ⟨rfl, rfl, o1lim_cfgConv_of_codes ?_ ?_ ?_⟩
  · -- `A`: the scaled `D'` codes
    have hcodes : Tendsto (fun k => o1limCode (D' (n k) (T (n k) (X k ω)))) atTop
        (𝓝 (o1limCode (Dinf (g ω)))) := by
      rw [← idD]
      refine cvD.congr fun k => ?_
      rw [r2 k, r1 k]
    have hpos : ∀ k, 0 < θk (n k) := fun k => lt_of_lt_of_le hθlo (hθk _).1
    have h := o1lim_tendsto_code_smul hθ hpos (hθψ.comp hφ₄.tendsto_atTop) hcodes
    refine h.congr fun k => ?_
    rw [r5 k]
  · -- `B`
    rw [show (Y ω).B = Einf (g ω) from rfl, ← idE]
    refine cvE.congr fun k => ?_
    rw [r6 k, r3 k, r1 k]
  · -- the bits
    intro i
    have hi : Tendsto (fun k => bk k ω i) atTop (𝓝 (bl ω i)) := tendsto_pi_nhds.mp cvB i
    rw [nhds_discrete, tendsto_pure] at hi
    filter_upwards [hi] with k hk
    rw [← r4 k]
    exact hk

/-- **N4.4 with a.e.-measurable bits.** The same coupling when the bits are only `AEMeasurable` for the field law
(what O1-Meas's null-measurable certificate events give): run `o1lim_coupling_of` on a measurable modification of the
bits, then return to the original bits, which agree with it at every `X k ω` for a.e. `ω` since `X k` has law
`i11Law p`. -/
theorem o1lim_coupling_of_ae (p : Parameters) (hQ : 0 < Q p)
    (T : ℕ → Distribution p.d → Distribution p.d) (hT : ∀ k, Measurable (T k))
    (hTlaw : ∀ k, (i11Law p).map (T k) = i11Law p)
    (D' E' : ℕ → Rule p) (hD' : ∀ k, Canonical p (D' k)) (hE' : ∀ k, Canonical p (E' k))
    (θk : ℕ → ℝ) (θlo θhi : ℝ) (hθlo : 0 < θlo) (hθk : ∀ k, θlo ≤ θk k ∧ θk k ≤ θhi)
    (cfg : ℕ → Distribution p.d → O1Cfg p.d)
    (hbit : ∀ k, AEMeasurable (fun h => (cfg k h).bit) (i11Law p))
    (hA : ∀ k, ∀ᵐ h ∂i11Law p, (cfg k h).A = o1limSmul (θk k) (D' k (T k h)))
    (hB : ∀ k, ∀ᵐ h ∂i11Law p, (cfg k h).B = E' k (T k h)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Dinf Einf : Rule p, Canonical p Dinf ∧ PreStrong p Dinf ∧
      Canonical p Einf ∧ PreStrong p Einf ∧
      ∃ (Ω : Type) (mΩ : MeasurableSpace Ω), letI := mΩ; ∃ P : Measure Ω, IsProbabilityMeasure P ∧
      ∃ (X : ℕ → Ω → Distribution p.d) (g : Ω → Distribution p.d) (Y : Ω → O1Cfg p.d) (θ : ℝ),
        (∀ k, Measurable (X k)) ∧ (∀ k, P.map (X k) = i11Law p) ∧ Measurable g ∧ P.map g = i11Law p ∧
        0 < θ ∧
        ∀ᵐ ω ∂P, (Y ω).A = o1limSmul θ (Dinf (g ω)) ∧ (Y ω).B = Einf (g ω) ∧
          O1CfgConv (fun k => cfg (φ k) (X k ω)) (Y ω) := by
  let cfg' : ℕ → Distribution p.d → O1Cfg p.d := fun k h => ⟨(cfg k h).A, (cfg k h).B, (hbit k).mk _ h⟩
  have hbit' : ∀ k, Measurable fun h => (cfg' k h).bit := fun k => (hbit k).measurable_mk
  obtain ⟨φ, hφ, Dinf, Einf, h1, h2, h3, h4, Ω, mΩ, P, hP, X, g, Y, θ, hX, hXl, hgm, hg, hθ, hae⟩ :=
    o1lim_coupling_of p hQ T hT hTlaw D' E' hD' hE' θk θlo θhi hθlo hθk cfg' hbit' hA hB
  refine ⟨φ, hφ, Dinf, Einf, h1, h2, h3, h4, Ω, mΩ, P, hP, X, g, Y, θ, hX, hXl, hgm, hg, hθ, ?_⟩
  have hnull : ∀ k, ∀ᵐ ω ∂P, cfg (φ k) (X k ω) = cfg' (φ k) (X k ω) := by
    intro k
    have e : ∀ᵐ h ∂(P.map (X k)), (cfg (φ k) h).bit = (hbit (φ k)).mk _ h := by
      rw [hXl k]; exact (hbit (φ k)).ae_eq_mk
    filter_upwards [ae_of_ae_map (hX k).aemeasurable e] with ω hω
    show cfg (φ k) (X k ω) = ⟨(cfg (φ k) (X k ω)).A, (cfg (φ k) (X k ω)).B, (hbit (φ k)).mk _ (X k ω)⟩
    rw [← hω]
  filter_upwards [hae, ae_all_iff.2 hnull] with ω hω hk
  have e : (fun k => cfg (φ k) (X k ω)) = fun k => cfg' (φ k) (X k ω) := funext hk
  rw [e]
  exact hω

/-! ## §4. §N's form, over a placement map -/

/-- **The placement input** (N4.1's content for N4.4). On the levels `R`, at every centre, the configuration map
`cfgAt r w` (N4.1's `o1cfgAt p D E c ann E0 a C₀ H r w`) is, for a.e. field, the image of canonical rules at a
law-preserving rescaled field: `A = θ · D'(T h)` and `B = E'(T h)`, with `θ` in one fixed interval `[θlo, θhi] ⊂ (0,∞)`
(Corollary 13.9's profile comparison, `c7r_profileBridge_holds`: `θ = c^D_r / c_r ∈ [Kc⁻¹, Kc]`), and its bits are an
a.e.-measurable function of the field (§N: "needs the bits a.e. measurable"). -/
def O1LimPlacementInput (p : Parameters) (cfgAt : ℝ → Space p.d → Distribution p.d → O1Cfg p.d)
    (R : Set ℝ) : Prop :=
  ∃ θlo θhi : ℝ, 0 < θlo ∧ ∀ r ∈ R, ∀ w : Space p.d,
    ∃ (T : Distribution p.d → Distribution p.d) (D' E' : Rule p) (θ : ℝ),
      Measurable T ∧ (i11Law p).map T = i11Law p ∧ Canonical p D' ∧ Canonical p E' ∧
      θlo ≤ θ ∧ θ ≤ θhi ∧ AEMeasurable (fun h => (cfgAt r w h).bit) (i11Law p) ∧
      (∀ᵐ h ∂i11Law p, (cfgAt r w h).A = o1limSmul θ (D' (T h))) ∧
      (∀ᵐ h ∂i11Law p, (cfgAt r w h).B = E' (T h))

/-- **N4.4 — the coupling with retained success bits** (QAUDIT-9 §N), for a placement map with the placement input,
along any levels `r k ∈ R` and centres `w k`. -/
theorem o1lim_coupling_at (p : Parameters) (hQ : 0 < Q p)
    (cfgAt : ℝ → Space p.d → Distribution p.d → O1Cfg p.d) (R : Set ℝ)
    (hplace : O1LimPlacementInput p cfgAt R) (r : ℕ → ℝ) (hr : ∀ k, r k ∈ R) (w : ℕ → Space p.d) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Dinf Einf : Rule p, Canonical p Dinf ∧ PreStrong p Dinf ∧
      Canonical p Einf ∧ PreStrong p Einf ∧
      ∃ (Ω : Type) (mΩ : MeasurableSpace Ω), letI := mΩ; ∃ P : Measure Ω, IsProbabilityMeasure P ∧
      ∃ (X : ℕ → Ω → Distribution p.d) (g : Ω → Distribution p.d) (Y : Ω → O1Cfg p.d) (θ : ℝ),
        (∀ k, Measurable (X k)) ∧ (∀ k, P.map (X k) = i11Law p) ∧ Measurable g ∧ P.map g = i11Law p ∧
        0 < θ ∧
        ∀ᵐ ω ∂P, (Y ω).A = o1limSmul θ (Dinf (g ω)) ∧ (Y ω).B = Einf (g ω) ∧
          O1CfgConv (fun k => cfgAt (r (φ k)) (w (φ k)) (X k ω)) (Y ω) := by
  obtain ⟨θlo, θhi, hθlo, H⟩ := hplace
  choose T D' E' θk hT hTlaw hD' hE' hlo hhi hbit hA hB using fun k => H (r k) (hr k) (w k)
  exact o1lim_coupling_of_ae p hQ T hT hTlaw D' E' hD' hE' θk θlo θhi hθlo (fun k => ⟨hlo k, hhi k⟩)
    (fun k => cfgAt (r k) (w k)) hbit hA hB

/-- **N4.4 at §N's levels and centres**: `r = 64^(j+σ)`, `w = z + v (j+σ)` along sequences `js`, `zs` of levels
and centres (§N: `o1cfgAt … ((64:ℝ)^(js (φ k)+σ)) (zs (φ k) + G.v (js (φ k)+σ))`). -/
theorem o1lim_coupling (p : Parameters) (hQ : 0 < Q p)
    (cfgAt : ℝ → Space p.d → Distribution p.d → O1Cfg p.d) (R : Set ℝ)
    (hplace : O1LimPlacementInput p cfgAt R) (σ : ℤ) (v : ℤ → Space p.d)
    (js : ℕ → ℤ) (zs : ℕ → Space p.d) (hR : ∀ k, (64 : ℝ) ^ (js k + σ) ∈ R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Dinf Einf : Rule p, Canonical p Dinf ∧ PreStrong p Dinf ∧
      Canonical p Einf ∧ PreStrong p Einf ∧
      ∃ (Ω : Type) (mΩ : MeasurableSpace Ω), letI := mΩ; ∃ P : Measure Ω, IsProbabilityMeasure P ∧
      ∃ (X : ℕ → Ω → Distribution p.d) (g : Ω → Distribution p.d) (Y : Ω → O1Cfg p.d) (θ : ℝ),
        (∀ k, Measurable (X k)) ∧ (∀ k, P.map (X k) = i11Law p) ∧ P.map g = i11Law p ∧ 0 < θ ∧
        ∀ᵐ ω ∂P, (Y ω).A = o1limSmul θ (Dinf (g ω)) ∧ (Y ω).B = Einf (g ω) ∧
          O1CfgConv (fun k => cfgAt ((64 : ℝ) ^ (js (φ k) + σ)) (zs (φ k) + v (js (φ k) + σ)) (X k ω))
            (Y ω) := by
  obtain ⟨φ, hφ, Dinf, Einf, h1, h2, h3, h4, Ω, mΩ, P, hP, X, g, Y, θ, hX, hXl, -, hg, hθ, hae⟩ :=
    o1lim_coupling_at p hQ cfgAt R hplace (fun k => (64 : ℝ) ^ (js k + σ)) hR
      (fun k => zs k + v (js k + σ))
  exact ⟨φ, hφ, Dinf, Einf, h1, h2, h3, h4, Ω, mΩ, P, hP, X, g, Y, θ, hX, hXl, hg, hθ, hae⟩

end PositiveQMetric

#print axioms PositiveQMetric.o1lim_measurable_build
#print axioms PositiveQMetric.o1lim_identify
#print axioms PositiveQMetric.o1lim_ae_of_build
#print axioms PositiveQMetric.o1lim_coupling_of
#print axioms PositiveQMetric.o1lim_coupling_of_ae
#print axioms PositiveQMetric.o1lim_coupling_at
#print axioms PositiveQMetric.o1lim_coupling
