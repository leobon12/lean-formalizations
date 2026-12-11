import ParameterizedWalk.Discrete.WellPosedness

/-!
# Energy minimisers only see the local data (Paper Lemma 2.22, "the kernel") (PW-WP3C)

Two conductance graphs `G`, `G'` are compared on a common piece: a type `L` of *local vertices* with injections
`e : L → V`, `e' : L → V'` and a set `W ⊆ L` such that `G`, `G'` have the same edges touching `W`, with the same
conductances (`LocalIso`). This covers two reference graphs of a tiling (blueprint Setup 1.4(b)) and is symmetric.

For `W₀ ⊆ W`, with boundary `(e '' W₀)ᶜ`, the energy (2.1) splits (`killedEnergy_eq_localEnergy_add`) as a local part,
which depends only on `f ∘ e` and on the common data (`localEnergy`), plus the edges with no endpoint in `e '' W₀`,
which depend only on the boundary values (`farEnergy`). Consequently (`IsKilledMinimizer.comp_eq_of_localIso`) the
minimisers on `G` and `G'` with the same boundary values agree on `L`. This is the first paragraph of the proof of
Paper Lemma 2.22, with the boundary `(e '' W₀)ᶜ` in place of `F ∪ ∂W`.
-/

open Filter Topology Set
open scoped ENNReal NNReal

namespace ParameterizedWalk

open ReflectedWalk

variable {L V V' : Type*}

/-- `G` and `G'` have the same edges touching `W`, with the same conductances (blueprint Lemma 2.22): `e`, `e'` are
injective, conductances between local vertices one of which is in `W` agree, and all neighbours of `W` are local. -/
structure LocalIso (G : ConductanceGraph V) (G' : ConductanceGraph V') (e : L → V) (e' : L → V') (W : Set L) :
    Prop where
  inj : Function.Injective e
  inj' : Function.Injective e'
  c_eq : ∀ l ∈ W, ∀ m, G.c (e l) (e m) = G'.c (e' l) (e' m)
  c_out : ∀ l ∈ W, ∀ v, v ∉ range e → G.c (e l) v = 0
  c_out' : ∀ l ∈ W, ∀ v, v ∉ range e' → G'.c (e' l) v = 0

lemma LocalIso.symm {G : ConductanceGraph V} {G' : ConductanceGraph V'} {e : L → V} {e' : L → V'} {W : Set L}
    (h : LocalIso G G' e e' W) : LocalIso G' G e' e W :=
  ⟨h.inj', h.inj, fun l hl m => (h.c_eq l hl m).symm, h.c_out', h.c_out⟩

lemma LocalIso.mono {G : ConductanceGraph V} {G' : ConductanceGraph V'} {e : L → V} {e' : L → V'} {W W₀ : Set L}
    (h : LocalIso G G' e e' W) (hW : W₀ ⊆ W) : LocalIso G G' e e' W₀ :=
  ⟨h.inj, h.inj', fun l hl m => h.c_eq l (hW hl) m, fun l hl => h.c_out l (hW hl),
    fun l hl => h.c_out' l (hW hl)⟩

/-- The total conductance at a vertex of `W` is the same in both graphs. -/
lemma LocalIso.pi_eq {G : ConductanceGraph V} {G' : ConductanceGraph V'} {e : L → V} {e' : L → V'} {W : Set L}
    (h : LocalIso G G' e e' W) {l : L} (hl : l ∈ W) : G.pi (e l) = G'.pi (e' l) := by
  have h1 : G.pi (e l) = ∑' m, G.c (e l) (e m) :=
    (h.inj.tsum_eq (f := fun v => G.c (e l) v) (fun v hv => by
      by_contra hne
      exact hv (h.c_out l hl v hne))).symm
  have h2 : G'.pi (e' l) = ∑' m, G'.c (e' l) (e' m) :=
    (h.inj'.tsum_eq (f := fun v => G'.c (e' l) v) (fun v hv => by
      by_contra hne
      exact hv (h.c_out' l hl v hne))).symm
  rw [h1, h2]
  exact tsum_congr fun m => h.c_eq l hl m

/-- The part of the energy (2.1) on the edges touching `W₀`, and the killing on `W₀`, as a function of the values on
the local vertices. -/
noncomputable def localEnergy (G : ConductanceGraph V) (e : L → V) (W₀ : Set L) (b : V → ℝ≥0) (g : L → ℝ) : ℝ≥0∞ := by
  classical
  exact (∑' p : L × L, if p.1 ∈ W₀ ∨ p.2 ∈ W₀ then
      ENNReal.ofReal (G.c (e p.1) (e p.2) * (g p.2 - g p.1) ^ 2) else 0) / 2 +
    ∑' l, if l ∈ W₀ then ENNReal.ofReal ((b (e l) : ℝ) * g l ^ 2) else 0

/-- The part of the Dirichlet energy on the edges without an endpoint in `S`. -/
noncomputable def farEnergy (G : ConductanceGraph V) (S : Set V) (f : V → ℝ) : ℝ≥0∞ := by
  classical
  exact (∑' p : V × V, if p.1 ∈ S ∨ p.2 ∈ S then 0 else ENNReal.ofReal (G.gradSq f p)) / 2

lemma farEnergy_congr (G : ConductanceGraph V) (S : Set V) {f g : V → ℝ} (h : ∀ v, v ∉ S → f v = g v) :
    farEnergy G S f = farEnergy G S g := by
  classical
  unfold farEnergy
  congr 1
  refine tsum_congr fun p => ?_
  by_cases hp : p.1 ∈ S ∨ p.2 ∈ S
  · simp [hp]
  · push Not at hp
    simp [hp, ConductanceGraph.gradSq, h _ hp.1, h _ hp.2]

/-- **The splitting of the energy (2.1).** -/
theorem killedEnergy_eq_localEnergy_add {G : ConductanceGraph V} {e : L → V} (hinj : Function.Injective e)
    {W₀ : Set L} (hout : ∀ l ∈ W₀, ∀ v, v ∉ range e → G.c (e l) v = 0) (b : V → ℝ≥0) (f : V → ℝ) :
    killedEnergy G b (e '' W₀)ᶜ f = localEnergy G e W₀ b (f ∘ e) + farEnergy G (e '' W₀) f := by
  classical
  have hmem : ∀ l, e l ∈ e '' W₀ ↔ l ∈ W₀ := fun l => hinj.mem_set_image
  -- the edge sum
  have hedge : (∑' p : V × V, ENNReal.ofReal (G.gradSq f p)) =
      (∑' p : L × L, if p.1 ∈ W₀ ∨ p.2 ∈ W₀ then
        ENNReal.ofReal (G.c (e p.1) (e p.2) * ((f ∘ e) p.2 - (f ∘ e) p.1) ^ 2) else 0) +
      ∑' p : V × V, if p.1 ∈ e '' W₀ ∨ p.2 ∈ e '' W₀ then 0 else ENNReal.ofReal (G.gradSq f p) := by
    have hprod : Function.Injective (Prod.map e e) := hinj.prodMap hinj
    have htouch : (∑' p : L × L, if p.1 ∈ W₀ ∨ p.2 ∈ W₀ then
        ENNReal.ofReal (G.c (e p.1) (e p.2) * ((f ∘ e) p.2 - (f ∘ e) p.1) ^ 2) else 0) =
        ∑' p : V × V, if p.1 ∈ e '' W₀ ∨ p.2 ∈ e '' W₀ then ENNReal.ofReal (G.gradSq f p) else 0 := by
      rw [← hprod.tsum_eq (f := fun p : V × V => if p.1 ∈ e '' W₀ ∨ p.2 ∈ e '' W₀ then
        ENNReal.ofReal (G.gradSq f p) else 0)]
      · refine tsum_congr fun p => ?_
        simp [hmem, ConductanceGraph.gradSq]
      · rintro ⟨v₁, v₂⟩ hp
        have hne : (v₁ ∈ e '' W₀ ∨ v₂ ∈ e '' W₀) ∧ ENNReal.ofReal (G.gradSq f (v₁, v₂)) ≠ 0 := by
          by_contra hcon
          apply hp
          by_cases h1 : v₁ ∈ e '' W₀ ∨ v₂ ∈ e '' W₀
          · have h2 : ENNReal.ofReal (G.gradSq f (v₁, v₂)) = 0 := by
              by_contra h3
              exact hcon ⟨h1, h3⟩
            show (if v₁ ∈ e '' W₀ ∨ v₂ ∈ e '' W₀ then ENNReal.ofReal (G.gradSq f (v₁, v₂)) else 0) = 0
            simp only [h1, h2, ↓reduceIte]
          · show (if v₁ ∈ e '' W₀ ∨ v₂ ∈ e '' W₀ then ENNReal.ofReal (G.gradSq f (v₁, v₂)) else 0) = 0
            simp only [h1, ↓reduceIte]
        obtain ⟨h1, h2⟩ := hne
        have hc : G.c v₁ v₂ ≠ 0 := by
          intro h0
          apply h2
          simp [ConductanceGraph.gradSq, h0]
        have hc' : G.c v₂ v₁ ≠ 0 := by rwa [G.c_symm]
        have hr : v₁ ∈ range e ∧ v₂ ∈ range e := by
          rcases h1 with ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩
          · exact ⟨⟨l, rfl⟩, by
              by_contra hv
              exact hc (hout l hl _ hv)⟩
          · exact ⟨by
              by_contra hv
              exact hc' (hout l hl _ hv), ⟨l, rfl⟩⟩
        obtain ⟨⟨l₁, rfl⟩, ⟨l₂, rfl⟩⟩ := hr
        exact ⟨(l₁, l₂), rfl⟩
    rw [htouch, ← ENNReal.summable.tsum_add ENNReal.summable]
    refine tsum_congr fun p => ?_
    by_cases hp : p.1 ∈ e '' W₀ ∨ p.2 ∈ e '' W₀
    · simp only [hp, ↓reduceIte, add_zero]
    · simp only [hp, ↓reduceIte, zero_add]
  -- the killing sum
  have hkill : killingEnergy b (e '' W₀)ᶜ f =
      ∑' l, if l ∈ W₀ then ENNReal.ofReal ((b (e l) : ℝ) * (f ∘ e) l ^ 2) else 0 := by
    rw [killingEnergy, ← hinj.tsum_eq (f := fun v => ((e '' W₀)ᶜᶜ).indicator
      (fun v => ENNReal.ofReal ((b v : ℝ) * f v ^ 2)) v)]
    · refine tsum_congr fun l => ?_
      by_cases hl : l ∈ W₀
      · have : e l ∈ ((e '' W₀)ᶜᶜ) := by
          rw [compl_compl]
          exact (hmem l).2 hl
        rw [indicator_of_mem this]
        simp only [hl, ↓reduceIte, Function.comp_apply]
      · have : e l ∉ ((e '' W₀)ᶜᶜ) := by
          rw [compl_compl, hmem]
          exact hl
        rw [indicator_of_notMem this]
        simp only [hl, ↓reduceIte]
    · intro v hv
      have hv' : v ∈ ((e '' W₀)ᶜᶜ) := by
        by_contra hcon
        exact hv (indicator_of_notMem hcon _)
      rw [compl_compl] at hv'
      obtain ⟨l, -, rfl⟩ := hv'
      exact ⟨l, rfl⟩
  rw [killedEnergy, dirichletEnergy, hedge, hkill, localEnergy, farEnergy, ENNReal.add_div]
  simp only [Function.comp_apply]
  ring

/-- The local energy is the same in both graphs. -/
lemma LocalIso.localEnergy_eq {G : ConductanceGraph V} {G' : ConductanceGraph V'} {e : L → V} {e' : L → V'}
    {W₀ : Set L} (h : LocalIso G G' e e' W₀) {b : V → ℝ≥0} {b' : V' → ℝ≥0}
    (hb : ∀ l ∈ W₀, b (e l) = b' (e' l)) (g : L → ℝ) :
    localEnergy G e W₀ b g = localEnergy G' e' W₀ b' g := by
  classical
  unfold localEnergy
  have h1 : (∑' p : L × L, if p.1 ∈ W₀ ∨ p.2 ∈ W₀ then
      ENNReal.ofReal (G.c (e p.1) (e p.2) * (g p.2 - g p.1) ^ 2) else 0) =
      ∑' p : L × L, if p.1 ∈ W₀ ∨ p.2 ∈ W₀ then
      ENNReal.ofReal (G'.c (e' p.1) (e' p.2) * (g p.2 - g p.1) ^ 2) else 0 := by
    refine tsum_congr fun p => ?_
    by_cases h1 : p.1 ∈ W₀
    · simp [h1, h.c_eq p.1 h1 p.2]
    · by_cases h2 : p.2 ∈ W₀
      · simp [h2, G.c_symm (e p.1), G'.c_symm (e' p.1), h.c_eq p.2 h2 p.1]
      · simp [h1, h2]
  have h2 : (∑' l, if l ∈ W₀ then ENNReal.ofReal ((b (e l) : ℝ) * g l ^ 2) else 0) =
      ∑' l, if l ∈ W₀ then ENNReal.ofReal ((b' (e' l) : ℝ) * g l ^ 2) else 0 := by
    refine tsum_congr fun l => ?_
    by_cases hl : l ∈ W₀
    · simp [hl, hb l hl]
    · simp [hl]
  rw [h1, h2]

/-- The transplantation of a function: `g ∘ e⁻¹` on `e '' W₀`, the boundary data elsewhere. -/
noncomputable def transplant (e : L → V) (W₀ : Set L) (φ : V → ℝ) (g : L → ℝ) (v : V) : ℝ := by
  classical
  exact if h : ∃ l ∈ W₀, e l = v then g h.choose else φ v

lemma transplant_apply_of_mem {e : L → V} (hinj : Function.Injective e) {W₀ : Set L} (φ : V → ℝ) (g : L → ℝ) {l : L}
    (hl : l ∈ W₀) : transplant e W₀ φ g (e l) = g l := by
  have h : ∃ m ∈ W₀, e m = e l := ⟨l, hl, rfl⟩
  rw [transplant, dite_eq_left_of_eq_true (eq_true h), hinj h.choose_spec.2]

lemma transplant_of_notMem {e : L → V} {W₀ : Set L} (φ : V → ℝ) (g : L → ℝ) {v : V} (hv : v ∉ e '' W₀) :
    transplant e W₀ φ g v = φ v := by
  have h : ¬ ∃ l ∈ W₀, e l = v := fun ⟨l, hl, hlv⟩ => hv ⟨l, hl, hlv⟩
  rw [transplant, dite_eq_right_of_eq_false (eq_false h)]

/-- **The transplanted minimiser is a minimiser.** -/
theorem IsKilledMinimizer.transplant_of_localIso {G : ConductanceGraph V} {G' : ConductanceGraph V'} {e : L → V}
    {e' : L → V'} {W₀ : Set L} (h : LocalIso G G' e e' W₀) {b : V → ℝ≥0} {b' : V' → ℝ≥0}
    (hb : ∀ l ∈ W₀, b (e l) = b' (e' l)) {φ u : V → ℝ} {φ' : V' → ℝ}
    (hu : IsKilledMinimizer G b (e '' W₀)ᶜ φ u) (hφ' : killedEnergy G' b' (e' '' W₀)ᶜ φ' < ⊤)
    (hφ : ∀ l, l ∉ W₀ → φ (e l) = φ' (e' l)) :
    IsKilledMinimizer G' b' (e' '' W₀)ᶜ φ' (transplant e' W₀ φ' (u ∘ e)) := by
  set u' := transplant e' W₀ φ' (u ∘ e) with hu'
  have hcomp : u' ∘ e' = u ∘ e := by
    funext l
    by_cases hl : l ∈ W₀
    · exact transplant_apply_of_mem h.inj' _ _ hl
    · have h1 : e' l ∉ e' '' W₀ := fun hc => hl (h.inj'.mem_set_image.1 hc)
      have h2 : e l ∉ e '' W₀ := fun hc => hl (h.inj.mem_set_image.1 hc)
      simp only [Function.comp_apply]
      rw [hu', transplant_of_notMem _ _ h1, ← hφ l hl]
      exact (hu.eqOn h2).symm
  have hfar' : ∀ f' : V' → ℝ, EqOn f' φ' (e' '' W₀)ᶜ → farEnergy G' (e' '' W₀) f' = farEnergy G' (e' '' W₀) φ' :=
    fun f' hf' => farEnergy_congr _ _ fun v hv => hf' hv
  have hsplit' := fun f' : V' → ℝ => killedEnergy_eq_localEnergy_add (G := G') h.inj' h.c_out' b' f'
  have hsplit := fun f : V → ℝ => killedEnergy_eq_localEnergy_add (G := G) h.inj h.c_out b f
  have hfartop : farEnergy G' (e' '' W₀) φ' < ⊤ := by
    rw [hsplit'] at hφ'
    exact (ENNReal.add_lt_top.1 hφ').2
  have hu'eq : EqOn u' φ' (e' '' W₀)ᶜ := fun v hv => transplant_of_notMem _ _ hv
  refine ⟨hu'eq, ?_, fun f' hf' => ?_⟩
  · rw [hsplit', hcomp, hfar' u' hu'eq, ← h.localEnergy_eq hb]
    have htop := hu.lt_top
    rw [hsplit] at htop
    exact ENNReal.add_lt_top.2 ⟨(ENNReal.add_lt_top.1 htop).1, hfartop⟩
  · rw [hsplit', hsplit' f', hcomp, hfar' u' hu'eq, hfar' f' hf']
    -- transplant `f'` to `G`
    set f := transplant e W₀ φ (f' ∘ e') with hf
    have hfeq : EqOn f φ (e '' W₀)ᶜ := fun v hv => transplant_of_notMem _ _ hv
    have hfcomp : f ∘ e = f' ∘ e' := by
      funext l
      by_cases hl : l ∈ W₀
      · exact transplant_apply_of_mem h.inj _ _ hl
      · have h1 : e' l ∉ e' '' W₀ := fun hc => hl (h.inj'.mem_set_image.1 hc)
        have h2 : e l ∉ e '' W₀ := fun hc => hl (h.inj.mem_set_image.1 hc)
        simp only [Function.comp_apply]
        rw [hf, transplant_of_notMem _ _ h2, hφ l hl]
        exact (hf' h1).symm
    have hle := hu.le f hfeq
    rw [hsplit, hsplit f, hfcomp, farEnergy_congr G (e '' W₀) (f := f) (g := u)
      (fun v hv => (hfeq hv).trans (hu.eqOn hv).symm)] at hle
    have htop := hu.lt_top
    rw [hsplit] at htop
    have hne : farEnergy G (e '' W₀) u ≠ ⊤ := (ENNReal.add_lt_top.1 htop).2.ne
    have hloc := (ENNReal.add_le_add_iff_right hne).1 hle
    rw [← h.localEnergy_eq hb, ← h.localEnergy_eq hb]
    gcongr

/-- **Paper Lemma 2.22, "the kernel".** The minimisers on `G`, `G'` with boundary `(e '' W₀)ᶜ`, the same killing on `W₀`
and the same boundary values on `L` agree on `L`. -/
theorem IsKilledMinimizer.comp_eq_of_localIso {G : ConductanceGraph V} {G' : ConductanceGraph V'} {e : L → V}
    {e' : L → V'} {W₀ : Set L} (h : LocalIso G G' e e' W₀) (hG' : G'.toSimpleGraph.Connected)
    (hne' : ((e' '' W₀)ᶜ : Set V').Nonempty) {b : V → ℝ≥0} {b' : V' → ℝ≥0} (hb : ∀ l ∈ W₀, b (e l) = b' (e' l))
    {φ u : V → ℝ} {φ' u' : V' → ℝ} (hu : IsKilledMinimizer G b (e '' W₀)ᶜ φ u)
    (hu' : IsKilledMinimizer G' b' (e' '' W₀)ᶜ φ' u') (hφ : ∀ l, l ∉ W₀ → φ (e l) = φ' (e' l)) :
    u ∘ e = u' ∘ e' := by
  have hnotmem : ∀ l, l ∉ W₀ → e' l ∈ ((e' '' W₀)ᶜ : Set V') :=
    fun l hl hc => hl (h.inj'.mem_set_image.1 hc)
  -- `u'` itself serves as the boundary datum on `G'`
  have hu'' : IsKilledMinimizer G' b' (e' '' W₀)ᶜ u' u' :=
    ⟨fun _ _ => rfl, hu'.lt_top, fun f hf => hu'.le f fun v hv => (hf hv).trans (hu'.eqOn hv)⟩
  have ht := IsKilledMinimizer.transplant_of_localIso h hb hu hu'.lt_top
    (φ' := u') fun l hl => (hφ l hl).trans (hu'.eqOn (hnotmem l hl)).symm
  have := IsKilledMinimizer.unique hG' hne' ht hu''
  funext l
  by_cases hl : l ∈ W₀
  · rw [Function.comp_apply, Function.comp_apply, ← this, transplant_apply_of_mem h.inj' _ _ hl,
      Function.comp_apply]
  · have h2 : e l ∉ e '' W₀ := fun hc => hl (h.inj.mem_set_image.1 hc)
    rw [Function.comp_apply, Function.comp_apply, hu.eqOn h2, hu'.eqOn (hnotmem l hl), hφ l hl]

end ParameterizedWalk
