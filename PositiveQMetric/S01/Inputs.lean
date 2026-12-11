import PositiveQMetric.Assembly.Interfaces

/-!
# Inputs of SV-01.21 from later parts of the paper

SV-01.21 assembles Theorem 1.2 (paper text lines 144–170, completion p. 98, lines
5146–5156). Its predecessors are theorems of §§4–13. Each input below is, word for word,
the ASM-0 interface statement (`PositiveQMetric/Assembly/Interfaces.lean`) of the producing
step; the docstring names the producer. They are conditional proof targets, not proved
results. The remaining interfaces are discharged in `S01/Theorem12.lean`: I01 by
`Interfaces.i01_holds` (proved), I02 by `Interfaces.i02_holds` (conditional on its own named
input from SV-02.12), I07 by `Interfaces.i07_holds` and I12 by `Interfaces.i12_holds`
(conditional on their own named inputs).
-/

set_option autoImplicit false
noncomputable section

namespace PositiveQMetric.S01
open Assembly

/-- Producer: SV-04.9–.12 and SV-06 (Proposition 4.4 after the identification of
Proposition 6.2), interface I03, paper lines 1038–1113. -/
def AnnularExponentInput (p : Parameters) : Prop := AnnularExponentStatement p

/-- Producer: SV-04 (Lemma 4.5), interface I04, paper lines 1116–1143. -/
def PointMomentsInput (p : Parameters) : Prop := PointMomentsStatement p

/-- Producer: SV-10.5–.8 (Theorem 10.3), interface I05, paper lines 2020–2070. -/
def BoundedComparisonInput (p : Parameters) : Prop := BoundedComparisonStatement p

/-- Producer: SV-10.9–.13 (Theorem 11.1, items 1–3), interface I06, paper lines 2074–2100. -/
def QuantitativeOutputInput (p : Parameters) : Prop := QuantitativeOutputStatement p

/-- Producer: SV-11.5–.10 (§§12.1–12.2, Proposition 12.3), interface I08, lines 2186–2282. -/
def MetricConstructionInput (p : Parameters) : Prop := MetricConstructionStatement p

/-- Producer: SV-15.1–.6 (Proposition 13.10), interface I09, paper lines 3249–3328. -/
def FieldDeterminationInput (p : Parameters) : Prop := FieldDeterminationStatement p

/-- Producer: SV-12.1–.21 (Propositions 12.11, 12.16, 12.18 and the Borel extension in
Theorem 13.35), interface I10, lines 2410–2457, 2576–2617, 2659–2746, 4597–4620. -/
def ReconstructionInput (p : Parameters) : Prop := ReconstructionStatement p

/-- Producer: SV-18.13–.25 (canonical part of Proposition 13.31), interface I11,
lines 4388–4510. -/
def CanonicalRigidityInput (p : Parameters) : Prop := CanonicalRigidityStatement p

/-- Producer: SV-19 (Lemma 13.34 with positivity/finiteness from §12), interface I13,
lines 4555–4573. -/
def ReferenceLawInput (p : Parameters) : Prop := ReferenceLawStatement p

/-- Producer: SV-19.9–.12 (Theorem 13.35, with Lemma 13.32), interface I14,
lines 4575–4620. -/
def NormalizationInput (p : Parameters) : Prop := NormalizationStatement p

/-- Producer: SV-21.4–.19 (Theorem 13.46), interface I15, lines 5041–5143. -/
def StrongRigidityInput (p : Parameters) : Prop := StrongRigidityStatement p

/-- Producer: SV-11.4, SV-11.14–.17, SV-12.5 (Lemma 12.2, Proposition 12.7,
Corollary 12.12), interface I16, lines 2206–2220, 2332–2353, 2448–2457. -/
def GeometryInput (p : Parameters) : Prop := GeometryStatement p

end PositiveQMetric.S01
