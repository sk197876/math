(** Federer (1969), 4.2.16, pp. 413–414: the closure theorem.  For a
    compact Lipschitz neighbourhood retract K in R^n (4.1.29, p. 386) and
    a nonnegative integer m:
    (1) I_(m,K)(R^n) is F_K closed in N_(m,K)(R^n);
    (2) R_(m+1,K)(R^n) cap {S : M(boundary S) < oo} = I_(m+1,K)(R^n);
    (3) F_(m,K)(R^n) cap {T : M(T) < oo} = R_(m,K)(R^n),
    where F_(m,K) is the class of integral flat chains of 4.1.24, p. 381.

    This file fixes the three assertions as propositions in each degree,
    quantified over all such K, and proves the first paragraph of the
    proof, p. 413: (2) implies (3), and (1) implies (2), because each S in
    R_(m+1,K)(R^n) belongs to the M closure of I_(m+1,K)(R^n) (4.1.24,
    p. 381), so that boundary S belongs to the F_K closure of
    I_(m,K)(R^n).

    The F_K closure in (1) is expressed by approximation: T belongs to it
    if for every epsilon > 0 some Q in I_(m,K)(R^n) has
    F_K(T - Q) < epsilon.  Assertion (1) is stated as the equality
    N_(m,K)(R^n) cap (F_K closure of I_(m,K)(R^n)) = I_(m,K)(R^n); the
    inclusion from right to left uses I_(m,K) in N_(m,K) (4.1.24).

    The later files prove the assertions by induction on m, under the
    statement of 4.2.10, p. 408, in every degree j < m, both in R^n and in
    R^(j+1); [integral_closure_isoperimetric_hypotheses] collects these
    hypotheses. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP RealMetricBackground
  NormMetric NormDifferentialUP InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  SmoothCompactSet CurrentSpaces CurrentBoundary CurrentBoundarySquared
  CurrentBoundarySupport CurrentSupportGeometry CurrentIntegrationCriterion
  CurrentRepresentableLinear CurrentMassSealed CurrentMassBasic
  CurrentMassFiniteAlgebra CurrentFiniteMassRepresentation
  CurrentFiniteMassTriangle CurrentFiniteMassNegation CurrentFlatNorm
  CurrentFlatBoundary CurrentFlatMassComparison NormalCurrentsUP
  RectifiableCurrentApproximationUP IntegralCurrentClassesUP
  RectifiableCurrentBasic RectifiableCurrentAlgebra
  IntegralCurrentInclusions RectifiableImageIntegral LipschitzUP
  LipschitzNeighbourhoodRetractUP BoundaryRectifiabilityIsoperimetric.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IntegralClosureStatements.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation C k := (@current_space R h2 n Full hFull k).
Local Notation M k := (@CurrentMass.value R h2 n k Full hFull).
Local Notation bd k := (@current_boundary R h2 n k Full hFull).
Local Notation spt k := (@current_support R h2 n Full hFull k).
Local Notation F k K := (@current_flat_norm R h2 n k Full hFull K).
Local Notation Normal k K :=
  (@normal_currents_supported_in R h2 n Full hFull k K).
Local Notation Integral k K :=
  (@is_integral_current_supported_in R h2 n Full hFull k K).
Local Notation Rect k K :=
  (@is_rectifiable_current_supported_in R h2 n k Full hFull K).
Local Notation IFlat k K :=
  (@is_integral_flat_current_supported_in R h2 n Full hFull k K).
Local Notation Retract K :=
  (@is_metric_lipschitz_neighbourhood_retract R XT Full
    (smooth_compact_carrier K)).

(** Source for [integral_closure_isoperimetric_hypotheses]: Federer
    4.2.16, pp. 413–414, proof of (1) for m > 0: "apply 4.2.10 to select
    R in I_m(R^n) with boundary R = boundary T" and "Applying 4.2.15 we
    conclude T in I_m(R^n)".  Definition (hypothesis bundle): the
    statement of 4.2.10, p. 408, in every degree j < m, both in R^n and
    in R^(j+1); 4.2.15, pp. 411–413, uses 4.2.10 in degree m - 1 in R^n
    and in R^m, and the induction on m uses the smaller degrees.  In
    degree zero the statement of 4.2.10 is trivial. *)
Definition integral_closure_isoperimetric_hypotheses (m : nat) : Prop :=
  forall j, (j < m)%N ->
    @isoperimetric_4_2_10_statement R h2 n j /\
    @isoperimetric_4_2_10_statement R h2 j.+1 j.

(** Source for [integral_closure_flat_statement]: Federer 4.2.16(1),
    p. 413: "I_{m,K}(R^n) is F_K closed in N_{m,K}(R^n)".  Definition
    (direct formalisation of the assertion in degree m): every T in
    N_(m,K)(R^n) such that F_K(T - Q) < epsilon for some Q in
    I_(m,K)(R^n), for every epsilon > 0, belongs to I_(m,K)(R^n), for
    every compact Lipschitz neighbourhood retract K. *)
Definition integral_closure_flat_statement (m : nat) : Prop :=
  forall K : Index, Retract K -> forall T : C m, Normal m K T ->
  (forall epsilon : R, 0 < epsilon -> exists Q : C m,
    Integral m K Q /\ (F m K (T - Q) < epsilon%:E)%E) ->
  Integral m K T.

(** Source for [integral_closure_boundary_statement]: Federer
    4.2.16(2), p. 413: "R_{m+1,K}(R^n) cap {S: M(boundary S) < oo} =
    I_{m+1,K}(R^n)".  Definition (direct formalisation of the assertion,
    stated as an equivalence for every S). *)
Definition integral_closure_boundary_statement (m : nat) : Prop :=
  forall K : Index, Retract K -> forall S : C m.+1,
    Rect m.+1 K S /\ (M m (bd m S) < +oo)%E <-> Integral m.+1 K S.

(** Source for [integral_closure_mass_statement]: Federer 4.2.16(3),
    p. 413: "F_{m,K}(R^n) cap {T: M(T) < oo} = R_{m,K}(R^n)".  Definition
    (direct formalisation of the assertion, stated as an equivalence for
    every T). *)
Definition integral_closure_mass_statement (m : nat) : Prop :=
  forall K : Index, Retract K -> forall T : C m,
    IFlat m K T /\ (M m T < +oo)%E <-> Rect m K T.

(** Source for [integral_closure_double_boundary]: Federer 4.1.7,
    p. 356, "boundary boundary T = 0", as needed for the normality of
    boundary S in the proof of "(1) implies (2)", 4.2.16, p. 413.
    Supporting lemma: the boundary of a boundary is the zero current,
    which is represented by integration. *)
Lemma integral_closure_double_boundary m (S : C m.+1) :
  @has_representable_current_boundary R h2 n Full hFull m (bd m S).
Proof.
case: m S => [|j] S //=.
rewrite current_boundary_squared; exact: represented_current_zero.
Qed.

(** Source for [integral_closure_boundary_normal]: Federer 4.1.7,
    p. 358, definition of N_(m,K)(U), as used in the proof of "(1)
    implies (2)", 4.2.16, p. 413 ("in case M(boundary S) < oo").
    Supporting lemma: if spt S lies in K and M(boundary S) < oo, then
    boundary S belongs to N_(m,K)(R^n). *)
Lemma integral_closure_boundary_normal m (K : Index) (S : C m.+1) :
  spt m.+1 S `<=` smooth_compact_carrier K ->
  (M m (bd m S) < +oo)%E -> Normal m K (bd m S).
Proof.
move=> hSK hMass.
have hSupport : spt m (bd m S) `<=` smooth_compact_carrier K.
  by move=> x hx; apply: hSK; exact: current_boundary_support_subset hx.
split; last exact: hSupport.
split; last exact: current_support_compact_bound hSupport.
split; first exact: current_finite_mass_representation hMass.
exact: integral_closure_double_boundary.
Qed.

(** Source for [integral_closure_difference_support]: Federer 4.1.7,
    p. 356, support of a linear combination, used for F_K(S - Q) <=
    M(S - Q) in the proof of "(1) implies (2)", 4.2.16, p. 413.
    Supporting lemma: spt(S - Q) lies in K when spt S and spt Q do. *)
Lemma integral_closure_difference_support k (K : Index) (S Q : C k) :
  spt k S `<=` smooth_compact_carrier K ->
  spt k Q `<=` smooth_compact_carrier K ->
  spt k (S - Q) `<=` smooth_compact_carrier K.
Proof.
move=> hS hQ.
have h := current_support_linear_subset (c := -1) hQ hS.
by rewrite scaleN1r addrC in h.
Qed.

(** Source for [integral_closure_boundary_of_flat]: Federer 4.2.16,
    p. 413, first paragraph of the proof: "(1) implies (2), because if
    S in R_{m+1,K}(R^n), then S belongs to the M closure of
    I_{m+1,K}(R^n), hence boundary S belongs to the F_K closure of
    I_{m,K}(R^n), and in case M(boundary S) < oo it follows from (1) that
    boundary S in I_{m,K}(R^n)".  Direct formalisation of this
    implication in each degree; the M closure is 4.1.24, p. 381. *)
Theorem integral_closure_boundary_of_flat m :
  integral_closure_flat_statement m -> integral_closure_boundary_statement m.
Proof.
move=> hFlat K hK S; split; last first.
  move=> hS; split; first exact: hS.1.
  exact: rectifiable_current_finite_mass hS.2.
move=> [hS hMass]; split; first exact: hS.
apply: integral_current_is_rectifiable_supported.
have hSK := rectifiable_current_support hS.
apply: (hFlat K hK); first exact: integral_closure_boundary_normal.
move=> epsilon hEpsilon.
have [Q [hQ hSQ]] := integral_current_mass_dense_in_rectifiable hS hEpsilon.
exists (bd m Q); split; first exact: integral_current_boundary_supported hQ.
rewrite -(linB (hom_linear (@current_boundary R h2 n m Full hFull))).
apply: (le_lt_trans (current_flat_boundary_bound K (S - Q))).
apply: (le_lt_trans _ hSQ); apply: current_flat_norm_le_mass.
apply: integral_closure_difference_support hSK _.
exact: rectifiable_current_support
  (integral_current_is_rectifiable_supported hQ).
Qed.

(** Source for [integral_closure_mass_of_boundary]: Federer 4.2.16,
    p. 413, first paragraph of the proof: "For each m, clearly (2)
    implies (3)".  Direct formalisation; the argument supplied here
    (paraphrase): if T = A + boundary S with A in R_(m,K) and S in
    R_(m+1,K) (4.1.24, p. 381) and M(T) < oo, then M(boundary S) < oo,
    hence S is in I_(m+1,K) by (2) and T is in R_(m,K). *)
Theorem integral_closure_mass_of_boundary m :
  integral_closure_boundary_statement m -> integral_closure_mass_statement m.
Proof.
move=> hBoundary K hK T; split; last first.
  move=> hT; split.
    exact: rectifiable_current_is_integral_flat_supported hT.
  exact: rectifiable_current_finite_mass hT.
move=> [[A [S [hA [hS hT]]]] hMass].
have hAMass := rectifiable_current_finite_mass hA.
have hNegative : (M m (- A) < +oo)%E by rewrite current_finite_mass_negation.
have hDS : bd m S = T - A by rewrite hT addrAC subrr add0r.
have hSMass : (M m (bd m S) < +oo)%E.
  rewrite hDS.
  apply: (le_lt_trans (current_finite_mass_triangle hMass hNegative)).
  exact: lte_add_pinfty hMass hNegative.
have hSI := (hBoundary K hK S).1 (conj hS hSMass).
rewrite hT; exact: rectifiable_current_add hA hSI.2.
Qed.

End IntegralClosureStatements.
