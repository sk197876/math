(** Federer (1969), 4.2.9, p. 407: "tau_a(dT) is expressible as finite
    sum of polyhedral chains, each with support contained in
    xi(B) ~ W''_(n-m) for some xi in Xi".  Formal reading: if the
    support of a (integral) polyhedral chain T (4.1.22, p. 379) lies in
    a finite union E_1 u ... u E_N of polytopes, each a finite
    intersection of closed halfspaces, then T is a finite signed sum of
    the restrictions of T to intersections of the E_j (4.1.7, p. 356),
    by the identity
      T|(A u E) = T|A + T|E - (T|A)|E,
    and each of these restrictions is a (integral) polyhedral chain
    whose simplexes lie in one E_j (4.1.32, p. 393).  Hence every
    predicate closed under addition and negation (for integral chains),
    or under real linear combinations (for real chains), which holds for
    the oriented simplexes with convex hull in some E_j, holds for T.
    The restriction is taken as a total function of T and the set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct SmoothCompactSet
  TopologicalGroupUP GeneratedAdditiveSubgroupUP GeneratedLinearSubspaceUP
  CurrentDomain CurrentSpaces CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentMeasurableRestriction
  CurrentMeasurableRestrictionWhole CurrentMeasurableRestrictionIntersection
  CurrentMeasurableRestrictionSupport CurrentSlicesUP
  PolyhedralCurrentAlgebra PolyhedralCurrentGenerators
  PolyhedralFiniteHalfspaces FiniteHalfspaceCurrentRestriction
  DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP MeasureUP MeasureSplit
  MeasureFiniteClosure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DeformationRestriction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X (inner_norm (@euclidean_inner_productP R n))
    x).
Local Notation FT := (current_domain R n Full).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation rep T :=
  (@is_integration_representable_current R h2 n m Full hFull T).
Local Notation mu T hT := (@NormalisedCurrent.measure R h2 n m Full hFull T hT).
Local Notation hm T hT := (distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m Full hFull T hT))).
Local Notation res T hT A hA :=
  (@current_measurable_restriction R h2 n m Full hFull T hT A hA).
Local Notation Up A := [set z : FT | A (set_val z)].

(** Source for [deformation_restrict]: T restricted to a set A in R^n,
    Federer 4.1.7, p. 356, as a total function: it is 0 when T is not
    representable by integration or A is not ||T|| measurable, cases
    never used; supporting definition for Federer 4.2.9, p. 407. *)
Definition deformation_restrict (T : C) (A : set X) : C :=
  match pselect (rep T) with
  | left hT =>
    match pselect (measure_measurable (mu T hT) (Up A)) with
    | left hA => res T hT (Up A) hA
    | right _ => 0
    end
  | right _ => 0
  end.

(** Source for [deformation_restrictE]: the value of
    [deformation_restrict] for representable T and ||T|| measurable A,
    Federer 4.1.7, p. 356; supporting lemma for Federer 4.2.9, p. 407. *)
Lemma deformation_restrictE (T : C) (A : set X) (hT : rep T)
    (hA : measure_measurable (mu T hT) (Up A)) :
  deformation_restrict T A = res T hT (Up A) hA.
Proof.
rewrite /deformation_restrict; case: pselect=> [hT'|/(_ hT) []].
have e := Prop_irrelevance hT' hT; subst hT'.
case: pselect=> [hA'|/(_ hA) []].
by rewrite (Prop_irrelevance hA' hA).
Qed.

(** Source for [deformation_restrict_empty]: T restricted to the empty
    set is 0, by the complementary restrictions to the empty set and to
    R^n (4.1.7, p. 356); supporting lemma for Federer 4.2.9, p. 407. *)
Lemma deformation_restrict_empty (T : C) : deformation_restrict T set0 = 0.
Proof.
rewrite /deformation_restrict; case: pselect=> [hT|//].
case: pselect=> [hA|//].
have hW := measure_measurable_whole (hm T hT).
have hC : forall z : FT, Up set0 z <-> ~ setT z.
  by move=> z; split=> [[]|/(_ I) []].
have e := @current_measurable_restriction_complement_pair R h2 n m Full hFull
  T hT (Up set0) setT hA hW hC.
rewrite current_measurable_restriction_whole in e.
by apply: (addIr T); rewrite add0r -e.
Qed.

(** Source for [deformation_restrict_full]: T restricted to a ||T||
    measurable set containing spt T is T (4.1.7, p. 356); supporting
    lemma for Federer 4.2.9, p. 407. *)
Lemma deformation_restrict_full (T : C) (A : set X) (hT : rep T) :
  measure_measurable (mu T hT) (Up A) ->
  @current_support R h2 n Full hFull m T `<=` A ->
  deformation_restrict T A = T.
Proof.
move=> hA hS; rewrite (deformation_restrictE hA).
by apply: current_measurable_restriction_support_full=> z hz; exact: hS.
Qed.

(** Source for [deformation_restrict_union]: the identity
      T|(A u E) = T|A + T|E - (T|A)|E
    for ||T|| measurable A and E, from the complementary restrictions to
    A and R^n ~ A and the intersection rule (T|A)|E = T|(A n E) of
    4.1.7, p. 356; supporting lemma for the finite sum of Federer 4.2.9,
    p. 407. *)
Lemma deformation_restrict_union (T : C) (A E : set X) (hT : rep T) :
  measure_measurable (mu T hT) (Up A) ->
  measure_measurable (mu T hT) (Up E) ->
  deformation_restrict T (A `|` E) =
    deformation_restrict T A + deformation_restrict T E -
    deformation_restrict (deformation_restrict T A) E.
Proof.
move=> hA hE.
have hM := hm T hT.
have hAE : measure_measurable (mu T hT) (Up (A `|` E)).
  exact: (measure_measurable_union hM hA hE).
have hNA : measure_measurable (mu T hT) (~` Up A).
  exact: measure_measurable_complement hA.
have hSA := @current_measurable_restriction_representable R h2 n m Full hFull
  T hT (Up A) hA.
have hSE := @current_measurable_restriction_representable R h2 n m Full hFull
  T hT (Up E) hE.
have hSU := @current_measurable_restriction_representable R h2 n m Full hFull
  T hT (Up (A `|` E)) hAE.
have hUp (F G : set FT) (hF : measure_measurable (mu T hT) F)
    (hS : rep (res T hT F hF)) :
    measure_measurable (mu T hT) G -> measure_measurable (mu _ hS) G.
  exact: (@current_measurable_restriction_set_measurable R h2 n m Full hFull
    T hT F hF hS G).
have hCap (F G : set FT) (hF : measure_measurable (mu T hT) F)
    (hS : rep (res T hT F hF)) (hG : measure_measurable (mu T hT) G) :
    res _ hS G (hUp F G hF hS hG) =
      res T hT (F `&` G) (measure_measurable_intersection hM hF hG).
  exact: (@current_measurable_restriction_intersection R h2 n m Full hFull
    T hT F hF hS G hG (hUp F G hF hS hG)
    (measure_measurable_intersection hM hF hG)).
have hCong (F G : set FT) (hF : measure_measurable (mu T hT) F)
    (hG : measure_measurable (mu T hT) G) : F = G ->
    res T hT F hF = res T hT G hG.
  exact: (@current_measurable_restriction_set_congruence R h2 n m Full hFull
    T hT F G hF hG).
have hPart : forall z : FT, Up A z <-> ~ (~` Up A) z.
  by move=> z; split=> [h hn|hnn]; [exact: hn h|exact: contrapT hnn].
have eU := @current_measurable_restriction_complement_pair R h2 n m Full
  hFull _ hSU (Up A) (~` Up A) (hUp _ _ hAE hSU hA) (hUp _ _ hAE hSU hNA)
  hPart.
have eE := @current_measurable_restriction_complement_pair R h2 n m Full
  hFull _ hSE (Up A) (~` Up A) (hUp _ _ hE hSE hA) (hUp _ _ hE hSE hNA)
  hPart.
rewrite (hCap _ _ hAE hSU hA) (hCap _ _ hAE hSU hNA) in eU.
rewrite (hCap _ _ hE hSE hA) (hCap _ _ hE hSE hNA) in eE.
have hNE : measure_measurable (mu T hT) (Up E `&` ~` Up A).
  exact: (measure_measurable_intersection hM hE hNA).
have hEA : measure_measurable (mu T hT) (Up E `&` Up A).
  exact: (measure_measurable_intersection hM hE hA).
rewrite (hCong (Up (A `|` E) `&` Up A) (Up A) _ hA) in eU; last first.
  by apply/seteqP; split=> z; [case|move=> hz; split=> //; left].
rewrite (hCong (Up (A `|` E) `&` ~` Up A) (Up E `&` ~` Up A) _ hNE) in eU;
  last first.
  apply/seteqP; split=> z; last by case=> hz hn; split=> //; right.
  by case=> [[hz|hz] hn]; [case: (hn hz)|split].
rewrite (hCong (Up E `&` ~` Up A) (Up E `&` ~` Up A) _ hNE) in eE;
  last by [].
rewrite (hCong (Up E `&` Up A) (Up E `&` Up A) _ hEA) in eE; last by [].
rewrite (deformation_restrictE hAE) (deformation_restrictE hA).
rewrite (deformation_restrictE hE) (deformation_restrictE (hUp _ _ hA hSA hE)).
rewrite (hCap _ _ hA hSA hE).
rewrite (hCong (Up A `&` Up E) (Up E `&` Up A) _ hEA); last by rewrite setIC.
by rewrite eU eE addrA addrAC addrK.
Qed.
End DeformationRestriction.

Section DeformationPolytopeCover.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X (inner_norm (@euclidean_inner_productP R n))
    x).
Local Notation FT := (current_domain R n Full).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation Index := (smooth_compact_set
  (inner_norm_real_norm (@euclidean_inner_productP R n)) Full).
Local Notation rep T :=
  (@is_integration_representable_current R h2 n m Full hFull T).
Local Notation mu T hT := (@NormalisedCurrent.measure R h2 n m Full hFull T hT).
Local Notation hm T hT := (distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m Full hFull T hT))).
Local Notation Up A := [set z : FT | A (set_val z)].
Local Notation restrict := (@deformation_restrict R h2 n m).
Variable Cls : Index -> C -> Prop.
Hypothesis hClsRep : forall K T, Cls K T -> rep T.
Hypothesis hClsCut : forall q (a : 'I_q -> Hom X R^o) (c : 'I_q -> R) K T,
  Cls K T -> forall hT : rep T,
  Cls (@polyhedral_finite_halfspace_index R n q K a c)
    (@finite_halfspace_current_restriction R h2 n m q Full hFull a c T hT).
Variable P : C -> Prop.
Hypotheses (hP0 : P 0) (hPadd : forall S T, P S -> P T -> P (S + T))
  (hPopp : forall T, P T -> P (- T)).
Variables (I : eqType) (q : nat).
Variables (alpha : I -> 'I_q -> Hom X R^o) (gamma : I -> 'I_q -> R).
Local Notation E i := (@polyhedral_finite_halfspaces R n q (alpha i)
  (gamma i)).
Hypothesis hPiece : forall i K T,
  smooth_compact_carrier K `<=` E i -> Cls K T -> P T.

(** Source for [deformation_polytope_union]: the union of the polytopes
    E_i, i in s, each a finite intersection of closed halfspaces;
    supporting definition for the cells xi(B) of Federer 4.2.9, p. 407
    (4.2.6, p. 404). *)
Definition deformation_polytope_union (s : seq I) : set X :=
  [set x | exists2 i, i \in s & E i x].

(** Source for [deformation_polytope_union_cons]: the union over i :: s
    is E_i u (union over s); supporting lemma for Federer 4.2.9,
    p. 407. *)
Lemma deformation_polytope_union_cons i s :
  deformation_polytope_union (i :: s) =
    E i `|` deformation_polytope_union s.
Proof.
apply/seteqP; split=> x.
  by case=> j; rewrite inE=> /orP [/eqP ->|hj] hx; [left|right; exists j].
case=> [hx|[j hj hx]]; first by exists i; rewrite ?inE ?eqxx.
by exists j; rewrite // inE hj orbT.
Qed.

(** Source for [deformation_polytope_measurable]: a finite union of
    polytopes is ||T|| measurable (closed sets are ||T|| measurable,
    4.1.7, p. 356); supporting lemma for Federer 4.2.9, p. 407. *)
Lemma deformation_polytope_measurable s (T : C) (hT : rep T) :
  measure_measurable (mu T hT) (Up (deformation_polytope_union s)).
Proof.
elim: s=> [|i s IH].
  have -> : Up (deformation_polytope_union [::]) = set0.
    by apply/seteqP; split=> [z [j]|z []]; rewrite in_nil.
  exact: measure_measurable_empty (hm T hT).
have -> : Up (deformation_polytope_union (i :: s)) =
    Up (E i) `|` Up (deformation_polytope_union s).
  rewrite deformation_polytope_union_cons.
  by apply/seteqP; split=> z [hz|hz]; [left|right|left|right].
apply: (measure_measurable_union (hm T hT) _ IH).
exact: (@finite_halfspace_current_restriction_measurable R h2 n m q Full
  hFull (alpha i) (gamma i) T hT).
Qed.

(** Source for [deformation_polytope_restrict]: for T in the class
    with index K, the restriction of T to E_1 u ... u E_N satisfies P,
    by induction on N with the identity
    T|(E_1 u F) = T|E_1 + T|F - (T|E_1)|F, where T|E_1 lies in the
    class with index K n E_1 (4.1.32, p. 393); supporting lemma for
    Federer 4.2.9, p. 407. *)
Lemma deformation_polytope_restrict s :
  forall K T, Cls K T -> P (restrict T (deformation_polytope_union s)).
Proof.
elim: s=> [|i s IH] K T hT.
  have -> : deformation_polytope_union [::] = set0.
    by apply/seteqP; split=> [x [j]|x []]; rewrite in_nil.
  by rewrite deformation_restrict_empty.
have hR := hClsRep hT.
have hEi := @finite_halfspace_current_restriction_measurable R h2 n m q
  Full hFull (alpha i) (gamma i) T hR.
rewrite deformation_polytope_union_cons (deformation_restrict_union hEi
  (deformation_polytope_measurable s hR)).
have hTE : restrict T (E i) = @finite_halfspace_current_restriction R h2 n m
    q Full hFull (alpha i) (gamma i) T hR.
  exact: deformation_restrictE.
have hC := hClsCut (alpha i) (gamma i) hT hR.
rewrite hTE; apply: hPadd; first apply: hPadd.
- by apply: (@hPiece i _ _ _ hC)=> x [].
- exact: IH _ _ hT.
- by apply: hPopp; exact: IH _ _ hC.
Qed.

(** Source for [deformation_polytope_cover]: if T is in the class with
    index K and spt T lies in E_1 u ... u E_N, then P holds for T,
    since T = T|(E_1 u ... u E_N) (4.1.7, p. 356): the finite sum of
    Federer 4.2.9, p. 407 ("tau_a(dT) is expressible as finite sum of
    polyhedral chains, each with support contained in xi(B) ~ W''"). *)
Theorem deformation_polytope_cover s K (T : C) : Cls K T ->
  @current_support R h2 n Full hFull m T `<=` deformation_polytope_union s ->
  P T.
Proof.
move=> hT hS; have hR := hClsRep hT.
rewrite -(deformation_restrict_full (deformation_polytope_measurable s hR)
  hS).
exact: deformation_polytope_restrict hT.
Qed.
End DeformationPolytopeCover.

Section DeformationSpan.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X (inner_norm (@euclidean_inner_productP R n))
    x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation Index := (smooth_compact_set
  (inner_norm_real_norm (@euclidean_inner_productP R n)) Full).
Local Notation Open v := (@open_oriented_simplex_current R h2 n m Full hFull
  v).
Local Notation hull v := (@polyhedral_simplex_vertex_hull R n m v).
Local Notation Integral K :=
  (@integral_polyhedral_current_class R h2 n m Full hFull K).
Local Notation Real K := (@polyhedral_current_subspace R h2 n m Full hFull K).

(** Source for [deformation_integral_span]: a predicate closed under
    addition and negation that holds for 0 and for the oriented
    simplexes with convex hull in K holds on the integral polyhedral
    chains with index K, which form the generated group (4.1.22,
    p. 379); supporting lemma for Federer 4.2.9, p. 407. *)
Lemma deformation_integral_span (K : Index) (P : C -> Prop) :
  P 0 -> (forall S T, P S -> P T -> P (S + T)) ->
  (forall T, P T -> P (- T)) ->
  (forall v, hull v `<=` smooth_compact_carrier K -> P (Open v)) ->
  Integral K `<=` P.
Proof.
move=> h0 hadd hopp hgen.
have hSub : is_subgroup (fun S T : C => S + T) (fun T => - T) 0 P.
  by split; [exact: h0|exact: hadd|exact: hopp].
apply: (generated_additive_subgroup_least
  (@integral_polyhedral_current_class_laws R h2 n m Full hFull K) hSub).
by move=> T [v [hv <-]]; exact: hgen.
Qed.

(** Source for [deformation_real_span]: a predicate closed under real
    linear combinations that holds for the oriented simplexes with
    convex hull in K holds on the real polyhedral chains with index K,
    the real span of the integral ones (4.1.22, p. 379); supporting
    lemma for Federer 4.2.9, p. 407. *)
Lemma deformation_real_span (K : Index) (P : C -> Prop) :
  P 0 -> (forall c S T, P S -> P T -> P (c *: S + T)) ->
  (forall v, hull v `<=` smooth_compact_carrier K -> P (Open v)) ->
  Real K `<=` P.
Proof.
move=> h0 hcomb hgen.
have hadd S T : P S -> P T -> P (S + T).
  by move=> hS hT; have := hcomb 1 S T hS hT; rewrite scale1r.
have hscale c T : P T -> P (c *: T).
  by move=> hT; have := hcomb c T 0 hT h0; rewrite addr0.
have hopp T : P T -> P (- T).
  by move=> hT; rewrite -scaleN1r; exact: hscale.
pose W := @Subspace R C P h0 hadd hscale.
have hInt : Integral K `<=` W := deformation_integral_span h0 hadd hopp hgen.
exact: (@generated_linear_subspace_least R C _ _
  (@polyhedral_current_subspace_laws R h2 n m Full hFull K) W hInt).
Qed.
End DeformationSpan.
