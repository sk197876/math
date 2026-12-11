(** Federer (1969), 4.2.26, p. 427, with 2.5.14, p. 107: the Daniell
    integral ||T||^nu on K(U) is identified with the Radon measure over U
    which it determines.  The file defines that Radon measure for any
    Daniell integral on K(X), X locally compact Hausdorff
    ([compact_daniell_radon_measure]), attaches it to ||T||^nu
    ([nu_weak_variation_measure]) and proves ||T||^nu(U) = M^nu(T) in
    measure form ([federer_4_2_26_variation_measure_total]) and the
    independence of the approximating sequence and of the congruence
    class ([federer_4_2_26_variation_measure_unique]). *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology num_normedtype
  normedtype ereal lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP SmoothCompactSet SmoothCompactNeighbourhoods
  FiniteCoordinates CurrentDomain CurrentDomainGeometry SubtypeCompactHausdorff
  IsotropyGroupTopology CurrentSpaces CurrentSupportGeometry CurrentMassSealed
  CurrentMassBasic CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentMassRepresentation RectifiableCurrentApproximationUP
  RectifiableCurrentBasic IntegralCurrentClassesUP IntegralCurrentInclusions
  IntegralCurrentAlgebra IntegralCurrentNegate NormalCurrentsUP
  FlatChainsModNuSize FlatChainsModNuCongruence FlatChainsModNuMass
  FlatChainsModNuBoundaryApprox FlatChainsModNuWeakVariation
  FlatChainsModNuVariationUnique FlatChainsModNuVariationTotal.
From Federer Require Import MeasureUP RadonMeasureUP MeasureIntegralUP
  FunctionLatticeUP CompactSupportFunctionUP RealIntegralFunctionalUP
  MonotoneDaniellIntegralUP CompactSupportRadonRepresentation
  RadonPositiveCompactUniqueness RadonPositiveCompactOpenContent
  CompactOpenContentUP ExtendedRealBoundsUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CompactDaniellRadon.
Variable R:realType.
Variable X:topologicalType.
Local Notation KX:=(@compactly_supported_continuous_functions R X).

(** Source for [compact_daniell_radon_measure]: Federer 2.5.14, p. 107,
    "there exists a unique Radon measure phi over X such that lambda(f)
    = int f dphi for f in K(X)", used in 4.2.26, p. 427, to regard the
    Daniell integral ||T||^nu as a measure.  Definition: a Radon measure
    representing A on K(X), chosen when one exists (0 otherwise). *)
Definition compact_daniell_radon_measure (A:(X->R)->R):set X->\bar R:=
  xget (fun=>0%E) [set mu:set X->\bar R|is_measure mu/\
    is_radon_measure mu/\is_real_integral_functional mu KX A].

(** Source for [compact_daniell_radon_measureP]: Federer 2.5.14, p. 107,
    the existence assertion; supporting lemma: for a Daniell integral A
    on K(X), X locally compact Hausdorff, the chosen measure is a Radon
    measure representing A. *)
Lemma compact_daniell_radon_measureP (A:(X->R)->R):
  hausdorff_space X->locally_compact [set:X]->
  is_monotone_daniell_integral KX A->
  is_measure (compact_daniell_radon_measure A)/\
  is_radon_measure (compact_daniell_radon_measure A)/\
  is_real_integral_functional (compact_daniell_radon_measure A) KX A.
Proof.
move=>hh hl hA; rewrite /compact_daniell_radon_measure.
have hex:=compact_support_radon_representation hh hl hA.
by have /(xgetPex (fun=>0%E)) hP:=hex; exact: hP.
Qed.

(** Source for [compact_daniell_radon_measure_unique]: Federer 2.5.14,
    p. 107, "unique Radon measure"; supporting lemma: every Radon measure
    representing A on K(X) agrees with the chosen one on every set. *)
Lemma compact_daniell_radon_measure_unique (A:(X->R)->R)
    (mu:set X->\bar R):
  hausdorff_space X->locally_compact [set:X]->
  is_monotone_daniell_integral KX A->
  is_measure mu->is_radon_measure mu->is_real_integral_functional mu KX A->
  forall B,mu B=compact_daniell_radon_measure A B.
Proof.
move=>hh hl hA hm hr hrep.
have [hm' [hr' hrep']]:=compact_daniell_radon_measureP hh hl hA.
apply: (radon_positive_compact_integral_unique hm hm' hr hr' (F:=A)).
  by move=>f [hf _]; exact: hrep.
by move=>f [hf _]; exact: hrep'.
Qed.

(** Source for [compact_daniell_radon_measure_ext]: Federer 2.5.14,
    p. 107: the measure is determined by the values of lambda on K(X).
    Supporting lemma. *)
Lemma compact_daniell_radon_measure_ext (A A':(X->R)->R):
  (forall f,KX f->A f=A' f)->
  compact_daniell_radon_measure A=compact_daniell_radon_measure A'.
Proof.
move=>hAA; rewrite /compact_daniell_radon_measure; congr xget.
apply/seteqP; split=>mu [hm [hr hrep]]; do 2!split=>//.
  by move=>f hf; rewrite -hAA //; exact: hrep.
by move=>f hf; rewrite hAA //; exact: hrep.
Qed.

(** Source for [compact_daniell_radon_measure_total]: Federer 2.5.14,
    p. 107, "phi(V) = sup {lambda(f): f in K(X), 0 <= f <= 1, spt f c V}
    for open V", for V = X.  Supporting lemma. *)
Lemma compact_daniell_radon_measure_total (A:(X->R)->R):
  hausdorff_space X->locally_compact [set:X]->
  is_monotone_daniell_integral KX A->
  is_extended_real_supremum [set c|exists f,
    is_compact_open_test_function [set:X] f/\c=(A f)%:E]
    (compact_daniell_radon_measure A [set:X]).
Proof.
move=>hh hl hA.
have [hm [hr hrep]]:=compact_daniell_radon_measureP hh hl hA.
have hc:=radon_positive_compact_open_content hm hr hl
  (F:=A) (fun f hf=>hrep f hf.1).
exact: hc _ openT.
Qed.

End CompactDaniellRadon.

Section NuVariationMeasure.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable nu:nat.
Local Notation UT:=(current_domain R n U).
Local Notation Index:=(smooth_compact_set hNX U).
Local Notation Int A x:=(norm_domain_interior NX A x).
Local Notation C p:=(@current_space R h2 n U hU p).
Local Notation spt p T:=(@current_support R h2 n U hU p T).
Local Notation reprC p T:=
  (@is_integration_representable_current R h2 n p U hU T).
Local Notation GIF p T:=(@is_integral_flat_current R h2 n U hU p T).
Local Notation IntgIn E p T:=
  (@is_integral_current_supported_in R h2 n U hU p E T).
Local Notation Mnu p T:=(@nu_mass R h2 n U hU nu p T).
Local Notation Cong p T S:=(@nu_congruent R h2 n U hU nu p T S).
Local Notation KU:=(@compactly_supported_continuous_functions R UT).

(** Source for [hh]: Federer 2.5.14, p. 107, "X is a locally compact
    Hausdorff space", for X = U; local abbreviation: U is Hausdorff. *)
Let hh:hausdorff_space UT:=set_type_hausdorff (@metric_hausdorff R XT).
(** Source for [hl]: Federer 2.5.14, p. 107, as for [hh]; local
    abbreviation: U is locally compact. *)
Let hl:locally_compact [set:UT]:=current_domain_locally_compact hU.

(** Source for [nu_weak_variation_measure]: Federer 4.2.26, p. 427, "a
    Daniell integral ||T||^nu", regarded as a measure over U by 2.5.14
    ("we identify lambda with phi").  Definition: the Radon measure of
    the Daniell integral [nu_weak_variation_limit] on K(U). *)
Definition nu_weak_variation_measure m (Rs:nat->C m)
    (hRr:forall i,reprC m (Rs i)):set UT->\bar R:=
  compact_daniell_radon_measure (nu_weak_variation_limit hRr).

(** Source for [nu_weak_variation_daniell]: Federer 4.2.26, p. 427,
    "converges weakly (see 2.5.19) to a Daniell integral ||T||^nu";
    supporting lemma: [federer_4_2_26_weak_variation_limit] with the
    compact C (K c Int C) and the representability of R_(i+1) - R_i
    supplied, as in [nu_weak_variation_limit_eps]. *)
Lemma nu_weak_variation_daniell (K:Index) m (T:C m) (Rs:nat->C m)
    (hRr:forall i,reprC m (Rs i)):
  GIF m T->(forall x,spt m T x->Int (smooth_compact_carrier K) x)->
  nu_approximating_sequence nu K T Rs->(Mnu m T< +oo)%E->
  is_monotone_daniell_integral KU (nu_weak_variation_limit hRr).
Proof.
move=>hT hTK happ hMT.
have [CC hKC]:=@smooth_compact_neighbourhood_exists R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) U hU K.
have hDr i:reprC m (Rs i.+1-Rs i).
  have hI:IntgIn K m (Rs i.+1-Rs i).
    apply: integral_current_add_supported; first exact: happ.1.
    exact: integral_current_negate_supported (happ.1 i).
  exact: (integral_current_normal_supported hI).1.1.1.
by have [hD _]:=federer_4_2_26_weak_variation_limit hKC hRr hDr hT hTK
  happ hMT.
Qed.

(** Source for [federer_4_2_26_variation_measure_total]: Federer 4.2.26,
    p. 427, "a Daniell integral ||T||^nu, ... and satisfies the equations
    ||T||^nu(U) = M^nu(T)", with ||T||^nu identified with its Radon
    measure (2.5.14).  Direct formalisation: [nu_weak_variation_measure]
    is a Radon measure over U representing ||T||^nu on K(U), and its
    value on U is M^nu(T).  Proof detail supplied: by 2.5.14, ||T||^nu(U)
    is the supremum of ||T||^nu(f) over f in K(U), 0 <= f <= 1, which is
    M^nu(T) by [federer_4_2_26_weak_variation_total]. *)
Theorem federer_4_2_26_variation_measure_total (K:Index) m (T:C m)
    (Rs:nat->C m) (hRr:forall i,reprC m (Rs i)):
  GIF m T->(forall x,spt m T x->Int (smooth_compact_carrier K) x)->
  nu_approximating_sequence nu K T Rs->(Mnu m T< +oo)%E->
  is_measure (nu_weak_variation_measure hRr)/\
  is_radon_measure (nu_weak_variation_measure hRr)/\
  is_real_integral_functional (nu_weak_variation_measure hRr) KU
    (nu_weak_variation_limit hRr)/\
  nu_weak_variation_measure hRr [set:UT]=Mnu m T.
Proof.
move=>hT hTK happ hMT.
have hD:=nu_weak_variation_daniell hRr hT hTK happ hMT.
have [hm [hr hrep]]:=compact_daniell_radon_measureP hh hl hD.
do 3!split=>//.
have hsup:=compact_daniell_radon_measure_total hh hl hD.
have [hle [z [hz [hz01 hzT]]]]:=
  federer_4_2_26_weak_variation_total hRr hT hTK happ hMT.
apply/eqP; rewrite eq_le; apply/andP; split.
  apply: (extended_real_supremum_least hsup)=>c [f [[hf [hf01 _]] ->]].
  by apply: hle=>// x; have /andP[]:=hf01 x.
by apply: (extended_real_supremum_upper hsup); exists z; split=>//.
Qed.

(** Source for [federer_4_2_26_variation_measure_unique]: Federer 4.2.26,
    p. 427, "||T||^nu, which is necessarily the same for all such
    approximating sequences, depends only on the congruence class of T
    modulo nu", for the measure ||T||^nu.  Direct formalisation, from
    [federer_4_2_26_weak_variation_unique] and the uniqueness in
    2.5.14. *)
Theorem federer_4_2_26_variation_measure_unique (K K':Index) m (T T':C m)
    (Rs Rs':nat->C m) (hRr:forall i,reprC m (Rs i))
    (hRr':forall i,reprC m (Rs' i)):
  GIF m T->GIF m T'->(forall x,spt m T x->Int (smooth_compact_carrier K) x)->
  (forall x,spt m T' x->Int (smooth_compact_carrier K') x)->
  Cong m T T'->(Mnu m T< +oo)%E->
  nu_approximating_sequence nu K T Rs->nu_approximating_sequence nu K' T' Rs'->
  nu_weak_variation_measure hRr=nu_weak_variation_measure hRr'.
Proof.
move=>hT hT' hTK hTK' hC hMT happ happ'.
apply: compact_daniell_radon_measure_ext=>f hf.
exact: (federer_4_2_26_weak_variation_unique hRr hRr' hT hT' hTK hTK' hC
  hMT happ happ').
Qed.

End NuVariationMeasure.
