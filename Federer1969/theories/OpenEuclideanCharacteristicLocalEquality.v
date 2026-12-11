(** Federer (1969), 4.1.31, p. 391:
    the local half-box computation uses
    characteristic sets only on the
    original containing open domain.
    Original test zero extension and
    the preceding null-agreement law retain
    every test and its actual values. *)
From mathcomp Require Import boolp all_boot all_order all_algebra
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import MeasureSplit
  Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentSpaces CurrentEvaluation CurrentSupportGeometry
  CurrentOpenRestriction CurrentOpenRestrictionBoundary CurrentDomainTransport
  OpenEuclideanCharacteristicCurrent EuclideanCharacteristicCurrent
  EuclideanFundamentalCurrent CurrentOpenConstantDensity
  EuclideanCharacteristicLocalNullAgreement EuclideanLebesgueDimensions
  MeasureUP MeasureBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [open_euclidean_characteristic_local_null_equal]:
    characteristic sets equal off a
    null set in the original
    open domain determine the same
    actual current there, as used
    for the half-box in 4.1.31,
    p. 391. *)
Theorem open_euclidean_characteristic_local_null_equal
    (R : realType) (h2 : (1+1:R)!=0) n
    (U : set (R_n R n))
    (hU : forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (A B N : set (R_n R n))
    (hA : measure_measurable (@euclidean_lebesgue_measure R n) A)
    (hB : measure_measurable (@euclidean_lebesgue_measure R n) B) :
  @euclidean_lebesgue_measure R n N=0%E ->
  (forall x,U x->~N x->(A x<->B x)) ->
  @open_euclidean_characteristic_current R h2 n U hU A hA=
    @open_euclidean_characteristic_current R h2 n U hU B hB.
Proof.
move=> hNull hAgree; apply: current_values_extensional=> phi.
rewrite /open_euclidean_characteristic_current !current_open_restriction_evaluation.
apply: (@euclidean_characteristic_current_local_null_agreement R h2 n A B U N
  hA hB hNull hAgree).
rewrite current_open_test_extension_support.
by move=> x hx; exact hx.1.
Qed.

(** Source for [open_euclidean_characteristic_local_equal]:
    exact local carrier equality is
    a special case in the
    original computation of 4.1.31,
    p. 391. *)
Theorem open_euclidean_characteristic_local_equal
    (R : realType) (h2 : (1+1:R)!=0) n
    (U : set (R_n R n))
    (hU : forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (A B : set (R_n R n))
    (hA : measure_measurable (@euclidean_lebesgue_measure R n) A)
    (hB : measure_measurable (@euclidean_lebesgue_measure R n) B) :
  (forall x,U x->(A x<->B x)) ->
  @open_euclidean_characteristic_current R h2 n U hU A hA=
    @open_euclidean_characteristic_current R h2 n U hU B hB.
Proof.
move=> hAgree.
apply: (@open_euclidean_characteristic_local_null_equal R h2 n U hU A B set0 hA hB).
- exact: measure_empty (euclidean_lebesgue_is_measure R n).
- by move=> x hx _; exact: hAgree x hx.
Qed.

(** Source for [open_euclidean_characteristic_set_equal]:
    equal original characteristic sets give
    the same current, as used
    to identify the ordered half-box
    product in 4.1.31, p. 391.
    Measurability witnesses carry no additional
    selected data. *)
Theorem open_euclidean_characteristic_set_equal
    (R : realType) (h2 : (1+1:R)!=0) n
    (U : set (R_n R n))
    (hU : forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (A B : set (R_n R n))
    (hA : measure_measurable (@euclidean_lebesgue_measure R n) A)
    (hB : measure_measurable (@euclidean_lebesgue_measure R n) B) :
  A=B ->
  @open_euclidean_characteristic_current R h2 n U hU A hA=
    @open_euclidean_characteristic_current R h2 n U hU B hB.
Proof.
move=> hSet; apply: open_euclidean_characteristic_local_equal=> x hx.
by rewrite hSet.
Qed.

(** Source for [open_euclidean_characteristic_whole_on_domain]:
    a characteristic set containing the
    original domain gives its Euclidean
    current, supporting the transverse factor
    in 4.1.31, p. 391. *)
Theorem open_euclidean_characteristic_whole_on_domain
    (R : realType) (h2 : (1+1:R)!=0) n
    (U : set (R_n R n))
    (hU : forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (A : set (R_n R n))
    (hA : measure_measurable (@euclidean_lebesgue_measure R n) A) :
  U `<=` A ->
  @open_euclidean_characteristic_current R h2 n U hU A hA=
    @euclidean_fundamental_current_open R h2 n U hU.
Proof.
move=> hUA.
pose hWhole := measure_measurable_whole (euclidean_lebesgue_is_measure R n).
have hEqual := @open_euclidean_characteristic_local_equal R h2 n U hU A setT hA hWhole
  (fun x hx=>conj (fun _=>Logic.I) (fun _=>@hUA x hx)).
rewrite hEqual /open_euclidean_characteristic_current euclidean_characteristic_current_whole.
reflexivity.
Qed.

(** Source for [current_domain_transport_open_characteristic]:
    the product domain and literal
    W in 4.1.31, p. 391,
    denote the same original current
    after the proved equality of
    their carrier sets. *)
Theorem current_domain_transport_open_characteristic
    (R : realType) (h2 : (1+1:R)!=0) n
    (U V : set (R_n R n))
    (hU : forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (hV : forall x,V x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) V x)
    (e : U=V) (A : set (R_n R n))
    (hA : measure_measurable (@euclidean_lebesgue_measure R n) A) :
  @current_domain_transport R h2 n U hU V e hV n
    (@open_euclidean_characteristic_current R h2 n U hU A hA)=
    @open_euclidean_characteristic_current R h2 n V hV A hA.
Proof.
subst V.
have hProof : hV=hU := Prop_irrelevance _ _; subst hV.
exact: current_domain_transport_refl.
Qed.
