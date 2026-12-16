(** MK2, Lemma 6.11, p. 18. Affine change of variables
    transports compact tests and their actual first derivatives. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import TensorUP GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  InnerNorm InnerNormedTopology InnerProductUP HilbertFormCompactness RealNormUP NormMetric Hom
  NormDifferentialUP NormDifferentialChain NormDifferentialLocal NormOpenDomainLaws NormRegularityOperations NormRegularity
  NormAffineDilationDifferentials ContinuousMultilinearSealed EllipticSystemForms EllipticTestExtension
  CurrentMapDifferential EuclideanAffineImageGeometry.
Import Order.TTheory GRing.Theory Num.Theory.
From Giusti2003 Require Import InteriorAffineSystemTest.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletAffineTestTransport.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation E := (inner_metric_space hX).
Local Notation Z j := (@ContinuousMultilinear.space R j X Y NX NY GX GY).
Local Notation ev j := (@ContinuousMultilinear.evaluation R j X Y NX NY GX GY).
Local Notation ZN j := (@ContinuousMultilinear.norm R j X Y NX NY GX GY).
Local Notation hZ j := (@ContinuousMultilinear.laws R j X Y NX NY GX GY).
Local Notation D U phi := (@current_map_differential R m k U phi).
Variables (U W : set E) (b : X) (r : R).
Hypotheses (hr : r != 0) (hW : forall x, W x -> norm_domain_interior NX W x).
Local Notation f x := (b+r*:x).
Local Notation g y := (-(r^-1*:b)+r^-1*:y).
Hypothesis hPass : forall x, W x <-> U (f x).

Theorem mk2_6_11_affine_compact_test (theta : X -> Y) :
  is_elliptic_system_test U theta ->
  is_elliptic_system_test W (fun x => theta (f x)) /\
  (forall x, W x -> D W (fun y => theta (f y)) x = r*:D U theta (f x)).
Proof. exact: giusti_10_35_affine_compact_test. Qed.
End DirichletAffineTestTransport.
