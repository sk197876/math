(** Federer (1969), 5.2.3, pp. 534–535: extend a
    compactly supported test and its gradient by zero before
    comparing with the constant-coefficient bound. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals classical_sets topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanDistributionMeasureContext InnerNormTopologyAdapters InnerMetric InnerNorm HilbertFormCompactness
  NormMetric NormDifferentialUP NormDifferentialLocal
  NormRegularity NormRegularityOperations NormRegularityLocal NormOpenDomainLaws
  NormBoundedLinearTopology CurrentMapDifferential EllipticSystemForms EllipticTestGradient.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ExtendTest.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation NX := (inner_norm hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation T := (inner_metric_space hX).
Variable U : set X.
Variable theta : X -> Y.

(** Source for [elliptic_test_whole_extension]: a test with
    compact support in U, Federer 5.2.3, p. 535, is a whole-space
    test by zero extension, using locality of class in 3.1.11. *)
Lemma elliptic_test_whole_extension :
  is_elliptic_system_test U theta -> is_elliptic_system_test setT theta.
Proof.
move=> [hClass [K [hK [hKU hOff]]]]; split.
  move=> l; apply: norm_class_local_representatives => x _.
  have [hx|hx] := pselect (U x).
  - exists U, theta; repeat split=> //.
  - have hClosed : @closed T K := compact_closed (@metric_hausdorff R T) hK.
    have hOK : @open NT (~` K)%classic :=
      (@inner_norm_openP R X _ hX (~` K)%classic).1 (closed_openC hClosed).
    have hInterior y (hy : ~ K y) : norm_domain_interior NX (~` K)%classic y.
      apply: (norm_domain_interior_neighbourhood GX (~` K)%classic y).2.
      by rewrite openE in hOK; exact: hOK y hy.
    exists (~` K)%classic, (fun _ : X => (0 : Y)).
    split; first by move=> h; exact: hx (hKU x h).
    split; first by [].
    split; first exact: norm_class_constant hInterior.
    by move=> y hy; rewrite hOff.
exists K; repeat split=> //.
Qed.

(** Source for [elliptic_test_restricted_gradient]: the
    whole-space gradient agrees with the original derivative
    in the open set, and vanishes outside, in the comparison
    following the main inequality in Federer 5.2.3, p. 535. *)
Lemma elliptic_test_restricted_gradient :
  is_elliptic_system_test U theta ->
  (forall x, U x ->
    @current_map_differential R m k setT theta x =
    @current_map_differential R m k U theta x) /\
  (forall x, ~ U x -> @current_map_differential R m k setT theta x = 0).
Proof.
move=> hTest.
have hFull := (elliptic_test_whole_extension hTest).1.
case: hTest=> hClass [K [hK [hKU hOff]]]; split.
- move=> x hx; symmetry; apply: current_map_differential_unique.
  apply: (@norm_differential_restrict R X Y NX (inner_norm hY) setT U theta)
    => //.
  + exact: ((norm_class_continuous (hClass 0%N)) x hx).1.
  + exact: (@current_map_differential_actual R m k setT theta hFull x Logic.I).
- move=> x hx; apply: (@elliptic_test_gradient_support R m k theta K hK hOff).
  by move=> h; exact: hx (hKU x h).
Qed.
End ExtendTest.
