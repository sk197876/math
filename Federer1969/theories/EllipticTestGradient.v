(** Federer (1969), 5.2.3, pp. 534–535: gradients of the
    smooth tests have the actual Hilbert Hom metric and keep
    the compact support of the test. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals topology lra.
From Federer Require Import Hom TensorUP GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts EuclideanHomOperator
  EuclideanDistributionMeasureContext InnerNorm InnerMetric InnerNormTopologyAdapters
  HilbertFormCompactness RealNormUP NormMetric NormClassZeroTopology NormClassOneUP
  NormRegularity NormDifferentialUP NormDifferentialLinear
  NormDifferentialLocalAgreement CurrentMapDifferential
  CurrentMapDifferentialNormContinuity NormFiniteLinearBound
  HomCompositionDeterminant NormOpenDomainLaws NormBoundedLinearTopology EllipticSystemForms.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EllipticTestGradient.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation Gx := (inner_norm_real_norm hX).
Local Notation Gy := (inner_norm_real_norm hY).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation N := (inner_norm hH).
Local Notation hN := (inner_norm_real_norm hH).
Local Notation NT := (real_norm_metric_space Gx).
Local Notation T := (inner_metric_space hX).
Local Notation Nop := (@euclidean_operator_norm R m k).
Local Notation hop := (@euclidean_operator_norm_is_norm R m k).

(** Source for [elliptic_gradient_hilbert_continuous]:
    continuous differentiability in Federer 3.1.1, p. 210,
    gives continuity of the gradient in the Hilbert Hom norm
    used by 5.2.3, p. 534. *)
Lemma elliptic_gradient_hilbert_continuous (U : set X) (theta : X -> Y) :
  norm_class Gx Gy U theta 1%N ->
  norm_class_zero NX N U (@current_map_differential R m k U theta).
Proof.
move=> hf.
have hD := @current_class_one_differential_continuous R m k U theta hf.
pose D := @current_map_differential R m k U theta.
have hBasis := @hom_rank_one_baseP R X Y m k
  (@coordinate_basis R m) (@coordinate_basisP R m)
  (@coordinate_basis R k) (@coordinate_basisP R k).
have [C [hC hBound]] := @norm_finite_linear_bounded R H H Nop N hop hN
  _ _ hBasis (hom_of_linear (linear_id H)).
have hNorm L : N L <= (C + 1) * Nop L.
  have h := hBound L.
  rewrite hom_of_linearE /= in h.
  have hn := real_seminorm_nonnegative hop.1 L.
  nra.
have hPositive : 0 < C + 1 by lra.
move=> a ha; have [hInterior hNear] := hD a ha.
split; first exact: hInterior.
move=> e he.
have heC : 0 < e / (C + 1) by rewrite divr_gt0.
have [d [hd hGrad]] := hNear _ heC.
exists d; split=> // z hz hr.
apply: le_lt_trans (hNorm (D (a + z) - D a)) _.
have hCancel : (C + 1) * (e / (C + 1)) = e.
  by rewrite mulrCA mulfV ?mulr1 // gt_eqF.
rewrite -hCancel ltr_pM2l //; exact: hGrad.
Qed.

(** Source for [elliptic_test_gradient_support]: the derivative
    in the square-integrable test energy in Federer 5.2.3,
    p. 534, vanishes outside the compact support of the test. *)
Lemma elliptic_test_gradient_support (theta : X -> Y) (K : set X) :
  compact [set x : T | K x] ->
  (forall x, ~ K x -> theta x = 0) ->
  forall x, ~ K x -> @current_map_differential R m k setT theta x = 0.
Proof.
move=> hK hTheta x hx.
have hClosed : closed [set x : T | K x] :=
  compact_closed (@metric_hausdorff R T) hK.
have hOpen : @open T (~` K)%classic := closed_openC hClosed.
have hOpenNT : @open NT (~` K)%classic :=
  (@inner_norm_openP R X _ hX (~` K)%classic).1 hOpen.
have hNear : (nbhs (x : NT)) (~` K)%classic.
  by rewrite openE in hOpenNT; exact: hOpenNT x hx.
have [r [hr hBall]] := (@norm_domain_interior_neighbourhood R X NX Gx
  (~` K)%classic x).2 hNear.
apply: current_map_differential_unique.
apply: (@norm_differential_local_agreement R X Y NX NY Gx
  setT setT (fun _ => 0) theta x 0 r)=> //.
- move=> h hh _; symmetry; exact: hTheta (hBall h hh).
- exact: (@norm_differential_constant R X Y NX NY Gx Gy setT x 0
    (@norm_full_domain_interior R X NX x)).
Qed.
End EllipticTestGradient.
