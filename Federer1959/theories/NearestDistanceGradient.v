(** Federer (1959), 4.8(5), pp. 434 and 437.
    Off the closed set, take the positive square root of the squared
    distance. The unit outward displacement represents its differential. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP RealNormUP InnerNorm InnerNormInequalities HilbertFormCompactness InnerMetric InnerNearestUP
  NormDifferentialUP NormDifferentialChain NormDifferentialLocal
  ScalarSquareRootDifferential ScalarCoefficientLinearAlgebra NormHigherCurveDerivativeUP.
From Federer1959 Require Import NearestPointDisplacements ReachDefinition NearestPointContinuity
  DistanceLipschitz.
From Federer1959 Require Import NearestDistanceSquareDifferential.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DistanceGradient.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation NX := (inner_norm_real_norm hP).
Local Notation S := (fun t : R^o=>`|t|).
Local Notation NS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hP).
Local Notation npp := (@federer1959_nearest_point R n).
Local Notation unp := (@federer1959_unp R n).
Local Notation d A x := (fine (@federer1959_distance R n A x)).
Local Notation cov := (@federer1959_distance_gradient_covector R n).

Definition federer1959_distance_gradient (A : set E) (x : E) : X :=
  (d A x)^-1*:(x-npp A x).

Lemma federer1959_distance_fine_nonnegative (A : set E) (x : E) : 0<=d A x.
Proof.
apply: fine_ge0.
apply: le_ereal_inf_tmp=> _ [a ha <-].
by rewrite lee_fin inner_norm_nonnegative.
Qed.

Lemma federer1959_distance_gradient_norm (A : set E) (x : E) :
  unp A x -> 0<d A x -> N (federer1959_distance_gradient A x) = 1.
Proof.
move=> hx hd.
have hNear := (federer1959_nearest_point_specification hx).1.
have hEq := (@federer1959_distance_nearest R n A x (npp A x)
  (inner_nearest_member_law hNear)).2 hNear.
have he : N (x-npp A x)=d A x by rewrite hEq.
rewrite /federer1959_distance_gradient (real_seminorm_scale NX.1) he.
have hInv : 0<(d A x)^-1 by rewrite invr_gt0.
by rewrite (ger0_norm (ltW hInv)) mulVf ?gt_eqF.
Qed.

Theorem federer1959_4_8_5_distance_differential (A : set E) (x : E) :
  closed A -> A !=set0 -> norm_domain_interior N (unp A) x -> 0<d A x ->
  has_norm_differential N S [set z | unp A z /\ 0<d A z] (fun z=>d A z) x
    (cov (federer1959_distance_gradient A x)).
Proof.
move=> hC hA hInt hPos.
pose L := 2*:cov (x-npp A x).
pose F z := (d A z)^+2.
pose J := @scalar_coefficient_linear_map R R^o (2*d A x)^-1.
have hSqr := @federer1959_4_8_5_distance_square_differential R n A x hC hA hInt.
have hSqrt := @scalar_square_root_differential R (F x) (exprn_gt0 _ hPos).
rewrite /F sqrtr_sqr (ger0_norm (ltW hPos)) in hSqrt.
have hD := @norm_differential_chain R X R^o R^o N S S NX NS NS
  (unp A) (fun t=>0<t) F Num.sqrt x L J hSqr hSqrt.
have hDomain : (fun z => unp A z /\ 0<F z) = [set z | unp A z /\ 0<d A z].
  apply: funext=> z; apply: propext; split=> [[hz hZ]|[hz hZ]]; split=> //.
  - rewrite lt_neqAle federer1959_distance_fine_nonnegative andbT.
    apply/eqP=> he; by move: hZ; rewrite /F -he expr0n // ltxx.
  - exact: exprn_gt0 _ hZ.
rewrite hDomain in hD.
have hL : hom_comp J L = cov (federer1959_distance_gradient A x).
  apply: hom_ext=> u.
  rewrite hom_compE /L hom_scaleE !federer1959_distance_gradient_covectorE
    /federer1959_distance_gradient (bilZl (inner_bilinear hP)).
  change (2*P (x-npp A x) u*(2*d A x)^-1 = (d A x)^-1*P (x-npp A x) u).
  by field; rewrite ?pnatr_eq0 ?gt_eqF.
rewrite hL in hD.
apply: (norm_differential_domain_agreement NX _ hD)=> z [_ hz].
by rewrite /F sqrtr_sqr (ger0_norm (ltW hz)).
Qed.
End DistanceGradient.
