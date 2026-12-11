(** Giusti (2003), 10.7 and 10.34–10.35. Normalise
    the pulled-back compact test by the inverse dilation
    so its gradient is the composition with the affine map. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import TensorUP GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  InnerNorm InnerNormedTopology InnerProductUP HilbertFormCompactness RealNormUP NormMetric Hom
  NormDifferentialUP NormDifferentialArithmetic NormDifferentialChain NormDifferentialLocal NormOpenDomainLaws NormRegularityOperations NormRegularity
  NormAffineDilationDifferentials ContinuousMultilinearSealed EllipticSystemForms EllipticTestExtension
  CurrentMapDifferential EuclideanAffineImageGeometry.
From Giusti2003 Require Import InteriorAffineSystemTest.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorNormalizedAffineTest.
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
Local Notation D U phi := (@current_map_differential R m k U phi).
Variables (U W : set E) (b : X) (r : R).
Hypotheses (hr : r != 0) (hW : forall x, W x -> norm_domain_interior NX W x).
Local Notation f x := (b+r*:x).
Local Notation g y := (-(r^-1*:b)+r^-1*:y).
Hypothesis hPass : forall x, W x <-> U (f x).

Theorem giusti_10_35_normalized_affine_compact_test (theta : X -> Y) :
  is_elliptic_system_test U theta ->
  is_elliptic_system_test W (fun x => r^-1*:theta (f x)) /\
  forall x, W x -> D W (fun y => r^-1*:theta (f y)) x = D U theta (f x).
Proof.
move=> hTheta.
have [hPull hGrad] := @giusti_10_35_affine_compact_test R m k U W b r hr hW hPass theta hTheta.
pose phi x := theta (f x).
pose psi x := r^-1*:phi x.
have hPsi : is_elliptic_system_test W psi.
  have [hSmooth [C [hC [hCW hOff]]]] := hPull.
  split.
    move=> j; exact: (@norm_class_scale R X Y NX NY GX GY W phi r^-1 j (hSmooth j)).
  exists C; split; first exact hC.
  split; first exact hCW.
  by move=> x hx; rewrite /psi /phi hOff // scaler0.
split; first exact hPsi.
move=> x hx.
have hPhi := @current_map_differential_actual R m k W phi hPull.1 x hx.
have hPsiD := @norm_differential_scale R X Y NX NY GX GY W phi x (D W phi x) r^-1 hPhi.
by rewrite (@current_map_differential_unique R m k W psi x _ hPsiD)
  hGrad // scalerA mulVf // scale1r.
Qed.
End InteriorNormalizedAffineTest.
