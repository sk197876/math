(** OpenAI (2026), Lemma 2.9. The Gaussian tests for the
    signed mass, the tilt and the error measure. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology normedtype ring lra.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  NormRegularityBilinear NormDifferentialScalarProduct InnerMetric InnerNorm InnerCauchy
  InnerNormInequalities GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerProductUP InnerProductLaws TraceDefinition TraceCyclic HomInnerCoordinates
  HomInnerTrace OrthonormalFamilies FiniteCoordinates EuclideanHomOperator
  HomSpaceTopology HomNormBound RealMetricBackground.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors.
From OpenAI2026aer Require Import GaussianKernel GaussianDifferentiation GaussianField GaussianTrace.

From OpenAI2026aer Require Import GaussianCutoff.
From Federer Require Import CompactSupportFunctionUP.
From OpenAI2026aer Require Import BundleCut RadiusSquare CompactPatchTest.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports
  numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussianProbes.
Variables (R : realType) (m : nat).
Local Notation V := (R_n R m).
Local Notation B := (@euclidean_inner_product R m).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation hb := (inner_bilinear hB).
Local Notation basis := (@coordinate_basisP R m).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation H := (Hom V V).
Local Notation ON := (@euclidean_operator_norm R m m).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation line := (real_line_metric R).
Local Notation GA := (scalar_absolute_value_norm R).
Variable x : X.
Local Notation probe := (@compactly_supported_continuous_functions R X).
Variable s : R.
Local Notation G := (@aer_gaussian R X x s m).
Local Notation u := (@aer_gaussian_direction R m x s).
Local Notation Y := (@aer_gaussian_field R m x s).

(** Source for [aer_squared_distance_continuous]: blueprint
    lt:new-chart-tail. Use the smooth squared radius. *)
Lemma aer_squared_distance_continuous :
  continuous (fun y : X => ((mdist x y)^+2 : line)).
Proof.
have eqn : (fun y : X => ((mdist x y)^+2 : line)) =
           (fun y : X => (N (y-x)^+2 : line)).
  by apply: funext=> y; rewrite inner_metric_distanceE -opprB inner_normN.
rewrite eqn; move=> y.
exact (@aer_scalar_continuous_at R m setT _ y
  (norm_class_continuous ((aer_radius_square_smooth x).1 0%N)) I).
Qed.

(** Source for [aer_gaussian_kernel_continuous]: blueprint lt:gaussian.
    The kernel is continuous on the whole parameter space. *)
Lemma aer_gaussian_kernel_continuous : continuous (G : X -> line).
Proof.
move=> y; exact (@aer_scalar_continuous_at R m setT G y
  (norm_class_continuous ((aer_gaussian_gradient x s).1 0%N)) I).
Qed.

Variables (K : set X) (f : X -> R).
Hypotheses (ck : compact K) (cf : continuous (f : X -> line))
  (off : forall y, ~ K y -> f y = 0).

(** Source for [aer_local_gaussian_test]: blueprint eq:lt:gaussian-curved.
    Multiplication by f localises the kernel. *)
Lemma aer_local_gaussian_test : probe (aer_local_gaussian x s f).
Proof.
apply: (aer_patch_test ck).
- move=> y; change ((fun z => f z * G z) @ nbhs y --> (f y * G y : R^o)).
  by apply: cvgM; [exact (@cf y) | exact (@aer_gaussian_kernel_continuous y)].
by move=> y ny; rewrite /aer_local_gaussian (off ny) mul0r.
Qed.
(** Source for [aer_gaussian_ratio_continuous]: blueprint
    eq:lt:gaussian-curved, quadratic factor. *)
Lemma aer_gaussian_ratio_continuous :
  continuous (fun y : X => ((mdist x y/s)^+2 : line)).
Proof.
have eqn : (fun y : X => ((mdist x y/s)^+2 : line)) =
           (fun y : X => ((mdist x y)^+2 / s^+2 : line)).
  by apply: funext=> y; rewrite exprMn exprVn.
rewrite eqn; move=> y.
change ((fun z => (mdist x z)^+2 / s^+2) @ nbhs y -->
  ((mdist x y)^+2 / s^+2 : R^o)).
by apply: cvgM; [exact (@aer_squared_distance_continuous y) | exact: cvg_cst].
Qed.

(** Source for [aer_local_rate_test]: blueprint eq:lt:gaussian-curved.
    The same compact set supports the derivative in scale. *)
Lemma aer_local_rate_test : probe (aer_local_rate x s f).
Proof.
apply: (aer_patch_test ck).
- move=> y; rewrite /aer_local_rate /aer_gaussian_rate.
  change ((fun z => f z * (((mdist x z/s)^+2-m%:R)*G z)) @ nbhs y -->
    (f y * (((mdist x y/s)^+2-m%:R)*G y) : R^o)).
  apply: cvgM; first exact (@cf y).
  apply: cvgM; last exact (@aer_gaussian_kernel_continuous y).
  by apply: cvgB; [exact (@aer_gaussian_ratio_continuous y) | exact: cvg_cst].
by move=> y ny; rewrite /aer_local_rate (off ny) mul0r.
Qed.

(** Source for [aer_gaussian_weight_test]: blueprint eq:lt:gaussian-curved.
    Apply also to the majorant of the cut-off derivative. *)
Lemma aer_gaussian_weight_test :
  0 < s -> probe (aer_gaussian_weight x s f).
Proof.
move=> sp; apply: (aer_patch_test ck).
- have eqn : aer_gaussian_weight x s f =
      (fun z => aer_local_gaussian x s f z * (1+(mdist x z/s)^+2)).
    by apply: funext=> z; rewrite /aer_gaussian_weight (aer_gaussian_direction_norm x z sp).
  rewrite eqn; move=> y.
  change ((fun z => aer_local_gaussian x s f z * (1+(mdist x z/s)^+2)) @ nbhs y -->
    (aer_local_gaussian x s f y * (1+(mdist x y/s)^+2) : R^o)).
  apply: cvgM; first exact (aer_local_gaussian_test.1 y).
  by apply: cvgD; [exact: cvg_cst | exact (@aer_gaussian_ratio_continuous y)].
by move=> y ny; rewrite /aer_gaussian_weight /aer_local_gaussian (off ny) !mul0r.
Qed.
End GaussianProbes.
