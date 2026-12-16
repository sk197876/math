(** OpenAI (2026), Lemmas 2.9 and 2.10. The Gaussian tests
    and their spatial derivatives. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import TensorUP Bilinear Hom RealNormUP NormDifferentialUP
  NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  NormRegularityBilinear NormDifferentialScalarProduct InnerMetric InnerNorm
  InnerNormInequalities GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerProductUP InnerProductLaws.
From Allard Require Import AllardRadialScalarRegularity AllardSliceProfile.
From Federer Require Import SphereIntegralRadialSmooth FlatPolynomialPositiveDifferential
  RealExponentialSealed RealPower CircularTrigonometrySealed.
From OpenAI2026aer Require Import RadiusSquare GaussianKernel GaussianDifferentiation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussianField.
Variable R : realType.
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Variable n : nat.
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation H := (Hom E R^o).
Variable x : X.
Variable s : R.
Local Notation G := (@aer_gaussian R X x s n).
Local Notation j := (fun y : X => y-x).
Local Notation exp := (@RealExponential.exponential R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation c := (real_power (2*pi) (-(n%:R/2)) * (s^+n)^-1).
Local Notation b := (-(2^-1 * (s^+2)^-1)).

(** Source for [aer_gaussian_gradient]: blueprint lt:gaussian and
    eq:lt:height-gaussian. The formula includes the centre. *)
Theorem aer_gaussian_gradient :
  norm_class_all_orders GN GA setT G /\
  exists L : E -> H, is_norm_class_one_field N abs setT G L /\
    forall y v, L y v = -(G y * B (j y) v)/s^+2.
Proof.
have se : allard_slice_smooth exp exp.
  by split; [exact: (exponential_norm_class R) | exact: real_exponential_coefficient_differential].
have sf : allard_slice_smooth (fun t => c*exp t) (fun t => c*exp t).
  apply: (allard_slice_smooth_ext (allard_slice_smooth_comp se
    (allard_slice_smooth_affine c 0))); by move=> t; rewrite ?addr0.
have eqn : G = (fun y : X => c*exp (b*N (j y)^+2)).
  apply: funext=> y.
  by rewrite aer_gaussian_laplace inner_metric_distanceE -opprB inner_normN mulNr.
have [cg [L [dl rule]]] := aer_radius_cutoff x b sf.
rewrite eqn; split=> //.
exists L; split=> // y v.
have cb : 2*b = -((s^+2)^-1) by rewrite mulrN mulrA divff ?pnatr_eq0 // mul1r.
by rewrite rule (mulrCA 2 _ b) cb; ring.
Qed.
(** Source for [aer_gaussian_direction]: blueprint lt:gaussian.
    The displacement is measured in units of s. *)
Definition aer_gaussian_direction (y : X) := s^-1 *: j y.

(** Source for [aer_gaussian_field]: blueprint lt:gaussian,
    horizontal field used in both first variation tests. *)
Definition aer_gaussian_field (y : X) := G y *: j y.

Local Notation u := aer_gaussian_direction.

(** Source for [aer_gaussian_field_derivative]: blueprint lt:gaussian,
    first display of the proof. *)
Theorem aer_gaussian_field_derivative :
  norm_class_all_orders GN GN setT aer_gaussian_field /\
  exists L : E -> Hom E E,
    is_norm_class_one_field N N setT aer_gaussian_field L /\
    forall y v, L y v = G y *: (v - B (u y) v *: u y).
Proof.
have [cg [dg [fg rule]]] := aer_gaussian_gradient.
have [cj dj] := aer_displacement_smooth x.
have cf k := norm_class_scalar_product (cg k) (cj k).
split; first exact cf.
have [L dl] := (@norm_class_firstP R E E N N GN GN setT _).1 (cf 1%N).
exists L; split=> // y v.
have prod := norm_differential_scalar_product GN GN
  (norm_class_one_differential fg (a:=y) I) (dj y).
rewrite (norm_differential_unique GN GN (norm_class_one_differential dl I) prod).
change (dg y v *: j y + G y *: v = G y *: (v - B (u y) v *: u y)).
rewrite rule /aer_gaussian_direction (bilZl (inner_bilinear hB))
  [RHS]scalerBr !scalerA addrC -scaleNr.
congr (_ + _ *: _).
change (-(G y * B (j y) v)/s^+2 = -(G y * (s^-1 * B (j y) v)/s)).
by rewrite -exprVn expr2; ring.
Qed.

(** Source for [aer_gaussian_direction_norm]: blueprint
    eq:lt:gaussian-curved, comparison of the two forms of the radius. *)
Lemma aer_gaussian_direction_norm (y : X) :
  0 < s -> N (u y) = mdist x y / s.
Proof.
move=> sp.
by rewrite /aer_gaussian_direction inner_normZ gtr0_norm ?invr_gt0 //
  inner_metric_distanceE -opprB inner_normN mulrC.
Qed.
End GaussianField.
