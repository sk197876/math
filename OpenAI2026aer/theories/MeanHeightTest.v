(** OpenAI (2026), Lemma 2.1(4) and Proposition 8.4.
    A test for the maximum of the squared displacement. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import Hom Bilinear InnerMetric InnerNorm InnerNormInequalities
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerProductUP InnerProductLaws InnerCauchy RealNormUP RealMetricBackground
  NormDifferentialUP NormHigherCurveDerivativeUP NormClassOneUP NormRegularity NormRegularityOperations
  NormDifferentialLinear NormDifferentialArithmetic NormDifferentialDirectional
  NormDifferentialBilinearProduct NormRegularityBilinear NormBoundedBilinearUP
  NormDifferentialScalarProduct NormBoundedLinearTopology ProductInnerDifferential
  ContinuousMultilinearUP ContinuousMultilinearSealed NormClassHigherScalarQuotient
  ScalarCoefficients RealCurveDerivativeUP RealCurvePolynomialDerivatives.
From Federer Require Import NormClassOneActualField DifferentialGradientUP
  NormClassOneRestriction TensorUP.
From OpenAI2026aer Require Import HeightCalculus RadiusSquare.
From Federer Require Import MetricSubsetBackground FiniteCoordinates
  HomInner HomInnerCoordinates.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors
  AllardGrassmann.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import MeanHeightCalculus HeightProduct HeightDerivative
  NormalTrace NearestTube.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MeanHeightTest.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation HomR := (Hom E R^o).
Variable U : set X.
Variable S : set X.
Variable k : R.
Local Notation G := (projection_grassmann R n m).
Local Notation P T := (set_val (T : G) : Hom E E).
Local Notation basis := (@coordinate_basisP R n).
Local Notation IP := (hom_inner hB hB basis).
Local Notation hIP := (hom_inner_productP hB hB basis).
Local Notation Id := (hom_of_linear (linear_id E)).
Local Notation p := (@federer1959_nearest_point R n (closure S)).
Local Notation z := (fun x : X => x-p x).
Hypothesis tube : @aer_nearest_tube R n m S U k.
Variable a : X.
Variables (H L : R).
Local Notation v := (fun x : X => x-a).
Local Notation f := (fun x : X => L*(N (v x))^+2+1).
Local Notation g := (fun x : X => (N (z x))^+2+H).

(** Source for [aer_mean_height_test]: blueprint in:finish,
    eq:in:highermoment. The displacement is taken from the nearest
    point. The radial factor uses ambient distance to a. *)
Definition aer_mean_height_test (x : X) := f x*g x.

(** Source for [aer_mean_height_fields]: blueprint lt:monotonicity,
    item:lt:mon:mean, and in:frequency, after eq:in:heightidentity.
    Compute the trace on every plane, including above the origin. *)
Theorem aer_mean_height_fields :
  exists (F : E -> Hom E E) (D : E -> HomR) (w : E -> E) (Y : E -> Hom E E),
    [ /\ is_norm_class_one_field N N U p F,
      is_norm_class_one_field N abs U aer_mean_height_test D,
      (forall x, U x -> is_differential_gradient B (D x) (w x)),
      is_norm_class_one_field N N U w Y &
      forall x (T : G), U x -> IP (Y x) (P T) =
        2*((1+L*(N (v x))^+2)*IP (Id-F x) (P T) +
          L*g x * m%:R + 4*L*B (z x) (P T (v x))) ].
Proof.
destruct (aer_displacement_field tube) as [F [Z [dp dz eqn]]].
have dv := aer_radial_vector_field a (fun x (ux : U x) =>
  (norm_class_continuous (aer_nearest_class_one tube).1 ux).1).
destruct (aer_square_field dv) as [Q [dq v2]].
destruct (aer_scalar_field_factor L dq) as [R0 [dr scale]].
have df := aer_shift_field 1 dr.
destruct (aer_displacement_square tube) as [A [da zz]].
have dg := aer_shift_field H da.
destruct (aer_scalar_field_product df dg) as [D [dt dtv]].
destruct (aer_scalar_field_factor 2 df) as [J [dj d2]].
destruct (aer_scalar_field_factor (2*L) dg) as [K [dk d2l]].
destruct (aer_product_trace m dj dz) as [Y1 [dy1 tr1]].
destruct (aer_product_trace m dk dv) as [Y2 [dy2 tr2]].
pose w := fun x => (2*f x) *: z x + (2*L*g x) *: v x.
exists F, D, w, (fun x => Y1 x + Y2 x).
split; [exact dp | exact dt | | exact (aer_vector_field_sum dy1 dy2) | ].
- move=> x ux y.
  rewrite (dtv _ _ ux) (scale _ _ ux) (v2 _ _ ux) hom_of_linearE (zz _ _ ux).
  rewrite /w (bilDr (inner_bilinear hB)) !(bilZr (inner_bilinear hB)).
  rewrite (inner_symmetric hB y (z x)) (inner_symmetric hB y (v x)).
  change (L*(2*B (v x) y)*g x + f x*(2*B (z x) y) =
    2*f x*B (z x) y + 2*L*g x*B (v x) y).
  by ring.
move=> x T ux.
rewrite (bilDl (inner_bilinear hIP)) (tr1 _ T ux) (tr2 _ T ux) (eqn _ ux).
rewrite (d2 _ _ ux) (d2l _ _ ux) (scale _ _ ux) (v2 _ _ ux) (zz _ _ ux).
rewrite hom_of_linearE (allard_2_3_3 (projection_grassmannP T)).1.
rewrite (inner_symmetric hB (v x) (P T (z x)))
  (orthogonal_projector_symmetric (projection_grassmannP T)).
by ring.
Qed.

End MeanHeightTest.
