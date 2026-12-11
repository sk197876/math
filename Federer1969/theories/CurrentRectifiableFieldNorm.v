(** This real-coefficient analytic prerequisite is used for
    Federer 4.1.28(4) to (3), pp. 385–386,
    and again for the injective-chart reduction in
    4.1.30, p. 388. It uses no equivalence
    from 4.1.28, no integer multiplicity and no
    normality hypothesis. *)
(** Federer (1969), 4.1.30, p. 387:
    the mass and Euclidean exterior length of
    the original simple tangent field agree almost
    everywhere. This identifies the original summability
    convention without imposing an integer multiplicity. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading ExteriorNorm CurrentCoefficientNorms
  SmoothCompactSet MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureAlmostEquality MeasureIntegralUP MeasureIntegralAlmostEquality
  SummableRealFunctionUP PartialFunctionUP HausdorffMeasure
  CurrentSimpleVectorEuclideanNorm CurrentRectifiableFieldUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section RectifiableFieldNorm.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X := (R_n R n).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation EN := (@exterior_norm R h2 X (@euclidean_inner_product R n)
  (@euclidean_inner_productP R n) m).
Local Notation H := (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m).
Local Notation hH := (@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R n)) m).
Variable U:set X.
Variable K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U.
Variable xi:X->exterior_power X m.
Hypothesis hXi:@is_current_rectifiable_field R h2 n m U K xi.

(** Source for [current_rectifiable_field_norms_almost_equal]: the
    original length in 4.1.30, p. 387,
    is also its mass almost everywhere by
    1.8.1, p. 38. In degree zero
    both norms are the absolute scalar. *)
Theorem current_rectifiable_field_norms_almost_equal:
  measure_almost_everywhere H [set x|VN (xi x)=EN (xi x)].
Proof.
have hAlmost:=(measure_almost_everywhere_on_implication H _ _).1
  (current_rectifiable_field_tangent hXi).
apply:(@measure_almost_everywhere_mono R X H hH _ _ _ hAlmost)=>x hPoint.
change (VN (xi x) = EN (xi x)).
case:(eqVneq (xi x) 0)=>[hZero|hNonzero].
- by rewrite hZero (real_seminorm_zero (@current_vector_mass_real_norm R h2 n m).1)
    exterior_norm_zero.
- apply:(@current_simple_vector_euclidean_norm R h2 n m (xi x))=>hPositive.
  exact:(hPoint hNonzero).1.
Qed.

(** Source for [current_rectifiable_field_euclidean_integral]: the
    finite integral of the original Euclidean
    length in 4.1.30, p. 387, is
    exactly the mass integral of the simple
    field. The proof uses almost equality only. *)
Theorem current_rectifiable_field_euclidean_integral b:
  is_measure_integral H (real_total_integrand (fun x=>VN (xi x))) b%:E->
  is_measure_integral H (real_total_integrand (fun x=>EN (xi x))) b%:E.
Proof.
move=>hIntegral.
have hAlmost:measure_almost_equal H
    (real_total_integrand (fun x=>VN (xi x)))
    (real_total_integrand (fun x=>EN (xi x))).
  apply:(@measure_almost_everywhere_mono R X H hH _ _ _
    current_rectifiable_field_norms_almost_equal)=>x hx.
  change (VN (xi x) = EN (xi x)) in hx.
  exists (VN (xi x))%:E;split;apply/real_total_integrand_graph;first reflexivity.
  by rewrite -hx.
exact:(measure_integral_almost_equal hH hIntegral hAlmost).
Qed.
End RectifiableFieldNorm.
