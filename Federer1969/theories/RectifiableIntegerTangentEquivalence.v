(** Federer (1969), 4.1.28, pp. 384–386:
    the unsigned chart approximation and
    original rectifiable-current conditions are equivalent
    to the integer tangent-density condition
    in positive degree. These supporting
    equivalences keep compact support as
    the printed standing hypothesis. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentSupportGeometry IntegralCurrentClassesUP
  RectifiableCurrentCharacterisationUP RectifiableSingleUnsignedChart
  SingleChartIntegerTangentDensity IntegerTangentSingleUnsignedChart.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section Equivalences.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n m : nat.
Variable U : set (R_n R n).
Hypothesis hU : forall x, U x -> norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Variable T : @current_space R h2 n U hU m.
Hypothesis hM : (0<m)%N.
Hypothesis hCompact : @compact
  (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)))
  (@current_support R h2 n U hU m T).

(** Source for [single_chart_integer_tangent_equivalence]:
    conditions (3) and (4) of
    4.1.28, pp. 385–386, retain
    the exact unsigned source R^m,
    original mass error and partial
    Hausdorff L1 density. *)
Theorem single_chart_integer_tangent_equivalence :
  @is_single_chart_mass_approximable_current R h2 n m U hU T <->
  @is_integer_tangent_density_current R h2 n m U hU T.
Proof.
split.
- exact: (@single_chart_integer_tangent_density R h2 n m U hU T hM hCompact).
- exact: (@integer_tangent_single_unsigned_chart R h2 n m U hU T hCompact hM).
Qed.

(** Source for [rectifiable_integer_tangent_equivalence]:
    conditions (1) and (4) of
    4.1.28, pp. 384–386. Every
    original index and image witness
    is obtained from the preceding
    source-faithful implications. No representation,
    normality or finite-mass premise is added. *)
Theorem rectifiable_integer_tangent_equivalence :
  @is_rectifiable_current R h2 n U hU m T <->
  @is_integer_tangent_density_current R h2 n m U hU T.
Proof.
split.
- move=> hT.
  apply: (@single_chart_integer_tangent_density R h2 n m U hU T hM hCompact).
  exact: (@rectifiable_current_single_unsigned_chart R h2 n m U hU hM T hT).
- exact: (@integer_tangent_density_rectifiable R h2 n m U hU T hCompact).
Qed.
End Equivalences.
