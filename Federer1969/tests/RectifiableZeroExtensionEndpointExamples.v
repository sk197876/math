(** Boundary regressions for the zero-degree extension
    of Federer (1969), 4.1.28, pp. 384–385.
    The original 3.2.16 approximate tangent notation
    starts at positive degree. These actual-space
    examples concern the project's zero-tangent extension
    and qualify attempts to extend the complete
    positive-degree characterization to zero. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct EuclideanOneCoordinate CurrentSpaces CurrentDirac
  CurrentMassSealed RectifiableCurrentCharacterisationUP
  UnsignedZeroChartPairObstruction ZeroAmbientCurrentPointData
  DoubleZeroPointNormalised DoubleZeroPointDensityObstruction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

(** Source for [two_positive_points_zero_extension_boundary]:
    two actual distinct positive unit atoms satisfy
    the literal simple-density zero-extension of (4),
    but every unsigned R^0 chart has a
    mass-error gap at least one. The input
    satisfies the original compact-support premise.
    Degree-zero comparison with Federer 4.1.28, pp. 384–385. *)
Example two_positive_points_zero_extension_boundary
    (R : realType) (h2 : (1+1:R)!=0) :
  let U := fun _ : R_n R 1%N => True in
  let hU := fun (x : R_n R 1%N) (_ : True) => norm_full_domain_interior
    (inner_norm (@euclidean_inner_productP R 1%N)) x in
  let T := @dirac_current R h2 1%N U hU (@euclidean_one_embed R 0)+
    @dirac_current R h2 1%N U hU (@euclidean_one_embed R 1) in
  @compact (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R 1%N)))
    (@current_support R h2 1%N U hU 0%N T) /\
  @is_integer_tangent_density_current R h2 1%N 0%N U hU T /\
  ~@is_single_chart_mass_approximable_current R h2 1%N 0%N U hU T.
Proof.
move=> U hU T.
have hDistinct : (@euclidean_one_embed R 0)!=(@euclidean_one_embed R 1).
  apply/eqP=> hEqual.
  have hScalar := congr1 (@euclidean_one_project R) hEqual.
  rewrite !euclidean_one_embedK in hScalar.
  have hFalse : (0:R)!=1 by rewrite eq_sym oner_eq0.
  by rewrite hScalar eqxx in hFalse.
exact: (@distinct_unit_point_pair_not_unsigned_approximable R h2 1%N
  (@euclidean_one_embed R 0) (@euclidean_one_embed R 1) hDistinct).
Qed.

(** Source for [double_positive_point_zero_extension_boundary]:
    the actual multiplicity-two positive Dirac has
    compact support and mass two. It satisfies
    the normalized-orientation zero-extension of (5),
    while literal simple zero-vectors exclude the
    simple-density zero-extension of (4).
    Degree-zero comparison with Federer 4.1.28, pp. 384–385. *)
Example double_positive_point_zero_extension_boundary
    (R : realType) (h2 : (1+1:R)!=0) :
  let X := R_n R 0%N in
  let U := fun _ : X => True in
  let hU := fun (x : X) (_ : True) => norm_full_domain_interior
    (inner_norm (@euclidean_inner_productP R 0%N)) x in
  let P := @dirac_current R h2 0%N U hU 0 in
  @compact (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R 0%N)))
    (@current_support R h2 0%N U hU 0%N ((2:R)*:P)) /\
  @CurrentMass.value R h2 0%N 0%N U hU ((2:R)*:P)=(2:R)%:E /\
  @is_integer_normalised_rectifiable_current R h2 0%N 0%N U hU ((2:R)*:P) /\
  ~@is_integer_tangent_density_current R h2 0%N 0%N U hU ((2:R)*:P).
Proof.
move=> X U hU P.
split; first exact: (@zero_ambient_current_compact R h2 ((2:R)*:P)).
split; first exact: (@double_zero_point_exact_mass R h2).
split; first exact: (@double_zero_point_normalised_zero_extension R h2).
exact: (@double_zero_point_not_integer_zero_extension R h2).
Qed.
