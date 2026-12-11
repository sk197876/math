(** Federer (1969), 4.1.31(1), p. 389:
    the continuous orienting field is measurable
    for the original Hausdorff measure. Its
    auxiliary zero extension preserves every original
    value and has unit mass on B.
    The extension is an existence witness,
    not the definition of an orientation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient RealNormUP NormMetric
  InnerNorm InnerMetric InnerOwnNormTopology HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading
  CurrentCoefficientNorms CurrentSimpleVectorEuclideanNorm
  EuclideanSubmanifoldUP SubmanifoldBorel SubmanifoldOrientationUP
  HausdorffMeasure HausdorffClosedCoverAgreement TopologicalBorel
  BorelRegularMeasureUP MeasureUP MeasureAlmostBasic
  PartialFunctionBasic PartialFunctionPreimages MeasurableFunctionUP
  BorelFunctionBasic OpenSubspaceMeasure SubspaceBorelRegularMeasure
  CompactContinuousVectorZeroExtension OpenSubspaceTotalZeroExtension.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [submanifold_orientation_measurable_extension]:
    the measurability used in (H^m restricted
    to B) wedge zeta, 4.1.31(1),
    p. 389. The preceding Borel submanifold
    and relative zero-extension theorems apply
    without closedness or finite global measure. *)
Theorem submanifold_orientation_measurable_extension
    (R : realType) (h2 : (1+1 : R) != 0) n m
    (B : set (R_n R n))
    (zeta : set_type (B : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)) :
  @is_euclidean_submanifold R n m 1 B ->
  @is_submanifold_orienting_field R h2 n m B zeta ->
  exists g : R_n R n -> exterior_power (R_n R n) m,
    (forall b, g (set_val b) = zeta b) /\
    (forall x, ~B x -> g x = 0) /\
    is_measure_measurable_function
      (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m)
      (partial_function_total (fun x =>
        (g x : real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)))) /\
    (forall b : set_type B, @current_vector_mass R h2 n m (g (set_val b)) = 1).
Proof.
move=> hB hZeta.
pose X := R_n R n.
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R n).
pose XT := real_norm_metric_space hNX.
pose V := exterior_power X m.
pose VN := @current_vector_mass R h2 n m.
pose hVN := @current_vector_mass_real_norm R h2 n m.
pose BT := [the topologicalType of set_type (B : set XT)].
pose H := @hausdorff_measure R XT m.
have hH := @hausdorff_measure_is_measure R XT m.
have hBR := @hausdorff_measure_borel_regular R XT m.
have hBorel : @borel_set XT B.
  exact: (inner_own_norm_borel_iff (@euclidean_inner_productP R n) B).1
    (@euclidean_submanifold_borel R n m 1 B hB).
have hMeas : measure_measurable H B :=
  borel_regular_borel_measurable hH hBR hBorel.
pose source := @open_subspace_measure R XT B H.
have hSource := @subspace_image_measure_laws R XT B H hH.
have hSourceRegular := @subspace_borel_regular_measure R XT B H hH hBR.
have hZetaMeas : is_measure_measurable_function source (partial_function_total zeta).
  constructor.
  - rewrite partial_function_total_domain; exact: measure_almost_everywhere_true hSource.
  - move=> O hO; rewrite partial_function_total_preimage.
    have hOpen : @open BT (zeta @^-1` O) :=
      (@continuousP BT (real_norm_metric_space hVN) zeta).1
        (@submanifold_orienting_continuous R h2 n m B zeta hZeta) O hO.
    exact: (@borel_regular_open_measurable R BT source hSourceRegular _ hOpen).
pose g := @compact_vector_open_extension R XT B V zeta.
have hOn b : g (set_val b) = zeta b :=
  @compact_vector_open_extension_value R XT B V zeta b.
have hOff x : ~B x -> g x = 0 :=
  @compact_vector_open_extension_outside R XT B V zeta x.
have hGMeas : is_measure_measurable_function H
    (partial_function_total (fun x => (g x : real_norm_metric_space hVN))).
  exact: (@open_subspace_total_zero_extension_measurable R XT B H hH hMeas
    V VN hVN zeta hZetaMeas).
have hMeasures : H = @hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m.
  apply: funext=> A; exact: inner_own_norm_hausdorff.
exists g; split; first exact: hOn.
split; first exact: hOff.
split; first by rewrite -hMeasures.
move=> b; rewrite (hOn b) (@current_simple_vector_euclidean_norm R h2 n m (zeta b)
  (fun _ => submanifold_orienting_simple hZeta b)).
exact: submanifold_orienting_unit hZeta b.
Qed.
