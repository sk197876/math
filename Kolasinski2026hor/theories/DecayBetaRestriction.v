(** Kolasiński, Definition 9.8 and Theorem 9.25. The height excess
    agrees on both sides of the open restriction in 9.2 whenever
    the comparison cylinder lies inside the open set. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric MetricSubsetBackground
  MeasureUP MeasureBasic MeasureRestriction TopologicalBorel MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralGraphEquivalence MeasureBoundGraphEquivalence
  RestrictedIntegralIdentity RestrictedUpperIntegral PartialFunctionUP PartialFunctionBasic PartialZeroExtension ExtendedPositivePower ExtendedRealOrderTopology.
From Federer1959 Require Import ReachDefinition NearestPointDisplacements.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalIntegralDensity
  AllardLocalWeightRegularity AllardLocalVarifoldOpenRestriction AllardCompactnessStatement.
From MK2 Require Import HeightCylinderGeometry DecayExcess.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayBetaRestriction.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variables (U O : set X) (V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R).
Variables (T : projection_grassmann R n m) (a : X) (s : R) (M : set X).
Local Notation C := (@mk2_closed_cylinder R n m T a s s).
Local Notation W := (@allard_local_open_restrict R n m U O V).
Local Notation mu := (local_varifold_weight V).
Local Notation D := (C `&` federer1959_unp M).
Local Notation f := (partial_function_total (fun z : X => extended_positive_power (federer1959_distance M z) 2)).

Theorem mk2_9_25_beta_open_restriction :
  allard_local_varifold V -> open O -> O `<=` U -> C `<=` O ->
  @mk2_9_8_beta R m l O T a s W M = @mk2_9_8_beta R m l U T a s V M.
Proof.
move=> is_V open_O O_U C_O.
have measure_mu := local_varifold_weight_is_measure is_V.
have measured_O := allard_local_weight_borel_measurable is_V (open_borel_set open_O).
have U_D : @mk2_9_8_nearest_cylinder R m l U T a s M = D.
  rewrite /mk2_9_8_nearest_cylinder (setIidr (subset_trans C_O O_U)); reflexivity.
have O_D : @mk2_9_8_nearest_cylinder R m l O T a s M = D.
  rewrite /mk2_9_8_nearest_cylinder (setIidr C_O); reflexivity.
have weight_eq : local_varifold_weight W = measure_restrict mu O.
  by apply: funext=> S; rewrite allard_local_open_restrict_weight /measure_restrict setIC.
rewrite /mk2_9_8_beta O_D U_D weight_eq /measure_subset_upper_integral
  (@restricted_upper_integral_zero_extension R X mu measure_mu O _ measured_O).
congr mk2_9_8_normalised_excess.
apply: measure_upper_integral_graph_equivalent=> z b.
case: (pselect (O z))=> on_O.
- exact: (@partial_function_zero_extension_on X (extended_real_line R) 0%E O
    (partial_function_zero_extension 0%E D f) z b on_O).
have off_D : ~ D z by move=> [Cz _]; exact: on_O (C_O z Cz).
by rewrite (@partial_function_zero_extension_off X (extended_real_line R) 0%E O _ z b on_O)
  (@partial_function_zero_extension_off X (extended_real_line R) 0%E D _ z b off_D).
Qed.

End DecayBetaRestriction.
