(** MK2, proof of Theorem 10.8. The carrier has full weight.
    On the support the density is at least one, so Federer's
    spherical density estimate also makes the missing part
    of the support Hausdorff null. Compact cuts localise the
    proof to the original open domain. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets cardinality
  reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric MetricSubsetBackground
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureSupport RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP
  MetricDensities PartialFunctionUP FiniteUpperDensityHausdorffBound HausdorffMeasure.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalIntegralDensity
  AllardLocalVarifoldRestriction AllardLocalVarifoldOpenRestriction AllardLocalWeightRegularity
  AllardCompactnessStatement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SupportNullRemainder.
Variables (R : realType) (n m : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation H := (@hausdorff_measure R X m).
Variable U : set X.
Local Notation Loc := (@metric_subset R GB (pi @^-1` U)).
Variable V : set Loc -> \bar R.
Local Notation mu := (local_varifold_weight V).
Local Notation S := (measure_support mu `&` U).

Theorem mk2_10_8_support_null_remainder (A : set X) :
  open U -> allard_local_varifold V -> mu (U `\` A) = 0%E ->
  (forall z, S z -> exists c : R, 1 <= c /\ partial_function_graph (metric_density m mu) z c%:E) ->
  measure_almost_included H S A.
Proof.
move=> open_U is_V carrier density.
have measure_mu := allard_local_weight_is_measure is_V.
have measure_H := @hausdorff_measure_is_measure R X m.
have [K [G [compact_K open_G _ cover]]] := @open_set_compact_exhaustion R n U open_U.
pose missing := S `\` A.
have contained : missing `<=` \bigcup_j (missing `&` G j).
  move=> z mz; have [j _ Gz] := cover z mz.1.2.
  by exists j; [exact I | split].
apply: (measure_null_subset measure_H contained).
apply: (measure_null_countable_union measure_H (countableP [set: nat]))=> j _.
have [compact_j K_U] := compact_K j.
have [open_j G_K] := open_G j.
pose W := @allard_local_base_cut R n m U V (K j).
pose nu := varifold_weight W.
have is_W : is_varifold W := allard_local_base_cut_varifold is_V compact_j K_U.
have [measure_nu radon_nu] := allard_3_1 is_W.
have regular_nu : is_borel_regular_measure nu := radon_borel_regular measure_nu radon_nu.
have finite_nu : (nu setT < +oo)%E.
  rewrite /nu /W allard_local_base_cut_weight setTI.
  have compact_value := radon_compact_finite radon_nu compact_j.
  by rewrite /nu /W allard_local_base_cut_weight setIid in compact_value.
have equal_on_G B : B `<=` G j -> nu B = mu B.
  by move=> B_G; apply: local_varifold_weight_base_cut; exact: subset_trans B_G G_K.
have null : nu (missing `&` G j) = 0%E.
  rewrite equal_on_G ?subIsetr //.
  apply: (measure_null_subset measure_mu _ carrier)=> z [[[support_z Uz] off_A] _].
  by split.
have half_positive : 0 < (1/2:R) by rewrite divr_gt0 ?ltr0n.
have above_half z : (missing `&` G j) z -> ((1/2:R)%:E < upper_metric_density m nu z)%E.
  move=> [mz Gz]; have [c [c1 at_c]] := density z mz.1.
  have at_cut := (@allard_density_local_agreement R X m nu mu (G j) z open_j Gz equal_on_G c%:E).2 at_c.
  have upper := ((metric_density_graph _ _ _ _).1 at_cut).1.
  change (((1/2:R)%:E < upper_metric_density m nu z)%E).
  rewrite upper lte_fin; apply: lt_le_trans _ c1.
  by rewrite ltr_pdivrMr ?ltr0n // mul1r ltr1n.
have bound := @finite_upper_density_hausdorff_bound R X m nu (missing `&` G j) (1/2)
  measure_nu regular_nu finite_nu half_positive above_half.
rewrite null mule0 in bound.
apply/le_anti/andP; split; first exact: bound.
exact: measure_nonnegative measure_H _.
Qed.
End SupportNullRemainder.
