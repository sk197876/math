(** OpenAI (2026), Lemma 2.3(3), blueprint lt:jacobian.
    The number N is the sum of the positive integer densities
    over the fibre where the tangential Jacobian is positive. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP NormRegularity NormMetric
  PartialFunctionUP PartialFunctionBasic PartialFunctionSourceRestriction PartialFunctionPrecomposition
  HausdorffMeasure HausdorffClosedCoverAgreement MeasureUP MeasureIntegralUP ExtendedRealOrderTopology MeasureRestriction
  BorelFunctionUP BorelFunctionBasic TopologicalBorel MetricSubsetBackground
  MeasureBasic MeasurePushforward MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure
  MeasureNullModification MeasureSupportUP MeasureSupport MeasureSupportLaws RadonSupport
  RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP NonnegativeSum NonnegativeSumSupport
  MeasureApproximateTangentUP MeasureApproximateJacobian EuclideanLinearJacobian
  MetricDensities RectifiableSetUP MeasureRectifiableSubset EuclideanDistributionMeasureContext
  AdmissibleDeformationRectifiableLocal ClassOneDomainNullImage.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardRectifiableVarifolds
  AllardSetVarifold AllardRectifiableSum AllardRectifiableSeries AllardRectifiableDensity
  AllardRectifiableTangent AllardIntegralDensity AllardLocalVarifoldRestriction
  AllardLocalIntegralCut AllardCompactnessStatement AllardLocalIntegralDensity
  AllardLocalVarifoldOpenRestriction AllardRadialSmoothLocalisation AllardImageVarifoldMaps.
From OpenAI2026aer Require Import CarrierArea LocalArea FibreCount SheetDensity SheetCriticalImage.
From mathcomp Require Import finmap.
From Federer Require Import NonnegativeSumCountable.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope ereal_scope.

Section DensityCount.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space hB).
Local Notation G := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation H := (@hausdorff_measure R X m).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation tangent := (@approximate_tangent_plane R n m).
Local Notation density := (@metric_density R X m).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation cut := (@allard_local_base_cut R n m U V).
Variables (p : X -> X) (D : X -> Hom E E).
Local Notation J x T := (euclidean_linear_jacobian m (hom_comp (D x)
  (set_val (T : G) : Hom E E))).
Local Notation d := (@upper_metric_density R X m mu).

(** Source for [aer_counted_points]: blueprint lt:jacobian,
    the set W in Lemma 2.3. *)
Definition aer_counted_points : set X :=
  [set x | U x /\ exists (q : nat) (T : G),
    [/\ (0 < q)%N, partial_function_graph (density mu) x (q%:R)%:E,
      partial_function_graph (tangent mu) x T & (0 < J x T)%R]].

(** Source for [aer_density_count]: blueprint lt:jacobian,
    definition of N. On W the upper density equals the density. *)
Definition aer_density_count (y : X) :=
  nonnegative_sum ([set x | p x = y] `&` aer_counted_points) d.

(** Source for [aer_counted_value]: blueprint lt:jacobian,
    item:lt:jac:count. *)
Lemma aer_counted_value (x : X) :
  aer_counted_points x -> exists q : nat, (0 < q)%N /\ d x = (q%:R)%:E.
Proof.
move=> [_ [q [T [q0 val _ _]]]]; exists q; split=> //.
exact: ((metric_density_graph _ _ _ _).1 val).1.
Qed.

(** Source for [aer_density_count_integer]: blueprint lt:jacobian,
    item:lt:jac:count. If the count is finite, then the part of
    the fibre lying in W is finite. *)
Theorem aer_density_count_integer (y : X) :
  aer_density_count y < +oo ->
  finite_set ([set x | p x = y] `&` aer_counted_points) /\
  exists q : nat, aer_density_count y = (q%:R)%:E.
Proof.
move=> finite.
pose B := [set x | p x = y] `&` aer_counted_points.
have ge x (bx : B x) : 1 <= d x.
  have [q [q0 val]] := aer_counted_value bx.2.
  by rewrite val lee_fin ler1n.
have fb : finite_set B.
  have sup := @nonnegative_sum_threshold_finite R X B d 1 ltr01 finite.
  have sub : B `<=` [set x | 1 <= d x] := ge.
  by move: sup; rewrite (setIidl sub).
split; first exact fb.
have term x : exists q : nat, B x -> d x = (q%:R)%:E.
  case: (pselect (B x))=> bx; last by exists 0%N.
  by have [q [_ val]] := aer_counted_value bx.2; exists q.
have [q val] := choice term.
exists (\sum_(x <- fset_set B) q x)%N.
have change_d : aer_density_count y =
    nonnegative_sum B (fun x => (q x)%:R%:E).
  exact: (nonnegative_sum_ext val).
rewrite change_d -{1}(fset_setK fb) nonnegative_sum_finite.
- by rewrite sumEFin natr_sum.
by move=> x _; rewrite lee_fin ler0n.
Qed.
End DensityCount.
