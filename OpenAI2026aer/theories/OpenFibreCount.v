(** OpenAI (2026), Proposition 4.3. The count of
    the restriction to an open subset. *)
From mathcomp Require Import all_boot all_fingroup all_order all_algebra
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
From Federer Require Import NonnegativeSumCountable NonnegativeSumRestriction.
From OpenAI2026aer Require Import DensityCount FibreEntries DensityEntries ConfigurationFibre ListMatching OpenTube.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope ereal_scope.

Section OpenFibreCount.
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

Variable O : set X.
Local Notation Vo := (@allard_local_open_restrict R n m U O V).
Local Notation nuo := (@local_varifold_weight R n m O Vo).
Local Notation W := (@aer_counted_points R n m U V D).
Local Notation Wo := (@aer_counted_points R n m O Vo D).
Local Notation fibre y := ([set x | p x = y] `&` W).
Local Notation count := (@aer_density_count R n m O Vo p D).
Hypotheses (oo : open O) (ou : O `<=` U).

(** Source for [aer_open_fibre_tangent]: blueprint ct:separated,
    after eq:ct:bottom-sup. Taking an open restriction preserves
    the approximate tangent plane at every point of the open set. *)
Lemma aer_open_fibre_tangent (x : X) (T : G) :
  O x -> (partial_function_graph (tangent nuo) x T <->
    partial_function_graph (tangent mu) x T).
Proof.
move=> ox.
have eqn : measure_restrict nuo O = measure_restrict mu O.
  apply: funext=> B; rewrite /measure_restrict.
  apply: allard_local_open_restrict_weight_agree=> y [oy _]; exact oy.
have onorm : @open (real_norm_metric_space GN) O.
  exact: ((continuousP (fun y : real_norm_metric_space GN => (y : X))).1
    (@euclidean_distribution_norm_to_inner R n) _ oo).
rewrite !approximate_tangent_planeE.
by rewrite -(@approximate_tangent_cone_open_restrict R E N GN nuo m O x onorm ox)
  eqn (@approximate_tangent_cone_open_restrict R E N GN mu m O x onorm ox).
Qed.

(** Source for [aer_open_fibre_points]: blueprint ct:separated,
    after eq:ct:bottom-sup. The same projection and the same
    linear map D are used on both domains. *)
Lemma aer_open_fibre_points : Wo = W `&` O.
Proof.
have eqn x (ox : O x) c : partial_function_graph (density nuo) x c <->
    partial_function_graph (density mu) x c.
  apply: (allard_density_local_agreement m oo ox)=> B sub.
  exact: allard_local_open_restrict_weight_agree.
apply/seteqP; split=> x.
- move=> [ox [q [T [qp vx tx jx]]]].
  split=> //; split; first exact (@ou x ox).
  exists q,T; split=> //.
  + exact ((@eqn x ox _).1 vx).
  + exact ((@aer_open_fibre_tangent x T ox).1 tx).
move=> [[_ [q [T [qp vx tx jx]]]] ox].
split=> //; exists q,T; split=> //.
- exact ((@eqn x ox _).2 vx).
exact ((@aer_open_fibre_tangent x T ox).2 tx).
Qed.

(** Source for [aer_open_fibre_count]: blueprint ct:separated,
    before eq:ct:group-budget. The characteristic function of
    the open set selects all copies of each included point. *)
Theorem aer_open_fibre_count (y : X) :
  count y = aer_weighted_count (fibre y) d
    (fun x => if x \in O then 1%R else 0%R).
Proof.
rewrite /aer_density_count aer_open_fibre_points setIA /aer_weighted_count.
transitivity (nonnegative_sum (fibre y `&` O) d).
- apply: nonnegative_sum_ext=> x [[_ [_ [q [T [_ dx _ _]]]]] ox].
  have od := (allard_density_local_agreement m oo ox
    (fun B sub => @allard_local_open_restrict_weight_agree R n m U O V B sub)
    _).2 dx.
  by rewrite ((metric_density_graph _ _ _ _).1 od).1
    ((metric_density_graph _ _ _ _).1 dx).1.
rewrite -nonnegative_sum_restrict.
by apply: nonnegative_sum_ext=> x _; case: ifP=> _; rewrite ?mul1e ?mul0e.
Qed.

(** Source for [aer_open_fibre_entries]: blueprint ct:separated,
    before eq:ct:group-budget. On a finite fibre the count of
    the open restriction is the sum of the indicators. *)
Corollary aer_open_fibre_entries (q : nat) (y : X) (a : 'I_q -> X) :
  aer_fibre_entries (fibre y) d a ->
  count y = (\sum_i (if a i \in O then 1%R else 0%R))%R%:E.
Proof.
move=> en; rewrite aer_open_fibre_count.
apply: (aer_entry_sum en)=> x.
by case: ifP=> _; rewrite ?ler01.
Qed.
End OpenFibreCount.
