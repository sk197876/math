(** OpenAI (2026), Lemma 2.2, blueprint lt:curvedvariation.
    Stationarity on the support of a local varifold. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  InnerNorm InnerMetric HilbertFormCompactness MetricSubsetBackground InnerProductUP
  HomInner Bilinear NormMetric NormClassOneUP SmoothCompactSet
  EuclideanCellBoxApproximation EuclideanClosedSupportTubeNorm EuclideanDistributionMeasureContext
  MeasureUP MeasureBasic MeasureAlmostBasic MeasureRestriction MeasurePushforward
  MeasureIntegralUP SummableRealFunctionUP MeasureIntegralUniqueness RadonMeasureUP RadonBorelRegularity
  PushforwardMeasurableSets MeasureFamilySupremum MeasureFamilySupremumUP
  ExtendedRealBoundsUP.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds AllardFirstVariation
  AllardFirstVariationFunctional AllardLocalVarifolds AllardLocalFirstVariation
  AllardLocalLimitStationary AllardLocalIntegralAgreement AllardRadialSmoothLocalisation
  AllardWeakTopology.
From MK2 Require Import HeightClassOneStationarity HeightStationaryRestriction.

From Federer Require Import NormDifferentialLocal NormRegularity NormRegularityOperations
  NormBoundedLinearTopology NormRegularityBilinear NormDifferentialDirectional InnerNormTopologyAdapters
  PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition
  MeasureAlmostUP MeasureIntegralAlmostEquality RadonSupport MeasureSupportUP MeasureSupport.
From Allard Require Import AllardRadialTranslation AllardLocalVarifoldSimilarity
  AllardCompactnessStatement.
From OpenAI2026aer Require Import StationaryTests ProjectionMass BorelJacobian.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LocalStationarity.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation XN := (real_norm_metric_space hN).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation support g := (closure [set x : X | g x <> (0 : E)]).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Variable V : set L -> \bar R.
Local Notation ambient := (@allard_local_to_ambient R n k U V).
Local Notation variation := (@allard_local_total_first_variation R n k U V).
Local Notation cut C := (@allard_local_base_cut R n k U V C).
Local Notation test := (@has_simplified_first_variation_value R n k).
Local Notation dv := (@simplified_first_variation_integrand R n k).
Hypotheses (open_U : open U) (is_V : allard_local_varifold V).

Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pi (inc z)).
Local Notation mu := (@local_varifold_weight R n k U V).
Local Notation Z := (U `&` measure_support mu).
Hypothesis stationary : variation U = 0%E.

(** Source for [aer_stationarity_on_bundle]: blueprint lt:new-class-one
    and lt:curvedvariation, eq:lt:cv:stationary. Restrict the
    integral of the extended derivative to the local bundle. *)
Theorem aer_stationarity_on_bundle (g : E -> E)
    (D : E -> Hom E E) (K : smooth_compact_set hN U) :
  is_norm_class_one_field N N U g D ->
  (forall x, ~ smooth_compact_carrier K x -> g x = 0) ->
  is_measure_integral V (real_total_integrand (fun z => dv D (inc z))) 0%E.
Proof.
move=> smooth off.
have test0 := @aer_class_one_stationarity R n k U V open_U is_V U g D K
  stationary open_U (@subset_refl X U) smooth off.
have inj : injective inc by move=> z z'; exact: allard_metric_subset_eq.
have raw := (@allard_injective_pushforward_integral R L GB V inc
  (dv (mk2_height_extend_differential U D)) _ is_V.1 inj).1 test0.
move: raw; congr (is_measure_integral _ (real_total_integrand _) _); apply: funext=> z.
have uz : U (inc z).1 := set_valP z.
by rewrite /simplified_first_variation_integrand /mk2_height_extend_differential (asboolT uz).
Qed.
(** Source for [aer_stationarity_near_support]: blueprint
    lt:curvedvariation, eq:lt:cv:stationary and eq:lt:cv:cutoff.
    A field of class one vanishes in an open neighbourhood of
    the part of the support outside C. *)
Theorem aer_stationarity_near_support (g : E -> E) (D : E -> Hom E E)
    (C O : set X) :
  is_norm_class_one_field N N U g D ->
  compact C -> C `<=` U -> open O ->
  Z `<=` C `|` O -> (forall q, O q -> g q = 0) ->
  is_measure_integral V (real_total_integrand (fun z => dv D (inc z))) 0%E.
Proof.
move=> smooth cc cu oo cover off.
have [chi [dchi [H [K [M [[oh [ch one]] [ck [ku cut]] _ [smo _] _]]]]]] :=
  @allard_radial_smooth_localisation R n U C open_U cc cu.
pose u q := chi q *: g q.
have cg := (@norm_class_firstP R E E N N hN hN U g).2 (ex_intro _ D smooth).
have cs := norm_class_open_restriction (fun x (_ : U x) => I)
  (fun x ux => (norm_class_continuous cg ux).1) (smo 1%N).
have [F du] := (@norm_class_firstP R E E N N hN hN U u).1
  (@norm_class_scalar_product R E E N N hN hN U chi g 1 cs cg).
pose A := @Build_smooth_compact_set R E N hN U K ku
  ((inner_norm_compact_topology_iff IP K).1 ck).
have zero q : ~ K q -> u q = 0 by move=> out; rewrite /u (cut q out).1 scale0r.
have integral := @aer_stationarity_on_bundle u F A du zero.
pose W := U `&` (H `|` O).
have ow : open W := openI open_U (openU oh oo).
have sub : W `<=` U := @subIsetl X U (H `|` O).
have agree q : W q -> u q = g q.
  move=> [_ [hq|oq]]; rewrite /u.
  - by rewrite (one _ hq) scale1r.
  by rewrite (off q oq) scaler0.
have diff q (wq : W q) : F q = D q.
  have interior := (norm_domain_interior_neighbourhood hN W q).2
    ((inner_norm_openP IP W).1 ow q wq).
  have d1 := norm_differential_restrict sub interior (norm_class_one_differential du wq.1).
  have d2 := norm_differential_restrict sub interior (norm_class_one_differential smooth wq.1).
  exact: (norm_differential_unique hN hN (norm_differential_domain_agreement hN agree d1) d2).
apply: (measure_integral_almost_equal is_V.1 integral).
apply: (measure_almost_everywhere_mono is_V.1 _
  (radon_support_complement_null is_V.1 is_V.2))=> z sz.
have hz := @aer_bundle_support R n k U V is_V z sz.
have wz : W (pos z).
  split; first exact hz.1.
  by case: (cover _ hz)=> [cz|oz]; [left; exact: ch|right].
exists (dv F (inc z))%:E; split; first exact/real_total_integrand_graph.
apply/real_total_integrand_graph.
by rewrite /simplified_first_variation_integrand (diff _ wz).
Qed.
(** Source for [aer_stationarity_over_compact]: blueprint
    lt:curvedvariation, eq:lt:cv:cutoff. Properness is required
    only on the relative support of the weight. *)
Theorem aer_stationarity_over_compact (p : X -> X) (S K : set X)
    (g : E -> E) (D : E -> Hom E E) :
  @aer_proper_on_support R n k U V p S ->
  norm_class hN hN U p 1%N -> compact K -> K `<=` S ->
  is_norm_class_one_field N N U g D ->
  (forall q, U q -> ~ K (p q) -> g q = 0) ->
  is_measure_integral V (real_total_integrand (fun z => dv D (inc z))) 0%E.
Proof.
move=> proper cp ck ks smooth off.
pose C := Z `&` (p @^-1` K).
pose O := U `&` (p @^-1` (~` K)).
have cu : C `<=` U by move=> q [[uq _] _].
apply: (@aer_stationarity_near_support g D C O smooth (proper K ck ks) cu).
- have [P field] := (@norm_class_firstP R E E N N hN hN U p).1 cp.
  have ok := closed_openC (compact_closed (@metric_hausdorff R X) ck).
  rewrite openE=> q [uq out]; rewrite /O; apply: filterI; first exact (@open_U q uq).
  exact: (@aer_class_one_continuous_at R n U p P field q uq _ (@ok _ out)).
- move=> q zq; case: (pselect (K (p q)))=> kq; first by left.
  by right; split=> //; exact zq.1.
by move=> q [uq out]; exact: off.
Qed.
End LocalStationarity.
