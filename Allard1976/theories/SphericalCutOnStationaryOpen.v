(** Allard and Almgren (1976), proof of 3(2)–(4), pp. 89–90.
    Apply the density-one segment argument on balls contained
    in the open region of stationarity. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric Hom
  CoveringFamilyUP HausdorffMeasure PositiveRadiusLimits MeasureUP MeasureBasic BorelRegularMeasureUP
  MeasureRestriction MeasureAlmostUP MeasureAlmostBasic RadonMeasureUP MeasureSupport RadonSupport
  RealMetricBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRadonMeasures
  AllardFirstVariationFunctional.
From Allard1976 Require Import SphericalCutAtDensityOne.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SphericalCutOnStationaryOpen.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n 1).
Local Notation G := (projection_grassmann R n 1).
Local Notation pi := (@grassmann_bundle_point R n 1).
Local Notation Ball := (@metric_open_ball R X).
Local Notation H := (@hausdorff_measure R X 1).
Variables (V : set GB -> \bar R) (nu : set X -> \bar R) (U : set X).
Local Notation mu := (varifold_weight V).
Local Notation support := (measure_support mu).
Local Notation cut a r := (measure_restrict V (pi @^-1` Ball a r)).
Local Notation ratio a t := ((nu (Ball a t)*(2*t)^-1%:E)%E).

Theorem allard_almgren_3_almost_everywhere_small_segment_on_stationary_open :
  is_varifold V -> open U -> (total_first_variation V setT < +oo)%E -> total_first_variation V U=0%E ->
  is_measure nu -> is_borel_regular_measure nu -> (forall K, compact K -> (nu K < +oo)%E) ->
  (forall a, U a -> support a -> (1 <= positive_radius_lower_limit (fun t => ratio a t))%E) ->
  measure_almost_everywhere_on mu U [set a | (positive_radius_upper_limit (fun t => ratio a t) <= 1)%E] ->
  measure_almost_everywhere_on mu U [set a | forall s : R, 0 < s ->
    exists (r : real_line_metric R) (x y : X) (d : R) (T : G),
      0 < r < s /\ Ball a r `<=` U /\ x != y /\ 0 < d /\ (set_val T : Hom E E) (y-x)=y-x /\
      forall A : set GB, cut a r A =
        (d%:E * H ([set (x+t*:(y-x):X)%R | t in [set t : R | (0 < t < 1)%R]] `&`
          (fun z : X => ((z,T) : GB)) @^-1` A))%E].
Proof.
move=> is_V open_U finite_V stationary measure_nu regular_nu finite_nu lower upper.
have [measure_mu radon_mu] := allard_3_1 is_V.
have support_ae := radon_support_complement_null measure_mu radon_mu.
have upper_ae := (@measure_almost_everywhere_on_implication R X mu U _).1 upper.
apply/(@measure_almost_everywhere_on_implication R X mu U _).
apply: (measure_almost_everywhere_mono measure_mu _ (measure_almost_everywhere_and measure_mu support_ae upper_ae)).
move=> a [a_supp upper_a] a_U s s0.
have within := open_nbhs_nbhs (conj open_U a_U).
have [e e0 inside] := (metricType_numDomainType.nbhs_mdistP a U).1 within.
pose t := Num.min e s.
have t0 : 0 < t by rewrite /t lt_min e0 s0.
have te : t <= e by rewrite /t ge_min lexx.
have ts : t <= s by rewrite /t ge_min lexx orbT.
have Ball_U : Ball a t `<=` U by move=> z near; exact: inside z (lt_le_trans near te).
have stationary_t := @measure_null_subset R X (total_first_variation V) (total_first_variation_is_measure is_V)
  (Ball a t) U Ball_U stationary.
have [r [x [y [d [T [radius [distinct [d0 [fix_T segment]]]]]]]]] :=
  @allard_almgren_3_segment_at_density_one_of_finite_variation R n V nu a t
    is_V finite_V stationary_t a_supp measure_nu regular_nu finite_nu
    (fun z supported close_z => lower z (Ball_U z close_z) supported) (upper_a a_U) t0.
have [r0 rt] := andP radius.
exists r,x,y,d,T; split; first by rewrite r0 (lt_le_trans rt ts).
split; last by repeat first [assumption | split].
by move=> z near; apply: Ball_U; exact: lt_trans near rt.
Qed.

End SphericalCutOnStationaryOpen.
