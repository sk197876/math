(** Allard and Almgren (1976), proof of 3(2)–(4), p. 90.
    At a point where the normalised weight has upper density at
    most one, apply (6) on a small ball and use the two-point cut. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology cardinality ring lra.
From Federer Require Import MeasureAlmostBasic GrassmannAbbreviations EuclideanInnerProduct InnerMetric Hom MetricClosedBalls
  SubmanifoldCompactChartExistence RealMetricBackground CoveringFamilyUP MeasureUP MeasureBasic MeasureRestriction
  MeasureSupport BorelRegularMeasureUP NonnegativeSum LebesgueScalarMeasure HausdorffMeasure PositiveRadiusLimits
  PositiveRadiusLimitBounds PositiveRadiusEventualCongruence ExtendedRealBounds.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariationFunctional.
From Allard1976 Require Import SphereCountIntegral SphericalCutSegmentAtRadius.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SphericalCutAtDensityOne.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Y := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n 1).
Local Notation G := (projection_grassmann R n 1).
Local Notation pi := (@grassmann_bundle_point R n 1).
Local Notation H := (@hausdorff_measure R X 1).
Variables (V : set GB -> \bar R) (nu : set X -> \bar R) (a : X).
Local Notation B x r := (@metric_open_ball R X x r).
Local Notation C r := (@metric_closed_ball R X a r).
Local Notation supp := (measure_support (varifold_weight V)).
Local Notation cut r := (measure_restrict V (pi @^-1` B a r)).
Local Notation scaled f x h := ((f (B x h)*(2*h)^-1%:E)%E).

Theorem allard_almgren_3_segment_at_density_one_of_finite_variation (s0 : R) :
  is_varifold V -> (total_first_variation V setT < +oo)%E -> total_first_variation V (B a s0)=0%E -> supp a ->
  is_measure nu -> is_borel_regular_measure nu -> (forall K, compact K -> (nu K < +oo)%E) ->
  (forall x, supp x -> B a s0 x -> (1 <= positive_radius_lower_limit (fun h => scaled nu x h))%E) ->
  (positive_radius_upper_limit (fun h => scaled nu a h) <= 1)%E ->
  0 < s0 ->
  exists (r : Y) (x y : X) (d : R) (T : G),
    0 < r < s0 /\ x != y /\ 0 < d /\ (set_val T : Hom E E) (y-x) = y-x /\
    forall A : set GB,
      cut r A = (d%:E * H ([set (x+t*:(y-x) : X)%R | t in [set t : R | (0 < t < 1)%R]] `&`
        (fun z : X => ((z,T) : GB)) @^-1` A))%E.
Proof.
move=> is_V finite_V stationary centre measure_nu regular_nu finite_nu lower upper s00.
have strict : (positive_radius_upper_limit (fun h => scaled nu a h) < (5/4:R)%:E)%E.
  apply: le_lt_trans upper _.
  by rewrite lte_fin ltr_pdivlMr ?ltr0n ?mul1r ?ltr_nat.
have [e [e0 cap]] := (positive_radius_upper_lt_iff _ _).1 strict.
pose s := Num.min e s0/2.
have min0 : 0 < Num.min e s0 by rewrite lt_min e0 s00.
have spos : 0 < s by rewrite /s divr_gt0 ?ltr0n.
have smin : s < Num.min e s0.
  rewrite /s ltr_pdivrMr ?ltr0n //.
  by lra.
have mine : Num.min e s0 <= e by rewrite ge_min lexx.
have mins : Num.min e s0 <= s0 by rewrite ge_min lexx orbT.
have se : s < e := lt_le_trans smin mine.
have ss0 : s < s0 := lt_le_trans smin mins.
have K_compact := @euclidean_inner_closed_ball_compact R n a (2*s).
pose K := C (2*s).
pose S := supp `&` C s.
pose mu := measure_restrict nu K.
have S_closed : closed S := @closedI X _ _ (@measure_support_closed R X (varifold_weight V))
  (@metric_closed_ball_closed R X a s).
have S_compact : compact S := @subclosed_compact X S (C s) S_closed
  (@euclidean_inner_closed_ball_compact R n a s) (fun x hx => hx.2).
have two_s : s <= 2*s by rewrite -{1}(mul1r s) ler_pM2r ?ler1n.
have inserted : B a s `<=` K by move=> z near; exact: le_trans (ltW near) two_s.
have mass_fin : (nu (B a s) < +oo)%E :=
  le_lt_trans (@measure_mono R X nu measure_nu _ _ inserted) (finite_nu _ K_compact).
have mass0 := measure_nonnegative measure_nu (B a s).
have massE : nu (B a s) = (fine (nu (B a s)))%:E.
  apply: esym; apply: fineK; by rewrite (ge0_fin_numE mass0).
have near_mass h : 0 < h < e -> (scaled nu a h <= (5/4:R)%:E)%E.
  move=> hh.
  have in_tail : positive_radius_values (fun t => scaled nu a t) e (scaled nu a h) by exists h.
  exact: ltW (le_lt_trans (extended_real_sup_upper in_tail) cap).
have mass_bound : (nu (B a s) <= ((2+1/2)*s)%:E)%E.
  have compare := near_mass s (andb_true_intro (conj spos se)).
  rewrite massE -EFinM lee_fin in compare *.
  have twice0 : 0 < 2*s by rewrite mulr_gt0 ?ltr0n.
  have multiply := @ler_wpM2r R (2*s) (ltW twice0) _ _ compare.
  have cancel x : x*(2*s)^-1*(2*s)=x by rewrite divfK ?gt_eqF.
  have same : (5/4:R)*(2*s)=(2+1/2)*s.
    have num : (5/4:R)*2 = 2+1/2 by lra.
    by rewrite mulrA num.
  by rewrite cancel same in multiply.
have kept x : S x -> (1 <= positive_radius_lower_limit (fun h => scaled mu x h))%E.
  move=> [in_support near].
  have xx : B a s0 x := le_lt_trans near ss0.
  apply: le_trans (lower x in_support xx) _.
  have local h : 0 < h < s -> mu (B x h)=nu (B x h).
    move=> /andP[_ hs].
    have inside : B x h `<=` K.
      move=> z xz.
      change (is_true (mdist a z <= 2*s)).
      apply: le_trans (metric_triangle a x z) _.
      have sum : s+h <= 2*s by rewrite mulr_natl mulr2n lerD2l ltW.
      exact: le_trans (lerD near (ltW xz)) sum.
    by rewrite /mu /measure_restrict setIidr.
  have compare h : 0 < h < s -> (scaled nu x h <= scaled mu x h)%E.
    move=> hh; by rewrite (@local h hh).
  exact ((@positive_radius_limits_eventual_comparison R (fun h => scaled nu x h)
    (fun h => scaled mu x h) s spos compare).1).
have [w [integral mass_compare]] := @allard_almgren_3_6_compact_sphere_count_integral R X nu a K S s
  measure_nu regular_nu K_compact (finite_nu _ K_compact) S_compact (fun r x hx => kept x hx.1).
have real_bound : w <= (2+1/2)*s.
  rewrite -lee_fin; apply: le_trans (andP mass_compare).2 _.
  by rewrite /mu /measure_restrict setIidr //.
have half_n0 : 0 <= (1/2:R) by lra.
have half_n1 : (1/2:R) < 1 by lra.
have delta_range : (0 <= (1/2:R) < 1)%R := andb_true_intro (conj half_n0 half_n1).
have still : total_first_variation V (B a s)=0%E.
  apply: (@measure_null_subset R X (total_first_variation V) (total_first_variation_is_measure is_V) _ (B a s0) _ stationary).
  move=> x close_x; exact: lt_trans close_x ss0.
have [r [x [y [d [T [radial [distinct [_ [d0 [fixed segment]]]]]]]]]] :=
  @allard_almgren_3_segment_at_small_count_radius_of_finite_variation R n V a s w (1/2)
    spos delta_range is_V finite_V still centre integral real_bound.
exists r,x,y,d,T; split; last by repeat first [assumption | split].
by have [r0 rs] := andP radial; rewrite r0 (lt_trans rs ss0).
Qed.

Theorem allard_almgren_3_segment_at_density_one :
  is_varifold V -> total_first_variation V setT=0%E -> supp a ->
  is_measure nu -> is_borel_regular_measure nu -> (forall K, compact K -> (nu K < +oo)%E) ->
  (forall x, supp x -> (1 <= positive_radius_lower_limit (fun h => scaled nu x h))%E) ->
  (positive_radius_upper_limit (fun h => scaled nu a h) <= 1)%E ->
  forall s0, 0 < s0 ->
  exists (r : Y) (x y : X) (d : R) (T : G),
    0 < r < s0 /\ x != y /\ 0 < d /\ (set_val T : Hom E E) (y-x) = y-x /\
    forall A : set GB,
      cut r A = (d%:E * H ([set (x+t*:(y-x) : X)%R | t in [set t : R | (0 < t < 1)%R]] `&`
        (fun z : X => ((z,T) : GB)) @^-1` A))%E.
Proof.
move=> is_V stationary centre measure_nu regular_nu finite_nu lower upper s0 s00.
have finite_V : (total_first_variation V setT < +oo)%E by rewrite stationary ltey.
have still := @measure_null_subset R X (total_first_variation V)
  (total_first_variation_is_measure is_V) (B a s0) setT (subsetT _) stationary.
exact: (@allard_almgren_3_segment_at_density_one_of_finite_variation s0 is_V finite_V still centre
  measure_nu regular_nu finite_nu (fun x in_supp _ => lower x in_supp) upper s00).
Qed.

End SphericalCutAtDensityOne.
