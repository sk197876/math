(** Menne (2010), proof of Lemma 3.12(1) and (2), pp. 387–389.
    The stationary integral limit is defined on the union of
    unit balls. Its finite extension by zero has the same
    weight, tangent and first variation on that open union. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricClosedBalls CoveringFamilyUP MetricSubsetBackground MeasureUP MeasureBasic MeasurePushforward
  MeasureAlmostUP MeasureAlmostBasic.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableSeries AllardLocalVarifolds
  AllardLocalFiniteAmbientIntegral AllardAmbientOpenRestriction AllardFirstVariationFunctional
  AllardFirstVariationLocality AllardCompactnessStatement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerLocalStationaryExtension.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation B x t := (@metric_open_ball R X x t).
Variables (T : projection_grassmann R n k) (F : {fset X}).
Local Notation U := (\bigcup_(x in [set` F]) B x 1).
Local Notation restrict := (@allard_ambient_open_restrict R n k U).

Theorem menne_3_12_stationary_limit_extension (V : set GB -> \bar R) :
  is_varifold V -> is_local_integral_varifold (restrict V) -> (V setT < +oo)%E ->
  is_stationary_in V U -> measure_almost_everywhere_on V (pi @^-1` U) [set z : GB | z.2 = T] ->
  exists W : set GB -> \bar R,
    [ /\ is_integral_varifold W,
      (forall A : set X, A `<=` U -> varifold_weight W A = varifold_weight V A) &
      forall x, x \in F -> is_stationary_in W (B x 1) /\
        measure_almost_everywhere_on W (pi @^-1` B x 1) [set z : GB | z.2 = T] ].
Proof.
move=> is_V local_V finite_V stationary flat.
pose W := allard_local_to_ambient (restrict V).
have open_U : open U by apply: bigcup_open=> x _; exact: metric_open_ball_open.
have W_measure A : W A = V (A `&` pi @^-1` U) := @allard_ambient_open_restrict_ambient R n k U V A.
have total : (restrict V setT < +oo)%E.
  have equality : restrict V setT = W setT.
    by rewrite /W /allard_local_to_ambient /measure_pushforward preimage_setT.
  rewrite equality W_measure.
  exact: (le_lt_trans (@measure_mono R GB V (varifold_measure is_V) _ _ (subsetT _)) finite_V).
have integral_W := @allard_finite_local_to_ambient_integral R n k U (restrict V) open_U local_V total.
have agrees A : A `<=` pi @^-1` U -> W A = V A.
  by move=> subset; rewrite W_measure (setIidl subset).
exists W; split; first exact: integral_W.
- by move=> A A_U; rewrite !varifold_weightE agrees //; move=> z near; exact: A_U (pi z) near.
- move=> x Fx.
  have centre_ball : B x 1 `<=` U by move=> z close; exists x.
  split.
  + rewrite /is_stationary_in (@allard_first_variation_locality R n k W V U integral_W.1 is_V open_U
      agrees (B x 1) centre_ball).
    apply/eqP; rewrite eq_le (measure_nonnegative (total_first_variation_is_measure is_V)) andbT.
    by apply: le_trans (total_first_variation_mono V centre_ball) _; rewrite stationary.
  + rewrite /measure_almost_everywhere_on agrees.
    * apply: (@measure_null_subset R GB V (varifold_measure is_V) _ _ _ flat).
      by move=> z [near bad]; split=> //; exact: centre_ball _ near.
    * by move=> z [near _]; exact: centre_ball _ near.
Qed.

End MultilayerLocalStationaryExtension.
