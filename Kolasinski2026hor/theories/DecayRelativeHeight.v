(** Kolasiński, Lemma 9.21. Apply Menne 5.7(8) with the substitutions
    of 9.10, the relative tilt and density bounds, and the hole estimate. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric MetricSubsetBackground
  CoveringFamilyUP MetricClosedBalls LipschitzUP MeasureAlmostUP MeasureUP MeasureBasic MeasureRestriction
  EuclideanLebesgueDimensions EuclideanBallVolume RealPower ExtendedPositivePower TotalScalarLpUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardCompactnessStatement
  AllardLocalFirstVariation AllardFirstVariationFunctional AllardLocalWeightRegularity AllardLocalVarifoldOpenRestriction.
From Menne2010 Require Import ApproximationStatement MultilayerStatements MultiplePoints MatchingMetric.
From Menne2012 Require Import Lemma57Statement Lemma57HeightCoverNorm.
From MK2 Require Import Section8LemmaSetting DecayExcess DecayRelativeHeightMenne DecayRelativeHeightRestrictedCarrier
  DecayRelativeHeightPhi.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayRelativeHeight.
Variables (R : realType) (k l Q : nat).
Local Notation n := (k+l)%N.
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (@euclidean_inner_productP R d)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation Loc U := (@metric_subset R GB (pi @^-1` U)).
Local Notation QQ := (menne_multiple_point_space (X l) Q).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Local Notation omega := (@euclidean_unit_ball_volume R k).
Local Notation Gamma := (@menne2012_5_7_8_height_constant R k).
Variables (M L delta : R).

Theorem mk2_9_21_relative_height_on_approximation :
  (0 < k)%N -> (0 < l)%N -> (0 < Q)%N -> 1 <= M -> 0 < L -> 0 < delta <= 1 ->
  exists eta8 eta : R, 0 < eta8 /\ 0 < eta /\
    forall (gamma epsilon r lambda0 : R) (T : projection_grassmann R n k) (p : Hom (E n) (E k))
      (q : Hom (E n) (E l)) (U : set (X n)) (V : set (Loc U) -> \bar R) (f : X k -> QQ),
    0 < gamma <= eta -> epsilon <= gamma -> (6:R)^+k*epsilon <= lambda0 -> lambda0 <= eta8*omega ->
    mk2_8_2_data Q M delta r r%:E T p q V ->
    let C := menne_cylinder T (0:X n) r r%:E in
    let mu := local_varifold_weight V in
    let variation := @allard_local_total_first_variation R n k U V in
    let tilt := menne_local_tilt T V in
    let A := C `\` menne_3_15_bad_set mu variation tilt C r gamma in
    let X0 := mk2_8_2_X mu p A Q in
    variation U = 0%E -> mk2_8_2_f_requirement mu p q A f -> is_metric_lipschitz_bound X0 f L ->
    measure_almost_everywhere mu [set z | C z ->
      let O := @metric_open_ball R (X n) z (2*r) in
      (tilt O <= epsilon%:E*mu O)%E /\
      forall t, 0 < t < 2*r -> ((omega*t^+k)%:E <= mu (@metric_closed_ball R (X n) z t))%E] ->
    (forall s : R, 0 < s <= r/8 -> (Leb (@metric_closed_ball R (X k) (0%R:X k) s `\` X0) <= ((6:R)^+k*epsilon*s^+k)%:E)%E) ->
    forall (s : R) (Dv : set (X k)) (v : X k -> X l),
    let D := @metric_closed_ball R (X k) (0:X k) s in
    let base := measure_restrict Leb (D `&` X0) in
    let distance := fun x : X k => menne_matching_distance (f x) (menne_repeated_point Q (v x)) in
    let deficit := Leb (D `\` X0) in
    0 < s < (2:R)^-8*r -> D `<=` Dv -> (forall x y, D x -> D y -> mdist (v x) (v y) <= mdist x y) ->
    (@mk2_9_8_phi R k l U T (0%R:X n) s V p q Dv v <=
      (Gamma*Q%:R*real_power s (- (k.+2%:R/2)))%:E *
        (total_scalar_lp_norm base (2:R)%:E distance + extended_positive_power deficit (1/2+(k%:R)^-1)))%E.
Proof.
move=> k0 l0 Q0 M1 L0 delta_range.
have [eta8 [eta [eta8_0 [eta0 approximate]]]] :=
  @mk2_9_21_menne_height_on_approximation_fibres R k l Q M L delta k0 l0 Q0 M1 L0 delta_range.
exists eta8, eta; split; first exact eta8_0.
split; first exact eta0.
move=> gamma epsilon r lambda0 T p q U V f gamma_range epsilon_gamma small_holes lambda_eta data
  C mu variation tilt A X0 stationary fibres lip_f good holes s Dv v D base distance deficit /andP[s0 s_small] domain lip_v.
have [[_ _ r0 _ _] frame [_ sub_U0 _ integral_V _] _ total] := data.
have is_V := integral_V.1.
pose U0 := mk2_8_2_U0 T r r%:E.
pose V0 := @allard_local_open_restrict R n k U U0 V.
pose mu0 := local_varifold_weight V0.
pose H := @menne_3_15_H R k l mu0 (@allard_local_total_first_variation R n k U0 V0) (menne_local_tilt T V0) C r gamma delta.
have open_U0 := @mk2_8_2_U0_open R k l T r r%:E.
have is_V0 := (allard_local_open_restrict_integral sub_U0 open_U0 integral_V).1.
have finite_V0 : (mu0 setT < +oo)%E.
  rewrite /mu0 /V0 allard_local_open_restrict_weight setTI.
  exact: le_lt_trans total (ltry _).
have gamma0 := ltW (andP gamma_range).1.
have carried := @mk2_9_21_relative_height_restricted_carrier R k l T U V r epsilon gamma delta
  is_V sub_U0 stationary gamma0 epsilon_gamma (andP delta_range).2 good.
have menne := approximate gamma gamma r r%:E T p q U V f gamma_range gamma_range data fibres.
have scale_small : (2:R)^-8 <= (8:R)^-1.
  have two0 : 0 < (2:R) by rewrite ltr0n.
  have eight0 : 0 < (8:R) by rewrite ltr0n.
  rewrite (@lef_pV2 R ((2:R)^+8) 8 (exprn_gt0 8 two0) eight0).
  by rewrite -natrX ler_nat.
have s8 : s <= r/8.
  have compare := @ler_wpM2r R r (ltW r0) _ _ scale_small.
  rewrite (mulrC (8:R)^-1 r) in compare.
  exact: le_trans (ltW s_small) compare.
have sr : s <= r.
  apply: le_trans s8 _.
  rewrite ler_pdivrMr ?ltr0n //.
  by have h := ler_wpM2l (ltW r0) (ltac:(by rewrite ler1n) : (1:R) <= 8); rewrite mulr1 in h.
have enough : (deficit <= (eta8*omega*s^+k)%:E)%E.
  apply: le_trans (holes s (andb_true_intro (conj s0 s8))) _.
  rewrite lee_fin.
  exact: (@ler_wpM2r R (s^+k) (exprn_ge0 k (ltW s0)) _ _ (le_trans small_holes lambda_eta)).
exact: (@mk2_9_21_relative_height_phi R k l Q T p q U V H r s L eta8 Gamma X0 Dv f v
  Q0 s0 sr (ltW (@menne2012_5_7_8_height_constant_positive R k)) frame is_V is_V0 sub_U0 finite_V0
  domain carried lip_f lip_v enough menne).
Qed.

End DecayRelativeHeight.
