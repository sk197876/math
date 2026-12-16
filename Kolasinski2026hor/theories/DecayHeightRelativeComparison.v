(** Kolasiński, Lemmas 9.21 and 9.24. Apply the relative height
    estimate to the restriction of the comparison map to the
    open ball of radius 4 s. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  CoveringFamilyUP MetricClosedBalls MetricSubsetBackground MeasureAlmostUP MeasureRestriction EuclideanBallVolume
  TotalScalarLpUP RealPower ExtendedPositivePower LipschitzUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation AllardCompactnessStatement.
From Menne2010 Require Import MultiplePoints MatchingMetric MultilayerStatements ApproximationStatement.
From Menne2012 Require Import Approximation315Function Lemma57Statement Lemma57HeightCoverNorm.
From MK2 Require Import Section8LemmaSetting DecayRelativeHeight DecayExcess.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayHeightRelativeComparison.
Variables (R : realType) (m l Q : nat).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation GA := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation Loc W := (@metric_subset R GB (pi @^-1` W)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Local Notation B d x t := (@metric_closed_ball R (X d) x t).
Local Notation O d x t := (@metric_open_ball R (X d) x t).
Local Notation C4 := (@menne2012_5_7_8_height_constant R m*Q%:R).
Variables (M L delta : R).

Theorem mk2_9_24_relative_height_of_comparison :
  (0 < m)%N -> (0 < l)%N -> (0 < Q)%N -> 1 <= M -> 0 < L -> 0 < delta <= 1 ->
  exists eta8 eta : R, 0 < eta8 /\ 0 < eta /\
    forall (gamma epsilon r0 lambda0 : R) (T : GA) (p : Hom (E n) (E m)) (q : Hom (E n) (E l))
      (W : set (X n)) (V : set (Loc W) -> \bar R) (f : X m -> menne_multiple_point_space (X l) Q),
      0 < gamma <= eta -> epsilon <= gamma -> (6:R)^+m*epsilon <= lambda0 -> lambda0 <= eta8*omega ->
      mk2_8_2_data Q M delta r0 r0%:E T p q V ->
      let C := menne_cylinder T (0%R:X n) r0 r0%:E in
      let mu := local_varifold_weight V in
      let variation := @allard_local_total_first_variation R n m W V in
      let tilt := menne_local_tilt T V in
      let A := C `\` menne_3_15_bad_set mu variation tilt C r0 gamma in
      let X0 := @mk2_8_2_X R m l mu p A Q in
      variation W=0%E -> mk2_8_2_f_requirement mu p q A f -> is_metric_lipschitz_bound X0 f L ->
      measure_almost_everywhere mu [set z | C z ->
        (tilt (O n z (2*r0)) <= epsilon%:E*mu (O n z (2*r0)))%E /\
        forall t, 0 < t < 2*r0 -> ((omega*t^+m)%:E <= mu (B n z t))%E] ->
      (forall t : R, 0 < t <= r0/8 -> (Leb (B m (0%R:X m) t `\` X0) <= ((6:R)^+m*epsilon*t^+m)%:E)%E) ->
      forall (s : R) (v : X m -> X l),
        0 < s -> (2:R)^+8*s < r0 -> is_metric_lipschitz_bound (B m (0%R:X m) (4*s)) v L -> L <= 1 ->
        let base := measure_restrict Leb (B m (0%R:X m) s `&` X0) in
        let height := fun x : X m => menne_matching_distance (f x) (menne_repeated_point Q (v x)) in
        let holes := Leb (B m (0%R:X m) s `\` X0) in
        (@mk2_9_8_phi R m l W T (0%R:X n) s V p q (O m (0%R:X m) (4*s)) v <=
          (C4*real_power s (- (m.+2%:R/2)))%:E *
            (total_scalar_lp_norm base (2:R)%:E height + extended_positive_power holes (1/2+(m%:R)^-1)))%E.
Proof.
move=> dim codim Q0 M1 L0 delta_range.
have [eta8 [eta [eta80 [eta0 h21]]]] := @mk2_9_21_relative_height_on_approximation R m l Q M L delta
  dim codim Q0 M1 L0 delta_range.
exists eta8,eta; split=> //; split=> //.
move=> gamma epsilon r0 lambda0 T p q W V f gamma_range eps_gamma small_holes lambda_eta data
  C mu variation tilt A X0 stationary fibres lip_f good holes s v s0 scale lip_v L1.
have radius : 0 < s < (2:R)^-8*r0.
  have equal : (2:R)^-8*r0 = r0/(2:R)^+8 by rewrite mulrC.
  by rewrite s0 equal ltr_pdivlMr ?exprn_gt0 ?ltr0n // mulrC.
have inward : B m (0%R:X m) s `<=` O m (0%R:X m) (4*s).
  move=> x near; apply: le_lt_trans near _.
  by rewrite -[s in s < _]mul1r ltr_pM2r ?ltr1n.
have on_ball : B m (0%R:X m) s `<=` B m (0%R:X m) (4*s) by move=> x near; exact: ltW (inward x near).
have unit_lip x y : B m (0%R:X m) s x -> B m (0%R:X m) s y -> mdist (v x) (v y) <= mdist x y.
  move=> Bx By; apply: le_trans (lip_v.2 x y (on_ball x Bx) (on_ball y By)) _.
  by have h := @ler_wpM2r R (mdist x y) (mdist_ge0 x y) _ _ L1; rewrite mul1r in h.
exact: (h21 gamma epsilon r0 lambda0 T p q W V f gamma_range eps_gamma small_holes lambda_eta data
  stationary fibres lip_f good holes s (O m (0%R:X m) (4*s)) v radius inward unit_lip).
Qed.

End DecayHeightRelativeComparison.
