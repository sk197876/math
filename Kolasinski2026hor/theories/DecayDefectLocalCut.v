(** Kolasiński, Lemmas 9.18 and 9.19.
    Extend the restriction to the open ball of radius 4r by zero.
    The extension is a finite ambient varifold and has the same
    omitted weight as the original varifold on the test cylinder. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology cardinality.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric MetricSubsetBackground
  MetricClosedBalls CoveringFamilyUP EuclideanClosedBallCompact MeasureUP MeasureBasic MeasureRestriction MeasureSupport MeasurePushforward
  MetricDensities PartialFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation
  AllardLocalWeightRegularity AllardRectifiableVarifolds AllardRectifiableSeries AllardLocalFiniteAmbientIntegral
  AllardFirstVariationFunctional AllardCompactnessStatement AllardMonotonicityLemma AllardMonotonicityDensity
  AllardLocalVarifoldOpenRestriction AllardLocalVarifoldRestriction.
From Menne2010 Require Import MultiplePoints MatchingMetric.
From Menne2012 Require Import Approximation315Function.
From MK2 Require Import DecayOpenRestriction Section8LemmaSetting.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayDefectLocalCut.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variable U : set X.
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Variable r : R.
Local Notation O := (@metric_open_ball R X (0:X) (4*r)).
Local Notation K := (@metric_closed_ball R X (0:X) (4*r)).
Local Notation W := (@allard_local_open_restrict R n k U O V).
Local Notation Wa := (@allard_local_to_ambient R n k O W).
Local Notation mu := (local_varifold_weight V).
Local Notation nu := (varifold_weight Wa).
Variables (C G : set X).

Theorem mk2_9_19_finite_open_defect_cut :
  is_local_integral_varifold V -> O `<=` U -> (mu O < +oo)%E -> C `<=` O ->
  @allard_local_total_first_variation R n k U V U = 0%E ->
  [ /\ is_rectifiable_varifold Wa, (Wa setT < +oo)%E, is_stationary_in Wa O,
    measure_support nu `<=` measure_support mu `&` K &
    (forall S, S `<=` O -> nu S=mu S) /\
    measure_restrict nu (~` G) C=measure_restrict mu (~` G) C ].
Proof.
move=> integral_V O_U finite_cut C_O stationary.
have [integral_W [stationary_W [support [weight_on _]]]] :=
  @mk2_9_10_open_ball_restriction R n k U V r O_U integral_V stationary.
have weight_equal S (sub_S : S `<=` O) : nu S=mu S := weight_on S sub_S.
have open_O := @metric_open_ball_open R X 0 (4*r).
have finite_W : (W setT < +oo)%E.
  have total : W setT = nu O.
    rewrite /varifold_weight /allard_local_to_ambient /measure_pushforward.
    by congr W; apply/seteqP; split=> z // _; exact: set_valP z.
  rewrite total (weight_equal _ (@subset_refl X O)).
  exact finite_cut.
have is_Wa := @allard_finite_local_to_ambient_integral R n k O W open_O integral_W finite_W.
have ambient_stationary := @allard_finite_local_to_ambient_stationary R n k O W open_O integral_W.1 finite_W stationary_W.
have ambient_finite : (Wa setT < +oo)%E.
  rewrite /allard_local_to_ambient /measure_pushforward.
  exact finite_W.
split=> //; first exact: integral_varifold_rectifiable is_Wa.
split; first exact weight_equal.
rewrite /measure_restrict; apply: weight_equal=> z [_ Cz].
exact: C_O z Cz.
Qed.

Theorem mk2_9_19_local_defect_cut :
  open U -> is_local_integral_varifold V -> K `<=` U -> C `<=` O ->
  @allard_local_total_first_variation R n k U V U = 0%E ->
  [ /\ is_rectifiable_varifold Wa, (Wa setT < +oo)%E, is_stationary_in Wa O,
    measure_support nu `<=` measure_support mu `&` K &
    (forall S, S `<=` O -> nu S=mu S) /\
    measure_restrict nu (~` G) C=measure_restrict mu (~` G) C ].
Proof.
move=> open_U integral_V K_U C_O stationary.
have O_K : O `<=` K by move=> z near; exact: ltW near.
have K_finite : (mu K < +oo)%E.
  apply: (@allard_local_weight_compact_finite R n k U V K open_U integral_V.1 _
    (@euclidean_closed_metric_ball_compact R n 0 (4*r)) K_U).
  move=> F _ F_U.
  by rewrite (@allard_stationary_local_zero R n k U V F integral_V.1 stationary F_U) ltry.
have finite_cut := le_lt_trans (measure_mono (allard_local_weight_is_measure integral_V.1) O_K) K_finite.
exact: (mk2_9_19_finite_open_defect_cut integral_V (subset_trans O_K K_U) finite_cut C_O stationary).
Qed.

End DecayDefectLocalCut.

Section DecayDefectCarrierTransfer.
Variables (R : realType) (k l Q : nat).
Local Notation n := (k+l)%N.
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (@euclidean_inner_productP R d)).
Variables (O A : set (X n)) (mu nu : set (X n) -> \bar R).
Variables (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Variable f : X k -> menne_multiple_point_space (X l) Q.

Lemma mk2_9_19_carrier_densities_agree :
  open O -> A `<=` O -> (forall S, S `<=` O -> mu S=nu S) ->
  forall z, A z -> upper_metric_density k mu z=upper_metric_density k nu z /\
    forall c, partial_function_graph (metric_density k mu) z c <-> partial_function_graph (metric_density k nu) z c.
Proof.
move=> open_O A_O same z Az; split.
-
  have [d d0 ball] := (metricType_numDomainType.nbhs_mdistP z O).1
    (open_nbhs_nbhs (conj open_O (A_O z Az))).
  have same_near t : 0 < t < d -> mu (@metric_closed_ball R (X n) z t)=nu (@metric_closed_ball R (X n) z t).
    move=> /andP[_ td]; apply: same=> w near.
    exact: ball w (le_lt_trans near td).
  exact: (@metric_densities_local_congr R (X n) k mu nu z d d0 same_near).1.
move=> c.
exact: (@allard_density_local_agreement R (X n) k mu nu O z open_O (A_O z Az) same c).
Qed.

Theorem mk2_9_19_good_base_weight_agreement :
  open O -> A `<=` O -> (forall S, S `<=` O -> mu S=nu S) ->
  mk2_8_2_X mu p A Q=mk2_8_2_X nu p A Q /\
  (mk2_8_2_f_requirement mu p q A f <-> mk2_8_2_f_requirement nu p q A f).
Proof.
move=> open_O A_O same.
have density := mk2_9_19_carrier_densities_agree open_O A_O same.
exact: (@mk2_8_2_X_congr R k l mu nu p q A Q f
  (fun z Az => (density z Az).1) (fun z c Az => (density z Az).2 c)).
Qed.

Theorem mk2_9_19_canonical_fibre_weight_agreement :
  open O -> A `<=` O -> (forall S, S `<=` O -> mu S=nu S) ->
  @menne_3_15_f R k l mu p q A Q = @menne_3_15_f R k l nu p q A Q.
Proof.
move=> open_O A_O same; apply: funext=> y.
have density := mk2_9_19_carrier_densities_agree open_O A_O same.
pose P := @menne_3_15_positive_fibre R k l mu p A y.
have equal : @menne_3_15_positive_fibre R k l nu p A y = P.
  apply/seteqP; split=> z [in_fibre positive]; split=> //.
  - by rewrite (density z in_fibre.1).1.
  by rewrite -(density z in_fibre.1).1.
have member z : z \in fset_set P -> P z.
  case: (pselect (finite_set P))=> finite.
  - by rewrite in_fset_set // => /set_mem.
  by rewrite /fset_set; case: (pselect (finite_set P))=> [absurd|_]; [exfalso|rewrite in_fset0].
have atoms : [seq nseq (@menne_3_15_theta R k l mu z) (q z : X l) | z <- fset_set P] =
    [seq nseq (@menne_3_15_theta R k l nu z) (q z : X l) | z <- fset_set P].
  apply/eq_in_map=> z inside.
  by rewrite /menne_3_15_theta (density z (member z inside).1.1).1.
by rewrite /menne_3_15_f /menne_3_15_atoms equal -/P atoms.
Qed.

End DecayDefectCarrierTransfer.
