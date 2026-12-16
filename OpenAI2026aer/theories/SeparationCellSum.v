(** OpenAI (2026), Proposition 4.3. The sum of the budgets
    of the Gaussian cells at a contact. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal
  topology set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground InnerNorm InnerMetric InnerNormedTopology
  GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateTopology
  EuclideanLebesgueHaar FiniteCoordinates RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower CircularTrigonometryUP
  CircularTrigonometrySealed RealTrigonometryUP MetricClosedBalls StieltjesDistributionFunction.
From Federer Require Import NonnegativeSum NonnegativeSumScale NonnegativeSumAdd
  NonnegativeSumSupport.
From OpenAI2026aer Require Import GaussianKernel ContactCell ContactGaussian
  ContactHeatKernel ContactScalar.

From Federer Require Import CoveringFamilyUP MeasureUP MeasureBasic
  MeasureIntegralUP MeasureIntegralUniqueness TopologicalBorel
  SummableRealFunctionUP SummableRealArithmetic MeasurePushforward
  MeasureRestriction MeasureScaleIntegral EuclideanLebesgueDimensions
  EuclideanBallVolume EuclideanClosedBallVolume CharacteristicFunctionUP
  CharacteristicFunctionSealed LatticeL1ApproximationLaws.
From OpenAI2026aer Require Import GaussianRadius ConfigurationSum InwardCover
  ContactRoom ContactBorelSource ContactTransfer ContactMeasure ContactIntegrals
  LocalisationBackground.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section SeparationCellSum.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Variables (x : X) (s t l L d : R) (k : nat) (z : 'I_k -> X).
Local Notation G := (@aer_gaussian R V x s m).
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation K := ((4*(L+1))^+m).
Local Notation B i := (@metric_closed_ball R V (z i) (L* l)).
Local Notation hit := (@aer_inward_hit R m (L* l)).
Local Notation chi := (@CharacteristicFunction.value R X).
Local Notation kernel := (@aer_contact_gaussian R m d).
Local Notation F := (@aer_contact_average R m kernel).
Local Notation vol := (@euclidean_unit_ball_volume R m).
Hypotheses (sp : 0 < s) (lp : 0 < l) (t1 : 1 <= t) (large : 1 <= L)
  (dp : 0 < d) (small : L* l*(1+t) <= s)
  (centres : forall i, mdist x (z i) <= t*s)
  (count : forall y, \sum_i hit (z i) y <= K).

(** Source for [aer_cell_sum_point]: blueprint eq:ct:cell-sum.
    Count the enlargements at each point before integrating.
    The original Gaussian is below the periodised Gaussian. *)
Lemma aer_cell_sum_point y :
  \sum_i G (z i) * chi (B i) y <= (K*E 1)*kernel (x-y,s).
Proof.
have tp : 0 < 1+t by move: t1; lra.
have le : L* l <= s/(1+t) by rewrite ler_pdivlMr.
have base : G y <= kernel (x-y,s).
  have eqn : G y = @aer_gaussian R V 0 s m (x-y).
    by rewrite /aer_gaussian aer_contact_difference_distance.
  by rewrite eqn; exact (@aer_contact_kernel_lower R m d dp _ s sp).
have up i : G (z i)*chi (B i) y <= hit (z i) y * (E 1*G y).
  case: (leP (mdist (z i) y) (L* l))=> near.
  - have h : B i y := near.
    rewrite (characteristic_on_set (@CharacteristicFunction.laws R X _) h)
      /hit /aer_inward_hit near mulr1 mul1r.
    have hi := @aer_gaussian_radius_lower R V x s sp t (z i) (centres i).
    exact (@aer_gaussian_comparison R V x s m sp _ _ (le_trans near (le_trans le hi))).1.
  have h : ~ B i y by move=> hy; move: near; rewrite ltNge hy.
  by rewrite (characteristic_off_set (@CharacteristicFunction.laws R X _) h)
    /hit /aer_inward_hit (lt_geF near) mulr0 mul0r.
apply: (le_trans (y := \sum_i hit (z i) y * (E 1*G y))).
- by apply: ler_sum=> i _; exact (up i).
rewrite -mulr_suml -[leRHS]mulrA.
have e1 := ltW (real_exponential_positive laws 1).
have cn : 0 <= \sum_i hit (z i) y.
  by apply: sumr_ge0=> i _; rewrite /hit /aer_inward_hit; case: ifP=> _; lra.
exact (ler_pM cn (mulr_ge0 e1 (ltW (aer_gaussian_positive x m sp y)))
  (count y) (ler_wpM2l e1 base)).
Qed.

(** Source for [aer_cell_sum_measure]: blueprint eq:ct:cell-sum.
    The bound applies to each finite positive Borel measure. *)
Theorem aer_cell_sum_measure (nu : set X -> \bar R) :
  @aer_contact_finite_measure R V nu ->
  \sum_i G (z i) * fine (nu (B i)) <= K*E 1*F nu (x,s).
Proof.
move=> fn.
have mn := aer_contact_is_measure fn.
have one i := @aer_contact_borel_integral R V nu fn (B i)
  (closed_borel_set (@metric_closed_ball_closed R V _ _)).
have all := @aer_integral_finite_sum R X nu mn k
  (fun i y => G (z i)*chi (B i) y) (fun i => G (z i)*fine (nu (B i)))
  (fun i => @real_total_integral_scale R X nu mn _ _ (G (z i)) (one i)).
have test := @aer_contact_gaussian_integral R m d dp nu x s fn sp.
exact (real_total_integral_le mn all
  (@real_total_integral_scale R X nu mn _ _ (K*E 1) test) aer_cell_sum_point).
Qed.

Variables (Y : metricType R) (j : Y -> X) (tau : set Y -> \bar R) (a : R).
Local Notation image := (measure_pushforward j tau).
Local Notation nu := (@aer_localisation_background R m d a Y j tau).
Hypotheses (ap : 0 < a) (mt : is_measure tau) (ft : (tau setT < +oo)%E)
  (room : forall i, @aer_contact_room R m d (z i) (L* l)).

(** Source for [aer_cell_background]: blueprint eq:ct:cell-sum.
    On a ball contained in the fundamental cell the second
    summand of the background is a times its Euclidean volume. *)
Lemma aer_cell_background i :
  fine (image (B i))+a* l^+m <= (1+vol^-1)*fine (nu (B i)).
Proof.
have keep := @aer_contact_room_cell R m d (z i) (L* l) (@room i).
have eqn : @aer_contact_cell R m d `&` B i = B i.
  apply/seteqP; split; first exact: subIsetr.
  by move=> y hy; split=> //; exact (keep y hy).
have mi := @measure_pushforward_is_measure R Y X j tau mt.
have fin : image (B i) \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative mi _)).
  apply: le_lt_trans (measure_mono mi (subsetT (B i))) _.
  by rewrite /image /measure_pushforward preimage_setT.
have pos := fine_ge0 (measure_nonnegative mi (B i)).
have lr := ler_peMl (ltW lp) large.
have rn := le_trans (ltW lp) lr.
have volp := (@euclidean_unit_ball_volumeE R m).2.
have bound := ler_wpM2l (ltW ap) (lerXn2r m (ltW lp) rn lr).
have same : fine (nu (B i)) =
    fine (image (B i)) + a*(vol*(L* l)^+m).
  rewrite /nu /aer_localisation_background /measure_scale /measure_restrict eqn
    (@euclidean_closed_ball_normalized_volume R m (z i) _ rn) -EFinM.
  by rewrite -[image (B i)](fineK fin) -EFinD /=.
rewrite same mulrDl mul1r mulrDr.
have pn := mulr_ge0 (ltW ap) (mulr_ge0 (ltW volp) (exprn_ge0 m rn)).
have sn := mulr_ge0 (ltW (ltac:(by rewrite invr_gt0) : 0 < vol^-1)) pos.
rewrite [vol^-1*(a*_)]mulrCA [vol^-1*(vol*_)]mulrA mulVf ?gt_eqF // mul1r.
by lra.
Qed.

(** Source for [aer_cell_sum]: blueprint eq:ct:cell-sum.
    In particular the constant attached to the floor is
    independent of the number of cells. *)
Theorem aer_cell_sum :
  @aer_contact_finite_measure R V nu ->
  \sum_i G (z i) * (fine (image (B i))+a* l^+m) <=
    (1+vol^-1)*(K*E 1*F nu (x,s)).
Proof.
move=> fn.
have vp := (@euclidean_unit_ball_volumeE R m).2.
have vn : 0 <= 1+vol^-1 by rewrite addr_ge0 ?ler01 ?invr_ge0 ?ltW.
apply: le_trans _ (ler_wpM2l vn (aer_cell_sum_measure fn)).
rewrite mulr_sumr; apply: ler_sum=> i _.
by rewrite [leRHS]mulrCA; exact (ler_wpM2l (ltW (aer_gaussian_positive x m sp _))
  (aer_cell_background i)).
Qed.
End SeparationCellSum.
