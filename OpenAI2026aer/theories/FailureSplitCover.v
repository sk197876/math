(** OpenAI (2026), Lemma 7.2. The covering in the horizontal plane. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal
  topology set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricSubsetBackground
  InnerNorm InnerMetric InnerNormedTopology GrassmannAbbreviations EuclideanInnerProduct
  CoveringFamilyUP MetricClosedBalls FiniteCoverMeasureBounds MeasureUP MeasureBasic
  MeasureIntegralUP MeasureIntegralUniqueness TopologicalBorel
  SummableRealFunctionUP SummableRealArithmetic MeasurePushforward
  MeasureRestriction CharacteristicFunctionUP CharacteristicFunctionSealed
  LatticeL1ApproximationLaws StieltjesDistributionFunction.
From OpenAI2026aer Require Import ConfigurationSum InwardCover SeparationCover
  WeightedImage FailureSplitCounts.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureSplitCover.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation V := [the metricType R of X].
Local Notation cb := (@metric_closed_ball R V).
Local Notation chi := (@CharacteristicFunction.value R X).
Local Notation K := ((4*(128+1))^+m : R).
Local Notation hit := (@aer_inward_hit R m).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).

(** Source for [aer_failure_split_overlap]: blueprint ce:failed.
    Only the large ball and the enlarged cells need to
    be measurable for the energy. *)
Lemma aer_failure_split_overlap (mu : set X -> \bar R) (x : X) (s r : R)
    k (z : 'I_k -> X) :
    is_measure mu -> (forall y t, measure_measurable mu (cb y t)) ->
    (mu (cb x s) < +oo)%E ->
    (forall i, cb (z i) r `<=` cb x s) ->
    (forall y, \sum_i hit r (z i) y <= K) ->
    \sum_i fine (mu (cb (z i) r)) <= K*fine (mu (cb x s)).
Proof.
move=> mm measurable finite sub count.
have mass y t (inside : cb y t `<=` cb x s) :
    int mu (chi (cb y t)) (fine (mu (cb y t))).
  have fin : mu (cb y t) \is a fin_num.
    rewrite (ge0_fin_numE (measure_nonnegative mm _)).
    exact (le_lt_trans (measure_mono mm inside) finite).
  by rewrite (fineK fin); exact (aer_characteristic_integral mm (measurable y t)).
have sum := @aer_integral_finite_sum R X mu mm k (fun i => chi (cb (z i) r))
  (fun i => fine (mu (cb (z i) r))) (fun i => mass _ _ (sub i)).
have whole := @real_total_integral_scale R X mu mm _ _ K (mass x s (fun _ h => h)).
apply: (real_total_integral_le mm sum whole)=> y.
case: (pselect (cb x s y))=> hy.
- rewrite (characteristic_on_set (@CharacteristicFunction.laws R X _) hy) mulr1.
  apply: (le_trans _ (count y)); apply: ler_sum=> i _.
  rewrite /aer_inward_hit; case: (leP (mdist (z i) y) r)=> near0.
  + by rewrite (characteristic_on_set (@CharacteristicFunction.laws R X _) near0).
  have out : ~ cb (z i) r y by move=> h; move: near0; rewrite ltNge h.
  by rewrite (characteristic_off_set (@CharacteristicFunction.laws R X _) out).
rewrite (characteristic_off_set (@CharacteristicFunction.laws R X _) hy) mulr0.
rewrite le_eqVlt; apply/orP; left; apply/eqP; apply: big1=> i _.
exact (characteristic_off_set (@CharacteristicFunction.laws R X _)
  (fun h => hy (sub i y h))).
Qed.

(** Source for [aer_failure_split_cover]: blueprint ce:failed,
    after eq:ce:limits. The moment is measured on the
    half balls and the energy on the balls of radius 128r.
    The price H is independent of the mesh. *)
Theorem aer_failure_split_cover (A C v : R) :
    0 < A -> 0 < C -> 0 < v ->
    exists H, 0 < H /\ forall (x : X) (ell b s r : R) (mu tau : set X -> \bar R),
      0 < ell -> 0 < b -> 0 < s -> 0 < r ->
      8*s <= ell -> 128*r*(1+1) <= s -> s+128*r <= ell/8 ->
      is_measure mu -> is_measure tau ->
      (forall z t, measure_measurable tau (cb z t)) ->
      (tau (cb x (ell/8)) <= (A*b^+2*ell^+m)%:E)%E ->
      ((v*b^+2*ell^+2*ell^+m)%:E <= mu (cb x s))%E ->
      (forall z, cb x s z -> (mu (cb z (r/2)) <= (C*b^+2*ell^+2*r^+m)%:E)%E) ->
      exists z, [ /\ cb x s z,
        ((v/4*b^+2*ell^+2*r^+m)%:E <= mu (cb z (r/2)))%E &
        (tau (cb z (128*r)) <= (H*b^+2*r^+m)%:E)%E ].
Proof.
move=> ap cp vp.
have kp : 0 < K by rewrite exprn_gt0 // mulr_gt0 ?addr_gt0 ?ltr0n.
have [H [hp find]] := aer_failure_split_counts vp cp (mulr_gt0 kp ap).
exists H; split=> // x ell b s r mu tau ep bp sp rp wide room large mm mt meas budget low cap.
have [k [z [centres cover size0 count]]] :=
  @aer_contact_cell_centres R m x s 1 r 128 sp rp (lexx _) (ler1n R 128) room.
rewrite mul1r in centres cover size0.
have size1 := le_trans size0 (ltac:(by rewrite -exprMn; exact
  (lerXn2r m (mulr_ge0 (ler0n R 8) (ltW sp)) (ltW ep) wide)) : 8^+m*s^+m <= ell^+m).
pose B i := cb (z i) (r/2).
pose L i := cb (z i) (128*r).
have inside i : L i `<=` cb x (ell/8).
  move=> y hy; exact (le_trans (metric_triangle _ _ _) (le_trans (lerD (centres i) hy) large)).
have finite := le_lt_trans budget (ltry _).
have value i : (fine (mu (B i)))%:E = mu (B i).
  apply: fineK; rewrite (ge0_fin_numE (measure_nonnegative mm _)).
  exact (le_lt_trans (cap _ (centres i)) (ltry _)).
have price i : (fine (tau (L i)))%:E = tau (L i).
  apply: fineK; rewrite (ge0_fin_numE (measure_nonnegative mt _)).
  exact (le_lt_trans (measure_mono mt (inside i)) finite).
have sum0 : v*b^+2*ell^+2*ell^+m <= \sum_i fine (mu (B i)).
  rewrite -lee_fin -sumEFin; under eq_bigr do rewrite value.
  apply: (le_trans low).
  apply: (@measure_finite_indexed_cover R X [the finType of 'I_k] mu mm (cb x s) B).
  by move=> y hy; have [i hit0] := cover y hy; exists i.
have sum1 : \sum_i fine (tau (L i)) <= K*A*b^+2*ell^+m.
  apply: le_trans (@aer_failure_split_overlap tau x (ell/8) (128*r) k z
    mt meas finite inside count) _.
  rewrite -!mulrA; apply: (ler_wpM2l (ltW kp)).
  have fin : tau (cb x (ell/8)) \is a fin_num.
    by rewrite (ge0_fin_numE (measure_nonnegative mt _)).
  by rewrite -lee_fin (fineK fin); rewrite -!mulrA in budget.
have bound i : fine (mu (B i)) <= C*b^+2*ell^+2*r^+m.
  by rewrite -lee_fin value; exact (cap _ (centres i)).
have nn i : 0 <= fine (tau (L i)).
  by rewrite -lee_fin price; exact (measure_nonnegative mt _).
have [i [big small]] := find k (b^+2) (ell^+2) (r^+m) (ell^+m)
  (fun i => fine (mu (B i))) (fun i => fine (tau (L i)))
  (exprn_gt0 _ bp) (exprn_gt0 _ ep) (exprn_gt0 _ rp) (exprn_gt0 _ ep)
  size1 sum0 sum1 bound nn.
exists (z i); split; first exact (centres i).
- by rewrite -lee_fin value in big.
by rewrite -lee_fin price in small.
Qed.
End FailureSplitCover.
