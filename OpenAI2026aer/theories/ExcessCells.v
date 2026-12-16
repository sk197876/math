(** OpenAI (2026), Lemma 5.2.
    The scalar estimate on Gaussian cells. *)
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

From OpenAI2026aer Require Import ContactAction GaussianCutoff GaussianTail
  InwardSignedWeight SeparationCellSum SeparationActionCover SeparationCover
  SeparationScalar ExcessTailWeight ContactThreshold.


Section ExcessCells.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].

Variables (x : X) (s t l L : R).
Local Notation line := (real_line_metric R).
Local Notation G := (@aer_gaussian R V x s m).
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation K := ((4*(L+1))^+m).
Local Notation B y := (@metric_closed_ball R V y (L* l)).
Local Notation G2 := (@aer_gaussian R V x (2*s) m).
Local Notation tail := ((5*2^+m)*E (-(t^+2/8))).
Local Notation hit := (@aer_inward_hit R m (L* l)).
Local Notation chi := (@CharacteristicFunction.value R X).
Hypotheses (sp : 0 < s) (lp : 0 < l) (t1 : 1 <= t) (large : 1 <= L)
  (small : L* l*(1+t) <= s).
Variable f : X -> line.
Hypotheses (cf : continuous f) (fr : forall y, 0 <= f y <= 1)
  (on : forall y, mdist x y <= t*s+s -> f y = 1).
Local Notation W := (aer_local_gaussian x s f).

Local Notation ball z := (@metric_closed_ball R V z l).
Local Notation finite := (@aer_contact_finite_measure R V).
Local Notation int mu g a := (is_measure_integral mu (real_total_integrand g) a%:E).

(** Source for [aer_excess_cell_cover]: blueprint
    eq:ex:maximiser-bounds and eq:ex:derivatives. Retain the
    larger Gaussian in the tail bound. An estimate by the
    total mass and a supremum would lose the inverse volume
    at arbitrarily small scales. *)
Lemma aer_excess_cell_cover (k : nat) (z : 'I_k -> X) :
    (forall i, mdist x (z i) <= t*s) ->
    (forall y, mdist x y <= t*s -> exists i, mdist (z i) y <= l/2) ->
    forall y, W y <= E 1 * (\sum_i G (z i)*chi (ball (z i)) y) + tail*G2 y.
Proof.
move=> centres cover y.
have tn := le_trans ler01 t1.
have gp := ltW (aer_gaussian_positive x m sp y).
have fy := andP (fr y).
have cap : W y <= G y := ler_piMl gp fy.2.
have cn : 0 <= tail := mulr_ge0 (mulr_ge0 (ler0n R 5) (exprn_ge0 _ (ler0n R 2)))
  (ltW (real_exponential_positive laws _)).
have g2 := ltW (aer_gaussian_positive x m (mulr_gt0 (ltr0n R 2) sp) y).
have each i : 0 <= G (z i)*chi (ball (z i)) y.
  apply: (mulr_ge0 (ltW (aer_gaussian_positive x m sp _))).
  case: (pselect (ball (z i) y))=> hy.
  - by rewrite (characteristic_on_set (@CharacteristicFunction.laws R X _) hy) ler01.
  by rewrite (characteristic_off_set (@CharacteristicFunction.laws R X _) hy).
apply: (le_trans cap); case: (leP (mdist x y) (t*s))=> dist; last first.
- apply: (le_trans (y := tail*G2 y)); last first.
  + rewrite lerDr; apply: (mulr_ge0 (ltW (real_exponential_positive laws _))).
    by apply: sumr_ge0=> i _.
  apply: (le_trans _ (@aer_excess_quadratic_tail R m x t s tn sp y (ltW dist))).
  by apply: ler_peMr gp _; rewrite lerDl sqr_ge0.
have [i close] := cover y dist.
have near : mdist (z i) y <= l by move: lp; lra.
have le : L* l <= s/(1+t).
  have pos : 0 < 1+t by rewrite addr_gt0 //; exact (lt_le_trans ltr01 t1).
  by rewrite ler_pdivlMr.
have loc := le_trans near (le_trans (ler_peMl (ltW lp) large) le).
have hi := @aer_gaussian_radius_lower R V x s sp t (z i) (centres i).
have cmp := (@aer_gaussian_comparison R V x s m sp _ _ (le_trans loc hi)).2.
apply: (le_trans cmp); apply: (le_trans (y :=
  E 1 * (\sum_i G (z i)*chi (ball (z i)) y))).
  2: by rewrite lerDl; exact (mulr_ge0 cn g2).
apply: (ler_wpM2l (ltW (real_exponential_positive laws _))).
rewrite (bigD1 i) //=.
have bi : ball (z i) y := near.
rewrite (characteristic_on_set (@CharacteristicFunction.laws R X _) bi) mulr1 lerDl.
by apply: sumr_ge0=> j _.
Qed.

(** Source for [aer_excess_cell_estimate]: blueprint
    eq:ex:maximiser-bounds. The upper bound on the overlap
    is used only after applying the local scalar estimates. *)
Theorem aer_excess_cell_estimate (mu nu : set X -> \bar R) (u q g C : R) :
    finite mu -> finite nu -> int mu W u -> int nu W q -> int mu G2 g ->
    0 <= C ->
    (forall y, mdist x y <= t*s -> (mu (ball y) <= C%:E*nu (B y))%E) ->
    u <= C*E 1*(K*E 1)*q+tail*g.
Proof.
move=> fm fn iu iq ig cp cells.
have [k [z [centres cover _ count]]] :=
  @aer_contact_cell_centres R m x s t l L sp lp t1 large small.
have mm := aer_contact_is_measure fm.
have one i := @aer_contact_borel_integral R V mu fm (ball (z i))
  (closed_borel_set (@metric_closed_ball_closed R V _ _)).
have all := @aer_integral_finite_sum R X mu mm k
  (fun i y => G (z i)*chi (ball (z i)) y) (fun i => G (z i)*fine (mu (ball (z i))))
  (fun i => @real_total_integral_scale R X mu mm _ _ (G (z i)) (one i)).
have estimate := real_total_integral_le mm iu (real_total_integral_add mm
  (@real_total_integral_scale R X mu mm _ _ (E 1) all)
  (@real_total_integral_scale R X mu mm _ _ tail ig))
  (@aer_excess_cell_cover k z centres cover).
have mass i : fine (mu (ball (z i))) <= C*fine (nu (B (z i))).
  rewrite -lee_fin EFinM (@aer_contact_finite_value R V mu fm _)
    (@aer_contact_finite_value R V nu fn _).
  exact (cells _ (centres i)).
apply: (le_trans estimate); rewrite lerD2r.
have sum := @aer_scalar_cell_sum R m x s t l L sp lp t1 large small
  f fr on nu fn q iq k z centres count.
have eqn : C*E 1*(K*E 1)*q = E 1*(C*(K*E 1*q)) by ring.
rewrite eqn; apply: (ler_wpM2l (ltW (real_exponential_positive laws _))).
apply: (le_trans _ (ler_wpM2l cp sum)).
rewrite mulr_sumr; apply: ler_sum=> i _; rewrite mulrCA.
exact (ler_wpM2l (ltW (aer_gaussian_positive x m sp _)) (mass i)).
Qed.
End ExcessCells.
