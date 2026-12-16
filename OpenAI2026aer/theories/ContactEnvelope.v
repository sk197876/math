(** OpenAI (2026), proof of Proposition 4.3.
    Gaussian stopping on the dyadic mesh. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal
  topology set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground InnerNorm InnerMetric InnerNormedTopology
  GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateTopology
  EuclideanLebesgueHaar FiniteCoordinates RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower CircularTrigonometryUP
  CircularTrigonometrySealed RealTrigonometryUP MetricClosedBalls.
From Federer Require Import NonnegativeSum NonnegativeSumScale NonnegativeSumAdd
  NonnegativeSumSupport.
From OpenAI2026aer Require Import GaussianKernel ContactCell ContactGaussian
  ContactHeatKernel ContactScalar.
From Federer Require Import MeasureUP MeasureBasic MeasureIntegralUP
  MeasureSubsetIntegral MeasureAlmostUP MeasureAlmostBasic
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  MeasureRestriction TopologicalBorel RealTotalCharacteristicBounds.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From OpenAI2026aer Require Import ContactTransfer ContactBorelSource ContactMeasure
  ContactRoom ContactGaussianComparison ContactThreshold.
From Federer Require Import CompactMetricSubset TopologicalProductMaps.
From OpenAI2026aer Require Import ContactAction ContactConvolution ContactHeat
  ContactBorel ContactOscillation.
From OpenAI2026aer Require Import ContactDomain ContactTests ContactDyadic
  ContactMesh ContactEvent ContactRemote.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Envelope.
Variable R : realType.
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation ball := (@metric_closed_ball R V).
Variable l : R.
Local Notation K := (@aer_contact_gaussian R n l).
Local Notation measure := (set X -> \bar R).
Local Notation F := (@aer_contact_average R n K).
Local Notation C := (@aer_contact_oscillation_constant R n).
Variables a rho : R.
Variable k : nat.
Variable t : 'I_k -> R.
Variable e : R -> R.
Variable tau : measure.
Local Notation test := (@aer_contact_stopping_test R n l tau).
Let q i := test (t i) (e (t i)).
Variable b : 'I_k -> R.
Local Notation I := [the finType of 'I_k].
Local Notation D := (@aer_contact_mesh R V I a t q b).
Hypothesis lp : 0 < l.
Hypothesis ft : @aer_contact_finite_measure R V tau.
Hypothesis ap : 0 < a.
Hypothesis ar : a < rho.
Hypothesis mesh : @aer_contact_dyadic R a rho k t.
Hypothesis pos : forall u, 0 < u -> 0 < e u.
Hypothesis down : forall u w, 0 < u -> u <= w -> e w <= e u.
Hypothesis top : forall i, rho < 2 * t i -> forall x,
  F tau (x,2 * t i) <= 2*e (2 * t i).
Hypothesis range : forall i, 1 <= b i <= 2.
Let ti i := lt_le_trans ap (andP (@aer_contact_dyadic_range R a rho k t mesh i)).1.

(** Source for [aer_contact_stopping_domain]: blueprint
    eq:ct:mesh-domain and eq:ct:stopping-q. *)
Theorem aer_contact_stopping_domain :
    @aer_contact_domain R V a rho D /\ @aer_contact_periodic_domain R n l D.
Proof.
have cq i : continuous (q i) :=
  @aer_contact_stopping_continuous R n l tau lp ft (t i) (@ti i) (e (t i)).
split.
- apply: (@aer_contact_mesh_domain R V I a t q b cq rho ap ar)=> i.
  exact (andP (@aer_contact_dyadic_range R a rho k t mesh i)).2.
- apply: (@aer_contact_mesh_periodic R n I l a t q b)=> i x z.
  exact (@aer_contact_stopping_periodic R n l tau lp (t i) (@ti i) (e (t i)) x z).
Qed.

Variable x : X.
Variable s : R.
Hypothesis ok : D (x,s).

(** Source for [aer_contact_stopping_twice]: blueprint
    eq:ct:contact-envelope. The current test may be omitted.
    The doubled scale is either a strictly larger test or
    one of the scales covered by the node total. *)
Theorem aer_contact_stopping_twice i :
    s < 2 * t i -> F tau (x,2 * t i) <= 2*e (2 * t i).
Proof.
move=> st; case: (leP (2 * t i) rho)=> le; last exact (@top i le x).
have [j eq] := @aer_contact_dyadic_next R a rho k t mesh i le.
rewrite -eq in st *.
have h : F tau (x,t j) / e (t j) <= b j := ok.2 j st.
have hi := le_trans h (andP (@range j)).2.
rewrite ler_pdivrMr in hi; first exact hi.
exact (@pos _ (@ti j)).
Qed.

(** Source for [aer_contact_envelope]: blueprint eq:ct:contact-envelope.
    Choose a strictly larger scale at most twice the given
    scale. No test at the current scale is used. *)
Theorem aer_contact_envelope (u : R) :
    s <= u <= rho -> F tau (x,u) <= 2^+n * (2*e u).
Proof.
move=> /andP[su ur].
have au : a <= u := le_trans ok.1 su.
have up := lt_le_trans ap au.
have interval : a <= u <= rho by rewrite au ur.
have [i /andP[lo hi]] := @aer_contact_dyadic_cover R a rho k t mesh u interval.
have bound := @aer_contact_stopping_twice i (le_lt_trans su hi).
have compare := @aer_contact_average_dilate R n l tau lp ft u up x
  (2 * t i) (ltW hi).
have tp := lt_trans up hi.
have ratio := divr_ge0 (ltW tp) (ltW up).
have le : 2 * t i/u <= 2 by rewrite ler_pdivrMr //; exact (ler_wpM2l (ler0n R 2) lo).
have power := lerXn2r n ratio (ler0n R 2) le.
have small := le_trans bound (ler_wpM2l (ler0n R 2) (@down _ _ up (ltW hi))).
apply: (le_trans compare).
apply: (le_trans (ler_wpM2l (exprn_ge0 n ratio) small)).
exact (ler_wpM2r (mulr_ge0 (ler0n R 2) (ltW (@pos u up))) power).
Qed.

(** Source for [aer_contact_test_change]: blueprint eq:ct:q-gradient.
    For every test strictly above the contact scale, the
    oscillation estimate uses only the next doubled scale. *)
Theorem aer_contact_test_change i y :
    s < t i -> mdist x y <= t i ->
    `|q i y-q i x| <= C*2*mdist x y/t i.
Proof.
move=> st near.
have tp := @ti i.
have bound := @aer_contact_stopping_twice i (ltac:(by lra)).
apply: (@aer_contact_stopping_oscillation R n l tau lp ft (t i) tp
  (e (t i)) x y 2 (@pos _ tp) near).
exact (le_trans bound (ler_wpM2l (ler0n R 2)
  (@down (t i) (2 * t i) tp (ltac:(by lra))))).
Qed.
End Envelope.

Section Side.
Variable R : realType.
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation ball := (@metric_closed_ball R V).
Variable l : R.
Local Notation K := (@aer_contact_gaussian R n l).
Local Notation measure := (set X -> \bar R).
Local Notation F := (@aer_contact_average R n K).
Local Notation C := (@aer_contact_oscillation_constant R n).
Variables a rho : R.
Variable k : nat.
Variable t : 'I_k -> R.
Variable e : R -> R.
Variable tau : measure.
Local Notation test := (@aer_contact_stopping_test R n l tau).
Let q i := test (t i) (e (t i)).
Variable b : 'I_k -> R.
Local Notation I := [the finType of 'I_k].
Local Notation D := (@aer_contact_mesh R V I a t q b).
Hypothesis lp : 0 < l.
Hypothesis ft : @aer_contact_finite_measure R V tau.
Hypothesis ap : 0 < a.
Hypothesis ar : a < rho.
Hypothesis mesh : @aer_contact_dyadic R a rho k t.
Hypothesis pos : forall u, 0 < u -> 0 < e u.
Hypothesis down : forall u w, 0 < u -> u <= w -> e w <= e u.
Hypothesis top : forall i, rho < 2 * t i -> forall x,
  F tau (x,2 * t i) <= 2*e (2 * t i).
Hypothesis range : forall i, 1 <= b i <= 2.
Let ti i := lt_le_trans ap (andP (@aer_contact_dyadic_range R a rho k t mesh i)).1.
Variable J : R.

(** Source for [aer_contact_stopping_ball]: blueprint eq:ct:remote-side
    and eq:ct:charged-tests. For a side contact the enlarged
    ball belongs to the event, once obstructions at the
    indicated nearby scales have been excluded. *)
Theorem aer_contact_stopping_ball x s :
    1 <= J -> C*2 <= J -> a < s ->
    @aer_contact_boundary R V D (x,s) ->
    (forall i, s <= t i <= J^+20*s -> F tau (x,t i) < e (t i)) ->
    ball x (J*s) `<=` @aer_contact_event R V k q (J^+15)^-1 b.
Proof.
move=> j1 big low bd exclude.
have jp := lt_le_trans ltr01 j1.
have sp := lt_trans ap low.
have pc := ltW (@aer_contact_oscillation_positive R n).
have dc : 0 <= (J^+15)^-1 by rewrite invr_ge0 exprn_ge0 ?ltW.
have wide := ler_peMr (ltW sp) (exprn_ege1 20 j1).
rewrite mulrC in wide.
have power : J <= J^+20 by rewrite -[leLHS]expr1; exact (ler_weXn2l j1 (ltac:(by []) : (1 <= 20)%N)).
have price : C*2*J <= (J^+15)^-1 * J^+20.
  have eq : J^+20 = J^+15*J^+5 by rewrite -exprD.
  rewrite eq mulrA mulVf ?(gt_eqF (exprn_gt0 15 jp)) // mul1r.
  apply: (le_trans (ler_wpM2r (ltW jp) big)).
  by rewrite -expr2; apply: (ler_weXn2l j1).
have cq i : continuous (q i) :=
  @aer_contact_stopping_continuous R n l tau lp ft (t i) (@ti i) (e (t i)).
have test_low i := (andP (range i)).1.
have fail i (u : s <= t i <= J^+20*s) : q i x < 1.
  rewrite /q /test /aer_contact_stopping_test ltr_pdivrMr;
    last exact (@pos _ (@ti i)).
  rewrite mul1r; exact (exclude i u).
apply: (@aer_contact_charged_ball R V k a t q b cq
  (@aer_contact_dyadic_order R a rho k t mesh) test_low x s (J^+20)
  bd low wide fail (J^+15)^-1 (C*2) J sp (mulr_ge0 pc (ler0n R 2)) dc price).
move=> i far y near.
have close := le_trans near (le_trans (ler_wpM2r (ltW sp) power) (ltW far)).
exact (@aer_contact_test_change R n l a rho k t e tau b lp ft ap mesh
  pos down top range x s bd.1 i y (le_lt_trans wide far) close).
Qed.
End Side.
