(** OpenAI (2026), Lemma 5.1. A fixed scale at the bottom of the strip. *)
From mathcomp Require Import finmap.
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
From Federer Require Import CountablyClosedFamilyUP CenteredBallCoverUP
  FiniteCoverMeasureBounds.
From OpenAI2026aer Require Import ContactCover ContactBad ContactPacking.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section ExcessBin.
Variable R : realType.
Variable n : nat.
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation ball := (@metric_closed_ball R V).
Variable l : R.
Local Notation K := (@aer_contact_gaussian R n l).
Local Notation measure := (set X -> \bar R).
Local Notation F := (@aer_contact_average R n K).
Local Notation cube := (@aer_contact_cube R n l).
Local Notation room := (@aer_contact_room R n l).
Local Notation cell := (@aer_contact_cell R n l).
Local Notation P := (@aer_contact_packing_constant R n).
Local Notation B := (@aer_contact_ball_constant R n).
Variables h nu mu : measure.
Variables C a b s : R.
Hypothesis lp : 0 < l.
Hypothesis fh : @aer_contact_finite_measure R V h.
Hypothesis fn : @aer_contact_finite_measure R V nu.
Hypothesis fm : @aer_contact_finite_measure R V mu.
Hypothesis cover : @aer_contact_colour_bound R n C.
Hypotheses (an : 0 <= a) (bn : 0 <= b) (sp : 0 < s).
Local Notation charge x := (a*(s^+n * F nu (x,2*s)) +
  b*(s^+n * F mu (x,2*s))).
Let total := a*(P * fine (nu setT)) + b*(P * fine (mu setT)).

(** Source for [aer_excess_bin]: blueprint ex:bottom.
    The estimate holds for an arbitrary set of centres. It
    uses a common scale and two measures on the right. *)
Theorem aer_excess_bin (T : set X) :
    (forall x, T x ->
      room x s /\ fine (h (ball x s)) <= charge x) ->
    (h T <= (C*total)%:E)%E.
Proof.
move=> test.
pose family := [set S | exists x, T x /\ S = ball x s].
have small : @is_small_closed_ball_family R V (2*s) family.
  move=> S [x [_ eq]]; exists x,s; split=> //.
  by apply/andP; split; [exact sp|move: sp; lra].
have cent : @has_small_centered_balls R V (2*s) family T.
  move=> x tx; exists s; split; last by exists x.
  by apply/andP; split; [exact sp|move: sp; lra].
have mh := aer_contact_is_measure fh.
apply: (@cover h T family (2*s) total mh (mulr_gt0 (ltr0n R 2) sp)
  small cent)=> G sub dis.
have choose S : exists x, G S -> T x /\ S = ball x s.
  case: (pselect (G S))=> [gs|out].
  - have [x hx] := sub S gs; by exists x.
  - exists 0; by move=> /out.
have [x prop] := choice choose.
apply: nonnegative_sum_least=> A ga.
have eq S (sa : S \in A) : S = ball (x S) s := (prop S (ga S sa)).2.
have bound S (sa : S \in A) := test (x S) (prop S (ga S sa)).1.
have size S (_ : S \in A) : s <= s <= 2*s by rewrite lexx /=; move: sp; lra.
have space S (sa : S \in A) : ball (x S) s `<=` cell :=
  @aer_contact_room_cell R n l _ _ (bound S sa).1.
have pair S T' (sa : S \in A) (ta : T' \in A) (ne : S != T') z :
    ball (x S) s z -> ball (x T') s z -> False.
  rewrite -(eq S sa) -(eq T' ta)=> sz tz.
  have hst : (S `&` T') z by split.
  have st : S <> T' by apply/eqP.
  by rewrite (dis S T' (ga S sa) (ga T' ta) st) in hst.
have pack := @aer_contact_packing_average R n l lp s sp
  [the choiceType of set X] A x (fun _ => s) size space pair.
have upper := lerD (ler_wpM2l an (pack nu fn)) (ler_wpM2l bn (pack mu fm)).
rewrite !mulr_sumr -big_split /= in upper.
apply: (le_trans _ (ltac:(by rewrite lee_fin; exact upper) :
  ((\sum_(S <- A) charge (x S))%:E <= total%:E)%E)).
rewrite -sumEFin !big_seq; apply: lee_sum=> S sa.
rewrite -(@aer_contact_finite_value R V h fh S) lee_fin.
rewrite {1}(eq S sa); exact (bound S sa).2.
Qed.
End ExcessBin.
