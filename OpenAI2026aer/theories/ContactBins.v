(** OpenAI (2026), proof of Proposition 4.3.
    Outer measure of the bad centres in the scale intervals
    of the mesh. *)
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

Section Bins.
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
Variables h nu : measure.
Variables J a : R.

(** Source for [aer_contact_bad]: blueprint eq:ct:good-ball
    and eq:ct:child-contact-bound. A weak reverse inequality
    suffices for the estimate on the bad centres. *)
Definition aer_contact_bad x s :=
  room x (J*s) /\ F h (x,s) <= a*F nu (x,s) /\
    forall r, 0 < r <= J*s ->
      2*a*fine (nu (ball x r)) <= fine (h (ball x r)).
Local Notation bad := aer_contact_bad.
Hypothesis lp : 0 < l.
Hypothesis fh : @aer_contact_finite_measure R V h.
Hypothesis fn : @aer_contact_finite_measure R V nu.
Hypothesis null : nu (~` cube) = 0%E.
Hypothesis jp : 1 <= J.
Hypothesis ap : 0 <= a.
Let mh := aer_contact_is_measure fh.
Let tail := E (-(J^+2/4))*2^+n.
Let price := 2*a*tail / B.
Let mass := fine (nu setT).

Local Lemma rate : 0 <= price.
Proof.
have pos := ltW (@aer_contact_ball_constant_pos R n).
have decay := ltW (real_exponential_positive laws (-(J^+2/4))).
exact (divr_ge0 (mulr_ge0 (mulr_ge0 (ler0n R 2) ap)
  (mulr_ge0 decay (exprn_ge0 n (ler0n R 2)))) pos).
Qed.

Local Lemma ball_bound x s :
    0 < s -> bad x s ->
    fine (h (ball x s)) <= price * (s^+n * F nu (x,2*s)).
Proof.
move=> sp [space [test fail]].
have bound := @aer_contact_bad_tail R n l lp x s sp h fh nu fn null
  J a (lt_le_trans ltr01 jp) ap space test fail.
have cost := @aer_contact_ball_mass R n l lp x s sp h fh.
have le := le_trans cost (ler_wpM2l (exprn_ge0 n (ltW sp)) bound).
rewrite -(ler_pM2l (@aer_contact_ball_constant_pos R n)).
apply: (le_trans le); rewrite le_eqVlt; apply/orP; left; apply/eqP.
rewrite /price /tail; by field; rewrite (gt_eqF (@aer_contact_ball_constant_pos R n)).
Qed.

Variable C : R.
Hypothesis cover : @aer_contact_colour_bound R n C.

(** Source for [aer_contact_bad_bin]: blueprint eq:ct:bad-total.
    Compare all the balls of a disjoint family with the
    same Gaussian before summing. The argument does not
    choose scales measurably. *)
Theorem aer_contact_bad_bin (b : R) (T : set X) :
    0 < b ->
    (forall x, T x -> exists s, b <= s <= 2*b /\ bad x s) ->
    (h T <= (C * (price * (P * mass)))%:E)%E.
Proof.
move=> bp assignment.
pose good (S : set X) (p : X * R) :=
  S = ball p.1 p.2 /\ b <= p.2 <= 2*b /\ bad p.1 p.2.
pose family := [set S | exists p, good S p].
have small : @is_small_closed_ball_family R V (2*b+1) family.
  move=> S [[x s] [eq [/andP[lo hi] _]]].
  change (is_true (b <= s)) in lo.
  change (is_true (s <= 2*b)) in hi.
  exists x,s; split; last exact eq.
  by apply/andP; split; lra.
have cent : @has_small_centered_balls R V (2*b+1) family T.
  move=> x tx; have [s [/andP[lo hi] badx]] := assignment x tx.
  exists s; split; first by apply/andP; split; lra.
  exists (x,s); by split=> //; split=> //; apply/andP.
have bp' : 0 < 2*b+1 by lra.
apply: (@cover h T family (2*b+1) (price*(P*mass)) mh bp' small cent)=> G sub dis.
have choose S : exists p, G S -> good S p.
  case: (pselect (G S))=> [gs|out].
  - have [p hp] := sub S gs; by exists p.
  - exists (0,0); by move=> /out.
have [p prop] := choice choose.
pose x S := (p S).1.
pose s S := (p S).2.
apply: nonnegative_sum_least=> A ga.
have eq S (sa : S \in A) : S = ball (x S) (s S) := (prop S (ga S sa)).1.
have size S (sa : S \in A) : b <= s S <= 2*b :=
  (prop S (ga S sa)).2.1.
have centre S (sa : S \in A) : bad (x S) (s S) :=
  (prop S (ga S sa)).2.2.
have space S (sa : S \in A) : ball (x S) (s S) `<=` cell.
  have sp := lt_le_trans bp (andP (size S sa)).1.
  have le : s S <= J*s S by rewrite -[leLHS]mul1r; exact (ler_wpM2r (ltW sp) jp).
  move=> z near; apply: (@aer_contact_room_cell R n l _ _ (centre S sa).1).
  exact (le_trans near le).
have pair S T' (sa : S \in A) (ta : T' \in A) (ne : S != T') z :
    ball (x S) (s S) z -> ball (x T') (s T') z -> False.
  rewrite -(eq S sa) -(eq T' ta)=> sz tz.
  have hst : (S `&` T') z by split.
  have st : S <> T' by apply/eqP.
  by rewrite (dis S T' (ga S sa) (ga T' ta) st) in hst.
have total := @aer_contact_packing_average R n l lp b bp
  [the choiceType of set X] A x s size space pair nu fn.
have upper := ler_wpM2l rate total.
rewrite mulr_sumr in upper.
apply: (le_trans _ (ltac:(by rewrite lee_fin; exact upper) :
  ((\sum_(S <- A) price*(s S ^+ n * F nu (x S,2*s S)))%:E <=
     (price * (P * mass))%:E)%E)).
rewrite -sumEFin !big_seq; apply: lee_sum=> S sa.
rewrite -(@aer_contact_finite_value R V h fh S) lee_fin.
have sp := lt_le_trans bp (andP (size S sa)).1.
rewrite {1}(eq S sa); exact (@ball_bound (x S) (s S) sp (centre S sa)).
Qed.

(** Source for [aer_contact_bad_total]: blueprint eq:ct:bad-total.
    Each scale need only belong to one of the indicated
    intervals. Endpoints shared by two intervals cause no
    problem for the outer measure estimate. *)
Theorem aer_contact_bad_total (m : nat) (b : 'I_m -> R) (T : set X) :
    (forall i, 0 < b i) ->
    (forall x, T x -> exists i s, b i <= s <= 2*b i /\ bad x s) ->
    (h T <= (m%:R * (C * (price * (P * mass))))%:E)%E.
Proof.
move=> pos assign.
pose U i := [set x | exists s, b i <= s <= 2*b i /\ bad x s].
have sub : T `<=` \bigcup_(i in setT) U i.
  move=> x tx; have [i u] := assign x tx; by exists i.
have bound := @measure_finite_indexed_cover R X [the finType of 'I_m]
  h mh T U sub.
have cmp : (\sum_i h (U i) <=
    \sum_(i : 'I_m) (C * (price * (P * mass)))%:E)%E.
  apply: lee_sum=> i _; exact (@aer_contact_bad_bin (b i) (U i) (pos i)
    (fun _ hx => hx)).
by rewrite sumEFin sumr_const card_ord -mulr_natl in cmp; exact (le_trans bound cmp).
Qed.
End Bins.
