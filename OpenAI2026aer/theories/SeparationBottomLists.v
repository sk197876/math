(** OpenAI (2026), Proposition 4.3. The two uses of
    matching at a small node. *)
From mathcomp Require Import all_boot all_fingroup all_order all_algebra finmap
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import NonnegativeSum NonnegativeSumSupport NonnegativeSumCountable.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness MetricDensities MetricSubsetBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement.
From OpenAI2026aer Require Import DensityCount FibreEntries.

From Federer Require Import MeasureUP MeasureBasic MeasureSupport MeasureSplit MeasureFiniteUnionBound.
From OpenAI2026aer Require Import DensityEntries ListMatching FibrePermutation ConfigurationFibre.

From Federer Require Import CoveringFamilyUP.
From OpenAI2026aer Require Import NormalList SeparationOverlap SeparationChain ConfigurationRefinement.
From Federer Require Import MetricClosedBalls RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SeparationTransport SeparationAllowance SeparationMotion.
From OpenAI2026aer Require Import SeparationPropagation SeparationEnvelope SeparationDepth
  SeparationFloor SeparationBottomScale.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SeparationBottomLists.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space hB).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Variable V : set L -> \bar R.
Variables (p : X -> X) (D : X -> Hom E E).
Variables (j q : nat) (g : X -> R_n R j).
Local Notation listQ := ('I_q -> R_n R j)%type.

Variable nu : set X -> \bar R.
Hypothesis mm : is_measure nu.
Local Notation maj := (aer_majority_configuration V p D g nu).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Y0 := [the metricType R of Y].
Local Notation ball := (@metric_closed_ball R Y0).
Local Notation exp := (@RealExponential.exponential R).
Variables (psi : Y -> X) (h H delta C b T a : R).
Local Notation A x u := (psi @` (@metric_open_ball R Y0 x u)).

Local Notation c := ((1:R)/16).
Local Notation log := (@RealExponential.logarithm R).
Local Notation b0 := (b+log a).
Local Notation e := (@aer_separation_tolerance R C b0 T).
Local Notation w := (exp b0*Num.sqrt (exp (-T))).
Local Notation e0 := (a*(exp (6*b)*Num.sqrt (exp (-T)))).
Local Notation depth := (@aer_separation_depth R).
Local Notation rb := (@aer_separation_bottom R).
Local Notation pow := (@real_power R).
Variables (x : Y) (r N C0 : R) (qp : (0 < q)%N) (u : listQ) (i : nat).
Local Notation supp := (U `&` measure_support (@local_varifold_weight R n m U V)).
Local Notation dist v z := (aer_list_distance qp v (g z)).
Local Notation local0 v z t := (maj (A z (c*t)) v e delta).
Local Notation picked v z t :=
  (local0 v z t /\
    forall y, supp y -> A z (c*t) (p y) -> dist v y <= C0*(a*r)).
Hypotheses (hn : 0 <= H) (dp : 0 < delta) (small : 2*H*4^+m*delta < h)
  (cn : 0 <= C) (t1 : 1 <= T) (high : 2*((c/16)^-1+1)*C <= T)
  (low : exp (-T) <= r/4) (rp : 0 < r) (r1 : r <= 1).
Hypothesis start : exists v : listQ, local0 v x r /\ aer_matches v u (i.+1%:R*w).
Hypothesis supply : forall z t, r/4 <= t <= r -> ball z (4*t) `<=` ball x (4*r) ->
  [ /\ (nu (A z (c*t)) <= (H*(c*t)^+m)%:E)%E,
    (forall d, 0 < d -> 2*d <= c*t -> ((h*d^+m)%:E <= nu (A z d))%E) &
    exists v : listQ, picked v z t ].

(** Source for [aer_separation_bottom_list]: blueprint
    eq:ct:bottom-sup and eq:ct:majority-matching. A working
    radius r/4 puts the majority on the ball of radius r/64
    required by the partition of unity. *)
Lemma aer_separation_bottom_list (z : Y) :
  mdist x z <= 2*r ->
  exists v : listQ, [ /\ maj (A z (r/64)) v e delta,
    aer_matches v u (i.+2%:R*w) &
    forall y, supp y -> A z (r/64) (p y) -> dist v y <= C0*(a*r) ].
Proof.
move=> near.
have [v0 [old prev]] := start.
have sr : 2*(r/4) <= r by rewrite mulrA ler_pdivrMr // [r*4]mulrC (ler_pM2r rp) ler_nat.
have sp := divr_gt0 rp (ltr0n R 4).
have bound : r/4 <= r by rewrite ler_pdivrMr //; apply: ler_peMr (ltW rp) _; rewrite ler1n.
have sub : ball z (4*(r/4)) `<=` ball x (4*r).
  move=> y hy; apply: (le_trans (metric_triangle x z y)).
  apply: (le_trans (lerD near hy)).
  by rewrite [4*(r/4)]mulrC divfK //; move: rp; lra.
have [_ _ [v [hit cap]]] := @supply z (r/4) (introT andP (conj (lexx _) bound)) sub.
have span : 0 < c <= 1 by rewrite divr_gt0 //= ler_pdivrMr // mul1r ler1n.
have close : aer_matches v v0 w.
  apply: (@aer_separation_propagation R n m U V p D j q g nu mm
    psi h H delta C b0 T c x z r (r/4) v0 v hn dp small cn t1 span high
    low sr r1 near old hit).
  move=> y t st fit.
  have [upper lower [v1 [choice _]]] := @supply y t st (fun z hz => (fit z hz).1).
  by split=> //; exists v1.
have size : c*(r/4) = r/64 by field.
rewrite -size; exists v; split=> //.
exact (aer_majority_next close (lexx _) prev).
Qed.

Hypotheses (ap : 0 < a) (np : 0 <= N) (cp : 0 <= C0)
  (x2 : 2 <= log T) (nb : 10*(N+1)*log T <= b) (b2 : 2 <= b)
  (idx : (i <= depth N T)%N) (cb : C0 <= b) (ct : C <= T^+2)
  (thin : r <= pow T (10*N)*rb b T).

(** Source for [aer_separation_bottom_lists]: blueprint
    eq:ct:bottom-sup. The inner lists determine the
    multiplicities in the two groups. The larger ball
    gives the bound on every point of the support. *)
Theorem aer_separation_bottom_lists :
  (forall z, mdist x z <= r ->
    exists (v : listQ) (e1 f1 : R),
      [ /\ maj (A z (r/64)) v e1 delta, aer_matches v u f1 & e1+f1 <= e0 ]) /\
  (forall y, supp y -> A x (2*r) (p y) -> dist u y <= e0).
Proof.
have rn := ltW rp.
have twice := ler_peMl rn (ltac:(by rewrite ler1n) : (1:R) <= 2).
split.
- move=> z near.
  have [v [cfg hit _]] := @aer_separation_bottom_list z (le_trans near twice).
  exists v,e,(i.+2%:R*w); split=> //.
  exact (@aer_separation_bottom_tolerance R N T b a r i C ap np cn rn
    t1 x2 nb b2 idx ct thin).
move=> y in0 [z near eqn].
have [v [_ hit support]] := @aer_separation_bottom_list z (ltW near).
have here : A z (r/64) (p y).
  exists z=> //; by rewrite /metric_open_ball /= mdistxx divr_gt0.
have dist0 := support y in0 here.
have compare := aer_list_distance_match qp (g y) hit.
have wn := mulr_ge0 (ltW (real_exponential_positive (@RealExponential.laws R) b0))
  (sqrtr_ge0 (exp (-T))).
apply: (@aer_separation_bottom_scale R N T b a r i C0 _ ap np cp rn
  t1 x2 nb b2 idx cb thin).
apply: (le_trans compare); rewrite [i.+3%:R*w+_]addrC.
have nn : (i.+2%:R : R) <= i.+3%:R by rewrite ler_nat leqnSn.
exact (lerD dist0 (ler_wpM2r wn nn)).
Qed.
End SeparationBottomLists.
