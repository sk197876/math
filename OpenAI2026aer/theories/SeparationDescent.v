(** OpenAI (2026), Proposition 4.3. The downward
    induction and the estimate on the initial ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm MetricClosedBalls MeasureUP MeasureBasic RealExponentialUP
  RealExponentialSealed RealExponentialLaws RealPower.
From OpenAI2026aer Require Import ListMatching SeparationChain
  SeparationDepth SeparationEnvelope SeparationPrice SeparationFloor
  InwardSignedWeight SeparationLineage.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SeparationDescent.
Variables (R : realType) (n j q : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation listQ := ('I_q -> R_n R j)%type.
Local Notation cb := (@metric_closed_ball R V).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Local Notation test := (@aer_inward_signed_weight R V).
Variables (Z : set X) (tau : set X -> \bar R) (a D J b T f : R)
  (maj : X -> R -> listQ -> Prop) (u : listQ).
Local Notation env := (@aer_separation_envelope R J T).
Local Notation rb := (@aer_separation_bottom R b T).
Local Notation d := (E (-T)).
Local Notation mass x r := ((a%:E * tau (cb x (4*r)%R))%E).
Local Notation budget := (fun x r => fine (mass x r)+d*r^+n).
Local Notation node := (@aer_separation_node R n j q Z tau a D J b T f maj u).
Variables (I : (X -> R) -> R) (N C K eta : R).
Local Notation depth := (@aer_separation_depth R N T).
Local Notation limit := (pow T (10*N)*rb).
Local Notation e := (pow T (-N)).
Local Notation cost := (@aer_node_cost R C K e).
Local Notation paid i p :=
  (forall x r, node i x r -> forall w, test x r w -> I w <= p*budget x r).

Hypotheses (mt : is_measure tau) (an : 0 <= a).

(** Source for [aer_separation_budget_positive]: blueprint
    eq:ct:node-conclusion. The mass on a node is always
    used with the same scale factor as its signed action. *)
Lemma aer_separation_budget_positive (x : X) (r : R) :
  0 <= r -> 0 <= budget x r.
Proof.
move=> rn; apply: addr_ge0.
- apply: fine_ge0; apply: mule_ge0 (measure_nonnegative mt _).
  by rewrite lee_fin.
exact (mulr_ge0 (ltW (real_exponential_positive laws _)) (exprn_ge0 n rn)).
Qed.

Hypotheses (t1 : 1 <= T) (c1 : 1 <= C) (kn : 0 <= K) (cheap : eta <= e).
Hypothesis terminal : forall x r, 0 < r ->
  forall w, test x r w -> I w <= K*budget x r.
Hypothesis small : forall i, (i <= depth)%N ->
  forall x r, node i x r -> r <= limit ->
    forall w, test x r w -> I w <= eta*budget x r.
Hypothesis large : forall i, (i < depth)%N ->
  forall p, 0 <= p -> paid i.+1 p ->
  forall x r, node i x r -> limit < r ->
  forall w, test x r w -> exists v,
    v <= (C-1)*budget x r /\
    (0 < I w-e*v -> I w-e*v <= p*budget x r/2).

(** Source for [aer_separation_descent]: blueprint
    eq:ct:node-conclusion. The index i is the generation
    of the node and k counts the remaining steps. A small
    node uses the estimate for the separated restrictions
    independently of the remaining depth. *)
Theorem aer_separation_descent (k i : nat) :
  (i+k = depth)%N -> paid i (cost k).
Proof.
have cn := le_trans ler01 c1.
have en : 0 <= e by exact: real_power_nonnegative.
elim: k i=> [|k induction] i count x r state w wt.
- have [/andP[rp _] _ _ _ _] := state.
  have bp := aer_separation_budget_positive x (ltW rp).
  exact (le_trans (@terminal x r rp w wt)
    (ler_wpM2r bp (@aer_node_terminal R C K e cn en))).
have [/andP[rp _] _ _ _ _] := state.
have bp := aer_separation_budget_positive x (ltW rp).
have below : (i < depth)%N by rewrite -count addnS ltnS leq_addr.
case: (leP r limit)=> size.
- have local0 := @small i (ltnW below) x r state size w wt.
  have price := le_trans cheap (@aer_separation_price_floor R C K e k.+1 c1 kn en).
  exact (le_trans local0 (ler_wpM2r bp price)).
have next : paid i.+1 (cost k).
  by apply: induction; rewrite addSn -addnS.
have pos := @aer_node_positive R C K e k cn kn en.
have [v [cap step]] := @large i below (cost k) pos next x r state size w wt.
apply: (@aer_node_step R C K e k _ v _ c1 kn en bp cap)=> signed.
apply: (le_trans (step signed)).
by rewrite lerDl divr_ge0 ?mulr_ge0 ?ler0n.
Qed.

(** Source for [aer_separation_root_price]: blueprint
    eq:ct:separated-estimate. The global charge on the
    fourfold enlargement suffices for initialisation. *)
Theorem aer_separation_root_price (x : X) (P : R) :
  1 <= D -> 0 <= J -> 0 <= f -> rb/T^+2 <= 1 ->
  0 <= P -> P+1 <= N -> 2*(2*C+K) <= T ->
  cb x 4 `<=` Z -> (mass x 1 <= d%:E)%E -> maj x 1 u ->
  forall w, test x 1 w -> I w <= pow T (-P)*d.
Proof.
move=> d1 jn fn low pn order big room mass0 list0 w wt.
have [root cap] := @aer_separation_initial R n j q Z tau a D J b T f maj u x
  mt an d1 jn t1 fn low room mass0 list0.
have paid0 := @aer_separation_descent depth 0%N (add0n _) x 1 root w wt.
exact (@aer_node_root R C K N P T d _ _ (le_trans ler01 c1) kn pn order t1
  big (ltW (real_exponential_positive laws _))
  (aer_separation_budget_positive x ler01) cap paid0).
Qed.
End SeparationDescent.
