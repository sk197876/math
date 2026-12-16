(** OpenAI (2026), Proposition 4.3. Apply the induction
    hypothesis on the comparison balls. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm MetricClosedBalls MeasureUP MeasureBasic RealExponentialUP
  RealExponentialSealed RealExponentialLaws RealPower.
From OpenAI2026aer Require Import ListMatching SeparationChain
  SeparationDepth SeparationEnvelope SeparationPrice SeparationFloor
  InwardSignedWeight SeparationLineage.

From OpenAI2026aer Require Import SeparationVisitScale SeparationMesh.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SeparationCells.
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


Local Notation h := (@aer_separation_mesh R T).
Local Notation bill i u := (D*u^+n*env ((2*i)%N).+2 u).
Local Notation path := (fun (i:nat) (x:X) (r:R) (y:X) (s:R) =>
  forall z t, s <= t <= r ->
    cb z (4*t) `<=` (cb x (4*r) `&` cb y (8*t)) ->
    (mass z t <= (bill i t)%:E)%E).
Hypotheses (n2 : 2 <= N) (t4 : 40 <= T) (x2 : 2 <= L T) (poly : (L T)^+201 <= b).
Hypothesis refine0 : forall i x r y s,
  (i < depth)%N -> node i x r -> mdist x y <= 2*r ->
  d <= s -> 2*s <= r -> rb/T^+2 <= s -> rb/T^+4 <= s ->
  path i x r y s -> node i.+1 y s.
Hypothesis small : forall i, (i <= depth)%N ->
  forall x r, node i x r -> r <= limit ->
    forall w, test x r w -> I w <= eta*budget x r.

(** Source for [aer_separation_cells]: blueprint
    eq:ct:child-contact-bound. A contact at the bottom
    gives a small descendant even in the last generation. *)
Theorem aer_separation_cells i p x r s :
  (i < depth)%N -> paid i.+1 p -> node i x r -> rb <= s <= r/pow T (4*N) ->
  forall y, mdist x y <= 2*r -> path i x r y (h s) ->
    forall w, test y (h s) w ->
      I w <= p*budget y (h s) /\ (rb = s -> I w <= eta*budget y (h s)).
Proof.
move=> idx step state sr y near chain w wt.
have [_ _ _ _ [_ room cap fixed low]] :=
  @aer_separation_visit_scale R N T b r s n2 t4 x2 poly sr.
have next := @refine0 i x r y (h s) idx state near low room cap fixed chain.
split; first exact (step y (h s) next w wt).
move=> eqn; apply: (@small i.+1 idx y (h s) next _ w wt).
have t1 : 1 <= T by move: t4; lra.
have tp := lt_le_trans ltr01 t1.
have ap : 0 < rb := real_exponential_positive laws _.
have en : 1 <= pow T (10*N).
  have lg : 0 <= L T by move: x2; lra.
  rewrite (real_power_positive_base _ tp) -[leLHS](real_exponential_zero laws) real_exponential_order.
  exact (mulr_ge0 (mulr_ge0 (ler0n R 10) (le_trans (ler0n R 2) n2)) lg).
rewrite -eqn /h /aer_separation_mesh.
apply: (le_trans _ (ler_peMl (ltW ap) en)).
rewrite ler_pdivrMr ?exprn_gt0 //.
exact (ler_peMr (ltW ap) (exprn_ege1 2 t1)).
Qed.
End SeparationCells.
