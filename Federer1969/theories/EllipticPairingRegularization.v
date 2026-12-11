(** Federer (1969), 5.2.3, p. 536: the pairing with an
    original L² source passes to a compactly supported
    uniformly convergent sequence of tests. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Bilinear InnerProductUP InnerMetric InnerNorm LinearBasis
  PartialFunctionUP PartialFunctionBasic PartialExtendedArithmetic
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralAddition MeasureIntegralNegation MeasureIntegralNegationLaw MeasureIntegralUniqueness
  MeasurableFunctionUP EllipticL2 EllipticL2PairingBound
  EllipticUniformL2Bound EllipticPairingGraphs.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PairingRegularization.
Variable R : realType.
Variable X : choiceType.
Variable V : lmodType R.
Variable B : V -> V -> R.
Hypothesis hB : is_inner_product B.
Local Notation T := (inner_metric_space hB).
Local Notation N := (inner_norm hB).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable F : partial_function X T.
Local Notation P := (fun (g : X -> V) =>
  elliptic_inner_product_field B F (partial_function_total g)).
Local Notation pair := (fun (g : X -> V) (a : R) =>
  elliptic_l2_pairing mu B F (partial_function_total g) a%:E).

(** Source for [elliptic_pairing_total_test_subtraction]:
    linearity in the test with the original partial L² source,
    used in the regularization on p. 536 of Federer 5.2.3. *)
Lemma elliptic_pairing_total_test_subtraction (f g : X -> V) (a b : R) :
  pair f a -> pair g b -> pair (fun x => f x-g x) (a-b).
Proof.
move=> ha hb.
have hNeg := @measure_integral_negation R X mu hm (P g) b%:E hb.
have hSum := @measure_integral_add R X mu hm (P f) (partial_extended_function_negate (P g))
  a%:E (-b)%:E (a-b)%:E ha hNeg erefl.
apply: (@measure_integral_graph_equivalent R X mu _ _ _ _ hSum)=> x z.
split.
- move=> hz.
  have [a0 [b0 [ha0 [hb0 hValue]]]] :=
    (@partial_extended_function_add_graph R X (P f) (partial_extended_function_negate (P g)) x z).1 hz.
  have [u [hu hu0]] := (elliptic_right_total_pairing_graph B F f x a0).1 ha0.
  case: hb0=> b1 [hb1 hb0].
  have [v [hv hv0]] := (elliptic_right_total_pairing_graph B F g x b1).1 hb1.
  have he : v = u := partial_function_single_valued hv hu.
  subst v a0 b1 b0.
  apply/(elliptic_right_total_pairing_graph B F (fun y => f y-g y) x z).
  exists u; split=> //.
  by rewrite (bilBr (inner_bilinear hB)); move: hValue=> [<-].
- move=> hz.
  have [u [hu <-]] := (elliptic_right_total_pairing_graph B F (fun y => f y-g y) x z).1 hz.
  apply/partial_extended_function_add_graph.
  exists (B u (f x))%:E, (-(B u (g x)))%:E; split.
  + apply/(elliptic_right_total_pairing_graph B F f x _); by exists u.
  + split; last by rewrite (bilBr (inner_bilinear hB)).
    exists (B u (g x))%:E; split; last by rewrite EFinN.
    apply/(elliptic_right_total_pairing_graph B F g x _); by exists u.
Qed.

Variable d : nat.
Variable e : 'I_d -> V.
Hypothesis he : is_basis e.
Variable K : set X.
Variable mass a : R.
Hypothesis hK : measure_measurable mu K.
Hypothesis hMass : mu K = mass%:E.
Hypothesis hF : is_measure_measurable_function mu F.
Hypothesis hFa : elliptic_l2_norm mu F = a%:E.

(** Source for [elliptic_pairing_compact_uniform_limit]:
    the Ω and χ terms in the class-one regularization
    argument of Federer 5.2.3, p. 536. The estimate is the
    uniform test error times the square-root support mass
    and the original L² norm of the source. *)
Theorem elliptic_pairing_compact_uniform_limit (g : nat -> X -> V) (f : X -> V)
    (b : nat -> R) (c : R) :
  pair f c -> (forall n, pair (g n) (b n)) ->
  (forall n, is_measure_measurable_function mu
    (partial_function_total (fun x => (g n x-f x:T)))) ->
  (forall n, measure_almost_everywhere mu [set x | ~ K x -> g n x=f x]) ->
  (forall eps : R, 0<eps -> exists L : nat, forall n, (L<=n)%N ->
    forall x, K x -> N (g n x-f x) < eps) ->
  forall eps : R, 0<eps -> exists L : nat, forall n, (L<=n)%N -> `|b n-c| < eps.
Proof.
move=> hPair hPn hMeas hOff hNear eps heps.
have ha : 0<=a.
  have h := elliptic_l2_norm_nonnegative hm hF.
  by rewrite hFa lee_fin in h.
pose C := a * Num.sqrt mass.
have hC : 0<=C := mulr_ge0 ha (sqrtr_ge0 _).
have hC' : 0<C+1 by lra.
pose eta := eps / (C+1).
have hEta : 0<eta by rewrite /eta divr_gt0.
have [L hL] := hNear eta hEta.
exists L=> n hn.
pose t x := g n x-f x.
pose Tn := partial_function_total (fun x => (t x:T)).
have hBd x v : partial_function_graph Tn x v -> K x -> N v<=eta.
  move=> hv hx; change (t x=v) in hv.
  rewrite -hv; exact: ltW (hL n hn x hx).
have hOffT : measure_almost_everywhere mu
    [set x | forall v, partial_function_graph Tn x v -> ~ K x -> v=0].
  apply: (measure_almost_everywhere_mono hm _ (hOff n))=> x hx v hv hKx.
  change (t x=v) in hv.
  by rewrite -hv /t (hx hKx) subrr.
have [N2 [hN2 [_ hN2bound]]] :=
  @elliptic_l2_uniform_finite_support_bound R X V B hB mu hm K mass eta
    Tn hK hMass hEta (hMeas n) hBd hOffT.
have [p [hp hpB]] := @elliptic_l2_pairing_bound R X V B hB d e he mu hm F Tn a N2
  hF (hMeas n) hFa hN2.
have hD := elliptic_pairing_total_test_subtraction (hPn n) hPair.
have hSame := EFin_inj (measure_integral_unique hD hp).
rewrite hSame.
have hUpper := le_trans hpB (ler_wpM2l ha hN2bound).
have hEq : a * (eta * Num.sqrt mass) = eta * C by rewrite /C; ring.
rewrite hEq in hUpper.
have hFin : eta * (C+1) = eps by rewrite /eta divfK // gt_eqF.
rewrite mulrDr mulr1 in hFin.
lra.
Qed.
End PairingRegularization.
