(** Federer (1969), 5.2.3, p. 536: squared L² norms
    converge when regularization converges uniformly on the
    common compact support. Apply the energy limit to the
    inner-product form in both slots. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import InnerProductUP InnerMetric InnerNorm HilbertFormCompactness
  MeasureUP MeasureSubsetIntegral SummableRealFunctionUP SymmetricOperatorNorm
  EllipticSystemForms EllipticInnerTwoForm EllipticEnergySeqLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_squared_integrals_compact_uniform_limit]:
    the derivative and undifferentiated square terms in the
    shifted coercivity of Federer 5.2.3, p. 536. *)
Theorem elliptic_squared_integrals_compact_uniform_limit
    (R : realType) (X : choiceType) (V : lmodType R)
    (B : V -> V -> R) (hB : is_inner_product B)
    (U K : set X) (mu : set X -> \bar R) (hm : is_measure mu) (mass : R)
    (g : nat -> X -> V) (f : X -> V) (b : nat -> R) (a F : R) :
  measure_measurable mu K -> mu K=mass%:E -> 0<=F ->
  (forall x, K x -> inner_norm hB (f x)<=F) ->
  (forall i x, U x -> ~K x -> g i x=0 /\ f x=0) ->
  is_measure_subset_integral mu U (real_total_integrand (fun x=>inner_norm hB (f x)^+2)) a%:E ->
  (forall i, is_measure_subset_integral mu U
    (real_total_integrand (fun x=>inner_norm hB (g i x)^+2)) (b i)%:E) ->
  (forall e : R, 0<e -> exists J : nat, forall i, (J<=i)%N ->
    forall x, K x -> inner_norm hB (g i x-f x)<e) ->
  forall e : R, 0<e -> exists J : nat, forall i, (J<=i)%N -> `|b i-a|<e.
Proof.
move=> hK hMass hF hBd hOff hI hIn hNear.
have [A [hA hABound]] := @elliptic_inner_two_form_exists R V B hB.
pose N := inner_norm hB.
have hSq (q : X -> V) : (fun x=>elliptic_form_value A (q x) (q x)) = (fun x=>N (q x)^+2).
  by apply: funext=> x; rewrite hA inner_norm_sqr.
apply: (@elliptic_energy_compact_uniform_limit R X V N (inner_norm_real_norm hB)
  U K mu hm hK mass hMass (fun _=>A) 1 ler01 (fun _ _=>hABound)
  g g f f F F a b hF hF).
- by move=> x hx; split; exact: hBd x hx.
- exact: hOff.
- by rewrite hSq.
- by move=> i; rewrite hSq; exact: hIn.
move=> e he; have [J hJ] := hNear e he.
by exists J=> i hi x hx; split; exact: hJ i hi x hx.
Qed.
