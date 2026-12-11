(** Federer (1969), 4.1.29, p. 387, separability argument:
    a countable family dense for the original source cost has
    dense image under an onto map with the derived uniform
    difference estimate. This elementary transfer permits a
    seminorm source and zero bound. Its actual current-space
    application supplies both the countable family and the bound. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets cardinality reals topology.
From Federer Require Import MetricClosedBalls.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [seminorm_controlled_onto_separable]:
    the countable-image step of the printed separability proof,
    supporting 4.1.29, p. 387. No completeness or positive
    norm on the source is required, and the target metric
    is the original metric supplied to the theorem. *)
Theorem seminorm_controlled_onto_separable
    (R : realType) (V : lmodType R) (J : V -> R)
    (Y : metricType R) (f : V -> Y) (c : R) (hC : 0<=c)
    (A : set V) (hCountable : countable A)
    (hApprox : forall v, forall epsilon : R, 0<epsilon ->
      exists w, A w /\ J (v-w)<epsilon)
    (hOnto : forall y, exists v, f v=y)
    (hControl : forall v w, mdist (f v) (f w)<=c*J (v-w)) :
  exists D : set Y, countable D /\ dense D.
Proof.
exists (f @` A); split.
- exact: (sub_countable (card_image_le f A) hCountable).
move=> O [y hy] hOpen.
have hNeighbourhood : nbhs y O.
  rewrite openE in hOpen; exact: (hOpen y hy).
have [epsilon hEpsilon hBall] :=
  proj1 (metricType_numDomainType.nbhs_mdistP y O) hNeighbourhood.
have hCOne : 0<c+1.
  apply: (lt_le_trans (@ltr01 R)); by rewrite lerDr.
pose delta := epsilon/(c+1).
have hDelta : 0<delta := divr_gt0 hEpsilon hCOne.
have [v hValue] := hOnto y.
have [w [hw hNear]] := @hApprox v delta hDelta.
have hEstimate := @hControl v w.
rewrite hValue in hEstimate.
have hEnlarge : c*J (v-w)<=c*delta.
  exact: (@ler_wpM2l R c hC _ _ (ltW hNear)).
have hEndpoint : (c+1)*delta=epsilon.
  by rewrite /delta mulrC divfK ?gt_eqF.
have hStrict : c*delta<epsilon.
  by rewrite -hEndpoint mulrDl mul1r ltrDl.
exists (f w); split.
- apply: hBall; exact: (le_lt_trans (le_trans hEstimate hEnlarge) hStrict).
- by exists w.
Qed.
