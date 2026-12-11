(** Federer (1969), 4.1.29, p. 387, separability assertion:
    transfer countable approximation from a separable metric image
    to an original seminorm distance. The hereditary separability
    theorem used here is 2.8.18, p. 152. This supporting law
    states its image estimate explicitly; the later current-space
    application must derive that estimate and the separable image. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets cardinality reals topology.
From Federer Require Import MetricSubsetBackground MetricSubsetSeparability
  MetricClosedBalls.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [metric_image_countable_approximation]:
    a countable dense family for the controlled original distance,
    supporting separability in 4.1.29, p. 387. The set Q
    may be empty and its distance may be only a seminorm.
    Every selected representative remains in Q; no completeness,
    closedness or positive-measure assumption is made. *)
Theorem metric_image_countable_approximation
    (R : realType) (V : lmodType R) (N : V -> R) (Q : set V)
    (Y : metricType R) (E : V -> Y) (c : R) (hC : 0<=c)
    (hSeparable : exists D : set Y, countable D /\ dense D)
    (hBound : forall v w, Q v -> Q w -> N (v-w)<=c*mdist (E v) (E w)) :
  exists A : set V, countable A /\ A `<=` Q /\
    forall v, Q v -> forall epsilon : R, 0<epsilon ->
      exists w, A w /\ N (v-w)<epsilon.
Proof.
pose Image := E @` Q.
pose Z := [the metricType R of metric_subset Image].
have [H [hCountable hDense]] := @metric_subset_separable R Y Image hSeparable.
have hChoice (z : Z) : exists w : V, Q w /\ E w=val z.
  have [w hw hEqual] := set_valP z.
  by exists w.
pose pick (z : Z) := projT1 (cid (hChoice z)).
have hPick z := projT2 (cid (hChoice z)).
exists (pick @` H); split.
- exact: (sub_countable (card_image_le pick H) hCountable).
split.
- move=> w [z hz <-]; exact: (hPick z).1.
move=> v hv epsilon hEpsilon.
have hCOne : 0<c+1.
  apply: (lt_le_trans (@ltr01 R)); by rewrite lerDr.
pose delta := epsilon/(c+1).
have hDelta : 0<delta := divr_gt0 hEpsilon hCOne.
have hImage : Image (E v) by exists v.
pose y : Z := @exist Y (fun y => y \in Image) (E v) (mem_set hImage).
pose Ball : set Z := [set z | mdist y z<delta].
have hOpen : @open Z Ball := @metric_open_ball_open R Z y delta.
have hNonempty : Ball !=set0.
  exists y; change (is_true (@mdist R Z y y < delta)).
  by rewrite mdistxx.
have [z [hNear hz]] := hDense Ball hNonempty hOpen.
exists (pick z); split; first by exists z.
change (is_true (@mdist R Y (E v) (val z)<delta)) in hNear.
have hControl := @hBound v (pick z) hv (hPick z).1.
rewrite (hPick z).2 in hControl.
have hEnlarge : c*mdist (E v) (val z)<=c*delta.
  exact: (@ler_wpM2l R c hC _ _ (ltW hNear)).
have hEndpoint : (c+1)*delta=epsilon.
  by rewrite /delta mulrC divfK ?gt_eqF.
have hStrict : c*delta<epsilon.
  by rewrite -hEndpoint mulrDl mul1r ltrDl.
exact: (le_lt_trans (le_trans hControl hEnlarge) hStrict).
Qed.
