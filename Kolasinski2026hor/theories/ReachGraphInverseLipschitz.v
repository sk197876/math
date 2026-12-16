(** MK2, Corollary 3.17. The inverse positive metric is
    Lipschitz along the base path, since its operator norm
    is at most one. This yields a Lipschitz velocity from
    the Lipschitz representative of the momentum. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities EuclideanHomOperator HomSpaceTopology FiniteCoordinates.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ReachGraphInverseLipschitz.
Variables (R : realType) (m : nat).
Local Notation V := (R_n R m).
Local Notation B := (Hom V V).
Local Notation hV := (@euclidean_inner_productP R m).
Local Notation PV := (@euclidean_inner_product R m).
Local Notation N := (inner_norm hV).
Local Notation ON := (@euclidean_operator_norm R m m).
Local Notation bound := (@hom_operator_norm_bound R V V PV PV hV hV m
  (@coordinate_basis R m) (@coordinate_basisP R m)).

Lemma mk2_inverse_positive_metric_difference (A B0 I J : B) :
  cancel A I -> cancel I A -> cancel B0 J -> cancel J B0 ->
  ON I<=1 -> ON J<=1 ->
  forall x, N (I x-J x) <= ON (B0-A)*N x.
Proof.
move=> hAI hIA hBJ hJB hI hJ x.
have hEval (T : B) z : ON T <= 1 -> N (T z)<=N z.
  move=> h; apply: le_trans (bound T z) _.
  by rewrite -{2}(mul1r (N z)); apply: ler_wpM2r; first exact: inner_norm_nonnegative.
have he : I x-J x = I ((B0-A) (J x)).
  change (I x-J x=I (B0 (J x)-A (J x))).
  by rewrite (linB (hom_linear I)) hJB hAI.
rewrite he; apply: le_trans (hEval I _ hI) _.
apply: le_trans (bound (B0-A) (J x)) _.
apply: ler_wpM2l; last exact: hEval J _ hJ.
exact: (@hom_operator_norm_nonnegative R V V PV PV hV hV m
  (@coordinate_basis R m) (@coordinate_basisP R m)).
Qed.

Lemma mk2_graph_velocity_from_lipschitz_momentum (g inv : R -> B) (P : R -> V) C M L :
  0<=C -> 0<=M -> 0<=L ->
  (forall s t, ON (g s-g t) <= C*`|s-t|) ->
  (forall s, cancel (g s) (inv s) /\ cancel (inv s) (g s) /\ ON (inv s)<=1) ->
  (forall t, N (P t)<=M) ->
  (forall s t, N (P s-P t)<=L*`|s-t|) ->
  forall s t, N (inv s (P s)-inv t (P t)) <= (L+C*M)*`|s-t|.
Proof.
move=> hC hM hL hG hInv hP hLip s t.
have [hIs [hGs hIs1]] := hInv s.
have [hIt [hGt hIt1]] := hInv t.
have he : inv s (P s)-inv t (P t) =
    inv s (P s-P t)+(inv s (P t)-inv t (P t)).
  by rewrite (linB (hom_linear (inv s))) addrA addrNK.
rewrite he; apply: le_trans (inner_norm_triangle hV _ _) _.
have h1 : N (inv s (P s-P t)) <= L*`|s-t|.
  apply: le_trans (bound (inv s) (P s-P t)) _.
  have h := ler_wpM2r (inner_norm_nonnegative hV (P s-P t)) hIs1.
  by rewrite mul1r in h; exact: le_trans h (hLip s t).
have h2 : N (inv s (P t)-inv t (P t)) <= C*M*`|s-t|.
  apply: le_trans (@mk2_inverse_positive_metric_difference (g s) (g t) (inv s) (inv t)
    hIs hGs hIt hGt hIs1 hIt1 (P t)) _.
  have hNorm0 := @hom_operator_norm_nonnegative R V V PV PV hV hV m
    (@coordinate_basis R m) (@coordinate_basisP R m) (g t-g s).
  have h := ler_pM hNorm0 (inner_norm_nonnegative hV (P t)) (hG t s) (hP t).
  by rewrite distrC -mulrA [`|s-t|*M]mulrC mulrA in h.
rewrite mulrDl; exact: lerD h1 h2.
Qed.
End ReachGraphInverseLipschitz.
