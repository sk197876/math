(** MK2, Lemma 4.4. The continuous right inverse agrees
    locally with the class-one inverse produced by the
    inverse function theorem. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP NormMetric EuclideanOwnNormCompleteness
  NormDifferentialUP NormClassOneUP NormClassOneRestriction NormClassOneInverseBall
  NormClassOneInverse NormOpenDomainLaws NormOpenPreimage NormBoundedLinearTopology
  NormDifferentialLinear.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightLocalInverse.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation GN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XP := (real_norm_metric_space GN).

Lemma mk2_height_local_continuous_right_inverse (V U : set XP) (F G : X -> X) (D : X -> H) c :
  is_norm_class_one_field N N V F D -> norm_class_zero N N U G -> U c ->
  (forall y, U y -> V (G y) /\ F (G y) = y) ->
  (forall y, U y -> exists E : H, norm_bounded_linear N N E /\
    cancel (D (G y)) E /\ cancel E (D (G y))) ->
  exists W : set XP, U c /\ W c /\ W `<=` U /\ norm_class_one N N W G.
Proof.
move=> hF hG hc hFG hInvertible.
have [E [hE [hED hDE]]] := hInvertible c hc.
have [r [s [K [hr [_ [_ [_ [_ [hInj _]]]]]]]]] :=
  @norm_class_one_inverse_ball R X X N N GN GN (@euclidean_own_norm_complete R n)
    V F D (G c) E hF (hFG c hc).1 hE hED hDE.
pose ball := [set x : XP | N (x-G c) < r].
have hBall : open ball.
  rewrite openE=> x hx.
  apply/(@norm_domain_interior_neighbourhood R X N GN).
  exact: (@norm_open_ball_domain_interior R X N GN (G c) r x hx).
pose W := [set y : XP | U y /\ ball (G y)].
have hcW : W c by split=> //; rewrite /ball /= subrr inner_norm0.
have hW : open W := @norm_class_zero_open_preimage R X X N N GN GN U ball G hG hBall.
pose A := (V `&` (F @^-1` W)) `&` ball.
have hA : open A.
  apply: openI=> //.
  exact: (@norm_class_zero_open_preimage R X X N N GN GN V W F (norm_class_one_zero hF) hW).
have hAin x (hx : A x) : norm_domain_interior N A x.
  apply/(@norm_domain_interior_neighbourhood R X N GN).
  exact: open_nbhs_nbhs (conj hA hx).
have hFGA x (hx : A x) : W (F x) /\ G (F x) = x.
  split; first exact hx.1.2.
  have hy : W (F x) := hx.1.2.
  exact (hInj (G (F x)) x (ltW hy.2) (ltW hx.2) (hFG _ hy.1).2).
have hGFW y (hy : W y) : A (G y) /\ F (G y) = y.
  split; last exact (hFG y hy.1).2.
  split; last exact hy.2.
  split; first exact (hFG y hy.1).1.
  change (W (F (G y))); by rewrite (hFG y hy.1).2.
have hExists x : exists L : H, A x ->
    norm_bounded_linear N N L /\ cancel (D x) L /\ cancel L (D x).
  case: (pselect (A x))=> hx; last by exists 0=> h; exfalso; exact: hx h.
  have [L hL] := hInvertible (F x) (hFGA x hx).1.1.
  exists L=> _; by rewrite -(hFGA x hx).2.
have [L hL] := choice hExists.
have hFA := @norm_class_one_field_open_restriction R X X N N V A F D
  (fun x hx=>hx.1.1) hAin hF.
exists W; split=> //; split=> //; split; first by move=> y [hy _].
exact (@norm_class_one_inverse R X X N N GN GN (@euclidean_own_norm_complete R n)
  A W F G D L hFA (fun x hx=>(hL x hx).1)
  (fun x hx=>(hL x hx).2.1) (fun x hx=>(hL x hx).2.2) hFGA hGFW).
Qed.
End HeightLocalInverse.
