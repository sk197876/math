(** OpenAI (2026), Lemma 4.1. A probability vector supported
    on the maximisers of its own affine payoff. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology.
From Federer Require Import Bilinear InnerProductUP InnerNorm
  InnerNormInequalities InnerMetric GrassmannAbbreviations
  EuclideanInnerProduct EuclideanCoordinateLoneBound
  FiniteCoordinates CoordinateProjection EuclideanConvexNearestMapExistence
  EuclideanConvexNearestMapLaws.
From OpenAI2026aer Require Import ContactFixed ContactSimplex.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Finite.
Variables (R : realType) (p : nat).
Local Notation n := p.+1.
Local Notation X := (R_n R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hB).
Local Notation e := (@coordinate_basis R n).
Local Notation D := (@aer_contact_simplex R n).

Local Lemma positive_maximum (x y : X) :
    D x -> (forall j, y j <= B y x) ->
    forall i, 0 < x i -> forall j, y j <= y i.
Proof.
move=> [pos one] le i hi j; apply: le_trans (le j) _.
pose a := B y x.
have sum0 : \sum_k ((a - y k) * x k) = 0.
  under eq_bigr do rewrite mulrBl.
  by rewrite sumrB -mulr_sumr one mulr1 /a /euclidean_inner_product subrr.
have all k : 0 <= (a - y k) * x k.
  by rewrite mulr_ge0 ?subr_ge0.
have term : (a - y i) * x i <= 0.
  rewrite -sum0 (bigD1 i) //= lerDl.
  apply: sumr_ge0=> k _; exact: all.
by rewrite -(mul0r (x i)) (ler_pM2r hi) subr_le0 in term.
Qed.

(** Source for [aer_contact_finite_lipschitz]: blueprint ct:new-finite.
    For Lipschitzian payoffs a single projection suffices. At a fixed
    point of the projection of x + F(x) onto the simplex the
    variational inequality bounds each coordinate of F(x) by
    their weighted mean. *)
Theorem aer_contact_finite_lipschitz (F : X -> X) (L : R) :
    0 <= L -> (forall x y, N (F x - F y) <= L * N (x-y)) ->
    exists x, D x /\ forall i, 0 < x i -> forall j, F x j <= F x i.
Proof.
move=> l0 lip.
have [P hp] := @euclidean_convex_nearest_map_exists R n D
  (@aer_contact_simplex_closed R n)
  (ex_intro _ (e ord0) (@aer_contact_vertex R n ord0)).
have cv := @aer_contact_simplex_convex R n.
pose g (x : X) := P (x + F x).
have range x : D (g x) := @euclidean_convex_nearest_map_range
  R n D P hp (x + F x).
have bound x : N (g x) <= 1 := aer_contact_simplex_bound (range x).
have base : 0 <= 1 + L by rewrite addr_ge0.
have glip x y : N (g x - g y) <= (1+L) * N (x-y).
  apply: le_trans (@euclidean_convex_nearest_map_nonexpanding
    R n D P hp cv _ _) _.
  rewrite opprD addrACA mulrDl mul1r.
  exact: le_trans (inner_norm_triangle hB _ _) (lerD (lexx _) (lip x y)).
have [x fixx] := @aer_contact_fixed R p g bound (1+L) base glip.
have hx : D x by have h := range x; rewrite fixx in h.
exists x; split=> //; apply: positive_maximum hx _ => j.
have v := @euclidean_convex_nearest_map_variational R n D P hp cv
  (x + F x) (e j) (@aer_contact_vertex R n j).
rewrite /g in fixx.
by rewrite fixx [x+_]addrC addrK (bilBr (inner_bilinear hB))
  euclidean_inner_basis subr_ge0 in v.
Qed.

(** Source for [aer_contact_finite]: blueprint ct:new-selfmax.
    The finite sets in the proof have payoffs affine in the weights.
    This is the instance of ct:new-finite used there. *)
Theorem aer_contact_finite (u : 'I_n -> R) (G : 'I_n -> 'I_n -> R) :
    exists x : X, D x /\ forall i, 0 < x i -> forall j,
      u j + \sum_k G j k * x k <= u i + \sum_k G i k * x k.
Proof.
pose row i : X := [ffun k => G i k].
pose F (x : X) : X := [ffun i => u i + B (row i) x].
pose L := \sum_i N (row i).
have l0 : 0 <= L by apply: sumr_ge0=> i _; exact: inner_norm_nonnegative.
have lip x y : N (F x - F y) <= L * N (x-y).
  apply: le_trans (euclidean_coordinate_lone_bound _) _.
  rewrite /L mulr_suml; apply: ler_sum=> i _.
  rewrite /F !ffunE.
  change (`|u i + B (row i) x - (u i + B (row i) y)| <=
          N (row i) * N (x-y)).
  rewrite opprD addrACA subrr add0r -(bilBr (inner_bilinear hB)).
  exact: inner_cauchy.
have [x [hx h]] := @aer_contact_finite_lipschitz F L l0 lip.
exists x; split=> // i hi j.
have le := h i hi j.
have val k : F x k = u k + \sum_t G k t * x t.
  rewrite /F ffunE /euclidean_inner_product /row; congr (_ + _).
  by apply: eq_bigr=> t _; rewrite ffunE.
by rewrite !val in le.
Qed.
End Finite.
