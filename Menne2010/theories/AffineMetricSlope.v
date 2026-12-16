(** Menne (2010), 2.2, p. 374.
    The punctured difference quotients of an affine
    multiple-valued map have the same least
    nonnegative bound at every sufficiently small
    radius. This bound is the global Lipschitz
    constant. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerMetric InnerNorm Hom HomInner HomSpaceTopology HomOperatorNorm OperatorNorm
  ExtendedRealBounds.
From Menne2010 Require Import MultiplePoints MatchingMetric
  AffineMultiplePoints AffineSheetNorm AffineMatchingSlope.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AffineMetricSlope.
Variables (R : realType) (n m Q : nat).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation EX := (R_n R n).
Local Notation EY := (R_n R m).
Local Notation N := (inner_norm P).
Variables (values : 'I_Q -> EY) (linear : 'I_Q -> Hom EX EY).
Local Notation f := (menne_affine_multiple_point values linear).

Definition menne_affine_quotient_level (a : EX) (r : R) : set (\bar R) :=
  [set 0%E] `|` [set t | exists v : EX, (0 < N v < r) /\
      t = (menne_matching_distance (f (a+v)) (f a) / N v)%:E].

Definition menne_affine_metric_slope (a : EX) :=
  extended_real_inf [set t | exists r : R, 0 < r /\
    t = extended_real_sup (menne_affine_quotient_level a r)].

Definition menne_affine_global_quotients : set (\bar R) :=
  [set 0%E] `|` [set t | exists x y : EX, 0 < N (x-y) /\
      t = (menne_matching_distance (f x) (f y) / N (x-y))%:E].

Local Lemma menne_affine_global_quotient_bound (L : R) :
  0 <= L ->
  (forall z, menne_affine_global_quotients z -> (z <= L%:E)%E) <->
  (forall x y : EX, menne_matching_distance (f x) (f y) <= L * N (x-y)).
Proof.
move=> nonnegative_L; split.
- move=> bounded x y.
  case: (eqVneq x y)=> [->|distinct].
  + by rewrite subrr inner_norm0 mulr0 menne_matching_distancexx.
  + have positive_norm : 0 < N (x-y) by rewrite inner_norm_gt0 subr_eq0.
    have h := bounded (menne_matching_distance (f x) (f y) / N (x-y))%:E.
    have q : menne_affine_global_quotients
        (menne_matching_distance (f x) (f y) / N (x-y))%:E by right; exists x,y.
    by move: (h q); rewrite lee_fin ler_pdivrMr.
- move=> bounded _ [->|[x [y [positive_norm ->]]]].
  + by rewrite lee_fin.
  + by rewrite lee_fin ler_pdivrMr //; exact: bounded.
Qed.

Theorem menne_affine_metric_slope_bound (a : EX) (L : R) :
  0 <= L ->
  (menne_affine_metric_slope a <= L%:E)%E <->
  (forall x y : EX, menne_matching_distance (f x) (f y) <= L * N (x-y)).
Proof.
move=> nonnegative_L.
have level_bound r b : 0 < r -> 0 <= b ->
    (extended_real_sup (menne_affine_quotient_level a r) <= b%:E)%E ->
    forall x y : EX, menne_matching_distance (f x) (f y) <= b * N (x-y).
  move=> positive_r nonnegative_b upper.
  apply: (proj1 (menne_affine_lipschitz_bound_at values linear a nonnegative_b)).
  exists r; split; first exact: positive_r.
  move=> v small.
  case: (eqVneq v 0)=> [->|different].
  - by rewrite addr0 inner_norm0 mulr0 menne_matching_distancexx.
  - have pos_norm : 0 < N v by rewrite inner_norm_gt0.
    have h : menne_affine_quotient_level a r
        (menne_matching_distance (f (a+v)) (f a) / N v)%:E.
      by right; exists v; split=> //; rewrite pos_norm small.
    have upper_quotient := le_trans (extended_real_sup_upper h) upper.
    by move: upper_quotient; rewrite lee_fin ler_pdivrMr.
have sup_pointwise r : 0 < r ->
    (extended_real_sup menne_affine_global_quotients <=
      extended_real_sup (menne_affine_quotient_level a r))%E.
  move=> positive_r.
  pose z := extended_real_sup (menne_affine_quotient_level a r).
  have zero_in_level : menne_affine_quotient_level a r 0%E by left.
  have nonnegative_z : (0 <= z)%E := extended_real_sup_upper zero_in_level.
  case: (eqVneq z +oo%E)=> [infinite|finite].
  - by rewrite -/z infinite leey.
  have fin_z : z \is a fin_num by rewrite (ge0_fin_numE nonnegative_z) ltey.
  have eq_z := fineK fin_z.
  have nonnegative_fine : 0 <= fine z by move: nonnegative_z; rewrite -eq_z lee_fin.
  rewrite -/z -eq_z; apply: extended_real_sup_least.
  apply: (proj2 (menne_affine_global_quotient_bound nonnegative_fine)).
  apply: (@level_bound r (fine z) positive_r nonnegative_fine).
  by change (is_true ((z <= (fine z)%:E)%E)); rewrite eq_z.
split.
- move=> slope.
  have global_upper : (extended_real_sup menne_affine_global_quotients <=
      menne_affine_metric_slope a)%E.
    apply: extended_real_inf_greatest=> _ [r [positive_r ->]].
    exact: sup_pointwise positive_r.
  apply: (proj1 (menne_affine_global_quotient_bound nonnegative_L))=> z hz.
  exact: le_trans (extended_real_sup_upper hz) (le_trans global_upper slope).
- move=> global.
  apply: le_trans _ (_ : (extended_real_sup (menne_affine_quotient_level a 1) <= L%:E)%E).
  + apply: extended_real_inf_lower; exists 1; by split=> //; exact: ltr01.
  + apply: extended_real_sup_least=> z [->|[v [/andP [positive_v small_v] ->]]].
    * by rewrite lee_fin.
    * rewrite lee_fin ler_pdivrMr //.
      by have h := global (a+v) a; rewrite addrAC subrr add0r in h.
Qed.

Theorem menne_affine_metric_slope_hilbert_upper (a : EX) :
  (0 <= menne_affine_metric_slope a <= (menne_affine_seminorm linear)%:E)%E.
Proof.
apply/andP; split.
- apply: extended_real_inf_greatest=> _ [r [_ ->]].
  apply: extended_real_sup_upper; by left.
have nonnegative_seminorm : 0 <= menne_affine_seminorm linear := sqrtr_ge0 _.
apply: (proj2 (menne_affine_metric_slope_bound a nonnegative_seminorm))=> x y.
apply: le_trans (menne_affine_matching_upper values linear x y) _.
pose v := x-y.
pose C := @euclidean_inner_productP R m.
pose basis := @coordinate_basisP R n.
pose H i := hom_norm P C basis (linear i).
have bound_i i : inner_norm C (linear i v) <= H i * N v.
  have h := @hom_operator_norm_bound R EX EY _ _ P C n _ basis (linear i) v.
  have compare : hom_operator_norm P C basis (linear i) <= H i.
    exact: (hom_operator_norm_comparison P C basis (linear i)).1.
  have weighted := ler_wpM2r (inner_norm_nonnegative P v) compare.
  exact: le_trans h weighted.
have compare :
    \sum_i (inner_norm C (linear i v))^+2 <= \sum_i (H i * N v)^+2.
  apply: ler_sum=> i _; exact: lerXn2r (inner_norm_nonnegative C (linear i v))
    (mulr_ge0 (inner_norm_nonnegative _ _) (inner_norm_nonnegative P v)) (bound_i i).
apply: le_trans (ler_wsqrtr compare) _.
have factor : \sum_i (H i * N v)^+2 = (\sum_i (H i)^+2) * (N v)^+2.
  rewrite big_distrl; by apply: eq_bigr=> i _; rewrite exprMn.
have sum_pos : 0 <= \sum_i (H i)^+2 by apply: sumr_ge0=> i _; exact: sqr_ge0.
by rewrite factor sqrtrM ?sqr_ge0 // sqrtr_sqr ger0_norm // inner_norm_nonnegative.
Qed.

End AffineMetricSlope.
