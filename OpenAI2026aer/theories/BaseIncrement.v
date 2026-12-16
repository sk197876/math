(** OpenAI (2026), Propositions 7.4 and 8.4.
    Comparison of ambient and base balls. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  realfun normedtype ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerCauchy InnerMetric InnerNormedTopology
  Hom RealNormUP NormDifferentialUP NormClassOneUP NormRegularity RealMetricBackground
  MetricClosedBalls HilbertFormCompactness MetricSubsetBackground InnerProductLaws
  CompactRelativeMaximum InnerClosedBallConvex NormDifferentialConvexBound
  EuclideanClosedBallCompact InnerNormTopologyAdapters.
From Allard Require Import AllardHomInnerProduct.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import NearestTube BaseDistance RadialField HeightSize BundleCut.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section BaseIncrement.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation abs := (fun t : R^o => `|t|).
Variables (U S W : set X) (k : R) (s rho : X -> R) (u : X -> E).
Local Notation P := (@federer1959_nearest_point R n (closure S)).
Hypotheses (tube : @aer_nearest_tube R n m S U k)
  (dist : @aer_base_distance R n U m S W s rho u).
Variable F : E -> Hom E E.
Hypothesis dp : is_norm_class_one_field N N U P F.
Local Notation t := (fun x : X => s (P x)).
Local Notation R0 := (fun x : X => rho (P x)).
Local Notation v := (fun x : X => F x (u (P x))).
Local Notation ball := (@metric_closed_ball R X).

(** Source for [aer_radius_increase]: blueprint in:finish,
    after eq:in:heightlower. Pass from an increment of the
    squared radius to one of the radius. *)
Lemma aer_radius_increase (a b d : R) :
  0 <= a -> a <= b -> 0 <= d -> b^+2-a^+2 <= 4*b*d -> b <= a+4*d.
Proof.
move=> ap ab dp0 inc.
have a2 := ler_wpM2l ap ab.
rewrite !expr2 in inc.
have bp := le_trans ap ab.
case: (eqVneq b 0)=> [->|ne]; first by rewrite addr_ge0 ?mulr_ge0 ?ler0n.
have pos : 0 < b by rewrite lt_neqAle eq_sym ne bp.
rewrite -(ler_pM2l pos); lra.
Qed.

(** Source for [aer_base_increment]: blueprint ce:new-weights,
    following eq:ce:smallfailure. Maximise the squared radius
    on a closed ambient ball. Its derivative there is bounded
    by four times the maximum radius. *)
Theorem aer_base_increment (a : X) (d : R) :
  0 <= d -> ball a d `<=` U ->
  forall x, ball a d x -> R0 x <= R0 a+4*d.
Proof.
move=> d0 sub.
have aa : ball a d a by rewrite /metric_closed_ball /= mdistxx.
have [sq [Dt [st dt]]] := aer_base_radius tube dist dp.
have ct : {within ball a d, continuous (t : X -> R^o)}.
  apply: continuous_in_subspaceT=> x /asboolP bx.
  exact (@aer_scalar_continuous_at R n U t x (norm_class_one_zero st) (sub x bx)).
have [y [by0 upper]] := @continuous_compact_relative_maximum R X (ball a d) t
  (ex_intro _ a aa) (@euclidean_closed_metric_ball_compact R n a d) ct.
have nn x (bx : ball a d x) : 0 <= R0 x.
  by have [nonneg _ _ _ _] := aer_height_size tube dist dp (sub x bx).
have yn := nn y by0.
have le x (bx : ball a d x) : R0 x <= R0 y.
  have hi := upper x bx.
  rewrite (sq x (sub x bx)) (sq y (sub y by0)) in hi.
  by rewrite leNgt; apply/negP=> rev; move: hi; rewrite leNgt (ltrXn2r 2 yn rev).
have bound := @norm_differential_convex_bound R E R^o N abs GN GA U
  (ball a d) t (4*R0 y) (@inner_metric_closed_ball_convex R E B hB a d)
  (mulr_ge0 (ler0n R 4) yn).
have inc : `|t y-t a| <= 4*R0 y*N (y-a).
  apply: (bound _ y a by0 aa)=> x bx.
  have ux := sub x bx.
  exists (Dt x); split; first exact (norm_class_one_differential st ux).
  move=> w; rewrite (dt x w ux) -mulrA -[R0 x*_](inner_scalel hB).
  have [_ _ size _ _] := aer_height_size tube dist dp ux.
  have hv := le_trans size (ler_wpM2l (ler0n R 2) (le x bx)).
  have hi := le_trans (inner_cauchy hB _ w)
    (ler_wpM2r (inner_norm_nonnegative hB w) hv).
  rewrite normrM (ger0_norm (ler0n R 2)).
  apply: (le_trans (ler_wpM2l (ler0n R 2) hi)).
  by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
have near : N (y-a) <= d by rewrite -opprB inner_normN -inner_metric_distanceE.
have high := le_trans (ler_norm _) (le_trans inc (ler_wpM2l (mulr_ge0 (ler0n R 4) yn) near)).
rewrite (sq y (sub y by0)) (sq a (sub a aa)) in high.
move=> x bx; exact (le_trans (le x bx) (aer_radius_increase (nn a aa) (le a aa) d0 high)).
Qed.

End BaseIncrement.
