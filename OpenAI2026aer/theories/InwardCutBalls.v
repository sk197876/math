(** OpenAI (2026), Lemma 8.1. The balls for the local energy estimate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormClassOneUP NormRegularity NormRegularityOperations
  NormCoordinateSystemUP NormClassOneLocalLipschitz MetricClosedBalls CoveringFamilyUP
  InnerNormInequalities.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardCutBalls.
Variables (R : realType) (m n : nat).
Local Notation E := (R_n R m).
Local Notation V := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hA).
Local Notation GN := (inner_norm_real_norm hA).
Local Notation NV := (inner_norm hB).
Local Notation GV := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hA).
Local Notation Y := (inner_metric_space hB).
Variables (S W : set Y) (A : set X) (phi : V -> E) (psi : E -> V).
Hypothesis chart : is_norm_coordinate_system GV GN S W A phi psi 2%N.
Local Notation b := (psi 0).
Local Notation ob := (@metric_open_ball R X).
Local Notation cb := (@metric_closed_ball R X).


(** Source for [aer_inward_cut_lipschitz]: blueprint eq:in:localdensity.
    A single constant suffices for both maps of the chart near
    the original centre. *)
Lemma aer_inward_cut_lipschitz :
  A 0 -> exists C d, [ /\ 1 <= C, 0 < d,
    forall x, N x < d -> A x,
    forall x y, N x < d -> N y < d -> NV (psi x-psi y) <= C*N (x-y) &
    forall x y, NV (x-b) < d -> NV (y-b) < d ->
      W x /\ N (phi x-phi y) <= C*NV (x-y) ].
Proof.
move=> origin.
have wb := (norm_coordinate_backward_membership chart origin).2.
have fm := norm_class_lower (leqnSn 1) (norm_coordinate_class_forward chart).
have bm := norm_class_lower (leqnSn 1) (norm_coordinate_class_backward chart).
have [D [s [dp [sp [ws near0]]]]] := @norm_class_one_local_lipschitz
  R V E NV N GV GN W phi b wb ((@norm_class_firstP R V E NV N GV GN W phi).1 fm).
have [F [t [fp [tp [at0 near1]]]]] := @norm_class_one_local_lipschitz
  R E V N NV GN GV A psi 0 origin ((@norm_class_firstP R E V N NV GN GV A psi).1 bm).
pose d := Num.min s t.
have ds : d <= s by rewrite /d ge_min lexx.
have dt : d <= t by rewrite /d ge_min lexx orbT.
exists (1+D+F),d; split.
- by lra.
- by rewrite /d lt_min sp tp.
- by move=> x hx; apply: at0; rewrite subr0; exact (lt_le_trans hx dt).
- move=> x y hx hy.
  have nx : N (x-0) < t by rewrite subr0; exact (lt_le_trans hx dt).
  have ny : N (y-0) < t by rewrite subr0; exact (lt_le_trans hy dt).
  by apply: (le_trans (near1 x y nx ny)); apply: (ler_wpM2r (inner_norm_nonnegative hA _)); lra.
move=> x y hx hy.
have nx := lt_le_trans hx ds.
split; first exact (ws x nx).
apply: (le_trans (near0 x y nx (lt_le_trans hy ds))).
by apply: (ler_wpM2r (inner_norm_nonnegative hB _)); lra.
Qed.

(** Source for [aer_inward_cut_balls]: blueprint eq:in:localdensity.
    Measure the distance on the reference manifold by the
    ambient norm of the difference from the centre of a cell.
    Choose the outer factor before choosing the common radius
    of the cells. *)
Theorem aer_inward_cut_balls :
  A 0 -> exists C L a, [ /\ 1 <= C, 20 <= L, 0 < a &
    forall r l z, 0 < l <= r -> r <= a -> N z < r ->
      (forall x, cb z (L* l) x -> N x < r) ->
      [ /\ NV (psi z-b) <= C*r,
        forall x, ob z (4*(5* l)) x -> NV (psi x-psi z) <= 20*C* l &
        forall y, S y -> NV (y-psi z) <= 2*(20*C* l) ->
          (psi @` cb z (L* l)) y ] ].
Proof.
move=> origin.
have [C [d [large dp inside forward back]]] := aer_inward_cut_lipschitz origin.
pose L := 40*C^+2.
have cp := lt_le_trans ltr01 large.
have hl : 20 <= L by rewrite /L expr2; nra.
exists C,L,(d/(42*C)); split=> //.
- by rewrite divr_gt0 // mulr_gt0 // ltr0n.
move=> r l z /andP[lp lr] small nz fit.
have rp := lt_le_trans lp lr.
rewrite ler_pdivlMr ?mulr_gt0 ?ltr0n // in small.
have high : 41*(C*r) < d by have := mulr_gt0 cp rp; lra.
have rd : r < d by have := ler_peMl (ltW rp) large; lra.
have zd := lt_trans nz rd.
have low := forward z 0 zd (ltac:(by rewrite inner_norm0)).
rewrite subr0 in low.
have centre := le_trans low (ler_wpM2l (ltW cp) (ltW nz)).
split=> //.
- move=> x nx.
  have cx : cb z (L* l) x.
    by apply: (le_trans (ltW nx)); have := ler_wpM2r (ltW lp) hl; lra.
  have le : N (x-z) <= 4*(5* l).
    move: nx; rewrite /metric_open_ball /= inner_metric_distanceE.
    by rewrite -(inner_normN hA (z-x)) opprB; exact: ltW.
  apply: (le_trans (forward _ _ (lt_trans (fit x cx) rd) zd)).
  by apply: (le_trans (ler_wpM2l (ltW cp) le)); rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
move=> y sy ny.
have scale := ler_wpM2l (ltW cp) lr.
have near : NV (y-b) < d.
  have le := inner_norm_triangle hB (y-psi z) (psi z-b).
  by rewrite addrA subrK in le; lra.
have [wy le] := back y (psi z) near (ltac:(by have := mulr_gt0 cp rp; lra)).
exists (phi y); last exact (norm_coordinate_base_inverse chart sy wy).
rewrite /metric_closed_ball /= inner_metric_distanceE -(inner_normN hA (z-phi y)) opprB.
rewrite (norm_coordinate_cancel chart (inside z zd)) in le.
apply: (le_trans le); apply: (le_trans (ler_wpM2l (ltW cp) ny)).
by rewrite /L; rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End InwardCutBalls.
