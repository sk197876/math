(** Menne (2013), Lemma 3.6, p. 725. Use the volume bound for
    separated centres when comparing gradient integrals in
    the smaller balls for the final absorption. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets cardinality reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness CoveringFamilyUP MetricClosedBalls
  SeparatedMetricSetUP SeparatedMetricNet MaximalSeparatedConstruction EuclideanUniformBallPacking.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorInterpolationCover.
Variables (R : realType) (m : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space hX).
Local Notation B a r := (metric_open_ball a r).
Local Notation C a r := (metric_closed_ball a r).

Theorem menne_3_6_interior_interpolation_cover (a : X) (r s : R) :
  0 < r -> 0 < s -> s < r/4 ->
  exists (I : finType) (centre : I -> X),
    (forall i, B (centre i) (2*s) `<=` B a r) /\
    B a (r/2) `<=` \bigcup_i B (centre i) s /\
    (#|I|%:R : R)*(s/4)^+m <= r^+m.
Proof.
move=> hr hs hsr.
pose A := B a (r/2).
pose d := s/2.
pose l := s/4.
have hd : 0 < d by rewrite /d divr_gt0 ?ltr0n.
have hl : 0 < l by rewrite /l divr_gt0 ?ltr0n.
have [S hS] := @maximal_separated_subset_exists R X A d.
have hIn := @separated_subset_inside R X A d S hS.
have hSep := @separated_subset_separation R X A d S hS.
have hCont x : S x -> C x l `<=` C a r.
  move=> hx y hy.
  have hx0 := hIn x hx.
  change (is_true (mdist a x < r/2)) in hx0.
  change (is_true (mdist x y <= l)) in hy.
  change (is_true (mdist a y <= r)).
  have h := metric_triangle a x y.
  rewrite /l in hy; lra.
have hDis x y : S x -> S y -> x != y -> forall z, C x l z -> C y l z -> False.
  move=> hx hy /eqP hxy z hxz hyz.
  have hXY := hSep x y hx hy hxy.
  have h := metric_triangle x z y.
  rewrite (metric_sym z y) in h.
  change (is_true (mdist x z <= l)) in hxz.
  change (is_true (mdist y z <= l)) in hyz.
  rewrite /d in hXY; rewrite /l in hxz hyz; lra.
have hF := @euclidean_uniform_ball_packing_finite R m S (fun _ => l) a l r
  hl (fun _ _ => lexx l) hCont hDis.
have hN := @euclidean_uniform_ball_packing_bound R m S (fun _ => l) a l r
  hl (ltW hr) (fun _ _ => lexx l) hCont hDis.
pose F := fset_set S.
pose I := [the finType of (fset_sub_type F)].
have hMem x : x \in F <-> S x.
  rewrite /F in_fset_set //; split; [exact: set_mem|exact: mem_set].
exists I,(fun i : I => val i); split.
- move=> i x hx.
  have hI := hIn (val i) ((hMem _).1 (valP i)).
  change (is_true (mdist a (val i) < r/2)) in hI.
  change (is_true (mdist (val i) x < 2*s)) in hx.
  change (is_true (mdist a x < r)).
  have h := metric_triangle a (val i) x; lra.
split.
- move=> x hx.
  have [y [hy hXY]] := @maximal_separated_subset_covers R X A S d (ltW hd) hS x hx.
  have hyF := (hMem _).2 hy.
  exists ([` hyF]%fset : I) => //=.
  change (is_true (mdist y x < s)).
  rewrite metric_sym; rewrite /d in hXY; lra.
by rewrite /I -cardfE /F; exact hN.
Qed.
End InteriorInterpolationCover.
