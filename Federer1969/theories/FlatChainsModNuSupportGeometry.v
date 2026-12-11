(** Federer (1969), 4.2.26, p. 427: supporting geometry for "spt
    ||T||^nu = spt^nu(T)".  The distance from a point is Lipschitzian,
    and for a compact subset C of U, a point x0 and rho > 0 the compact
    sets G = C cap {y: |y - x0| >= rho} and H = E cap {y: |y - x0| >=
    rho/2} (E a compact neighbourhood of C in U) satisfy G c Int H,
    dist(U ~ H, G) > 0 and x0 not in H; these are the data of the
    localisation bound of p. 424 used on p. 425. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology
  num_normedtype normedtype ereal lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm InnerNormDifferential
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates LipschitzUP LipschitzBasic MetricLocalLipschitzContinuity
  SmoothCompactSet SmoothCompactNeighbourhoods VectorSetSum
  EuclideanClosedSupportTube FlatChainsModNuInterior.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuSupportGeometry.
Variable R:realType.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Local Notation Index:=(smooth_compact_set hNX U).
Local Notation Int A x:=(norm_domain_interior NX A x).
Local Notation tube A r:=(@euclidean_closed_support_tube R n A r).

(** Source for [nu_distance_lipschitz]: Federer 4.2.26, p. 427, "for
    every Lipschitzian real valued function u on U"; supporting lemma:
    u(y) = |y - x0| is Lipschitzian on R^n with Lip(u) <= 1. *)
Lemma nu_distance_lipschitz (x0:X):
  @is_metric_lipschitz R XT (real_line_metric R) setT (fun y=>NX (y-x0)).
Proof.
exists 1; split=>//; split=>// y z _ _.
rewrite real_line_metric_distanceE real_norm_metric_distanceE mul1r.
have e:y-x0-(z-x0)=y-z by rewrite opprB addrA subrK.
rewrite -e; exact: inner_norm_reverse_triangle.
Qed.

(** Source for [nu_annulus_indices]: Federer 4.2.26, p. 425, "and
    choose xi so that 0 < xi <= 1, A_(2 xi) c Int K, H = A_(3 xi) cap
    B_(3 xi) c V ... because dist(G, U ~ H) >= xi", used for the
    support assertion "spt ||T||^nu = spt^nu(T)" of p. 427.  Supporting
    lemma: for compact C c U, x0 and rho > 0 the compact sets G = C cap
    {y: |y - x0| >= rho} and H = E cap {y: |y - x0| >= rho/2}, E a
    compact neighbourhood of C, satisfy G c Int H, |z - y| >= b > 0 for
    z in U ~ H and y in G, and x0 is not in H. *)
Lemma nu_annulus_indices (CC:Index) (x0:X) (rho:R):0<rho->
  exists (G H:Index) (b:R),
    smooth_compact_carrier G=
      [set y|smooth_compact_carrier CC y/\rho<=NX (y-x0)]/\
    (forall y,smooth_compact_carrier G y->Int (smooth_compact_carrier H) y)/\
    0<b/\
    (forall z y,U z->~smooth_compact_carrier H z->
      smooth_compact_carrier G y->b<=NX (z-y))/\
    ~smooth_compact_carrier H x0.
Proof.
move=>hr.
have [E hCE]:=@smooth_compact_neighbourhood_exists R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) U hU CC.
have hcont:=metric_local_lipschitz_continuous_whole
  (metric_lipschitz_is_local (nu_distance_lipschitz x0)).
have hcl (c:R):@closed XT [set y|c<=NX (y-x0)].
  have ->:[set y:XT|c<=NX (y-x0)]=~` [set y|NX (y-x0)<c].
    apply/seteqP; split=>y /=; first by rewrite leNgt=>/negP.
    by move/negP; rewrite leNgt.
  apply: open_closedC.
  exact: ((@continuousP XT (real_line_metric R) _).1 hcont _ (@open_lt R c)).
have hG:compact [set y:XT|smooth_compact_carrier CC y/\rho<=NX (y-x0)].
  exact: (compact_closedI (smooth_compact_is_compact CC) (hcl rho)).
have hH:compact [set y:XT|smooth_compact_carrier E y/\rho/2<=NX (y-x0)].
  exact: (compact_closedI (smooth_compact_is_compact E) (hcl (rho/2))).
have hGU:[set y|smooth_compact_carrier CC y/\rho<=NX (y-x0)] `<=` U.
  by move=>y [hy _]; exact: smooth_compact_in_domain CC y hy.
have hHU:[set y|smooth_compact_carrier E y/\rho/2<=NX (y-x0)] `<=` U.
  by move=>y [hy _]; exact: smooth_compact_in_domain E y hy.
pose G:=@Build_smooth_compact_set R X NX hNX U _ hGU hG.
pose H:=@Build_smooth_compact_set R X NX hNX U _ hHU hH.
have hcpt:=smooth_compact_is_compact CC.
have [xi [hxi hxiW]]:=nu_flat_tube_meet_inside
  (P:=smooth_compact_carrier CC) (Q:=smooth_compact_carrier CC)
  (W:=[set y|Int (smooth_compact_carrier E) y]) hcpt hcpt
  (fun y hy=>nu_flat_interior_open hy) (fun y hy _=>hCE y hy).
pose b:=Num.min xi (rho/2).
have hb1:b<=xi by rewrite /b ge_min lexx.
have hb2:b<=rho/2 by rewrite /b ge_min lexx orbT.
exists G, H, b; split=>//; split.
  move=>y [hyC hyr]; apply: nu_flat_interior_meet; first exact: hCE y hyC.
  exists (rho/2); split; first by rewrite divr_gt0.
  move=>h hh /=.
  have t:=real_seminorm_triangle hNX.1 (y+h-x0) (-h).
  have e1:y+h-x0+-h=y-x0 by rewrite addrAC addrK.
  rewrite e1 (real_seminorm_negate hNX.1) in t; lra.
split; first by rewrite lt_min hxi divr_gt0.
split.
  move=>z y _ hzH [hyC hyr]; rewrite leNgt; apply/negP=>hlt; apply: hzH.
  split.
    have hm:tube (smooth_compact_carrier CC) xi z.
      apply/vector_set_sum_membership; exists y, (z-y); split=>//.
      split; first exact: ltW (lt_le_trans hlt hb1).
      by rewrite addrC subrK.
    exact: (norm_domain_interior_member hNX (hxiW z hm hm)).
  have t:=real_seminorm_triangle hNX.1 (z-x0) (y-z).
  have e1:z-x0+(y-z)=y-x0 by rewrite addrC addrA subrK.
  rewrite e1 (real_seminorm_subtract hNX.1 y z) in t; lra.
move=>[_ h]; rewrite subrr (real_seminorm_zero hNX.1) in h; lra.
Qed.

End NuSupportGeometry.
