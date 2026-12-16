(** Menne (2010), final argument for Lemma 3.12(2),
    pp. 388–389. The additional points converge to a supported
    point distinct from the limiting centres. A nearby centre
    places this point on a central layer. The failed slope
    estimate then contradicts that layer membership. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets functions cardinality
  reals ereal topology sequences lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom EuclideanClosedBallCompact CoveringFamilyUP MetricClosedBalls FiniteRealMaximum MetricProductBackground
  MeasureBasic MeasureSupport MeasureSupportUP MeasureAlmostBasic.
From Allard Require Import AllardGrassmann AllardVarifolds AllardExtendedLimits.
From Menne2010 Require Import MultilayerCentreCompactness MultilayerMovingPointSupport MultilayerOffsetLimit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerHeightPointLimit.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation B x t := (@metric_open_ball R X x t).
Local Notation K x t := (@metric_closed_ball R X x t).
Local Notation U F t := (\bigcup_(x in [set` F]) B x t).
Variables (T : projection_grassmann R n k) (F : {fset X}) (F_ : nat -> {fset X}).
Local Notation P := (set_val T : Hom E E).
Variables (V V0 : set GB -> \bar R) (V_ : nat -> set GB -> \bar R).
Local Notation mu := (varifold_weight V).
Local Notation mu0 := (varifold_weight V0).
Local Notation mu_ j := (varifold_weight (V_ j)).

Theorem menne_3_12_no_additional_limit_point (s a b r : R) (b_ : nat -> R) (y : X) (y_ : nat -> X) :
  s < 1 -> 0 < a -> 0 < b < 1 -> 0 < r -> F != fset0 ->
  is_varifold V -> is_varifold V0 -> (forall j, is_varifold (V_ j)) ->
  (forall A : set X, A `<=` U F 1 -> mu0 A = mu A) ->
  (forall K', compact K' -> (limn_esup (fun j => mu_ j K') <= mu K')%E) ->
  y_ @ \oo --> y -> (fun j => (b_ j : R^o)) @ \oo --> (b:R^o) ->
  (forall e, 0 < e -> \forall j \near \oo,
    (forall x, x \in F_ j -> exists z, z \in F /\ mdist x z <= e) /\
    (forall z, z \in F -> exists x, x \in F_ j /\ mdist z x <= e)) ->
  (forall j, exists x, x \in F_ j /\ mdist x (y_ j) <= b_ j/2) ->
  (forall j x, x \in F_ j -> a <= mdist x (y_ j) /\ N (P (y_ j-x)) <= s*N (y_ j-x)) ->
  (forall p, 0 < p < r -> exists m : R, 0 < m /\
    \forall j \near \oo, (m%:E <= mu_ j (K (y_ j) p))%E) ->
  (forall w, U F b w -> measure_support mu0 w -> exists z, z \in F /\ P (w-z) = w-z) -> False.
Proof.
move=> s1 a0 /andP[b0 b1] r0 nonempty is_V is_V0 is_V_ agrees weak_upper tends radii approach
  closest fails lower confines.
have measure_V := (allard_3_1 is_V).1.
have measure_V0 := (allard_3_1 is_V0).1.
have measure_j j := (allard_3_1 (is_V_ j)).1.
have compact_balls x p (_ : 0 <= p) := @euclidean_closed_metric_ball_compact R n x p.
have support_y := @menne_3_12_moving_positive_mass_support R X mu (fun j => mu_ j) y y_ r
  r0 compact_balls measure_V measure_j weak_upper tends lower.
have near_y e : 0 < e -> \forall j \near \oo, mdist y (y_ j) < e.
  move=> e0.
  have near_ball : nbhs y [set z : X | mdist y z < e].
    apply/(metricType_numDomainType.nbhs_mdistP y); by exists e.
  exact: (tends _ near_ball).
have /fset0Pn [z Fz] := nonempty.
have [x [Fx minimises]] := @finite_nonempty_real_maximum R X [set` F] (fun w => -mdist w y)
  (finite_fset F) (ex_intro _ z Fz).
have near : mdist x y <= b/2.
  rewrite leNgt; apply/negP=> above.
  pose e := (mdist x y-b/2)/4.
  have e0 : 0 < e by rewrite /e divr_gt0 ?ltr0n ?subr_gt0.
  have radius_near : \forall j \near \oo, b_ j < b+2*e.
    by apply: real_cvg_eventually_lt radii _; rewrite ltrDl mulr_gt0 ?ltr0n.
  have [j [[centres _] [y_near r_near]]] := filter_ex (filterI (approach e e0) (filterI (near_y e e0) radius_near)).
  have [u [Fu u_near]] := closest j.
  have [w [Fw w_near]] := centres u Fu.
  have min_w := minimises w Fw; rewrite lerN2 in min_w.
  have u_y := metric_triangle u (y_ j) y; rewrite (metric_sym (y_ j) y) in u_y.
  have w_y := metric_triangle w u y; rewrite (metric_sym w u) in w_y.
  have radius_half : b_ j/2 < b/2+e.
    rewrite -(@ltr_pM2r R 2 (ltr0n R 2)) mulrDl !divfK ?gt_eqF ?ltr0n //.
    by rewrite [e*2]mulrC.
  have step : 4*e = mdist x y-b/2 by rewrite /e mulrC divfK ?gt_eqF ?ltr0n.
  lra.
have in_U : U F b y.
  exists x=> //; change (is_true (mdist x y < b)); lra.
have in_unit : U F 1 y.
  have [u Fu close] := in_U; exists u=> //; exact: lt_trans close b1.
have support0 : measure_support mu0 y.
  apply: (measure_support_neighborhood_law (measure_support_specification mu0) y).2=> G open_G y_G empty_G.
  have open_U : open (U F 1) by apply: bigcup_open=> u _; exact: metric_open_ball_open.
  have E_G : G `&` U F 1 `<=` G by move=> w [].
  have E_U : G `&` U F 1 `<=` U F 1 by move=> w [].
  have empty_E := measure_null_subset measure_V0 E_G empty_G.
  rewrite agrees // in empty_E.
  exact: ((measure_support_neighborhood_law (measure_support_specification mu) y).1 support_y _
    (openI open_G open_U) (conj y_G in_unit) empty_E).
have different w : w \in F -> y != w.
  move=> Fw; apply/eqP=> same.
  pose e := a/3.
  have e0 : 0 < e by rewrite /e divr_gt0 ?ltr0n.
  have [j [[_ centres] near_j]] := filter_ex (filterI (approach e e0) (near_y e e0)).
  have [u [Fu close]] := centres w Fw.
  have lower_dist := (fails j u Fu).1.
  have triangle := metric_triangle u w (y_ j); rewrite (metric_sym u w) in triangle.
  rewrite same in near_j.
  have bound := le_trans triangle (lerD close (ltW near_j)).
  have thirds : e+e+e = a.
    have sum : e+e+e = e*3 by ring.
    by rewrite sum /e divfK ?gt_eqF ?ltr0n.
  have strict : e+e < a by rewrite -thirds ltrDl.
  by move: (lt_le_trans (le_lt_trans bound strict) lower_dist); rewrite ltxx.
have final_slope w : w \in F -> N (P (y-w)) <= s*N (y-w).
  move=> Fw; rewrite leNgt; apply/negP=> outside.
  pose D := [set p : metric_product X X | N (P (p.2-p.1)) <= s*N (p.2-p.1)].
  have closed_D : closed D := @menne_multilayer_closed_transverse_slope R n P s.
  have open_complement : open (~` D) := closed_openC closed_D.
  have outside_D : (~` D) ((w,y) : metric_product X X).
    change (~ (N (P (y-w)) <= s*N (y-w))).
    by move: outside; rewrite ltNge=> /negP.
  have near_not : nbhs ((w,y) : metric_product X X) (~` D).
    by move: open_complement; rewrite openE=> h; exact: h _ outside_D.
  have [e e0 inside] := (metricType_numDomainType.nbhs_mdistP ((w,y) : metric_product X X) (~` D)).1 near_not.
  have e_half0 : 0 < e/2 by rewrite divr_gt0 ?ltr0n.
  have e_half : e/2 < e by rewrite [ltRHS]splitr ltrDl.
  have [j [[_ centres] near_j]] := filter_ex (filterI (approach _ e_half0) (near_y _ e_half0)).
  have [u [Fu close]] := centres w Fw.
  have pairs_near : mdist ((w,y) : metric_product X X) ((u,y_ j) : metric_product X X) < e.
    by rewrite metric_product_distanceE gt_max (le_lt_trans close e_half) (lt_trans near_j e_half).
  have member : D ((u,y_ j) : metric_product X X) := (fails j u Fu).2.
  exact: (inside _ pairs_near member).
have [u [Fu tangent]] := confines y in_U support0.
have pos : 0 < N (y-u) by rewrite inner_norm_gt0 subr_eq0; exact: different u Fu.
have impossible : 1*N (y-u) <= s*N (y-u).
  have slope := final_slope u Fu.
  by rewrite mul1r; move: slope; rewrite tangent.
by move: impossible; rewrite (ler_pM2r pos) leNgt s1.
Qed.

End MultilayerHeightPointLimit.
