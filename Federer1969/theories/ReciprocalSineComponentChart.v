(** Federer 3.1.19(4), p. 231, and the counterexample to the global
    interpretation of 4.1.31(2), p. 389. The graph is an embedded
    connected class-one submanifold. Its one chart uses precisely the
    positive scalar coordinate interval and the original parametrisation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormDifferentialScalar NormHigherCurveDerivativeUP
  NormLinearDomainLaws NormRegularity NormRegularityOperations NormRegularityLinearMaps
  NormClassZeroTopology NormClassOneUP InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanOneCoordinate EuclideanOneNormDifferential
  EuclideanScalarCoordinateMaps EuclideanBlockCoordinates EuclideanBlockLinearMaps
  EuclideanRealPlane MetricCartesianProductUP RealTrigonometrySealed NormCartesianRegularity
  CurrentEuclideanLinearSmooth InnerConvex NormedPrimitiveCell NormConvexConnected
  SubmanifoldChartsUP EuclideanSubmanifoldUP SubmanifoldEquivalences
  ReciprocalSineScalarRegularity ReciprocalSineComponentLength.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section Chart.
Variable R : realType.
Local Notation X n := (R_n R n).
Local Notation N n := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN n := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT n := (real_norm_metric_space (hN n)).
Local Notation Ns := (fun x:R^o=>`|x|).
Local Notation hNs := (@scalar_absolute_value_norm R).
Local Notation J := (fun t:R^o=>0<t /\ t<1).
Local Notation q := (@euclidean_scalar_coordinate_map R 1 ord0).
Local Notation p := (@euclidean_first_block_map R 1 1).
Local Notation V := (fun t:X 1=>J (q t)).
Local Notation T := (fun z:X 2=>V (p z)).
Local Notation G := (@reciprocal_sine_component R).
Local Notation fstp := (@euclidean_real_plane_first R).
Local Notation sndp := (@euclidean_real_plane_second R).
Local Notation pair := (@euclidean_real_plane_pair R).
Local Notation S := (@RealTrigonometry.sine R).
Local Notation hProd := (@euclidean_real_plane_is_metric_product R).
Local Notation psi := (fun t:X 1=>pair (q t) (S ((q t)^-1))).

(** Source for [reciprocal_sine_parameter_domain]: the interval is
    open and convex in the original one-dimensional coordinate space.
    See Federer 3.1.19(4), p. 231. *)
Lemma reciprocal_sine_parameter_domain :
  (forall t,V t->norm_domain_interior (N 1) V t) /\ is_inner_convex V.
Proof.
have hJ t : J t -> norm_domain_interior Ns J t.
  move=> [ht0 ht1]; pose r := Order.min t (1-t).
  have hr : 0 < r by rewrite /r lt_min ht0 subr_gt0 ht1.
  have hr0 : r<=t by rewrite /r ge_min lexx.
  have hr1 : r<=1-t by rewrite /r ge_min lexx orbT.
  exists r; split; first exact hr; move=> h hh.
  change (is_true (`|h| < r)) in hh; rewrite ltr_norml in hh; have /andP [hl hu] := hh.
  split; lra.
split.
- move=> t ht; exact: (@norm_bounded_linear_preimage_interior R (X 1) R^o
    (N 1) Ns (hN 1) q J t (euclidean_scalar_coordinate_bounded ord0) (hJ (q t) ht)).
- move=> a b [ha0 ha1] [hb0 hb1] u hu0 hu1.
  change (0<q ((1-u)*:a+u*:b) /\ q ((1-u)*:a+u*:b)<1).
  rewrite linearD !linearZ.
  pose lo:=Order.min (q a) (q b); pose hi:=Order.max (q a) (q b).
  have hLo:0<lo by rewrite /lo lt_min ha0 hb0.
  have hHi:hi<1 by rewrite /hi gt_max ha1 hb1.
  have ha: lo <= q a <= hi by rewrite /lo /hi ge_min le_max !lexx.
  have hb: lo <= q b <= hi by rewrite /lo /hi ge_min le_max !lexx !orbT.
  have /andP [hLow hHigh] := @scalar_closed_interval_inner_convex R lo hi (q a) (q b) ha hb u hu0 hu1.
  split; [exact: lt_le_trans hLo hLow|exact: le_lt_trans hHigh hHi].
Qed.

(** Source for [reciprocal_sine_parameter_class]: the inverse chart
    has class one, by 3.1.11 and its two actual coordinate functions.
    See Federer 3.1.19(4), p. 231. *)
Lemma reciprocal_sine_parameter_class : norm_class (hN 1) (hN 2) V psi 1%N.
Proof.
have hV := reciprocal_sine_parameter_domain.1.
pose emb : Hom R^o (X 1) := @scalar_coefficient_linear_map R (X 1) (@euclidean_one_embed R 1).
have hEmb t : emb t = euclidean_one_embed t.
  apply/ffunP=>i; change ((t *: euclidean_one_embed (1:R)) i = euclidean_one_embed t i).
  rewrite /euclidean_one_embed !ffunE.
  exact: (mulr1 t).
have hEmbedBound : norm_bounded_linear Ns (N 1) emb :=
  @scalar_coefficient_linear_bound R (X 1) (N 1) (hN 1) (@euclidean_one_embed R 1).
have hQ := @norm_class_linear R (X 1) R^o (N 1) Ns (hN 1) hNs V q 1%N hV
  (euclidean_scalar_coordinate_bounded ord0).
have hS := @norm_class_compose_on R (X 1) R^o R^o (N 1) Ns Ns (hN 1) hNs hNs V
  (fun t:R^o=>t!=0) q (fun t=>S (t^-1)) 1%N (fun t ht=>lt0r_neq0 ht.1) hQ
  (@reciprocal_sine_graph_scalar_class R).
have hFirst := @norm_class_postcompose_linear R (X 1) R^o (X 1) (N 1) Ns (N 1)
  (hN 1) hNs (hN 1) V q emb 1%N hEmbedBound hQ.
have hSecond := @norm_class_postcompose_linear R (X 1) R^o (X 1) (N 1) Ns (N 1)
  (hN 1) hNs (hN 1) V (fun t=>S ((q t)^-1)) emb 1%N hEmbedBound hS.
have hBoth := @norm_class_euclidean_block_pair R (X 1) (N 1) (hN 1) 1 1 V
  (fun t=>emb (q t)) (fun t=>emb (S ((q t)^-1))) 1%N hFirst hSecond.
have hEq : (fun t:X 1=>euclidean_block_join (emb (q t),emb (S ((q t)^-1))))=psi.
  apply: funext => t; by rewrite !hEmb.
by rewrite hEq in hBoth.
Qed.

(** Source for [reciprocal_sine_parameter_image]: the image of the
    open parameter interval is the entire graph and projection is the
    inverse. No chart extends across x=0.
    See Federer 3.1.19(4), p. 231. *)
Lemma reciprocal_sine_parameter_image : psi @` V = G /\ forall t,p (psi t)=t.
Proof.
have hProj z : euclidean_one_project (p z) = fstp z by [].
have hCancel t : p (psi t)=t.
  rewrite -(euclidean_one_projectK (p (psi t))) hProj (metric_product_first_pair hProd).
  exact: euclidean_one_projectK.
split; last exact hCancel.
apply/seteqP; split.
- move=> _ [t [ht0 ht1] <-].
  change ((0<fstp (psi t)<1) /\ sndp (psi t)=S ((fstp (psi t))^-1)).
  rewrite (metric_product_first_pair hProd) (metric_product_second_pair hProd).
  split; last by []; by apply/andP.
- move=> z [/andP [hz0 hz1] hGraph]; exists (p z); first exact: conj hz0 hz1.
  change (pair (fstp z) (S ((fstp z)^-1))=z).
  by rewrite -hGraph (metric_product_pair_coordinates hProd).
Qed.

(** Source for [reciprocal_sine_connected_submanifold]: the original
    graph is a connected one-dimensional embedded class-one
    submanifold in the sense of 3.1.19(4), p. 231. *)
Theorem reciprocal_sine_connected_submanifold :
  @is_euclidean_submanifold R 2 1 1 G /\ @connected (XT 2) G.
Proof.
have [hV hConv] := reciprocal_sine_parameter_domain.
have [hImage hCancel] := reciprocal_sine_parameter_image.
have hPsi := reciprocal_sine_parameter_class.
have hT z (hz:T z) : norm_domain_interior (N 2) T z.
  exact: (@norm_bounded_linear_preimage_interior R (X 2) (X 1) (N 2) (N 1) (hN 2)
    p V z (@current_euclidean_linear_bounded R 2 1 p) (hV (p z) hz)).
have hGT : G `<=` T by move=> z [/andP hz _]; exact hz.
split.
- apply: (@federer_3_1_19 R 2 1 1 G (leqnn 1) (leqnn 1)).2.2.1.2=> b hb.
  exists T,V,p,psi; split; first exact: hT b (hGT b hb); split; first exact hConv.
  split; first exact: (@current_euclidean_linear_smooth R 2 1 p T hT 1%N).
  split; first exact hPsi; split; first by move=>z hz.
  split; first by move=>t ht; change (V (p (psi t))); rewrite hCancel.
  split; last by move=>t _; exact: hCancel.
  rewrite hImage; apply/seteqP; split; [by move=>z hz; split=>//; exact:hGT z hz|by move=> z [hz _]].
- rewrite -hImage; apply: connected_continuous_connected (@norm_inner_convex_connected R (X 1) (N 1) (hN 1) V hConv) _.
  apply: continuous_in_subspaceT => x hx.
  exact: (@norm_class_zero_continuous_at R (X 1) (X 2) (N 1) (N 2) (hN 1) (hN 2) V psi x
    (norm_class_continuous hPsi) (set_mem hx)).
Qed.
End Chart.
