(** Federer (1959), 4.17, pp. 448–449.
    A quadratic bound for the distance of short secants to the
    tangent cone gives a lower bound for reach. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology lra ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities InnerMetric InnerNearestUP RealNormUP
  HilbertFormCompactness InnerNormTopologyAdapters TangentConeUP TangentConeBasic
  WhitneyNearestCenters NormalConeUP.
From Federer1959 Require Import ReachDefinition NearestPointDisplacements NearestPointNormal.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachSecantLower.
Variables (R : realType) (n : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hP).
Local Notation NX := (inner_norm_real_norm hP).
Local Notation E := (inner_metric_space hP).
Local Notation D := (@federer1959_distance R n).
Local Notation reach := (@federer1959_reach R n).
Local Notation Tan A a := (norm_tangent_cone N A a).

Lemma federer1959_4_17_reach_lower (A : set E) (t rho : R) :
  closed A -> 0<t -> 0<rho ->
  (forall a b, A a -> A b -> N (b-a)<2*rho ->
    (D (Tan A a) (b-a) <= (N (b-a)^+2/(2*t))%:E)%E) ->
  ((Num.min t rho)%:E<=reach A)%E.
Proof.
move=> hc ht hR hB.
apply: federer1959_reach_lower=> x hx.
have [_ [y hy _] _] := ereal_inf_lt hx.
have hA : A !=set0 by exists y.
have [a hNear] := @whitney_nearest_point_exists R n A hc hA x.
have ha := inner_nearest_member_law hNear.
have hd := (@federer1959_distance_nearest R n A x a ha).2 hNear.
have /andP [hxT hxR] : (N (x-a)<t)&&(N (x-a)<rho).
  by move: hx; rewrite hd lte_fin lt_min.
exists a; split=> // b hNb.
case: (eqVneq b a)=> // hNe.
have hb := inner_nearest_member_law hNb.
have hSame := (@federer1959_distance_nearest R n A x b hb).2 hNb.
rewrite hd in hSame.
have hXb := EFin_inj hSame.
pose z := b-a.
have hShort : N z<2*rho.
  have he : z=(b-x)+(x-a) by rewrite /z addrA subrK.
  rewrite he.
  have hL := inner_norm_triangle hP (b-x) (x-a).
  rewrite (real_seminorm_subtract NX.1 b x) -hXb in hL.
  lra.
have hTanC : closed (Tan A a : set E).
  apply/(inner_norm_closedP hP).
  exact (@norm_tangent_cone_closed R _ N NX A a).
have hTan0 : Tan A a 0.
  move=> e he; exists a,1; rewrite subrr scale1r inner_norm0 subrr inner_norm0.
  exact (conj ha (conj ltr01 (conj he he))).
have hTanA : Tan A a !=set0 by exists (0:E).
have [p hPp] := @whitney_nearest_point_exists R n (Tan A a) hTanC hTanA z.
have hp := inner_nearest_member_law hPp.
have hD := (@federer1959_distance_nearest R n (Tan A a) z p hp).2 hPp.
have hQ : N (z-p)<=N z^+2/(2*t).
  by move: (hB a b ha hb hShort); rewrite -/z hD lee_fin.
pose w := x-a.
have hNw : inner_normal_cone N P A a w := federer1959_nearest_point_normal hNear.
have hPair0 := hNw p hp.
have hC := inner_cauchy_upper hP w (z-p).
rewrite (bilBr (inner_bilinear hP)) in hC.
have hPair : P w z<=N w*(N z^+2/(2*t)).
  have hD0 := ler_wpM2l (inner_norm_nonnegative hP w) hQ.
  lra.
have hS : N z^+2 = 2*P w z.
  have hE := @federer1959_displacement_square R n a b w.
  have he : a+w=x by rewrite /w addrC subrK.
  rewrite he in hE.
  change (N (x-b)^+2-N (x-a)^+2=N z^+2-2*P w z) in hE.
  rewrite -hXb subrr in hE; lra.
have hMul := ler_wpM2l (ler0n R 2) hPair.
have hEq : 2*(N w*(N z^+2/(2*t)))=(N w/t)*N z^+2.
  by field; rewrite ?pnatr_eq0 ?gt_eqF.
rewrite -hS hEq in hMul.
have hxRate : N w/t<1 by rewrite ltr_pdivrMr // mul1r.
have hz0 : 0<N z.
  by rewrite /z lt_neqAle inner_norm_nonnegative andbT eq_sym inner_norm_eq0 subr_eq0.
have hzQ : 0<N z^+2 := exprn_gt0 _ hz0.
have hLess : (N w/t)*N z^+2<N z^+2.
  by rewrite -[N z^+2 in X in _<X]mul1r ltr_pM2r.
by move: (le_lt_trans hMul hLess); rewrite ltxx.
Qed.
End ReachSecantLower.
