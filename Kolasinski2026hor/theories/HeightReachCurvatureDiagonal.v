(** MK2, Remark 4.9. The quadratic chord bound of Federer (1959),
    4.18, bounds the normal second differential in a unit tangent
    direction. Use the two opposite chords of the nearest-point map. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal lra ring.
From Federer Require Import TensorUP Hom Bilinear BilinearNegation GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric InnerNormInequalities InnerProductUP InnerProductLaws InnerNearestUP
  HilbertFormCompactness RealNormUP TangentConeUP EuclideanSubmanifoldUP
  NormDifferentialUP NormClassOneUP NormSecondDifferenceUP PartialFunctionUP
  GrassmannSubspaces SubspaceCarrier GrassmannHomogeneousSpace.
From Allard Require Import AllardFiniteTangentProjector AllardFiniteSecondFundamentalForm.
From Federer1959 Require Import ReachDefinition NearestPointDisplacements NearestPointContinuity.
From KolasinskiMenne2017 Require Import SecondFundamentalFormProjector.
From MK2 Require Import HeightCurvatureBound HeightCurvatureSecondForm HeightNearestProjector
  HeightNearestIdentity.
From Federer1959 Require Import ReachSecantCriterion.
From MK2 Require Import HeightReachSecondDifference HeightTangentDistance.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightReachCurvatureDiagonal.
Variables (R : realType) (n m : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hP).
Local Notation NX := (inner_norm_real_norm hP).
Local Notation X := (R_n R n).
Local Notation E := (inner_metric_space hP).
Local Notation H := (Hom X X).
Local Notation Tan M a := (norm_tangent_cone N M a).
Local Notation tau := (@allard_finite_tangent_projector R n m).
Local Notation nu := (@allard_finite_normal_projector R n m).
Local Notation npp := (@federer1959_nearest_point R n).
Local Notation reach := (@federer1959_reach R n).

Lemma mk2_height_reach_decay_comparison (r c : R) :
  0<r -> (forall e, 0<e -> c<=4*e+(1+e)^+2/r) -> c<=r^-1.
Proof.
move=> hr hE.
apply: contraT; rewrite -ltNge=> hGt.
pose d := 4+3/r.
have hd : 0<d by rewrite /d; have := divr_gt0 (ltr0n R 3) hr; lra.
pose e := Num.min 1 ((c-r^-1)/(2*d)).
have he : 0<e by rewrite /e lt_min ltr01 divr_gt0 ?subr_gt0 ?mulr_gt0 ?ltr0n.
have he1 : e<=1 by rewrite /e ge_min lexx.
have hBound := hE e he.
have hE0 : e*d <= (c-r^-1)/2.
  have he2 : e<=(c-r^-1)/(2*d) by rewrite /e ge_min lexx orbT.
  rewrite mulrC; apply: le_trans (ler_wpM2l (ltW hd) he2) _.
  have he3 : d*((c-r^-1)/(2*d))=(c-r^-1)/2.
    by field; rewrite ?pnatr_eq0 ?gt_eqF.
  by rewrite he3.
have hSq : (1+e)^+2<=1+3*e.
  have hB := ler_wpM2r (ltW he) he1.
  rewrite expr2; nra.
have hUp : 4*e+(1+e)^+2/r <= r^-1+e*d.
  have hRi : 0<=r^-1 by rewrite invr_ge0; exact: ltW hr.
  have hL := ler_wpM2r hRi hSq.
  have hEq : 4*e+(1+3*e)/r=r^-1+e*d by rewrite /d; ring.
  lra.
lra.
Qed.

Lemma mk2_height_reach_diagonal_second_form (M : set E) (a v : E)
    (b : X -> X -> X) (r : R) :
  closed M -> @mk2_4_1_height_setup R n m M -> M a ->
  @is_local_second_fundamental_form R n M a b ->
  Tan M a v -> N v = 1 -> 0<r -> (r%:E<=reach M)%E ->
  N (b v v)<=r^-1.
Proof.
move=> hc hM ha hb hv hUnit hr hReach.
have hS := (federer1959_4_18_reach_secant_criterion hc hr).1 hReach.
have [A [Dp [B [d [haA [hUnp [hP1 [hDp [hDB [hSym [hD hEval]]]]]]]]]]] :=
  @mk2_4_2_nearest_projector R n m M a hM ha.
have hPa : npp M a=a := mk2_height_nearest_at_member ha.
have hDv : Dp a v=v by rewrite hDp; exact: height_projector_fixed hM.1 ha hv.
have [d0 [D [hD0 [he [hDval [hF [_ _]]]]]]] :=
  @kolasinski_menne_2017_3_1 R n m M a b hM.1 ha hb.
have heq : d0=d := partial_function_single_valued he hD.
have hDD := hDval v; rewrite heq (height_projector_fixed hM.1 ha hv) in hDD.
have hBv : b v v=B v v.
  by rewrite (hF v v hv hv) (partial_function_single_valued hDD (hEval v hv)).
have hFix : nu M a (b v v)=b v v.
  rewrite mk2_height_normal_projectorE.
  have [_ [W [hW [hMem hPerp]]]] :=
    @allard_finite_tangent_projector_specification R n m M 2%N a isT hM.1 ha.
  have hT : tau M a (b v v)=0.
    apply: (@grassmann_perpendicular_member_zero R X P hP m W); first exact: hMem.
    move=> w hw.
    have hTan : Tan M a w by rewrite hW.
    have [_ _ hbNormal _] := hb.
    have hB0 : P (b v v) w = 0 by rewrite (inner_symmetric hP); exact: hbNormal.
    have hPerp0 := hPerp (b v v) w hw.
    rewrite (bilBl (inner_bilinear hP)) hB0 sub0r in hPerp0.
    by move/(congr1 (fun t : R=>-t)): hPerp0; rewrite opprK oppr0.
  by rewrite hT subr0.
apply: (mk2_height_reach_decay_comparison hr)=> e he0.
have [rho [hR hDom]] := (norm_class_one_zero hP1 haA).1.
have [s [hs hRem]] := norm_differential_remainder (norm_class_one_differential hP1 haA) he0.
have [z [hz hFour]] := mk2_height_reach_second_difference_remainder hP1 hDB he0.
pose t := Num.min rho (Num.min s z)/2.
have hMin : 0<Num.min rho (Num.min s z) by rewrite !lt_min hR hs hz.
have ht : 0<t by rewrite /t divr_gt0 ?ltr0n.
have htM : t<Num.min rho (Num.min s z) by rewrite /t ltr_pdivrMr ?ltr0n //; lra.
move: htM; rewrite !lt_min=> /andP [ht0 /andP [ht1 ht2]].
pose u := t*:v.
have hu : N u=t by rewrite /u (real_seminorm_scale NX.1) hUnit mulr1 (ger0_norm (ltW ht)).
have hun : N (-u)=t by rewrite inner_normN.
have hx1 : A (a+u) := hDom u (ltac:(by rewrite hu)).
have hx2 : A (a-u) := hDom (-u) (ltac:(by rewrite hun)).
pose x := npp M (a+u)-a.
pose y := npp M (a-u)-a.
have hMx := inner_nearest_member_law (federer1959_nearest_point_specification (hUnp _ hx1)).1.
have hMy := inner_nearest_member_law (federer1959_nearest_point_specification (hUnp _ hx2)).1.
have hX : N x<=(1+e)*t.
  have h := hRem u hx1 (ltac:(by rewrite hu)).
  have hL : Dp a u=u by rewrite /u (linZ (hom_linear (Dp a))) hDv.
  rewrite hPa hL hu -/x in h.
  have hB0 := inner_norm_triangle hP (x-u) u.
  rewrite subrK hu in hB0; nra.
have hY : N y<=(1+e)*t.
  have h := hRem (-u) hx2 (ltac:(by rewrite hun)).
  have hLu : Dp a u=u by rewrite /u (linZ (hom_linear (Dp a))) hDv.
  have hL : Dp a (-u)= -u.
    by rewrite -[(-u)]scaleN1r (linZ (hom_linear (Dp a))) hLu.
  rewrite hPa hL hun -/y in h.
  have hB0 := inner_norm_triangle hP (y-(-u)) (-u).
  rewrite subrK hun in hB0; nra.
have hCh1 : N (nu M a x)<=N x^+2/(2*r).
  have h := hS a _ ha hMx.
  by move: h; rewrite -/x (@mk2_height_tangent_distance R n m M a x hM.1 ha) lee_fin.
have hCh2 : N (nu M a y)<=N y^+2/(2*r).
  have h := hS a _ ha hMy.
  by move: h; rewrite -/y (@mk2_height_tangent_distance R n m M a y hM.1 ha) lee_fin.
have hFourBound := hFour u (-u) (ltac:(by rewrite hu)) (ltac:(by rewrite hun)).
have hSec : norm_second_difference (npp M) a u (-u)= -(x+y).
  have hxE : npp M (a+u)=x+a by rewrite /x subrK.
  have hyE : npp M (a-u)=y+a by rewrite /y subrK.
  have hax : a-(x+a)= -x.
    by rewrite opprD addrA (addrAC a (-x) (-a)) subrr add0r.
  by rewrite /norm_second_difference addrK hPa hxE hyE hax opprD !addrA subrK ?opprD opprK.
have hHess : B (-u) u=-(t^+2*:b v v).
  have hNegU : -u=(-t)*:v by rewrite /u scaleNr.
  rewrite {1}hNegU (linZ (hom_linear B)) hom_scaleE /u (linZ (hom_linear (B v))) hBv.
  by rewrite scalerA mulNr -expr2 scaleNr.
rewrite hSec hHess hu hun in hFourBound.
have hP2 : N ((t^+2*:b v v)-(x+y))<=e*(t+t)^+2.
  by move: hFourBound; rewrite opprK addrC.
have hP3 := @mk2_height_normal_projector_nonexpansion R n m M a ((t^+2*:b v v)-(x+y)) hM.1 ha.
have hP4 := le_trans hP3 hP2.
rewrite (linB (hom_linear (nu M a))) (linZ (hom_linear (nu M a))) hFix
  (linD (hom_linear (nu M a))) in hP4.
have hRest := inner_norm_triangle hP (t^+2*:b v v-(nu M a x+nu M a y)) (nu M a x+nu M a y).
rewrite subrK (real_seminorm_scale NX.1) (ger0_norm (sqr_ge0 t)) in hRest.
have hTop := inner_norm_triangle hP (nu M a x) (nu M a y).
have htE : 0<(1+e)*t := mulr_gt0 (addr_gt0 ltr01 he0) ht.
have hXB : N x^+2 <= ((1+e)*t)^+2 :=
  lerXn2r 2%N (inner_norm_nonnegative hP _) (ltW htE) hX.
have hYB : N y^+2 <= ((1+e)*t)^+2 :=
  lerXn2r 2%N (inner_norm_nonnegative hP _) (ltW htE) hY.
have hRinv : 0<(2*r)^-1 by rewrite invr_gt0; exact: mulr_gt0 (ltr0n R 2) hr.
have hXB' := ler_wpM2r (ltW hRinv) hXB.
have hYB' := ler_wpM2r (ltW hRinv) hYB.
have hAll : t^+2*N (b v v)<=t^+2*(4*e+(1+e)^+2/r).
  have hE0 : e*(t+t)^+2+2*(((1+e)*t)^+2/(2*r))=t^+2*(4*e+(1+e)^+2/r).
    by field; rewrite ?pnatr_eq0 ?gt_eqF.
  rewrite -hE0.
  lra.
by move: hAll; rewrite ler_pM2l ?exprn_gt0.
Qed.
End HeightReachCurvatureDiagonal.
