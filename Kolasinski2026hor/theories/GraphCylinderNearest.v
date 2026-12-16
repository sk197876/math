(** MK2, Corollary 5.6. A point above the inner cylinder has
    its nearest graph point inside the doubled base cylinder. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets functions
  reals lra ring topology normedtype subtype_topology.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric NormDifferentialUP OrthogonalMaps AdjointUP InnerNearestUP MetricSubsetBackground.
From Federer1959 Require Import NearestPointDisplacements NearestPointContinuity.
From Allard Require Import AllardGrassmann.
From MK2 Require Import HeightCylinderGeometry.
From MK2 Require Import GraphHeightComparison.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section GraphCylinderNearest.
Variables (R : realType) (n m : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation P := (@euclidean_inner_product R n).
Local Notation B := (@euclidean_inner_product R m).
Local Notation N := (inner_norm hP).
Local Notation NY := (inner_norm hB).
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation J := (Hom Y X).
Local Notation G := (projection_grassmann R n m).
Local Notation Id := (hom_of_linear (linear_id X)).
Local Notation cyl := (@mk2_closed_cylinder R n m).
Local Notation E := (inner_metric_space hP).

Theorem mk2_5_6_graph_nearest_in_cylinder (f : Y -> X) (p : Hom X Y) (j : J)
    (T : G) (a : E) (gamma r : R) :
  is_orthogonal_map B P (hom_as_linear j) -> is_adjoint B P (hom_as_linear j) (hom_as_linear p) ->
  cancel f p -> set_val T = hom_comp j p -> 0<gamma -> gamma<=1/4 -> 0<r ->
  (forall u v, N ((f u-j u)-(f v-j v))<=gamma*NY (u-v)) ->
  let M := f @` setT in let c := federer1959_nearest_point M a in
  (forall z, M z -> NY (p z)<=r -> cyl T 0 r (r/2) z) ->
  cyl T 0 r r a -> federer1959_unp M a ->
  (a!=c -> exists D : J, has_norm_differential NY N setT f (p c) D) ->
  [ /\ M c, NY (p c)<2*r & forall z, M z -> NY (p z)<=2*r -> cyl T 0 (2*r) r z ].
Proof.
move=> hj hAdj hSection hT hG hCap hr hLip M c hSmall ha hUnp hD.
pose S := set_val T.
pose Q := Id-S.
have [hc _] := federer1959_nearest_point_specification hUnp.
have hcM := inner_nearest_member_law hc.
have hSN z : N (S z) = NY (p z).
  rewrite /S hT hom_compE.
  exact: (orthogonal_map_norm hB hP hj (p z)).
have hQf u : Q (f u) = f u-j u.
  by rewrite /Q (linB (hom_eval_linear _)) hom_of_linearE /S hT hom_compE hSection.
have hOriginM : M (f 0) by exists (0:Y).
have hOrigin : N (Q (f 0))<=r/2.
  have [_ h] := hSmall (f 0) hOriginM (ltac:(by rewrite hSection inner_norm0 ltW)).
  by move: h; rewrite subr0.
have hLarge z (hz : M z) (hpz : NY (p z)<=2*r) : cyl T 0 (2*r) r z.
  split; first by rewrite subr0 -/S hSN.
  rewrite subr0 -/Q.
  have [u _ hU] := hz.
  have hpu : NY u<=2*r by move: hpz; rewrite -hU hSection.
  rewrite -hU.
  have hV := hLip u 0.
  rewrite -!hQf subr0 in hV.
  have hB := inner_norm_triangle hP (Q (f u)-Q (f 0)) (Q (f 0)).
  rewrite subrK in hB.
  apply: le_trans hB (le_trans (lerD hV hOrigin) _).
  have hGe := ler_wpM2l (ltW hG) hpu.
  have hR0 : 0<=2*r := mulr_ge0 (ler0n R 2) (ltW hr).
  have hG2 := ler_wpM2r hR0 hCap.
  have hEq : 1/4*(2*r) = r/2 by field; rewrite ?pnatr_eq0 ?gt_eqF ?ltr0n.
  rewrite hEq in hG2.
  have hBnd := le_trans hGe hG2.
  lra.
pose b := f (p a).
have hb : M b by exists (p a).
have hPb : p b = p a := hSection (p a).
have hVert : p (a-b) = 0 by rewrite (linB (hom_linear p)) hPb subrr.
have hVa : Q (a-b) = a-b.
  by rewrite /Q (linB (hom_eval_linear _)) hom_of_linearE /S hT hom_compE hVert (lin0 (hom_linear j)) subr0.
have haBase : NY (p a)<=r.
  move: ha.1; by rewrite subr0 -/S hSN.
have hbBase : NY (p b)<=r by rewrite hPb.
have hbNormal : N (Q b)<=r/2.
  have [_ h] := hSmall b hb hbBase.
  by move: h; rewrite subr0.
have haNormal : N (Q a)<=r by move: ha.2; rewrite subr0.
have hHeight : N (a-b)<=3/2*r.
  rewrite -hVa (linB (hom_linear Q)).
  have hTri := inner_norm_triangle hP (Q a) (-Q b).
  rewrite inner_normN in hTri.
  apply: le_trans hTri (le_trans (lerD haNormal hbNormal) _).
  have hEq : r+r/2 = 3/2*r.
    by field; rewrite ?pnatr_eq0 ?gt_eqF ?ltr0n.
  by rewrite hEq.
have [hNear _ hChord hChain _] := @mk2_5_4_height_comparison R n m f p j gamma a b c
  hj hAdj hSection hG hLip hb hc hVert hD.
have hW : Num.sqrt (1+gamma^+2)<=Num.sqrt (17/16:R).
  have hG2 := lerXn2r 2%N (ltW hG) (ltW (divr_gt0 (@ltr01 R) (ltr0n R 4))) hCap.
  have hE : 1+(1/4:R)^+2 = 17/16 by field; rewrite ?pnatr_eq0 ?gt_eqF ?ltr0n.
  have hSum := lerD (lexx 1) hG2.
  rewrite -hE ler_sqrt ?addr_ge0 ?sqr_ge0 ?ler01 //.
have hC1 : gamma*Num.sqrt (1+gamma^+2)<=Num.sqrt (17:R)/16.
  have h17 := sqrtr_ge0 (17:R).
  have hQ := ler_pM (ltW hG) (sqrtr_ge0 _) hCap hW.
  have hE : Num.sqrt (17/16:R) = Num.sqrt (17:R)/4.
    have h16 : (16:R) = 4^+2 by rewrite expr2; ring.
    by rewrite sqrtrM ?ler0n // sqrtrV ?ler0n // h16 sqrtr_sqr ger0_norm ?ler0n.
  rewrite hE in hQ.
  have he : 1/4*(Num.sqrt (17:R)/4) = Num.sqrt (17:R)/16 by field; rewrite ?pnatr_eq0 ?gt_eqF ?ltr0n.
  by rewrite he in hQ.
have hC2 : Num.sqrt (17:R)/16<=3/8.
  have hSqrt : Num.sqrt (17:R)<=6.
    rewrite -(@ler_pXn2r R 2%N isT _ _ (sqrtr_ge0 _) (ler0n R 6)) sqr_sqrtr ?ler0n //.
    have h6 : (6:R)^+2 = 36 by rewrite expr2; ring.
    by rewrite h6 ler_nat.
  have hE : (6:R)/16 = 3/8 by field; rewrite ?pnatr_eq0 ?gt_eqF ?ltr0n.
  have h16 : 0<=(16:R)^-1 by rewrite invr_ge0 ler0n.
  have hMon : Num.sqrt (17:R)/16 <= (6:R)/16 := ler_wpM2r h16 hSqrt.
  by rewrite hE in hMon.
have hBc : N (b-c)<=3/8*N (a-b).
  have hStep := le_trans hChord hChain.
  have hC3 := le_trans hC1 hC2.
  apply: le_trans hStep _.
  have hScale := ler_wpM2r (inner_norm_nonnegative hP (a-c)) hC3.
  have hC4 : (0:R)<=3/8 by rewrite divr_ge0 ?ler0n.
  exact: le_trans hScale (ler_wpM2l hC4 hNear).
have hPN z : NY (p z)<=N z by rewrite -hSN; exact: (mk2_cylinder_projection_nonexpansion T z).1.
have hPc : NY (p c)<2*r.
  have hEq : p c = p b+p (c-b) by rewrite (linB (hom_linear p)) addrC subrK.
  rewrite hEq.
  have hTri := inner_norm_triangle hB (p b) (p (c-b)).
  have hx := le_trans hTri (lerD hbBase (hPN (c-b))).
  have he : N (c-b) = N (b-c) by rewrite -[c-b]opprB inner_normN.
  rewrite he in hx.
  have hNon : (0:R)<=3/8 by rewrite divr_ge0 ?ler0n.
  have hBound := le_trans hx (lerD (lexx r) (le_trans hBc (ler_wpM2l hNon hHeight))).
  have hE : r+3/8*(3/2*r) = 25/16*r by field; rewrite ?pnatr_eq0.
  rewrite hE in hBound.
  apply: le_lt_trans hBound _; by rewrite ltr_pM2r //; lra.
by split.
Qed.
End GraphCylinderNearest.
