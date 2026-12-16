(** MK2, Remark 4.9. Polarisation converts the diagonal curvature
    estimate into the bilinear norm bound. Then the supremum of the
    curvature norms bounds the reach from above. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal lra ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric InnerNormalization InnerParallelogram
  HilbertFormCompactness RealNormUP TangentConeUP EuclideanSubmanifoldUP
  GrassmannSubspaces SubspaceCarrier ModuleQuotient.
From Allard Require Import AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector.
From Federer1959 Require Import ReachDefinition NearestPointDisplacements.
From KolasinskiMenne2017 Require Import SecondFundamentalFormProjector.
From MK2 Require Import ShapeOperatorContraction HeightCurvatureBound HeightCurvatureSecondForm HeightTube.
From MK2 Require Import HeightReachCurvatureDiagonal.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightReachCurvatureBound.
Variables (R : realType) (n m : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation NX := (inner_norm_real_norm hP).
Local Notation X := (R_n R n).
Local Notation E := (inner_metric_space hP).
Local Notation H := (Hom X X).
Local Notation Tan M a := (norm_tangent_cone N M a).
Local Notation K := (@mk2_height_curvature_bound R n m).
Local Notation reach := (@federer1959_reach R n).
Local Notation curvrad := (@mk2_height_curvature_radius R n m).

Lemma mk2_height_reach_second_form_norm (M : set E) (a : E) (b : X -> X -> X) (r : R) :
  closed M -> @mk2_4_1_height_setup R n m M -> M a ->
  @is_local_second_fundamental_form R n M a b ->
  0<r -> (r%:E<=reach M)%E ->
  (mk2_second_fundamental_form_norm (Tan M a) b<=(r^-1)%:E)%E.
Proof.
move=> hc hM ha hb hr hR.
have hInv : 0<r^-1 by rewrite invr_gt0.
have [d [D [hD [hd [hVal [hRel [_ _]]]]]]] :=
  @kolasinski_menne_2017_3_1 R n m M a b hM.1 ha hb.
have [_ [W [hW _]]] := @allard_finite_tangent_projector_specification R n m M 2%N a isT hM.1 ha.
have hZ w (hw : Tan M a w) : N (D w w)<=N w^+2/r.
  case: (eqVneq w 0) hw=> [->|hw0] hw.
    by rewrite (lin0 (hom_linear D)) hom_zeroE inner_norm0 expr0n // mul0r.
  pose e := inner_normalize hP w.
  have he : N e = 1 := inner_normalize_norm hP hw0.
  have hE : Tan M a e.
    move: hw; rewrite hW=> hw; rewrite /e /inner_normalize.
    exact: subspace_scale.
  have hB := @mk2_height_reach_diagonal_second_form R n m M a e b r hc hM ha hb hE he hr hR.
  have hS : w=N w*:e := esym (inner_normalizeK hP hw0).
  have hBig : D w w=N w^+2*:D e e.
    rewrite {1 2}hS (linZ (hom_linear D)) hom_scaleE (linZ (hom_linear (D e))).
    by rewrite scalerA -expr2.
  rewrite hBig (real_seminorm_scale NX.1) (ger0_norm (sqr_ge0 _)) -(hRel e e hE hE).
  change (N w^+2*N (b e e)<=N w^+2*r^-1).
  exact (ler_wpM2l (sqr_ge0 (N w)) hB).
apply: ge_ereal_sup=> _ [->|[u [v [hu [hv [huN [hvN ->]]]]]]]; first by rewrite lee_fin ltW.
rewrite lee_fin.
have huV : Tan M a (u+v) by move: hu hv; rewrite hW=> hu hv; exact: subspace_add.
have huNV : Tan M a (u-v) by move: hu hv; rewrite hW=> hu hv; exact: subspace_sub.
have h1 := hZ _ huV.
have h2 := hZ _ huNV.
have [hbSym _ _ _] := hb.
have hS : D u v=D v u by rewrite -(hRel v u hv hu) -(hRel u v hu hv) (hbSym v u hv hu).
have hPlus : D (u+v) (u+v) = (D u u+D v v)+(D v u+D v u).
  rewrite (linD (hom_linear D)) hom_addE (linD (hom_linear (D u)))
    (linD (hom_linear (D v))) hS [D v u+D v v]addrC.
  by rewrite addrACA.
have hMinus : D (u-v) (u-v) = (D u u+D v v)-(D v u+D v u).
  rewrite (linB (hom_linear D)) (linB (hom_eval_linear _))
    (linB (hom_linear (D u))) (linB (hom_linear (D v))) hS opprB.
  by rewrite addrACA opprD.
have hEq : D (u+v) (u+v)-D (u-v) (u-v) = 4*:D v u.
  pose p := D u u+D v v.
  pose s := D v u+D v u.
  rewrite hPlus hMinus -/p -/s opprB [s-p]addrC addrACA subrr add0r /s.
  have h4 : (4:R)=(1+1)+(1+1) by ring.
  by rewrite h4 !scalerDl !scale1r.
have hB := inner_norm_triangle hP (D (u+v) (u+v)) (-D (u-v) (u-v)).
rewrite hEq (real_seminorm_scale NX.1) (ger0_norm (ler0n R 4)) inner_normN in hB.
have hPar := inner_parallelogram hP u v.
rewrite huN hvN !expr1n in hPar.
have h4 : N (u+v)^+2/r+N (u-v)^+2/r=4*r^-1.
  rewrite -mulrDl hPar; ring.
have hTop := le_trans hB (lerD h1 h2).
rewrite h4 in hTop.
by rewrite (hRel u v hu hv); move: hTop; rewrite ler_pM2l ?ltr0n.
Qed.

Lemma mk2_height_reach_le_curvature_radius (M : set E) :
  closed M -> @mk2_4_1_height_setup R n m M -> (reach M<=curvrad M)%E.
Proof.
move=> hc hM.
have hK0 := @mk2_height_curvature_nonnegative R n m M.
have hFin : K M \is a fin_num by rewrite (ge0_fin_numE hK0); exact: hM.2.
pose k := fine (K M).
have hK : K M=k%:E := esym (fineK hFin).
have hk0 : 0<=k by move: hK0; rewrite hK lee_fin.
rewrite /mk2_height_curvature_radius; case: pselect=> [hEq|hNe]; first exact: leey.
have hk : 0<k.
  rewrite lt_neqAle hk0 andbT eq_sym.
  apply/eqP=> he; apply: hNe; by rewrite hK he.
change (reach M<=(k^-1)%:E)%E.
apply: contraT; rewrite -ltNge=> hFail.
have [r [hr hR]] : exists r : R, k^-1<r /\ (r%:E<=reach M)%E.
  case hR: (reach M)=> [s| |].
  - exists s; split; first by move: hFail; rewrite hR lte_fin.
    exact: lexx.
  - exists (k^-1+1); split; first by rewrite ltrDl.
    exact: leey.
  - by move: hFail; rewrite hR ltNge leNye.
have hr0 : 0<r := lt_trans (ltac:(by rewrite invr_gt0):0<k^-1) hr.
have hBound : (K M<=(r^-1)%:E)%E.
  rewrite (mk2_4_2_curvature_second_form hM.1).
  apply: ge_ereal_sup=> _ [->|[a [b [ha [hb ->]]]]].
  - by rewrite lee_fin invr_ge0 ltW.
  - exact: mk2_height_reach_second_form_norm hc hM ha hb hr0 hR.
move: hBound; rewrite hK lee_fin -div1r ler_pdivlMr // => hB.
have hT : 1<r*k.
  by move: hr; rewrite -div1r ltr_pdivrMr.
by move: hB; rewrite mulrC leNgt hT.
Qed.
End HeightReachCurvatureBound.
