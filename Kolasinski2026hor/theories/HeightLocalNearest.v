(** MK2, Remark 4.2. Every submanifold point has an ambient
    neighbourhood of unique nearest points. Local closedness
    allows minimisation on the closure, and the normal bundle's
    local inverse of addition gives uniqueness. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal lra topology.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities InnerMetric InnerNearestUP HilbertFormCompactness RealNormUP NormMetric
  EuclideanSubmanifoldUP CriticalManifoldClassLaws IndecomposableSubmanifoldClosure
  EuclideanBundleUP EuclideanBlockCoordinates EuclideanBlockLinearMaps EuclideanBoundedCartesianProduct
  NormDifferentialUP NormBoundedLinearTopology TangentConeUP NormalConeUP WhitneyNearestCenters.
From Federer1959 Require Import NearestPointDisplacements NearestPointNormal.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNormalAdditionInjective.
From MK2 Require Import ShapeOperatorContraction NormalBundleAddition.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightLocalNearest.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R (n+n)).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation GN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation E := (inner_metric_space hP).
Local Notation P := (@euclidean_first_block_map R n n).
Local Notation Q := (@euclidean_last_block_map R n n).
Local Notation join := (@euclidean_block_join R n n).
Local Notation normal := (@euclidean_normal_bundle R n).
Local Notation add := (@mk2_normal_bundle_addition R n).
Local Notation npp := (@federer1959_nearest_point R n).
Local Notation Unp := (@federer1959_unp R n).

Lemma mk2_height_local_nearest_point (M : set E) (a : E) :
  @is_euclidean_submanifold R n m 2 M -> M a ->
  exists r : R, 0 < r /\ forall x : E, N n (x-a)<r ->
    Unp M x /\ Unp (closure M) x /\ npp M x = npp (closure M) x.
Proof.
move=> hM ha.
pose C : set E := closure M.
have hC : closed C := @closed_closure [the topologicalType of E] M.
have hMC : M `<=` C := @subset_closure [the topologicalType of E] M.
have hC0 : C !=set0 by exists a; exact: hMC.
have hM1 := @critical_submanifold_lower_class R n m 2%N 1%N M (ltac:(by [])) hM.
have hBad := @submanifold_closure_difference_closed R n m M hM1 C hC (fun _ h=>h).
pose T := [set v : E | ~ (C v /\ ~ M v)].
have hTa : T a by move=> [_ h]; exact: h ha.
have hTO : open T := closed_openC hBad.
have hT : nbhs a T := open_nbhs_nbhs (conj hTO hTa).
have [d hd hInside] := proj1 (metricType_numDomainType.nbhs_mdistP a T) hT.
have hClose z (hz : C z) (hzD : N n (z-a)<d) : M z.
  have hz' : mdist a z < d.
    change (is_true (N n (a-z)<d)); by rewrite (real_seminorm_subtract (GN n).1).
  have ht : T z := hInside z hz'.
  apply/not_notP=> hn.
  exact (ht (conj hz hn)).
have hPJ u v : P (join (u,v)) = u := congr1 fst (@euclidean_block_joinK R n n (u,v)).
have hQJ u v : Q (join (u,v)) = v := congr1 snd (@euclidean_block_joinK R n n (u,v)).
pose z := join (a,0).
have hz : normal M z.
  rewrite /normal /euclidean_normal_bundle /z hPJ hQJ; split=> //.
  by move=> v _; rewrite (bil0l (inner_bilinear hP)).
have [W [[e [he hInsideW]] hInj]] := @mk2_height_local_normal_addition_injective R n m M z hM hz
  (ltac:(move=> B hB; by rewrite /z hQJ inner_norm0 mule0 lte_fin ltr01)).
pose r := Order.min d e / 4.
have hr : 0 < r by rewrite /r divr_gt0 ?ltr0n // lt_min hd he.
exists r; split=> // x hx.
have hInv4 : 0 <= (4:R)^-1 by rewrite invr_ge0 ler0n.
have hD : N n (x-a) < d/4.
  apply: lt_le_trans hx _.
  rewrite /r; apply: ler_wpM2r=> //; by rewrite ge_min lexx.
have hE : N n (x-a) < e/4.
  apply: lt_le_trans hx _.
  rewrite /r; apply: ler_wpM2r=> //; by rewrite ge_min lexx orbT.
have h4pos : 0 < (4:R) by rewrite ltr0n.
rewrite !(ltr_pdivlMr _ _ h4pos) in hD hE.
have hX0 := inner_norm_nonnegative hP (x-a).
have hTriangles b (hb : N n (x-b) <= N n (x-a)) : N n (b-a) <= 2*N n (x-a).
  have hA := inner_norm_triangle hP (b-x) (x-a).
  rewrite addrA subrK (real_seminorm_subtract (GN n).1 b x) in hA.
  lra.
have hInsideC b (hb : C b) (hDist : N n (x-b) <= N n (x-a)) : M b.
  apply: hClose hb _.
  have hN := hTriangles b hDist.
  nra.
have hInW b (hb : is_inner_nearest hP x M b) : W (join (b,x-b)).
  pose w := join (b,x-b)-z.
  have hD1 := inner_nearest_minimal_law hb ha.
  have ht := hTriangles b hD1.
  have hP' : P w = b-a by rewrite /w (linB (hom_linear P)) /z !hPJ.
  have hQ' : Q w = x-b by rewrite /w (linB (hom_linear Q)) /z !hQJ subr0.
  have hTri := @euclidean_block_norm_triangle R n n w.
  change (is_true (N (n+n) w <= N n (P w)+N n (Q w))) in hTri.
  rewrite hP' hQ' in hTri.
  have hw : N (n+n) w < e by nra.
  by move: (hInsideW w hw); rewrite /w addrC subrK.
have hUnique b c (hb : is_inner_nearest hP x M b) (hc : is_inner_nearest hP x M c) : b = c.
  pose zb := join (b,x-b); pose zc := join (c,x-c).
  have hNor t (ht : is_inner_nearest hP x M t) : normal M (join (t,x-t)).
    rewrite /euclidean_normal_bundle hPJ hQJ.
    exact (conj (inner_nearest_member_law ht) (federer1959_nearest_point_normal ht)).
  have hAdd t : add (join (t,x-t)) = x.
    by rewrite /mk2_normal_bundle_addition hom_addE hPJ hQJ addrC subrK.
  have hEq : add zb = add zc by rewrite /zb /zc !hAdd.
  have hh := hInj zb zc (hNor b hb) (hNor c hc) (hInW b hb) (hInW c hc) hEq.
  by move: (congr1 (fun v : Z => P v) hh); rewrite /zb /zc !hPJ.
have hNearC b (hb : is_inner_nearest hP x C b) : is_inner_nearest hP x M b.
  split.
  - exact: hInsideC (inner_nearest_member_law hb) (inner_nearest_minimal_law hb (hMC _ ha)).
  - move=> y hy; exact (inner_nearest_minimal_law hb (hMC y hy)).
have [b hb] := @whitney_nearest_point_exists R n C hC hC0 x.
have hbM := hNearC b hb.
have heM : federer1959_unique_nearest M x b := conj hbM (fun c hc=>esym (hUnique b c hbM hc)).
have heC : federer1959_unique_nearest C x b := conj hb (fun c hc=>esym (hUnique b c hbM (hNearC c hc))).
have hMnp : Unp M x by exists b.
have hCnp : Unp C x by exists b.
split=> //; split=> //.
have hbM' := (federer1959_nearest_point_specification hMnp).2 b hbM.
have hbC' := (federer1959_nearest_point_specification hCnp).2 b hb.
by rewrite -hbM' -hbC'.
Qed.
End HeightLocalNearest.
