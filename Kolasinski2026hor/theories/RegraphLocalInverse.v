(** MK2, Remark 5.2. The projection of the immersion has a local
    inverse of the same regularity at a point of invertible differential. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals lra ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP
  FiniteCoordinates EuclideanHomOperator HomSpaceTopology
  NormDifferentialUP NormClassOneUP NormRegularity NormClassOneRestriction
  NormRegularityOperations NormOpenDomainLaws NormLocalDiffeomorphism NormDiffeomorphismUP
  FiniteLinearInverseField EuclideanOwnNormCompleteness.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegraphLocalInverse.
Variables (R : realType) (m : nat).
Local Notation hP := (@euclidean_inner_productP R m).
Local Notation P := (@euclidean_inner_product R m).
Local Notation Y := (R_n R m).
Local Notation H := (Hom Y Y).
Local Notation N := (inner_norm hP).
Local Notation NX := (inner_norm_real_norm hP).
Local Notation ON := (@euclidean_operator_norm R m m).
Local Notation bP := (@coordinate_basisP R m).

Lemma mk2_regraph_local_inverse (F : Y -> Y) (D : Y -> H) k :
  is_norm_class_one_field N N setT F D -> norm_class NX NX setT F k ->
  injective (D 0) ->
  exists (r : R) (G : Y -> Y), 0<r /\
    is_norm_diffeomorphism NX NX [set x | N (x-0)<r]
      (F @` [set x | N (x-0)<r]) F G k.
Proof.
move=> hD hF hInjective.
have [M [hDM hMD]] := finite_injective_linear_inverse_exists bP hInjective.
pose C := ON M+1.
have hC0 : 0<=ON M := hom_operator_norm_nonnegative hP hP bP M.
have hC : 0<C by rewrite /C; lra.
have hM v : N v<=C*N (D 0 v).
  have h := @hom_operator_norm_bound R Y Y P P hP hP m _ bP M (D 0 v).
  rewrite hDM in h.
  apply: le_trans h (ler_wpM2r (inner_norm_nonnegative hP _) _).
  by rewrite /C lerDl.
pose e := 1/(2*C).
have he : 0<e by rewrite /e divr_gt0 ?mulr_gt0 ?ltr0n.
have [d [hd hDiff]] := norm_class_one_continuity hD (I : setT (0:Y)) he.
pose A := [set x : Y | N (x-0)<d].
have hA : A 0.
  change (N ((0:Y)-0)<d); by rewrite subrr inner_norm0.
have hInterior x (hx : A x) : norm_domain_interior N A x.
  exact: (@norm_open_ball_domain_interior R Y N NX 0 d x hx).
have hDA := @norm_class_one_field_open_restriction R Y Y N N setT A F D
  (fun _ _=>I) hInterior hD.
have hFA := @norm_class_open_restriction R Y Y N N NX NX setT A F k
  (fun _ _=>I) hInterior hF.
have hL x (hx : A x) v : N ((D x-D 0) v)<=e*N v.
  have h := hDiff (x-0) I hx v.
  by rewrite subr0 add0r in h.
have hCE : C*e = 1/2.
  have hCne : C!=0 by rewrite gt_eqF.
  rewrite /e; field; by rewrite ?hCne.
have hInj x (hx : A x) : injective (D x).
  move=> v w hVW; apply/eqP; rewrite -subr_eq0 -(inner_norm_eq0 hP); apply/eqP.
  have h0 : D x (v-w) = 0 by rewrite (linB (hom_linear (D x))) hVW subrr.
  have hErr := hL x hx (v-w).
  rewrite (linB (hom_eval_linear _)) h0 sub0r inner_normN in hErr.
  have hSmall := le_trans (hM (v-w)) (ler_wpM2l (ltW hC) hErr).
  rewrite mulrA hCE in hSmall.
  have hN0 := inner_norm_nonnegative hP (v-w).
  lra.
have [E hE] := @norm_finite_inverse_field_exists R Y N NX m _ bP A D hInj.
have [r [hr [hSub [G hG]]]] := @norm_local_diffeomorphism_from_inverse_field R Y N NX
  (@euclidean_own_norm_complete R m) A F D E 0 k hFA hDA hA
  (fun x hx=>(hE x hx).1) (fun x hx=>(hE x hx).2.1) (fun x hx=>(hE x hx).2.2).
by exists r,G.
Qed.
End RegraphLocalInverse.
