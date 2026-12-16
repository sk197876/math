(** MK2, Remark 5.2. The normal component and the slope correction
    give the printed second-derivative bound. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals lra ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP
  FiniteCoordinates EuclideanHomOperator HomSpaceTopology.
From Allard Require Import AllardOrthogonalProjectors AllardProjectionGapDecomposition.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section RegraphCurvatureEstimate.
Variables (R : realType) (n m : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation P := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hP).
Local Notation NY := (inner_norm hB).
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation H := (Hom X X).
Local Notation J := (Hom Y X).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation OYY := (@euclidean_operator_norm R m m).
Local Notation Id := (hom_of_linear (linear_id X)).
Local Notation proj := (is_orthogonal_projector hP (@coordinate_basisP R n) m).

Lemma mk2_5_2_regraph_normal_correction (s : H) (q : Hom X Y) (j D : J) (I : Hom Y Y) :
  s = hom_comp j q -> cancel I (hom_comp q D) ->
  let L := hom_comp (Id-s) (hom_comp D (hom_comp I q)) in
  (forall z, z-D (I (q z))=(Id-s-L) z) /\
  ((forall u, s (D u)=D u) -> L = 0).
Proof.
move=> hs hInv L.
have hSi z : s (D (I (q z)))=s z.
  by rewrite hs !hom_compE -[q (D (I (q z)))]hom_compE hInv.
split.
- move=> z.
  rewrite (linB (hom_eval_linear z) (Id-s) L) /L !hom_compE.
  rewrite (linB (hom_eval_linear z) Id s)
    (linB (hom_eval_linear (D (I (q z)))) Id s) !hom_of_linearE.
  change (z-D (I (q z))=z-s z-(D (I (q z))-s (D (I (q z))))).
  rewrite hSi.
  by rewrite opprB addrA subrK.
- move=> h; apply: hom_ext=> z.
  by rewrite /L !hom_compE (linB (hom_eval_linear _)) hom_of_linearE h subrr hom_zeroE.
Qed.

Lemma mk2_5_2_regraph_curvature_bound (s L : H) (I : Hom Y Y) (K : Hom Y J)
    (gamma r C : R) :
  proj s -> 0<=gamma -> gamma<1 -> 0<r -> 0<=C ->
  ON L<=C -> OYY I<=Num.sqrt (1+gamma^+2)/(1-gamma^+2) ->
  (forall a b, N (K a b)<=r^-1*(NY a*NY b)) ->
  forall u v, N ((Id-s-L) (K (I u) (I v)))<=
    ((1+C)*(1+gamma^+2)/(r*(1-gamma^+2)^+2))*(NY u*NY v).
Proof.
move=> hs hGamma hG hr hC hL hI hK u v.
pose W := Num.sqrt (1+gamma^+2).
pose a := W/(1-gamma^+2).
pose z := K (I u) (I v).
have hW0 : 0<=1+gamma^+2 by have hSquare := sqr_ge0 gamma; lra.
have hD : 0<1-gamma^+2.
  rewrite subr_gt0.
  have he := @ltr_pXn2r R 2%N isT gamma 1 hGamma (@ler01 R).
  by move: hG; rewrite -he expr1n.
have ha : 0<=a := divr_ge0 (sqrtr_ge0 _) (ltW hD).
have hrInv : 0<=r^-1 by rewrite invr_ge0; exact: ltW.
have hN := (@allard_projector_nonexpansion R n s (orthogonal_projector_idempotent hs)
  (orthogonal_projector_symmetric hs) z).2.
have hb := @hom_operator_norm_bound R X X P P hP hP n _ (@coordinate_basisP R n) L z.
have hLb := le_trans hb (ler_wpM2r (inner_norm_nonnegative hP z) hL).
have hTri := inner_norm_triangle hP ((Id-s) z) (-L z).
rewrite inner_normN in hTri.
have hS : N ((Id-s-L) z)<=(1+C)*N z.
  rewrite (linB (hom_eval_linear _)) mulrDl mul1r.
  exact: le_trans hTri (lerD hN hLb).
have hInvB w : NY (I w)<=a*NY w.
  have hk := @hom_operator_norm_bound R Y Y _ _ hB hB m _ (@coordinate_basisP R m) I w.
  exact: le_trans hk (ler_wpM2r (inner_norm_nonnegative hB w) hI).
have hPu := hInvB u.
have hPv := hInvB v.
have hIprod : NY (I u)*NY (I v)<=(a*NY u)*(a*NY v).
  exact: ler_pM (inner_norm_nonnegative hB _) (inner_norm_nonnegative hB _) hPu hPv.
have hZ := le_trans (hK (I u) (I v)) (ler_wpM2l hrInv hIprod).
have hOneC : 0<=1+C := addr_ge0 ler01 hC.
apply: le_trans hS (le_trans (ler_wpM2l hOneC hZ) _).
have he : (1+C)*(r^-1*((a*NY u)*(a*NY v))) =
    (((1+C)*W^+2)/(r*(1-gamma^+2)^+2))*(NY u*NY v).
  by rewrite /a; field; rewrite ?gt_eqF.
by rewrite he /W sqr_sqrtr.
Qed.
End RegraphCurvatureEstimate.
