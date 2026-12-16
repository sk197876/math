(** MK2, Remark 5.2. The inverse projection bound, the new graph
    slope, and the bound on the correction in its second derivative. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals lra ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP
  FiniteCoordinates EuclideanHomOperator HomSpaceTopology.
From Allard Require Import AllardOrthogonalProjectors AllardProjectionGapDecomposition.
From MK2 Require Import RegraphSlopeConstants RegraphDifferentialBounds.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section RegraphSlopeEstimates.
Variables (R : realType) (n m : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation P := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hP).
Local Notation NY := (inner_norm hB).
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation H := (Hom X X).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation OYX := (@euclidean_operator_norm R m n).
Local Notation OYY := (@euclidean_operator_norm R m m).
Local Notation Id := (hom_of_linear (linear_id X)).
Local Notation proj := (is_orthogonal_projector hP (@coordinate_basisP R n) m).

Theorem mk2_5_2_regraph_slope_estimates (s t : H) (pstar qstar L : Hom Y X)
    (q : Hom X Y) (I : Hom Y Y) (gamma : R) :
  proj s -> proj t -> 0<=gamma -> gamma<1 ->
  ON (s-t)<=gamma/Num.sqrt (1+gamma^+2) ->
  (forall v, t (pstar v)=pstar v) -> (forall v, N (pstar v)=NY v) ->
  (forall v, t (L v)=0) -> (forall v, N (L v)<=gamma*NY v) ->
  s = hom_comp qstar q -> (forall v, N (qstar v)=NY v) ->
  cancel I (hom_comp q (pstar+L)) ->
  let D := pstar+L in
  let A := hom_comp D I-qstar in
  let C := mk2_regraph_slope_bound gamma in
  [ /\ OYY I<=Num.sqrt (1+gamma^+2)/(1-gamma^+2),
    OYX A<=C &
    ON (hom_comp (Id-s) (hom_comp D (hom_comp I q)))<=C ].
Proof.
move=> hs ht hg hG hGap hPfix hPN hPL hLip hS hQN hInv D A C.
pose W := Num.sqrt (1+gamma^+2).
pose a := (1-gamma^+2)/W.
pose b := gamma*(1+W^-1).
have hW : 0<W.
  rewrite /W sqrtr_gt0; have h0 := sqr_ge0 gamma; lra.
have hDen : 0<1-gamma^+2.
  rewrite subr_gt0.
  have he := @ltr_pXn2r R 2%N isT gamma 1 hg (@ler01 R).
  by move: hG; rewrite -he expr1n.
have ha : 0<a := divr_gt0 hDen hW.
have hWi0 : 0<=W^-1 by rewrite invr_ge0; exact: ltW hW.
have hb : 0<=b := mulr_ge0 hg (addr_ge0 ler01 hWi0).
have hC : b/a=C := mk2_regraph_slope_quotient hg hG.
have hC0 : 0<=C by rewrite -hC; exact: divr_ge0 hb (ltW ha).
have hQI v : q (D (I v)) = v := hInv v.
have hI v : a*NY (I v)<=NY v.
  have hD := (@mk2_regraph_projected_differential_bounds R n m s t pstar L
    gamma hs ht hg hG hGap hPfix hPN hPL hLip (I v)).1.
  have hE : s (pstar (I v)+L (I v))=qstar v.
    by rewrite hS hom_compE -hom_addE -/D hQI.
  by rewrite hE hQN in hD.
have hA v : A v = (Id-s) (D (I v)).
  rewrite /A (linB (hom_eval_linear _)) hom_compE.
  by rewrite (linB (hom_eval_linear _)) hom_of_linearE hS hom_compE hQI.
have hAB v : N (A v)<=C*NY v.
  rewrite hA /D hom_addE.
  have hD := (@mk2_regraph_projected_differential_bounds R n m s t pstar L
    gamma hs ht hg hG hGap hPfix hPN hPL hLip (I v)).2.
  apply: le_trans hD _.
  have h1 : NY (I v)<=NY v/a.
    by rewrite ler_pdivlMr // [NY (I v)*a]mulrC.
  have h2 := ler_wpM2l hb h1.
  have he : b*(NY v/a)=(b/a)*NY v by ring.
  by rewrite he hC in h2.
split.
- have he : a^-1=W/(1-gamma^+2).
    rewrite /a; field; by rewrite ?gt_eqF.
  have ha0 : 0<=a^-1 by rewrite invr_ge0; exact: ltW.
  have hi v : NY (I v)<=a^-1*NY v.
    rewrite [a^-1*NY v]mulrC ler_pdivlMr // [NY (I v)*a]mulrC.
    exact: hI.
  have hInvNorm := @hom_operator_norm_least R Y Y _ _ hB hB m _
    (@coordinate_basisP R m) I (a^-1) ha0 hi.
  by move: hInvNorm; rewrite he.
- exact: (@hom_operator_norm_least R Y X _ _ hB hP m _ (@coordinate_basisP R m) A C hC0 hAB).
- apply: (@hom_operator_norm_least R X X P P hP hP n _ (@coordinate_basisP R n) _ C hC0)=> z.
  rewrite !hom_compE -hA.
  have hN : NY (q z)<=N z.
    rewrite -hQN -hom_compE -hS.
    exact: (@allard_projector_nonexpansion R n s (orthogonal_projector_idempotent hs)
      (orthogonal_projector_symmetric hs) z).1.
  exact: le_trans (hAB _) (ler_wpM2l hC0 hN).
Qed.
End RegraphSlopeEstimates.
