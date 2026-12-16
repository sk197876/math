(** MK2, Remark 5.2. The two estimates on the projected
    differential used to bound the new slope and second derivative. *)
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

Section RegraphDifferentialBounds.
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
Local Notation Id := (hom_of_linear (linear_id X)).
Local Notation proj := (is_orthogonal_projector hP (@coordinate_basisP R n) m).

Lemma mk2_regraph_projected_differential_bounds (s t : H) (j L : Hom Y X) gamma :
  proj s -> proj t -> 0<=gamma -> gamma<1 ->
  ON (s-t)<=gamma/Num.sqrt (1+gamma^+2) ->
  (forall v, t (j v) = j v) -> (forall v, N (j v) = NY v) ->
  (forall v, t (L v) = 0) -> (forall v, N (L v)<=gamma*NY v) ->
  forall v,
    ((1-gamma^+2)/Num.sqrt (1+gamma^+2))*NY v<=N (s (j v+L v)) /\
    N ((Id-s) (j v+L v))<=gamma*(1+(Num.sqrt (1+gamma^+2))^-1)*NY v.
Proof.
move=> hs ht hg hG hGap hJ hJN htL hCap v.
pose W := Num.sqrt (1+gamma^+2).
pose d := gamma/W.
have hW0 : 0<1+gamma^+2 by have hq := sqr_ge0 gamma; lra.
have hW : 0<W by rewrite /W sqrtr_gt0.
have hd0 : 0<=d := divr_ge0 hg (ltW hW).
have hN0 : 0<=NY v := inner_norm_nonnegative hB v.
have hS := orthogonal_projector_idempotent hs.
have hSS := orthogonal_projector_symmetric hs.
have hBound w : N ((s-t) w)<=d*N w.
  have hOp := @hom_operator_norm_bound R X X P P hP hP n _ (@coordinate_basisP R n) (s-t) w.
  exact: le_trans hOp (ler_wpM2r (inner_norm_nonnegative hP w) hGap).
have hN1 : N ((Id-s) (j v))<=d*NY v.
  have h := hBound (j v).
  rewrite (linB (hom_eval_linear _)) hJ hJN in h.
  rewrite (linB (hom_eval_linear _)) hom_of_linearE -[j v-s (j v)]opprB inner_normN.
  exact: h.
have hN2 : N (s (L v))<=(d*gamma)*NY v.
  have h := hBound (L v).
  rewrite (linB (hom_eval_linear _)) htL subr0 in h.
  rewrite -mulrA.
  exact: le_trans h (ler_wpM2l hd0 (hCap v)).
have hPyth := @allard_projector_pythagoras R n s hS hSS (j v).
rewrite hJN in hPyth.
have hLower : NY v/W<=N (s (j v)).
  have hQ : 0<=NY v/W := divr_ge0 hN0 (ltW hW).
  have hD0 := inner_norm_nonnegative hP (s (j v)).
  rewrite -(@ler_pXn2r R 2%N isT (NY v/W) (N (s (j v))) hQ hD0).
  have h1 := @lerXn2r R 2%N _ _ (inner_norm_nonnegative hP ((Id-s) (j v))) (mulr_ge0 hd0 hN0) hN1.
  have hSq : (NY v/W)^+2+(d*NY v)^+2 = NY v^+2.
    rewrite /d !exprMn !exprVn [W^+2]sqr_sqrtr ?ltW //.
    by field; rewrite ?gt_eqF ?hW0.
  by lra.
split.
- have hE := inner_norm_triangle hP (s (j v)+s (L v)) (-s (L v)).
  rewrite -addrA addrN addr0 inner_normN in hE.
  have h1 : NY v/W<=N (s (j v+L v))+(d*gamma)*NY v.
    rewrite (linD (hom_linear s)).
    exact: le_trans hLower (le_trans hE (lerD (lexx _) hN2)).
  have he : ((1-gamma^+2)/W)*NY v = NY v/W-(d*gamma)*NY v.
    by rewrite /d; ring.
  by rewrite he lerBlDr.
- have hNC := (@allard_projector_nonexpansion R n s hS hSS (L v)).2.
  have hT := inner_norm_triangle hP ((Id-s) (j v)) ((Id-s) (L v)).
  rewrite (linD (hom_linear (Id-s))).
  apply: le_trans hT (le_trans (lerD hN1 (le_trans hNC (hCap v))) _).
  have he : d*NY v+gamma*NY v = gamma*(1+W^-1)*NY v by rewrite /d; ring.
  by rewrite he.
Qed.
End RegraphDifferentialBounds.
