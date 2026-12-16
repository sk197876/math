(** MK2, Remark 5.2. The Lipschitz bound in the original coordinates
    gives the precise angle between the base and tangent planes. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP
  FiniteCoordinates EuclideanHomOperator HomSpaceTopology NormDifferentialUP
  NormDifferentialLinear NormDifferentialSubtraction NormDifferentialInverseIdentities
  NormDifferentialLipschitzBound NormFiniteLinearBound NormOpenDomainLaws.
From Allard Require Import AllardOrthogonalProjectors AllardProjectionGapDecomposition.
From Kolasinski2017 Require Import GraphSlopeProjection.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegraphBaseAngle.
Variables (R : realType) (n m : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation N := (inner_norm hP).
Local Notation NY := (inner_norm hB).
Local Notation NX := (inner_norm_real_norm hP).
Local Notation hNY := (inner_norm_real_norm hB).
Local Notation H := (Hom X X).
Local Notation J := (Hom Y X).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation OYX := (@euclidean_operator_norm R m n).
Local Notation bP := (@coordinate_basisP R n).
Local Notation bB := (@coordinate_basisP R m).
Local Notation proj := (is_orthogonal_projector hP bP m).

Lemma mk2_5_2_original_graph_derivative_bound (f : Y -> X) (p : Hom X Y) (j D : J)
    (x : Y) (gamma : R) :
  0<=gamma -> cancel f p -> has_norm_differential NY N setT f x D ->
  (forall u v, N ((f u-j u)-(f v-j v))<=gamma*NY (u-v)) ->
  cancel D p /\ OYX (D-j)<=gamma.
Proof.
move=> hg hP0 hD hLip.
have hPb := @norm_finite_linear_bounded R X Y N NY NX hNY n _ bP p.
have hJb := @norm_finite_linear_bounded R Y X NY N hNY NX m _ bB j.
have hPd := @norm_differential_linear R X Y N NY NX hNY setT (f x) p
  (norm_full_domain_interior N (f x)) hPb.
have hID := @norm_differentials_left_inverse R Y X NY N hNY NX setT setT f p
  x D p (fun _ _=>I) (fun u _=>hP0 u) hD hPd.
split.
- move=> u; exact: (congr1 (fun L : Hom Y Y=>L u) hID).
- have hJd := @norm_differential_linear R Y X NY N hNY NX setT x j
    (norm_full_domain_interior NY x) hJb.
  have hHd := norm_differential_subtract hNY NX hD hJd.
  have hHom := @norm_differential_global_lipschitz_bound R Y X NY N hNY NX
    (fun z=>f z-j z) x (D-j) gamma hHd hLip.
  exact: (@hom_operator_norm_least R Y X _ _ hB hP m _ bB (D-j) gamma hg hHom).
Qed.

Lemma mk2_5_2_original_graph_angle (s t : H) (p : Hom X Y) (j D : J) (gamma : R) :
  proj s -> proj t -> 0<=gamma ->
  t = hom_comp j p -> cancel j p -> cancel D p -> (forall v, N (j v)=NY v) ->
  (forall z, s z = z <-> range D z) -> OYX (D-j)<=gamma ->
  ON (s-t)<=gamma/Num.sqrt (1+gamma^+2).
Proof.
move=> hs ht hg hT hJ hD hJN hRange hBound.
pose L := D-j.
pose eta := hom_comp L p.
have hTp v : p (t v) = p v by rewrite hT hom_compE hJ.
have hLp u : p (L u) = 0.
  by rewrite /L (linB (hom_eval_linear _)) (linB (hom_linear p)) hD hJ subrr.
have hEta v : eta (t v) = eta v by rewrite /eta !hom_compE hTp.
have hEtaT v : t (eta v) = 0 by rewrite hT /eta !hom_compE hLp (lin0 (hom_linear j)).
have hLinGraph z : s z = z <-> kolasinski_2017_linear_graph t eta z.
  rewrite hRange; split.
  - move=> [u _ hu].
    exists (j u); split; first by rewrite hT hom_compE hJ.
    rewrite /eta hom_compE hJ /L (linB (hom_eval_linear _)).
    by rewrite addrC subrK.
  - move=> [w [hw hz]].
    have hW : j (p w) = w by rewrite -hom_compE -hT.
    exists (p w); first exact I.
    rewrite hz /eta hom_compE /L (linB (hom_eval_linear _)) hW.
    by rewrite addrC subrK.
have hA := @kolasinski_2017_4_2_projection_gap R n m s t eta hs ht hEta hEtaT hLinGraph.
have hE : ON eta<=gamma.
  apply: (@hom_operator_norm_least R X X _ _ hP hP n _ bP eta gamma hg)=> v.
  rewrite /eta hom_compE.
  have hPv : NY (p v)<=N v.
    rewrite -hJN -hom_compE -hT.
    exact: (@allard_projector_nonexpansion R n t (orthogonal_projector_idempotent ht)
      (orthogonal_projector_symmetric ht) v).1.
  have hNorm := @hom_operator_norm_bound R Y X _ _ hB hP m _ bB L (p v).
  have hLip := le_trans hNorm (ler_wpM2r (inner_norm_nonnegative hB _) hBound).
  exact: le_trans hLip (ler_wpM2l hg hPv).
have hN0 : 0<=ON eta := hom_operator_norm_nonnegative hP hP bP eta.
have hD0 : 0<=ON (s-t) := hom_operator_norm_nonnegative hP hP bP (s-t).
have hW0 : 0<=1+gamma^+2 by have hSq := sqr_ge0 gamma; lra.
have hSqrt := sqrtr_ge0 (1+gamma^+2).
have hRight : 0<=gamma/Num.sqrt (1+gamma^+2) := divr_ge0 hg hSqrt.
rewrite -(@ler_pXn2r R 2%N isT (ON (s-t)) (gamma/Num.sqrt (1+gamma^+2)) hD0 hRight).
rewrite hA exprMn exprVn sqr_sqrtr //.
exact: kolasinski_2017_slope_fraction hN0 hg hE.
Qed.
End RegraphBaseAngle.
