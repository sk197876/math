(** Allard (1972), 8.9(3). A square linear map and its
    adjoint have the same least squared norm on unit vectors,
    by the eigenvector transfer between the two Gram maps. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerProductUP InnerProductLaws HilbertFormCompactness
  FiniteCoordinates EuclideanLinearMaps EuclideanAdjoint AdjointUP AdjointLaws AdjointSurjectivity
  OrthonormalFamilies OrthonormalParseval SymmetricEigenbasis EigenbasisUP
  OrthonormalBilinearCoordinates InnerNormalization.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section AllardLeastSingularValue.
Variables (R : realType) (k : nat).
Local Notation n := k.+1.
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation adj := (@euclidean_adjoint R n).

Lemma allard_gram_least_eigenvector (F : H) :
  exists (v : X) (c : R), N v = 1 /\
    adj F (F v) = c*:v /\ N (F v)^+2=c /\ forall u, c*N u^+2<=N (F u)^+2.
Proof.
pose G := hom_comp (adj F) F.
have hG u v : P (G u) v = P u (G v).
  rewrite /G !hom_compE (euclidean_adjoint_pairing F u (F v)).
  by rewrite (inner_symmetric hP (adj F (F u)) v) euclidean_adjoint_pairing (inner_symmetric hP (F v)).
have [e [l [he hOrth hEig]]] := @symmetric_orthonormal_eigenbasis R X P hP
  (hom_as_linear G) hG n (@coordinate_basis R n) (@coordinate_basisP R n).
have [i _ hi] := @arg_minP _ _ [the finType of 'I_n] ord0 predT l isT.
have hU : N (e i) = 1.
  have h := hOrth i i.
  apply/eqP; rewrite -(@eqrXn2 _ 2) ?nnegrE ?inner_norm_nonnegative ?ler01 //.
  by rewrite inner_norm_sqr h eqxx /= expr1n.
have hSq u : N (F u)^+2 = P (G u) u.
  rewrite inner_norm_sqr /G hom_compE (inner_symmetric hP (adj F (F u)) u).
  by rewrite euclidean_adjoint_pairing.
have hPP : P (e i) (e i) = 1 by rewrite hOrth eqxx.
exists (e i),(l i); split=> //; split; first exact (hEig i).
split.
- have hGe : G (e i) = l i *: e i := hEig i.
  rewrite (hSq (e i)) hGe (bilZl (inner_bilinear hP)) hPP.
  change ((l i)*1 = l i); exact: mulr1.
- move=> u.
  rewrite hSq (inner_norm_sqr hP) (orthonormal_parseval hP hOrth he).
  rewrite (orthonormal_basis_bilinear_coordinates (inner_bilinear hP) hOrth he) big_distrr.
  apply: ler_sum=> j _.
  have hGe : G (e j) = l j *: e j := hEig j.
  rewrite !(orthonormal_basis_inner_coordinate hP hOrth) (hG u) hGe (bilZr (inner_bilinear hP)).
  change (is_true (l i*(P u (e j))^+2 <= (l j*P u (e j))*P u (e j))).
  have h := ler_wpM2r (sqr_ge0 (P u (e j))) (hi j erefl).
  by rewrite -(mulrA (l j)) -expr2; exact: h.
Qed.

Lemma allard_adjoint_least_unit_comparison (F : H) :
  exists w : X, N w = 1 /\ forall u, N (adj F w)^+2*N u^+2<=N (F u)^+2.
Proof.
have [v [c [hv [hEig [hVal hMin]]]]] := allard_gram_least_eigenvector F.
have hc : 0<=c by rewrite -hVal sqr_ge0.
case: (eqVneq c 0)=> [h0|h0].
- have hv0 : v != 0 by apply/eqP=> hv0; rewrite hv0 inner_norm0 in hv; move/eqP: (esym hv); rewrite (negbTE (oner_neq0 R)).
  have hF0 : F v = 0.
    have h := hVal; rewrite h0 inner_norm_sqr in h.
    by apply/eqP; rewrite -(inner_self_eq0 hP) h.
  have hf : ~ injective (hom_as_linear F).
    move=> hi.
    have he : hom_as_linear F v = hom_as_linear F 0.
      by rewrite !hom_as_linearE hF0 (lin0 (hom_linear F)).
    by move/eqP: (@hi v 0 he); rewrite (negbTE hv0).
  have hAdj : is_adjoint P P (hom_as_linear F) (hom_as_linear (adj F)).
    move=> u z; exact: (euclidean_adjoint_pairing F u z).
  have hRev := adjoint_reverse hP hP hAdj.
  have hS : ~ injective (hom_as_linear (adj F)).
    move=> hi; apply: hf.
    apply: (@adjoint_injective_iff_surjective R X X P P hP hP n (@coordinate_basis R n)
      (@coordinate_basisP R n) (hom_as_linear (adj F)) (hom_as_linear F) hRev).2.
    exact: euclidean_injective_surjective hi.
  have [w0 [z0 [hE hn]]] : exists w0 z0 : X, adj F w0 = adj F z0 /\ w0 != z0.
    apply: contrapT=> hNo; apply: hS=> w z.
    rewrite !hom_as_linearE=> he; case: (eqVneq w z)=> // hne.
    exfalso; apply: hNo; by exists w,z.
  pose d := w0-z0.
  have hd : d != 0 by rewrite /d subr_eq0.
  have hd0 : adj F d = 0 by rewrite /d (linB (hom_linear (adj F))) hE subrr.
  pose w := inner_normalize hP d.
  have hW : N w = 1 := inner_normalize_norm hP hd.
  have hW0 : adj F w = 0.
    by rewrite /w /inner_normalize (linZ (hom_linear (adj F))) hd0 scaler0.
  exists w; split=> // u.
  by rewrite hW0 inner_norm0 expr0n // mul0r sqr_ge0.
- have hv' : F v != 0.
    apply/eqP=> h; rewrite h inner_norm0 expr0n // in hVal.
    by move/eqP: (esym hVal); rewrite (negbTE h0).
  pose w := inner_normalize hP (F v).
  have hw : N w = 1 := inner_normalize_norm hP hv'.
  have hSave : N (adj F w)^+2 = c.
    have hN0 : 0<=(N (F v))^-1 by rewrite invr_ge0 inner_norm_nonnegative.
    rewrite /w /inner_normalize (linZ (hom_linear (adj F))) hEig
      scalerA inner_normZ hv mulr1 (ger0_norm (mulr_ge0 hN0 hc)).
    rewrite exprMn exprVn hVal.
    have hcne : c != 0 := h0.
    by rewrite expr2 mulrA mulVf // mul1r.
  exists w; split=> // u.
  by rewrite hSave; exact: hMin.
Qed.
End AllardLeastSingularValue.
