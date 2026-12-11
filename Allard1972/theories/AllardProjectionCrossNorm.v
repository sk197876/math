(** Allard (1972), 8.9(3). The two cross projection norms
    coincide in equal rank. Use the adjoint pair of
    restricted maps between the ranges of the projectors. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerProductUP InnerProductLaws HilbertFormCompactness
  EuclideanHomOperator FiniteCoordinates HomSpaceTopology OrthogonalMaps AdjointUP
  EuclideanAdjoint Adjoint AdjointLaws.
From Allard Require Import AllardOrthogonalProjectors AllardProjectionFormula.
From Allard Require Import AllardProjectionGapDecomposition AllardLeastSingularValue.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section AllardProjectionCrossNorm.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation P d := (@euclidean_inner_product R d).
Local Notation hP d := (@euclidean_inner_productP R d).
Local Notation N d := (inner_norm (hP d)).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation Id := (hom_of_linear (linear_id X)).
Local Notation pf f := (Id-f).
Local Notation proj k := (is_orthogonal_projector (hP n) (@coordinate_basisP R n) k).

Lemma allard_projection_cross_norm_le k (s t : H) :
  proj k s -> proj k t ->
  ON (hom_comp (pf t) s) <= ON (hom_comp (pf s) t).
Proof.
case: k=> [|k] hS hT.
- have hZero f (hf : proj 0 f) : f = 0.
    have [e [_ ->]] := (orthogonal_projector_frame (hP n) (@coordinate_basisP R n) 0 f).1 hf.
    by apply: hom_ext=> x; rewrite frame_projectorE big_ord0 hom_zeroE.
  by rewrite (hZero s hS) (hZero t hT).
pose m := k.+1.
pose Y := R_n R m.
have [es [js [_ _ hjs _ [hSJ hSfix]]]] := @orthogonal_projector_frame_map R n m s hS.
have [et [jt [_ _ hjt _ [hTJ hTfix]]]] := @orthogonal_projector_frame_map R n m t hT.
pose Js := hom_of_linear js.
pose Jt := hom_of_linear jt.
pose Js' := hom_of_linear (inner_adjoint (hP m) (hP n) (@coordinate_basisP R m) js).
pose Jt' := hom_of_linear (inner_adjoint (hP m) (hP n) (@coordinate_basisP R m) jt).
have hSA u z : (P m) u (Js' z) = (P n) (Js u) z :=
  inner_adjointP (hP m) (hP n) (@coordinate_basisP R m) js u z.
have hTA u z : (P m) u (Jt' z) = (P n) (Jt u) z :=
  inner_adjointP (hP m) (hP n) (@coordinate_basisP R m) jt u z.
have hS' x : s x = Js (Js' x) := hSJ x.
have hT' x : t x = Jt (Jt' x) := hTJ x.
have hJs x : N n (Js x) = N m x := orthogonal_map_norm (hP m) (hP n) hjs x.
have hJt x : N n (Jt x) = N m x := orthogonal_map_norm (hP m) (hP n) hjt x.
pose F := hom_comp Jt' Js.
have hAdj u : @euclidean_adjoint R m F u = Js' (Jt u).
  apply: (inner_vectors_ext (hP m))=> w.
  rewrite euclidean_adjoint_pairing /F hom_compE.
  by rewrite (inner_symmetric (hP m) (Jt' (Js w)) u) hTA
    (inner_symmetric (hP n) (Jt u) (Js w)) -hSA.
have [w [hW hComp]] := @allard_adjoint_least_unit_comparison R k F.
pose c := N m (@euclidean_adjoint R m F w)^+2.
pose E := hom_comp (pf s) t.
pose G := hom_comp (pf t) s.
pose y := Jt w.
have hY : N n y = 1 by rewrite /y hJt hW.
have hEY : N n (E y)^+2 = 1-c.
  have h := @allard_projector_pythagoras R n s (orthogonal_projector_idempotent hS)
    (orthogonal_projector_symmetric hS) y.
  rewrite hY expr1n hS' hJs /y -hAdj -/c in h.
  rewrite /E hom_compE (hTfix w).
  have he := congr1 (fun t : R=>t-c) h.
  change (c+N n (pf s (Jt w))^+2-c = 1-c) in he.
  by rewrite (addrC c) addrK in he.
have hE0 := @hom_operator_norm_nonnegative R X X (P n) (P n) (hP n) (hP n)
  n (@coordinate_basis R n) (@coordinate_basisP R n) E.
have hYB := @hom_operator_norm_bound R X X (P n) (P n) (hP n) (hP n)
  n (@coordinate_basis R n) (@coordinate_basisP R n) E y.
rewrite hY mulr1 in hYB.
have hYB2 : 1-c <= (ON E)^+2.
  rewrite -hEY; by rewrite ler_pXn2r ?nnegrE ?inner_norm_nonnegative.
apply: (@hom_operator_norm_least R X X (P n) (P n) (hP n) (hP n)
  n (@coordinate_basis R n) (@coordinate_basisP R n) G (ON E))=> // x.
have hSNorm : N m (Js' x) = N n (s x) by rewrite hS' hJs.
have hTNorm : N n (t (s x)) = N m (F (Js' x)) by rewrite hT' hJt /F hom_compE hS'.
have hPy := @allard_projector_pythagoras R n t (orthogonal_projector_idempotent hT)
  (orthogonal_projector_symmetric hT) (s x).
rewrite hTNorm -hSNorm in hPy.
have hLow := hComp (Js' x).
change (is_true (c*N m (Js' x)^+2 <= N m (F (Js' x))^+2)) in hLow.
have hQuad : N n (G x)^+2 <= (1-c)*N m (Js' x)^+2.
  change (is_true (N n (pf t (s x))^+2 <= (1-c)*N m (Js' x)^+2)).
  rewrite mulrBl mul1r.
  nra.
have hSBound := (@allard_projector_nonexpansion R n s (orthogonal_projector_idempotent hS)
  (orthogonal_projector_symmetric hS) x).1.
have hSBound2 : N m (Js' x)^+2<=N n x^+2.
  rewrite hSNorm (ler_sqr (inner_norm_nonnegative (hP n) (s x))
    (inner_norm_nonnegative (hP n) x)).
  exact: hSBound.
rewrite -(ler_sqr (inner_norm_nonnegative (hP n) (G x))
  (mulr_ge0 hE0 (inner_norm_nonnegative (hP n) x))) exprMn.
apply: le_trans hQuad _.
apply: le_trans (ler_wpM2r (sqr_ge0 (N m (Js' x))) hYB2) _.
have hLast := ler_wpM2l (sqr_ge0 (ON E)) hSBound2.
exact: hLast.
Qed.
End AllardProjectionCrossNorm.
