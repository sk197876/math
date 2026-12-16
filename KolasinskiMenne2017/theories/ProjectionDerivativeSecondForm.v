(** Kolasiński and Menne (2017), Lemma 3.1(1). The
    derivative of the projector on tangent vectors is
    the second fundamental form. Differentiate the pairing
    of the projected constant vector with a local normal field. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals topology.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP NormMetric
  EuclideanHomOperator FiniteCoordinates HomSpaceTopology NormDifferentialUP NormLinearDomainLaws
  ProductInnerDifferential NormDifferentialBilinearProduct NormBilinearDifferentialAlgebra NormDifferentialLocal
  NormVanishingTangent TangentConeUP NormalConeUP EuclideanSubmanifoldUP.
From Allard Require Import AllardFiniteSecondFundamentalForm AllardFiniteSecondFundamentalFormUnique.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ProjectionDerivativeSecondForm.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation GN := (inner_norm_real_norm hP).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation GO := (@euclidean_operator_norm_is_norm R n n).
Local Notation NS := (fun z : R^o=>`|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation XM := (real_norm_metric_space GN).
Local Notation Tan M z := (norm_tangent_cone N M z).
Local Notation Nor M z := (inner_normal_cone N P M z).

Lemma km_3_1_second_form_projector_derivative (M U : set X) (F : X->H)
    (x : X) (D : Hom X H) (B : X->X->X) (u v : X) :
  @is_euclidean_submanifold R n m 2 M -> M x ->
  has_norm_differential N ON U F x D ->
  (forall y, M y -> U y -> forall w, Tan M y (F y w)) ->
  (forall w, Tan M x w -> F x w=w) ->
  @is_local_second_fundamental_form R n M x B -> Tan M x u -> Tan M x v ->
  (forall w, Tan M x w -> P (D v u) w=0) -> B u v=D v u.
Proof.
move=> hM hx hD hProj hFix hB hu hv hDtan.
have [hSym hLin hBtan hTest] := hB.
pose c := B u v-D v u.
have hc : Nor M x c.
  move=> w hw; rewrite /c (bilBl (inner_bilinear hP)) (inner_symmetric hP (B u v) w).
  by rewrite (hBtan _ _ _ hu hv hw) (hDtan _ hw) subrr.
have [V [G [L [hGx [hG hNormal]]]]] :=
  @allard_2_5_1_finite_normal_field_value R n m M x c hM hx hc.
pose W := U `&` V.
have hW := norm_domain_intersection_interior (norm_differential_interior hD) (norm_differential_interior hG).
pose ev := @HomMap R H X (fun A=>A u) (introT (asboolP _) (hom_eval_linear u)).
have hEv : norm_bounded_linear ON N ev.
  exists (N u); split; first exact: inner_norm_nonnegative.
  move=> A; change (N (A u)<=N u*ON A).
  rewrite mulrC; exact: (@hom_operator_norm_bound R X X P P hP hP n (@coordinate_basis R n)
    (@coordinate_basisP R n) A u).
have hFd := @norm_differential_postcompose_linear R X H X N ON N GN GO GN U F x D ev hEv hD.
have hFw := norm_differential_restrict (fun y (hy:W y)=>hy.1) hW hFd.
have hGw := norm_differential_restrict (fun y (hy:W y)=>hy.2) hW hG.
have hBd z w : `|P z w|<=1*(N z*N w) by rewrite mul1r; exact: inner_cauchy.
have hE := @norm_differential_bilinear_product R X X X R^o N N N NS GN GN GN GS
  P (inner_bilinear hP) 1 W (fun y=>ev (F y)) G x (hom_comp ev D) L ler01 hBd hFw hGw.
have hZero y (hy:M y) (hyW:W y) : P (ev (F y)) (G y)=0.
  exact: hNormal y _ hy hyW.2 (hProj y hy hyW.1 u).
have hCl := @subset_closure XM M x hx.
have hEq := (@norm_differential_vanishing_tangent R X R^o N NS GN GS W M _ x _ hE hCl hZero).2 v hv.
change (P (D v u) (G x)+P (F x u) (L v)=0) in hEq.
have hPair := hTest V G L u v hNormal hG hu hv.
rewrite (hFix u hu) hPair hGx in hEq.
have hEq' : P (D v u) c = P (B u v) c by apply/eqP; rewrite -subr_eq0 hEq.
have hSq : N c ^+2=0 by rewrite inner_norm_sqr /c {1}(bilBl (inner_bilinear hP)) -/c hEq' subrr.
have hc0 : c=0 by apply/eqP; move/eqP: hSq; rewrite expf_eq0 inner_norm_eq0.
by apply/eqP; move/eqP: hc0; rewrite /c subr_eq0.
Qed.
End ProjectionDerivativeSecondForm.
