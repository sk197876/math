(** Giusti (2003), Proposition 10.1, pp. 350–351. The square
    of the unit cutoff has differential twice the cutoff
    times its differential, with the corresponding bound. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm HilbertFormCompactness
  RealNormUP NormDifferentialUP NormDifferentialDirectional NormClassOneUP
  NormDifferentialScalarProduct NormRegularity NormRegularityBilinear
  NormHigherCurveDerivativeUP Hom.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundarySquaredCutoff.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Variables (eta : X -> R^o) (J : X -> Hom X R^o).
Hypothesis hEta : is_norm_class_one_field NX NS setT eta J.
Local Notation eta2 := (fun x => (eta x)^+2 : R^o).
Local Notation J2 := (fun x => (2*eta x)*:J x).

Lemma giusti_10_1_cutoff_square_class_one : is_norm_class_one_field NX NS setT eta2 J2.
Proof.
have hClass := (@norm_class_firstP R X R^o NX NS GX GS setT eta).2 (ex_intro _ _ hEta).
have hSq := @norm_class_scalar_product R X R^o NX NS GX GS setT eta eta 1%N hClass hClass.
have eSq : (fun x => eta x*:eta x) = eta2 by apply: funext=> x; rewrite expr2.
rewrite eSq in hSq.
have [P hP] := (@norm_class_firstP R X R^o NX NS GX GS setT eta2).1 hSq.
have eP : P = J2.
  apply: funext=> x.
  have hE := @norm_class_one_differential R X R^o NX NS setT eta J hEta x Logic.I.
  have hD := @norm_differential_scalar_product R X R^o NX NS GX GS setT eta eta x (J x) (J x) hE hE.
  rewrite eSq in hD.
  have eL : scalar_vector_product_linear_term (eta x) (eta x) (J x) (J x) = J2 x.
    apply: hom_ext=> y.
    rewrite /scalar_vector_product_linear_term hom_addE hom_compE !hom_scaleE.
    change (J x y * eta x+eta x * J x y = (2*eta x)*J x y).
    ring.
  rewrite eL in hD.
  exact: (@norm_differential_unique R X R^o NX NS GX GS setT eta2 x (P x) (J2 x)
    (@norm_class_one_differential R X R^o NX NS setT eta2 P hP x Logic.I) hD).
by rewrite -eP.
Qed.

Lemma giusti_10_1_cutoff_square_bounds L :
  0 <= L -> (forall x, `|eta x| <= 1) -> (forall x y, `|J x y| <= L*NX y) ->
  (forall x, `|eta2 x| <= 1) /\ forall x y, `|J2 x y| <= (2*L)*NX y.
Proof.
move=> hL hEtaB hJ; split.
- move=> x; rewrite normrX.
  by move: (hEtaB x); rewrite -(ler_sqr (normr_ge0 _) (@ler01 R)) expr1n.
move=> x y; rewrite hom_scaleE.
change (`|(2*eta x)*J x y| <= (2*L)*NX y).
rewrite !normrM (ger0_norm (ler0n R 2)).
have hXY := @ler_pM R _ _ _ _ (normr_ge0 (eta x)) (normr_ge0 (J x y)) (hEtaB x) (hJ x y).
rewrite mul1r in hXY.
by rewrite -!mulrA; exact: (@ler_wpM2l R 2 (ler0n R 2) _ _ hXY).
Qed.
End BoundarySquaredCutoff.
