(** MK2, Lemmas 6.21(b) and 6.27(g), pp. 22 and 27.
    The differentiated coefficient in the two fixed slots is
    an actual symmetric two-form. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts ScalarInnerProduct InnerNorm HilbertFormCompactness
  RealNormUP NormDifferentialUP NormRegularity SymmetricForms EllipticSystemForms
  Bilinear EllipticTwoForm RegularityStatement RegularityJetPartials.
From MK2 Require Import CoordinateLeibniz.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CoefficientPartials.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation H := (Hom X (R_n R k)).
Local Notation C := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hS := (@scalar_inner_productP R).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (inner_norm_real_norm hS).
Variables (U : set X) (A : X -> C).
Hypothesis hU : forall x, U x -> norm_domain_interior (inner_norm hX) U x.
Local Notation P := (regularity_partial hS U).
Local Notation ev u v := (fun z => (A z [tuple u; v] : R^o)).

(** The two derivatives of the coefficient's slot evaluations agree
    with evaluation of one symmetric form. *)
Lemma mk2_6_21_partial_coefficient_exists (s : seq 'I_m) x :
  (forall u v : H, norm_class GX GS U (ev u v) (size s)) -> U x ->
  exists D : C, forall u v : H, elliptic_form_value D u v = P (ev u v) s x.
Proof.
move=> hA hx.
pose F (u v : H) : R := P (ev u v) s x.
have hSym u v : F u v = F v u.
  rewrite /F; congr (P _ _ _); apply: funext=> z.
  exact: (elliptic_form_symmetric_bilinear (A z)).2.
have hLeft v : linear (fun u => (F u v : R^o)).
  move=> a u w.
  pose c (b : bool) := if b then a else 1.
  pose f b := if b then ev u v else ev w v.
  have he : ev (a*:u+w) v = (fun z => \sum_b c b *: f b z).
    apply: funext=> z; rewrite big_bool /c /f /= scale1r.
    exact: (elliptic_form_symmetric_bilinear (A z)).1.1 v a u w.
  have hClass b : norm_class GX GS U (f b) (size s) by case: b; [exact: hA u v | exact: hA w v].
  rewrite /F he (@mk2_coordinate_partial_linear_sum R m U hU _ c f s x hClass hx).
  by rewrite big_bool /c /f /= scale1r.
have hRight u : linear (fun v => (F u v : R^o)).
  move=> a v w; rewrite (hSym u (a*:v+w)) (hSym u v) (hSym u w).
  exact: hLeft.
exact: (elliptic_two_form_exists (conj (conj hLeft hRight) hSym)).
Qed.

Theorem mk2_6_27_coefficient_partials q :
  (forall u v : H, norm_class GX GS U (ev u v) q) ->
  exists D : seq 'I_m -> X -> C,
    forall s x (u v : H), (size s <= q)%N -> U x ->
    elliptic_form_value (D s x) u v = P (ev u v) s x.
Proof.
move=> hA.
pose spec s x (a : C) := forall u v : H, elliptic_form_value a u v = P (ev u v) s x.
have hExists s x : (size s <= q)%N -> U x -> exists a, spec s x a.
  move=> hs hx.
  exact: (mk2_6_21_partial_coefficient_exists (fun u v => norm_class_lower hs (hA u v)) hx).
pose D s x :=
  match pselect (exists a, spec s x a) with
  | left h => sval (constructive_indefinite_description h)
  | right _ => 0
  end.
exists D=> s x u v hs hx.
rewrite /D; case: pselect=> h.
  exact: (svalP (constructive_indefinite_description h) u v).
by case: (h (hExists s x hs hx)).
Qed.
End CoefficientPartials.
