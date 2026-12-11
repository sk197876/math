(** Federer (1969), 4.3.1, p. 435: the definition of T restricted f^#
    phi agrees with the value of the current f#(T restricted psi) on
    test forms.  "If f is of class infinity and phi in D^n(R^n), then
    [T restricted f^# phi](psi) = (-1)^(n(m-n)) [f#(T restricted
    psi)](phi) whenever psi in D^(m-n)(U)."  This file proves the
    identity between the defining integral and the right side, for
    every locally Lipschitzian f; the identification of the left side
    with the classical contraction of T by the smooth form f^# phi is
    not formalised here. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct AlternatingForms LipschitzUP SmoothTestSpaces
  CurrentDomain CurrentSpaces CurrentCoefficientNorms FlatCurrentsUP
  MapSliceTopAction MapSliceImage.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section MapSliceSmoothAgreement.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full:=(fun _:Y=>True).
Local Notation hFull:=(fun (y:Y) (_:True)=>norm_full_domain_interior NY y).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU : clear implicits.
Variable f:X->Y.
Hypothesis hLocal:@is_locally_metric_lipschitz R
  (real_norm_metric_space hNX) (real_norm_metric_space hNY) U f.

(** Source for [federer_4_3_1_test_agreement]: "[T restricted f^#
    phi](psi) = (-1)^(n(m-n)) [f#(T restricted psi)](phi)" for phi in
    D^n(R^n) and psi in D^(m-n)(U), Federer 4.3.1, p. 435.  Partial
    formalisation: the defining integral (-1)^(n(m-n)) integral
    <xi_psi, phi> dL^n equals the right side for every locally
    Lipschitzian f; the left side is the functional of
    [map_slice_functional], not the classical contraction by f^# phi. *)
Theorem federer_4_3_1_test_agreement (T:@current_space R h2 N U hU (k+n))
    (hT:@is_flat_current R h2 N (k+n) U hU T)
    (phi:@current_test_space R h2 n Full hFull n)
    (psi:@current_test_space R h2 N U hU k):
  @map_slice_functional R h2 N n k U hU f hLocal T hT
    (@current_test_value R h2 n Full hFull n phi) psi=
  (-1)^+(n*k)*@current_value R h2 n Full hFull n
    (@map_slice_image R h2 N n k U hU f hLocal T hT psi) phi.
Proof.
rewrite /map_slice_functional map_slice_top_action_test//.
exact:map_slice_image_flat.
Qed.
End MapSliceSmoothAgreement.
