(** Federer (1969), 4.1.31(2), p. 390:
    once the common multiplicity is
    positive, every point of C lies
    in spt T. A point outside
    the support would give an original
    zero-coefficient local triple and contradict
    the equality of all coefficients. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentCoefficientNorms CurrentSpaces CurrentEvaluation CurrentSupportGeometry
  CurrentSupportAgreement EuclideanSubmanifoldUP SubmanifoldConstancyPatchUP
  SubmanifoldComponentConstancyUP SubmanifoldVanishingCurrentPatch.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ComponentSupport.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n j : nat.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable B : set X.
Hypothesis hBU : B `<=` U.
Hypothesis hB : @is_euclidean_submanifold R n m 1 B.
Variable a : X.
Local Notation C := (@connected_component XT B a).
Local Notation CT := [the topologicalType of set_type (C : set XT)].
Variable T : @current_space R h2 n U hU m.
Local Notation I := (@submanifold_component_patch R h2 n j U hU B C T).
Local Notation coefficient := (@component_patch_coefficient R h2 n j U hU B C T).

(** Source for [submanifold_positive_component_support]:
    all triples have the same positive
    coefficient, so C is contained in
    the original support, 4.1.31(2),
    p. 390. This uses actual
    test annihilation near a point outside
    support, without a representation by integration. *)
Theorem submanifold_positive_component_support (r : R) (hR : 0 < r)
    (hLabels : forall i : I, coefficient i = r) :
  C `<=` @current_support R h2 n U hU m T.
Proof.
move=>x hxC.
case: (pselect (@current_support R h2 n U hU m T x))=>hxSupport;
  first exact hxSupport.
exfalso.
have hxB : B x := @connected_component_sub XT B a x hxC.
have hxU : U x := @hBU x hxB.
have hOutside : ~@current_support R h2 n U hU m (T-0) x.
  by rewrite subr0.
have [V [hV [hxV [hVU hAgreement]]]] :=
  @current_agreement_near_point R h2 n m U hU T 0 x hxU hOutside.
have hVanishing (phi : @current_test_space R h2 n U hU m)
    (hPhi : @current_test_support R h2 n m U hU phi `<=` V) :
    @current_value R h2 n U hU m T phi = 0.
  have h := hAgreement phi hPhi.
  by rewrite linear0 hom_zeroE in h.
have [Q [eta hPatch]] := @submanifold_vanishing_current_patch R h2 n j U hU B
  hBU hB T V hV hVU hVanishing x hxB hxV.
pose c : CT := exist _ x (mem_set hxC).
pose i : I := @Build_submanifold_component_patch R h2 n j U hU B C T
  c Q 0 eta hPatch.
have hZero : (0 : R) = r := hLabels i.
by move: hR; rewrite -hZero ltxx.
Qed.
End ComponentSupport.
