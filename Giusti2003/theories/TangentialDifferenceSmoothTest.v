(** Giusti (2003), section 8.4, p. 274, and Theorem 10.3, p. 352.
    Tangential differences and multiplication by the squared cut-off
    preserve smooth compact tests on the upper half-space. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  FiniteCoordinates EuclideanAdditiveGroup Hom TensorUP HilbertFormCompactness RealNormUP
  ScalarNormalizationRegularity NormDifferentialUP NormOpenDomainLaws NormRegularity
  NormRegularityOperations NormRegularityBilinear DifferenceQuotientBasics
  EllipticSystemForms EllipticTestExtension.
From Giusti2003 Require Import TangentialDifferenceTest.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TangentialSmoothTest.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation hNX := (inner_norm_real_norm hX).
Local Notation hNY := (inner_norm_real_norm hY).
Local Notation hNS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation E := (inner_metric_space hX).
Local Notation hd := (@coordinate_head R n).
Local Notation U := [set x : E | 0 < hd x].
Variable e : X.
Hypothesis hE : hd e = 0.

Lemma giusti_8_4_tangential_smooth_difference (u : X -> Y) (t : R) :
  is_elliptic_system_test U u -> is_elliptic_system_test U (difference_quotient_dir u e t).
Proof.
move=> hU.
have [hOrd [K [hK [hKU hOff]]]] := hU.
have hFull := (@elliptic_test_whole_extension R n.+1 k U u hU).1.
split.
- move=> j.
  have hAll x (_ : setT x) : norm_domain_interior NX setT x := @norm_full_domain_interior R X NX x.
  have hIn x (hx : U x) : norm_domain_interior NX U x.
    exact ((@norm_class_continuous R X Y NX NY hNX hNY U u 0%N (hOrd 0%N)) x hx).1.
  pose J : Hom X X := hom_of_linear (linear_id X).
  have hJ : norm_bounded_linear NX NX J.
    exists 1; split; first exact: ler01.
    by move=> x; rewrite /J hom_of_linearE mul1r.
  have hJC := @norm_class_linear R X X NX NX hNX hNX setT J j hAll hJ.
  have hC := @norm_class_constant R X X NX NX hNX hNX setT (t*:e) j hAll.
  have hShift := @norm_class_add R X X NX NX hNX hNX setT J (fun _ => t*:e) j hJC hC.
  have hComp := @norm_class_composition R X X Y NX NX NY hNX hNX hNY
    setT setT (fun y => J y+t*:e) u j hShift (hFull j).
  have hShiftU := @norm_class_open_restriction R X Y NX NY hNX hNY
    (fun x => setT x /\ setT (J x+t*:e)) U (fun x => u (J x+t*:e)) j
    (fun _ _ => conj Logic.I Logic.I) hIn hComp.
  have hQ := @norm_class_subtract R X Y NX NY hNX hNY U _ u j hShiftU (hOrd j).
  exact: (@norm_class_scale R X Y NX NY hNX hNY U _ t^-1 j hQ).
pose Kt := (@euclidean_translation R n.+1 (- (t*:e))) @` K.
exists (K `|` Kt); split.
- apply: compactU; first exact hK.
  exact: (continuous_compact (continuous_subspaceT (@euclidean_translation_continuous R n.+1 (- (t*:e)))) hK).
split.
- move=> x [hx|[y hy <-]]; first exact: hKU.
  change (0 < hd ((- (t*:e))+y)).
  by rewrite addrC -scaleNr (@giusti_8_4_tangential_translate R n e hE y (-t)); exact: hKU.
move=> x hx.
have hxK : ~ K x by move=> h; exact: hx (or_introl h).
have hxT : ~ K (x+t*:e).
  move=> hy; apply: hx; right.
  exists (x+t*:e)=> //.
  by rewrite /euclidean_translation addrC addrK.
by rewrite /difference_quotient_dir (hOff x hxK) (hOff _ hxT) subrr scaler0.
Qed.

Lemma giusti_10_3_tangential_smooth_cutoff (u : X -> Y) (zeta : X -> R^o) (t : R) :
  is_elliptic_system_test U u -> norm_class_all_orders hNX hNS U zeta ->
  is_elliptic_system_test U (fun x => zeta x*:difference_quotient_dir u e t x).
Proof.
move=> hu hz.
have [hD [K [hK [hKU hOff]]]] := @giusti_8_4_tangential_smooth_difference u t hu.
split.
- move=> j; exact: (@norm_class_scalar_product R X Y NX NY hNX hNY U _ _ j (hz j) (hD j)).
exists K; split=> //; split=> //.
by move=> x hx; rewrite hOff // scaler0.
Qed.

Theorem giusti_10_3_tangential_smooth_test (u : X -> Y) (zeta : X -> R^o) (t : R) :
  is_elliptic_system_test U u -> norm_class_all_orders hNX hNS U zeta ->
  is_elliptic_system_test U (giusti_10_3_tangential_test e zeta u t).
Proof.
move=> hu hz.
rewrite /giusti_10_3_tangential_test.
apply: giusti_8_4_tangential_smooth_difference.
apply: giusti_10_3_tangential_smooth_cutoff hu _=> j.
have eSq : (fun x => (zeta x)^+2 : R^o) = fun x => zeta x*:zeta x.
  by apply: funext=> x; rewrite expr2.
rewrite eSq.
exact: (@norm_class_scalar_product R X R^o NX NS hNX hNS U zeta zeta j (hz j) (hz j)).
Qed.
End TangentialSmoothTest.
