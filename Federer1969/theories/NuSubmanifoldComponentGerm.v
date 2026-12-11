(** Federer (1969), 4.1.31(2), pp. 389–390, and 4.2.26, p. 432.
    The glued orienting field gives the actual oriented Hausdorff
    current germ in the original open domain, modulo nu. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  NormBoundedLinearTopology HilbertFormCompactness CurrentSpaces
  CurrentSupportGeometry CurrentCoefficientNorms CurrentEvaluation
  CurrentSupportAgreement CurrentOpenRestriction
  CurrentOpenRestrictionLocality CurrentOpenRestrictionTransitive
  IntegralCurrentClassesUP IntegralCurrentInclusions
  IntegralCurrentUnionInclusions
  FlatChainLocalisationTransfer FlatChainsModNuCongruence FlatChainsModNuSplit
  CurrentFlatLipschitzPushforwardSealed NuDeformationApproximationSupportTube
  EuclideanSubmanifoldUP SubmanifoldOpenRestriction SubmanifoldOrientationUP
  SubmanifoldOrientationCurrentUP SubmanifoldOrientationOpenRestriction
  SubmanifoldOrientationCurrentOpenRestriction
  SubmanifoldOrientationSetTransport
  SubmanifoldConstancyPatchUP SubmanifoldComponentConstancyUP
  SubmanifoldComponentPatchTopology SubmanifoldComponentPatchField
  NuRepresentativeDefinition NuSubmanifoldLocalSupport NuSubmanifoldLocalLift
  NuSubmanifoldOpenPush NuSubmanifoldLiftRestriction
  NuSubmanifoldComponentPatches.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuSubmanifoldComponentGerm.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j nu : nat.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation F := (@setT X).
Local Notation hF := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C V hV := (@current_space R h2 n V hV m).
Local Notation VT :=
  (real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)).
Variable U : set XT.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable T : C U hU.
Variable B : set XT.
Variable b : X.
Local Notation D := (@connected_component XT B b).
Local Notation DT := [the topologicalType of set_type (D : set XT)].
Local Notation Support := (@nu_local_integral_flat_support R h2 n nu U hU m).
Local Notation LiftAgrees := (@nu_submanifold_local_lift R h2 n nu m U hU T).
Local Notation I := (@nu_submanifold_component_patch R h2 n j nu U hU T B b).
Local Notation Lift := (@nu_component_patch_lift R h2 n j nu U hU T B b).
Local Notation triple := (@nu_component_patch_triple R h2 n j nu U hU T B b).
Local Notation Q i := (@component_patch_carrier R h2 n j F hF B D
  (Lift i) (triple i)).
Local Notation coeff i := (@component_patch_coefficient R h2 n j F hF
  B D (Lift i) (triple i)).
Local Notation eta i := (@component_patch_field R h2 n j F hF B D
  (Lift i) (triple i)).
Local Notation laws i := (@component_patch_laws R h2 n j F hF B D
  (Lift i) (triple i)).
Local Notation P i := (@component_patch_on_component R h2 n j F hF B b
  (Lift i) (triple i)).
Local Notation theta i := (@component_patch_relative_field R h2 n j
  F hF B b (Lift i) (triple i)).
Local Notation lift i := (@component_patch_relative_lift R h2 n j
  F hF B b (Lift i) (triple i)).
Local Notation Id := (fun (x : X) => x).
Local Notation hId := (fun (x : X) (_ : U x) => (Logic.I : True)).
Local Notation lId := (@flat_chain_localisation_identity_lipschitz R n U hU).
Local Notation Inc := (@CurrentFlatLipschitzPushforward.value R h2 n n m
  U F hU hF Id hId lId).
Local Notation Restrict := (@current_open_restriction R h2 n m U F hU hF hId).

(** Source for [is_nu_submanifold_oriented_current_germ]:
    The original 4.1.31(2) germ comparison on a neighbourhood
    of every component point. Here the local representatives
    and the modular support of their difference are intrinsic to U. *)
Definition is_nu_submanifold_oriented_current_germ
    (zeta : DT -> VT) (r : R) : Prop :=
  forall c : DT, exists O : set XT,
    exists hO : forall x, O x -> norm_domain_interior NX O x,
    exists hOU : O `<=` U,
      open O /\ O (set_val c) /\ exists (A : C U hU) (P0 : C O hO),
        @is_rectifiable_current R h2 n U hU m A /\
        (forall x, O x -> ~ Support (T - A) x) /\
        @is_submanifold_orientation_current R h2 n m O hO (D `&` O)
          (@submanifold_orientation_restriction R h2 n m D O zeta) P0 /\
        @current_open_restriction R h2 n m O U hO hU hOU A = r *: P0.

(** Source for [nu_submanifold_local_lift_neighbourhood]:
    The point comparison from p. 425 persists on an open
    neighbourhood of the point, using ordinary germ agreement and
    compact modular support of the witness difference. *)
Local Lemma nu_submanifold_local_lift_neighbourhood (S : C F hF) (x : X) :
  @is_integral_flat_current R h2 n F hF m S -> LiftAgrees S x ->
  exists V : set XT, open V /\ V x /\ V `<=` U /\
    forall y, V y -> LiftAgrees S y.
Proof.
move=> hSI [hx [A [hAI [hNA hMA]]]].
have [W [hW [hWX [hWU hAgree]]]] :=
  @current_agreement_near_point R h2 n m U hU T A x hx hNA.
have hNear := @current_support_difference_agreement R h2 n m U hU T A
  W hW hAgree.
pose hAF := integral_flat_current_is_flat hAI.
have hInc := @nu_submanifold_open_push_integral_flat R h2 n n
  U F hU hF Id hId lId m A hAF hAI.
pose K := @nu_support R h2 n F hF nu m (Inc A hAF - S).
have hk := @nu_deformation_support_compact R h2 n F hF nu m
  (Inc A hAF - S) (nu_gif_sub hInc hSI).
have hK : closed (K : set XT) := compact_closed (@metric_hausdorff R XT) hk.
exists (W `&` ~` K); split; first exact: openI hW (closed_openC hK).
split; first by split.
split; first by move=> y hy; exact: hWU y hy.1.
move=> y [hyW hyK]; split; first exact: hWU y hyW.
exists A, hAI; split; last exact hyK.
by move=> hAt; exact ((hNear y hAt).2 hyW).
Qed.

(** Source for [nu_submanifold_component_patches_give_germ]:
    The original local patch action with the glued field becomes
    the actual smaller-domain oriented current germ, as on p. 390. *)
Theorem nu_submanifold_component_patches_give_germ
    (hB : @is_euclidean_submanifold R n m 1%N B)
    (hCover : forall c : DT, exists i : I, P i c)
    (r : R) (zeta : DT -> VT) (hLabels : forall i : I, coeff i = r)
    (hFields : forall (i : I) (c : set_type (P i)),
      zeta (set_val c) = theta i c) :
  is_nu_submanifold_oriented_current_germ zeta r.
Proof.
move=> c; have [i hc] := hCover c.
have hSR := (nu_component_patch_balanced i).1.
have hSU := @nu_component_patch_inside R h2 n j nu U hU T B b i.
have hAt := @nu_component_patch_agreement R h2 n j nu U hU T B b
  i (set_val c) hc.
have [V [hV [hVX [hVU hVAgree]]]] :=
  nu_submanifold_local_lift_neighbourhood
    (rectifiable_current_is_integral_flat hSR) hAt.
have [W [hW [hWX [hWF [eQ [S [hS hTest]]]]]]] :=
  submanifold_constancy_patch_test_germ (laws i).
have hcW : W (set_val c).
  have h : (B `&` W) (set_val c) by rewrite eQ.
  exact h.2.
pose O : set XT := (W : set XT) `&` V.
have hOpen : open O := @openI XT W V hW hV.
have hOc : O (set_val c) by split.
have hOU : O `<=` U by move=> x hx; exact: hVU x hx.2.
have hOW : O `<=` W by move=> x hx; exact hx.1.
pose hO x (hx : O x) := (@norm_domain_interior_neighbourhood R X NX hNX O x).2
  (open_nbhs_nbhs (conj hOpen hx)).
pose hOF : O `<=` F := subsetT _.
pose res := @current_open_restriction R h2 n m O F hO hF hOF.
have hQ : @is_euclidean_submanifold R n m 1%N (Q i).
  have h := @euclidean_submanifold_open_restriction R n m 1 B W hB hW.
  by rewrite eQ in h.
have hRestricted := @submanifold_orientation_current_open_restriction R h2 n m
  F O hF hO hOF (Q i) (eta i) hQ
  (submanifold_constancy_patch_orientation (laws i)) S hS.
have hCarrier : Q i `&` O = D `&` O.
  apply/seteqP; split.
  - move=> x [hxQ hxO]; split; last exact hxO.
    exact: (@submanifold_component_patch_inside R h2 n j F hF B b
      (Lift i) (triple i) x hxQ).
  move=> x [hxD hxO]; split; last exact hxO.
  rewrite -eQ; split; last exact: hOW x hxO.
  exact: (@connected_component_sub XT B b x hxD).
pose localField := @submanifold_orientation_restriction R h2 n m
  (Q i) O (eta i).
pose globalField := @submanifold_orientation_restriction R h2 n m D O zeta.
have hValues (q : set_type ((Q i `&` O) : set XT))
    (d : set_type ((D `&` O) : set XT)) :
    set_val q = set_val d -> localField q = globalField d.
  move=> hSame.
  pose d0 := @submanifold_orientation_patch_inclusion R n D O d.
  have hdQ : Q i (set_val d0).
    change (Q i (set_val d)); rewrite -hSame; exact (set_valP q).1.
  pose z : set_type (P i) := exist _ d0 (mem_set hdQ).
  pose q0 := @submanifold_orientation_patch_inclusion R n (Q i) O q.
  have hLift : lift i z = q0 by apply: val_inj; exact: esym hSame.
  have hGlobal := @hFields i z.
  change (zeta d0 = eta i (lift i z)) in hGlobal.
  rewrite hLift in hGlobal.
  exact: esym hGlobal.
have hAction := @submanifold_orientation_current_set_transport R h2 n m O hO
  (Q i `&` O) (D `&` O) localField globalField (res S)
  hCarrier hValues hRestricted.
have hEqual : res (Lift i) = r *: res S.
  apply: (@current_values_extensional R h2 n m O hO)=> phi.
  pose extension := @current_open_test_extension R h2 n m O F hO hF hOF.
  have hSupp : @current_test_support R h2 n m F hF (extension phi) `<=` O.
    rewrite (@CurrentOpenRestrictionLocality.current_open_test_extension_support
      R h2 n m O F hO hF hOF phi).
    by move=> x hx; exact hx.1.
  rewrite linearZ hom_scaleE !current_open_restriction_evaluation.
  by rewrite (hTest (extension phi) (subset_trans hSupp hOW)) (hLabels i).
exists O, hO, hOU; split; first exact hOpen.
split; first exact hOc.
exists (Restrict (Lift i)), (res S).
split; first exact: nu_submanifold_restrict_rectifiable_lift hSR hSU.
split.
- move=> x hx.
  exact: (@nu_submanifold_local_lift_restrict R h2 n nu m U hU T (Lift i) x
    hSR hSU (hVAgree x hx.2)).
split; first exact hAction.
rewrite (@current_open_restriction_transitive R h2 n m O U F hO hU hF
  hOU hId hOF (Lift i)).
exact hEqual.
Qed.
End NuSubmanifoldComponentGerm.
