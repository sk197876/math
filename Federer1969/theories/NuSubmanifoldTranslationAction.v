(** Federer (1969), 4.1.7, p. 359, and 4.2.26, p. 432.
    Test action of a supported change of coordinates that
    is a translation on all relevant preimages. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom TensorUP GrassmannAbbreviations
  EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  NormBoundedLinearTopology
  HilbertFormCompactness NormDifferentialLocalAgreement NormRegularity
  AlternatingForms AlternatingDual AlternatingPairing ExteriorMapScaling
  CurrentSpaces FlatCurrentsUP LipschitzUP
  CurrentSupportGeometry CurrentTestSupportValueZero CurrentProperSupport
  CurrentFlatLipschitzPushforwardSealed CurrentFlatSmoothPushforward
  CurrentPushforwardSealed CurrentTranslations CurrentMapDifferential
  EuclideanAdditiveGroup SmoothFormPullbackUP SmoothFormPullbackSealed
  SmoothFunctionSpaceUP SmoothTestSpaces.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuSubmanifoldTranslationAction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation DT := (@current_test_space R h2 n Full hFull m).
Local Notation E := (@current_smooth_space R h2 n Full hFull m).
Local Notation ev := (@current_smooth_value R h2 n Full hFull m).
Local Notation hE := (@current_smooth_space_laws R h2 n Full hFull m).
Local Notation tv := (@current_test_value R h2 n Full hFull m).
Local Notation cv := (@current_value R h2 n Full hFull m).
Local Notation tspt := (@current_test_support R h2 n m Full hFull).
Variable f : X -> X.
Hypothesis hf : @is_locally_metric_lipschitz R XT XT Full f.
Hypothesis hSmooth : norm_class_all_orders hNX hNX Full f.
Local Notation img := (fun (x : X) (_ : True) => (Logic.I : Full (f x))).
Local Notation Push := (@CurrentFlatLipschitzPushforward.value R h2 n n m
  Full Full hFull hFull f img hf).
Local Notation pull := (@SmoothFormPullback.operator R h2 n n m
  Full Full hFull hFull f img hSmooth).
Local Notation hPull := (@SmoothFormPullback.laws R h2 n n m
  Full Full hFull hFull f img hSmooth).
Local Notation tau v := (@euclidean_translation R n v).
Local Notation Trans v := (@current_translation_test R h2 n m v).
Local Notation Id := (hom_of_linear (@linear_id R X)).

(** Source for [nu_submanifold_local_translation_action]: the
    exact pullback action of Federer 4.1.7, p. 359, on the
    plateau used in the constancy argument on p. 432. *)
Lemma nu_submanifold_local_translation_action (T : C) (psi : DT) (v : X)
    (W A : set XT) (hTF : @is_flat_current R h2 n m Full hFull T)
    (hProper : @is_current_proper_on_support R h2 n n m
      Full hFull Full T f img) :
  open W -> (forall x, W x -> f x = tau v x) -> tspt psi `<=` A ->
  (forall x, A (f x) -> W x) -> (forall x, A (tau v x) -> W x) ->
  cv (Push T hTF) psi = cv T (Trans v psi).
Proof.
move=> hW hNear hPsi hFPre hTPre.
rewrite (@current_flat_lipschitz_pushforward_smooth R h2 n n m
  Full Full hFull hFull f img hf T hTF hSmooth hProper).
apply: (@CurrentPushforward.laws R h2 n n m Full Full hFull hFull
  T f img hSmooth hProper psi (Trans v psi)).
exists Full; split; first exact: openT.
split; first exact: subsetT _.
split; first exact: subsetT _.
move=> x _; rewrite current_translation_test_values.
pose omega := smooth_test_inclusion hE psi.
case: (pselect (W x)) => hx.
- have [r [hr hBall]] := (norm_domain_interior_neighbourhood hNX W x).2
    (hW x hx).
  have hFD : has_norm_differential NX NX Full f x Id.
    apply: (@norm_differential_local_agreement R X X NX NX hNX Full Full
      (tau v) f x Id r hr _ _ (@current_translation_differential R n v x)).
    + by move=> y _; split.
    + move=> y hy _; symmetry; exact: hNear _ (hBall y hy).
  have eF := @smooth_form_pullback_values R n n m Full Full E E ev ev
    f pull hPull omega x Id Logic.I hFD.
  rewrite eF (hNear x hx).
  apply: pairing_ext => z.
  rewrite A_m_dual_pairing.
  have eId := @exterior_power_map_ext R X X (hom_as_linear Id)
    (@linear_id R X) (fun y => erefl y) m z.
  by rewrite eId exterior_power_map_identity.
- have hZero y : ~ A y -> tv psi y = 0 :=
    @current_test_value_outside_support_bound R h2 n m Full hFull psi A hPsi y.
  rewrite (hZero (tau v x) (fun hy => hx (hTPre x hy))).
  pose D := @current_map_differential R n n Full f x.
  have hD := @current_map_differential_actual R n n Full f hSmooth x Logic.I.
  rewrite (@smooth_form_pullback_values R n n m Full Full E E ev ev
    f pull hPull omega x D Logic.I hD).
  change (0 = A_m_dual (hom_as_linear D) (tv psi (f x))).
  by rewrite (hZero (f x) (fun hy => hx (hFPre x hy))) linear0.
Qed.
End NuSubmanifoldTranslationAction.
