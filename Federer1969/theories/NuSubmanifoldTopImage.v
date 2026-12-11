(** Federer (1969), 4.2.26, pp. 431–432. The difference
    of the two top currents is a modular cycle and has a
    filling above the ambient dimension. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness CurrentSpaces CurrentBoundary CurrentAboveDimension
  FlatCurrentsUP IntegralCurrentClassesUP IntegralCurrentInclusions
  IntegralCurrentUnionInclusions RectifiableCurrentPushforward
  RectifiableCurrentWitnesses CurrentLipschitzCompactImage
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBoundary
  LipschitzUP BoundaryRectifiabilityLocalReplacement FlatChainsModNuCongruence
  FlatChainsModNuRepresentative FlatChainsModNuSlice FlatChainsModNuSliceLimit
  NuDeformationMassZero NuDeformationStatement
  NuDeformationClasses NuDeformationTheorem NuSubmanifoldModularImage
  NuBoundaryChartFixedAll.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuSubmanifoldTopImage.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables j nu : nat.
Local Notation n := j.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C m := (@current_space R h2 n Full hFull m).
Local Notation Flat m := (@is_flat_current R h2 n m Full hFull).
Local Notation Rect m := (@is_rectifiable_current R h2 n Full hFull m).
Local Notation Cong m := (@nu_congruent R h2 n Full hFull nu m).
Local Notation sptNu m := (@nu_support R h2 n Full hFull nu m).
Local Notation bd m := (@current_boundary R h2 n m Full hFull).
Local Notation RectMod m := (@nu_deformation_in_class R h2 n nu m
  (@nu_rect_classes R h2 n Full hFull nu m)).
Local Notation IntegralMod m := (@nu_deformation_in_class R h2 n nu m
  (@nu_integral_classes R h2 n Full hFull nu m)).
Variable f : X -> X.
Hypothesis hf : @is_locally_metric_lipschitz R XT XT Full f.
Local Notation img := (fun (x : X) (_ : True) => (Logic.I : Full (f x))).
Local Notation Push m := (@CurrentFlatLipschitzPushforward.value R h2 n n m
  Full Full hFull hFull f img hf).

(** Source for [nu_submanifold_top_image_congruent_from_boundary]: the constancy
    extension on p. 432 uses (4.2.10)^nu on p. 431 to fill the
    difference cycle. The filling vanishes by 4.1.10, p. 364. *)
Lemma nu_submanifold_top_image_congruent_from_boundary (T : C n)
    (hTF : Flat n T) :
  (0 < nu)%N -> Rect n T -> Cong j (bd j (Push n T hTF)) (bd j T) ->
  Cong n (Push n T hTF) T.
Proof.
move=> hNu hTR hBP.
pose P := Push n T hTF.
have hPR : Rect n P.
  have [K hK] := hTR.
  exists (@current_lipschitz_compact_image R n n Full Full
    hFull f img hf K).
  exact: rectifiable_current_lipschitz_pushforward hK.
pose D := P - T.
have hDZ : Cong j (bd j D) 0.
  have hRefl := @nu_deformation_congruent_refl R h2 n Full hFull
    nu j (bd j T).
  have hCorr := @nu_congruent_sub R h2 n Full hFull nu j
    (bd j P) (bd j T) (bd j T) (bd j T) hBP hRefl.
  rewrite subrr in hCorr.
  by rewrite /D raddfB.
have hDR := @nu_flat_global_rect_sub R h2 n Full hFull n P T hPR hTR.
have hZI : Rect j 0.
  exists (@closed_ball_index R n 0 0); exact: rectifiable_current_zero.
have hDI : IntegralMod n D.
  apply/(@nu_deformation_integral_class_lifts R h2 n nu j D).
  split; first exact: rectifiable_current_is_integral_flat hDR.
  exists D, 0; split=> //.
  exact: nu_deformation_congruent_refl.
have [S [_ [hSD _]]] := @federer_4_2_26_isoperimetric R h2 n nu n
  hNu D hDI hDZ.
have eS : S = 0 := @current_above_dimension R h2 n n.+1 (ltnSn n)
  Full hFull S.
rewrite eS raddf0 in hSD.
have [K hK] := nu_congruent_sym hSD.
exists K.
by rewrite subr0 in hK.
Qed.
(** Source for [nu_submanifold_top_image_congruent]: the same
    p. 432 image congruence when a rectifiable boundary class
    is given and the map fixes its modular support. *)
Lemma nu_submanifold_top_image_congruent (T : C n) (hTF : Flat n T) :
  (0 < nu)%N -> Rect n T -> RectMod j (bd j T) ->
  (forall x, sptNu j (bd j T) x -> f x = x) -> Cong n (Push n T hTF) T.
Proof.
move=> hNu hTR hBR hFix.
apply: (@nu_submanifold_top_image_congruent_from_boundary T hTF hNu hTR).
have hBF := integral_flat_current_is_flat
  (nu_global_boundary_integral_flat (rectifiable_current_is_integral_flat hTR)).
rewrite (@current_flat_lipschitz_pushforward_boundary R h2 n n j
  Full Full hFull hFull f img hf T hTF hBF).
exact: (@nu_submanifold_fixed_rectifiable_class R h2 n nu j
  f hf (bd j T) hBF hNu hBR hFix).
Qed.

(** Source for [nu_submanifold_top_image_congruent_support]:
    p. 432 for any rectifiable top current whose integral-flat
    boundary support is fixed, without a boundary mass premise. *)
Lemma nu_submanifold_top_image_congruent_support (T : C n) (hTF : Flat n T) :
  (0 < nu)%N -> Rect n T ->
  @is_metric_lipschitz R XT XT Full f ->
  (forall x, sptNu j (bd j T) x -> f x = x) -> Cong n (Push n T hTF) T.
Proof.
move=> hNu hTR hLip hFix.
apply: (@nu_submanifold_top_image_congruent_from_boundary T hTF hNu hTR).
have hBI := nu_global_boundary_integral_flat
  (rectifiable_current_is_integral_flat hTR).
have hBF := integral_flat_current_is_flat hBI.
rewrite (@current_flat_lipschitz_pushforward_boundary R h2 n n j
  Full Full hFull hFull f img hf T hTF hBF).
exact: (@nu_boundary_chart_modular_support_agreement_all R h2 n nu j
  f hf (bd j T) hBF hLip hBI hFix).
Qed.
End NuSubmanifoldTopImage.
