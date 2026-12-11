(** Federer (1969), 4.3.17(1), p. 457. At an interior source
    point of an injective affine cell, the original compact cell
    agrees with the full affine plane near its image point. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear AffineMaps GrassmannAbbreviations
  EuclideanInnerProduct EuclideanAdditiveGroup EuclideanAffineSmooth
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormRegularity
  InnerNorm HilbertFormCompactness MetricClosedBalls CoveringFamilyUP
  CurrentSpaces CurrentSupportGeometry CurrentEvaluation
  CurrentSupportAgreement CurrentProperSupport CurrentPushforwardSealed
  CurrentPushforwardLinear CurrentPushforwardSupport
  CurrentPushforwardDataIndependence CurrentCompactPushforwardAlgebra
  CurrentProperSupportMapAgreement
  CurrentJoinAffineSourcePushforward CurrentTranslations
  EuclideanFundamentalCurrent EuclideanCharacteristicCurrent
  EuclideanCharacteristicRestriction EuclideanCharacteristicLocalNullAgreement
  EuclideanRestrictedCompactSupport EuclideanLebesgueDimensions
  MeasureUP MeasureBasic MeasureSplit PolyhedralConvexCellDefinitions
  CurrentTangentFundamentalTranslation CurrentTangentProperComposition
  CurrentTangentAffineModel
  CurrentPushforwardMapAgreement NormRegularityOperations.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentPolyhedralCellGerm.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X i := (R_n R i).
Local Notation NX i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hNX i :=
  (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation XT i := (real_norm_metric_space (hNX i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun (x : X i) (_ : True) =>
  @norm_full_domain_interior R (X i) (NX i) x).
Local Notation C i := (@current_space R h2 i (Full i) (hFull i) m).
Local Notation spt i := (@current_support R h2 i (Full i) (hFull i) m).
Local Notation image i := (fun (_ : X i) (_ : True) => (Logic.I : True)).
Local Notation Smooth i j :=
  (norm_class_all_orders (hNX i) (hNX j) (Full i)).
Local Notation Proper i j T f :=
  (@is_current_proper_on_support R h2 i j m (Full i) (hFull i)
    (Full j) T f (image i)).
Local Notation Push i j T f hf hp :=
  (@CurrentPushforward.value R h2 i j m (Full i) (Full j) (hFull i)
    (hFull j) T f (image i) hf hp).
Local Notation E := (@euclidean_fundamental_current R h2 m).
Variable W : set (X m).
Hypothesis hW : is_compact_polyhedral_region W.
Variable f : X m -> X n.
Hypothesis hf : is_affine_map f.
Local Notation S := (@polyhedral_oriented_cell_image R h2 n m W hW.1 f hf).
Local Notation hWM := (@compact_euclidean_region_measurable R m W hW.1).
Local Notation Q := (@euclidean_fundamental_restricted_current R h2 m W hWM).

(** Source for [current_tangent_polyhedral_cell_germ]:
    The original affine models use the same point of the source as the
    convex cell. For the representative in the local flat limit it is
    therefore legitimate to recenter the source before applying f. This
    supports Federer 4.3.17(1), pp. 457–458. *)
Theorem current_tangent_polyhedral_cell_germ x
    (i : Hom (X m) (X n)) (k : Hom (X n) (X m)) (hi : cancel i k) :
  norm_domain_interior (NX m) W x ->
  (forall z, f z = f x + i (z-x)) ->
  ~ spt n (S - @current_tangent_affine_model R h2 n m i k hi (f x)) (f x).
Proof.
move=> hInt hEq.
pose b := f x.
pose F (z : X m) := b + i z.
pose tr := @euclidean_translation R m (-x).
have e z : F (tr z) = f z.
  by rewrite /F /tr /euclidean_translation (addrC (-x)) -hEq.
have hF := @current_tangent_affine_model_smooth R n m i b.
have hFS := @euclidean_affine_map_smooth R m n (Full m) (hFull m) f hf.
have hTr := @current_translation_smooth R m (-x).
have hFC : Smooth m n (fun z => F (tr z)).
  move=> r; apply: (norm_class_domain_agreement _ (hFS r)).
  by move=> z _; rewrite e.
have hPF T : Proper m n T (fun z => F (tr z)).
  pose g (y : X n) := x + k (y-b).
  have hGA : is_affine_map g.
    have [hG _ _ _] := @affine_isomorphism R (X n) (X m)
      (hom_as_linear k) (x - k b).
    have eg y : g y = x - k b + k y.
      by rewrite /g (linB (hom_linear k)) addrA addrAC.
    by move=> y z c d hcd; rewrite !eg hG.
  have hG := @euclidean_affine_map_smooth R n m (Full n) (hFull n) g hGA.
  apply: (@current_tangent_affine_proper R h2 n m T _ g hFC hG)=> z.
  rewrite /g /F (addrC b (i (tr z))) addrK (hi (tr z))
    /tr /euclidean_translation.
  by rewrite addrA addrN add0r.
have hP T : Proper m n T f.
  exact: (@current_proper_support_map_agreement R h2 m n m (Full m)
    (Full n) (hFull m) T _ f (image m) (image m) (fun z _ => e z) (hPF T)).
pose A T := Push m n T f hFS (hP T).
have eQ : A Q = S.
  rewrite /A /S /polyhedral_oriented_cell_image /current_join_affine_current
    /current_compact_map_pushforward.
  exact: current_pushforward_data_independent.
have eE : A E = @current_tangent_affine_model R h2 n m i k hi b.
  have hPT := @current_translation_proper R h2 m m (-x) E.
  pose E' := Push m m E tr hTr hPT.
  have eE' : E' = E.
    rewrite -(@current_tangent_fundamental_translation R h2 m (-x))
      /E' /current_translation_pushforward.
    exact: current_pushforward_data_independent.
  have hPE := @current_tangent_affine_model_proper R h2 n m i k hi E' b.
  have hC := @current_tangent_proper_compose R h2 m m n m E tr F hTr hF hFC
    hPT (hPF E) hPE.
  change (Push m n E' F hF hPE =
    Push m n E (fun z => F (tr z)) hFC (hPF E)) in hC.
  move: hPE hC; rewrite eE' => hPE hC.
  have eModel : Push m n E F hF hPE =
      @current_tangent_affine_model R h2 n m i k hi b.
    rewrite /current_tangent_affine_model.
    exact: current_pushforward_data_independent.
  rewrite -eModel.
  apply: (eq_trans _ (esym hC)).
  exact: (@current_pushforward_map_agreement R h2 m n m (Full m)
    (Full n) (hFull m) (hFull n) f _ (image m) (image m) hFS hFC E
    (hP E) (hPF E) (fun z _ => esym (e z))).
have [r [hr hB]] := hInt.
pose B := metric_open_ball (x : XT m) r.
have hBx : B x by rewrite /B /metric_open_ball /=
  real_norm_metric_distanceE subrr inner_norm0 hr.
have hBW : B `<=` W.
  move=> y hy; have eXY : x + (y-x) = y by rewrite addrC subrK.
  rewrite -eXY; apply: hB.
  by move: hy; rewrite /B /metric_open_ball /= real_norm_metric_distanceE
    -opprB inner_normN.
have hDifference : spt m (Q-E) `<=` (Full m `&` ~` B).
  apply: current_support_difference_agreement; first exact:
  metric_open_ball_open.
  move=> phi hPhi.
  rewrite -euclidean_characteristic_current_restriction.
  have hLeb := @euclidean_lebesgue_is_measure R m.
  rewrite -(@euclidean_characteristic_current_whole R h2 m
    (measure_measurable_whole hLeb)).
  apply: (@euclidean_characteristic_current_local_null_agreement R h2 m
    W (Full m) B set0 hWM (measure_measurable_whole hLeb)); last exact hPhi.
  - exact: measure_empty hLeb.
  by move=> y hy _; split=> // _; apply: hBW.
have eD : A (Q-E) = A Q - A E.
  have e0 : - E + Q = Q - E by rewrite addrC.
  have hLin := @current_pushforward_linear R h2 m n m (Full m) (Full n)
    (hFull m) (hFull n) f (image m) hFS (-1) E Q (hP E) (hP Q)
    (hP ((-1) *: E + Q)).
  change (A ((-1) *: E + Q) = (-1) *: A E + A Q) in hLin.
  by rewrite !scaleN1r e0 [(- A E + A Q)]addrC in hLin.
move=> hS; rewrite -eQ -eE -eD in hS.
have [y hy hFy] := @current_pushforward_support_image R h2 m n m
  (Full m) (Full n) (hFull m) (hFull n) (Q-E) f (image m) hFS
  (hP (Q-E)) (f x) hS.
have hInj : injective f.
  move=> y' z' hYZ; have hAdd := congr1 (fun t => t - b) hYZ.
  rewrite (hEq y') (hEq z') -/b in hAdd.
  rewrite (addrC b (i (y'-x))) (addrC b (i (z'-x))) !addrK in hAdd.
  have hSub := congr1 (fun t => k t + x) hAdd.
  by rewrite !hi !subrK in hSub.
move: hy; rewrite (@hInj y x hFy)=> hy.
exact: (@hDifference x hy).2 hBx.
Qed.
End CurrentTangentPolyhedralCellGerm.
