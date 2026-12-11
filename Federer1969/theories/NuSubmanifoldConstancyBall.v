(** Federer (1969), 4.2.26, p. 432. Top-dimensional local
    constancy on balls disjoint from the modular boundary
    support, using uniqueness of the odd-modulus lift. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness MetricClosedBalls NormLinearDomainLaws
  NormConvexConnected NormRegularity NormRegularityOperations
  NormDiffeomorphismUP LipschitzUP LipschitzBasic EuclideanAdditiveGroup
  CurrentSpaces CurrentBoundary CurrentOpenConstantDensity CurrentTranslations
  CurrentSupportGeometry CurrentCompactMapProper FlatCurrentsUP
  IntegralCurrentClassesUP IntegralCurrentInclusions
  FlatChainsModNuCongruence FlatChainsModNuInterior
  NuRepresentativeDefinition NuRepresentativeFlatteningTolerance
  CurrentFlatLipschitzPushforwardSealed NuSubmanifoldRepresentativePush
  NuSubmanifoldTopImage NuSubmanifoldSupportedTranslation
  NuSubmanifoldTranslationAction NuSubmanifoldTranslationConstancy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuSubmanifoldConstancyBall.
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
Local Notation C := (@current_space R h2 n Full hFull n).
Local Notation Flat := (@is_flat_current R h2 n n Full hFull).
Local Notation Balanced := (@nu_representative R h2 n Full hFull nu n).
Local Notation Cong := (@nu_congruent R h2 n Full hFull nu n).
Local Notation spt := (@current_support R h2 n Full hFull n).
Local Notation sptNu := (@nu_support R h2 n Full hFull nu j).
Local Notation bd := (@current_boundary R h2 n j Full hFull).
Local Notation cv := (@current_value R h2 n Full hFull n).
Local Notation Fundamental :=
  (@euclidean_fundamental_current_open R h2 n Full hFull).
Hypothesis hUnique : forall T S : C,
  Balanced T -> Balanced S -> Cong T S -> T = S.

(** Source for [nu_submanifold_constancy_ball]: the extension
    of 4.1.31(2), p. 390, announced on p. 432. A small supported
    translation preserves the balanced lift by odd uniqueness.
    The quotient of test actions then gives ordinary constancy. *)
Theorem nu_submanifold_constancy_ball (T : C) (hTF : Flat T) (a : X) (r : R) :
  (0 < nu)%N -> Balanced T -> 0 < r ->
  (forall x, NX (x - a) <= r -> ~ sptNu (bd T) x) ->
  exists c : R, spt (T - c *: Fundamental) `<=`
    ~` [set x | NX (x - a) < r / 4].
Proof.
move=> hNu hRep hr hOff.
pose ball (d : R) : set XT := [set x | NX (x - a) < d].
pose A := ball (r / 4).
pose W := ball (r / 2).
have hOpen d : open (ball d).
  have -> : ball d = [set x : XT | @mdist R XT a x < d].
    apply/seteqP; split=> x.
    - change (NX (x - a) < d -> NX (a - x) < d).
      by rewrite (@real_seminorm_subtract R X NX hNX.1 a x).
    change (NX (a - x) < d -> NX (x - a) < d).
    by rewrite (@real_seminorm_subtract R X NX hNX.1 a x).
  exact: metric_open_ball_open.
have hConn : connected A.
  apply: (@norm_inner_convex_connected R X NX hNX A).
  exact: (@norm_open_ball_convex R X NX hNX a (r / 4)).
have [e [he he1 hRound _]] :=
  @nu_flattening_tolerance R n nu 1 0 (lexx _) ltr01.
have [d [hd hTrans]] :=
  @nu_submanifold_supported_translation R n a r e hr he he1.
pose delta := Num.min d (r / 4).
have hDelta : 0 < delta by rewrite /delta lt_min hd divr_gt0 ?ltr0n.
rewrite -[~` ball (r / 4)]setTI.
apply: (@nu_submanifold_translation_constancy R h2 n T A delta
  (hOpen _) hConn hDelta) => psi v hPsi hv.
have /andP [hvd hvr] : (NX v < d) && (NX v < r / 4) by rewrite -lt_min.
have [f [g [hSmooth [hDiff [[hLF hLG] [hNear hFix]]]]]] := hTrans v hvd.
have hL : 0 < 1 + e by rewrite addr_gt0 ?ltr01.
have hLip : @is_metric_lipschitz R XT XT Full f by exists (1 + e).
pose hf := metric_lipschitz_is_local hLip.
have hgf x : g (f x) = x :=
  @norm_diffeomorphism_left_inverse R X X NX NX hNX hNX
    Full Full f g 1%N hDiff x Logic.I.
have hfg y : f (g y) = y :=
  @norm_diffeomorphism_right_inverse R X X NX NX hNX hNX
    Full Full f g 1%N hDiff y Logic.I.
have hFixNu x (hx : sptNu (bd T) x) : f x = x.
  apply: hFix; rewrite ltNge; apply/negP=> hClose.
  exact: hOff x hClose hx.
have hRepP := @nu_submanifold_balanced_push R h2 n nu n hFull f g hf
  T hTF (1 + e) hNu hRep hL hRound hgf hfg hLF hLG.
have hCong := @nu_submanifold_top_image_congruent_support R h2 j nu f hf T hTF
  hNu hRep.1 hLip hFixNu.
have eP := @hUnique _ _ hRepP hRep hCong.
have hK : @compact XT (spt T).
  have [K hK] := hRep.1.
  exact: (@nu_flat_support_compact R h2 n Full hFull K n T
    (rectifiable_current_is_integral_flat_supported hK)).
pose img := fun (x : X) (_ : True) => (Logic.I : Full (f x)).
have hProper := @current_compact_map_proper R h2 n n n Full Full hFull
  T f img (norm_class_continuous (hSmooth 0%N)) hK.
have hLocal x (hx : W x) : f x = euclidean_translation v x.
  rewrite /euclidean_translation addrC.
  exact: hNear x (ltW hx).
have hStep y (hy : A y) : W (y - v).
  change (is_true (NX ((y - v) - a) < r / 2)).
  rewrite addrAC.
  apply: le_lt_trans (real_seminorm_triangle hNX.1 (y - a) (-v)) _.
  rewrite inner_normN.
  change (is_true (NX (y - a) < r / 4)) in hy.
  lra.
have hFPre x (hx : A (f x)) : W x.
  pose y := f x - v.
  have hY : W y := hStep _ hx.
  have eF : f y = f x by rewrite (hLocal y hY) /euclidean_translation /y
    addrC subrK.
  have eYX : y = x by rewrite -[LHS](@hgf y) -[RHS](@hgf x) eF.
  by rewrite -eYX.
have hTPre x (hx : A (euclidean_translation v x)) : W x.
  have hX := hStep _ hx.
  by rewrite /euclidean_translation (addrC v x) addrK in hX.
have hAction := @nu_submanifold_local_translation_action R h2 n n
  f hf hSmooth T psi v W A hTF hProper (hOpen _) hLocal hPsi hFPre hTPre.
by rewrite eP in hAction; symmetry.
Qed.
End NuSubmanifoldConstancyBall.
