(** Federer (1969), 4.1.30, pp. 387–388:
    replace the original locally Lipschitz map only
    near the compact source field, using the
    earlier global plateau. Support agreement and open
    restriction preserve the exact actual image current.
    No global Lipschitz hypothesis is added to G. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading CurrentSpaces CurrentSupportGeometry
  CurrentOpenRestriction SmoothCompactSet FlatCurrentsUP LipschitzUP LipschitzBasic
  CurrentApproximationOpenRestriction CurrentLipschitzGlobalPlateau
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzSourceNeighbourhood CurrentFlatLipschitzSupportAgreement
  CurrentRectifiableFieldUP CurrentRectifiableSourceUP CurrentRectifiableSourceBasic
  CurrentRectifiableSourceSupport CurrentRectifiableSimpleDensityFlat
  CurrentRectifiableSourceAmbient.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section RectifiableImageGlobalReduction.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n nu m:nat.
Local Notation X:=(R_n R n).
Local Notation Y:=(R_n R nu).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R nu)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R nu)).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable K:smooth_compact_set hNX U.
Variable xi:X->exterior_power X m.
Variable T:@current_space R h2 n U hU m.
Hypothesis hXi:@is_current_rectifiable_field R h2 n m U K xi.
Hypothesis hT:@is_current_rectifiable_source R h2 n m U hU xi T.
Variable G:X->Y.
Hypothesis hLocal:@is_locally_metric_lipschitz R
  (real_norm_metric_space hNX) (real_norm_metric_space hNY) U G.
Local Notation FullX:=(fun _:X=>True).
Local Notation FullY:=(fun _:Y=>True).
Local Notation hFullX:=(fun (x:X) (_:True)=>norm_full_domain_interior NX x).
Local Notation hFullY:=(fun (y:Y) (_:True)=>norm_full_domain_interior NY y).
Local Notation hImage:=(fun (x:X) (_:U x)=>Logic.I).
Local Notation hFlatT:=( @current_rectifiable_simple_density_flat R h2 n m U hU K xi T hXi hT).

(** Source for [current_rectifiable_image_global_reduction]: the
    compact-field localization in the proof of 4.1.30,
    p. 388. The actual original G image
    is the actual ambient F image of the
    same density. F agrees with G on
    an open neighbourhood of K, and has a
    finite global bound derived internally. Empty source
    sets and every natural degree are retained. *)
Theorem current_rectifiable_image_global_reduction:
  exists F:X->Y,
  exists hF:@is_metric_lipschitz R
    (real_norm_metric_space hNX) (real_norm_metric_space hNY) setT F,
  exists S:@current_space R h2 n FullX hFullX m,
  exists hS:@is_flat_current R h2 n m FullX hFullX S,
    @is_current_rectifiable_source R h2 n m FullX hFullX xi S /\
    @current_support R h2 n FullX hFullX m S `<=` smooth_compact_carrier K /\
    @CurrentFlatLipschitzPushforward.value R h2 n nu m U FullY hU hFullY
      G hImage hLocal T hFlatT=
    @CurrentFlatLipschitzPushforward.value R h2 n nu m FullX FullY hFullX hFullY
      F (fun _ _=>Logic.I)
      (@metric_lipschitz_is_local R (real_norm_metric_space hNX)
        (real_norm_metric_space hNY) setT F hF) S hS /\
    exists W:set X,
      @open (real_norm_metric_space hNX) W /\
      smooth_compact_carrier K `<=` W /\ W `<=` U /\
      forall x,W x->F x=G x.
Proof.
have[F [W [L [hW [hKW [hWU [hAgreement [hL [hBound _]]]]]]]]]:=
  @current_lipschitz_global_plateau_exists R n nu U hU K G hLocal.
have hFBound:@is_metric_lipschitz_bound R
    (real_norm_metric_space hNX) (real_norm_metric_space hNY) setT F L.
  split;first exact:ltW hL.
  move=>x y _ _;change (NY (F x-F y)<=L*NX (x-y));exact:(@hBound x y).
pose hF:=@metric_lipschitz_of_bound R (real_norm_metric_space hNX)
  (real_norm_metric_space hNY) setT F L hFBound.
pose hFLocal:=@metric_lipschitz_is_local R (real_norm_metric_space hNX)
  (real_norm_metric_space hNY) setT F hF.
have[S [hSAction [hSFlat [hSSupport hRecovery]]]]:=
  @current_rectifiable_source_ambient_exists R h2 n m U hU K xi T hXi hT.
pose hUFull:=fun (x:X) (_:U x)=>Logic.I.
pose RestrictS:=@current_open_restriction R h2 n m U FullX hU hFullX hUFull S.
have hRestrictedAction:=@current_rectifiable_source_open_restriction R h2 n m
  U FullX hU hFullX hUFull xi S hSAction.
pose hRestrictedFlat:=@current_rectifiable_simple_density_flat R h2 n m U hU K
  xi RestrictS hXi hRestrictedAction.
pose hFLocalU:=@metric_local_lipschitz_domain_restriction R
  (real_norm_metric_space hNX) (real_norm_metric_space hNY) FullX U F hUFull hFLocal.
have hSupportU:@current_support R h2 n FullX hFullX m S `<=` U.
  move=>x hx;exact:smooth_compact_in_domain K x (@hSSupport x hx).
have hRestriction:=@current_flat_lipschitz_pushforward_open_restriction R h2
  n nu m FullX U FullY hFullX hU hFullY hUFull F (fun _ _=>Logic.I)
  hFLocal S hSFlat hSupportU hRestrictedFlat.
have hCurrent:=@current_flat_lipschitz_pushforward_congruence R h2 n nu m
  U FullY hU hFullY F hImage hFLocalU RestrictS T hRestrictedFlat hFlatT hRecovery.
have hSourceSupport:=@current_rectifiable_source_support R h2 n m U hU K xi T hXi hT.
have hAgree:forall x,@current_support R h2 n U hU m T x->F x=G x.
  move=>x hx;exact:(@hAgreement x (@hKW x (@hSourceSupport x hx))).
have hMaps:=@current_flat_lipschitz_support_agreement R h2 n nu m U FullY hU hFullY
  F G hImage hImage hFLocalU hLocal T hFlatT hAgree.
exists F,hF,S,hSFlat;split;first exact:hSAction.
split;first exact:hSSupport.
split;first exact:esym (eq_trans hRestriction (eq_trans hCurrent hMaps)).
exists W;by split;last split;last split.
Qed.
End RectifiableImageGlobalReduction.
