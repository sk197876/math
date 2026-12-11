(** Federer (1969), 4.1.28(3), p. 385:
    an original unsigned compact chart may be
    followed by a locally Lipschitz map. Restrict
    the source near the same compact so that
    the composite is globally Lipschitz there. This
    is the earlier compact-neighbourhood argument of
    4.1.24, p. 380, with no source-dimension change. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import CurrentApproximationOpenRestriction
  Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct ExteriorGrading FiniteExteriorPowers
  LipschitzUP LipschitzBasic MetricLocalLipschitzComposition SmoothCompactSet
  CurrentSpaces CurrentOpenRestriction CurrentOpenRestrictionSupport
  CurrentLipschitzCompactImage CompactCharacteristicCurrent
  EuclideanCharacteristicCurrent OpenEuclideanCharacteristicCurrent
  OpenEuclideanCharacteristicRestriction EuclideanLebesgueDimensions
  FlatCurrentsUP CurrentFlatSupportNeighbourhoodRestriction
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzProofIndependence CurrentFlatLipschitzSourceNeighbourhood
  CurrentFlatLipschitzComposition LocalLipschitzCompactNeighbourhood
  LipschitzSourceCompactRestriction UnsignedCurrentChartUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section UnsignedChartPostcompose.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables d n m : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R d).
Local Notation Z := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R d)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation MX := (real_norm_metric_space hNX).
Local Notation MY := (real_norm_metric_space hNY).
Local Notation MZ := (real_norm_metric_space hNZ).
Local Notation FullX := (fun _ : X => True).
Local Notation hFullX := (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Variable V : set Y.
Variable U : set Z.
Hypothesis hV : forall y, V y -> norm_domain_interior NY V y.
Hypothesis hU : forall z, U z -> norm_domain_interior NZ U z.
Variable g : Y -> Z.
Hypothesis hGImage : forall y, V y -> U (g y).
Hypothesis hGLocal : @is_locally_metric_lipschitz R MY MZ V g.
Variable T : @current_space R h2 d V hV m.
Hypothesis hT : @is_flat_current R h2 d m V hV T.

(** Source for [unsigned_current_chart_postcompose]: the
    one-source chart construction in 4.1.28(3),
    p. 385, is preserved by the original
    locally Lipschitz target maps of 4.1.24,
    p. 380. The compact parameter set is
    unchanged. Its image need not have a
    convex or globally Lipschitz target neighbourhood. *)
Theorem unsigned_current_chart_postcompose :
  @is_unsigned_current_chart R h2 d m V hV T ->
  @is_unsigned_current_chart R h2 n m U hU
    (@CurrentFlatLipschitzPushforward.value R h2 d n m
      V U hV hU g hGImage hGLocal T hT).
Proof.
move=> [O [hO [A [hA [f [hFImage [hFLip [hS hValue]]]]]]]].
pose S := @open_euclidean_characteristic_current R h2 m O hO
  (smooth_compact_carrier A) hA.
pose hFLocal := @metric_lipschitz_is_local R MX MY O f hFLip.
pose ImageA := @current_lipschitz_compact_image R m d O V hO
  f hFImage hFLocal A.
have [W [hW [hImageAW [hWV hGLip]]]] :=
  @local_lipschitz_compact_neighbourhood R d n V hV ImageA g hGLocal.
have hAW : forall x, smooth_compact_carrier A x -> W (f x).
  move=> x hx; apply: (@hImageAW (f x)); by exists x.
have [D [hD [hAD [hDO [hFDW hCompositeLip]]]]] :=
  @lipschitz_source_compact_neighbourhood_restriction R m d n
    O hO A W hW f g hFLip hGLip hAW.
pose AD := @Build_smooth_compact_set R X NX hNX D
  (smooth_compact_carrier A) hAD (smooth_compact_is_compact A).
pose AFull := @Build_smooth_compact_set R X NX hNX FullX
  (smooth_compact_carrier A) (fun _ _ => Logic.I) (smooth_compact_is_compact A).
have hFullSupport := (@compact_characteristic_current_properties R h2 m m
  (smooth_compact_carrier A) hA (e_lambda (@coordinate_basis R m) (ord_tuple m))
  AFull (fun x hx => hx)).2.
have hSupportO := @current_open_restriction_support_subset R h2 m m O FullX
  hO hFullX (fun _ _ => Logic.I)
  (@euclidean_characteristic_current R h2 m (smooth_compact_carrier A) hA).
have hSupportD : @current_support R h2 m O hO m S `<=` D.
  move=> x hx; exact: (@hAD x (@hFullSupport x (@hSupportO x hx))).
pose RDO := @current_open_restriction R h2 m m D O hD hO hDO.
have hRestrictedFlat : @is_flat_current R h2 m m D hD (RDO S).
  exact: (@flat_current_support_neighbourhood_restriction R h2 m m
    O D hO hD hDO S hS hSupportD).1.
pose SD := @open_euclidean_characteristic_current R h2 m D hD
  (smooth_compact_carrier A) hA.
have hRestriction : RDO S=SD.
  exact: (@open_euclidean_characteristic_restriction R h2 m D O
    hD hO hDO (smooth_compact_carrier A) hA).
have hSD : @is_flat_current R h2 m m D hD SD.
  by rewrite -hRestriction.
pose hFDImage := fun (x : X) (hx : D x) => @hFImage x (@hDO x hx).
pose hFDLocal := @metric_local_lipschitz_domain_restriction R MX MY
  O D f hDO hFLocal.
have hSource := @current_flat_lipschitz_pushforward_open_restriction R h2 m d m
  O D V hO hD hV hDO f hFImage hFLocal S hS hSupportD hRestrictedFlat.
have hCharReplace := @current_flat_lipschitz_pushforward_congruence R h2 m d m
  D V hD hV f hFDImage hFDLocal (RDO S) SD hRestrictedFlat hSD hRestriction.
pose Q := @CurrentFlatLipschitzPushforward.value R h2 m d m D V hD hV
  f hFDImage hFDLocal SD hSD.
pose hQ := (@CurrentFlatLipschitzPushforward.laws R h2 m d m D V hD hV
  f hFDImage hFDLocal SD hSD).1.
have hQValue : Q=T := eq_trans (esym (eq_trans hSource hCharReplace)) hValue.
have hTarget := @current_flat_lipschitz_pushforward_congruence R h2 d n m
  V U hV hU g hGImage hGLocal Q T hQ hT hQValue.
pose gf := fun x => g (f x).
pose hGFImage := fun (x : X) (hx : D x) =>
  @hGImage (f x) (@hFDImage x hx).
pose hGFLocal := @metric_local_lipschitz_composition R MX MY MZ
  D V f g hFDImage hFDLocal hGLocal.
pose hCompositeLocal := @metric_lipschitz_is_local R MX MZ D gf hCompositeLip.
have hComposition := @current_flat_lipschitz_pushforward_composition R h2 m d n m
  D V U hD hV hU f g hFDImage hGImage hFDLocal hGLocal SD hSD.
have hData := @current_flat_lipschitz_pushforward_data_independent R h2 m n m
  D U hD hU gf hGFImage hGFImage hGFLocal hCompositeLocal SD hSD hSD.
exists D,hD,AD,hA,gf,hGFImage,hCompositeLip,hSD.
exact: (eq_trans (esym hData) (eq_trans hComposition hTarget)).
Qed.
End UnsignedChartPostcompose.
