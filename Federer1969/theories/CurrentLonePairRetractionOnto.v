(** Federer (1969), 4.1.29, p. 387, separability assertion:
    the original L1 pair map followed by a neighbourhood retraction
    covers every current in the original fixed-K flat space. Restrict
    the given current to the actual retraction neighbourhood, use
    the original pair representation there, and recover the current
    by the support-only coincidence law of 4.1.15, p. 372.
    No finite-mass or normality premise is imposed. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormClassOneUP NormLocalLipschitzScalarProduct
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  LipschitzUP LipschitzBasic SmoothCompactSet CurrentSpaces CurrentSupportGeometry
  FlatCurrentsUP FlatCurrentFinite CurrentOpenRestriction CurrentOpenRestrictionSupport
  CurrentFlatOpenRestriction CurrentLipschitzCompactImage CurrentCompactMapProper
  CurrentCompactPushforwardAlgebra CurrentOpenIdentitySmooth CurrentFlatSmoothPushforward
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzSupportAgreement CurrentCompactClosedTubeInside
  CurrentFlatLonePairRepresentation CurrentLonePairImageUP CurrentLonePairImageSealed
  CurrentLonePairGlobalFlat.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PairRetractionOnto.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variables U W : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Hypothesis hWU : forall x, W x -> U x.
Variable K : smooth_compact_set hNX U.
Hypothesis hKW : smooth_compact_carrier K `<=` W.
Variable r : X -> X.
Hypothesis hImage : forall x, W x -> U (r x).
Hypothesis hLip : @is_metric_lipschitz R XT XT W r.
Hypothesis hFixed : forall x, smooth_compact_carrier K x -> r x=x.
Local Notation hLocal := (@metric_lipschitz_is_local R XT XT W r hLip).
Local Notation P := (@current_lone_pair_space R h2 n m W hW).
Local Notation q := (@CurrentLonePair.map R h2 n m W hW).
Local Notation hFlat := (@current_lone_pair_is_flat R h2 n m W hW).
Local Notation Push := (fun v : P => @CurrentFlatLipschitzPushforward.value
  R h2 n n m W U hW hU r hImage hLocal (q v) (hFlat v)).

(** Source for [current_lone_pair_retraction_onto]:
    every original F_(m,K)(U) current is r#q(v), supporting
    the separability argument in 4.1.29, p. 387. The actual
    compact L1 fields live in the original open neighbourhood W;
    their supports need not lie in K. Every natural degree,
    empty neighbourhood and zero ambient dimension is retained. *)
Theorem current_lone_pair_retraction_onto
    (T : @current_space R h2 n U hU m)
    (hT : @is_flat_current_supported_in R h2 n m U hU K T) :
  exists v : P, Push v=T.
Proof.
pose KW := @current_compact_index_in_open R n U W K hKW.
pose S := @current_open_restriction R h2 n m W U hW hU hWU T.
have hS := @flat_current_open_restriction R h2 n m U W hU hW hWU K hKW T hT.
have hSGlobal : @is_flat_current R h2 n m W hW S by exists KW.
have hSCompact := @flat_supported_current_compact R h2 n m W hW KW S hS.
have hSupportS : @current_support R h2 n W hW m S `<=` smooth_compact_carrier K.
  move=> x hx.
  apply: (@flat_current_supported_support R h2 n m U hU K T hT x).
  exact: (@current_open_restriction_support_subset R h2 n m W U hW hU hWU T x hx).
have [delta [hDelta hTube]] := @current_compact_closed_tube_inside_exists R n W hW KW.
have hRepresentation := @current_flat_lone_pair_representation R h2 n m W hW
  KW S delta hS hDelta hTube.
cbn zeta in hRepresentation.
have [v [hValue _]] := hRepresentation.
have hCongruence := @current_flat_lipschitz_pushforward_congruence R h2 n n m
  W U hW hU r hImage hLocal (q v) S (hFlat v) hSGlobal hValue.
pose hId := @current_open_identity_smooth R n W hW.
pose hIdLocal := @norm_class_one_locally_metric_lipschitz R X X NX NX hNX hNX
  W (fun x : X => x)
  ((@norm_class_firstP R X X NX NX hNX hNX W (fun x : X => x)).1 (hId 1%N)).
have hAgree : forall x, @current_support R h2 n W hW m S x -> r x=x.
  move=> x hx; exact: (@hFixed x (hSupportS x hx)).
have hSame := @current_flat_lipschitz_support_agreement R h2 n n m W U hW hU
  r (fun x : X => x) hImage hWU hLocal hIdLocal S hSGlobal hAgree.
pose hIdProper := @current_compact_map_proper R h2 n n m W U hW S
  (fun x : X => x) hWU (norm_class_continuous (hId 0%N)) hSCompact.
have hSmooth := @current_flat_lipschitz_pushforward_smooth R h2 n n m W U hW hU
  (fun x : X => x) hWU hIdLocal S hSGlobal hId hIdProper.
have hRecover := @flat_current_neighbourhood_inclusion_recovery R h2 n m
  U W hU hW hWU K hKW T hT hSCompact.
exists v; exact: (eq_trans hCongruence (eq_trans hSame (eq_trans hSmooth hRecover))).
Qed.
End PairRetractionOnto.
