(** Federer (1969), 4.3.8, p. 444: the first step of the proof of
    4.3.8 (1), "[p#[G#(H^m ^ xi) restricted q^# phi]](psi) =
    G#(H^m ^ xi)[q^# phi ^ p^# psi]", at the level of p#: the value of
    the flat image p#Z (4.1.14) of a flat current Z in U x R^n with
    spt Z contained in G(K) on a test form psi of U is Z(chi), where
    chi is a test form of U x R^n equal to p^# psi near G(K).
    Proof details supplied: p is linear, hence of class infinity
    (3.1.11), and proper on the compact spt Z, so p#Z is the smooth
    image of 4.1.7, p. 359 (current_flat_lipschitz_pushforward_smooth,
    4.1.15); chi is the cutoff replacement of p^# psi near the compact
    set G(K) (smooth_cutoff_replacement_agrees_near_compact); its value
    at G(x) is (/\^k p)^* psi(x) since p o G = 1_U. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormClassOneUP NormRegularity NormRegularityOperations
  NormDifferentialLinear InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  AlternatingForms AlternatingDual LipschitzUP SmoothCompactSet
  SmoothTestSpaces
  SmoothCutoffReplacement SmoothFormPullbackUP SmoothFormPullbackSealed
  CurrentCoefficientNorms CurrentSpaces FlatCurrentsUP CurrentProperSupport
  CurrentPushforwardUP CurrentPushforwardSealed CurrentCompactMapProper
  CurrentLipschitzCompactImage CurrentFlatSmoothPushforward
  CurrentFlatLipschitzPushforwardSealed EuclideanBlockLinearMaps
  SliceGraphMaps.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceRectifiableProjectionAction.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation Z:=(R_n R (N+n)).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NZ:=(inner_norm (@euclidean_inner_productP R (N+n))).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNZ:=(inner_norm_real_norm
  (@euclidean_inner_productP R (N+n))).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation YT:=(real_norm_metric_space hNY).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable F:X->Y.
Hypothesis hF:@is_locally_metric_lipschitz R XT YT U F.
Local Notation V:=(@slice_graph_domain R N n U).
Local Notation hV:=(@slice_graph_domain_open R N n U hU).
Local Notation G:=(@slice_graph_map R N n F).
Local Notation hGI:=(@slice_graph_image R N n U F).
Local Notation hGL:=(@slice_graph_lipschitz R N n U hU F hF).
Local Notation p:=(@euclidean_first_block R N n).
Local Notation P:=(@euclidean_first_block_map R N n).
Local Notation hPI:=(@slice_graph_first_image R N n U).
Local Notation hPL:=(@slice_graph_first_lipschitz R N n U hU).
Local Notation CV d:=(@current_space R h2 (N+n) V hV d).
Local Notation DV d:=(@current_test_space R h2 (N+n) V hV d).
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation flatV d:=(@is_flat_current R h2 (N+n) d V hV).
Local Notation PushP d S hS:=(@CurrentFlatLipschitzPushforward.value
  R h2 (N+n) N d V U hV hU p hPI hPL S hS).

(** Source for [slice_rectifiable_first_class_infinity]: p is linear,
    hence of class infinity on U x R^n, Federer 4.3.7, p. 443, with
    3.1.11; used for p# in the proof of 4.3.8 (1), p. 444.
    Supporting lemma. *)
Lemma slice_rectifiable_first_class_infinity:
  norm_class_all_orders hNZ hNX V p.
Proof.
move=>j;exact:(@norm_class_linear R Z X NZ NX hNZ hNX _ _ j
  (@slice_graph_domain_open R N n U hU)
  (@slice_graph_first_bounded R N n)).
Qed.
Local Notation hp:=slice_rectifiable_first_class_infinity.

(** Source for [slice_rectifiable_projection_action]: "[p#[G#(H^m ^
    xi) restricted q^# phi]](psi) = G#(H^m ^ xi)[q^# phi ^ p^# psi]",
    Federer 4.3.8, p. 444, first step: for flat Z with spt Z in G(K),
    (p#Z)(psi) = Z(chi) for a test form chi of U x R^n with
    chi(G(x)) = (/\^k p)^* psi(x) for x in K (4.1.7, p. 359; 4.1.15,
    p. 373).  Supporting lemma. *)
Lemma slice_rectifiable_projection_action
    (K:smooth_compact_set hNX U) (S:CV k) (hS:flatV k S) (psi:DT k):
  @current_support R h2 (N+n) V hV k S `<=` G @` smooth_compact_carrier K->
  exists chi:DV k,
    @current_value R h2 N U hU k (PushP k S hS) psi=
      @current_value R h2 (N+n) V hV k S chi /\
    forall x,smooth_compact_carrier K x->
      @current_test_value R h2 (N+n) V hV k chi (G x)=
        A_m_dual (hom_as_linear P) (@current_test_value R h2 N U hU k psi x).
Proof.
move=>hSupp.
have[J hJ]:=hS.
have hCompact:=@flat_supported_current_compact R h2 (N+n) k V hV J S hJ.
pose hProper:=@current_compact_map_proper R h2 (N+n) N k V U hV S p hPI
  (norm_class_continuous (hp 0%N)) hCompact.
rewrite (@current_flat_lipschitz_pushforward_smooth R h2 (N+n) N k V U hV
  hU p hPI hPL S hS hp hProper).
have hLaw:=@CurrentPushforward.laws R h2 (N+n) N k V U hV hU S p hPI hp
  hProper.
pose L:=@current_lipschitz_compact_image R N (N+n) U V hU G hGI hGL K.
pose pull:=@SmoothFormPullback.operator R h2 (N+n) N k V U hV hU p hPI hp.
have hPull:=@SmoothFormPullback.laws R h2 (N+n) N k V U hV hU p hPI hp.
pose rep:=@smooth_cutoff_replacement R Z (A_m Z R^o k) NZ
  (@current_form_comass R h2 (N+n) k) hNZ
  (@current_form_comass_real_norm R h2 (N+n) k) (N+n)
  (@coordinate_basis R (N+n)) (@coordinate_basisP R (N+n)) V hV
  (@current_smooth_space R h2 (N+n) V hV k)
  (@current_smooth_value R h2 (N+n) V hV k)
  (@current_smooth_space_laws R h2 (N+n) V hV k) L.
have[W [hW [hLW [hWV hAgree]]]]:=@smooth_cutoff_replacement_agrees_near_compact
  R Z (A_m Z R^o k) NZ (@current_form_comass R h2 (N+n) k) hNZ
  (@current_form_comass_real_norm R h2 (N+n) k) (N+n)
  (@coordinate_basis R (N+n)) (@coordinate_basisP R (N+n)) V hV
  (@current_smooth_space R h2 (N+n) V hV k)
  (@current_smooth_value R h2 (N+n) V hV k)
  (@current_smooth_space_laws R h2 (N+n) V hV k) L.
pose inc:=smooth_test_inclusion (@current_smooth_space_laws R h2 N U hU k).
exists (rep (pull (inc psi)));split.
  apply:hLaw;exists W;split;first exact:hW.
  split;first by move=>z hz;exact:(hLW z (hSupp z hz)).
  split;first exact:hWV.
  by move=>z hz;exact:(hAgree (pull (inc psi)) z hz).
move=>x hx.
have hGW:W (G x) by apply:hLW;exists x.
have hGV:V (G x):=hWV _ hGW.
apply:(eq_trans (hAgree (pull (inc psi)) (G x) hGW)).
rewrite (smooth_form_pullback_values hPull (inc psi) hGV
  (norm_differential_linear hNZ hNX (hV hGV)
    (@slice_graph_first_bounded R N n))).
by rewrite (@slice_graph_first R N n F).
Qed.
End SliceRectifiableProjectionAction.
